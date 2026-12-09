import LeanProofExampl.Specs

/-!
# Proofs of the specifications of `src/lib.rs`

The specifications are stated in `Specs.lean`; this file proves them, as
`midpoint_spec : MidpointSpec`, `binary_search_spec : BinarySearchSpec`,
`bubble_sort_spec : BubbleSortSpec` and `open_and_sort_spec : OpenAndSortSpec`.
The other theorems are lemmas for these proofs, mainly the specifications of
the loops.

The `step` tactic does most of the work. On a call to a function `f`, it
applies the `@[step]` specification of `f`, proves its preconditions when it
can (or leaves them as goals), and continues with the postcondition as a
hypothesis. Aeneas provides such specifications for the arithmetic operators
and for slice indexing; `@[step]` adds the ones below to the set.
-/

open Aeneas Aeneas.Std Result

namespace lean_proof_exampl

/-! ## `midpoint` -/

theorem midpoint_spec : MidpointSpec := by
  intro lo hi h
  unfold midpoint
  -- `step*` steps through `hi - lo`, `/ 2` and `lo + _`. It proves that the
  -- subtraction does not underflow and the addition does not overflow, then
  -- proves the postcondition.
  step*

/-- `midpoint_spec` with `MidpointSpec` unfolded, for `binary_search`. `step`
finds a specification by the call in its conclusion, here `midpoint lo hi`, and
it does not unfold a definition such as `MidpointSpec` to find that call. As
this statement is proved from `midpoint_spec`, it cannot say more. -/
@[step]
theorem midpoint_step (lo hi : Usize) (h : lo.val ≤ hi.val) :
    midpoint lo hi ⦃ m => m.val = (lo.val + hi.val) / 2 ⦄ :=
  midpoint_spec lo hi h

/-! ## `binary_search` -/

/-- In a sorted list, every element of `l[..k+1]` is `≤ l[k]`. -/
theorem sorted_take_le {l : List U32} (hs : l.Pairwise (· ≤ ·)) {k : Nat}
    (hk : k < l.length) : ∀ z ∈ l.take (k + 1), z ≤ l[k] := by
  have h := hs.sublist (List.take_sublist (k + 1) l)
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some] at h ⊢
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · exact (List.pairwise_append.mp h).2.2 z hz l[k] (List.mem_singleton_self _)
  · rw [List.mem_singleton.mp hz]

/-- In a sorted list, every element of `l[k..]` is `≥ l[k]`. -/
theorem sorted_drop_ge {l : List U32} (hs : l.Pairwise (· ≤ ·)) {k : Nat}
    (hk : k < l.length) : ∀ z ∈ l.drop k, l[k] ≤ z := by
  have h := hs.sublist (List.drop_sublist k l)
  rw [List.drop_eq_getElem_cons hk] at h ⊢
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact le_refl _
  · exact (List.pairwise_cons.mp h).1 z hz

/-- The `while` loop of `binary_search`, which Aeneas translated into the
recursive function `binary_search_loop`. The preconditions are the loop
invariant: `lo ≤ hi ≤ v.len()`, every element of `v[..lo]` is `< x`, and every
element of `v[hi..]` is `> x`. So `x` can only occur in `v[lo..hi]`.

The proof is by well-founded recursion on `hi - lo` (see `termination_by`):
for the recursive calls, `step` uses this theorem itself, which is sound
because `hi - lo` decreases at each iteration. -/
@[step]
theorem binary_search_loop_spec (v : Slice U32) (x : U32) (lo hi : Usize)
    (hsorted : v.val.Pairwise (· ≤ ·))
    (hlo : lo.val ≤ hi.val) (hhi : hi.val ≤ v.length)
    (hleft : ∀ y ∈ v.val.take lo.val, y < x)
    (hright : ∀ y ∈ v.val.drop hi.val, x < y) :
    binary_search_loop v x lo hi ⦃ r =>
      match r with
      | some i => i.val < v.length ∧ v.val[i.val]! = x
      | none => x ∉ v.val ⦄ := by
  unfold binary_search_loop
  split
  next hlt =>
    -- `lo < hi`: one more iteration.
    step as ⟨ mid, hmid ⟩  -- `midpoint lo hi`, by `midpoint_step`
    have hmid_lt : mid.val < v.length := by scalar_tac
    step as ⟨ y, hy ⟩  -- `v[mid]`, which is in bounds
    split
    next heq =>
      -- `v[mid] = x`: found it.
      simp only [WP.spec_ok]
      refine ⟨hmid_lt, ?_⟩
      rw [getElem!_pos v.val mid.val hmid_lt]
      simp_all
    next hne =>
      split
      next hyx =>
        -- `v[mid] < x`, so every element of `v[..mid+1]` is `< x`.
        step as ⟨ lo1, hlo1 ⟩  -- `mid + 1`, which does not overflow
        step  -- the recursive call
        · -- The invariant holds for the new `lo`.
          intro z hz
          rw [hlo1] at hz
          have := sorted_take_le hsorted hmid_lt z hz
          scalar_tac
        · assumption
      next hxy =>
        -- `v[mid] > x`, so every element of `v[mid..]` is `> x`.
        step  -- the recursive call
        · -- The invariant holds for the new `hi`.
          intro z hz
          have := sorted_drop_ge hsorted hmid_lt z hz
          scalar_tac
        · assumption
  next hge =>
    -- `lo = hi`, and no element of `v = v[..lo] ++ v[lo..]` is equal to `x`.
    simp only [WP.spec_ok]
    intro hx
    have hlohi : lo.val = hi.val := by scalar_tac
    rw [← List.take_append_drop lo.val v.val, List.mem_append] at hx
    rcases hx with hx | hx
    · exact lt_irrefl x (hleft x hx)
    · rw [hlohi] at hx
      exact lt_irrefl x (hright x hx)
termination_by hi.val - lo.val
decreasing_by all_goals scalar_decr_tac

theorem binary_search_spec : BinarySearchSpec := by
  intro v x hsorted
  unfold binary_search
  step as ⟨ r, hr ⟩
  -- The loop starts with `lo = 0` and `hi = v.len()`, where the invariant
  -- holds trivially: `v[..0]` and `v[v.len()..]` are empty.
  case hleft => simp
  case hright => simp
  -- The loop's postcondition is the one of `BinarySearchSpec`. They are equal,
  -- but `simp` does not see it: each `match` is compiled to its own function.
  exact hr

/-! ## `bubble_sort` -/

/-- `l'` is `l` with the elements at positions `j` and `j + 1` exchanged,
which is the effect of `v.swap(j, j + 1)`. -/
structure SwapAdj (l' l : List U32) (j : Nat) : Prop where
  len : l'.length = l.length
  fst : l'[j]! = l[j + 1]!
  snd : l'[j + 1]! = l[j]!
  rest : ∀ k, k ≠ j → k ≠ j + 1 → l'[k]! = l[k]!

/-- Exchanging two adjacent elements gives a permutation. -/
theorem SwapAdj.perm {l l' : List U32} {j : Nat} (h : SwapAdj l' l j)
    (hj : j + 1 < l.length) : l'.Perm l := by
  obtain ⟨hlen, h1, h2, h3⟩ := h
  induction l generalizing l' j with
  | nil => simp at hj
  | cons a t ih =>
    cases l' with
    | nil => simp at hlen
    | cons a' t' =>
      cases j with
      | zero =>
        -- `l = a :: b :: u` and `l' = b :: a :: u`.
        cases t with
        | nil => simp at hj
        | cons b u =>
          cases t' with
          | nil => simp at hlen
          | cons b' u' =>
            simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, zero_add] at h1 h2
            have hu : u' = u := by
              apply List.ext_getElem (by simpa using hlen)
              intro k hk1 hk2
              have := h3 (k + 2) (by omega) (by omega)
              simp only [List.getElem!_cons_succ] at this
              rwa [getElem!_pos u' k hk1, getElem!_pos u k hk2] at this
            subst h1 h2 hu
            exact List.Perm.swap _ _ _
      | succ j =>
        -- Same head; the swap happens in the tail.
        have ha : a' = a := by simpa using h3 0 (by omega) (by omega)
        subst ha
        refine (ih (l' := t') (j := j) (by simp at hj; omega) (by simpa using hlen)
          (by simpa using h1) (by simpa using h2) ?_).cons a'
        intro k hk1 hk2
        simpa using h3 (k + 1) (by omega) (by omega)

/-- Every pair of positions `p < q` with `q ≥ m` is in order. So `l[m..]` is
sorted, and no element of `l[..m]` is greater than an element of `l[m..]`:
the elements from position `m` on are in their final place. This holds
trivially for `m = l.length`, and for `m = 1` it means that `l` is sorted. -/
def SortedFrom (l : List U32) (m : Nat) : Prop :=
  ∀ p q, p < q → q < l.length → m ≤ q → l[p]! ≤ l[q]!

theorem sortedFrom_length (l : List U32) : SortedFrom l l.length :=
  fun _ _ _ hq hm => absurd hq (by omega)

theorem SortedFrom.pairwise {l : List U32} (h : SortedFrom l 1) :
    l.Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem]
  intro p q hp hq hpq
  have := h p q hpq hq (by omega)
  rwa [getElem!_pos l p hp, getElem!_pos l q hq] at this

/-- If `l[m - 1]` is a maximum of `l[..m]`, it is also in its final place. -/
theorem SortedFrom.pred {l : List U32} {m : Nat} (hs : SortedFrom l m)
    (hb : ∀ t < m - 1, l[t]! ≤ l[m - 1]!) : SortedFrom l (m - 1) := by
  intro p q hpq hq hmq
  by_cases h : m ≤ q
  · exact hs p q hpq hq h
  · obtain rfl : q = m - 1 := by omega
    exact hb p hpq

/-- A swap before position `m` leaves the elements from `m` on in place. -/
theorem SortedFrom.swapAdj {l l' : List U32} {j m : Nat} (hs : SortedFrom l m)
    (h : SwapAdj l' l j) (hjm : j + 1 < m) : SortedFrom l' m := by
  intro p q hpq hq hmq
  have hq' : q < l.length := h.len ▸ hq
  rw [h.rest q (by omega) (by omega)]
  by_cases hpj : p = j
  · subst hpj; rw [h.fst]; exact hs (p + 1) q (by omega) hq' hmq
  · by_cases hpj1 : p = j + 1
    · subst hpj1; rw [h.snd]; exact hs j q (by omega) hq' hmq
    · rw [h.rest p hpj hpj1]; exact hs p q hpq hq' hmq

/-- The inner loop, `for i in 0..n - 1`, from `j = iter.start` on: one pass of
bubble sort, which carries the largest element seen so far to the right. Its
invariant, given as preconditions:
- `hsorted`: the elements from position `m` on are in their final place,
- `hmax`: `v[j]` is a maximum of `v[..=j]`,
- `hbound`: once the pass has reached `m - 1`, `v[m - 1]` is a maximum of
  `v[..m]`.

After the pass, the element at `m - 1` is in its final place too. -/
@[step]
theorem bubble_sort_loop0_loop0_spec (iter : core.ops.range.Range Usize)
    (v : alloc.vec.Vec U32) (m : Nat)
    (hend : iter.end.val + 1 = v.length) (hstart : iter.start.val ≤ iter.end.val)
    (hm : 1 ≤ m) (hmn : m ≤ v.length)
    (hsorted : SortedFrom v.val m)
    (hmax : ∀ t < iter.start.val, v.val[t]! ≤ v.val[iter.start.val]!)
    (hbound : m - 1 ≤ iter.start.val → ∀ t < m - 1, v.val[t]! ≤ v.val[m - 1]!) :
    bubble_sort_loop0_loop0 iter v ⦃ v' =>
      v'.length = v.length ∧ v'.val.Perm v.val ∧ SortedFrom v'.val (m - 1) ⦄ := by
  unfold bubble_sort_loop0_loop0
  by_cases hlt : iter.start.val < iter.end.val
  · -- Compare `a = v[j]` and `b = v[j + 1]`.
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨ o, iter1, ho, hiter1, hend1 ⟩
    subst ho
    simp only
    step as ⟨ a, ha ⟩
    step as ⟨ j1, hj1 ⟩
    step as ⟨ b, hb ⟩
    have ha' : v.val[iter.start.val]! = a := by
      rw [getElem!_pos v.val _ (by scalar_tac)]; exact ha.symm
    have hb' : v.val[iter.start.val + 1]! = b := by
      rw [← hj1, getElem!_pos v.val _ (by scalar_tac)]; exact hb.symm
    split
    next hgt =>
      -- `a > b`: swap them.
      simp only [lift, alloc.vec.Vec.deref_mut]
      have hvl : v.slice.length = v.length := rfl
      step as ⟨ s1, hlen1, hs1a, hs1b, hs1o ⟩
      have hsw : SwapAdj s1.val v.val iter.start.val :=
        ⟨hlen1, by rw [← hj1]; exact hs1a, by rw [← hj1]; exact hs1b,
         fun k hk1 hk2 => hs1o k hk1 (by rw [hj1]; exact hk2)⟩
      -- A swap only happens before `m - 1`: from `m` on, `v` is in order.
      have hjm : iter.start.val + 1 < m := by
        by_contra hc
        have := hsorted iter.start.val (iter.start.val + 1) (by omega) (by scalar_tac) (by omega)
        rw [ha', hb'] at this
        exact absurd hgt (not_lt.mpr this)
      have hmax1 : ∀ t < iter.start.val + 1, s1.val[t]! ≤ s1.val[iter.start.val + 1]! := by
        intro t ht
        rw [hsw.snd]
        by_cases htj : t = iter.start.val
        · subst htj; rw [hsw.fst, ha', hb']; exact le_of_lt hgt
        · rw [hsw.rest t htj (by omega)]; exact hmax t (by omega)
      have hlen1' : ({ slice := s1 } : alloc.vec.Vec U32).length = v.length := hlen1
      step with bubble_sort_loop0_loop0_spec iter1 { slice := s1 } m as ⟨ v2, hlen2, hperm2, hsorted2 ⟩
      case hsorted => exact hsorted.swapAdj hsw hjm
      case hmax => rw [hiter1]; exact hmax1
      case hbound =>
        intro h t ht
        have hm1 : m - 1 = iter.start.val + 1 := by scalar_tac
        rw [hm1]; exact hmax1 t (by omega)
      exact ⟨by scalar_tac, hperm2.trans (hsw.perm (by scalar_tac)), hsorted2⟩
    next hle =>
      -- `a ≤ b`: no swap, and `v[j + 1]` is a maximum of `v[..=j + 1]`.
      have hmax1 : ∀ t < iter.start.val + 1, v.val[t]! ≤ v.val[iter.start.val + 1]! := by
        have hab : a ≤ b := not_lt.mp hle
        intro t ht
        rw [hb']
        by_cases htj : t = iter.start.val
        · subst htj; rw [ha']; exact hab
        · exact le_trans (hmax t (by omega)) (ha' ▸ hab)
      step with bubble_sort_loop0_loop0_spec iter1 v m as ⟨ v2, hlen2, hperm2, hsorted2 ⟩
      exact ⟨hlen2, hperm2, hsorted2⟩
  · -- End of the pass: `j = n - 1 ≥ m - 1`, so `hbound` applies.
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨ o, iter1, ho, hiter1 ⟩
    subst ho
    simp only [WP.spec_ok]
    exact ⟨by simp, List.Perm.refl _, hsorted.pred (hbound (by scalar_tac))⟩
termination_by iter.end.val - iter.start.val
decreasing_by all_goals scalar_decr_tac

/-- The outer loop, `for _ in 0..n - 1`. Before pass `k = iter.start`, the
elements from position `n - k` on are in their final place; each pass adds
one more. After the `n - 1` passes, `SortedFrom v' 1` holds: `v'` is sorted. -/
@[step]
theorem bubble_sort_loop0_spec (iter : core.ops.range.Range Usize)
    (v : alloc.vec.Vec U32) (n : Usize)
    (hn : n.val = v.length) (hend : iter.end.val + 1 = n.val)
    (hstart : iter.start.val ≤ iter.end.val)
    (hsorted : SortedFrom v.val (n.val - iter.start.val)) :
    bubble_sort_loop0 iter v n ⦃ v' =>
      v'.length = v.length ∧ v'.val.Perm v.val ∧ SortedFrom v'.val 1 ⦄ := by
  unfold bubble_sort_loop0
  by_cases hlt : iter.start.val < iter.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨ o, iter1, ho, hiter1, hend1 ⟩
    subst ho
    simp only
    step as ⟨ e, he ⟩
    step with bubble_sort_loop0_loop0_spec { start := 0#usize, «end» := e } v
      (n.val - iter.start.val) as ⟨ v1, hlen1, hperm1, hsorted1 ⟩
    step with bubble_sort_loop0_spec iter1 v1 n as ⟨ v2, hlen2, hperm2, hsorted2 ⟩
    exact ⟨by scalar_tac, hperm2.trans hperm1, hsorted2⟩
  · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨ o, iter1, ho, hiter1 ⟩
    subst ho
    simp only [WP.spec_ok]
    have : n.val - iter.start.val = 1 := by scalar_tac
    exact ⟨by simp, List.Perm.refl _, this ▸ hsorted⟩
termination_by iter.end.val - iter.start.val
decreasing_by scalar_decr_tac

theorem bubble_sort_spec : BubbleSortSpec := by
  intro v
  unfold bubble_sort
  dsimp only
  split
  next hn =>
    step as ⟨ e, he ⟩
    step with bubble_sort_loop0_spec as ⟨ r, hlen, hperm, hsorted ⟩
    case hsorted => simpa using sortedFrom_length v.val
    exact ⟨hsorted.pairwise, hperm⟩
  next hn =>
    -- `v` is empty.
    simp only [WP.spec_ok]
    have : v.val = [] := List.eq_nil_of_length_eq_zero (by scalar_tac)
    simp [this]

/-! ## `open_and_sort`

`open_and_sort` calls Rust library functions that Aeneas does not translate.
`Code/FunsExternal.lean` models them, and `step` cannot see through these
models: the proofs unfold them.

The specifications parse the words with `List.mapM` in the monad `Except`,
which stops at the first error. Lean has no `simp` lemmas to compute in
`Except`: here they are. -/

@[local simp] theorem except_pure {ε α : Type _} (a : α) :
    (pure a : Except ε α) = .ok a := rfl

@[local simp] theorem except_ok_bind {ε α β : Type _} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

@[local simp] theorem except_error_bind {ε α β : Type _} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = .error e := rfl

/-- The `for` loop of `open_and_sort`, where `ws` are the words not parsed yet
and `v` the numbers parsed so far. Its invariant: `v` has room for the numbers
of all the words (`hlen`).

It parses the words until one is not a `u32`. If they all are, it returns the
numbers parsed, sorted. The proof is by well-founded recursion on the number
of words left. -/
theorem open_and_sort_loop_spec (ws : List Str) (v : alloc.vec.Vec U32)
    (hlen : v.length + ws.length ≤ Usize.max) :
    open_and_sort_loop ws v ⦃ r =>
      match ws.mapM Model.parseU32 with
      | .error _ => r = .Err .ParseError
      | .ok ns => ∃ w, r = .Ok w ∧ w.val.Pairwise (· ≤ ·) ∧ w.val.Perm (v.val ++ ns) ⦄ := by
  unfold open_and_sort_loop
  cases ws with
  | nil =>
    simp only [core.str.iter.SplitWhitespace.Insts.CoreIterTraitsIteratorIteratorSharedAStr.next,
      bind_ok]
    step with bubble_sort_spec v as ⟨ w, hw, hperm ⟩
    simp only [List.mapM_nil]
    exact ⟨w, rfl, hw, by simpa using hperm⟩
  | cons w ws =>
    simp only [core.str.iter.SplitWhitespace.Insts.CoreIterTraitsIteratorIteratorSharedAStr.next,
      bind_ok, core.str.Str.parse, U32.Insts.CoreStrTraitsFromStrParseIntError.from_str,
      uncurry_apply_pair]
    cases hp : Model.parseU32 w with
    | error e =>
      -- `w` is not a `u32`: `?` returns `Err(ParseError)`.
      simp only [core.result.Result.map_err,
        open_and_sort.closure_1.Insts.CoreOpsFunctionFnOnceTupleParseIntErrorSortFileError.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      simp [List.mapM_cons, hp]
    | ok n =>
      -- `w` is the `u32` `n`: push it, then parse the other words.
      simp only [core.result.Result.map_err, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      have hvlen : v.val.length < Usize.max := by simp at hlen; scalar_tac
      step as ⟨ v1, hv1 ⟩
      step with open_and_sort_loop_spec ws v1 as ⟨ r, hr ⟩
      case hlen =>
        have := congrArg List.length hv1
        simp only [List.length_append, List.length_cons, List.length_nil] at this hlen
        scalar_tac
      -- The numbers of `w :: ws` are `n` followed by those of `ws`.
      cases hws : ws.mapM Model.parseU32 with
      | error e =>
        simp only [hws] at hr
        simp [List.mapM_cons, hp, hws, hr]
      | ok ns =>
        simp only [hws] at hr
        obtain ⟨u, hu, hsorted, hperm⟩ := hr
        simp only [List.mapM_cons, hp, hws, except_ok_bind, except_pure]
        refine ⟨u, hu, hsorted, ?_⟩
        rw [hv1] at hperm
        simpa using hperm
termination_by ws.length

/-- A `str` has at most as many words as bytes, and its bytes fit in memory:
so the loop's invariant holds at the start. -/
theorem open_and_sort_spec : OpenAndSortSpec := by
  intro filename
  unfold open_and_sort
  simp only [std.fs.read_to_string, Shared0T.Insts.CoreConvertAsRef.as_ref,
    std.path.Path.Insts.CoreConvertAsRefPath.as_ref, bind_ok]
  cases hc : Model.readToString filename with
  | Err e =>
    -- The file cannot be read: `?` returns `Err(FileOpen)`.
    simp only [core.result.Result.map_err, bind_ok, bind_tc_ok,
      open_and_sort.closure.Insts.CoreOpsFunctionFnOnceTupleErrorSortFileError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, WP.spec_ok]
  | Ok content =>
    -- The file contains `content`: parse its words.
    simp only [core.result.Result.map_err, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, core.str.Str.split_whitespace]
    -- There are at most as many words as bytes: `step` proves the loop's
    -- invariant from it.
    have hwords := (Model.splitWhitespace (Model.deref content)).property
    step with open_and_sort_loop_spec (Model.splitWhitespace (Model.deref content)).val
      (alloc.vec.Vec.new U32) as ⟨ r, hr ⟩
    -- The postconditions are the same, but their `match`es are compiled to
    -- different functions: reduce both.
    revert hr
    cases (Model.splitWhitespace (Model.deref content)).val.mapM Model.parseU32 <;> simp

end lean_proof_exampl
