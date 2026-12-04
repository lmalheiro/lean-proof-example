# Rust --Charon--> LLBC --Aeneas--> Lean model --Lean--> checked proofs
#
#   make setup    install Charon + Aeneas into .tools/ and their Rust nightly
#   make extract  regenerate proofs/LeanProofExampl/Code/ from src/lib.rs
#   make verify   check the proofs (needs only Lean)
#   make test     run the Rust tests
#   make          test + extract + verify

TOOLS := .tools/aeneas
LLBC  := target/lean_proof_exampl.llbc

.PHONY: all setup test extract verify clean

all: test extract verify

setup:
	./scripts/setup.sh

test:
	cargo test

# Rust -> LLBC (Charon's intermediate representation). `--lib` skips main.rs.
$(LLBC): src/lib.rs Cargo.toml | $(TOOLS)/VERSION
	$(TOOLS)/charon cargo --preset=aeneas --dest-file $@ -- --lib

# LLBC -> Lean. `-loops-to-rec` turns each loop into a recursive function,
# whose specification is then proved by well-founded recursion.
extract: $(LLBC)
	$(TOOLS)/aeneas -backend lean -loops-to-rec -split-files \
	  -dest proofs -subdir LeanProofExampl/Code $(LLBC)

verify:
	cd proofs && lake exe cache get && lake build

$(TOOLS)/VERSION:
	@echo "Charon and Aeneas are not installed: run 'make setup' first." >&2
	@exit 1

clean:
	rm -f $(LLBC)
