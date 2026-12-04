use lean_proof_exampl::binary_search;

fn main() {
    let primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29];
    for x in [13, 14] {
        match binary_search(&primes, x) {
            Some(i) => println!("{x} is at index {i} of {primes:?}"),
            None => println!("{x} is not in {primes:?}"),
        }
    }
}
