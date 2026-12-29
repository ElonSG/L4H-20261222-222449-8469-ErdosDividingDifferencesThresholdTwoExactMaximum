fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn conflicts(x: u64, y: u64) -> bool {
    let gap = x.abs_diff(y);
    gap >= 2 && x.max(y) % gap == 0
}

fn lower_odd_slot(value: u64) -> Option<u64> {
    let odd_part = value >> value.trailing_zeros();
    (value % 2 == 0 && odd_part > 1).then_some(value - odd_part)
}

fn main() {
    let mut checked = 0;
    let mut conflict_count = 0;
    for k in 1..=12u32 {
        for l in (k + 1)..=12u32 {
            let a = 1u64 << k;
            let b = 1u64 << l;
            let common = (a - 1) * (b - 1) / gcd(a - 1, b - 1);
            for scale in (3..=31).step_by(2) {
                let odd = scale * common;
                let x = a * (odd / (a - 1));
                let y = b * (odd / (b - 1));
                assert!(odd % 2 == 1 && x > y);
                assert!(conflicts(x, odd) && conflicts(y, odd));
                let actual = conflicts(x, y);
                assert_eq!(actual, k % (l - k) == 0);
                checked += 1;
                conflict_count += usize::from(actual);
            }
        }
    }
    assert!(conflicts(60, 48));
    assert!(!conflicts(42, 24));
    let first_failure = (1..=60u64).find_map(|larger| {
        let slot = lower_odd_slot(larger)?;
        (1..larger)
            .find(|&smaller| lower_odd_slot(smaller) == Some(slot) && !conflicts(smaller, larger))
            .map(|smaller| (slot, smaller, larger))
    });
    assert_eq!(first_failure, Some((21, 24, 42)));
    println!("same-slot pairs checked = {checked}, conflicts = {conflict_count}");
    println!("slot=45, values=(60,48), gap=12, conflict=true");
    println!("slot=21, values=(42,24), gap=18, conflict=false");
    println!("first failed slot assignment = {first_failure:?}");
}
