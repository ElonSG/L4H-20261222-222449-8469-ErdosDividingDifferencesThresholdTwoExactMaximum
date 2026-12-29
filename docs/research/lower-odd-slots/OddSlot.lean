import Mathlib
import Target

namespace Erdos635

private theorem mersenne_dvd_iff (g k : ℕ) :
    (2^g-1 : ℕ) ∣ 2^k-1 ↔ g ∣ k := by
  rw [← Nat.gcd_eq_left_iff_dvd, Nat.pow_sub_one_gcd_pow_sub_one, ← Nat.gcd_eq_left_iff_dvd]
  constructor
  · intro h
    have hp := Nat.one_le_pow (g.gcd k) 2 (by decide)
    have hq := Nat.one_le_pow g 2 (by decide)
    apply (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).injective
    change 2^(g.gcd k) = 2^g
    omega
  · rintro h
    rw [h]

/-- For distinct positive exponents, a collision at the lower odd slot
is a forbidden pair exactly when the exponent gap divides the smaller
exponent. With the common slot fixed, the smaller exponent gives the
larger even number. -/
theorem same_slot_iff {k l d e : ℕ} (hk : 0 < k) (hkl : k < l)
    (hd : d % 2 = 1) (he : e % 2 = 1)
    (hz : (2^k-1)*d = (2^l-1)*e) :
    2^l*e + 2 ≤ 2^k*d ∧
      ((2^k*d - 2^l*e ∣ 2^k*d) ↔ l-k ∣ k) := by
  let a : ℕ := 2^k
  let b : ℕ := 2^l
  let t : ℕ := 2^(l-k)-1
  change (a-1)*d = (b-1)*e at hz
  change b*e+2 ≤ a*d ∧ ((a*d-b*e ∣ a*d) ↔ l-k ∣ k)
  have ha : 2 ≤ a := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr hk
  have hab : a < b := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hkl
  have h1 : (a-1)*d+d = a*d := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have h2 : (b-1)*e+e = b*e := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have hepos : 0 < e := by omega
  have hde : e < d := by
    by_contra! h
    have hnd : (a-1)*d ≤ (a-1)*e := Nat.mul_le_mul_left _ h
    have hne : (a-1)*e < (b-1)*e := Nat.mul_lt_mul_of_pos_right (by omega) hepos
    omega
  have hx : b*e+2 ≤ a*d := by omega
  have hgap : a*d-b*e = d-e := by omega
  have hb : b = a*2^(l-k) := by
    rw [← pow_add]
    change 2^l = 2^(k+(l-k))
    rw [Nat.add_sub_of_le hkl.le]
  have hbdiff : b-a = a*t := by
    change b-a = a*(2^(l-k)-1)
    rw [hb, Nat.mul_sub_left_distrib, Nat.mul_one]
  have hprod : (a-1)*(a*d-b*e) = a*t*e := by
    rw [hgap, Nat.mul_sub_left_distrib, hz, ← Nat.mul_sub_right_distrib]
    have hp : b-1-(a-1) = b-a := by omega
    rw [hp, hbdiff]
  have hval : (a-1)*(a*d) = a*(b-1)*e := by
    calc
      _ = a*((a-1)*d) := by ring
      _ = _ := by rw [hz]; ring
  refine ⟨hx, ?_⟩
  have hm : l-k ∣ l ↔ l-k ∣ k := by
    constructor
    · intro h
      simpa [Nat.sub_sub_self hkl.le] using Nat.dvd_sub h (dvd_refl (l-k))
    · intro h
      simpa [Nat.add_sub_of_le hkl.le] using Nat.dvd_add h (dvd_refl (l-k))
  have hcancel :
      (a*d-b*e ∣ a*d) ↔ (t ∣ b-1) := by
    rw [← Nat.mul_dvd_mul_iff_left (by omega : 0 < a-1), hprod, hval,
      Nat.mul_dvd_mul_iff_right hepos, Nat.mul_dvd_mul_iff_left (by omega : 0 < a)]
  exact hcancel.trans ((mersenne_dvd_iff (l-k) l).trans hm)

#print axioms same_slot_iff

end Erdos635
