import OddSlot

open Finset

namespace Erdos635

abbrev exponent (x : ℕ) := x.factorization 2
abbrev oddPart (x : ℕ) := ordCompl[2] x

private theorem split_mul (x : ℕ) : 2^(exponent x)*oddPart x = x :=
  Nat.ordProj_mul_ordCompl_eq_self x 2

private theorem odd_part_odd {x : ℕ} (hx : 0 < x) :
    oddPart x % 2 = 1 := by
  have hn := Nat.not_dvd_ordCompl Nat.prime_two hx.ne'
  have hd : ¬ 2 ∣ oddPart x := hn
  omega

private def odds (n : ℕ) : Finset ℕ :=
  (range ((n+1)/2)).image (fun j => 2*j+1)

private theorem mem_odds {x n : ℕ} : x ∈ odds n ↔ 1 ≤ x ∧ x ≤ n ∧ x%2 = 1 := by
  rw [odds, mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩
    have := mem_range.mp hj
    omega
  · intro h
    exact ⟨x/2, mem_range.mpr (by omega), by omega⟩

private theorem odds_card (n : ℕ) : (odds n).card = (n+1)/2 := by
  rw [odds, card_image_of_injective _ (by intro a b h; dsimp at h; omega), card_range]

private def slot (x : ℕ) : ℕ ⊕ ℕ :=
  if x%2 = 1 then .inl x
  else if oddPart x = 1 then .inr ((exponent x - 1)/2)
  else .inl ((2^(exponent x)-1)*oddPart x)

private theorem lower_odd_slot {x : ℕ} (hx : 0 < x) (he : x%2 ≠ 1)
    (hd : oddPart x ≠ 1) :
    let z := (2^(exponent x)-1)*oddPart x
    z%2 = 1 ∧ 1 ≤ z ∧ z + 2 ≤ x ∧ x-z ∣ x := by
  let k := exponent x
  let d := oddPart x
  have ho : d%2=1 := odd_part_odd hx
  have hk : 0 < k := Nat.prime_two.factorization_pos_of_dvd hx.ne' (by omega)
  have ha : 2 ≤ (2:ℕ)^k := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr hk
  have hA : (2^k-1)*d+d = 2^k*d := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have hmul : (2^k-1)*d + d = x := hA.trans (split_mul x)
  have hg : x-(2^k-1)*d = d := by omega
  have hp : 0 < (2^k-1)*d := Nat.mul_pos (by omega) (by omega)
  change ((2^k-1)*d)%2 = 1 ∧ 1 ≤ (2^k-1)*d ∧ (2^k-1)*d+2 ≤ x ∧ _
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [hg, ← split_mul x]
  exact dvd_mul_left _ _

private theorem slot_in_range {x n : ℕ} (hx : 1 ≤ x) (hn : x ≤ n) :
    slot x ∈ (odds n).disjSum (range ((Nat.log 2 n+1)/2)) := by
  unfold slot
  split
  · next ho => exact inl_mem_disjSum.mpr (mem_odds.mpr ⟨hx, hn, ho⟩)
  · next ho =>
    split
    · next hd =>
      have he : 2^(exponent x) = x := by simpa [hd] using split_mul x
      have hepos : 0 < exponent x := Nat.prime_two.factorization_pos_of_dvd (by omega) (by omega)
      have hek : exponent x ≤ Nat.log 2 n :=
        (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (he.trans_le hn)
      exact inr_mem_disjSum.mpr (mem_range.mpr (by omega))
    · next hd =>
      obtain ⟨h1,h2,h3,_⟩ := lower_odd_slot hx ho hd
      exact inl_mem_disjSum.mpr (mem_odds.mpr ⟨h2, by omega, h1⟩)

/-- The Erdős count is an upper bound for any allowed set whose non-power even
entries have exponents in a set of layers with the indicated divisibilities. -/
theorem restricted_card_le {n : ℕ} {s : Finset ℕ} (hs : s ⊆ Icc 1 n)
    (valid : avoidsDividingGaps s)
    (layers : ∀ x ∈ s, ∀ y ∈ s, x%2 ≠ 1 → y%2 ≠ 1 →
      oddPart x ≠ 1 → oddPart y ≠ 1 →
      (2^(exponent x)-1)*oddPart x = (2^(exponent y)-1)*oddPart y →
      exponent x < exponent y → exponent y-exponent x ∣ exponent x) :
    s.card ≤ (n+1)/2 + (Nat.log 2 n+1)/2 := by
  let slots := (odds n).disjSum (range ((Nat.log 2 n+1)/2))
  suffices h : s.card ≤ slots.card by
    simpa [slots, odds_card] using h
  apply card_le_card_of_injOn slot (t := slots)
  · intro x hx
    obtain ⟨h1,h2⟩ := mem_Icc.mp (hs hx)
    exact slot_in_range h1 h2
  · have power_pair {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s) (hxodd : x%2 ≠ 1) (hyodd : y%2 ≠ 1)
        (hp : oddPart x = 1) (hq : oddPart y = 1)
        (h : (exponent x-1)/2 = (exponent y-1)/2) : x = y := by
      have px : 2^(exponent x) = x := by simpa [hp] using split_mul x
      have py : 2^(exponent y) = y := by simpa [hq] using split_mul y
      have hx0 : x ≠ 0 := by have := (mem_Icc.mp (hs hx)).1; omega
      have hy0 : y ≠ 0 := by have := (mem_Icc.mp (hs hy)).1; omega
      have hxp : 0 < exponent x := Nat.prime_two.factorization_pos_of_dvd hx0 (by omega)
      have hyp : 0 < exponent y := Nat.prime_two.factorization_pos_of_dvd hy0 (by omega)
      have adjacent (a b : ℕ) (ha : 0 < a) (hb : b = a+1) :
          2 ≤ (2:ℕ)^b - 2^a ∧ (2:ℕ)^b - 2^a ∣ 2^b := by
        rw [hb,pow_succ]
        have hle : 2 ≤ (2:ℕ)^a := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr ha
        have he : (2:ℕ)^a*2-2^a = 2^a := by omega
        rw [he]
        exact ⟨hle, dvd_mul_right _ _⟩
      rcases lt_trichotomy (exponent x) (exponent y) with hlt | heq | hgt
      · obtain ⟨h1,h2⟩ := adjacent _ _ hxp (by omega : exponent y = exponent x+1)
        rw [px,py] at h1 h2
        exact (valid x hx y hy h1 h2).elim
      · rw [← px,← py,heq]
      · obtain ⟨h1,h2⟩ := adjacent _ _ hyp (by omega : exponent x = exponent y+1)
        rw [px,py] at h1 h2
        exact (valid y hy x hx h1 h2).elim
    have even_pair {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s) (hxodd : x%2 ≠ 1) (hyodd : y%2 ≠ 1)
        (hp : oddPart x ≠ 1) (hq : oddPart y ≠ 1)
        (h : (2^(exponent x)-1)*oddPart x = (2^(exponent y)-1)*oddPart y) : x = y := by
      have hxpos := (mem_Icc.mp (hs hx)).1
      have hypos := (mem_Icc.mp (hs hy)).1
      have hxp : 0 < exponent x := Nat.prime_two.factorization_pos_of_dvd (by omega) (by omega)
      have hyp : 0 < exponent y := Nat.prime_two.factorization_pos_of_dvd (by omega) (by omega)
      rcases lt_trichotomy (exponent x) (exponent y) with hlt | heq | hgt
      · obtain ⟨h1,h2⟩ := same_slot_iff hxp hlt (odd_part_odd hxpos) (odd_part_odd hypos) h
        have hg : 2 ≤ x-y := by rw [split_mul x,split_mul y] at h1; omega
        have hd := h2.mpr (layers x hx y hy hxodd hyodd hp hq h hlt)
        rw [split_mul x,split_mul y] at hd
        exact (valid y hy x hx hg hd).elim
      · have hle : 2 ≤ (2:ℕ)^(exponent y) :=
          (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr hyp
        simp only [heq] at h
        have hd := Nat.eq_of_mul_eq_mul_left (by omega : 0 < (2:ℕ)^(exponent y)-1) h
        rw [← split_mul x,← split_mul y,heq,hd]
      · obtain ⟨h1,h2⟩ := same_slot_iff hyp hgt (odd_part_odd hypos) (odd_part_odd hxpos) h.symm
        have hg : 2 ≤ y-x := by rw [split_mul x,split_mul y] at h1; omega
        have hd := h2.mpr (layers y hy x hx hyodd hxodd hq hp h.symm hgt)
        rw [split_mul x,split_mul y] at hd
        exact (valid x hx y hy hg hd).elim
    intro x hx y hy eq
    by_cases hxodd : x%2 = 1 <;> by_cases hyodd : y%2 = 1
    · simpa [slot, hxodd, hyodd] using eq
    · by_cases hyone : oddPart y = 1
      · simp [slot, hxodd, hyodd, hyone] at eq
      · have pos := (mem_Icc.mp (hs hy)).1
        obtain ⟨_,_,hg,hd⟩ := lower_odd_slot pos hyodd hyone
        have e : x = (2^(exponent y)-1)*oddPart y := by
          simpa [slot, hxodd, hyodd, hyone] using eq
        rw [← e] at hg hd
        exact (valid x hx y hy (by omega) hd).elim
    · by_cases hxone : oddPart x = 1
      · simp [slot, hxodd, hyodd, hxone] at eq
      · have pos := (mem_Icc.mp (hs hx)).1
        obtain ⟨_,_,hg,hd⟩ := lower_odd_slot pos hxodd hxone
        have e : (2^(exponent x)-1)*oddPart x = y := by
          simpa [slot, hxodd, hyodd, hxone] using eq
        rw [e] at hg hd
        exact (valid y hy x hx (by omega) hd).elim
    · by_cases hxone : oddPart x = 1 <;> by_cases hyone : oddPart y = 1
      · exact power_pair hx hy hxodd hyodd hxone hyone (by simpa [slot, hxodd, hyodd, hxone, hyone] using eq)
      · simp [slot, hxodd, hyodd, hxone, hyone] at eq
      · simp [slot, hxodd, hyodd, hxone, hyone] at eq
      · exact even_pair hx hy hxodd hyodd hxone hyone (by simpa [slot, hxodd, hyodd, hxone, hyone] using eq)

theorem adjacent_layers_bound {n k : ℕ} {s : Finset ℕ} (hs : s ⊆ Icc 1 n)
    (valid : avoidsDividingGaps s)
    (layers : ∀ x ∈ s, x%2 ≠ 1 → oddPart x ≠ 1 → exponent x = k ∨ exponent x = k+1) :
    s.card ≤ (n+1)/2 + (Nat.log 2 n+1)/2 := by
  apply restricted_card_le hs valid
  intro x hx y hy hxe hye hxnp hynp _ hlt
  have hxe' := layers x hx hxe hxnp
  have hye' := layers y hy hye hynp
  have h : exponent y-exponent x = 1 := by omega
  simp [h]

theorem three_layers_bound {n k : ℕ} {s : Finset ℕ} (hk : 2 ∣ k)
    (hs : s ⊆ Icc 1 n) (valid : avoidsDividingGaps s)
    (layers : ∀ x ∈ s, x%2 ≠ 1 → oddPart x ≠ 1 → k ≤ exponent x ∧ exponent x ≤ k+2) :
    s.card ≤ (n+1)/2 + (Nat.log 2 n+1)/2 := by
  apply restricted_card_le hs valid
  intro x hx y hy hxe hye hxnp hynp _ hlt
  have hxe' := layers x hx hxe hxnp
  have hye' := layers y hy hye hynp
  have h : exponent y-exponent x = 1 ∨
      (exponent y-exponent x = 2 ∧ exponent x = k) := by omega
  rcases h with h | ⟨h,h'⟩
  · rw [h]
    exact one_dvd _
  · rwa [h,h']

/-- Four nonconsecutive layers work, as do all positive dilations of them. -/
theorem four_layers_bound {n k : ℕ} {s : Finset ℕ} (hk : 0 < k)
    (hs : s ⊆ Icc 1 n) (valid : avoidsDividingGaps s)
    (layers : ∀ x ∈ s, x%2 ≠ 1 → oddPart x ≠ 1 →
      ∃ e ∈ ({6,8,9,12} : Finset ℕ), exponent x = k*e) :
    s.card ≤ (n+1)/2 + (Nat.log 2 n+1)/2 := by
  apply restricted_card_le hs valid
  intro x hx y hy hxe hye hxnp hynp _ hlt
  obtain ⟨a,ha,hxa⟩ := layers x hx hxe hxnp
  obtain ⟨b,hb,hyb⟩ := layers y hy hye hynp
  rw [hxa,hyb] at hlt ⊢
  have hab : a < b := (Nat.mul_lt_mul_left hk).mp hlt
  have base : ∀ a b : Fin 13, a.val ∈ ({6,8,9,12} : Finset ℕ) →
      b.val ∈ ({6,8,9,12} : Finset ℕ) → a.val < b.val → b.val-a.val ∣ a.val := by
    decide
  have ha' : a < 13 := by simp at ha; omega
  have hb' : b < 13 := by simp at hb; omega
  rw [← Nat.mul_sub_left_distrib]
  exact Nat.mul_dvd_mul_left k (base ⟨a,ha'⟩ ⟨b,hb'⟩ ha hb hab)

/-- Every relevant slot collision below 42 is between conflicting integers.
The threshold for this particular choice of slots is sharp. -/
theorem collisions_before_42 {k l d e : ℕ} (hk : 0 < k) (hkl : k < l)
    (hd : d%2 = 1) (he : e%2 = 1) (hne : 1 < e)
    (hz : (2^k-1)*d = (2^l-1)*e) (hx : 2^k*d < 42) : l-k ∣ k := by
  have hy := (same_slot_iff hk hkl hd he hz).1
  have hle : l ≤ 3 := by
    by_contra! hbig
    have hpow : 16 ≤ (2 : ℕ)^l :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr hbig
    have hlow : 16*3 ≤ 2^l*e := Nat.mul_le_mul hpow (by omega)
    omega
  have hf : l-k = 1 ∨ (k=1 ∧ l=3) := by omega
  rcases hf with h | ⟨rfl,rfl⟩
  · rw [h]
    exact one_dvd _
  · norm_num at hz hx
    omega

theorem below_42_card_le {n : ℕ} (hn : n < 42) {s : Finset ℕ} (hs : s ⊆ Icc 1 n)
    (valid : avoidsDividingGaps s) : s.card ≤ (n+1)/2 + (Nat.log 2 n+1)/2 := by
  apply restricted_card_le hs valid
  intro x hx y hy hxe _ _ hynp hsz hlt
  have hx0 := (mem_Icc.mp (hs hx)).1
  have hy0 := (mem_Icc.mp (hs hy)).1
  have hxp := Nat.prime_two.factorization_pos_of_dvd (by omega : x ≠ 0) (by omega : 2 ∣ x)
  have hxn := (mem_Icc.mp (hs hx)).2
  have hygt : 1 < oddPart y := by
    have hodd := odd_part_odd hy0
    omega
  have hxlt : (2:ℕ)^(exponent x)*oddPart x < 42 := by
    rw [split_mul x]
    exact hxn.trans_lt hn
  exact collisions_before_42 hxp hlt (odd_part_odd hx0) (odd_part_odd hy0) hygt hsz hxlt

theorem slot_failure_at_42 :
    avoidsDividingGaps ({24,42} : Finset ℕ) ∧ slot 24 = slot 42 := by
  constructor
  · intro x hx y hy
    simp at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  · have valuation (k d : ℕ) (h : ¬ 2 ∣ d) (hd : d ≠ 0) : exponent (2^k*d) = k := by
      change ((2^k*d : ℕ).factorization 2) = k
      rw [Nat.factorization_mul (by positivity : (2:ℕ)^k ≠ 0) hd, Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self Nat.prime_two,
        Nat.factorization_eq_zero_of_not_dvd h]
      simp
    have h24 : exponent 24 = 3 := valuation 3 3 (by decide) (by decide)
    have h42 : exponent 42 = 1 := valuation 1 21 (by decide) (by decide)
    have g24 : oddPart 24 = 3 := by
      change 24 / 2^(exponent 24) = 3
      rw [h24]
      decide
    have g42 : oddPart 42 = 21 := by
      change 42 / 2^(exponent 42) = 21
      rw [h42]
      decide
    rw [slot,slot,h24,h42,g24,g42]
    decide

#print axioms restricted_card_le
#print axioms adjacent_layers_bound
#print axioms three_layers_bound
#print axioms four_layers_bound
#print axioms below_42_card_le
#print axioms slot_failure_at_42

end Erdos635
