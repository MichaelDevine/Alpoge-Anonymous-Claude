module
public import Proofs.NumberField.NumberFieldPlacePoly27
public import Proofs.NumberField.NumberFieldPolyCoprimeLe
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace AuxNs3019.Integral
open NumberField Height Module Polynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs3019.aux_sym_2892 AuxNs3019.AuxNs6255

private lemma le_of_poly_coeff_lem_17 {G : ℕ → ℕ} (hsum : polyCoeffDef_25 G) {n : ℕ} (hn : 3 ≤ n) {φ : ℤ[X]} {H : ℕ}
    {m : ℤ} (hsq : polyDef_66 n (φ.map (Int.castRingHom ℚ))) (hH : ∀ i, |φ.coeff i| ≤ H)
    (hm : (((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) : ℕ) : ℤ) < |m|) :
    {p : ℤ × ℤ | aux_sym_530 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ G (n + 2 * n) := by
  by_contra hlt
  rw [not_le] at hlt
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [abs_zero] at hm
    exact (hm.trans_le' (by positivity)).false
  obtain ⟨p, hp, h_step_41736⟩ := hsum n hn (2 * n) φ H m _ hsq hH hm0 (fun p hp => hp) hlt
  obtain ⟨aux_sym_6589, -⟩ := hp
  have hbound := le_of_poly_coeff_lem_4 n φ H hH p.1 p.2
  rw [aux_sym_6589] at hbound
  have hpos : 0 < |m| := abs_pos.mpr hm0
  have h_step_8519 : (0 : ℤ) ≤ H := by positivity
  have aux_sym_7333 : 0 ≤ max |p.1| |p.2| := (abs_nonneg _).trans (le_max_left _ _)
  have h1 : |m| * |m| ≤ ((n + 1) * H * max |p.1| |p.2| ^ n) * ((n + 1) * H * max |p.1| |p.2| ^ n) :=
    mul_le_mul hbound hbound hpos.le (hpos.le.trans hbound)
  have h2 : ((n + 1) * H * max |p.1| |p.2| ^ n) * ((n + 1) * H * max |p.1| |p.2| ^ n) =
      (n + 1) ^ 2 * H ^ 2 * max |p.1| |p.2| ^ (2 * n) := by
    rw [mul_comm 2 n, pow_mul]; ring
  have h3 : (n + 1 : ℤ) ^ 2 * H ^ 2 * max |p.1| |p.2| ^ (2 * n) ≤
      (n + 1) ^ 2 * H ^ 2 * (G (n + 2 * n) * H ^ G (n + 2 * n) * |m|) := by
    gcongr
  have h_step_2030 : |m| ≤ (((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) : ℕ) : ℤ) := by
    refine le_of_mul_le_mul_right ?_ hpos
    calc |m| * |m| ≤ (n + 1 : ℤ) ^ 2 * H ^ 2 * (G (n + 2 * n) * H ^ G (n + 2 * n) * |m|) := h1.trans (h2 ▸ h3)
      _ = (((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) : ℕ) : ℤ) * |m| := by push_cast; ring
  exact absurd hm (not_lt.mpr h_step_2030)

private lemma le_of_poly_coeff_lem_6 {G : ℕ → ℕ} (hsum : polyCoeffDef_25 G) {n : ℕ} (hn : 3 ≤ n) {φ : ℤ[X]} {H : ℕ}
    {m : ℤ} (hsq : polyDef_66 n (φ.map (Int.castRingHom ℚ))) (hH : ∀ i, |φ.coeff i| ≤ H) (hm : m ≠ 0)
    (K : ℕ) (hK : |m| ≤ K) :
    {p : ℤ × ℤ | aux_sym_530 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤
      ((G (n + 1) + (2 * (G (n + 1) * H ^ G (n + 1) * K) + 1) ^ 2 : ℕ) : ℕ∞) := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = G (n + 1) * H ^ G (n + 1) * K := ⟨_, rfl⟩
  rw [← hB]
  set S := {p : ℤ × ℤ | aux_sym_530 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}
  set T := {p : ℤ × ℤ | (B : ℤ) < max |p.1| |p.2|}
  have h_step_37040 : (S ∩ T).encard ≤ G (n + 1) := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨p, hp, h_step_41736⟩ := hsum n hn 1 φ H m _ hsq hH hm (fun p hp => hp.1) hlt
    rw [pow_one] at h_step_41736
    have hle : (G (n + 1) : ℤ) * H ^ G (n + 1) * |m| ≤ B := by
      rw [hB]
      push_cast
      gcongr
    exact absurd hp.2 (not_lt.mpr (h_step_41736.trans hle))
  have hsub : S \ T ⊆ ((Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (-(B : ℤ)) B : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    rintro ⟨x, y⟩ ⟨-, hb⟩
    simp only [T, Set.mem_ofPred_eq, not_lt, max_le_iff, abs_le] at hb
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
    exact hb
  have hcard : (Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (-(B : ℤ)) B).card = (2 * B + 1) ^ 2 := by
    have h : (B : ℤ) + 1 - -(B : ℤ) = ((2 * B + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [Finset.card_product, Int.card_Icc, h, Int.toNat_natCast, sq]
  have hdiff : (S \ T).encard ≤ ((2 * B + 1) ^ 2 : ℕ) := by
    refine (Set.encard_le_encard hsub).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard, hcard]
  rw [← Set.encard_sdiff_add_encard_inter S T, add_comm]
  push_cast at hdiff ⊢
  exact add_le_add h_step_37040 hdiff

private lemma aux_lem_11 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {n b : ℕ} (hn : n ≤ b) :
    2 * n + 2 ≤ G^[2] b ∧ G (n + 1) ≤ G^[2] b ∧ G (n + 2 * n) ≤ G^[3] b ∧
      (n + 1) ^ 2 * G (n + 2 * n) ≤ G^[4] b ∧ G (n + 2 * n) + 2 ≤ G^[4] b := by
  have h0 : n ≤ G^[0] b := hn
  have h2 : 2 ≤ G^[1] b := (Nat.le_add_left 2 b).trans (hG.aux_le_lem_2123 b)
  have hn1 : n + 1 ≤ G^[1] b := (Nat.add_le_add_right hn 1).trans (hG.aux_le_lem_9459 1 b)
  have h2n : 2 * n ≤ G^[1] b := (by omega : 2 * n ≤ n + n).trans (hG.aux_sym_266 h0 h0)
  have h_step_27707 : n + 2 * n ≤ G^[2] b := hG.aux_sym_266 (hG.up h0 (by norm_num)) h2n
  have hsq : (n + 1) ^ 2 ≤ G^[2] b := hG.aux_sym_32 hn1 h2
  have hN : G (n + 2 * n) ≤ G^[3] b := hG.aux_le_lem_6 h_step_27707
  exact ⟨hG.aux_sym_266 h2n h2, hG.aux_le_lem_6 hn1, hN, hG.aux_sym_351 (hG.up hsq (by norm_num)) hN,
    hG.aux_sym_266 hN (hG.up h2 (by norm_num))⟩

theorem aux_lem_27350 : auxDef_4244 := by
  intro G G' hGG' hsum n hn φ H m hsq hH
  have hG := hGG'.1
  constructor
  ·
    obtain ⟨h2n, hN1, hN, h_step_39940, hN2⟩ := aux_lem_11 hG (Nat.le_add_right n H)
    have h_step_53716 : H ≤ G^[0] (n + H) := Nat.le_add_left H n
    have h2 : 2 ≤ G^[1] (n + H) := (Nat.le_add_left 2 _).trans (hG.aux_le_lem_2123 _)
    have h_step_52957 : H ^ G (n + 1) ≤ G^[3] (n + H) := hG.aux_sym_32 (hG.up h_step_53716 (by norm_num)) hN1
    have hHN : H ^ (G (n + 2 * n) + 2) ≤ G^[5] (n + H) := hG.aux_sym_32 (hG.up h_step_53716 (by norm_num)) hN2
    have hK : (n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) ≤ G^[6] (n + H) :=
      hG.aux_sym_351 (hG.up h_step_39940 (by norm_num)) hHN
    have hA : G (n + 1) * H ^ G (n + 1) ≤ G^[4] (n + H) := hG.aux_sym_351 (hG.up hN1 (by norm_num)) h_step_52957
    have hB : G (n + 1) * H ^ G (n + 1) * ((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2)) ≤
        G^[7] (n + H) := hG.aux_sym_351 (hG.up hA (by norm_num)) hK
    have h2B := hG.aux_sym_351 (hG.up h2 (by norm_num)) hB
    have h_step_41420 := hG.aux_sym_266 h2B (hG.up ((by norm_num : 1 ≤ 2).trans h2) (by norm_num))
    have h_step_32431 := hG.aux_sym_32 h_step_41420 (hG.up h2 (by norm_num))
    have h_step_25190 := hG.aux_sym_266 (hG.up hN1 (by norm_num)) h_step_32431
    rcases eq_or_ne m 0 with rfl | hm0
    · exact (eq_zero_of_poly_lem_18 n φ hsq).trans (by exact_mod_cast hGG'.le h2n (by norm_num))
    by_cases h_step_34892 : (((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) : ℕ) : ℤ) < |m|
    · exact (le_of_poly_coeff_lem_17 hsum hn hsq hH h_step_34892).trans (by exact_mod_cast hGG'.le hN (by norm_num))
    · rw [not_lt] at h_step_34892
      exact (le_of_poly_coeff_lem_6 hsum hn hsq hH hm0 _ h_step_34892).trans (by exact_mod_cast hGG'.le h_step_25190 (by norm_num))
  ·
    intro h_step_34892
    obtain ⟨-, -, hN, h_step_39940, hN2⟩ := aux_lem_11 hG (le_refl n)
    have hle : (n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) ≤ G' n * H ^ G' n := by
      rcases Nat.eq_zero_or_pos H with rfl | h_step_41758
      · simp
      · exact Nat.mul_le_mul (hGG'.le h_step_39940 (by norm_num)) (Nat.pow_le_pow_right h_step_41758 (hGG'.le hN2 (by norm_num)))
    have hlt : (((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) : ℕ) : ℤ) < |m| :=
      lt_of_le_of_lt (by exact_mod_cast hle) h_step_34892
    exact (le_of_poly_coeff_lem_17 hsum hn hsq hH hlt).trans (by exact_mod_cast hGG'.le hN (by norm_num))

end AuxNs3019.Integral
