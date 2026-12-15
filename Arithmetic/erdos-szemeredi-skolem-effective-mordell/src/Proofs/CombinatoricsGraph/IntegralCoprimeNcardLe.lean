module
public import Proofs.WittSubspace.IntegralPrimeNcardAbs
public import Proofs.CombinatoricsGraph.IntegralAbsLeCoeff
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial AbcStatement Arithmetic2.V.EffectiveForm Corollaries.CoreArithmeticNs1128 Corollaries.Curves

private lemma coprime_ncard_le_of_coeff_lem_2 {G : ℕ → ℕ} (hsum : IsCoprimeNcardCoeffExistsPred G) {n : ℕ} (hn : 3 ≤ n) {φ : ℤ[X]} {H : ℕ}
    {m : ℤ} (hsq : IsNatDegEqPred n (φ.map (Int.castRingHom ℚ))) (hH : ∀ i, |φ.coeff i| ≤ H)
    (hm : (((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) : ℕ) : ℤ) < |m|) :
    {p : ℤ × ℤ | mvpolyPolyDef_66 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ G (n + 2 * n) := by
  by_contra hlt
  rw [not_le] at hlt
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [abs_zero] at hm
    exact (hm.trans_le' (by positivity)).false
  obtain ⟨p, hp, h_step_hyp_47216⟩ := hsum n hn (2 * n) φ H m _ hsq hH hm0 (fun p hp => hp) hlt
  obtain ⟨core_arithmetic_eq_lem_15176, -⟩ := hp
  have hbound := abs_le_of_coeff_lem_2 n φ H hH p.1 p.2
  rw [core_arithmetic_eq_lem_15176] at hbound
  have hpos : 0 < |m| := abs_pos.mpr hm0
  have h_ne_zero_hyp_280 : (0 : ℤ) ≤ H := by positivity
  have prop_fld_1538 : 0 ≤ max |p.1| |p.2| := (abs_nonneg _).trans (le_max_left _ _)
  have h1 : |m| * |m| ≤ ((n + 1) * H * max |p.1| |p.2| ^ n) * ((n + 1) * H * max |p.1| |p.2| ^ n) :=
    mul_le_mul hbound hbound hpos.le (hpos.le.trans hbound)
  have h2 : ((n + 1) * H * max |p.1| |p.2| ^ n) * ((n + 1) * H * max |p.1| |p.2| ^ n) =
      (n + 1) ^ 2 * H ^ 2 * max |p.1| |p.2| ^ (2 * n) := by
    rw [mul_comm 2 n, pow_mul]; ring
  have h3 : (n + 1 : ℤ) ^ 2 * H ^ 2 * max |p.1| |p.2| ^ (2 * n) ≤
      (n + 1) ^ 2 * H ^ 2 * (G (n + 2 * n) * H ^ G (n + 2 * n) * |m|) := by
    gcongr
  have h_eq_hyp_322 : |m| ≤ (((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) : ℕ) : ℤ) := by
    refine le_of_mul_le_mul_right ?_ hpos
    calc |m| * |m| ≤ (n + 1 : ℤ) ^ 2 * H ^ 2 * (G (n + 2 * n) * H ^ G (n + 2 * n) * |m|) := h1.trans (h2 ▸ h3)
      _ = (((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) : ℕ) : ℤ) * |m| := by push_cast; ring
  exact absurd hm (not_lt.mpr h_eq_hyp_322)

private lemma coprime_ncard_le_of_coeff_lem {G : ℕ → ℕ} (hsum : IsCoprimeNcardCoeffExistsPred G) {n : ℕ} (hn : 3 ≤ n) {φ : ℤ[X]} {H : ℕ}
    {m : ℤ} (hsq : IsNatDegEqPred n (φ.map (Int.castRingHom ℚ))) (hH : ∀ i, |φ.coeff i| ≤ H) (hm : m ≠ 0)
    (K : ℕ) (hK : |m| ≤ K) :
    {p : ℤ × ℤ | mvpolyPolyDef_66 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤
      ((G (n + 1) + (2 * (G (n + 1) * H ^ G (n + 1) * K) + 1) ^ 2 : ℕ) : ℕ∞) := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = G (n + 1) * H ^ G (n + 1) * K := ⟨_, rfl⟩
  rw [← hB]
  set S := {p : ℤ × ℤ | mvpolyPolyDef_66 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}
  set T := {p : ℤ × ℤ | (B : ℤ) < max |p.1| |p.2|}
  have h_eq_hyp_6426 : (S ∩ T).encard ≤ G (n + 1) := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨p, hp, h_step_hyp_47216⟩ := hsum n hn 1 φ H m _ hsq hH hm (fun p hp => hp.1) hlt
    rw [pow_one] at h_step_hyp_47216
    have hle : (G (n + 1) : ℤ) * H ^ G (n + 1) * |m| ≤ B := by
      rw [hB]
      push_cast
      gcongr
    exact absurd hp.2 (not_lt.mpr (h_step_hyp_47216.trans hle))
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
  exact add_le_add h_eq_hyp_6426 hdiff

private lemma prime_exists_lem {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {n b : ℕ} (hn : n ≤ b) :
    2 * n + 2 ≤ G^[2] b ∧ G (n + 1) ≤ G^[2] b ∧ G (n + 2 * n) ≤ G^[3] b ∧
      (n + 1) ^ 2 * G (n + 2 * n) ≤ G^[4] b ∧ G (n + 2 * n) + 2 ≤ G^[4] b := by
  have h0 : n ≤ G^[0] b := hn
  have h2 : 2 ≤ G^[1] b := (Nat.le_add_left 2 b).trans (hG.witt_subspace_le_lem_236 b)
  have hn1 : n + 1 ≤ G^[1] b := (Nat.add_le_add_right hn 1).trans (hG.artin_galois_le_lem_3310 1 b)
  have h2n : 2 * n ≤ G^[1] b := (by omega : 2 * n ≤ n + n).trans (hG.log_le_lem_14 h0 h0)
  have h_step_hyp_31410 : n + 2 * n ≤ G^[2] b := hG.log_le_lem_14 (hG.up h0 (by norm_num)) h2n
  have hsq : (n + 1) ^ 2 ≤ G^[2] b := hG.artin_galois_le_of_nat_deg_lem hn1 h2
  have hN : G (n + 2 * n) ≤ G^[3] b := hG.abelian_heights_le_lem_2 h_step_hyp_31410
  exact ⟨hG.log_le_lem_14 h2n h2, hG.abelian_heights_le_lem_2 hn1, hN, hG.tensor_liouville_le_lem_8 (hG.up hsq (by norm_num)) hN,
    hG.log_le_lem_14 hN (hG.up h2 (by norm_num))⟩

theorem combinatorics_graph_eq_lem_5176 : IsWittSubspaceEqPred498 := by
  intro G G' hGG' hsum n hn φ H m hsq hH
  have hG := hGG'.1
  constructor
  ·
    obtain ⟨h2n, hN1, hN, h_sqrt_le_hyp_88, hN2⟩ := prime_exists_lem hG (Nat.le_add_right n H)
    have h_step_hyp_60686 : H ≤ G^[0] (n + H) := Nat.le_add_left H n
    have h2 : 2 ≤ G^[1] (n + H) := (Nat.le_add_left 2 _).trans (hG.witt_subspace_le_lem_236 _)
    have h_step_hyp_59854 : H ^ G (n + 1) ≤ G^[3] (n + H) := hG.artin_galois_le_of_nat_deg_lem (hG.up h_step_hyp_60686 (by norm_num)) hN1
    have hHN : H ^ (G (n + 2 * n) + 2) ≤ G^[5] (n + H) := hG.artin_galois_le_of_nat_deg_lem (hG.up h_step_hyp_60686 (by norm_num)) hN2
    have hK : (n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) ≤ G^[6] (n + H) :=
      hG.tensor_liouville_le_lem_8 (hG.up h_sqrt_le_hyp_88 (by norm_num)) hHN
    have hA : G (n + 1) * H ^ G (n + 1) ≤ G^[4] (n + H) := hG.tensor_liouville_le_lem_8 (hG.up hN1 (by norm_num)) h_step_hyp_59854
    have hB : G (n + 1) * H ^ G (n + 1) * ((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2)) ≤
        G^[7] (n + H) := hG.tensor_liouville_le_lem_8 (hG.up hA (by norm_num)) hK
    have h2B := hG.tensor_liouville_le_lem_8 (hG.up h2 (by norm_num)) hB
    have h_le_hyp_11518 := hG.log_le_lem_14 h2B (hG.up ((by norm_num : 1 ≤ 2).trans h2) (by norm_num))
    have h_eq_hyp_5644 := hG.artin_galois_le_of_nat_deg_lem h_le_hyp_11518 (hG.up h2 (by norm_num))
    have h_le_hyp_7034 := hG.log_le_lem_14 (hG.up hN1 (by norm_num)) h_eq_hyp_5644
    rcases eq_or_ne m 0 with rfl | hm0
    · exact (coprime_ncard_abs_eq_zero_lem n φ hsq).trans (by exact_mod_cast hGG'.le h2n (by norm_num))
    by_cases h_eq_hyp_6070 : (((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) : ℕ) : ℤ) < |m|
    · exact (coprime_ncard_le_of_coeff_lem_2 hsum hn hsq hH h_eq_hyp_6070).trans (by exact_mod_cast hGG'.le hN (by norm_num))
    · rw [not_lt] at h_eq_hyp_6070
      exact (coprime_ncard_le_of_coeff_lem hsum hn hsq hH hm0 _ h_eq_hyp_6070).trans (by exact_mod_cast hGG'.le h_le_hyp_7034 (by norm_num))
  ·
    intro h_eq_hyp_6070
    obtain ⟨-, -, hN, h_sqrt_le_hyp_88, hN2⟩ := prime_exists_lem hG (le_refl n)
    have hle : (n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) ≤ G' n * H ^ G' n := by
      rcases Nat.eq_zero_or_pos H with rfl | h_norm_lt_hyp_74
      · simp
      · exact Nat.mul_le_mul (hGG'.le h_sqrt_le_hyp_88 (by norm_num)) (Nat.pow_le_pow_right h_norm_lt_hyp_74 (hGG'.le hN2 (by norm_num)))
    have hlt : (((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) : ℕ) : ℤ) < |m| :=
      lt_of_le_of_lt (by exact_mod_cast hle) h_eq_hyp_6070
    exact (coprime_ncard_le_of_coeff_lem_2 hsum hn hsq hH hlt).trans (by exact_mod_cast hGG'.le hN (by norm_num))

end Corollaries.Integral
