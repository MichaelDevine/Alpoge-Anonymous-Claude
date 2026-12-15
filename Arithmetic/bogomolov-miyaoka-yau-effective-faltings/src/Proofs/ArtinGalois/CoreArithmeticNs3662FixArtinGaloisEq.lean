import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

namespace ArtinGaloisFixNs

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E]

private theorem artin_galois_eq_lem_1044 {P P' : Place k E} (h : P.R = P'.R) : P = P' := by
  cases P; cases P'; cases h; rfl

private noncomputable abbrev artinGaloisDef_108 : MulAction (E ≃ₐ[F] E) (Place k E) where
  smul σ Q := Q.convex_measure_le_lem_14 (CoreArithmeticValuesNs2.artinGaloisDef_32 σ)
  one_smul Q := artin_galois_eq_lem_1044 <| by
    ext x
    exact Iff.rfl
  mul_smul σ τ Q := artin_galois_eq_lem_1044 <| by
    ext x
    exact Iff.rfl

attribute [local instance] artinGaloisDef_108

private theorem convex_measure_prop_of_abs_lem_28 [FiniteDimensional F E] (σ : E ≃ₐ[F] E) (Q : Place k E) :
    (σ • Q).IsPolynomialRingsLePred F = Q.IsPolynomialRingsLePred F := artin_galois_eq_lem_1044 <| by
  ext a
  change algebraMap F E a ∈ Q.R.comap _ ↔ algebraMap F E a ∈ Q.R
  simp [CoreArithmeticValuesNs2.artinGaloisDef_32]

private theorem artin_galois_eq_lem_3096 (h_step_hyp_24344 : ArtinGaloisStruct262) [MatrixLinearNs232 k E] (σ : E ≃ₐ[F] E) (Q : Place k E)
    (f : E) : (σ • Q).nat_deg_exists_lem (σ f) = Q.nat_deg_exists_lem f :=
  (h_step_hyp_24344 k E E (CoreArithmeticValuesNs2.artinGaloisDef_32 σ) Q f).1

private theorem artin_galois_eq_lem_3908 (h_step_hyp_24344 : ArtinGaloisStruct262) [MatrixLinearNs232 k E] [FiniteDimensional F E]
    (σ : E ≃ₐ[F] E) (Q : Place k E) : (σ • Q).matrix_linear_ne_zero_lem_412 F = Q.matrix_linear_ne_zero_lem_412 F := by
  unfold Place.matrix_linear_ne_zero_lem_412
  rw [convex_measure_prop_of_abs_lem_28]
  have h := artin_galois_eq_lem_3096 h_step_hyp_24344 σ Q (algebraMap F E (Q.IsPolynomialRingsLePred F).polynomial_rings_exists_lem_18)
  rw [AlgEquiv.commutes] at h
  rw [h]

private theorem card_eq_of_galois_lem_4 (h_step_hyp_14776 : GaloisStruct2) (hSR : FinrankSumStruct18) (h_step_hyp_24344 : ArtinGaloisStruct262)
    [FiniteDimensional F E] [IsGalois F E] [MatrixLinearNs232 k F] [MatrixLinearNs232 k E] (Q : Place k E) :
    Nat.card (MulAction.stabilizer (E ≃ₐ[F] E) Q) = Q.matrix_linear_ne_zero_lem_412 F := by
  obtain ⟨S, hS, hsum⟩ := hSR k F E (Q.IsPolynomialRingsLePred F)
  have h_sum_eq_zero_hyp : ∀ Q' ∈ S, Q'.matrix_linear_ne_zero_lem_412 F = Q.matrix_linear_ne_zero_lem_412 F := by
    intro Q' hQ'
    obtain ⟨σ, rfl⟩ := h_step_hyp_14776 k F E Q Q' ((hS Q').2 hQ').symm
    exact artin_galois_eq_lem_3908 h_step_hyp_24344 σ Q
  rw [Finset.sum_congr rfl h_sum_eq_zero_hyp, Finset.sum_const, smul_eq_mul] at hsum
  have h_step_hyp_10712 : MulAction.orbit (E ≃ₐ[F] E) Q = (S : Set (Place k E)) := by
    ext Q'
    simp only [MulAction.mem_orbit_iff, Finset.mem_coe, ← hS]
    constructor
    · rintro ⟨σ, rfl⟩
      exact convex_measure_prop_of_abs_lem_28 σ Q
    · intro h
      exact h_step_hyp_14776 k F E Q Q' h.symm
  have hidx := MulAction.index_stabilizer (E ≃ₐ[F] E) Q
  rw [h_step_hyp_10712, Set.ncard_coe_finset] at hidx
  have hmul := (MulAction.stabilizer (E ≃ₐ[F] E) Q).card_mul_index
  rw [hidx, IsGalois.card_aut_eq_finrank, ← hsum, mul_comm (S.card)] at hmul
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨Q, (hS Q).1 rfl⟩
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

private theorem artin_galois_eq_zero_lem_4 (Q : Place k E) : Q.nat_deg_exists_lem 0 = 0 := by
  have h_closed_hyp_32 : {n : ℕ | ∃ h : (0 : E) ∈ Q.R, (⟨0, h⟩ : Q.R) ∈ (IsLocalRing.maximalIdeal Q.R) ^ n} =
      Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨Q.R.zero_mem, Submodule.zero_mem _⟩
  unfold Place.nat_deg_exists_lem Place.IsIdealAbsExistsPred6
  split_ifs with h0
  · rw [h_closed_hyp_32, Nat.sSup_of_not_bddAbove not_bddAbove_univ, Nat.cast_zero]
  · exact absurd Q.R.zero_mem h0

section WittSubspaceNs1140

variable (h_step_hyp_11146 : ArtinGaloisStruct316) (h_step_hyp_57086 : ArtinGaloisStruct216) (h_mem_hyp_3060 : ArtinGaloisStruct412) [MatrixLinearNs232 k E] (Q : Place k E)
include h_step_hyp_11146 h_mem_hyp_3060

omit h_step_hyp_11146 in
private theorem artin_galois_eq_zero_lem_10 : Q.nat_deg_exists_lem (1 : E) = 0 := by
  simpa using h_mem_hyp_3060 k E Q 1 one_ne_zero

private theorem artin_galois_eq_lem_9850 {a : E} (ha : a ≠ 0) : Q.nat_deg_exists_lem a⁻¹ = -Q.nat_deg_exists_lem a := by
  have h := h_step_hyp_11146 k E Q a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, artin_galois_eq_zero_lem_10 h_mem_hyp_3060] at h
  omega

private theorem matrix_linear_eq_lem_9004 {n : ℤ} {a : E} (h : Q.suppSumProdDef n a) : Q.suppSumProdDef n (-a) := by
  unfold Place.suppSumProdDef at *
  by_cases ha : a = 0
  · left
    simp [ha]
  right
  have hm1 : Q.nat_deg_exists_lem (-1 : E) = 0 := by simpa using h_mem_hyp_3060 k E Q (-1) (by norm_num)
  rw [neg_eq_neg_one_mul, h_step_hyp_11146 k E Q _ _ (by norm_num) ha, hm1, zero_add]
  exact h.resolve_left ha

include h_step_hyp_57086 in
private theorem matrix_linear_eq_lem_4472 {n : ℤ} {a b : E} (ha : Q.suppSumProdDef n a) (hb : Q.suppSumProdDef n b) : Q.suppSumProdDef n (a - b) := by
  rw [sub_eq_add_neg]
  exact h_step_hyp_57086 k E Q n a (-b) ha (matrix_linear_eq_lem_9004 h_step_hyp_11146 h_mem_hyp_3060 Q hb)

omit h_mem_hyp_3060 in
private theorem matrix_linear_le_lem_176 {m n : ℤ} {a b : E} (ha : Q.suppSumProdDef m a) (hb : Q.suppSumProdDef n b) :
    Q.suppSumProdDef (m + n) (a * b) := by
  unfold Place.suppSumProdDef at *
  by_cases a0 : a = 0
  · left
    simp [a0]
  by_cases matrix_linear_eq_lem_4104 : b = 0
  · left
    simp [matrix_linear_eq_lem_4104]
  right
  rw [h_step_hyp_11146 k E Q a b a0 matrix_linear_eq_lem_4104]
  have := ha.resolve_left a0
  have := hb.resolve_left matrix_linear_eq_lem_4104
  omega

omit h_step_hyp_11146 h_mem_hyp_3060 [MatrixLinearNs232 k E] in
private theorem sum_mem_lem_1812 {m n : ℤ} {a : E} (hmn : m ≤ n) (h : Q.suppSumProdDef n a) : Q.suppSumProdDef m a := by
  unfold Place.suppSumProdDef at *
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (hmn.trans h)

omit h_step_hyp_11146 h_mem_hyp_3060 [MatrixLinearNs232 k E] in
private theorem artin_galois_eq_zero_lem_664 {d : E} (h : ∀ j : ℕ, Q.suppSumProdDef j d) : d = 0 := by
  by_contra hd
  have h1 := (h ((Q.nat_deg_exists_lem d).toNat + 1)).resolve_left hd
  have h2 := Int.self_le_toNat (Q.nat_deg_exists_lem d)
  push_cast at h1
  omega

include h_step_hyp_57086 in
private theorem artin_galois_ne_zero_lem_512 {a b : E} (ha : Q.nat_deg_exists_lem a = 1) (a0 : a ≠ 0) (hb : Q.suppSumProdDef 2 b) :
    a + b ≠ 0 ∧ Q.nat_deg_exists_lem (a + b) = 1 := by
  have hnot : ¬ Q.suppSumProdDef 2 (a + b) := by
    intro h
    have h' : Q.suppSumProdDef 2 a := by simpa using matrix_linear_eq_lem_4472 h_step_hyp_11146 h_step_hyp_57086 h_mem_hyp_3060 Q h hb
    have := h'.resolve_left a0
    omega
  have hab : a + b ≠ 0 := fun h => hnot (Or.inl h)
  have h1 : Q.suppSumProdDef 1 (a + b) :=
    h_step_hyp_57086 k E Q 1 a b (Or.inr ha.ge) (sum_mem_lem_1812 Q (by norm_num) hb)
  refine ⟨hab, ?_⟩
  have := h1.resolve_left hab
  have : ¬ 2 ≤ Q.nat_deg_exists_lem (a + b) := fun h => hnot (Or.inr h)
  omega

end WittSubspaceNs1140

section Fix

variable (h_step_hyp_24344 : ArtinGaloisStruct262) (h_step_hyp_11146 : ArtinGaloisStruct316) (h_step_hyp_57086 : ArtinGaloisStruct216) (h_mem_hyp_3060 : ArtinGaloisStruct412) (h_le_hyp_5670 : ArtinGaloisStruct298)
  [MatrixLinearNs232 k E] (Q : Place k E)

include h_step_hyp_24344 in
private theorem artin_galois_eq_lem_1484 {σ : E ≃ₐ[F] E} (hσ : σ • Q = Q) (f : E) : Q.nat_deg_exists_lem (σ f) = Q.nat_deg_exists_lem f := by
  have h := artin_galois_eq_lem_3096 h_step_hyp_24344 σ Q f
  rwa [hσ] at h

include h_step_hyp_24344 in
private theorem artin_galois_prop_lem_2366 {σ : E ≃ₐ[F] E} (hσ : σ • Q = Q) {n : ℤ} {a : E} (h : Q.suppSumProdDef n a) :
    Q.suppSumProdDef n (σ a) := by
  unfold Place.suppSumProdDef at *
  rcases h with h | h
  · left
    simp [h]
  · right
    rwa [artin_galois_eq_lem_1484 h_step_hyp_24344 Q hσ]

include h_step_hyp_24344 h_step_hyp_11146 h_step_hyp_57086 h_mem_hyp_3060 h_le_hyp_5670 in
private theorem artin_galois_eq_lem_10004 [FiniteDimensional F E] (z : E) (hz : Q.nat_deg_exists_lem z = 1)
    (ρ : E ≃ₐ[F] E) (hρ : ρ • Q = Q) (h2 : Q.suppSumProdDef 2 (ρ z - z)) : ρ = 1 := by
  have z0 : z ≠ 0 := by
    rintro rfl
    rw [artin_galois_eq_zero_lem_4] at hz
    exact zero_ne_one hz
  have deriv_coeff_nat_deg_le_lem_6 : ∀ n : ℕ, (ρ ^ n) • Q = Q ∧ Q.suppSumProdDef 2 ((ρ ^ n) z - z) := by
    intro n
    induction n with
    | zero => exact ⟨one_smul _ Q, Or.inl (by simp)⟩
    | succ n ih =>
      refine ⟨by rw [pow_succ', mul_smul, ih.1, hρ], ?_⟩
      have he : (ρ ^ (n + 1)) z - z = ρ ((ρ ^ n) z - z) + (ρ z - z) := by
        rw [pow_succ', AlgEquiv.mul_apply, map_sub]
        ring
      rw [he]
      exact h_step_hyp_57086 k E Q 2 _ _ (artin_galois_prop_lem_2366 h_step_hyp_24344 Q hρ ih.2) h2
  set m := orderOf ρ with hm
  have hm0 : 0 < m := orderOf_pos ρ
  set w := ∑ n ∈ Finset.range m, (ρ ^ n) z with hw
  have h_weighted_homog_hyp : ρ w = w := by
    have h1 := Finset.sum_range_succ' (fun n => (ρ ^ n) z) m
    rw [Finset.sum_range_succ, pow_orderOf_eq_one, pow_zero] at h1
    rw [hw, map_sum]
    simp only [← AlgEquiv.mul_apply, ← pow_succ']
    exact (add_right_cancel h1).symm
  have hwz : w = algebraMap k E (m : k) * z + ∑ n ∈ Finset.range m, ((ρ ^ n) z - z) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, map_natCast, nsmul_eq_mul,
      hw]
    ring
  have artin_galois_eq_lem_782 : (m : k) ≠ 0 := by
    have := (inferInstance : MatrixLinearNs232 k E).val_fld_5046
    exact_mod_cast hm0.ne'
  have h_norm_le_hyp_160 : Q.nat_deg_exists_lem (algebraMap k E (m : k) * z) = 1 := by
    rw [h_step_hyp_11146 k E Q _ _ ((map_ne_zero _).mpr artin_galois_eq_lem_782) z0, h_mem_hyp_3060 k E Q _ artin_galois_eq_lem_782, hz, zero_add]
  have hsum : Q.suppSumProdDef 2 (∑ n ∈ Finset.range m, ((ρ ^ n) z - z)) :=
    Finset.sum_induction _ (Q.suppSumProdDef 2) (fun a b ha hb => h_step_hyp_57086 k E Q 2 a b ha hb) (Or.inl rfl)
      (fun n _ => (deriv_coeff_nat_deg_le_lem_6 n).2)
  obtain ⟨polynomial_rings_lt_lem_158, hw1⟩ := artin_galois_ne_zero_lem_512 h_step_hyp_11146 h_step_hyp_57086 h_mem_hyp_3060 Q h_norm_le_hyp_160
    (mul_ne_zero ((map_ne_zero _).mpr artin_galois_eq_lem_782) z0) hsum
  rw [← hwz] at polynomial_rings_lt_lem_158 hw1
  have hconst : ∀ c : k, ρ (algebraMap k E c) = algebraMap k E c := fun c => by
    rw [IsScalarTower.algebraMap_apply k F E, AlgEquiv.commutes]
  have core_arithmetic_exists_lem_630 : ∀ j : ℕ, ∀ f : E, Q.suppSumProdDef 0 f → Q.suppSumProdDef j (ρ f - f) := by
    intro j
    induction j with
    | zero =>
      intro f hf
      simpa using matrix_linear_eq_lem_4472 h_step_hyp_11146 h_step_hyp_57086 h_mem_hyp_3060 Q (artin_galois_prop_lem_2366 h_step_hyp_24344 Q hρ hf) hf
    | succ j ih =>
      intro f hf
      have hc := h_le_hyp_5670 k E Q f hf
      obtain ⟨f1, hf1⟩ : ∃ f1, f1 = (f - algebraMap k E (Q.val f)) / w := ⟨_, rfl⟩
      have hfe : f = algebraMap k E (Q.val f) + w * f1 := by
        rw [hf1, mul_div_cancel₀ _ polynomial_rings_lt_lem_158]
        ring
      have h_step_hyp_34212 : Q.suppSumProdDef 0 f1 := by
        have hwi : Q.suppSumProdDef (-1) w⁻¹ := Or.inr (by rw [artin_galois_eq_lem_9850 h_step_hyp_11146 h_mem_hyp_3060 Q polynomial_rings_lt_lem_158, hw1])
        have := matrix_linear_le_lem_176 h_step_hyp_11146 Q hc hwi
        rw [hf1, div_eq_mul_inv]
        simpa using this
      have key : ρ f - f = w * (ρ f1 - f1) := by
        rw [hfe, map_add, map_mul, h_weighted_homog_hyp, hconst]
        ring
      rw [key]
      have := matrix_linear_le_lem_176 h_step_hyp_11146 Q (Or.inr hw1.ge : Q.suppSumProdDef 1 w) (ih f1 h_step_hyp_34212)
      push_cast
      rwa [add_comm]
  have hfix : ∀ f : E, Q.suppSumProdDef 0 f → ρ f = f := fun f hf =>
    sub_eq_zero.mp (artin_galois_eq_zero_lem_664 Q fun j => core_arithmetic_exists_lem_630 j f hf)
  ext f
  rw [AlgEquiv.one_apply]
  by_cases hf : Q.suppSumProdDef 0 f
  · exact hfix f hf
  have linear_recurrence_eq_lem_96 : f ≠ 0 := fun h => hf (Or.inl h)
  have hfi : Q.suppSumProdDef 0 f⁻¹ := by
    right
    have : Q.nat_deg_exists_lem f < 0 := by
      by_contra h
      exact hf (Or.inr (not_lt.mp h))
    rw [artin_galois_eq_lem_9850 h_step_hyp_11146 h_mem_hyp_3060 Q linear_recurrence_eq_lem_96]
    omega
  have := hfix f⁻¹ hfi
  rwa [map_inv₀, inv_inj] at this

include h_step_hyp_24344 h_step_hyp_11146 h_step_hyp_57086 h_mem_hyp_3060 h_le_hyp_5670 in
private theorem artin_galois_eq_lem_10366 [FiniteDimensional F E] (z : E) (hz : Q.nat_deg_exists_lem z = 1)
    (σ τ : E ≃ₐ[F] E) (hσ : σ • Q = Q) (hτ : τ • Q = Q)
    (core_arithmetic_eq_lem_15176 : Q.val (σ z / z) = Q.val (τ z / z)) : σ = τ := by
  have z0 : z ≠ 0 := by
    rintro rfl
    rw [artin_galois_eq_zero_lem_4] at hz
    exact zero_ne_one hz
  have hτi : τ⁻¹ • Q = Q := by rw [inv_smul_eq_iff, hτ]
  have hρ : (τ⁻¹ * σ) • Q = Q := by rw [mul_smul, hσ, hτi]
  have hunit : ∀ {φ : E ≃ₐ[F] E}, φ • Q = Q → Q.suppSumProdDef 0 (φ z / z) := by
    intro φ hφ
    right
    have schemesCurvesDef_408 : φ z ≠ 0 := (map_ne_zero φ).mpr z0
    rw [div_eq_mul_inv, h_step_hyp_11146 k E Q _ _ schemesCurvesDef_408 (inv_ne_zero z0), artin_galois_eq_lem_9850 h_step_hyp_11146 h_mem_hyp_3060 Q z0,
      artin_galois_eq_lem_1484 h_step_hyp_24344 Q hφ, hz]
    norm_num
  have hu := h_le_hyp_5670 k E Q _ (hunit hσ)
  have hv' := h_le_hyp_5670 k E Q _ (hunit hτ)
  rw [core_arithmetic_eq_lem_15176] at hu
  have hd : Q.suppSumProdDef 1 (σ z / z - τ z / z) := by
    have := matrix_linear_eq_lem_4472 h_step_hyp_11146 h_step_hyp_57086 h_mem_hyp_3060 Q hu hv'
    simpa using this
  have h2 : Q.suppSumProdDef 2 (σ z - τ z) := by
    have := matrix_linear_le_lem_176 h_step_hyp_11146 Q (Or.inr hz.ge : Q.suppSumProdDef 1 z) hd
    have he : z * (σ z / z - τ z / z) = σ z - τ z := by
      field_simp
    rw [he] at this
    simpa using this
  have h2' : Q.suppSumProdDef 2 ((τ⁻¹ * σ) z - z) := by
    have := artin_galois_prop_lem_2366 h_step_hyp_24344 Q hτi h2
    rwa [map_sub, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, inv_mul_cancel,
      AlgEquiv.one_apply] at this
  have := artin_galois_eq_lem_10004 h_step_hyp_24344 h_step_hyp_11146 h_step_hyp_57086 h_mem_hyp_3060 h_le_hyp_5670 Q z hz (τ⁻¹ * σ) hρ h2'
  exact (inv_mul_eq_one.mp this).symm

end Fix

end ArtinGaloisFixNs

theorem artin_galois_eq_lem_1250 : IsArtinGaloisEqPred1896 := by
  intro h_step_hyp_14776 hSR _ h_step_hyp_24344 _ _ _ h_step_hyp_11146 h_step_hyp_57086 h_mem_hyp_3060 _ h_le_hyp_5670 k F E _ _ _ _ _ _ _ _ _ _ _ Q z hz
  exact ⟨ArtinGaloisFixNs.card_eq_of_galois_lem_4 h_step_hyp_14776 hSR h_step_hyp_24344 Q, fun σ τ hσ hτ core_arithmetic_eq_lem_15176 =>
    ArtinGaloisFixNs.artin_galois_eq_lem_10366 h_step_hyp_24344 h_step_hyp_11146 h_step_hyp_57086 h_mem_hyp_3060 h_le_hyp_5670 Q z hz σ τ hσ hτ core_arithmetic_eq_lem_15176⟩

end Arithmetic2.CoreArithmeticNs3662
