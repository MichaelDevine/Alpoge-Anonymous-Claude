module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumPrimePart3

@[expose] public section

namespace Corollaries.AbelianHeightsNs426

open AbcStatement IsDedekindDomain NumberField Real Module Matrix WeierstrassCurve
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem abelian_heights_eq_lem_2360 (W : WeierstrassCurve F)
    (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : SchemesCurvesStruct92 W) :
    schemesCurvesDef_452 W (σ * τ) P = schemesCurvesDef_452 W σ (schemesCurvesDef_452 W τ P) := by
  change Affine.Point.map _ P = Affine.Point.map _ (Affine.Point.map _ P)
  rw [Affine.Point.map_map]
  rfl

omit [NumberField F] in
theorem abelian_heights_eq_of_zmod_lem_50 (W : WeierstrassCurve F) (p : ℕ)
    (e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W) (τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (g : GL (Fin 2) (ZMod p)) (hg : ∀ v, schemesCurvesDef_452 W τ (e v) = e (g.1 *ᵥ v)) (v : Fin 2 → ZMod p) :
    schemesCurvesDef_452 W (τ ^ 3) (e v) = e ((g ^ 3).1 *ᵥ v) := by
  simp only [pow_succ, pow_zero, one_mul, abelian_heights_eq_lem_2360, hg, Units.val_mul, ← mulVec_mulVec]

theorem abelian_heights_eq_of_matrix_lem_12 {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) K) :
    (g ^ 3) 0 1 = g 0 1 * (g 0 0 ^ 2 + g 0 0 * g 1 1 + g 1 1 ^ 2 + g 0 1 * g 1 0) := by
  simp only [pow_succ, pow_zero, one_mul, mul_apply, Fin.sum_univ_two]
  ring

theorem abelian_heights_eq_of_matrix_lem_2 {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) K) :
    (g ^ 3) 1 0 = g 1 0 * (g 0 0 ^ 2 + g 0 0 * g 1 1 + g 1 1 ^ 2 + g 0 1 * g 1 0) := by
  simp only [pow_succ, pow_zero, one_mul, mul_apply, Fin.sum_univ_two]
  ring

theorem abelian_heights_eq_of_matrix_lem {K : Type} [Field K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0)
    (g : Matrix (Fin 2) (Fin 2) K) (matrix_linear_le_lem_662 : (g ^ 3) 0 1 = 0) (h_step_hyp_48100 : (g ^ 3) 1 0 = 0) :
    ∃ v : Fin 2 → K, v ≠ 0 ∧ ∃ c : K, g *ᵥ v = c • v := by
  rw [abelian_heights_eq_of_matrix_lem_12] at matrix_linear_le_lem_662
  rw [abelian_heights_eq_of_matrix_lem_2] at h_step_hyp_48100
  by_cases hq : g 0 0 ^ 2 + g 0 0 * g 1 1 + g 1 1 ^ 2 + g 0 1 * g 1 0 = 0
  · set c := (g 0 0 + g 1 1) * (1 + ω)
    have diff_det_eq_of_matrix_lem_6 : (g - c • (1 : Matrix (Fin 2) (Fin 2) K)).det = 0 := by
      rw [det_fin_two]
      simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq,
        one_apply_ne (by decide : (0 : Fin 2) ≠ 1), one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        smul_eq_mul, mul_one, mul_zero, sub_zero, c]
      linear_combination (-1 : K) * hq + (g 0 0 + g 1 1) ^ 2 * hω
    obtain ⟨v, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246⟩ := exists_mulVec_eq_zero_iff.mpr diff_det_eq_of_matrix_lem_6
    refine ⟨v, core_arithmetic_eq_lem_15176, c, ?_⟩
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at abs_sum_le_lem_246
    exact abs_sum_le_lem_246
  · have hb : g 0 1 = 0 := by
      rcases mul_eq_zero.mp matrix_linear_le_lem_662 with h | h
      · exact h
      · exact absurd h hq
    have hc : g 1 0 = 0 := by
      rcases mul_eq_zero.mp h_step_hyp_48100 with h | h
      · exact h
      · exact absurd h hq
    refine ⟨![1, 0], by simp, g 0 0, ?_⟩
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, hb, hc]

theorem ArtinGaloisStruct638 (p : ℕ) [Fact p.Prime] (hp3 : p % 3 = 1) :
    ∃ ω : ZMod p, ω ^ 2 + ω + 1 = 0 := by
  have h3 : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units]
    omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 h3
  refine ⟨(u : ZMod p), ?_⟩
  have h1 : (u : ZMod p) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hu, pow_orderOf_eq_one, Units.val_one]
  have coeff_ne_zero_of_val_lem : (u : ZMod p) ≠ 1 := by
    intro h
    have hu1 : u = 1 := Units.ext h
    rw [hu1, orderOf_one] at hu
    norm_num at hu
  have hmul : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + u + 1) = 0 := by
    linear_combination h1
  rcases mul_eq_zero.mp hmul with h | h
  · exact absurd (sub_eq_zero.mp h) coeff_ne_zero_of_val_lem
  · exact h

omit [NumberField F] in
theorem abelian_heights_eq_zero_of_prime_zmod_lem (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W) (he : IsInjZmodEqZeroPred W p e)
    (τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (g : GL (Fin 2) (ZMod p))
    (hg : ∀ v, schemesCurvesDef_452 W τ (e v) = e (g.1 *ᵥ v))
    (hx : ∀ R : SchemesCurvesStruct92 W, p • R = 0 → (schemesCurvesDef_452 W (τ ^ 3) R).xRep = R.xRep) :
    (g.1 ^ 3) 0 1 = 0 ∧ (g.1 ^ 3) 1 0 = 0 := by
  have key : ∀ v, (g ^ 3).1 *ᵥ v = v ∨ (g ^ 3).1 *ᵥ v = -v := by
    intro v
    have h_step_hyp_45388 : p • e v = 0 := by
      have core_arithmetic_eq_lem_15176 : p • v = 0 := by
        ext i
        simp
      rw [← map_nsmul, core_arithmetic_eq_lem_15176, map_zero]
    have hxv := hx (e v) h_step_hyp_45388
    rw [abelian_heights_eq_of_zmod_lem_50 W p e τ g hg v, Affine.Point.xRep_eq_xRep_iff, ← map_neg] at hxv
    rcases hxv with h | h
    · exact Or.inl (he.1 h)
    · exact Or.inr (he.1 h)
  have h1 := key ![0, 1]
  have h2 := key ![1, 0]
  rw [Units.val_pow_eq_pow_val] at h1 h2
  constructor
  · rcases h1 with h | h
    · simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
    · simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
  · rcases h2 with h | h
    · simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1
    · simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1

def IsMatrixPrimeAbsExistsPred {p : ℕ} (A : Matrix (Fin 2) (Fin 2) (ZMod p)) : Set (Fin 2 → ZMod p) :=
  {v | v ≠ 0 ∧ ∃ c : ZMod p, A *ᵥ v = c • v}

theorem abelian_heights_eq_of_matrix_prime_lem_6 {p : ℕ} [Fact p.Prime] (A : Matrix (Fin 2) (Fin 2) (ZMod p))
    (μ : ZMod p) (hμ : μ ≠ 0) : IsMatrixPrimeAbsExistsPred (A * scalar (Fin 2) μ) = IsMatrixPrimeAbsExistsPred A := by
  have hA : ∀ v, (A * scalar (Fin 2) μ) *ᵥ v = μ • (A *ᵥ v) := by
    intro v
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, scalar_apply, mul_apply,
      diagonal_apply] <;> ring
  ext v
  simp only [IsMatrixPrimeAbsExistsPred, Set.mem_ofPred_eq, hA]
  constructor
  · rintro ⟨core_arithmetic_eq_lem_15176, c, h⟩
    refine ⟨core_arithmetic_eq_lem_15176, μ⁻¹ * c, ?_⟩
    calc A *ᵥ v = μ⁻¹ • (μ • (A *ᵥ v)) := by rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
      _ = (μ⁻¹ * c) • v := by rw [h, smul_smul]
  · rintro ⟨core_arithmetic_eq_lem_15176, c, h⟩
    exact ⟨core_arithmetic_eq_lem_15176, μ * c, by rw [h, smul_smul]⟩

noncomputable def zmodMatrixZmodDef_4 {p : ℕ} (A : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Fin 2 → ZMod p :=
  if h : (IsMatrixPrimeAbsExistsPred A).Nonempty then h.some else 0

theorem abelian_heights_mem_of_matrix_zmod_lem {p : ℕ} {A : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : (IsMatrixPrimeAbsExistsPred A).Nonempty) : zmodMatrixZmodDef_4 A ∈ IsMatrixPrimeAbsExistsPred A := by
  simp only [zmodMatrixZmodDef_4, h, ↓reduceDIte]
  exact h.some_mem

omit [NumberField F] in
theorem abelian_heights_mem_of_prime_zmod_lem_8 (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W) (τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (g : GL (Fin 2) (ZMod p)) (hg : ∀ v, schemesCurvesDef_452 W τ (e v) = e (g.1 *ᵥ v))
    (v : Fin 2 → ZMod p) (c : ZMod p) (core_arithmetic_eq_lem_15176 : g.1 *ᵥ v = c • v) :
    schemesCurvesDef_452 W τ (e v) ∈ AddSubgroup.zmultiples (e v) := by
  rw [hg, core_arithmetic_eq_lem_15176]
  have hc : c • v = c.val • v := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  rw [hc, map_nsmul]
  exact (AddSubgroup.zmultiples (e v)).nsmul_mem (AddSubgroup.mem_zmultiples _) _

omit [NumberField F] in
theorem abelian_heights_eq_of_prime_zmod_lem_26 (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W) (he : IsInjZmodEqZeroPred W p e) (v : Fin 2 → ZMod p)
    (core_arithmetic_eq_lem_15176 : v ≠ 0) : addOrderOf (e v) = p := by
  refine addOrderOf_eq_prime ?_ ?_
  · have h_step_hyp_45388 : p • v = 0 := by
      ext i
      simp
    rw [← map_nsmul, h_step_hyp_45388, map_zero]
  · intro h
    apply core_arithmetic_eq_lem_15176
    apply he.1
    rw [h, map_zero]

omit [NumberField F] in
theorem abelian_heights_prop_of_prime_card_lem_2 (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (h_le_hyp_1596 : 5 ≤ p)
    (hp3 : p % 3 = 1) (e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W) (he : IsInjZmodEqZeroPred W p e)
    (G : Subgroup (GL (Fin 2) (ZMod p)))
    (hG : ∀ σ, ∃ g ∈ G, ∀ v, schemesCurvesDef_452 W σ (e v) = e (g.1 *ᵥ v))
    (hidx : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ)) :
    ∃ s : Finset (SchemesCurvesStruct92 W), s.card ≤ 59 ∧ (∀ T ∈ s, addOrderOf T = p) ∧
      ∀ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        (∀ R : SchemesCurvesStruct92 W, p • R = 0 → (schemesCurvesDef_452 W (τ ^ 3) R).xRep = R.xRep) →
        (∃ R : SchemesCurvesStruct92 W, p • R = 0 ∧ (schemesCurvesDef_452 W τ R).xRep ≠ R.xRep) →
          ∃ T ∈ s, schemesCurvesDef_452 W τ T ∈ AddSubgroup.zmultiples T := by
  classical
  obtain ⟨ω, hω⟩ := ArtinGaloisStruct638 p hp3
  set K := (Subgroup.center (GL (Fin 2) (ZMod p))).subgroupOf G with hK
  let : Fintype (↥G ⧸ K) := Fintype.ofFinite _
  have hcard : Fintype.card (↥G ⧸ K) ≤ 60 := by
    rw [← Nat.card_eq_fintype_card]
    have hrel : Nat.card (↥G ⧸ K) = (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G := rfl
    rw [hrel]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
    omega
  set s0 : Finset (SchemesCurvesStruct92 W) :=
    ((Finset.univ.erase (1 : ↥G ⧸ K)).filter
      (fun q => (IsMatrixPrimeAbsExistsPred ((q.out : ↥G) : GL (Fin 2) (ZMod p)).1).Nonempty)).image
      (fun q => e (zmodMatrixZmodDef_4 ((q.out : ↥G) : GL (Fin 2) (ZMod p)).1)) with hs0
  have h_exists_hyp_60 : ∀ T ∈ s0, ∃ v ∈ IsMatrixPrimeAbsExistsPred (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) , T = e v := by
    intro T hT
    rw [hs0, Finset.mem_image] at hT
    obtain ⟨q, hq, rfl⟩ := hT
    rw [Finset.mem_filter] at hq
    have hm := abelian_heights_mem_of_matrix_zmod_lem hq.2
    exact ⟨_, ⟨hm.1, 1, by simp⟩, rfl⟩
  set s : Finset (SchemesCurvesStruct92 W) := if s0.Nonempty then s0 else {e ![1, 0]} with hs
  have artin_galois_eq_lem_7136 : ∀ T ∈ s, ∃ v ∈ IsMatrixPrimeAbsExistsPred (1 : Matrix (Fin 2) (Fin 2) (ZMod p)), T = e v := by
    intro T hT
    rw [hs] at hT
    split_ifs at hT with h
    · exact h_exists_hyp_60 T hT
    · rw [Finset.mem_singleton] at hT
      exact ⟨![1, 0], ⟨by simp, 1, by simp⟩, hT⟩
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [hs]
    split_ifs
    · calc s0.card ≤ _ := Finset.card_image_le
        _ ≤ (Finset.univ.erase (1 : ↥G ⧸ K)).card := Finset.card_filter_le _ _
        _ = Fintype.card (↥G ⧸ K) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        _ ≤ 59 := by omega
    · simp
  · intro T hT
    obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := artin_galois_eq_lem_7136 T hT
    exact abelian_heights_eq_of_prime_zmod_lem_26 W p e he v core_arithmetic_eq_lem_15176.1
  · intro τ hx _
    obtain ⟨g, h_le_hyp_13138, hg⟩ := hG τ
    obtain ⟨matrix_linear_le_lem_662, h_step_hyp_48100⟩ := abelian_heights_eq_zero_of_prime_zmod_lem W p e he τ g hg hx
    obtain ⟨v, abs_sum_le_lem_246, c, hvc⟩ := abelian_heights_eq_of_matrix_lem ω hω g.1 matrix_linear_le_lem_662 h_step_hyp_48100
    by_cases hz : g ∈ Subgroup.center (GL (Fin 2) (ZMod p))
    · obtain ⟨μ, hμ⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hz
      have core_arithmetic_eq_lem_7230 : ∀ w, g.1 *ᵥ w = μ • w := by
        intro w
        rw [← hμ]
        ext i
        fin_cases i <;> simp [mulVec, dotProduct, scalar_apply, diagonal_apply]
      have coeff_ne_zero_of_val_lem : s.Nonempty := by
        rw [hs]
        split_ifs with h
        · exact h
        · exact Finset.singleton_nonempty _
      obtain ⟨T, hT⟩ := coeff_ne_zero_of_val_lem
      obtain ⟨w, -, rfl⟩ := artin_galois_eq_lem_7136 T hT
      exact ⟨e w, hT, abelian_heights_mem_of_prime_zmod_lem_8 W p e τ g hg w μ (core_arithmetic_eq_lem_7230 w)⟩
    · set g' : ↥G := ⟨g, h_le_hyp_13138⟩
      set q : ↥G ⧸ K := (g' : ↥G ⧸ K)
      have polynomial_rings_eq_lem_774 : q ≠ 1 := by
        intro h
        apply hz
        have hmem : g' ∈ K := (QuotientGroup.eq_one_iff g').mp h
        rw [hK, Subgroup.mem_subgroupOf] at hmem
        exact hmem
      obtain ⟨z, h_step_hyp_57614⟩ := QuotientGroup.mk_out_eq_mul K g'
      have deriv_card_coeff_prop_lem : ((z : ↥G) : GL (Fin 2) (ZMod p)) ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
        exact Subgroup.mem_subgroupOf.mp z.2
      obtain ⟨μ, hμ⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp deriv_card_coeff_prop_lem
      have hμ0 : μ ≠ 0 := by
        intro h0
        apply Units.ne_zero ((z : ↥G) : GL (Fin 2) (ZMod p))
        rw [← hμ, h0, map_zero]
      have h_le_hyp_352 : IsMatrixPrimeAbsExistsPred ((q.out : ↥G) : GL (Fin 2) (ZMod p)).1 = IsMatrixPrimeAbsExistsPred g.1 := by
        rw [h_step_hyp_57614, Subgroup.coe_mul, Units.val_mul, ← hμ]
        exact abelian_heights_eq_of_matrix_prime_lem_6 g.1 μ hμ0
      have coeff_ne_zero_of_val_lem : (IsMatrixPrimeAbsExistsPred ((q.out : ↥G) : GL (Fin 2) (ZMod p)).1).Nonempty := by
        rw [h_le_hyp_352]
        exact ⟨v, abs_sum_le_lem_246, c, hvc⟩
      have h_step_hyp_62996 : e (zmodMatrixZmodDef_4 ((q.out : ↥G) : GL (Fin 2) (ZMod p)).1) ∈ s0 := by
        rw [hs0, Finset.mem_image]
        exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨polynomial_rings_eq_lem_774, Finset.mem_univ _⟩, coeff_ne_zero_of_val_lem⟩, rfl⟩
      have hsn : s = s0 := by
        simp only [hs, show s0.Nonempty from ⟨_, h_step_hyp_62996⟩, ↓reduceIte]
      have hm := abelian_heights_mem_of_matrix_zmod_lem coeff_ne_zero_of_val_lem
      rw [h_le_hyp_352] at hm
      obtain ⟨-, c', hc'⟩ := hm
      refine ⟨_, hsn ▸ h_step_hyp_62996, ?_⟩
      exact abelian_heights_mem_of_prime_zmod_lem_8 W p e τ g hg _ c' hc'

end Corollaries.AbelianHeightsNs426
