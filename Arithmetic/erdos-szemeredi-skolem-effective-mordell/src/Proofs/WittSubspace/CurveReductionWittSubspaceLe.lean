module
public import Proofs.ArtinGalois.CurveReductionProdEqSum

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {hT : CoreArithmeticStruct80} {s : ArtinGaloisNs502} {d : ℕ} {Ω : Type} {V : ArtinGaloisNs388 hT s d Ω} {pivot : Fin (coreArithmeticDef_1262 s.σ.g 4)} {A : ℕ} {c δ : ℝ}
  {Λ : Set (ArtinGaloisNs1850 s)}

private theorem witt_subspace_le_of_inf_place_lem_22 {F : Type} [Field F] [NumberField F] (v : InfinitePlace F) {q : ℕ}
    (hq : 0 < q) : v ((q : F)⁻¹) ≤ 1 := by
  have core_arithmetic_eq_lem_15176 : v (q : F) = q := by
    rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]
  rw [map_inv₀, core_arithmetic_eq_lem_15176]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast hq)

theorem ArtinGaloisNs2524.ArtinGaloisNs138.core_arithmetic_eq_lem_22520 {o : Ω} {h : ArtinGaloisNs2524 V pivot A c δ o} {D : CoreArithmeticNs970 s Λ (V.X o).F}
    (hD : h.ArtinGaloisNs138 D) {l : HeightOneSpectrum (𝓞 (V.X o).F)} (hl : h.prime_spectrum_fld_2 l ∈ Λ) :
    (∀ z ∈ D.core_arithmetic_le_lem_12 (ArtinGaloisNs1850.combinatoricsGraphDef Λ A pivot) ⟨_, hl⟩, FinitePlace.mk l z ≤ 1) ∧
      D.sumDef_10 (ArtinGaloisNs1850.combinatoricsGraphDef Λ A pivot) ⟨_, hl⟩ = (h.U : (V.X o).F)⁻¹ := by
  have hfin := h.prop_fld_998 l
  have he : (h.prime_spectrum_fld_2 l).combinatoricsGraphDef_18 = 0 := by simp [ArtinGaloisNs1850.combinatoricsGraphDef_18, hfin.finite]
  refine ⟨fun z hz => ?_, ?_⟩
  · rcases hz with ((hz | ⟨a, rfl⟩) | ⟨j, rfl⟩)
    · rcases Set.mem_insert_iff.1 hz with rfl | hz
      · show FinitePlace.mk l (D.base.abs_eq_lem_636 ^ (h.prime_spectrum_fld_2 l).combinatoricsGraphDef_18) ≤ 1
        rw [he, pow_zero, map_one]
      · obtain ⟨η, hη, hz⟩ := Set.mem_iUnion₂.1 hz
        exact (hD.table _ η).matrix_linear_le_lem_42 (fun c => hfin.mem η hη c) z hz
    · rw [hD.θ]
      show FinitePlace.mk l (if (h.prime_spectrum_fld_2 l).infinite then _ else 1) ≤ 1
      rw [hfin.finite]
      exact (map_one _).le
    · obtain ⟨N, hN, h_eq_hyp_3440⟩ := hfin.inverse
      rw [hD.M ⟨_, hl⟩ N hN j, fin_place_val_iff_of_prime_spectrum_lem_10]
      show l.valuation _ (h.U * (h.q : (V.X o).F) ^ (8 * (h.prime_spectrum_fld_2 l).combinatoricsGraphDef_18) * _ * N pivot j) ≤ 1
      rw [he, mul_zero, pow_zero, mul_one]
      exact h_eq_hyp_3440 j
  · show D.base.prop_fld_1488 * D.base.abs_eq_lem_636 ^ (h.prime_spectrum_fld_2 l).combinatoricsGraphDef_18 = _
    rw [he, pow_zero, mul_one, hD.prop_fld_1488]

theorem ArtinGaloisNs2524.inf_place_exp_le_lem_2 (s : ArtinGaloisNs502) (c : ℝ) : ∃ c' : ℝ, 0 < c' ∧
    ∀ {hT : CoreArithmeticStruct80} {d : ℕ} {Ω : Type} {V : ArtinGaloisNs388 hT s d Ω} {pivot : Fin (coreArithmeticDef_1262 s.σ.g 4)} {A : ℕ}
      {δ : ℝ} {Λ : Set (ArtinGaloisNs1850 s)} {o : Ω} {h : ArtinGaloisNs2524 V pivot A c δ o} {D : CoreArithmeticNs970 s Λ (V.X o).F},
      h.ArtinGaloisNs138 D → ∀ {v : InfinitePlace (V.X o).F} (core_arithmetic_eq_lem_15176 : h.inf_place_fld_4 v ∈ Λ),
        (∀ z ∈ D.core_arithmetic_le_lem_12 (ArtinGaloisNs1850.combinatoricsGraphDef Λ A pivot) ⟨_, core_arithmetic_eq_lem_15176⟩, v z ≤ Real.exp (c' * (V.X o).size)) ∧
          D.sumDef_10 (ArtinGaloisNs1850.combinatoricsGraphDef Λ A pivot) ⟨_, core_arithmetic_eq_lem_15176⟩ = ((((h.U * h.q : ℕ) : ℚ)⁻¹ : ℚ) : (V.X o).F) := by
  obtain ⟨K, hK, h_step_hyp_26226⟩ : ∃ K : ℝ, 2 ≤ K ∧ IsCoeffNormSumLePred s.logSumDef_4 * 2 ^ (s.σ.coreArithmeticDef_362 * s.β.d) *
      (((s.β.r : ℝ) + 2) ^ s.β.r) ^ (s.σ.coreArithmeticDef_362 * s.β.d + Fintype.card (CoreArithmeticStruct444 s.σ.g) * s.coreArithmeticDef_822) ≤ K :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hM : (1 : ℝ) ≤ ((s.β.r : ℝ) + 2) ^ s.β.r := one_le_pow₀ (by linarith [(s.β.r.cast_nonneg : (0 : ℝ) ≤ s.β.r)])
  refine ⟨max c 0 + K + 2, by linarith [le_max_right c 0], ?_⟩
  intro hT d Ω V pivot A δ Λ o h D hD v core_arithmetic_eq_lem_15176
  have hinf := h.prop_fld_1232 v
  have he : (h.inf_place_fld_4 v).combinatoricsGraphDef_18 = 1 := by simp [ArtinGaloisNs1850.combinatoricsGraphDef_18, hinf.infinite]
  have log_height_finrank_log_le_lem_8 := (V.X o).polynomial_rings_le_lem_1932
  have h_exp_le_hyp_98 : K ≤ Real.exp ((max c 0 + K + 2) * (V.X o).size) := by
    have h1 : max c 0 + K + 2 ≤ (max c 0 + K + 2) * (V.X o).size :=
      le_mul_of_one_le_right (by linarith [le_max_right c 0]) log_height_finrank_log_le_lem_8
    have h2 := Real.add_one_le_exp ((max c 0 + K + 2) * (V.X o).size)
    linarith [le_max_right c 0]
  have h_exp_hyp_170 : Real.exp (c * (V.X o).size) ≤ Real.exp ((max c 0 + K + 2) * (V.X o).size) := by
    gcongr
    linarith [le_max_left c 0, le_max_right c 0]
  have hf : ∀ i, V.f o i ∈ (V.X o).SchemesCurvesStruct118 i.1.1 := fun i =>
    (V.reduced o i.1).span_eq ▸ Submodule.subset_span ⟨i.2, rfl⟩
  refine ⟨fun z hz => ?_, ?_⟩
  · rcases hz with ((hz | ⟨a, rfl⟩) | ⟨j, rfl⟩)
    · rcases Set.mem_insert_iff.1 hz with rfl | hz
      · show v (D.base.abs_eq_lem_636 ^ (h.inf_place_fld_4 v).combinatoricsGraphDef_18) ≤ _
        rw [he, pow_one, hD.abs_eq_lem_636]
        linarith [witt_subspace_le_of_inf_place_lem_22 v h.q_pos]
      · obtain ⟨η, hη, hz⟩ := Set.mem_iUnion₂.1 hz
        have hz' := (hD.table ⟨_, core_arithmetic_eq_lem_15176⟩ η).card_le_of_inf_place_lem_2 (B := s.logSumDef_4)
          (D := (8 * s.σ.coreArithmeticDef_362 + 2) * s.wittSubspaceDef_754)
          (fun c => ((V.C o).witt_subspace_prop_lem_222 hf η c).smul _) ((V.C o).nat_deg_abs_le_lem_26 η)
          s.artin_galois_le_lem_612.2.2 le_rfl hM (fun c => hinf.norm_le η hη c) z hz
        linarith
    · rw [hD.θ]
      show v (if (h.inf_place_fld_4 v).infinite then _ else 1) ≤ _
      simp only [hinf.infinite, ↓reduceIte]
      linarith [h.matrix_linear_le_lem_1096 v a]
    · obtain ⟨N, hN, h_eq_hyp_3440⟩ := hinf.inverse
      rw [hD.M ⟨_, core_arithmetic_eq_lem_15176⟩ N hN j]
      show v (h.U * (h.q : (V.X o).F) ^ (8 * (h.inf_place_fld_4 v).combinatoricsGraphDef_18) * _ * N pivot j) ≤ _
      rw [he, mul_one]
      exact (h_eq_hyp_3440 j).trans h_exp_hyp_170
  · show D.base.prop_fld_1488 * D.base.abs_eq_lem_636 ^ (h.inf_place_fld_4 v).combinatoricsGraphDef_18 = _
    rw [he, pow_one, hD.prop_fld_1488, hD.abs_eq_lem_636]
    push_cast
    rw [mul_inv]

end Arithmetic2.CurveReduction
