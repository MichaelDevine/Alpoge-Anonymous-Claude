module
public import Proofs.ArtinGalois.RelativeFormArtinGaloisExists

@[expose] public section

namespace Arithmetic2.AbelianHeights.RelativeForm
open _root_.Arithmetic2.AbelianHeights.Neron _root_.Arithmetic2.AbelianHeights.Dual _root_.Arithmetic2.AbelianHeights.CoreArithmeticNs2408 NumberField Module

namespace MatrixLinearNs1408

theorem finrank_eq_lem_332 {L F : Type} [Field L] [Field F] [Algebra L F] [CharZero L] {g : ℕ}
    (hB : MatrixLinearRelationsNs) {T : Fin g → F} (hT : LinearRecurrenceNs4 L T) : finrank F Ω[F⁄L] = g := by
  obtain ⟨-, hind, artin_galois_eq_lem_1764⟩ := hB L F g T
  obtain ⟨-, -, D, hD⟩ := artin_galois_eq_lem_1764 hT
  have hli : LinearIndependent F fun j => KaehlerDifferential.D L F (T j) := by
    by_contra h
    apply hind.1 hT.1
    rw [sum_eq_lem_32, (exteriorPower.ιMulti F g).map_linearDependent _ h, smul_zero]
  have mvpoly_poly_submodule_exists_lem_6 : ⊤ ≤ Submodule.span F (Set.range fun j => KaehlerDifferential.D L F (T j)) := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    rw [hD f]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [finrank_eq_card_basis (Basis.mk hli mvpoly_poly_submodule_exists_lem_6), Fintype.card_fin]

end MatrixLinearNs1408

public theorem matrix_linear_prop_lem_1152 :
    CoreArithmeticStruct526 → ArtinGaloisNs10 → PolynomialRingsNs70 → IsCoeffExistsPred36 → IsLogCoeffNeZeroPred → IsArtinGaloisEqPred266 := by
  intro k hI hD IsConvexMeasureExistsPred82 hL c hc K _ A S hS m hm H hH
  have sumDef_264 : m.primeSpectrumCoeffDef K A.SchemesCurvesStruct8 =
      sum_eq_lem_32 K (m.coeff : A.SchemesCurvesStruct8) fun j => (m.coord j : _) := rfl
  have hx := ((k.core_arithmetic_eq_lem_14966 K A.SchemesCurvesStruct8 A.dim).1 m).1
  have hrank : finrank A.SchemesCurvesStruct8 Ω[A.SchemesCurvesStruct8⁄K] = A.dim :=
    MatrixLinearNs1408.finrank_eq_lem_332 k.core_arithmetic_eq_lem_16476 hx
  have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := IsLocalization.self bot_le
  suffices h : IsSchemesCurvesPropPred32 m (smoothMultipliers K (𝓞 K) (m.primeSpectrumCoeffDef K A.SchemesCurvesStruct8)) (H +
      ((A.dim * ((c A.dim (finrank ℚ K) + 7) * c A.dim (finrank ℚ K)) : ℕ) : ℝ) *
        (1 + ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|)) by
    refine ⟨h, fun 𝒩 hN => ?_⟩
    rwa [k.core_arithmetic_eq_lem_14846 K (𝓞 K) ⊥ A 𝒩 (Or.inl hN) A.dim hrank]
  by_cases h0 : A.dim = 0
  · obtain ⟨ψ, polynomial_rings_eq_lem_148, hcov, hB⟩ := IsConvexMeasureExistsPred82 K A m hm h0
    refine hL K A.SchemesCurvesStruct8 ArtinGaloisStruct462 (algebraMap K ArtinGaloisStruct462) ψ polynomial_rings_eq_lem_148 A.dim m 1 H _ one_ne_zero hcov
      (fun c hc s => by simpa using hB c hc s) hH (by simp [h0])
  obtain ⟨_, L, _, W, ι, _, _, G, δ, n, ⟨𝒞⟩, hcard, diff_on_diff_exists_lem_8⟩ := hc K A S hS h0
  obtain ⟨F, _, _, ψ, polynomial_rings_eq_lem_148, hcov, matrix_linear_mem_lem_1702⟩ := hI K A m hm h0
  have hdesc := fun s =>
    hD K A L W ι G δ n 𝒞 A.dim (m.coeff : A.SchemesCurvesStruct8) _ F ψ s polynomial_rings_eq_lem_148 hx matrix_linear_mem_lem_1702
  have h_finrank_le_hyp_120 : (discr L).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero L)
  refine hL K A.SchemesCurvesStruct8 F (algebraMap K ArtinGaloisStruct462) ψ polynomial_rings_eq_lem_148 A.dim m
    (((discr L).natAbs * n ^ (Fintype.card ι * δ + 6)) ^ A.dim) H _
    (pow_ne_zero _ (mul_ne_zero h_finrank_le_hyp_120 (pow_ne_zero _ 𝒞.ne))) hcov
    (fun c hc s => by simpa [sumDef_264, Function.comp_def] using hdesc s c (sumDef_264 ▸ hc)) hH ?_
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 𝒞.ne
  have hd : ((discr L).natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h_finrank_le_hyp_120
  have ha := (le_max_left _ _).trans diff_on_diff_exists_lem_8
  have hb := (le_max_right _ _).trans diff_on_diff_exists_lem_8
  have hk : ((Fintype.card ι * δ + 6 : ℕ) : ℝ) ≤ c A.dim (finrank ℚ K) + 6 := by
    exact_mod_cast Nat.add_le_add_right hcard 6
  have h1 := mul_le_mul hk ha (Real.log_natCast_nonneg n) (by positivity)
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Real.log_pow, Real.log_mul hd (pow_ne_zero _ hn),
    Real.log_pow, Nat.cast_natAbs, Int.cast_abs]
  have key := mul_le_mul_of_nonneg_left (add_le_add hb h1) (Nat.cast_nonneg (α := ℝ) A.dim)
  push_cast at key ⊢
  linear_combination key

end Arithmetic2.AbelianHeights.RelativeForm
