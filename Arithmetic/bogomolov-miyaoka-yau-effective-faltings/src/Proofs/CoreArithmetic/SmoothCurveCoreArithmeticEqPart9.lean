import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticStruct160

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

theorem core_arithmetic_eq_lem_24428 : IsCoreArithmeticEqPred2996 := by
  intro b artin_galois_eq_lem_3870 matrix_linear_ne_zero_lem_686 hkf hfr matrix_linear_mem_lem_1702 F K _ _ _ _ g w O j hO hg ht 𝒜 P₀ T h𝒜 hP₀ hT hoff h_step_hyp_14294 h_eq_hyp_1204
  have : PerfectField F := PerfectField.ofCharZero
  obtain ⟨⟨h_step_hyp_16378, hfin⟩, -⟩ := b.val_fld_908 F K w O 𝒜 g hO
  have h_eq_hyp_9734 : IsFunctionField F K := (((b.val_fld_2050 F K).1 g).1 hg).1
  let M : ArtinGaloisNs80 := { O := O, F := F, K := K, function := h_eq_hyp_9734, artin_galois_iff_of_mvpoly_poly_lem_72 := 𝒜, atlas := h𝒜 }
  obtain ⟨Γ⟩ := b.val_fld_5308 M
  let _ := Γ.field
  let _ : Algebra M.PolynomialRingsStruct14 Γ.L := Γ.algebra
  obtain ⟨h_ideal_mem_hyp_64, φ₀, h_le_hyp_9902, h_step_hyp_53686⟩ := b.val_fld_5950 M Γ g hg
  obtain ⟨-, matrix_linear_le_lem_796, -, hconst, -⟩ := b.val_fld_5492 M Γ
  have h_step_hyp_6472 : Γ.ρ '' {f | f.1 ∈ (algebraMap F K).range} = (algebraMap M.PolynomialRingsStruct14 Γ.L).range := by
    ext y
    constructor
    · rintro ⟨f, ⟨a, ha⟩, rfl⟩
      have hmem : algebraMap M.F M.K a ∈ Γ.V := ha ▸ f.2
      obtain ⟨c, rfl⟩ := (hconst a).1 hmem
      have hf : f = ⟨_, Γ.base c⟩ :=
        Subtype.ext (by rw [← ha]; exact (IsScalarTower.algebraMap_apply M.O M.F M.K c).symm)
      exact ⟨IsLocalRing.residue M.O c, by rw [hf, Γ.const]⟩
    · rintro ⟨r, rfl⟩
      obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective r
      exact ⟨⟨_, Γ.base c⟩,
        ⟨algebraMap M.O M.F c, (IsScalarTower.algebraMap_apply M.O M.F M.K c).symm⟩, Γ.const c⟩
  have core_arithmetic_exists_lem_758 : IsMatrixLinearEqPred1266 g w.1 φ₀ := by
    refine ⟨M.PolynomialRingsStruct14, Γ.L, inferInstance, inferInstance, inferInstance, Γ.ρ, fun a => ?_, Γ.combinatorics_graph_eq_lem_462, h_step_hyp_6472,
      h_ideal_mem_hyp_64, fun h => h_le_hyp_9902 ?_, h_step_hyp_53686⟩
    · refine (hconst a).trans ⟨fun ⟨c, hc⟩ => hc ▸ (hO _).1 c.2, fun h => ⟨⟨a, (hO a).2 h⟩, rfl⟩⟩
    · obtain ⟨r, hr⟩ := h
      exact hr ▸ isAlgebraic_algebraMap r
  obtain ⟨μ, Φ, -, -, hn⟩ := matrix_linear_ne_zero_lem_686 F K g w O j hO hg ht Γ.V φ₀ core_arithmetic_exists_lem_758
  obtain ⟨φ, -, -, -, hφ⟩ := hn (2 * g + 1) (by omega)
  have hfoc : IsSchemesCurvesLtPred g w.1 j φ := hφ (by omega)
  obtain ⟨hB, hadj, -, -⟩ := hfr F K g w O j hO hg ht Γ.V φ hfoc
  have h_step_hyp_9030 : Transcendental F φ.1 := by
    have hneg := hfoc.2.2
    exact (artin_galois_eq_lem_3870 F K g j hg ht φ.1 (-(j φ.1).order).toNat hfoc.2.1 (by omega) (by omega)).1
  obtain ⟨h_step_hyp_20732, h_step_hyp_26934⟩ := hkf F K g w O j hO hg ht Γ.V φ M.PolynomialRingsStruct14 Γ.L Γ.ρ hfoc.1 Γ.combinatorics_graph_eq_lem_462 h_step_hyp_6472
  have h_iff_hyp_64 : ∀ f, Field.IsArtinGaloisExistsPred56 j f ↔ ∀ P ≠ P₀, Over F P → f ∈ P := by
    intro f
    constructor
    · intro hf P coeff_ne_zero_of_val_lem hP
      refine hf P hP ?_
      by_contra hno
      push Not at hno
      exact coeff_ne_zero_of_val_lem (ValuationSubring.ext _ _ fun y => ⟨fun hy => (hP₀ y).1 (hno y hy),
        fun hy => (b.prime_abs_eq_lem F K g j hg ht).2 P hP hno y ((hP₀ y).2 hy)⟩)
    · rintro hf P hP ⟨y, hy, hyo⟩
      refine hf P ?_ hP
      rintro rfl
      exact absurd ((hP₀ y).2 hy) (not_le.2 hyo)
  have h_step_hyp_3354 : Over F P₀ := fun c => (hP₀ _).1 (by
    rw [AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.order_C])
  have h_ne_hyp_338 : P₀ ≠ ⊤ := by
    obtain ⟨t, h_ne_hyp_304⟩ := ht
    intro h
    have matrix_linear_exists_lem_1318 : j t ≠ 0 := by
      intro h0
      rw [h0, HahnSeries.order_zero] at h_ne_hyp_304
      exact one_ne_zero h_ne_hyp_304.symm
    have hle : 0 ≤ (j t⁻¹).order := (hP₀ _).2 (by rw [h]; exact ValuationSubring.mem_top _)
    have htne : t ≠ 0 := fun h0 => matrix_linear_exists_lem_1318 (by rw [h0, map_zero])
    have hinv : j t⁻¹ * j t = 1 := by rw [← map_mul, inv_mul_cancel₀ htne, map_one]
    have coeff_ne_zero_of_val_lem : j t⁻¹ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hinv; exact zero_ne_one hinv
    have h_step_hyp_30152 := congrArg HahnSeries.order hinv
    rw [HahnSeries.order_mul coeff_ne_zero_of_val_lem matrix_linear_exists_lem_1318, HahnSeries.order_one, h_ne_hyp_304] at h_step_hyp_30152
    omega
  have hout : SchemesCurvesStruct280 Γ P₀ T (convex_measure_eq_lem_122 O φ.1) :=
    { finite := hT
      off := hoff
      place := by
        intro P hP
        rcases Set.mem_insert_iff.1 hP with rfl | hP
        · exact ⟨h_step_hyp_3354, h_ne_hyp_338⟩
        · exact h_step_hyp_14294 P hP
      core_arithmetic_prop_of_prime_lem_8 := h_eq_hyp_1204
      mem := fun f => (hB f).trans (and_comm.trans (and_congr_right' (h_iff_hyp_64 f)))
      generic := by
        rw [hadj]
        exact (b.val_fld_1666 F K h_eq_hyp_9734.1 φ.1 h_step_hyp_9030).1.1
      fibre := ⟨convex_measure_eq_lem_122 M.PolynomialRingsStruct14 (Γ.ρ φ), h_step_hyp_26934.symm, (b.val_fld_1666 M.PolynomialRingsStruct14 Γ.L matrix_linear_le_lem_796 (Γ.ρ φ) h_step_hyp_20732).1.1⟩ }
  exact ⟨Γ.V, φ, hfoc, matrix_linear_mem_lem_1702 M Γ P₀ T _ hout⟩

end Arithmetic2.SmoothCurve
