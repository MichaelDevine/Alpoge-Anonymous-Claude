module
public import Proofs.WittSubspace.CurveReductionWittSubspaceNs820
public import Proofs.MatrixLinear.CurveReductionAbsLe
public import Proofs.WittSubspace.CurveReductionMono
public import Proofs.AbelianHeights.CurveReductionIdealNormIdeal
public import Proofs.ArtinGalois.CurveReductionFinrankSubmoduleEq

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open NumberField IsDedekindDomain AbcStatement Module

theorem WittSubspaceNs820.schemes_curves_mem_lem_38 {F K k L : Type} [Field F] [NumberField F] [Field K] [Field k] [Field L]
    [Algebra F K] [Algebra F k] [Algebra F L] [Algebra K L] [Algebra k L] [IsScalarTower F K L]
    [IsScalarTower F k L] {l : HeightOneSpectrum (𝓞 F)} (r : WittSubspaceNs820 K k L l) {x : K} {n : ℕ} {c : F}
    (hc : l.valuation F c ≤ 1) {h : K} (hh : h ∈ r.submodule_eq_lem_8 x n) : c • h ∈ r.submodule_eq_lem_8 x n := by
  have hh' : r.reduction.ArtinGaloisNs3080 F x r.coord n h := hh
  show r.reduction.ArtinGaloisNs3080 F x r.coord n (c • h)
  refine ⟨Submodule.smul_mem _ c hh'.mem_sections, ?_⟩
  rw [smul_div_assoc, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
  exact mul_mem ((r.liesOver c).2 hc) hh'.mem

private theorem submodule_eq_lem_198 {F K ι : Type} [Field F] [Field K] [Algebra F K] {V : Submodule F K}
    (e : Basis ι F V) : Submodule.span F (Set.range fun a => (e a : K)) = V := by
  have h : (Set.range fun a => (e a : K)) = V.subtype '' Set.range e := by
    rw [← Set.range_comp]
    rfl
  rw [h, Submodule.span_image, e.span_eq, Submodule.map_top, Submodule.range_subtype]

private theorem matrix_linear_prop_of_prime_spectrum_submodule_lem {F K k L : Type} [Field F] [NumberField F] [Field K] [Field k] [Field L]
    [Algebra F K] [Algebra F k] [Algebra F L] [Algebra K L] [Algebra k L] [IsScalarTower F K L]
    [IsScalarTower F k L] {l : HeightOneSpectrum (𝓞 F)} (r : WittSubspaceNs820 K k L l) {x : K} {n : ℕ}
    {ι : Type} [Fintype ι] {u : ι → K} (hu : Submodule.span F (Set.range u) = submoduleDef_2 F k L x n)
    (hiff : ∀ c : ι → F, r.reduction.ArtinGaloisNs3080 F x r.coord n (∑ a, c a • u a) ↔
      ∀ a, algebraMap F L (c a) ∈ r.reduction.W) :
    submodulePrimeSpectrumDef l u = r.submodule_eq_lem_8 x n := by
  ext h
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact (hiff c).2 fun a => (r.liesOver (c a)).2 (hc a)
  · intro hh
    have hh' : r.reduction.ArtinGaloisNs3080 F x r.coord n h := hh
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (hu ▸ hh'.mem_sections)
    exact ⟨c, fun a => (r.liesOver (c a)).1 ((hiff c).1 hh' a), rfl⟩

theorem matrix_linear_prop_of_prime_spectrum_finrank_lem {g d : ℕ} (hg : 2 ≤ g) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (K L : Type) [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
    [Algebra (AlgebraicClosure F) L] [IsScalarTower F K L] [IsScalarTower F (AlgebraicClosure F) L]
    [Algebra.IsPushout F K (AlgebraicClosure F) L] [ArtinGaloisNs1868.V.CoreArithmeticNs2252 (AlgebraicClosure F) L]
    (hgen : ArtinGaloisNs1868.V.genus (AlgebraicClosure F) L = g) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ l ∉ S, IsMvpolyPolyPropPred52 K (AlgebraicClosure F) L l) :
    ∃ (x : K) (hx : Transcendental F x) (r : ∀ l ∉ S, WittSubspaceNs820 K (AlgebraicClosure F) L l) (J : ℝ)
      (e : Fin (abelianHeightsDef_646 g d) → K),
      (SchemesCurvesNs262.mk F K L hd hgen x hx S r).CoreArithmeticNs26 J e := by
  classical
  obtain ⟨x, hx⟩ := artin_galois_eq_lem_4776 F K (AlgebraicClosure F) L
  have hg' : 2 ≤ ArtinGaloisNs1868.V.genus (AlgebraicClosure F) L := hgen ▸ hg
  have := artin_galois_finite_lem_14 (AlgebraicClosure F) L hx 4
  have hr : finrank F (submoduleDef_2 F (AlgebraicClosure F) L x 4) = 7 * (g - 1) := by
    rw [finrank_eq_lem_310 (AlgebraicClosure F) L hx (by norm_num) hg', hgen]
  let b := Module.finBasisOfFinrankEq F _ hr
  let b' : Fin (7 * (g - 1)) → K := fun a => (b a : K)
  have h_submodule_hyp_4 : Submodule.span F (Set.range b') = submoduleDef_2 F (AlgebraicClosure F) L x 4 := submodule_eq_lem_198 b
  have h_lin_indep_hyp_72 : LinearIndependent F b' := by
    have h := b.linearIndependent.map' (submoduleDef_2 F (AlgebraicClosure F) L x 4).subtype (Submodule.ker_subtype _)
    exact h
  have core_arithmetic_eq_lem_3242 : ArtinGaloisNs2170.matrixLinearDef_196 F x x = 1 := (algebraMap K L).injective (by
    rw [artin_galois_eq_lem_6052 (AlgebraicClosure F) L hx,
      ArtinGaloisNs2170.artin_galois_eq_lem_9070 (artin_galois_eq_lem_8542 (AlgebraicClosure F) L hx), map_one])
  obtain ⟨T, hT⟩ := prime_spectrum_exists_of_lin_indep_lem (AlgebraicClosure F) L hx (I := Unit)
    (κ := fun _ => Fin (7 * (g - 1))) (u := fun _ => b') fun _ => h_lin_indep_hyp_72
  have key : ∀ l (hl : l ∉ S), ∃ (r : WittSubspaceNs820 K (AlgebraicClosure F) L l) (u : Fin (7 * (g - 1)) → K),
      Submodule.span F (Set.range u) = submoduleDef_2 F (AlgebraicClosure F) L x 4 ∧
      submodulePrimeSpectrumDef l u = r.submodule_eq_lem_8 x 4 ∧ (l ∉ T → u = b') := by
    intro l hl
    by_cases h_norm_hyp_30 : l ∈ T
    · obtain ⟨coreArithmeticDef_352, MatrixLinearNs380, _, _, _, _, _, R, h_ideal_hyp_142, h_step_hyp_58940⟩ := hS l hl
      obtain ⟨z, hz⟩ := h_step_hyp_58940.artin_galois_exists_lem_418
      obtain ⟨e, -, he⟩ := h_step_hyp_58940.finrank_sum_iff_lem_6 hx hz 4
      let r : WittSubspaceNs820 K (AlgebraicClosure F) L l := ⟨coreArithmeticDef_352, MatrixLinearNs380, R, h_ideal_hyp_142, h_step_hyp_58940, z, hz⟩
      let σ := finCongr hr
      have h_mem_hyp_2074 : Submodule.span F (Set.range fun a => (e (σ.symm a) : K)) =
          submoduleDef_2 F (AlgebraicClosure F) L x 4 := by
        refine Eq.trans ?_ (submodule_eq_lem_198 e)
        congr 1
        exact σ.symm.surjective.range_comp fun a => (e a : K)
      refine ⟨r, _, h_mem_hyp_2074, matrix_linear_prop_of_prime_spectrum_submodule_lem r h_mem_hyp_2074 fun c => ?_, fun h => absurd h_norm_hyp_30 h⟩
      have hs : ∑ a, c a • (e (σ.symm a) : K) = ∑ a, (c ∘ σ) a • (e a : K) := by
        rw [← Equiv.sum_comp σ]
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rw [hs]
      refine (he (c ∘ σ)).trans ⟨fun h a => ?_, fun h a => h (σ a)⟩
      simpa using h (σ.symm a)
    · obtain ⟨coreArithmeticDef_352, MatrixLinearNs380, _, _, _, _, _, R, h_ideal_hyp_142, h_step_hyp_58940, hprim, h_step_hyp_7524⟩ := hT l h_norm_hyp_30
      let r : WittSubspaceNs820 K (AlgebraicClosure F) L l := ⟨coreArithmeticDef_352, MatrixLinearNs380, R, h_ideal_hyp_142, h_step_hyp_58940, x, hprim⟩
      have h1 : ∀ a, b' a / ArtinGaloisNs2170.matrixLinearDef_196 F x x ^ 4 = b' a := fun a => by rw [core_arithmetic_eq_lem_3242, one_pow, div_one]
      have ho : R.MatrixLinearNs2368 fun a => algebraMap K L (b' a / ArtinGaloisNs2170.matrixLinearDef_196 F x x ^ 4) := by
        simpa only [h1] using h_step_hyp_7524 ()
      exact ⟨r, b', h_submodule_hyp_4, matrix_linear_prop_of_prime_spectrum_submodule_lem r h_submodule_hyp_4
        (MatrixLinearNs112.MatrixLinearNs2368.sum_iff_lem_40 (fun a => (b a).2) ho), fun _ => rfl⟩
  choose r u hu hloc h_step_hyp_98 using key
  let U : HeightOneSpectrum (𝓞 F) → Fin (7 * (g - 1)) → K := fun l => if hl : l ∈ S then b' else u l hl
  have hUS : ∀ l ∈ S, U l = b' := fun l hl => by simp [U, hl]
  have hU : ∀ l (hl : l ∉ S), U l = u l hl := fun l hl => by simp [U, hl]
  obtain ⟨e, he, h_le_hyp_4608⟩ := submodule_eq_of_prime_spectrum_finrank_lem hd b' h_lin_indep_hyp_72 U (fun l => by
      by_cases h : l ∈ S
      · rw [hUS l h]
      · rw [hU l h, hu l h, h_submodule_hyp_4]) T (fun l hl => by
      by_cases h : l ∈ S
      · rw [hUS l h]
      · rw [hU l h, h_step_hyp_98 l h hl])
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := witt_subspace_exists_lem_158 (F := F) (m := 8 * g - 8) e
  refine ⟨x, hx, r, J, e, ⟨⟨he.trans h_submodule_hyp_4, matrix_eq_zero_lem_168⟩, fun l hl => ?_⟩⟩
  exact (h_le_hyp_4608 l).trans (by rw [hU l hl, hloc l hl])

end Arithmetic2.CurveReduction
