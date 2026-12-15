module
public import Proofs.SchemesCurves.CompleteVarietiesLogStruct14
public import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing

@[expose] public section

noncomputable section

namespace Arithmetic2.CompleteVarieties.SchemesCurvesNs300
open AlgebraicGeometry Module Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties Arithmetic2.CompleteVarieties.SchemesCurvesPointsNs

variable {k : Type} [Field k] {V : SchemesCurvesPointsNs k}

private theorem schemes_curves_exists_of_sum_lem_4 (h_eq_hyp_5290 : IsSumExistsPred68) {x : V.X}
    {z : Fin V.dim → V.K} (hz : ∀ i, PolynomialRingsNs314 x (z i))
    (hgen : ∀ f, PolynomialRingsNs314 x f → ∃ c : Fin V.dim → V.K, (∀ l, PolynomialRingsNs314 x (c l)) ∧
      KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K (z l))
    {ω : ⋀[V.K]^V.dim Ω[V.K⁄k]} (hω : IsIdealSumExistsPred x ω) :
    ∃ s, PolynomialRingsNs314 x s ∧ ω = s • finrankSubmoduleMatrixDef z := by
  obtain ⟨T, c, a, hc, ha, rfl⟩ := hω
  choose y hy using hz
  choose c' hc' using hc
  choose a' ha' using ha
  obtain ⟨s, hs⟩ := h_eq_hyp_5290 k V.K (V.X.presheaf.stalk x) V.dim y (fun b => by
    obtain ⟨e, he, hD⟩ := hgen _ ⟨b, rfl⟩
    choose e' matrix_linear_eq_zero_lem_1192 using he
    exact ⟨e', by simp only [matrix_linear_eq_zero_lem_1192, hy]; exact hD⟩) T c' a'
  refine ⟨algebraMap _ V.K s, ⟨s, rfl⟩, ?_⟩
  simp only [hc', ha', hy] at hs
  exact hs

private theorem schemes_curves_eq_of_lin_indep_lem (hK : SchemesCurvesNs884) {z : Fin V.dim → V.K}
    (hz : LinearIndependent V.K fun l => KaehlerDifferential.D k V.K (z l)) :
    finrankSubmoduleMatrixDef z ≠ 0 ∧ ∀ ω : ⋀[V.K]^V.dim Ω[V.K⁄k], ∃ g : V.K, ω = g • finrankSubmoduleMatrixDef z := by
  have hr := hK k V
  have := FiniteDimensional.of_rank_eq_nat hr
  have hcard : Fintype.card (Fin V.dim) = finrank V.K Ω[V.K⁄k] := by
    rw [Fintype.card_fin, finrank_eq_of_rank_eq hr]
  let b : Basis (Fin V.dim) V.K Ω[V.K⁄k] :=
    Basis.mk hz (hz.span_eq_top_of_card_eq_finrank' hcard).ge
  have hwz : finrankSubmoduleMatrixDef z = exteriorPower.ιMulti V.K V.dim b :=
    congrArg _ (funext fun l => (Basis.mk_apply hz _ l).symm)
  let φ := exteriorPower.alternatingMapLinearEquiv b.det
  have hφ : φ (finrankSubmoduleMatrixDef z) = 1 := by
    rw [hwz, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Basis.det_self]
  have key : ∀ v, exteriorPower.ιMulti V.K V.dim v = b.det v • finrankSubmoduleMatrixDef z := by
    intro v
    have h := b.ext_alternating (f := exteriorPower.ιMulti V.K V.dim (M := Ω[V.K⁄k]))
      (g := (LinearMap.toSpanSingleton V.K _ (finrankSubmoduleMatrixDef z)).compAlternatingMap b.det) fun i hi => by
        let σ : Equiv.Perm (Fin V.dim) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
        change exteriorPower.ιMulti V.K V.dim (b ∘ σ) = b.det (b ∘ σ) • finrankSubmoduleMatrixDef z
        rw [AlternatingMap.map_perm, AlternatingMap.map_perm, Basis.det_self, hwz]
        simp only [Units.smul_def]
        exact (smul_one_smul V.K _ _).symm
    exact congrArg (fun F => F v) h
  refine ⟨fun h => by simp [h] at hφ, fun ω => ⟨φ ω, ?_⟩⟩
  have coreArithmeticDef_2274 : (LinearMap.id : ⋀[V.K]^V.dim Ω[V.K⁄k] →ₗ[V.K] _) =
      (LinearMap.toSpanSingleton V.K _ (finrankSubmoduleMatrixDef z)) ∘ₗ φ := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply, φ, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    exact key v
  exact congrArg (fun F => F ω) coreArithmeticDef_2274

private theorem schemes_curves_mem_lem_58 {ι : Type} [Finite ι] {x : V.X} {c : ι → V.K}
    (hc : ∀ i, PolynomialRingsNs314 x (c i)) :
    ∃ W : V.X.Opens, x ∈ W ∧ ∀ y ∈ W, ∀ i, PolynomialRingsNs314 y (c i) := by
  choose W hxW hW using fun i => schemes_curves_mem_lem_404 (hc i)
  exact ⟨⟨⋂ i, (W i : Set V.X), isOpen_iInter_of_finite fun i => (W i).isOpen⟩,
    Set.mem_iInter.2 hxW, fun y hy i => hW i y (Set.mem_iInter.1 hy i)⟩

private theorem schemes_curves_mem_lem_212 (x : V.X) : ∃ U : V.X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    V.X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU⟩

private theorem schemes_curves_prop_lem_104 (hCE : SchemesCurvesNs688) (hCB : LinIndepSumStruct12)
    (hK : SchemesCurvesNs884) (h_eq_hyp_5290 : IsSumExistsPred68) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) (hω : ω ≠ 0) :
    ∃ D : V.SchemesCurvesNs8, D.IsSchemesCurvesIffPred46 ω := by
  choose U hxU using fun x : V.X => schemes_curves_mem_lem_212 x
  choose s t ht using fun x => hCE k V (U x) ⟨x, hxU x⟩
  choose I hI hgen using fun x => hCB k V (U x) (s x) (t x) x (ht x) (hxU x)
  have hreg : ∀ x, ∀ y ∈ (U x).1, ∀ j, PolynomialRingsNs314 y (t x j) := fun x y hy j =>
    ((ht x) (t x j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) y hy
  have mvpoly_poly_submodule_exists_lem_6 := fun x => schemes_curves_eq_of_lin_indep_lem hK (z := t x ∘ I x) (hI x)
  choose g hg using fun x => (mvpoly_poly_submodule_exists_lem_6 x).2 ω
  have hg0 : ∀ x, g x ≠ 0 := fun x h => hω (by rw [hg x, h, zero_smul])
  have h_step_hyp_47996 : ∀ x, ∃ W : V.X.Opens, x ∈ W ∧ ∀ y ∈ W, y ∈ (U x).1 ∧ ∀ f, PolynomialRingsNs314 y f →
      ∃ c : Fin V.dim → V.K, (∀ l, PolynomialRingsNs314 y (c l)) ∧
        KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K ((t x ∘ I x) l) := by
    intro x
    choose c hc hD using fun j => hgen x (t x j) (hreg x x (hxU x) j)
    obtain ⟨W, hxW, hW⟩ := schemes_curves_mem_lem_58 (x := x)
      (c := fun p : Fin (s x) × Fin V.dim => c p.1 p.2) fun p => hc p.1 p.2
    refine ⟨W ⊓ (U x).1, ⟨hxW, hxU x⟩, fun y hy => ⟨hy.2, fun f hf => ?_⟩⟩
    obtain ⟨J, -, matrix_eq_zero_lem_168⟩ := hCB k V (U x) (s x) (t x) y (ht x) hy.2
    obtain ⟨e, he, hDf⟩ := matrix_eq_zero_lem_168 f hf
    refine ⟨fun l => ∑ m, e m * c (J m) l, fun l => ?_, ?_⟩
    · exact (localRing y).sum_mem fun m _ => (localRing y).mul_mem (he m) (hW y hy.1 (J m, l))
    · simp only [Function.comp_apply, Finset.sum_smul, mul_smul]
      rw [hDf, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hD (J m), Finset.smul_sum]
  choose W hxW hW using h_step_hyp_47996
  have h_le_hyp_8720 : ∀ x y, y ∈ W x → ∀ ω', IsIdealSumExistsPred y ω' →
      ∃ a, PolynomialRingsNs314 y a ∧ ω' = a • finrankSubmoduleMatrixDef (t x ∘ I x) := fun x y hy _ h =>
    schemes_curves_exists_of_sum_lem_4 h_eq_hyp_5290 (fun i => hreg x y (hW x y hy).1 (I x i)) (hW x y hy).2 h
  have hwx : ∀ x y, y ∈ (U x).1 → IsIdealSumExistsPred y (finrankSubmoduleMatrixDef (t x ∘ I x)) := fun x y hy =>
    ⟨1, fun _ => 1, fun _ => t x ∘ I x, fun _ => (localRing y).one_mem,
      fun _ i => hreg x y hy (I x i), by rw [Fin.sum_univ_one, one_smul]⟩
  have h_eq_hyp_4880 : ∀ x y, y ∈ W x → PolynomialRingsNs314 y (g x / g y) := by
    intro x y hy
    obtain ⟨a, ha, he⟩ := h_le_hyp_8720 x y hy _ (hwx y y (hW y y (hxW y)).1)
    have h : g x = g y * a := smul_left_injective V.K (mvpoly_poly_submodule_exists_lem_6 x).1 (by
      simp only
      rw [← hg x, mul_smul, ← he, ← hg y])
    rw [h, mul_div_cancel_left₀ _ (hg0 y)]
    exact ha
  have h_mem_hyp_3296 : ∀ x y, y ∈ W x → PolynomialRingsNs314 y (g y / g x) := by
    intro x y hy
    obtain ⟨a, ha, he⟩ := h_le_hyp_8720 y y (hxW y) _ (hwx x y (hW x y hy).1)
    have h : g y = g x * a := smul_left_injective V.K (mvpoly_poly_submodule_exists_lem_6 y).1 (by
      simp only
      rw [← hg y, mul_smul, ← he, ← hg x])
    rw [h, mul_div_cancel_left₀ _ (hg0 x)]
    exact ha
  refine ⟨⟨g, fun x => ⟨W x, hxW x, fun y hy => ⟨div_ne_zero (hg0 x) (hg0 y), h_eq_hyp_4880 x y hy,
    by rw [inv_div]; exact h_mem_hyp_3296 x y hy⟩⟩⟩, hω, fun x f => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨a, ha, he⟩ := h_le_hyp_8720 x x (hxW x) _ h
    have matrix_eq_lem_2288 : f * g x = a := smul_left_injective V.K (mvpoly_poly_submodule_exists_lem_6 x).1 (by
      simp only
      rw [mul_smul, ← hg x, he])
    exact matrix_eq_lem_2288 ▸ ha
  · refine ⟨1, fun _ => f * g x, fun _ => t x ∘ I x, fun _ => h,
      fun _ i => hreg x x (hxU x) (I x i), ?_⟩
    rw [Fin.sum_univ_one, mul_smul, ← hg x]

end Arithmetic2.CompleteVarieties.SchemesCurvesNs300

namespace Arithmetic2.CompleteVarieties
open AlgebraicGeometry Arithmetic2.CompleteVarieties.SchemesCurvesNs300

theorem schemes_curves_eq_lem_3204 : SchemesCurvesNs300 := by
  intro hCE _ hCB hK h_eq_hyp_5290 k _ V
  refine ⟨fun ω hω => schemes_curves_prop_lem_104 hCE hCB hK h_eq_hyp_5290 ω hω, ?_⟩
  obtain ⟨U, hU⟩ := schemes_curves_mem_lem_212 (genericPoint V.X)
  obtain ⟨s, t, ht⟩ := hCE k V U ⟨_, hU⟩
  obtain ⟨I, hI, -⟩ := hCB k V U s t _ ht hU
  obtain ⟨D, hD⟩ := schemes_curves_prop_lem_104 hCE hCB hK h_eq_hyp_5290 _
    (schemes_curves_eq_of_lin_indep_lem hK (z := t ∘ I) hI).1
  exact ⟨D, _, hD⟩

end Arithmetic2.CompleteVarieties
