import Proofs.MatrixLinear.Count2MvpolyPolySubmodule

noncomputable section

namespace Arithmetic2.MilnorWood.Count2

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space2 matrixNormSumDef)

namespace MatrixLinearNs244

open MvPolynomial
open Classical

def matrix_linear_prop_of_mvpoly_poly_lem_16 (ι : Type) [Fintype ι] : (ι → ℂ) →ₗ[ℂ] MvPolynomial ι ℂ :=
  ∑ i, (LinearMap.proj i : (ι → ℂ) →ₗ[ℂ] ℂ).smulRight (X i)

lemma mvpoly_poly_sum_eq_lem_84 {ι : Type} [Fintype ι] (w : ι → ℂ) : matrix_linear_prop_of_mvpoly_poly_lem_16 ι w = ∑ i, w i • X i := by
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16]

def sum_eq_lem_32 {ι : Type} [Fintype ι] (f : (ι → ℂ) →ₗ[ℂ] ℂ) : MvPolynomial ι ℂ :=
  ∑ i, C (f fun j => if i = j then 1 else 0) * X i

lemma polynomial_rings_prop_of_mvpoly_poly_lem_26 {ι : Type} [Fintype ι] (f : (ι → ℂ) →ₗ[ℂ] ℂ) (w : ι → ℂ) :
    eval w (sum_eq_lem_32 f) = f w := by
  rw [LinearMap.pi_apply_eq_sum_univ f w]
  simp [sum_eq_lem_32, mul_comm]

lemma matrix_linear_prop_lem_1362 {ι : Type} [Fintype ι] (f : (ι → ℂ) →ₗ[ℂ] ℂ) :
    (sum_eq_lem_32 f).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ i

lemma matrix_linear_ne_zero_lem_174 {ι : Type} [Fintype ι] (f : (ι → ℂ) →ₗ[ℂ] ℂ) (hf : f ≠ 0) : sum_eq_lem_32 f ≠ 0 := by
  intro h
  apply hf
  refine LinearMap.ext fun w => ?_
  simpa [h] using (polynomial_rings_prop_of_mvpoly_poly_lem_26 f w).symm

lemma ideal_exists_of_prime_lem {M ι : Type} [AddCommGroup M] [Module ℂ M] [Fintype ι]
    (φ : MvPolynomial ι ℂ →ₐ[ℂ] Module.End ℂ M) (hk : ∀ q, (∀ i, φ (X i) q = 0) → q = 0)
    (s : Finset M) :
    ∃ (P : MvPolynomial ι ℂ) (e : ℕ), P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ w, eval w P ≠ 0 →
      ∀ q ∈ Submodule.span ℂ (s : Set M), φ (matrix_linear_prop_of_mvpoly_poly_lem_16 ι w) q = 0 → q = 0 := by
  let R := MvPolynomial ι ℂ
  let _ : Module R M := Module.compHom M φ.toRingHom
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ (r : R) (m : M), r • m = φ r m := fun _ _ => rfl
  have : IsScalarTower ℂ R M := ⟨fun c r m => by simp [polynomial_rings_eq_of_mvpoly_poly_lem_560, map_smul]⟩
  let N := Submodule.span R (s : Set M)
  have hfin := associatedPrimes.finite R N
  let V : Ideal R → Submodule ℂ (ι → ℂ) := fun p => (p.restrictScalars ℂ).comap (matrix_linear_prop_of_mvpoly_poly_lem_16 ι)
  have hex : ∀ p : Ideal R, ∃ f : (ι → ℂ) →ₗ[ℂ] ℂ, V p < ⊤ → f ≠ 0 ∧ V p ≤ LinearMap.ker f := by
    intro p
    by_cases h : V p < ⊤
    · obtain ⟨f, hf, hle⟩ := (V p).exists_le_ker_of_lt_top h
      exact ⟨f, fun _ => ⟨hf, hle⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose f hf using hex
  have hlt : ∀ p ∈ associatedPrimes R N, V p < ⊤ := by
    intro p hp
    rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hp
    obtain ⟨hpr, x, rfl⟩ := hp
    rw [lt_top_iff_ne_top]
    intro htop
    apply hpr.ne_top
    rw [Ideal.eq_top_iff_one, Submodule.mem_colon_singleton, one_smul]
    have hx : x = 0 := by
      apply Subtype.ext
      apply hk
      intro i
      have hi : (fun j => if i = j then (1 : ℂ) else 0) ∈ V (Submodule.colon ⊥ {x}) := by
        rw [htop]; trivial
      have hi' : matrix_linear_prop_of_mvpoly_poly_lem_16 ι (fun j => if i = j then (1 : ℂ) else 0) = X i := by
        simp [mvpoly_poly_sum_eq_lem_84]
      simp only [V, Submodule.mem_comap, Submodule.restrictScalars_mem, hi',
        Submodule.mem_colon_singleton, Submodule.mem_bot] at hi
      exact congrArg Subtype.val hi
    simp [hx]
  refine ⟨∏ p ∈ hfin.toFinset, sum_eq_lem_32 (f p), ∑ p ∈ hfin.toFinset, 1, ?_, ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro p hp
    rw [Set.Finite.mem_toFinset] at hp
    exact matrix_linear_ne_zero_lem_174 _ (hf p (hlt p hp)).1
  · exact IsHomogeneous.prod _ _ _ fun p _ => matrix_linear_prop_lem_1362 _
  · intro w hw q hq polynomial_rings_eq_lem_1442
    by_contra coeff_ne_zero_of_val_lem
    have h_dvd_hyp_110 : q ∈ N := Submodule.span_le_restrictScalars ℂ R (s : Set M) hq
    have hreg : ¬ IsSMulRegular N (matrix_linear_prop_of_mvpoly_poly_lem_16 ι w) := by
      intro hr
      apply coeff_ne_zero_of_val_lem
      have : (⟨q, h_dvd_hyp_110⟩ : N) = 0 := by
        apply hr
        apply Subtype.ext
        simp [polynomial_rings_eq_of_mvpoly_poly_lem_560, polynomial_rings_eq_lem_1442]
      exact congrArg Subtype.val this
    have hmem : matrix_linear_prop_of_mvpoly_poly_lem_16 ι w ∈ ⋃ p ∈ associatedPrimes R N, (p : Set R) := by
      rw [biUnion_associatedPrimes_eq_compl_regular R N]
      exact hreg
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨p, hp, hwp⟩ := hmem
    apply hw
    rw [map_prod, Finset.prod_eq_zero_iff]
    refine ⟨p, hfin.mem_toFinset.2 hp, ?_⟩
    rw [polynomial_rings_prop_of_mvpoly_poly_lem_26]
    exact (hf p (hlt p hp)).2 (show w ∈ V p from hwp)

end MatrixLinearNs244

theorem MatrixLinearNs244 : MvpolyPolySubmoduleStruct2 := by
  intro M ι _ _ _ T A hc hk hA
  classical
  obtain ⟨s, rfl⟩ := hA
  let S : Set (Module.End ℂ M) := Set.range T
  have hS : S.Pairwise Commute := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -
    exact hc i j
  have := Algebra.isMulCommutative_adjoin ℂ hS
  let _ : CommRing (Algebra.adjoin ℂ S) :=
    { (inferInstance : Ring (Algebra.adjoin ℂ S)) with
      mul_comm := fun a b => this.is_comm.comm a b }
  let ψ : MvPolynomial ι ℂ →ₐ[ℂ] Algebra.adjoin ℂ S :=
    MvPolynomial.aeval fun i => ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let φ : MvPolynomial ι ℂ →ₐ[ℂ] Module.End ℂ M := (Algebra.adjoin ℂ S).val.comp ψ
  have h_step_hyp_15812 : ∀ i, φ (MvPolynomial.X i) = T i := by
    intro i
    simp [φ, ψ]
  obtain ⟨P, e, hP, h_step_hyp_40060, h_eq_hyp_998⟩ := MatrixLinearNs244.ideal_exists_of_prime_lem φ
    (fun q hq => hk q fun i => by simpa [h_step_hyp_15812] using hq i) s
  refine ⟨P, e, hP, h_step_hyp_40060, fun w hw q hq polynomial_rings_eq_lem_1442 => h_eq_hyp_998 w hw q hq ?_⟩
  simpa [MatrixLinearNs244.mvpoly_poly_sum_eq_lem_84, map_sum, map_smul, h_step_hyp_15812] using polynomial_rings_eq_lem_1442

end Arithmetic2.MilnorWood.Count2
