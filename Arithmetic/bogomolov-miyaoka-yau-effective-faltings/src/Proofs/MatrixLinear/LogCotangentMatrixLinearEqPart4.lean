module
public import Proofs.PolynomialRings.MatrixLinearNs708PolynomialRingsLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Arithmetic2.V.EffectiveForm

namespace ArtinGaloisNs2970

variable {S : MatrixLinearNs708} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]

private theorem matrix_linear_eq_lem_11204 (σ : Ω ≃ₐ[S.k] Ω) (e : S.E) :
    ∃ e', algebraMap S.E Ω e' = σ (algebraMap S.E Ω e) := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have hint : IsIntegral S.k e := Algebra.IsIntegral.isIntegral e
  have core_arithmetic_eq_zero_lem_46 : (minpoly S.k e).map (algebraMap S.k S.E) ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hint)
  refine Polynomial.Splits.mem_range_of_isRoot (IsAlgClosed.splits _) core_arithmetic_eq_zero_lem_46 ?_
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.IsRoot, Polynomial.eval_map_algebraMap,
    Polynomial.aeval_algHom_apply, Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero, map_zero]

private def artinGaloisDef_256 (σ : Ω ≃ₐ[S.k] Ω) (D : Derivation S.E Ω Ω) : Derivation S.E Ω Ω where
  toFun x := σ.symm (D (σ x))
  map_add' x y := by simp only [map_add]
  map_smul' c x := by
    obtain ⟨c', hc'⟩ := matrix_linear_eq_lem_11204 σ c
    have h1 : σ.symm (algebraMap S.E Ω c') = algebraMap S.E Ω c := by rw [hc', AlgEquiv.symm_apply_apply]
    simp only [Algebra.smul_def, map_mul, RingHom.id_apply, ← hc']
    rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def, map_mul, h1]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    show σ.symm (D (σ (x * y))) = x * σ.symm (D (σ y)) + y * σ.symm (D (σ x))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.symm_apply_apply]

private theorem matrix_linear_eq_lem_13802 (σ : Ω ≃ₐ[S.k] Ω) (D : Derivation S.E Ω Ω) (x : Ω) :
    artinGaloisDef_256 σ D x = σ.symm (D (σ x)) := rfl

private theorem artin_galois_eq_lem_7784 (σ : Ω ≃ₐ[S.k] Ω) (D : Derivation S.E Ω Ω) (Q : S.G.CoreArithmeticNs62 Ω)
    (b : Fin S.ω.g) :
    S.artinGaloisDef_1510 D (S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) Q) b = σ (S.artinGaloisDef_1510 (artinGaloisDef_256 σ D) Q b) :=
  S.G.abelian_heights_eq_lem_336 S.homogeneous (σ : Ω →ₐ[S.k] Ω) b ((artinGaloisDef_256 σ D).restrictScalars S.k)
    (D.restrictScalars S.k) (fun t => by
      show D (σ t) = σ (σ.symm (D (σ t)))
      rw [AlgEquiv.apply_symm_apply]) Q

private theorem sum_eq_lem_1232 {E : Type} [Field E] {p g : ℕ} (lam : Fin p → Fin g → E) (h_step_hyp_60558 : Fin g → E)
    (h : ∀ v : Fin g → E, (∀ i, ∑ b, lam i b * v b = 0) → ∑ b, h_step_hyp_60558 b * v b = 0) :
    ∃ c : Fin p → E, ∀ b, h_step_hyp_60558 b = ∑ i, c i * lam i b := by
  let L : Fin p → (Fin g → E) →ₗ[E] E := fun i => ∑ b, lam i b • LinearMap.proj b
  let K : (Fin g → E) →ₗ[E] E := ∑ b, h_step_hyp_60558 b • LinearMap.proj b
  have hL : ∀ i v, L i v = ∑ b, lam i b * v b := fun i v => by simp [L]
  have hK : ∀ v, K v = ∑ b, h_step_hyp_60558 b * v b := fun v => by simp [K]
  have hLK : ⨅ i, LinearMap.ker (L i) ≤ LinearMap.ker K := fun v core_arithmetic_eq_lem_15176 => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, hL] at core_arithmetic_eq_lem_15176
    rw [LinearMap.mem_ker, hK]
    exact h v core_arithmetic_eq_lem_15176
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 (mem_span_of_iInf_ker_le_ker hLK)
  refine ⟨c, fun b => ?_⟩
  have := LinearMap.congr_fun hc (Pi.single b 1)
  rw [hK, LinearMap.sum_apply] at this
  simp only [LinearMap.smul_apply, hL, smul_eq_mul] at this
  simpa [Pi.single_apply] using this.symm

theorem sum_prop_lem_54 {S : MatrixLinearNs708} {g : ℕ} {θ : S.k} {Ω C : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [Field C] [Algebra C Ω] {P : S.G.CoreArithmeticNs62 Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} (Γ : S.PolynomialRingsNs1844 g θ P o ξ C) (σ : Ω ≃ₐ[S.k] Ω) (hσ : ∀ l, σ (ξ l) = ξ l)
    (a : S.G.CoreArithmeticNs62 Ω)
    (ha : ∀ (D : Derivation S.E Ω Ω) i, ∑ b, Γ.lam i b • S.artinGaloisDef_1510 D a b = ∑ b, Γ.lam i b • S.artinGaloisDef_1510 D P b)
    (D : Derivation S.E Ω Ω) (i : Fin Γ.p) :
    ∑ b, Γ.lam i b • S.artinGaloisDef_1510 D (S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) a) b =
      ∑ b, Γ.lam i b • S.artinGaloisDef_1510 D P b := by
  classical
  have hP : S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) P = P := by
    have h := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (σ : Ω →ₐ[S.k] Ω) Γ.convex_measure_prop_lem_1812
    have e : (fun l => (σ : Ω →ₐ[S.k] Ω) (ξ l)) = ξ := funext fun l => hσ l
    rw [e] at h
    exact h.ext Γ.convex_measure_prop_lem_1812
  choose μ hμ using matrix_linear_eq_lem_11204 (S := S) σ.symm
  choose ν hν using matrix_linear_eq_lem_11204 (S := S) σ
  have hconj : ∀ Q : S.G.CoreArithmeticNs62 Ω, ∑ b, Γ.lam i b • S.artinGaloisDef_1510 D (S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) Q) b =
      σ (∑ b, μ (Γ.lam i b) • S.artinGaloisDef_1510 (artinGaloisDef_256 σ D) Q b) := by
    intro Q
    simp only [artin_galois_eq_lem_7784, Algebra.smul_def, map_sum, map_mul, hμ, AlgEquiv.apply_symm_apply]
  have det_exists_lem_30 : ∀ v : Fin S.ω.g → S.E, (∀ j, ∑ b, Γ.lam j b * v b = 0) → ∑ b, μ (Γ.lam i b) * v b = 0 := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨D₀, h_eq_hyp_3386⟩ := (Γ.constant v).1 core_arithmetic_eq_lem_15176
    have h_step_hyp_16948 : artinGaloisDef_256 σ (artinGaloisDef_256 σ.symm D₀) = D₀ :=
      Derivation.ext fun x => by simp [matrix_linear_eq_lem_13802]
    have hv' : ∀ j, ∑ b, Γ.lam j b * ν (v b) = 0 := by
      refine (Γ.constant _).2 ⟨artinGaloisDef_256 σ.symm D₀, funext fun b => ?_⟩
      rw [← hP, artin_galois_eq_lem_7784, h_step_hyp_16948, h_eq_hyp_3386, hν]
    apply (algebraMap S.E Ω).injective
    apply σ.injective
    calc σ (algebraMap S.E Ω (∑ b, μ (Γ.lam i b) * v b)) = algebraMap S.E Ω (∑ b, Γ.lam i b * ν (v b)) := by
          simp only [map_sum, map_mul, hμ, hν, AlgEquiv.apply_symm_apply]
      _ = σ (algebraMap S.E Ω 0) := by rw [hv' i]; simp
  obtain ⟨c, hc⟩ := sum_eq_lem_1232 Γ.lam (fun b => μ (Γ.lam i b)) det_exists_lem_30
  have matrixLinearDef_1242 : ∀ w : Fin S.ω.g → Ω, ∑ b, μ (Γ.lam i b) • w b = ∑ j, c j • ∑ b, Γ.lam j b • w b := by
    intro w
    simp only [hc, Finset.sum_smul, mul_smul, Finset.smul_sum]
    exact Finset.sum_comm
  have hPc := hconj P
  rw [hP] at hPc
  rw [hconj, hPc, matrixLinearDef_1242, matrixLinearDef_1242]
  simp only [ha]

end ArtinGaloisNs2970

end Corollaries.LogCotangent
