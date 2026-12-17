module
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetLe6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open aux_sym_5167.V.aux_sym_7037

namespace AuxNs6488

variable {S : AuxNs1802} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]

private theorem alg_hom_eq_lem_324 (σ : Ω ≃ₐ[S.k] Ω) (e : S.E) :
    ∃ e', algebraMap S.E Ω e' = σ (algebraMap S.E Ω e) := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have hint : IsIntegral S.k e := Algebra.IsIntegral.isIntegral e
  have aux_sym_706 : (minpoly S.k e).map (algebraMap S.k S.E) ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hint)
  refine Polynomial.Splits.mem_range_of_isRoot (IsAlgClosed.splits _) aux_sym_706 ?_
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.IsRoot, Polynomial.eval_map_algebraMap,
    Polynomial.aeval_algHom_apply, Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero, map_zero]

private def derivationRingHomAlgHomDef_3 (σ : Ω ≃ₐ[S.k] Ω) (D : Derivation S.E Ω Ω) : Derivation S.E Ω Ω where
  toFun x := σ.symm (D (σ x))
  map_add' x y := by simp only [map_add]
  map_smul' c x := by
    obtain ⟨c', hc'⟩ := alg_hom_eq_lem_324 σ c
    have h1 : σ.symm (algebraMap S.E Ω c') = algebraMap S.E Ω c := by rw [hc', AlgEquiv.symm_apply_apply]
    simp only [Algebra.smul_def, map_mul, RingHom.id_apply, ← hc']
    rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def, map_mul, h1]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    show σ.symm (D (σ (x * y))) = x * σ.symm (D (σ y)) + y * σ.symm (D (σ x))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.symm_apply_apply]

private theorem eq_of_derivation_alg_hom_lem_28 (σ : Ω ≃ₐ[S.k] Ω) (D : Derivation S.E Ω Ω) (x : Ω) :
    derivationRingHomAlgHomDef_3 σ D x = σ.symm (D (σ x)) := rfl

private theorem alg_hom_of_derivation_lem_25 (σ : Ω ≃ₐ[S.k] Ω) (D : Derivation S.E Ω Ω) (Q : S.G.AuxStruct13 Ω)
    (b : Fin S.ω.g) :
    S.derivationDef_128 D (S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) Q) b = σ (S.derivationDef_128 (derivationRingHomAlgHomDef_3 σ D) Q b) :=
  S.G.aux_lem_3786 S.homogeneous (σ : Ω →ₐ[S.k] Ω) b ((derivationRingHomAlgHomDef_3 σ D).restrictScalars S.k)
    (D.restrictScalars S.k) (fun t => by
      show D (σ t) = σ (σ.symm (D (σ t)))
      rw [AlgEquiv.apply_symm_apply]) Q

private theorem sum_eq_lem_424 {E : Type} [Field E] {p g : ℕ} (lam : Fin p → Fin g → E) (h_step_53604 : Fin g → E)
    (h : ∀ v : Fin g → E, (∀ i, ∑ b, lam i b * v b = 0) → ∑ b, h_step_53604 b * v b = 0) :
    ∃ c : Fin p → E, ∀ b, h_step_53604 b = ∑ i, c i * lam i b := by
  let L : Fin p → (Fin g → E) →ₗ[E] E := fun i => ∑ b, lam i b • LinearMap.proj b
  let K : (Fin g → E) →ₗ[E] E := ∑ b, h_step_53604 b • LinearMap.proj b
  have hL : ∀ i v, L i v = ∑ b, lam i b * v b := fun i v => by simp [L]
  have hK : ∀ v, K v = ∑ b, h_step_53604 b * v b := fun v => by simp [K]
  have hLK : ⨅ i, LinearMap.ker (L i) ≤ LinearMap.ker K := fun v aux_sym_6589 => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, hL] at aux_sym_6589
    rw [LinearMap.mem_ker, hK]
    exact h v aux_sym_6589
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 (mem_span_of_iInf_ker_le_ker hLK)
  refine ⟨c, fun b => ?_⟩
  have := LinearMap.congr_fun hc (Pi.single b 1)
  rw [hK, LinearMap.sum_apply] at this
  simp only [LinearMap.smul_apply, hL, smul_eq_mul] at this
  simpa [Pi.single_apply] using this.symm

theorem alg_hom_sum_of_derivation_lem_2 {S : AuxNs1802} {g : ℕ} {θ : S.k} {Ω C : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [Field C] [Algebra C Ω] {P : S.G.AuxStruct13 Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} (Γ : S.AuxNs5504 g θ P o ξ C) (σ : Ω ≃ₐ[S.k] Ω) (hσ : ∀ l, σ (ξ l) = ξ l)
    (a : S.G.AuxStruct13 Ω)
    (ha : ∀ (D : Derivation S.E Ω Ω) i, ∑ b, Γ.lam i b • S.derivationDef_128 D a b = ∑ b, Γ.lam i b • S.derivationDef_128 D P b)
    (D : Derivation S.E Ω Ω) (i : Fin Γ.p) :
    ∑ b, Γ.lam i b • S.derivationDef_128 D (S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) a) b =
      ∑ b, Γ.lam i b • S.derivationDef_128 D P b := by
  classical
  have hP : S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) P = P := by
    have h := S.G.aux_lem_17408 S.homogeneous (σ : Ω →ₐ[S.k] Ω) Γ.aux_sym_10975
    have e : (fun l => (σ : Ω →ₐ[S.k] Ω) (ξ l)) = ξ := funext fun l => hσ l
    rw [e] at h
    exact h.ext Γ.aux_sym_10975
  choose μ hμ using alg_hom_eq_lem_324 (S := S) σ.symm
  choose ν hν using alg_hom_eq_lem_324 (S := S) σ
  have hconj : ∀ Q : S.G.AuxStruct13 Ω, ∑ b, Γ.lam i b • S.derivationDef_128 D (S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) Q) b =
      σ (∑ b, μ (Γ.lam i b) • S.derivationDef_128 (derivationRingHomAlgHomDef_3 σ D) Q b) := by
    intro Q
    simp only [alg_hom_of_derivation_lem_25, Algebra.smul_def, map_sum, map_mul, hμ, AlgEquiv.apply_symm_apply]
  have aux_sym_5181 : ∀ v : Fin S.ω.g → S.E, (∀ j, ∑ b, Γ.lam j b * v b = 0) → ∑ b, μ (Γ.lam i b) * v b = 0 := by
    intro v aux_sym_6589
    obtain ⟨D₀, h_step_19176⟩ := (Γ.constant v).1 aux_sym_6589
    have h_step_14939 : derivationRingHomAlgHomDef_3 σ (derivationRingHomAlgHomDef_3 σ.symm D₀) = D₀ :=
      Derivation.ext fun x => by simp [eq_of_derivation_alg_hom_lem_28]
    have hv' : ∀ j, ∑ b, Γ.lam j b * ν (v b) = 0 := by
      refine (Γ.constant _).2 ⟨derivationRingHomAlgHomDef_3 σ.symm D₀, funext fun b => ?_⟩
      rw [← hP, alg_hom_of_derivation_lem_25, h_step_14939, h_step_19176, hν]
    apply (algebraMap S.E Ω).injective
    apply σ.injective
    calc σ (algebraMap S.E Ω (∑ b, μ (Γ.lam i b) * v b)) = algebraMap S.E Ω (∑ b, Γ.lam i b * ν (v b)) := by
          simp only [map_sum, map_mul, hμ, hν, AlgEquiv.apply_symm_apply]
      _ = σ (algebraMap S.E Ω 0) := by rw [hv' i]; simp
  obtain ⟨c, hc⟩ := sum_eq_lem_424 Γ.lam (fun b => μ (Γ.lam i b)) aux_sym_5181
  have aux_sym_8385 : ∀ w : Fin S.ω.g → Ω, ∑ b, μ (Γ.lam i b) • w b = ∑ j, c j • ∑ b, Γ.lam j b • w b := by
    intro w
    simp only [hc, Finset.sum_smul, mul_smul, Finset.smul_sum]
    exact Finset.sum_comm
  have hPc := hconj P
  rw [hP] at hPc
  rw [hconj, hPc, aux_sym_8385, aux_sym_8385]
  simp only [ha]

end AuxNs6488

end AuxNs3019.AuxNs3294
