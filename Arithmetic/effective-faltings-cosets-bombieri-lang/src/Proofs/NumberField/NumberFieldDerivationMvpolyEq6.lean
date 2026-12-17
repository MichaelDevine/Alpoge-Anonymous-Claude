module
public import Proofs.NumberField.NumberFieldMvpolyMatrix82
public import Proofs.MvPolynomial.MvpolyMatrixDetEq37
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Proofs.MvPolynomial.MvpolyMatrixDet143
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq42

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

namespace aux_sym_7037
open aux_sym_5167.V.aux_sym_7037

variable {r : ℕ} {B : Finset (Fin (r + 1))}

private lemma mvpoly_aeval_of_derivation_lem_4 {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    (x : ι → K) (d : Derivation ℚ K K) (q : MvPolynomial ι ℤ) :
    d (aeval x q) = ∑ i, d (x i) * aeval x (pderiv i q) := by
  simpa only [aeval_map_algebraMap, pderiv_map] using
    aeval_eq_of_derivation_lem_3 (k := ℚ) x d (map (algebraMap ℤ ℚ) q)

open Matrix in
theorem mvpoly_card_le_of_number_field_lem {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g : ℕ} {k : Type} [Field k]
    [NumberField k] {θ : k} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : AuxNs2798 ρ) (h_step_15124 : AuxNs4373 g θ ρ ω) {qs : MvPolynomial (Option (Fin (r + 1))) ℤ}
    {e : ℕ} {F : Type} [Field F] [Algebra k F] {z : Fin (r + 1) → F} {o : Fin (r + 1)}
    {μ : MvPolynomial Unit ℤ} {m₀ : ℕ} (hm₀ : G g ≤ m₀) (aux_sym_5538 : AuxNs6080 G θ ρ μ qs e z o B m₀) :
    ∃ (σ ν : Type) (_ : Fintype σ) (_ : DecidableEq σ) (_ : Fintype ν) (_ : DecidableEq ν)
      (ρ' : ν → MvPolynomial (σ ⊕ ν) ℤ) (x' : σ ⊕ ν → F) (v' : σ → σ ⊕ ν → F)
      (eq : aux_sym_4987 r B ≃ σ ⊕ ν) (τ : Fin aux_sym_5538.Z.n ≃ σ),
      Fintype.card (σ ⊕ ν) ≤ aux_sym_5538.m ∧ (∀ i, aux_sym_388 aux_sym_5538.m (ρ' i)) ∧ AuxNs332 ρ' x' v' ∧
      (∀ i, x' (eq i) = mvpolyAlgHomOptionDef θ qs e z o i) ∧ ¬ aux_sym_6190 (auxDef_6495 G aux_sym_5538.m) (x' ∘ Sum.inl) ∧
      ∀ φ : aux_sym_5167.V.AuxStruct13 aux_sym_5538.Z.K F, (∀ i, aux_sym_5538.w i ∈ φ.A ∧ φ.val (aux_sym_5538.w i) = mvpolyAlgHomOptionDef θ qs e z o i) →
        (∀ j i, aux_sym_5538.Z.D j (aux_sym_5538.w i) ∈ φ.A) → ∀ I : Fin aux_sym_5538.Z.n → aux_sym_4987 r B,
          matrixDetDef_8 aux_sym_5538.Z aux_sym_5538.w φ I = matrixDetDef_2 x' v' (fun s => eq (I (τ.symm s))) := by
  set ζ : aux_sym_4987 r B → F := mvpolyAlgHomOptionDef θ qs e z o
  let σ := {c // c ∈ aux_sym_5538.T}
  let ν := {c // c ∉ aux_sym_5538.T}
  let eq : aux_sym_4987 r B ≃ σ ⊕ ν := (Equiv.sumCompl (· ∈ aux_sym_5538.T)).symm
  let ρ' : ν → MvPolynomial (σ ⊕ ν) ℤ := fun i => rename eq (aux_sym_5538.aux_sym_6104 i.1)
  let x' : σ ⊕ ν → F := fun l => ζ (eq.symm l)
  have hx' : ∀ c, x' (eq c) = ζ c := fun c => by simp [x']
  have h_step_26958 : x' ∘ eq = ζ := funext hx'
  have hA : ∀ i c, aeval x' (pderiv (eq c) (ρ' i)) = aeval ζ (pderiv c (aux_sym_5538.aux_sym_6104 i.1)) := by
    intro i c
    simp only [ρ']
    rw [pderiv_rename eq.injective, aeval_rename, h_step_26958]
  have aux_sym_6647 : ∀ i, aeval x' (ρ' i) = 0 := by
    intro i
    simp only [ρ']
    rw [aeval_rename, h_step_26958]
    exact aux_sym_5538.etale.1 i.1 i.2
  have huniq : ∀ y : σ ⊕ ν → F, (∀ t, y (.inl t) = 0) →
      (∀ i, ∑ l, y l * aeval x' (pderiv l (ρ' i)) = 0) → y = 0 := by
    intro y hy hsum
    have hY := aux_sym_5538.etale.2 (y ∘ eq) (fun l hl => by
        simp only [Function.comp_apply, eq, Equiv.sumCompl_symm_apply_of_pos hl]
        exact hy _) (fun i hi => by
        have h := hsum ⟨i, hi⟩
        rw [← eq.sum_comp] at h
        simpa only [Function.comp_apply, hA] using h)
    funext l
    simpa using congrFun hY (eq.symm l)
  let M : Matrix ν ν F := Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ' i))
  have aux_sym_6395 : M.det ≠ 0 := by
    intro h
    obtain ⟨v, aux_sym_10642, h_step_54861⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    refine aux_sym_10642 (funext fun j => ?_)
    have h0 := huniq (Sum.elim 0 v) (fun t => rfl) (fun i => by
      rw [Fintype.sum_sum_type]
      have := congrFun h_step_54861 i
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply] at this
      simpa [mul_comm] using this)
    simpa using congrFun h0 (.inr j)
  let v' : σ → σ ⊕ ν → F := fun s =>
    Sum.elim (fun t => if s = t then 1 else 0)
      (M.det⁻¹ • M.cramer fun i => -aeval x' (pderiv (.inl s) (ρ' i)))
  have htan : AuxNs332 ρ' x' v' := by
    refine ⟨aux_sym_6647, aux_sym_6395, fun s t => rfl, fun s i => ?_⟩
    have h_step_17762 : M *ᵥ (M.det⁻¹ • M.cramer fun i => -aeval x' (pderiv (.inl s) (ρ' i))) =
        fun i => -aeval x' (pderiv (.inl s) (ρ' i)) := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ aux_sym_6395]
    have h_step_2799 := congrFun h_step_17762 i
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply] at h_step_2799
    rw [Fintype.sum_sum_type]
    simp only [v', Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    have hcomm : ∀ a b : ν → F, ∑ j, a j * b j = ∑ j, b j * a j := fun a b =>
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm, h_step_2799]
    ring
  refine ⟨σ, ν, inferInstance, inferInstance, inferInstance, inferInstance, ρ', x', v', eq,
    aux_sym_5538.free, ?_, ?_, htan, hx', ?_, ?_⟩
  · rw [← Fintype.card_congr eq]
    exact (card_le_lem_349 hG h_step_15124.aux_le_lem_9187).trans (hm₀.trans aux_sym_5538.aux_sym_4744)
  · exact fun i => (aux_sym_5538.bounded i.1 i.2).rename _
  · exact aux_sym_5538.fld_2884
  intro φ hφ hD I
  have h_step_18436 : ζ = fun c => φ.val (aux_sym_5538.w c) := funext fun c => (hφ c).2.symm
  have hy : ∀ j, (fun l => φ.val (aux_sym_5538.Z.D j (aux_sym_5538.w (eq.symm l)))) = v' (aux_sym_5538.free j) := by
    intro j
    refine sub_eq_zero.mp (huniq _ (fun t => ?_) (fun i => ?_))
    · have hd := aux_sym_5538.dual j (aux_sym_5538.free.symm t)
      rw [Equiv.apply_symm_apply] at hd
      change φ.val (aux_sym_5538.Z.D j (aux_sym_5538.w t.1)) - (if aux_sym_5538.free j = t then 1 else 0) = 0
      rw [hd]
      by_cases hj : j = aux_sym_5538.free.symm t
      · subst hj
        simp [φ.aux_lem_319]
      · have hj' : aux_sym_5538.free j ≠ t := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
        simp [hj, hj', φ.aux_sym_290]
    · have hw : ∀ c, aux_sym_5538.w c ∈ φ.A := fun c => (hφ c).1
      have hmem : ∀ c, aeval aux_sym_5538.w (pderiv c (aux_sym_5538.aux_sym_6104 i.1)) ∈ φ.A := fun c =>
        (AuxNs3499.aux_sym_10227 φ aux_sym_5538.w hw _).1
      have h_step_12338 : ∀ c, φ.val (aux_sym_5538.Z.D j (aux_sym_5538.w c)) *
          aeval (fun c => φ.val (aux_sym_5538.w c)) (pderiv c (aux_sym_5538.aux_sym_6104 i.1)) =
          φ.val (aux_sym_5538.Z.D j (aux_sym_5538.w c) * aeval aux_sym_5538.w (pderiv c (aux_sym_5538.aux_sym_6104 i.1))) := fun c => by
        rw [φ.aux_lem_585 (hD j c) (hmem c), (AuxNs3499.aux_sym_10227 φ aux_sym_5538.w hw _).2]
      have hfst : ∑ l, φ.val (aux_sym_5538.Z.D j (aux_sym_5538.w (eq.symm l))) * aeval x' (pderiv l (ρ' i)) = 0 := by
        rw [← eq.sum_comp]
        simp only [Equiv.symm_apply_apply, hA, h_step_18436, h_step_12338]
        rw [← (AuxNs3499.sum_lem_4 φ Finset.univ _ fun c => mul_mem (hD j c) (hmem c)).2,
          ← mvpoly_aeval_of_derivation_lem_4, aux_sym_5538.rel i.1 i.2, map_zero, φ.aux_sym_290]
      rw [← htan.2.2.2 (aux_sym_5538.free j) i] at hfst
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hfst, htan.2.2.2 (aux_sym_5538.free j) i,
        sub_self]
  rw [matrixDetDef_8, matrixDetDef_2, ← Matrix.det_submatrix_equiv_self aux_sym_5538.free.symm]
  congr 1
  ext s t
  simp only [Matrix.submatrix_apply, Matrix.of_apply]
  have aux_sym_6589 := congrFun (hy (aux_sym_5538.free.symm s)) (eq (I (aux_sym_5538.free.symm t)))
  rw [Equiv.apply_symm_apply] at aux_sym_6589
  rw [← aux_sym_6589, hx', h_step_18436, Equiv.symm_apply_apply]

end aux_sym_7037

end AuxNs3019.AuxNs4389
