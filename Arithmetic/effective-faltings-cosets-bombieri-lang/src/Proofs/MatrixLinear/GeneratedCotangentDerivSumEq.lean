module
public import Proofs.PolynomialRings.GeneratedCotangentMvpolyPoly884
public import Proofs.MatrixLinear.CoreArithmeticNs62PolynomialRingsEq
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp
import Proofs.ArtinGalois.GeneratedCotangentArtinGaloisEq

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveForm
open Arithmetic2.V.EffectiveForm

variable {r : ℕ} {B : Finset (Fin (r + 1))}

private lemma deriv_sum_eq_of_mvpoly_poly_lem_144 {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    (x : ι → K) (d : Derivation ℚ K K) (q : MvPolynomial ι ℤ) :
    d (aeval x q) = ∑ i, d (x i) * aeval x (pderiv i q) := by
  simpa only [aeval_map_algebraMap, pderiv_map] using
    deriv_eq_of_mvpoly_poly_lem_214 (k := ℚ) x d (map (algebraMap ℤ ℚ) q)

open Matrix in
theorem MvpolyPolyStruct184 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g : ℕ} {k : Type} [Field k]
    [NumberField k] {θ : k} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : ArtinGaloisHelpersNs4 ρ) (h_step_hyp_17138 : PolynomialRingsNs1504 g θ ρ ω) {qs : MvPolynomial (Option (Fin (r + 1))) ℤ}
    {e : ℕ} {F : Type} [Field F] [Algebra k F] {z : Fin (r + 1) → F} {o : Fin (r + 1)}
    {μ : MvPolynomial Unit ℤ} {m₀ : ℕ} (hm₀ : G g ≤ m₀) (CoreArithmeticNs2082 : PolynomialRingsRelationsNs G θ ρ μ qs e z o B m₀) :
    ∃ (σ ν : Type) (_ : Fintype σ) (_ : DecidableEq σ) (_ : Fintype ν) (_ : DecidableEq ν)
      (ρ' : ν → MvPolynomial (σ ⊕ ν) ℤ) (x' : σ ⊕ ν → F) (v' : σ → σ ⊕ ν → F)
      (eq : PolynomialRingsNs1086 r B ≃ σ ⊕ ν) (τ : Fin CoreArithmeticNs2082.Z.n ≃ σ),
      Fintype.card (σ ⊕ ν) ≤ CoreArithmeticNs2082.m ∧ (∀ i, Bounded2 CoreArithmeticNs2082.m (ρ' i)) ∧ Tangent2 ρ' x' v' ∧
      (∀ i, x' (eq i) = mvpolyPolyDef_98 θ qs e z o i) ∧ ¬ Exceptional (polynomialRingsDef_576 G CoreArithmeticNs2082.m) (x' ∘ Sum.inl) ∧
      ∀ φ : Arithmetic2.V.CoreArithmeticNs62 CoreArithmeticNs2082.Z.K F, (∀ i, CoreArithmeticNs2082.w i ∈ φ.A ∧ φ.val (CoreArithmeticNs2082.w i) = mvpolyPolyDef_98 θ qs e z o i) →
        (∀ j i, CoreArithmeticNs2082.Z.D j (CoreArithmeticNs2082.w i) ∈ φ.A) → ∀ I : Fin CoreArithmeticNs2082.Z.n → PolynomialRingsNs1086 r B,
          wittSubspaceDef_178 CoreArithmeticNs2082.Z CoreArithmeticNs2082.w φ I = matrixDetDef_4 x' v' (fun s => eq (I (τ.symm s))) := by
  set ζ : PolynomialRingsNs1086 r B → F := mvpolyPolyDef_98 θ qs e z o
  let σ := {c // c ∈ CoreArithmeticNs2082.T}
  let ν := {c // c ∉ CoreArithmeticNs2082.T}
  let eq : PolynomialRingsNs1086 r B ≃ σ ⊕ ν := (Equiv.sumCompl (· ∈ CoreArithmeticNs2082.T)).symm
  let ρ' : ν → MvPolynomial (σ ⊕ ν) ℤ := fun i => rename eq (CoreArithmeticNs2082.mvpoly_poly_fld_6 i.1)
  let x' : σ ⊕ ν → F := fun l => ζ (eq.symm l)
  have hx' : ∀ c, x' (eq c) = ζ c := fun c => by simp [x']
  have h_step_hyp_30546 : x' ∘ eq = ζ := funext hx'
  have hA : ∀ i c, aeval x' (pderiv (eq c) (ρ' i)) = aeval ζ (pderiv c (CoreArithmeticNs2082.mvpoly_poly_fld_6 i.1)) := by
    intro i c
    simp only [ρ']
    rw [pderiv_rename eq.injective, aeval_rename, h_step_hyp_30546]
  have witt_subspace_eq_zero_lem_174 : ∀ i, aeval x' (ρ' i) = 0 := by
    intro i
    simp only [ρ']
    rw [aeval_rename, h_step_hyp_30546]
    exact CoreArithmeticNs2082.etale.1 i.1 i.2
  have huniq : ∀ y : σ ⊕ ν → F, (∀ t, y (.inl t) = 0) →
      (∀ i, ∑ l, y l * aeval x' (pderiv l (ρ' i)) = 0) → y = 0 := by
    intro y hy hsum
    have hY := CoreArithmeticNs2082.etale.2 (y ∘ eq) (fun l hl => by
        simp only [Function.comp_apply, eq, Equiv.sumCompl_symm_apply_of_pos hl]
        exact hy _) (fun i hi => by
        have h := hsum ⟨i, hi⟩
        rw [← eq.sum_comp] at h
        simpa only [Function.comp_apply, hA] using h)
    funext l
    simpa using congrFun hY (eq.symm l)
  let M : Matrix ν ν F := Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ' i))
  have diff_det_eq_of_matrix_lem_6 : M.det ≠ 0 := by
    intro h
    obtain ⟨v, abs_sum_le_lem_246, h_step_hyp_61964⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    refine abs_sum_le_lem_246 (funext fun j => ?_)
    have h0 := huniq (Sum.elim 0 v) (fun t => rfl) (fun i => by
      rw [Fintype.sum_sum_type]
      have := congrFun h_step_hyp_61964 i
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply] at this
      simpa [mul_comm] using this)
    simpa using congrFun h0 (.inr j)
  let v' : σ → σ ⊕ ν → F := fun s =>
    Sum.elim (fun t => if s = t then 1 else 0)
      (M.det⁻¹ • M.cramer fun i => -aeval x' (pderiv (.inl s) (ρ' i)))
  have htan : Tangent2 ρ' x' v' := by
    refine ⟨witt_subspace_eq_zero_lem_174, diff_det_eq_of_matrix_lem_6, fun s t => rfl, fun s i => ?_⟩
    have h_step_hyp_20072 : M *ᵥ (M.det⁻¹ • M.cramer fun i => -aeval x' (pderiv (.inl s) (ρ' i))) =
        fun i => -aeval x' (pderiv (.inl s) (ρ' i)) := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ diff_det_eq_of_matrix_lem_6]
    have h_exists_hyp_20 := congrFun h_step_hyp_20072 i
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply] at h_exists_hyp_20
    rw [Fintype.sum_sum_type]
    simp only [v', Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    have hcomm : ∀ a b : ν → F, ∑ j, a j * b j = ∑ j, b j * a j := fun a b =>
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm, h_exists_hyp_20]
    ring
  refine ⟨σ, ν, inferInstance, inferInstance, inferInstance, inferInstance, ρ', x', v', eq,
    CoreArithmeticNs2082.free, ?_, ?_, htan, hx', ?_, ?_⟩
  · rw [← Fintype.card_congr eq]
    exact (card_le_lem_1000 hG h_step_hyp_17138.artin_galois_le_lem_3206).trans (hm₀.trans CoreArithmeticNs2082.artin_galois_le_lem_1488)
  · exact fun i => (CoreArithmeticNs2082.bounded i.1 i.2).rename _
  · exact CoreArithmeticNs2082.val_fld_6508
  intro φ hφ hD I
  have h_step_hyp_20836 : ζ = fun c => φ.val (CoreArithmeticNs2082.w c) := funext fun c => (hφ c).2.symm
  have hy : ∀ j, (fun l => φ.val (CoreArithmeticNs2082.Z.D j (CoreArithmeticNs2082.w (eq.symm l)))) = v' (CoreArithmeticNs2082.free j) := by
    intro j
    refine sub_eq_zero.mp (huniq _ (fun t => ?_) (fun i => ?_))
    · have hd := CoreArithmeticNs2082.dual j (CoreArithmeticNs2082.free.symm t)
      rw [Equiv.apply_symm_apply] at hd
      change φ.val (CoreArithmeticNs2082.Z.D j (CoreArithmeticNs2082.w t.1)) - (if CoreArithmeticNs2082.free j = t then 1 else 0) = 0
      rw [hd]
      by_cases hj : j = CoreArithmeticNs2082.free.symm t
      · subst hj
        simp [φ.tensor_liouville_eq_zero_lem_2]
      · have hj' : CoreArithmeticNs2082.free j ≠ t := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
        simp [hj, hj', φ.artin_galois_eq_zero_lem_6]
    · have hw : ∀ c, CoreArithmeticNs2082.w c ∈ φ.A := fun c => (hφ c).1
      have hmem : ∀ c, aeval CoreArithmeticNs2082.w (pderiv c (CoreArithmeticNs2082.mvpoly_poly_fld_6 i.1)) ∈ φ.A := fun c =>
        (MatrixLinearNs1410.mvpoly_poly_mem_lem_304 φ CoreArithmeticNs2082.w hw _).1
      have h_abs_hyp_36 : ∀ c, φ.val (CoreArithmeticNs2082.Z.D j (CoreArithmeticNs2082.w c)) *
          aeval (fun c => φ.val (CoreArithmeticNs2082.w c)) (pderiv c (CoreArithmeticNs2082.mvpoly_poly_fld_6 i.1)) =
          φ.val (CoreArithmeticNs2082.Z.D j (CoreArithmeticNs2082.w c) * aeval CoreArithmeticNs2082.w (pderiv c (CoreArithmeticNs2082.mvpoly_poly_fld_6 i.1))) := fun c => by
        rw [φ.artin_galois_mem_lem_24 (hD j c) (hmem c), (MatrixLinearNs1410.mvpoly_poly_mem_lem_304 φ CoreArithmeticNs2082.w hw _).2]
      have hfst : ∑ l, φ.val (CoreArithmeticNs2082.Z.D j (CoreArithmeticNs2082.w (eq.symm l))) * aeval x' (pderiv l (ρ' i)) = 0 := by
        rw [← eq.sum_comp]
        simp only [Equiv.symm_apply_apply, hA, h_step_hyp_20836, h_abs_hyp_36]
        rw [← (MatrixLinearNs1410.sum_mem_lem_4 φ Finset.univ _ fun c => mul_mem (hD j c) (hmem c)).2,
          ← deriv_sum_eq_of_mvpoly_poly_lem_144, CoreArithmeticNs2082.rel i.1 i.2, map_zero, φ.artin_galois_eq_zero_lem_6]
      rw [← htan.2.2.2 (CoreArithmeticNs2082.free j) i] at hfst
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hfst, htan.2.2.2 (CoreArithmeticNs2082.free j) i,
        sub_self]
  rw [wittSubspaceDef_178, matrixDetDef_4, ← Matrix.det_submatrix_equiv_self CoreArithmeticNs2082.free.symm]
  congr 1
  ext s t
  simp only [Matrix.submatrix_apply, Matrix.of_apply]
  have core_arithmetic_eq_lem_15176 := congrFun (hy (CoreArithmeticNs2082.free.symm s)) (eq (I (CoreArithmeticNs2082.free.symm t)))
  rw [Equiv.apply_symm_apply] at core_arithmetic_eq_lem_15176
  rw [← core_arithmetic_eq_lem_15176, hx', h_step_hyp_20836, Equiv.symm_apply_apply]

end EffectiveForm

end Corollaries.GeneratedCotangent
