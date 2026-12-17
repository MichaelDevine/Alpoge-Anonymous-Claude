module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation28

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxNs57
open MvPolynomial
open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field
open Fintype (card)

namespace MvpolyMatrixNs17

theorem aux_sym_10705 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : aux_sym_9536 g y x)
    (hg : g ≤ g') : aux_sym_9536 g' y x := by
  obtain ⟨H, aux_sym_8036, ⟨aux_sym_8921, hsum⟩, aux_sym_398⟩ := h
  exact ⟨H, aux_sym_8036, ⟨aux_sym_8921.trans hg, hsum.trans (Nat.pow_le_pow_right two_pos hg)⟩, aux_sym_398⟩

theorem aux_le_lem_22 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b := by
  have h1 : b < (b + 2) ^ (b + 2) :=
    (Nat.lt_of_lt_of_le (by omega) (Nat.lt_pow_self (by omega : 1 < b + 2)))
  exact (h1.trans_le (hG.2 b)).le

theorem aux_le_lem_2885 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : G (G b) ≤ G^[5] b := by
  have hm : Monotone G^[2] := hG.1.iterate 2
  have h3 : b ≤ G^[3] b := by
    have h := aux_le_lem_22 hG b
    have h' := aux_le_lem_22 hG (G b)
    have h'' := aux_le_lem_22 hG (G (G b))
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, Function.id_def]
    omega
  have h := hm h3
  rw [← Function.iterate_add_apply] at h
  simpa using h

def mvpolyMatrixAevalDef_3 {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K) (s : σ) : σ ⊕ ν → K :=
  Sum.elim (fun t => if s = t then 1 else 0)
    (-((Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)))⁻¹.mulVec fun i => aeval x (pderiv (.inl s) (ρ i))))

theorem of_mvpoly_matrix_lem_22 {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K) (h0 : ∀ i, aeval x (ρ i) = 0)
    (aux_sym_6395 : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0) :
    AuxNs332 ρ x (mvpolyMatrixAevalDef_3 ρ x) := by
  refine ⟨h0, aux_sym_6395, fun s t => rfl, fun s i => ?_⟩
  set M : Matrix ν ν K := Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)) with hM
  set b : ν → K := fun i => aeval x (pderiv (.inl s) (ρ i)) with hb
  have hinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 aux_sym_6395)
  have h_step_54861 : M.mulVec (-(M⁻¹.mulVec b)) = -b := by
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hi := congrFun h_step_54861 i
  simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, hM, Matrix.of_apply] at hi
  rw [Fintype.sum_sum_type]
  simp only [mvpolyMatrixAevalDef_3, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have : ∑ j, (-(M⁻¹.mulVec b)) j * aeval x (pderiv (.inr j) (ρ i)) = -b i := by
    rw [← hi]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [this, hb]; ring

end MvpolyMatrixNs17

open MvpolyMatrixNs17 in
theorem aux_lem_6017 : mvpolyMatrixDetDef_31 := by
  intro G hG hL hT g σ ν _ _ _ _ ρ S X c' x' hcard hρ hS h0 aux_sym_6395
  let E : AuxNs1828 := { K := X.K, τ := S.U ⊕ S.T, y := S.aux_decl_202 c' (x' ∘ .inl), indep := hS.indep }
  have aux_sym_6589 := of_mvpoly_matrix_lem_22 ρ x' h0 aux_sym_6395
  obtain ⟨-, hq, aux_sym_5952⟩ := hT g σ ν X.K ρ x' _ hcard hρ aux_sym_6589
  have hx : ∀ l, aux_sym_9536 (G g) E.y (x' l) := hS.size.2.1
  have hR := fun z (h : AuxNs6360 (G g) x' z) => (hL.2.1 E (G g) (σ ⊕ ν)).1 x' z hx h
  refine ⟨mvpolyMatrixAevalDef_3 ρ x', aux_sym_6589, fun s l => ?_, fun I => ?_⟩
  · exact aux_sym_10705 (hR _ (hq s l)) (aux_le_lem_2885 hG g)
  · exact aux_sym_10705 (hR _ (aux_sym_5952 I)) (aux_le_lem_2885 hG g)

end aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxNs57
