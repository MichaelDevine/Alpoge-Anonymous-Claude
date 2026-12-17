module
public import Proofs.MvPolynomial.MvpolyMatrixDet37

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207
open MvPolynomial aux_sym_5167.V.aux_sym_7037 Matrix
open Fintype (card)

namespace AuxNs1834

variable {ι τ K : Type} [Fintype ι] [DecidableEq ι] [Field K]

theorem det_aeval_eq_lem_2 (w : τ → K) (M : Matrix ι ι (MvPolynomial τ ℤ)) :
    aeval w M.det = (M.map (aeval w)).det := by
  rw [AlgHom.map_det]
  rfl

omit [Fintype ι] in
theorem of_mvpoly_matrix_lem_18 {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ)) (b : ι → MvPolynomial τ ℤ) (j : ι)
    (hM : ∀ i k, aux_sym_388 g (M i k)) (hb : ∀ i, aux_sym_388 g (b i)) (i k : ι) :
    aux_sym_388 g (M.updateCol j b i k) := by
  rw [updateCol_apply]
  split_ifs
  · exact hb i
  · exact hM i k

theorem det_of_mvpoly_matrix_lem_9 (hL : AuxNs3435) {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ)) (hM : ∀ i k, aux_sym_388 g (M i k)) :
    aux_sym_388 ((card ι + 1) * (g + card ι + 1)) M.det := by
  have h := (hL τ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M hM
  refine (hL τ ι _ _ M.det 0).1 ?_ h
  nlinarith

theorem det_ne_zero_lem (A : Matrix ι ι K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0) : A.det ≠ 0 := by
  intro h
  obtain ⟨v, aux_sym_6589, hAv⟩ := exists_mulVec_eq_zero_iff.2 h
  exact aux_sym_6589 (hA v hAv)

theorem det_eq_of_matrix_lem_47 (A : Matrix ι ι K) (c y : ι → K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0) (hy : A *ᵥ y = c)
    (j : ι) : A.det * y j = (A.updateCol j c).det := by
  have h : A.det • y = A.cramer c := by
    have := hA (A.det • y - A.cramer c)
    rw [mulVec_sub, mulVec_smul, mulVec_cramer, hy, sub_self] at this
    exact sub_eq_zero.1 (this rfl)
  rw [← cramer_apply, ← h]
  rfl

end AuxNs1834

open AuxNs1834 in
theorem AuxNs209 : AuxNs1834 := by
  intro hL g ι τ K _ _ _ w M b y hM hb hinj hy j
  set A := M.map (aeval w)
  have hmul : ∀ u : ι → K, A *ᵥ u = fun i => ∑ k, aeval w (M i k) * u k := fun u => by
    ext i
    simp [A, mulVec, dotProduct]
  have hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0 := fun u hu =>
    hinj u fun i => by rw [← congrFun (hmul u) i, hu]; rfl
  refine ⟨(M.updateCol j b).det, M.det, det_of_mvpoly_matrix_lem_9 hL _ (of_mvpoly_matrix_lem_18 M b j hM hb), det_of_mvpoly_matrix_lem_9 hL M hM, ?_, ?_⟩
  · rw [det_aeval_eq_lem_2]
    exact det_ne_zero_lem A hA
  · rw [det_aeval_eq_lem_2, det_aeval_eq_lem_2, Matrix.map_updateCol]
    exact det_eq_of_matrix_lem_47 A _ y hA (by rw [hmul]; ext i; exact hy i) j

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207
