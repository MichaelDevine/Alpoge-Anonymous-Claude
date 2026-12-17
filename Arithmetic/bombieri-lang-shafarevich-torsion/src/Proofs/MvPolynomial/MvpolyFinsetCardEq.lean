import Proofs.WittVector.WittMvpolyMatrix
import Proofs.WittVector.WittMvpolyMatrix26
import Proofs.WittVector.WittMvpolyMatrixLe

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)
open Fintype (card)
open AuxNs4026

private theorem sum_eq_lem_609 {p : ℕ} {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (I : aux_sym_87 fun _ : ι => m + 1) :
    ∑ l, aux_sym_8248 p I l = Finsupp.weight (fun v : aux_sym_384 fun _ : ι => m + 1 => p ^ v.1.2) I := by
  simp only [aux_sym_8248, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem sum_le_lem_82 {p : ℕ} {m Γ : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (hΓ : 2 * m + 2 ≤ Γ) (I : aux_sym_87 fun _ : κ => m + 1) : 2 * ∑ k, aux_sym_8248 p I k ≤ index p m Γ I := by
  rw [sum_eq_lem_609, index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  simp only [smul_eq_mul]
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

theorem aux_lem_29306 : auxDef_3727 := by
  intro aux_sym_9614 hSub p _ m Γ θ c k K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ x v A w I' I hΓ hk hρ hx hI
  rw [coeff_of_mvpoly_lem_12 ρ x v A I' I]
  refine i_sup_mem_of_witt_mvpoly_lem ρ x v A _ _ _ fun d hd => ⟨⟨aux_le_lem_3293 hSub hΓ ρ x v A I' I d hd,
    finsupp_sum_le_of_witt_lem hSub ρ x v A I' I d hd⟩, coeff_mem_lem_59 aux_sym_9614 hSub w ρ x v A I' I d
      (by omega) hρ hx ?_⟩
  have h1 := aux_le_lem_3293 hSub hΓ ρ x v A I' I d hd
  have h2 := finsupp_sum_le_of_witt_lem hSub ρ x v A I' I d hd
  have h3 := sum_le_lem_82 (p := p) hΓ I
  have h4 := sum_le_lem_82 (p := p) hΓ I'
  rw [sum_eq_lem_609] at h4
  have h5 := Finset.sum_compl_add_sum A (fun a => aux_sym_8248 p I a)
  have aux_sym_10106 : (θ + 1) * p ^ m ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  generalize (θ + 1) * p ^ m = B at hI aux_sym_10106
  generalize k * p ^ m = C at aux_sym_10106 ⊢
  omega

end aux_sym_5167.AuxNs1036
