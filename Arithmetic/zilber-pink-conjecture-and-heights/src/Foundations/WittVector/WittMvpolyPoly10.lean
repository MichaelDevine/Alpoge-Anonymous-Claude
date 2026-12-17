module
public import Foundations.WittVector.WittMvpolyPolyEq4
public import Foundations.WittVector.WittMvpolyPoly7

@[expose] public section

noncomputable section
namespace aux_sym_6310
open MvPolynomial
open scoped Polynomial ENNReal

namespace WittMvpolyNs23
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}

def aux_sym_6707 (p : ℕ) {n : ℕ} (e : Fin n → ℕ) (i0 : Fin n) (v : V n) : ℤ :=
  (aux_sym_10634 p i0 v : ℤ) - ∑ i, (e i : ℤ) * (aux_sym_6643 i v : ℤ)

theorem finsupp_sum_lem_7 (e : Fin n → ℕ) (i0 : Fin n) (a : V n →₀ ℕ) :
    Finsupp.weight (aux_sym_6707 p e i0) a =
      (Finsupp.weight (aux_sym_10634 p i0) a : ℤ) - ∑ i, (e i : ℤ) * (Finsupp.weight (aux_sym_6643 i) a : ℤ) := by
  classical
  simp only [Finsupp.weight_apply, Finsupp.sum, aux_sym_6707, smul_sub, Finset.sum_sub_distrib,
    Finset.smul_sum, Nat.cast_sum, Finset.mul_sum, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem aux_eq_lem_9526 (e : Fin n → ℕ) (i0 i : Fin n) : aux_sym_6707 p e i0 (i, 0) = -(e i : ℤ) := by
  simp [aux_sym_6707, aux_sym_10634, aux_sym_6643, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
theorem aux_eq_lem_9515 (e : Fin n → ℕ) (i0 : Fin n) (v : V n) (aux_sym_6589 : v.2 ≠ 0) :
    aux_sym_6707 p e i0 v = (aux_sym_10634 p i0 v : ℤ) := by
  have h : ∀ i : Fin n, aux_sym_6643 i v = 0 := fun i => if_neg fun h => aux_sym_6589 (by rw [h])
  simp [aux_sym_6707, h]
theorem aux_sym_110 {K : Type*} [Field K] [CharP K p] [Algebra k K] {Φ : aux_sym_6440 K} {τ : K} (hΦ : Loc Φ τ)
    (hk : ∀ c : k, algebraMap k K c ∈ Φ.F 0) (hP : AuxNs27 B' m μ₁ μ₂ T P) (b : β)
    {e : Fin n → ℕ} {i0 : Fin n} (he : ¬ p ∣ e i0) {E : ℕ} (hE : ∀ i, e i + m + 1 ≤ E)
    {Z : WittVector p K} {S η : Fin n → WittVector p K}
    (aux_sym_5944 : aux_sym_3264 Φ 0 m Z) (h_step_1054 : Z.coeff 0 = τ) (hS : ∀ i, aux_sym_3264 Φ 0 m (S i))
    (hS0 : ∀ i, Φ.U ((S i).coeff 0)) (hη : ∀ i, aux_sym_3264 Φ (-(E : ℤ)) m (η i))
    (hM : μ₂ + 2 * T * ∑ i, e i ≤ μ₁ * ∑ i, e i) :
    ev k (aux_sym_47 (B' b) (fun i => Z ^ e i * S i + η i)) P ∈
      Φ.F (-((μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i) : ℕ) : ℤ)) := by
  classical
  obtain ⟨y, hy0, h_step_52459, aux_sym_5826⟩ := aux_lem_12013 hΦ he hE aux_sym_5944 h_step_1054 hS hS0 hη
  have hsupp := le_of_witt_mvpoly_lem_2 (fun i => mvpoly_coeff_le_lem_36 m e i0 i) (B' b) hP.supp
  rw [aux_eq_lem_8218 hP.supp (fun i => witt_eq_of_matrix_lem (B' b) aux_sym_5826 i)]
  have hy : aeval y (ev k (aux_sym_47 (B' b) (aux_sym_7565 p e i0 (X : V n → MvPolynomial (V n) k))) P) =
      ev k (aux_sym_47 (B' b) (aux_sym_7565 p e i0 y)) P := by
    rw [aux_eq_lem_16167]
    refine congrArg (fun z => ev k z P) (funext fun i => ?_)
    rw [aux_lem_148]
    refine congrArg (fun z => aux_sym_47 (B' b) z i) (funext fun i' => ?_)
    rw [eq_of_ring_hom_lem_72]
    simp
  rw [← hy]
  refine aux_sym_6440.aeval_of_mvpoly_alg_hom_lem Φ hΦ.mono hk (aux_sym_6707 p e i0) y _ _ ?_ ?_
  · intro v aux_sym_6589
    have aux_sym_3543 : v.2 ≤ m := (mem_supported.1 hsupp) aux_sym_6589
    rcases v with ⟨i, j⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [aux_eq_lem_9526]; exact hy0 i
    · rw [aux_eq_lem_9515 e i0 (i, j) hj.ne']; exact h_step_52459 i j hj aux_sym_3543
  · intro a ha
    have hlo := fun i => hP.lo b e i0 i a ha
    have hpo : (Finsupp.weight (aux_sym_10634 p i0) a : ℤ) ≤ μ₂ + 2 * T * ∑ i, (e i : ℤ) := by
      exact_mod_cast hP.pole b e i0 a ha
    have hsum : (μ₁ : ℤ) * ∑ i, (e i : ℤ) ≤ ∑ i, (e i : ℤ) * (Finsupp.weight (aux_sym_6643 i) a : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlo i) (by positivity)
    rw [finsupp_sum_lem_7]
    push_cast [Nat.cast_sub hM]
    linarith
end WittMvpolyNs23

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}

end aux_sym_6310
