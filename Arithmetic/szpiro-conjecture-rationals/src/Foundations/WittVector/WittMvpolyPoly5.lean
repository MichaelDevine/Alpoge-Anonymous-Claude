module
public import Foundations.WittVector.WittMvpolyPolyEq
public import Foundations.WittVector.WittMvpolyPoly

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
  simp only [Finsupp.weight_apply, Finsupp.sum, aux_sym_6707, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [nsmul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, Nat.cast_mul]; ring

theorem aux_eq_lem_9526 (e : Fin n → ℕ) (i0 i : Fin n) : aux_sym_6707 p e i0 (i, 0) = -(e i : ℤ) := by
  simp [aux_sym_6707, aux_sym_10634, aux_sym_6643]

theorem aux_eq_lem_9515 (e : Fin n → ℕ) (i0 : Fin n) (v : V n) (aux_sym_6589 : v.2 ≠ 0) :
    aux_sym_6707 p e i0 v = (aux_sym_10634 p i0 v : ℤ) := by
  have : ∀ i : Fin n, aux_sym_6643 i v = 0 := fun i => by
    simp only [aux_sym_6643]; rw [if_neg]; rintro rfl; exact aux_sym_6589 rfl
  simp [aux_sym_6707, this]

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
  obtain ⟨y, hy0, h_step_52459, aux_sym_6778⟩ := aux_lem_12013 hΦ he hE aux_sym_5944 h_step_1054 hS hS0 hη
  rw [aux_eq_lem_8218 hP.supp (z' := aux_sym_47 (B' b) (aux_sym_7565 p e i0 y))
    (fun i => witt_eq_of_matrix_lem (B' b) (z := fun i => Z ^ e i * S i + η i) aux_sym_6778 i)]
  set Q := ev k (aux_sym_47 (B' b) (aux_sym_7565 p e i0 (X : V n → MvPolynomial (V n) k))) P with h_step_49587
  have h1 : ev k (aux_sym_47 (B' b) (aux_sym_7565 p e i0 y)) P = aeval y Q := by
    rw [h_step_49587, aux_eq_lem_16167]
    congr 2
    funext i
    rw [aux_lem_148]
    congr 2
    funext i'
    rw [eq_of_ring_hom_lem_72]
    simp
  rw [h1]
  have hQs : Q ∈ supported k {v : V n | v.2 ≤ m} :=
    le_of_witt_mvpoly_lem_2 (fun i => mvpoly_coeff_le_lem_36 m e i0 i) (B' b) hP.supp
  refine aux_sym_6440.aeval_of_mvpoly_alg_hom_lem Φ hΦ.mono hk (aux_sym_6707 p e i0) y _ Q ?_ ?_
  · intro v aux_sym_6589
    have hvm : v.2 ≤ m := (mem_supported.1 hQs) aux_sym_6589
    obtain ⟨i, j⟩ := v
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [aux_eq_lem_9526]; exact hy0 i
    · rw [aux_eq_lem_9515 e i0 (i, j) (Nat.pos_iff_ne_zero.1 hj)]
      exact h_step_52459 i j hj hvm
  · intro a ha
    rw [finsupp_sum_lem_7]
    have h_step_52772 := hP.pole b e i0 a ha
    have hlo : μ₁ * ∑ i, e i ≤ ∑ i, e i * Finsupp.weight (aux_sym_6643 i) a := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (hP.lo b e i0 i a ha)
    have h_step_50089 : ((μ₁ * ∑ i, e i : ℕ) : ℤ) ≤ ∑ i, (e i : ℤ) * (Finsupp.weight (aux_sym_6643 i) a : ℤ) := by
      exact_mod_cast hlo
    have h_step_52745 : (Finsupp.weight (aux_sym_10634 p i0) a : ℤ) ≤ ((μ₂ + 2 * T * ∑ i, e i : ℕ) : ℤ) := by
      exact_mod_cast h_step_52772
    rw [Nat.cast_sub hM]
    linarith

end WittMvpolyNs23

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}

end aux_sym_6310
