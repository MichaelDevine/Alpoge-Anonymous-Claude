import Proofs.NumberField.NumberFieldMvpolyMatrixDefs7
import Proofs.MvPolynomial.MvpolyMatrixLinIndepDefs

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 MvPolynomial

variable {g N k n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {F G : V (Fin g) → ℂ}

theorem AuxNs6166.aux_lem_2801 (h : aux_sym_4990 Ω) (hF : AuxNs6166 N Ω k F) (hG : AuxNs6166 N Ω k G) (a : V (Fin g)) :
    AuxNs6166 N Ω (k + k) fun x => F (x + a) * G (x - a) := by
  have e (x) : F (x + a) * G (x - a) = aux_sym_79 k a F x * aux_sym_79 k (-a) G x := by
    rw [aux_sym_79, aux_sym_79, mul_mul_mul_comm, ← aux_lem_32162, ← neg_one_smul ℝ a, aux_eq_lem_6377, neg_one_smul, ← sub_eq_add_neg]
    simp [aux_eq_lem_5043]
  refine ⟨?_, fun l => _root_.funext fun x => ?_⟩
  · obtain ⟨p, hp, aux_sym_2⟩ := hF.aux_sym_5811.aux_sym_79 h a
    obtain ⟨q, hq, eq⟩ := hG.aux_sym_5811.aux_sym_79 h (-a)
    refine ⟨p * q, hp.mul hq, fun x => (e x).trans ?_⟩
    rw [aux_sym_2, eq, mul_mul_mul_comm, ← aux_lem_32162]
    push_cast
    rw [add_mul, Pi.mul_apply]
  · rw [← congrFun (hF.period l) (x + a), ← congrFun (hG.period l) (x - a), aux_sym_79, aux_sym_79, aux_sym_79, mul_mul_mul_comm, ← aux_lem_32162,
      add_right_comm, add_sub_right_comm, sub_eq_add_neg x a, ← neg_one_smul ℝ a, aux_eq_lem_11325, aux_eq_lem_11325,
      aux_eq_lem_9227]
    congr 2
    push_cast
    ring

theorem AuxNs6166.aux_eq_zero_lem_2131 (h : aux_sym_4990 Ω) (hN : Even N) (N₀ : N ≠ 0) (hF : AuxNs6166 N Ω k F) (k₀ : k ≠ 0)
    {a : V (Fin g)} (z : ∀ j < ((k + k) * N ^ 2) ^ g, F (j • a) = 0) (j : ℕ) : F (j • a) = 0 := by
  induction j using Nat.strong_induction_on with
  | _ J ih =>
  by_contra ne
  choose b hb using fun s : Fin (J + 1) =>
    Function.ne_iff.1 (aux_ne_zero_lem_1156 h hN N₀ ((J - s.1) • a - s.1 • a))
  have := AuxNs6166.aux_lem_451 h hN N₀ (k := k + k) (by omega) (α := Fin (J + 1)) (fun s =>
    hF.aux_lem_2801 h (mul_one k ▸ (aux_lem_24613 h hN (b s)).pow k) (s.1 • a))
    (Fintype.linearIndependent_iff.2 fun c hc s => by
      induction s using WellFoundedGT.induction with
      | ind s up =>
      have e := congrFun hc ((J - s.1) • a)
      rw [Finset.sum_apply, Finset.sum_eq_single s (fun u _ us => by
        rcases us.lt_or_gt with lt | gt
        · have : u.1 < s.1 := lt
          simp only [Pi.smul_apply, ← add_smul, ih (J - s + u) (by omega), zero_mul, smul_zero]
        · rw [up u gt, zero_smul, Pi.zero_apply]) (by simp)] at e
      simp only [Pi.smul_apply, ← add_smul, Nat.sub_add_cancel s.is_le] at e
      exact (mul_eq_zero.1 e).resolve_right (mul_ne_zero ne (pow_ne_zero k (hb s))))
  simp only [Fintype.card_fin] at this
  exact ne (z J this)

def auxDef_243 (g N k : ℕ) : ℕ := ((k + k) * N ^ 2) ^ g + 1

theorem AuxNs6058.aux_sym_8031 {L : Type} [Field L] (o : AuxNs6058 g N L) (hN : Even N) (N₀ : N ≠ 0)
    {Q : MvPolynomial (aux_sym_6119 (Fin g) N) ℂ} (hQ : Q.IsHomogeneous n) (hn : n ≤ k)
    (z : ∀ j < auxDef_243 g N k, eval (aux_sym_296 N o.Ω (j • o.a)) Q = 0) (x) : eval (aux_sym_296 N o.Ω x) Q = 0 := by
  rcases eq_or_ne n 0 with rfl | n₀
  · have := z 0 (Nat.succ_pos _)
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hQ.totalDegree_le), eval_C] at this ⊢
    exact this
  · exact o.dense Q n hQ ((aux_lem_32223 o.aux_sym_5808 hN id hQ).aux_eq_zero_lem_2131 o.aux_sym_5808 hN N₀ n₀ fun j hj =>
      z j (hj.trans_le (le_add_right (by gcongr)))) x

end AuxNs4304
