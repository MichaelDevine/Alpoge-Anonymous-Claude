module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3
public import Proofs.MvPolynomial.MvpolyFinsetCoeffEq16

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037
open MvPolynomial

namespace AuxNs32

namespace AuxNs46

open aux_sym_5167.aux_sym_10678.AuxNs6472 aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyFinsetNs4

variable {τ K : Type} [Field K] (y : τ → K)

def aux_sym_131 (P : MvPolynomial (Option τ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ τ P).map (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom

theorem aeval_eval_eq_of_mvpoly_lem_24 (x : K) (P : MvPolynomial (Option τ) ℤ) :
    (aux_sym_131 y P).eval x = aeval (fun o : Option τ => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aux_sym_131]
  | add p q hp hq => simp_all [aux_sym_131]
  | mul_X p n hp => cases n <;> simp_all [aux_sym_131]

theorem mvpoly_eq_lem_208 (P : MvPolynomial (Option τ) ℤ) :
    aux_sym_131 y (pderiv none P) = (aux_sym_131 y P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aux_sym_131]
  | add p q hp hq => simp_all [aux_sym_131]
  | mul_X p n hp => cases n <;> simp_all [aux_sym_131, Derivation.leibniz] <;> ring

theorem mvpoly_lem_109 {σ : Type} (i : σ) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (k : ℕ) :
    ((pderiv i)^[k] P).totalDegree ≤ g ∧ mvpolyCoeffSumDef_18 ((pderiv i)^[k] P) ≤ g ^ k * 2 ^ g := by
  induction k with
  | zero => exact ⟨hP.1, by simpa [mvpolyCoeffSumDef_18] using hP.2⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(aux_sym_6705 _ i).trans ih.1, (mvpoly_le_lem_128 _ i).trans ?_⟩
    calc _ ≤ g * (g ^ k * 2 ^ g) := Nat.mul_le_mul ih.1 ih.2
      _ = g ^ (k + 1) * 2 ^ g := by ring

theorem aux_le_lem_8395 {g k : ℕ} (hk : k ≤ g) : g ^ k * 2 ^ g ≤ 2 ^ (g * g + g) := by
  rw [pow_add]
  refine Nat.mul_le_mul_right _ ?_
  calc g ^ k ≤ (2 ^ g) ^ k := Nat.pow_le_pow_left g.lt_two_pow_self.le k
    _ ≤ (2 ^ g) ^ g := Nat.pow_le_pow_right (by positivity) hk
    _ = 2 ^ (g * g) := by rw [← pow_mul]

theorem aux_le_lem_5447 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : g * g + g ≤ G' g := by
  have aux_sym_8526 : id ≤ G := fun b =>
    ((Nat.le_self_pow (by omega) b).trans (Nat.pow_le_pow_left (by omega) _)).trans (hG.1.2 b)
  calc g * g + g ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G g := hG.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le aux_sym_8526 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hG.2 g

end AuxNs46

theorem aux_lem_4002 : auxDef_5659 := by
  intro G G' hG E g x ⟨H, h_step_8519, h_step_53716, h_step_39941⟩
  set q := AuxNs46.aux_sym_131 E.y H with hq
  have hinj : Function.Injective (aeval E.y : MvPolynomial E.τ ℤ →ₐ[ℤ] E.K) :=
    algebraicIndependent_iff_injective_aeval.mp (E.indep.restrictScalars (K := ℚ) Int.cast_injective)
  have aux_sym_2439 : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr h_step_8519)
  have aux_sym_5102 : q.IsRoot x := by rw [Polynomial.IsRoot, hq, AuxNs46.aeval_eval_eq_of_mvpoly_lem_24]; exact h_step_39941
  set m := q.rootMultiplicity x with h_step_20199
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos aux_sym_2439).mpr aux_sym_5102
  have aux_sym_8036 : (Polynomial.derivative^[m] q).eval x ≠ 0 := by
    rw [h_step_20199, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x aux_sym_2439)
  have aux_sym_6613 : m ≤ g := by
    have aux_sym_8921 : m ≤ q.natDegree := by
      by_contra h
      exact aux_sym_8036 (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine aux_sym_8921.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans h_step_53716.1
  have h_step_25556 : ∀ k, AuxNs46.aux_sym_131 E.y ((pderiv none)^[k] H) = Polynomial.derivative^[k] q := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', AuxNs46.mvpoly_eq_lem_208, ih]
  refine ⟨(pderiv none)^[m - 1] H, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := AuxNs46.mvpoly_lem_109 none h_step_53716 (m - 1)
    have hG' := AuxNs46.aux_le_lem_5447 hG g
    exact ⟨h1.trans (by omega),
      h2.trans ((AuxNs46.aux_le_lem_8395 (by omega)).trans (Nat.pow_le_pow_right (by norm_num) hG'))⟩
  · rw [← AuxNs46.aeval_eval_eq_of_mvpoly_lem_24, h_step_25556]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  · have hsucc : m - 1 + 1 = m := by omega
    rw [← Function.iterate_succ_apply' (pderiv none), ← AuxNs46.aeval_eval_eq_of_mvpoly_lem_24, h_step_25556, Nat.succ_eq_add_one, hsucc]
    exact aux_sym_8036

end AuxNs32
end aux_sym_5167.V.aux_sym_7037
