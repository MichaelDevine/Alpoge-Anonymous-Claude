module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleTensorLiouvilleLe
public import Proofs.CoreArithmetic.CoreArithmeticNs1266CoreArithmetic22Part2

@[expose] public section

open Finset Polynomial

namespace PlacedTensorLiouville.CoreArithmeticNs1266

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

noncomputable def IsSumProdEqPred10 (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : ℚ[X] :=
  ∑ z : ∀ v, Y v, (∏ v, A v (x v) (z v)) * C (T z)

noncomputable def deg_ne_lem (A : ∀ v, X v → Y v → ℚ[X]) : ℕ :=
  ∑ v, univ.sup fun p : X v × Y v => (A v p.1 p.2).natDegree

theorem nat_deg_le_lem_210 (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    (IsSumProdEqPred10 A T x).natDegree ≤ deg_ne_lem A := by
  refine natDegree_sum_le_of_forall_le _ _ fun z _ => (natDegree_mul_C_le _ _).trans <|
    (natDegree_prod_le _ _).trans <| sum_le_sum fun v _ => ?_
  exact le_sup (f := fun p : X v × Y v => (A v p.1 p.2).natDegree) (mem_univ (x v, z v))

omit [∀ v, Fintype (X v)] in
theorem core_arithmetic_eq_lem_5916 (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) (t : ℚ) :
    (IsSumProdEqPred10 A T x).eval t = tensorLiouvilleDef_120 (fun v a b => (A v a b).eval t) T x := by
  simp [IsSumProdEqPred10, tensorLiouvilleDef_120, eval_finsetSum, eval_prod]

theorem coeff_prod_eq_lem_6 {n e : ℕ} (p : Fin n → ℚ[X]) (hp : ∀ i, ∀ d < e, (p i).coeff d = 0) :
    (∏ i, p i).coeff (e * n) = ∏ i, (p i).coeff e := by
  choose q hq using fun i => X_pow_dvd_iff.mpr (hp i)
  rw [prod_congr rfl fun i _ => hq i, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    ← pow_mul, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_prod]
  exact prod_congr rfl fun i _ => by rw [hq i, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]

omit [∀ v, Fintype (X v)] in
theorem core_arithmetic_eq_lem_12600 (o : V) (c : ℚ) (B : ∀ v, X v → Y v → ℚ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    tensorLiouvilleDef_120 (fun v a b => (if v = o then c else 1) * B v a b) T x = c * tensorLiouvilleDef_120 B T x := by
  simp only [tensorLiouvilleDef_120, prod_mul_distrib, prod_ite_eq', mem_univ, if_true, mul_sum, mul_assoc]

theorem coeff_prod_eq_of_sum_lem_4 {A : ∀ v, X v → Y v → ℚ[X]} {e : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h : CoreArithmeticNs682 A e S T) (n : ℕ) (x : ∀ v, Fin n → X v) :
    tensorPower n S x = ∑ j : Fin (deg_ne_lem A * n + 1), (norm_le_lem_1096 j).coeff (e * n) *
      tensorLiouvilleDef_120 (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, (A v (a i) (b i)).eval (coreArithmeticDef_22 j))
        (tensorPower n T) x := by
  set P : ℚ[X] := ∏ i, IsSumProdEqPred10 A T fun v => x v i with hP
  have IsPolyCoeffNatDegLePred6 : P.natDegree < deg_ne_lem A * n + 1 := Nat.lt_succ_of_le <| (natDegree_prod_le _ _).trans <|
    (sum_le_sum fun i _ => nat_deg_le_lem_210 A T _).trans (by simp [mul_comm])
  have hc : P.coeff (e * n) = tensorPower n S x := by
    rw [hP, coeff_prod_eq_lem_6]
    · exact prod_congr rfl fun i _ => by simpa [IsSumProdEqPred10] using h (fun v => x v i) e le_rfl
    · intro i d hd
      simpa [IsSumProdEqPred10, hd.ne] using h (fun v => x v i) d hd.le
  rw [← hc, coeff_prop_of_nat_deg_lem_2 P IsPolyCoeffNatDegLePred6]
  refine sum_congr rfl fun j _ => congrArg _ ?_
  rw [hP, eval_prod]
  simp only [core_arithmetic_eq_lem_5916]
  exact congrFun (prod_eq_lem_538 (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y)
    (fun _ v a b => (A v a b).eval (coreArithmeticDef_22 j)) fun _ => T) x

end PlacedTensorLiouville.CoreArithmeticNs1266
