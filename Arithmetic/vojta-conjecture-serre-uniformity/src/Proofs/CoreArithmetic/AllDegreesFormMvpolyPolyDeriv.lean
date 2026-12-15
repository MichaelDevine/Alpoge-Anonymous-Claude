import Proofs.CoreArithmetic.AllDegreesFormCombinatoricsGraphLe

namespace Arithmetic2.AllDegreesForm
open NumberField Polynomial PlacedTensorLiouville Arithmetic2.D WittSubspaceNs70

section
variable {α : Type} [Primcodable α] {f g : α → ℕ}

private theorem mvpoly_poly_deriv_exists_lem_52 (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_eq_lem_108 (hf : Computable f) (hg : Computable g) : Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem matrix_det_eq_zero_lem_2 (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_eq_lem (hf : Computable f) (c : ℕ) : Computable fun a => f a ^ c :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf (Computable.const c)

private theorem computable_eq_lem_58 (c : ℕ) : Computable fun _ : α => c := Computable.const c
end

private theorem computable_abs_eq_lem_10 : Primrec Nat.factorial := by
  have h : Primrec fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun y IH => (y + 1) * IH) n :=
    Primrec.nat_rec' Primrec.id (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.factorial_succ, ← ih]

private theorem computable_eq_lem_34 : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
private theorem coreArithmeticDef_78 : Computable fun p : ℕ × ℕ => p.2 := Computable.snd

private theorem computable_eq_lem_438 {f g : ℕ × ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun p => f p ^ g p :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

private theorem computable_eq_lem_740 : Computable fun p : ℕ × ℕ => p.1 + p.2 + 2 :=
  mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 computable_eq_lem_34 coreArithmeticDef_78) (computable_eq_lem_58 2)

private theorem computable_eq_lem_836 : Computable fun p : ℕ × ℕ => polynomialRingsDef_192 p.1 p.2 := by
  unfold polynomialRingsDef_192 polynomial_rings_ne_zero_lem_12 Arithmetic2.D.MatrixLinearNs1090
  exact mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 8) computable_eq_lem_34) (computable_eq_lem coreArithmeticDef_78 2)) (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 computable_eq_lem_34 coreArithmeticDef_78) (computable_eq_lem_58 2)))
    (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) computable_eq_lem_34) (computable_eq_lem_108 coreArithmeticDef_78 (computable_eq_lem_58 1)))) (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 100) (computable_eq_lem computable_eq_lem_34 2)) (computable_eq_lem coreArithmeticDef_78 4))) (computable_eq_lem_58 5)

private theorem core_arithmetic_eq_of_computable_lem_46 :
    Computable fun p : ℕ × ℕ => combinatoricsGraphDef_424 p.1 p.2 0 := by
  have hN1 : Computable fun p : ℕ × ℕ => p.2 * (p.2 + 1) := matrix_det_eq_zero_lem_2 coreArithmeticDef_78 (mvpoly_poly_deriv_exists_lem_52 coreArithmeticDef_78 (computable_eq_lem_58 1))
  have hbase : Computable fun p : ℕ × ℕ => (p.2 + 1) * (p.2 + 2) * (p.1 * p.2 + 1) ^ 2 :=
    matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 coreArithmeticDef_78 (computable_eq_lem_58 1)) (mvpoly_poly_deriv_exists_lem_52 coreArithmeticDef_78 (computable_eq_lem_58 2))) (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 computable_eq_lem_34 coreArithmeticDef_78) (computable_eq_lem_58 1)) 2)
  unfold combinatoricsGraphDef_424
  exact mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_abs_eq_lem_10.to_comp.comp coreArithmeticDef_78) (computable_eq_lem_438 hbase hN1)) hN1

private theorem computable_eq_lem_638 : Computable fun p : ℕ × ℕ => IsCombinatoricsGraphLePred84 p.1 p.2 := by
  unfold IsCombinatoricsGraphLePred84
  exact matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 core_arithmetic_eq_of_computable_lem_46 (computable_eq_lem_58 1)) (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 64) (computable_eq_lem computable_eq_lem_740 8))

private theorem computable_eq_lem_1136 : Computable fun p : ℕ × ℕ => abelianHeightsDef_626 p.1 p.2 := by
  unfold abelianHeightsDef_626
  exact matrix_det_eq_zero_lem_2 (computable_eq_lem_58 64) (computable_eq_lem computable_eq_lem_740 8)

private theorem computable_eq_lem_472 : Computable fun p : ℕ × ℕ => coreArithmeticDef_2712 p.1 p.2 := by
  unfold coreArithmeticDef_2712
  exact computable_eq_lem computable_eq_lem_740 24

private theorem computable_eq_lem_1248 : Computable fun p : ℕ × ℕ => coreArithmeticDef_444 p.1 p.2 := by
  unfold coreArithmeticDef_444
  exact computable_eq_lem computable_eq_lem_740 24

private theorem computable_eq_lem_824 : Computable fun p : ℕ × ℕ => mvpolyPolyInjDef_10 p.1 p.2 := by
  unfold mvpolyPolyInjDef_10
  exact mvpoly_poly_deriv_exists_lem_52 computable_eq_lem_472 computable_eq_lem_1248

private theorem computable_eq_lem_1230 : Computable fun p : ℕ × ℕ => coreArithmeticDef_2440 p.1 p.2 := by
  unfold coreArithmeticDef_2440
  exact computable_eq_lem computable_eq_lem_740 16

private theorem core_arithmetic_eq_of_computable_lem_66 {cm matrix_linear_prop_of_prime_lem_26 cd cp : ℕ → ℕ → ℕ} {B : ℕ → ℕ}
    (hm : Computable fun p : ℕ × ℕ => cm p.1 p.2) (hq : Computable fun p : ℕ × ℕ => matrix_linear_prop_of_prime_lem_26 p.1 p.2)
    (hd : Computable fun p : ℕ × ℕ => cd p.1 p.2) (hp : Computable fun p : ℕ × ℕ => cp p.1 p.2)
    (hB : Computable B) : Computable fun p : ℕ × ℕ => polynomialRingsDef_430 cm matrix_linear_prop_of_prime_lem_26 cd cp B p.1 p.2 := by
  have hk := computable_eq_lem_836
  unfold polynomialRingsDef_430
  exact matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 8) hk) (mvpoly_poly_deriv_exists_lem_52 hm (computable_eq_lem_58 1))) (mvpoly_poly_deriv_exists_lem_52 hq (computable_eq_lem_58 1)))
    (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 hd hp) (computable_eq_lem_58 1))) (mvpoly_poly_deriv_exists_lem_52 (hB.comp hk) (computable_eq_lem_58 1))

theorem core_arithmetic_eq_of_computable_lem_42 {B : ℕ → ℕ} (hB : Computable B) :
    Computable fun p : ℕ × ℕ => coreArithmeticDef_2294 B p.1 p.2 := by
  unfold coreArithmeticDef_2294
  exact core_arithmetic_eq_of_computable_lem_66 computable_eq_lem_638 computable_eq_lem_1136 computable_eq_lem_824
    computable_eq_lem_1230 hB

theorem core_arithmetic_eq_of_computable_lem_114 {B : ℕ → ℕ} (hB : Computable B) :
    Computable fun p : ℕ × ℕ => 9 * coreArithmeticDef_2294 B p.1 p.2 * (coreArithmeticDef_2294 B p.1 p.2).factorial := by
  have hc := core_arithmetic_eq_of_computable_lem_42 hB
  exact matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 9) hc) (computable_abs_eq_lem_10.to_comp.comp hc)

private theorem computable_sum_mem_lem_16 {g : ℕ → ℕ → ℕ} (hg : Computable₂ g) :
    Computable fun δ : ℕ => ∑ N ∈ Finset.range (δ + 1), g δ N := by
  have h : Computable fun δ : ℕ =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + g δ y) (δ + 1) :=
    Computable.nat_rec (mvpoly_poly_deriv_exists_lem_52 Computable.id (computable_eq_lem_58 1)) (computable_eq_lem_58 0)
      (mvpoly_poly_deriv_exists_lem_52 (Computable.snd.comp Computable.snd) (hg.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  refine h.of_eq fun δ => ?_
  induction δ + 1 with
  | zero => rfl
  | succ k ih => rw [Finset.sum_range_succ, ← ih]

theorem computable_prop_lem_74 {B : ℕ → ℕ} (hB : Computable B) :
    Computable (sumDef_630 (coreArithmeticDef_2294 B)) := by
  have hc := core_arithmetic_eq_of_computable_lem_42 hB
  have hg : Computable₂ fun δ N : ℕ => coreArithmeticDef_2294 B (28 * δ ^ 9) N :=
    (hc.comp (Computable.pair (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 28) (computable_eq_lem Computable.fst 9)) Computable.snd)).to₂
  unfold sumDef_630
  exact matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 4) (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 Computable.id (computable_eq_lem_58 2)) 216)) (mvpoly_poly_deriv_exists_lem_52 (computable_sum_mem_lem_16 hg) (computable_eq_lem_58 1))

end Arithmetic2.AllDegreesForm
