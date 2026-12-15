module
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticNs422
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart10
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmetic1926
public import Proofs.MatrixLinear.AbelianHeightsPolyDegEq
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart24
public import Proofs.CoreArithmetic.PolynomialRingsNs28CoreArithmeticEq
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

private theorem linear_recurrence_eq_lem_46 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem computable_abs_eq_lem_10 : Primrec Nat.factorial := by
  have hf : Primrec₂ fun n a : ℕ => (n + 1) * a :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp .fst (.const 1)) .snd
  refine (Primrec.nat_rec₁ 1 hf).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem linear_recurrence_eq_lem_524 : Primrec combinatoricsGraphDef_674 :=
  Primrec.nat_div.comp (Primrec.nat_mul.comp .id (Primrec.nat_add.comp .id (.const 1))) (.const 2)

private theorem linear_recurrence_eq_lem_974 : Primrec combinatoricsGraphDef_442 := by
  have h1 : Primrec fun g : ℕ => 2 * (g + 1) ^ 2 * 4 ^ g :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
      (linear_recurrence_eq_lem_46.comp (Primrec.nat_add.comp .id (.const 1)) (.const 2))) (linear_recurrence_eq_lem_46.comp (.const 4) .id)
  have h2 : Primrec fun g : ℕ => 2 + 2 * g ^ 2 * 2 ^ g :=
    Primrec.nat_add.comp (.const 2) (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (.const 2) (linear_recurrence_eq_lem_46.comp .id (.const 2))) (linear_recurrence_eq_lem_46.comp (.const 2) .id))
  exact Primrec.nat_mul.comp h1 (Primrec.nat_add.comp (linear_recurrence_eq_lem_46.comp h2 .id) (.const 1))

private theorem linear_recurrence_eq_lem_496 : Primrec combinatoricsGraphDef_428 := by
  have hs : Primrec fun g : ℕ => combinatoricsGraphDef_674 g + 1 := Primrec.nat_add.comp linear_recurrence_eq_lem_524 (.const 1)
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
    (computable_abs_eq_lem_10.comp hs)) hs) (linear_recurrence_eq_lem_46.comp (.const 2) hs)

private theorem linear_recurrence_eq_lem_460 : Primrec₂ combinatoricsGraphDef_54 := by
  have val_fld_5152 : Primrec fun p : ℕ × ℕ => p.2 ^ 2 := linear_recurrence_eq_lem_46.comp .snd (.const 2)
  have h1 : Primrec fun p : ℕ × ℕ => 1 + 4 * p.1 * p.2 ^ 2 :=
    Primrec.nat_add.comp (.const 1) (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 4) .fst) val_fld_5152)
  have h2 : Primrec fun p : ℕ × ℕ => 3 ^ (p.1 + 16 * p.1 * p.2 ^ 2) :=
    linear_recurrence_eq_lem_46.comp (.const 3)
      (Primrec.nat_add.comp .fst (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 16) .fst) val_fld_5152))
  have h3 : Primrec fun p : ℕ × ℕ => 48 * 3 ^ (p.1 + 16 * p.1 * p.2 ^ 2) * p.2 ^ 6 * combinatoricsGraphDef_428 p.1 :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 48) h2)
      (linear_recurrence_eq_lem_46.comp .snd (.const 6))) (linear_recurrence_eq_lem_496.comp .fst)
  exact Primrec.nat_add.comp h1 h3

theorem computable_le_lem_18 : Computable combinatoricsGraphDef_658 :=
  (Primrec.nat_mul.comp (.const 2) (linear_recurrence_eq_lem_460.comp .id linear_recurrence_eq_lem_974)).to_comp.of_eq fun g =>
    (combinatoricsGraphDef_658.eq_1 g).symm

theorem linear_recurrence_prop_lem_56 {g M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) (hle : combinatoricsGraphDef_658 g ≤ M) :
    CoreArithmeticNs422 g (1 / combinatoricsGraphDef_442 g) M := by
  have hD : (0 : ℝ) < combinatoricsGraphDef_442 g := by exact_mod_cast combinatorics_graph_le_lem_2084 g
  have hL : 2 * combinatoricsGraphDef_54 g (combinatoricsGraphDef_442 g) ≤ M := (combinatoricsGraphDef_658.eq_1 g).symm.trans_le hle
  refine ⟨one_div_pos.mpr hD, hM, h4, fun g' hg' => ?_, core_arithmetic_le_lem_2570 (combinatorics_graph_le_lem_2084 g) (by omega),
    core_arithmetic_le_lem_2570 (combinatorics_graph_le_lem_2084 g) (by omega)⟩
  refine (abs_eq_lem_700 g' hM h4).norm_sum_le_lem (one_div_le_one_div_of_le ?_ ?_)
  · exact_mod_cast combinatorics_graph_le_lem_2084 g'
  · exact_mod_cast combinatorics_graph_le_lem_1544 hg'

theorem linear_recurrence_exists_lem_18 : ∀ g : ℕ, 2 ≤ g → ∀ M : ℕ, 0 < M → combinatoricsGraphDef_658 g ≤ M → 4 ∣ M →
    (∃ T : PolynomialRingsNs1592 g M, T.IdealMvpolyPolyStruct4) ∧ IsCardLePred74 g M ∧ IsMatrixExistsPred74 g M ∧
      LinIndepStruct8 g M := by
  intro g hg M hM hle h4
  have hL := linear_recurrence_prop_lem_56 hM h4 hle
  have hF : ∀ g' ≤ g, IsMatrixLinearEqPred200 g' M := fun g' hg' => core_arithmetic_eq_lem_8096 (hL.mono hg')
  obtain ⟨hfin, matrix_linear_mem_lem_1702, -, -, log_height_finrank_le_lem_62⟩ := hF g le_rfl
  exact ⟨core_arithmetic_prop_lem_1926 PolynomialRingsNs28.matrix_eq_lem_2376 PolynomialRingsNs28.core_arithmetic_eq_lem_10800
    PolynomialRingsNs28.core_arithmetic_eq_lem_21122 PolynomialRingsNs28.core_arithmetic_eq_lem_13842 hg hL hF, matrix_linear_mem_lem_1702, matrix_linear_eq_lem_6220 hfin, log_height_finrank_le_lem_62⟩

end Arithmetic2.AbelianHeights
