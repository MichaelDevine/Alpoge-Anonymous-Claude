import Proofs.PolynomialRings.RothPolynomialRings1134Part2
import Proofs.CoreArithmetic.Arithmetic2CalculusMvpolyPolyDerivPart2
import Proofs.CoreArithmetic.RothTheoremCoreArithmetic2692

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic2 Arithmetic2.Roth

def IsComputableLePred8 : Prop := ∀ B : ℕ → ℕ, Computable B →
  Computable (fun a : ℕ × ℕ × ℕ => coreArithmeticDef_2180 B a.1 a.2.1 a.2.2) ∧
    Computable (fun a : ℕ × ℕ => mvpolyPolyPrimeDef_14 (coreArithmeticDef_2180 B) a.1 a.2)

theorem core_arithmetic_le_lem_1636 (m : ℕ) : Nat.log 2 (m + 1) =
    if 2 ^ (Nat.log 2 m + 1) ≤ m + 1 then Nat.log 2 m + 1 else Nat.log 2 m := by
  have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hle : 2 ^ Nat.log 2 m ≤ m + 1 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · exact (Nat.pow_log_le_self 2 hm.ne').trans (Nat.le_succ m)
  split_ifs with h
  · refine Nat.log_eq_of_pow_le_of_lt_pow h ?_
    have e : m + 1 = 2 ^ (Nat.log 2 m + 1) := le_antisymm (by omega) h
    rw [e, pow_succ 2 (Nat.log 2 m + 1)]
    have : 0 < 2 ^ (Nat.log 2 m + 1) := by positivity
    omega
  · exact Nat.log_eq_of_pow_le_of_lt_pow hle (by omega)

theorem core_arithmetic_eq_lem_14626 : Primrec (Nat.log 2) := by
  have deriv_coeff_nat_deg_le_lem_6 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hs : Primrec₂ fun (m acc : ℕ) => if 2 ^ (acc + 1) ≤ m + 1 then acc + 1 else acc :=
    Primrec.ite (Primrec.nat_le.comp
        (deriv_coeff_nat_deg_le_lem_6.comp (Primrec.const 2) (Primrec.succ.comp Primrec.snd))
        (Primrec.succ.comp Primrec.fst))
      (Primrec.succ.comp Primrec.snd) Primrec.snd
  refine Primrec.of_eq (Primrec.nat_rec₁ 0 hs) fun m => ?_
  induction m with
  | zero => simp
  | succ m ih =>
    rw [core_arithmetic_le_lem_1636, ← ih]

theorem computable_eq_lem_252 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

theorem computable_eq_lem_706 {α : Type} [Primcodable α] {n d t : α → ℕ} (hn : Computable n)
    (hd : Computable d) (ht : Computable t) : Computable fun a => coreArithmeticDef_118 (n a) (d a) (t a) := by
  have he : Computable fun a => polynomialRingsDef_1134 (n a) (d a) (t a) :=
    matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 32) hn) (computable_eq_lem hd (computable_eq_lem_58 2))) (mvpoly_poly_deriv_exists_lem_52 ht (computable_eq_lem_58 1))
  have hK : Computable fun a => polynomialRingsDef_482 (n a) (d a) (t a) :=
    matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_252 hd (computable_eq_lem_58 1)) (mvpoly_poly_deriv_exists_lem_52 hn (computable_eq_lem_58 2))) (mvpoly_poly_deriv_exists_lem_52 he (computable_eq_lem_58 1))
  have hE : Computable fun a => coreArithmeticDef_2692 (2 * (n a - 1)) (polynomialRingsDef_1134 (n a) (d a) (t a)) :=
    have hS := matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (computable_eq_lem_252 hn (computable_eq_lem_58 1))
    computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 he hS) (computable_eq_lem_58 4)) (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) hS) (computable_eq_lem_58 2))
  have hh : Computable fun a => coreArithmeticDef_2606 (n a) (d a) (t a) :=
    mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 hE hK) (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 4) hn)
  exact mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 6) hh) he) (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 8) (mvpoly_poly_deriv_exists_lem_52 hd (computable_eq_lem_58 2)))

theorem computable_eq_lem_952 {α : Type} [Primcodable α] {B : ℕ → ℕ} (artinGaloisDef_92 : Computable B)
    {n d t : α → ℕ} (hn : Computable n) (hd : Computable d) (ht : Computable t) :
    Computable fun a => coreArithmeticDef_2180 B (n a) (d a) (t a) := by
  have hk := computable_eq_lem_706 hn hd ht
  have hB : Computable fun a => B (coreArithmeticDef_118 (n a) (d a) (t a)) := artinGaloisDef_92.comp hk
  have hL : Computable fun a =>
      polynomialRingsDef_388 (B (coreArithmeticDef_118 (n a) (d a) (t a))) (B (coreArithmeticDef_118 (n a) (d a) (t a))) (coreArithmeticDef_118 (n a) (d a)
          (t a)) :=
    matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 hB hB) (computable_eq_lem_58 1)) (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 hk (computable_eq_lem_58 1)) (computable_eq_lem_58 2))
  exact matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 hL (computable_eq_lem_58 1)) (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 hd (computable_eq_lem_58 2)) (computable_eq_lem_58 2))

theorem computable_eq_lem_1022 : IsComputableLePred8 := by
  intro B artinGaloisDef_92
  have h1 : Computable fun a : ℕ × ℕ × ℕ => a.1 := Computable.fst
  have h2 : Computable fun a : ℕ × ℕ × ℕ => a.2.1 := Computable.fst.comp Computable.snd
  have h3 : Computable fun a : ℕ × ℕ × ℕ => a.2.2 := Computable.snd.comp Computable.snd
  refine ⟨computable_eq_lem_952 artinGaloisDef_92 h1 h2 h3, ?_⟩
  have hd : Computable fun a : ℕ × ℕ => a.1 := Computable.fst
  have ht : Computable fun a : ℕ × ℕ => a.2 := Computable.snd
  have hN : Computable fun a : ℕ × ℕ => polynomialRingsDef_792 a.1 a.2 :=
    mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 12) (mvpoly_poly_deriv_exists_lem_52 (core_arithmetic_eq_lem_14626.to_comp.comp hd) (computable_eq_lem_58 1)))
      (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 ht (computable_eq_lem_58 1)) (computable_eq_lem_58 2))) (computable_eq_lem_58 2)
  have hT : Computable fun a : ℕ × ℕ => polynomialRingsDef_224 a.2 := mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 12) ht) (computable_eq_lem_58 11)
  exact matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 hd (computable_eq_lem_58 4)) (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_952 artinGaloisDef_92 hN hd hT)
    (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 8) (mvpoly_poly_deriv_exists_lem_52 hd (computable_eq_lem_58 2))) (mvpoly_poly_deriv_exists_lem_52 ht (computable_eq_lem_58 1))))

end ExplicitBounds.RothTheorem
