import Proofs.CoreArithmetic.WittSubspaceNs696ComputableEqPred18
import Proofs.CombinatoricsGraph.WittSubspaceNs696CalculusComputableEq16
import Proofs.CoreArithmetic.RothTheoremCoreArithmeticLePart3
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2
section Constants
variable {α : Type} [Primcodable α] {N q d t u : α → ℕ}

theorem computable_eq_lem_478 (hN : Computable N) (ht : Computable t) : Computable fun a => kappa4 (N a) (t
    a) :=
  (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 24) hN) (mvpoly_poly_deriv_exists_lem_52 hN (computable_eq_lem_58 1))) (mvpoly_poly_deriv_exists_lem_52 ht (computable_eq_lem_58 1))).of_eq fun _ => rfl

theorem computable_eq_lem_1204 (hN : Computable N) (ht : Computable t) : Computable fun a => kappa5 (N
    a) (t a) :=
  (computable_eq_lem (computable_eq_lem_478 hN ht) (computable_eq_lem_58 2)).of_eq fun _ => rfl

theorem computable_eq_lem_238 (hN : Computable N) (hq : Computable q) : Computable fun a => kappa6 (N a) (q
    a) :=
  (mvpoly_poly_deriv_exists_lem_52 (RothTheorem.computable_eq_lem_1324.comp (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 8) (mvpoly_poly_deriv_exists_lem_52 hq (computable_eq_lem_58 1))) hN)) (computable_eq_lem_58
      1)).of_eq
    fun _ => rfl

theorem computable_eq_lem_754 (hN : Computable N) (hq : Computable q) : Computable fun a => kappa7 (N
    a) (q a) :=
  have hb := computable_eq_lem_238 hN hq
  (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 hN (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 hb (computable_eq_lem_58 1)) hN)) hb).of_eq fun _ => rfl

theorem computable_eq_lem_118 (hN : Computable N) (hq : Computable q) : Computable fun a => kappa8 (N
    a) (q a) :=
  (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_238 hN hq) (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (computable_eq_lem_754 hN hq))) (computable_eq_lem_58
      4)).of_eq fun _ => rfl

theorem computable_eq_lem_506 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => kappa9 (N a) (q a) (t a) :=
  (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 16) hN) (computable_eq_lem_118 hN hq)) (mvpoly_poly_deriv_exists_lem_52 ht (computable_eq_lem_58 1))).of_eq fun _ => rfl

theorem computable_eq_lem_1310 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => kappa10 (N a) (q a) (t a) :=
  (computable_eq_lem_16 (computable_eq_lem (computable_eq_lem_58 4) (computable_eq_lem_46 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_506 hN hq ht) (computable_eq_lem_58 3))
    (computable_eq_lem_238 hN hq)) (computable_eq_lem_58 1)) (computable_eq_lem_58 2))) (computable_eq_lem_58 1)).of_eq fun _ => rfl

theorem computable_eq_lem_280 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => kappa11 (N a) (q a) (d a) (t a) :=
  (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) hd) (computable_eq_lem hN (computable_eq_lem_58 2)))
    (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_506 hN hq ht) (computable_eq_lem_118 hN hq))) (computable_eq_lem_58 1)).of_eq fun _ => rfl

theorem computable_eq_lem_968 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => kappa12 (N a) (q a) (d a) (t a) :=
  have hm := computable_eq_lem_1310 hN hq ht
  (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 4) hm) (computable_eq_lem_58 4)) (mvpoly_poly_deriv_exists_lem_52 hm (computable_eq_lem_58 1)))
    (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_1204 hN ht) (computable_eq_lem_58 1))) (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 8) (computable_eq_lem_280 hN hq hd ht))) (computable_eq_lem_58
        5)).of_eq
    fun _ => rfl

theorem computable_eq_lem_646 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => kappa13 (N a) (q a) (d a) (t a) :=
  (matrix_det_eq_zero_lem_2 hd (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_1310 hN hq ht) (computable_eq_lem_58 1)) hN)
    (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_506 hN hq ht) (computable_eq_lem_118 hN hq))) (computable_eq_lem_58 1))).of_eq fun _ => rfl

theorem computable_eq_lem_692 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => kappa14 (N a) (q a) (d a) (t a) :=
  (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 hN (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_506 hN hq ht) (computable_eq_lem_118 hN hq))) (computable_eq_lem_968 hN hq
      hd ht)).of_eq
    fun _ => rfl

theorem computable_eq_lem_1014 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => kappa15 (N a) (q a) (t a) :=
  (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_506 hN hq ht) hN) (computable_eq_lem_1204 hN ht)).of_eq fun _ => rfl

theorem computable_eq_lem_1278 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => kappa16 (N a) (q a) (d a) (t a) :=
  have hm := computable_eq_lem_1310 hN hq ht
  have hD := computable_eq_lem_692 hN hq hd ht
  (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 hD (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) hm)) (computable_eq_lem_58 4)) (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 4) hm) (computable_eq_lem_58 2)))
    (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 hm (computable_eq_lem_58 1)) hD)).of_eq
    fun _ => rfl

theorem computable_eq_lem_912 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) : Computable fun a => kappa17 (N a) (q a) (d a) (t a) (u a) :=
  have hT := computable_eq_lem_968 hN hq hd ht
  have hA := computable_eq_lem_280 hN hq hd ht
  (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 hd hN) (mvpoly_poly_deriv_exists_lem_52 hu (computable_eq_lem_58 1)))
    (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) hT) (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) hA) (computable_eq_lem_646 hN hq hd
        ht))
      (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) hA))) hT) (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (computable_eq_lem_1278 hN hq hd ht))
          hN))).of_eq fun _ => rfl

theorem computable_eq_lem_86 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => kappa20 (N a) (q a) (t a) :=
  (matrix_det_eq_zero_lem_2 hq (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_1204 hN ht) (computable_eq_lem_58 1)) hN)).of_eq fun _ => rfl

theorem computable_eq_lem_94 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => kappa21 (N a) (q a) (d a) (t a) :=
  have hA := computable_eq_lem_280 hN hq hd ht
  (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 4) hA) (computable_eq_lem_646 hN hq hd ht)) (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 4) hA))
    (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_1014 hN hq ht) (computable_eq_lem_86 hN hq ht))
      (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 8) hd) hN) (computable_eq_lem_58 8)))) (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 4) hN)) (computable_eq_lem_58
          4)).of_eq fun _ => rfl

end Constants

theorem core_arithmetic_eq_lem_11718 (N q d t u j : ℕ) : kappa18 N q d t u (j + 1) =
    Nat.rec (motive := fun _ => ℕ) (d * kappa16 N q d t)
      (fun _ x => x + kappa16 N q d t + (d - 1) * (4 * (x + kappa16 N q d t) + 2 + kappa17 N q d t
          u)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show kappa18 N q d t u (j + 1 + 1) = kappa18 N q d t u (j + 1) + kappa16 N q d t +
      (d - 1) * (4 * (kappa18 N q d t u (j + 1) + kappa16 N q d t) + 2 + kappa17 N q d t u) from rfl, ih]

section Degrees
variable {α : Type} [Primcodable α] {N q d t u j : α → ℕ}

theorem computable_eq_lem_808 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) (hj : Computable j) :
    Computable fun a => kappa18 (N a) (q a) (d a) (t a) (u a) (j a) := by
  have hK := computable_eq_lem_1278 hN hq hd ht
  have hC := computable_eq_lem_912 hN hq hd ht hu
  have core_arithmetic_exists_lem_630 : Computable fun x : (α × ℕ) × ℕ × ℕ =>
      x.2.2 + kappa16 (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1) +
        (d x.1.1 - 1) * (4 * (x.2.2 + kappa16 (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1)) + 2 +
          kappa17 (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1) (u x.1.1)) :=
    have f1 : Computable fun x : (α × ℕ) × ℕ × ℕ => x.1.1 := Computable.fst.comp Computable.fst
    have e2 : Computable fun x : (α × ℕ) × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
    mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 e2 (hK.comp f1)) (matrix_det_eq_zero_lem_2 (computable_eq_lem_16 (hd.comp f1) (computable_eq_lem_58 1))
      (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 4) (mvpoly_poly_deriv_exists_lem_52 e2 (hK.comp f1))) (computable_eq_lem_58 2)) (hC.comp f1)))
  have hrec := Computable.nat_rec (σ := ℕ) Computable.snd
    (matrix_det_eq_zero_lem_2 (hd.comp Computable.fst) (hK.comp Computable.fst)) core_arithmetic_exists_lem_630.to₂
  refine (Computable.nat_casesOn hj (computable_eq_lem_58 0) hrec.to₂).of_eq fun a => ?_
  generalize j a = n
  cases n with
  | zero => rfl
  | succ n => exact (core_arithmetic_eq_lem_11718 (N a) (q a) (d a) (t a) (u a) n).symm

theorem computable_eq_lem_774 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) (hj : Computable j) :
    Computable fun a => kappa19 (N a) (q a) (d a) (t a) (u a) (j a) :=
  (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 4) (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_808 hN hq hd ht hu (computable_eq_lem_16 hj (computable_eq_lem_58 1)))
    (computable_eq_lem_1278 hN hq hd ht))) (computable_eq_lem_58 2)) (computable_eq_lem_912 hN hq hd ht hu)).of_eq fun _ => rfl

theorem computable_eq_lem_1270 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) : Computable fun a => kappa22 (N a) (q a) (d a) (t a) (u a) :=
  (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52
      (mvpoly_poly_deriv_exists_lem_52
    (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 hN hq) hd) ht) hu) (computable_eq_lem_1310 hN hq ht)) (computable_eq_lem_1204 hN ht))
    (computable_eq_lem_280 hN hq hd ht)) (computable_eq_lem_968 hN hq hd ht)) (computable_eq_lem_646 hN hq hd ht))
    (computable_eq_lem_1014 hN hq ht)) (computable_eq_lem_692 hN hq hd ht)) (computable_eq_lem_1278 hN hq hd ht))
    (computable_eq_lem_912 hN hq hd ht hu)) (computable_eq_lem_808 hN hq hd ht hu (mvpoly_poly_deriv_exists_lem_52 hd (computable_eq_lem_58 1))))
    (computable_eq_lem_774 hN hq hd ht hu (mvpoly_poly_deriv_exists_lem_52 hd (computable_eq_lem_58 1)))) (computable_eq_lem_94 hN hq hd ht))
    (computable_eq_lem_86 hN hq ht)) (computable_eq_lem_58 10)) (computable_eq_lem_58 8)).of_eq fun _ => rfl

end Degrees

theorem computable_eq_lem_1132 : IsComputableEqPred18 := by
  intro B cF hB hcF
  have hN : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hq : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hu : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hk := computable_eq_lem_1270 hN hq hd ht hu
  exact (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (hB.comp (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 5) (computable_eq_lem hk (computable_eq_lem_58 2)))) (computable_eq_lem_58 1)) (mvpoly_poly_deriv_exists_lem_52 hcF
      (computable_eq_lem_58 1)))
    (mvpoly_poly_deriv_exists_lem_52 hu (computable_eq_lem_58 1))) (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 6) (computable_eq_lem hd (computable_eq_lem_58 2))) (computable_eq_lem hN (computable_eq_lem_58
        2)))).of_eq fun _ => rfl

end ExplicitBounds.WittSubspaceNs696
