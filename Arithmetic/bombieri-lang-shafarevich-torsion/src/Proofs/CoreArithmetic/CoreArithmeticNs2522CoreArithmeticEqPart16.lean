import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmetic1824
import Proofs.PolynomialRings.CoreArithmeticNs2522MatrixMatrix12

namespace CoreArithmeticNs2522

open WittSubspaceNs424 CombinatoricsGraphNs334

def core_arithmetic_eq_lem_12580 (e : ℕ → ℕ) (g : ℕ) : ℕ := coreArithmeticDef_1824 e g * polynomialRingsDef_776 g

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem core_arithmetic_dvd_lem_66 (e : ℕ → ℕ) (g : ℕ) : polynomialRingsDef_776 g ∣ core_arithmetic_eq_lem_12580 e g := dvd_mul_left _ _

theorem core_arithmetic_eq_lem_20786 (h : PolynomialRingsNs780 e C) :
    IsWittSubspaceNeZeroPred26 (core_arithmetic_eq_lem_12580 e) fun g => sumDef_642 e C g (core_arithmetic_eq_lem_12580 e g) := fun g =>
  have z : core_arithmetic_eq_lem_12580 e g ≠ 0 :=
    mul_ne_zero (core_arithmetic_ne_zero_lem_548 e g) (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _))
  ⟨z, ((core_arithmetic_ne_zero_lem_132 g).mul_right _).mul_right _, core_arithmetic_prop_lem_2826 h z (dvd_mul_right _ _)⟩

theorem computable_eq_lem_888 (he : Computable e) : Computable (core_arithmetic_eq_lem_12580 e) := by
  have h : Computable fun g => computableDef_38 g 2 := computable_eq_lem_1060.comp .id (.const 2)
  have h' : Computable polynomialRingsDef_776 := by
    unfold polynomialRingsDef_776
    exact LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul (.const 2) (LinearRecurrenceNs142.LinearRecurrenceNatNs8.factorial_2 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul (by fun_prop) h))
  unfold core_arithmetic_eq_lem_12580
  exact LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul (computable_eq_lem_532 he) h'

theorem computable_eq_lem_620 (he : Computable e) (hC : Computable₂ C) {M : ℕ → ℕ} (hM : Computable M) :
    Computable₂ fun g => sumDef_642 e C g (M g) := by
  have h₁ : Computable fun x : ℕ × ℕ => coreArithmeticDef_1710 e x.1 := (computable_eq_lem_600 he).comp .fst
  have h₂ : Computable fun g => abelianHeightsDef_44 (coreArithmeticDef_714 g (M g) (4 * (g + 1).factorial)) :=
    computable_eq_lem_1332.comp (computable_eq_lem_744 .id hM (by fun_prop))
  exact LinearRecurrenceNs142.LinearRecurrenceNatNs8.add (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul h₁ (LinearRecurrenceNs142.LinearRecurrenceNatNs8.add (h₂.comp .fst) (.const 1))) .snd)
    (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_1308 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.map (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_14 h₁) (h := fun x n => C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

theorem computable_exists_lem_2 (h : IsComputableExistsPred134) :
    ∃ M C', Computable M ∧ Computable₂ C' ∧ IsWittSubspaceNeZeroPred26 M C' ∧ ∀ g, polynomialRingsDef_776 g ∣ M g :=
  have ⟨e, _, he, hC, h⟩ := h
  ⟨_, _, computable_eq_lem_888 he, computable_eq_lem_620 he hC (computable_eq_lem_888 he), core_arithmetic_eq_lem_20786 h,
    core_arithmetic_dvd_lem_66 e⟩

end CoreArithmeticNs2522
