import Proofs.AbelianHeights.CoreArithmeticNs120LogHeightFinrank
import Proofs.PolynomialRings.CoreArithmeticNs2522CoreArithmeticNs2912
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart6

namespace CoreArithmeticNs2522

variable {β D S : ℕ → ℕ}

theorem core_arithmetic_eq_lem_14108 (h : ∀ n, IsDiscrFinrankMatrixLePred (β n) n fun F => CoreArithmeticNs522 F.complex (D n).factorial) :
    CoreArithmeticNs1606 β fun n k => computableDef_50 (D n + k + 2 * β n) := by
  intro n k K _ A e g F hb hg hK good B F' χ E E' _ hE h_exp_le_hyp_114 inv inv' iso
  have d : k.factorial ∣ (D n + k + 2 * β n).factorial := Nat.factorial_dvd_factorial (le_add_right le_add_self)
  exact iso.matrix_prop_lem_60 F F' (le_add_left (Nat.mul_le_mul_left 2 hg)) ((h n K A e g F hb hg hK good).polynomial_rings_eq_lem_88
    (Nat.factorial_dvd_factorial (le_add_right le_self_add))) (hE.polynomial_rings_eq_lem_88 d) (h_exp_le_hyp_114.polynomial_rings_eq_lem_88 d) inv inv'

theorem computable_exists_lem_46 (hβ : Computable β) (b : IsComputableExistsPred172 β) : ∃ H, Computable₂ H ∧ CoreArithmeticNs1606 β H := by
  obtain ⟨D, hD, b⟩ := b
  exact ⟨fun n k => computableDef_50 (D n + k + 2 * β n), computable_eq_lem_842.comp (by fun_prop),
    core_arithmetic_eq_lem_14108 fun n K _ A e g F hb hg hK good => (b n K A e g F hb hg hK good).1⟩

namespace CoreArithmeticNs120

def IsCoreArithmeticEqPred2532 (b S k : ℕ) : ℕ := computableDef_50 (abelianHeightsDef_206 (S + 16 * b) + k + 2 * b)

theorem core_arithmetic_eq_lem_18584 (s : ∀ n, AbelianHeightsNs130 (β n) n (S n)) : CoreArithmeticNs1606 β fun n k => IsCoreArithmeticEqPred2532 (β n) (S n) k :=
  core_arithmetic_eq_lem_14108 (D := fun n => abelianHeightsDef_206 (S n + 16 * β n)) fun n K _ A e g F hb hg hK good =>
    ((s n).abelian_heights_exists_lem_86 le_rfl K A e g F hb hg hK good).1

end CoreArithmeticNs120

end CoreArithmeticNs2522
