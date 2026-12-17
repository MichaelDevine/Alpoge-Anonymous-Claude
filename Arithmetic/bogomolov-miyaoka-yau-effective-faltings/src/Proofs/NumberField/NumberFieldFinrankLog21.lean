import Proofs.WittVector.WittNumberFieldMatrix3
import Proofs.Prime.CoprimeLogCard

namespace aux_sym_5167.aux_sym_10058.AuxNs21
open E

def auxDef_5922 (n : ℕ) : ℕ := 12000 * n * (E.AuxNs6720.auxDef_154 n * 530) ^ 2
def auxDef_10138 (n m : ℕ) : ℕ := (200 * m ^ 3) ^ auxDef_5922 n
def auxDef_3501 (n a k : ℕ) : ℕ := auxDef_10138 n (2 * k * aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * k ^ 4))
def auxDef_427 (n : ℕ) (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ :=
  (F (5 * a ^ 2) (aux_sym_6479.auxDef_11267 a a n k) + 1) * aux_sym_6479.auxDef_11267 a a n k
theorem aux_injective_lem_231 : Function.Injective auxDef_5922 :=
  (strictMono_nat_of_lt_succ fun n => by
    have h : E.AuxNs6720.auxDef_154 n * 530 ≤ E.AuxNs6720.auxDef_154 (n + 1) * 530 := by
      unfold E.AuxNs6720.auxDef_154 aux_sym_5687
      omega
    exact Nat.mul_lt_mul_of_lt_of_le (by omega) (Nat.pow_le_pow_left h 2)
      (pow_pos (by unfold E.AuxNs6720.auxDef_154; omega) 2)).injective

end aux_sym_5167.aux_sym_10058.AuxNs21

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs21
open NumberField Module

def aux_sym_217 (E C : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  max (C * (1 + Real.log (finrank ℚ F)) ^ E) (numberFieldFinrankLogDef_47 (Function.invFun auxDef_5922 E) F)

theorem finrank_log_iff_of_number_field_lem {n C : ℕ} {F : Type} [Field F] [NumberField F] {J : ℝ} : aux_sym_217 (auxDef_5922 n) C F ≤ J ↔
    C * (1 + Real.log (finrank ℚ F)) ^ auxDef_5922 n ≤ J ∧ numberFieldFinrankLogDef_47 n F ≤ J := by
  rw [aux_sym_217, Function.leftInverse_invFun aux_injective_lem_231 n, max_le_iff]

def cardDef_107 (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : AuxNs4834) (J : ℝ), T.AuxNs406 → auxDef_2936 T → (∀ l, T.τ l ≤ 1) → T.n = n →
    Fintype.card T.ι ≤ a → aux_sym_217 E (B T.k) F ≤ J → wittRingHomPrimeDef_2 F T (B T.k) J

end aux_sym_5167.aux_sym_10058.AuxNs21
