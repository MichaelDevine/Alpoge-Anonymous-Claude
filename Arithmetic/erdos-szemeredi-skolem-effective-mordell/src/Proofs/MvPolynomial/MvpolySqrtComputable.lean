module
public import Proofs.MvPolynomial.MvpolyPolyPrime3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open MvPolynomial

def sqrtDef_29 (n d : ℕ) (κ : ℝ) : Prop := auxDef_6390 n d κ ∨ (n = 2 ∧ Real.sqrt (2 * d) ≤ κ)

def mvpolyDef_354 (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, AuxNs477 d F → mvpolyLogDef n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def mvpolyDef_10 (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, AuxNs477 d F → mvpolyPrimeLogDef_4 n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def mvpolyDef_83 (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, AuxNs477 d F → mvpolyPrimeLogDef_7 n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def computableDef_59 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ mvpolyDef_354 sqrtDef_29 fun n d t => C (n, d, t)

def computableDef_28 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ mvpolyDef_10 sqrtDef_29 fun n d t => C (n, d, t)

def computableDef_70 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ mvpolyDef_83 sqrtDef_29 fun n d t => C (n, d, t)

def mvpolyDef_351 (N C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d t : ℕ, 3 ≤ d → ∀ F : MvPolynomial (Fin 2) ℤ, AuxNs477 d F →
    mvpolyLogDef (N d t) d 2 (1 / (2 * ((t : ℝ) + 1))) (C d t) F

def mvpolyDef_70 (N C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d t : ℕ, 3 ≤ d → ∀ F : MvPolynomial (Fin 2) ℤ, AuxNs477 d F →
    mvpolyPrimeLogDef_4 (N d t) d 2 (1 / (2 * ((t : ℝ) + 1))) (C d t) F

theorem aux_iff_lem_689 (C : ℕ → ℕ → ℕ → ℕ) : mvpolyDef_86 C ↔ mvpolyDef_354 sqrtDef_21 C := Iff.rfl

theorem aux_iff_lem_747 (C : ℕ → ℕ → ℕ → ℕ) : mvpolyDef_65 C ↔ mvpolyDef_10 sqrtDef_21 C := Iff.rfl

theorem aux_iff_lem_1834 (C : ℕ → ℕ → ℕ → ℕ) : mvpolyDef_38 C ↔ mvpolyDef_83 sqrtDef_21 C := Iff.rfl

theorem aux_le_lem_270 :
    sqrtDef_29 40 3 (5 / 2) ∧ 2 * (1 / ((7 : ℕ) + 1 : ℝ)) ≤ (3 : ℕ) - (5 / 2 : ℝ) :=
  ⟨Or.inl ⟨by norm_num, by norm_num⟩, by norm_num⟩

end aux_sym_5167.AuxNs191
