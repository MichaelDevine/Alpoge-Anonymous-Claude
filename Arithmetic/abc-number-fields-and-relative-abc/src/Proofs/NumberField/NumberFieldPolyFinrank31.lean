import Proofs.NumberField.NumberFieldFinrankLog45

section

noncomputable section
namespace aux_sym_5167.AuxNs3378
open NumberField IsDedekindDomain Module Polynomial aux_sym_4157

section
variable {F : Type} [Field F] [NumberField F]

def coeffSumDef_11 (f : F[X]) : ℝ := ∑ i ∈ f.support, ht (f.coeff i)

variable (F) in
def finrankLogDef_2 : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

end

def AuxNs5459 (N m : ℕ) : Prop := N = 2 ∧ 5 ≤ m ∨ N = 3 ∧ 4 ≤ m ∨ 4 ≤ N ∧ 3 ≤ m

def auxDef_9895 (m d : ℕ) (C : ℝ) : Prop := ∀ N, AuxNs5459 N m →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ f : F[X], Squarefree f →
      f.natDegree = m →
    ∀ x y : F, y ^ N = f.eval x → ht x ≤ 17 * finrankLogDef_2 F + 200 * m ^ 2 * (coeffSumDef_11 f + 1) + C

def aux_sym_311 : Prop := ∀ m d, ∃ C, auxDef_9895 m d C

end aux_sym_5167.AuxNs3378
