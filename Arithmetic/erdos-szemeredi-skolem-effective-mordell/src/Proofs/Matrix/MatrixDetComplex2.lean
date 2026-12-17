import Proofs.General.AuxModule54
import Proofs.Matrix.MatrixComplexNorm
import Proofs.Matrix.MatrixDetComplex7

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953

variable {g M : ℕ}

def complexDef_536 (t : Option (auxDef_8359 g)) (x : Fin g → ℝ) : ℂ := t.elim 1 fun p => x p.1.1 * x p.1.2

noncomputable def matrixComplexOptionDef_13 (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (t : Option (auxDef_8359 g)) : ℂ :=
  auxDef_249 Ω a (complexDef_536 t)

noncomputable def matrixDetComplexDef_22 (Ω : Matrix (Fin g) (Fin g) ℂ) (A : Option (auxDef_8359 g) → V (Fin g)) : ℂ :=
  (of fun s t => matrixComplexOptionDef_13 Ω (A s) t).det

noncomputable def complexDef_561 (b : aux_sym_6119 (Fin g) M) : ℂ := ex (aux_sym_822 (aux_sym_283 b).1 ⬝ᵥ aux_sym_822 (aux_sym_283 b).2)

@[ext] structure AuxNs312 (g M : ℕ) where
  map : aux_sym_6119 (Fin g) M → aux_sym_6119 (Fin g) M
  phase : aux_sym_6119 (Fin g) M → ℂ
  surjective : Function.Surjective map
  aux_sym_757 : ∀ b, phase b ^ (4 * M ^ 2) = 1
  aux_sym_6206 : ∀ χ, AuxNs1392 χ → AuxNs1392 (map ∘ χ)

namespace AuxNs312

variable (s : AuxNs312 g M)

noncomputable def null (Ω : Matrix (Fin g) (Fin g) ℂ) (b : aux_sym_6119 (Fin g) M) : ℂ :=
  s.phase b * matrixComplexDef_138 M Ω (s.map b)

noncomputable def aux_sym_198 (Ω : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M) : ℂ :=
  ((∏ i, s.phase (f i)) * auxDef_8630 M Ω (s.map ∘ f)) ^ 4

def aux_sym_9908 (Ω W : Matrix (Fin g) (Fin g) ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ matrixComplexDef_138 M Ω = c • s.null W ∧
  (fun f => auxDef_8630 M Ω f ^ 4) = c ^ (4 * auxDef_4242 g) • s.aux_sym_198 W

def AuxNs90 : Prop := (∀ Ω, aux_sym_4990 Ω → ∃ W, aux_sym_4990 W ∧ s.aux_sym_9908 Ω W) ∧ ∀ W, aux_sym_4990 W → ∃ Ω, aux_sym_4990 Ω ∧ s.aux_sym_9908 Ω W

end AuxNs312

end AuxNs4304
