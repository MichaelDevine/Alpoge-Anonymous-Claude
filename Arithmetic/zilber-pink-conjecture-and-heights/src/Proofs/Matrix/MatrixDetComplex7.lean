import Proofs.Matrix.MatrixDetTrace13

namespace AuxNs4304

open AuxNs2092.K Matrix

def aux_sym_2368 (g : ℕ) : ℕ := 4 * 4 ^ g

def auxDef_8194 (g : ℕ) : ℕ := (g + 3) * aux_sym_2368 g + 1

abbrev optionDef_55 (g N M : ℕ) : Type :=
  aux_sym_6119 (Fin g) M ⊕ aux_sym_6119 (Fin g) M ⊕ (Option (Fin g) → aux_sym_6119 (Fin g) N) × aux_sym_6119 (Fin g) M

variable {g : ℕ}

noncomputable def AuxNs4456.auxDef_10582 (γ : AuxNs4456 (Fin g)) (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (j : Option (Fin g)) : ℂ :=
  γ.phase a * aux_sym_3864 Ω (γ.map a) j

noncomputable def aux_sym_104 (N M : ℕ) (a : V (Fin g)) (χ : aux_sym_6119 (Fin g) 2 → aux_sym_6119 (Fin g) M)
    (ρ : V (Fin g) → Option (Fin g) → ℂ) : optionDef_55 g N M → ℂ
  | .inl b => ρ (aux_sym_283 b) none ^ auxDef_8194 g
  | .inr (.inl b) => (∏ c, ρ (aux_sym_283 (χ c)) none) ^ 4 * ρ (aux_sym_283 b) none ^ ((g + 2) * aux_sym_2368 g + 1)
  | .inr (.inr (I, b)) =>
    (M ^ g * (of fun i j => ex (sym (aux_sym_283 (I i)) a) * ρ (a + aux_sym_283 (I i)) j).det) ^ aux_sym_2368 g * ρ (aux_sym_283 b) none

def AuxNs1392 {M : ℕ} (χ : aux_sym_6119 (Fin g) 2 → aux_sym_6119 (Fin g) M) : Prop :=
  ∀ q : V (Fin g), AuxNs56 4 q 0 → ∃ c, AuxNs56 2 (aux_sym_283 (χ c)) q

def aux_decl_630 (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M)) ^ (2 * M ^ (2 * g))

def auxDef_14034 (g : ℕ) : ℕ := auxDef_8194 g * ((g + 1).factorial + 10 * (g + 2) ^ 3)

def aux_sym_4085 (g M R : ℕ) : ℕ := ((g + 1).factorial * (M * (10 * R) ^ (g + 1)) ^ (g + 1)) ^ auxDef_8194 g

def auxDef_3319 (g M R : ℕ) : ℕ := aux_decl_630 g M + auxDef_14034 g + 2 ^ auxDef_8194 g * aux_sym_4085 g M R +
  M ^ 2 * (2 * g + 2) * R + M ^ (2 * g * (g + 2)) + (g + 1) ^ 2

end AuxNs4304
