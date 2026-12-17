import Proofs.General.AuxModule54

namespace AuxNs4304

open Matrix Complex aux_sym_5167.aux_sym_6953 MvPolynomial

def AuxNs1399 {D ι : Type} (H : Set D) (x : D → ι → ℂ) (f : D → ℂ) : Prop :=
  ∃ q : Polynomial (MvPolynomial ι ℚ), q.Monic ∧ ∀ d ∈ H, q.eval₂ (aeval (x d)).toRingHom (f d) = 0

variable {g : ℕ}

abbrev matrixComplexDef_67 (g : ℕ) : Type := Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ)

abbrev auxDef_1138 (g M : ℕ) : Type := aux_sym_10374 g M ⊕ aux_sym_10374 g M

abbrev auxDef_6132 (g : ℕ) : Type := (Bool ⊕ Fin g) ⊕ auxDef_8359 g

noncomputable def complexDef_294 (M : ℕ) (P : matrixComplexDef_67 g) : auxDef_1138 g M → ℂ :=
  Sum.elim (matrixComplexDef_138 M P.1) (aux_sym_3667 M P.1 P.2)

noncomputable def complexDerivDef_40 (M : ℕ) (P : matrixComplexDef_67 g) (r : auxDef_1138 g M) : auxDef_6132 g → ℂ
  | .inl (.inl e) => if e = r.isRight then complexDef_294 M P r else 0
  | .inl (.inr j) => deriv (fun t : ℂ => complexDef_294 M (P.1, P.2 + Pi.single j t) r) 0 / (2 * Real.pi * I)
  | .inr p => deriv (fun t : ℂ => complexDef_294 M (P.1 + t • matrixComplexDef_129 p, P.2) r) 0 / (2 * Real.pi * I)

noncomputable def detComplexDef_7 (M : ℕ) (f : auxDef_6132 g → auxDef_1138 g M) (P : matrixComplexDef_67 g) : ℂ :=
  (of fun s => complexDerivDef_40 M P (f s)).det

noncomputable def detComplexOptionDef (M : ℕ) (f : Option (Fin g) → aux_sym_10374 g M) (P : matrixComplexDef_67 g) : ℂ :=
  (of fun s t : Option (Fin g) => complexDerivDef_40 M P (.inr (f s)) (.inl (t.elim (.inl true) .inr))).det

def complexDef_309 (M k m : ℕ) (F : matrixComplexDef_67 g → ℂ) : Prop :=
  AuxNs1399 {d : matrixComplexDef_67 g × ℂˣ × ℂˣ | AuxNs1421 d.1.1}
    (fun d r => (if r.isRight then d.2.2 else d.2.1 : ℂˣ) * complexDef_294 M d.1 r) fun d => d.2.1 ^ k * d.2.2 ^ m * F d.1

def matrixComplexFinsetDef_3 (g M : ℕ) : Prop :=
  (∀ f : auxDef_6132 g → auxDef_1138 g M, complexDef_309 M
    ((Finset.univ.filter fun i => ¬ (f i).isRight).card + 2 * (g + 2)) (Finset.univ.filter fun i => (f i).isRight).card
      (detComplexDef_7 M f)) ∧
    (∀ f, complexDef_309 M 2 (g + 1) (detComplexOptionDef (g := g) M f)) ∧
    ∀ f : Frame g M, AuxNs1399 {d : Matrix (Fin g) (Fin g) ℂ × ℂˣ | AuxNs1421 d.1}
      (fun d b => d.2 * matrixComplexDef_138 M d.1 b) fun d => d.2 ^ auxDef_4242 g * auxDef_8630 M d.1 f

def auxDef_6847 : Prop := ∀ g : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ M : ℕ, 0 < M → N ∣ M → matrixComplexFinsetDef_3 g M

end AuxNs4304
