module
public import Proofs.Matrix.MatrixDetLinearMap12
public import Proofs.Matrix.MatrixDetSubmoduleMem2
public import Proofs.Measure.MeasureIntegralMatrix3

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs110

open MvPolynomial

def aux_sym_388 (s : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ s ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ s

variable {g M : ℕ}

def AuxNs2918 (s : ℕ) {ι D : Type} (H : Set D) (F : ι → D → ℂ) : Prop :=
  ∃ P : MvPolynomial ι ℤ, P ≠ 0 ∧ aux_sym_388 s P ∧ ∀ d ∈ H, aeval (fun i => F i d) P = 0

def AuxNs4882 (s M k : ℕ) (u : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop := ∀ f : Frame g M,
  AuxNs2918 s {d : ℂ × Matrix (Fin g) (Fin g) ℂ | AuxNs1421 d.2} fun (o : Option (Option (auxDef_8359 g))) d =>
    o.elim (d.1 ^ k * u d.2) fun i => d.1 * matrixComplexDef_138 M d.2 (f i)

def matrixComplexDef_8 (g M s : ℕ) : Prop := (∀ a : aux_sym_10374 g M, AuxNs4882 s M 1 fun τ => matrixComplexDef_138 M τ a) ∧
  (∀ f : Frame g M, AuxNs4882 s M (auxDef_4242 g) fun τ => auxDef_8630 M τ f) ∧
  (∀ E : Fin g → aux_sym_10374 g M, AuxNs4882 s M (g + 2) fun τ => matrixDetComplexDef_47 M τ E) ∧
  ∀ (f : Frame g M) (c : Fin (g + 2) → aux_sym_10374 g M),
    AuxNs2918 s {d : (ℂ × ℂ) × Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) | AuxNs1421 d.2.1}
      (Sum.elim (fun i d => d.1.1 * matrixComplexDef_138 M d.2.1 (f i)) fun j d => d.1.2 * aux_sym_3667 M d.2.1 d.2.2 (c j))

def auxDef_6994 (M₀ G : ℕ → ℕ) : Prop :=
  ∀ g, 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M → matrixComplexDef_8 g M (G (g + M))

def AuxNs5418 (g M C : ℕ) : Prop :=
  ∀ (d : ℕ) (F : aux_sym_765 g), F ∈ submoduleDef_18 g M d →
    (∀ (Γ : AuxStruct158 g M) (G : aux_sym_765 g), G ∈ submoduleDef_18 g M d → Γ.aux_decl_258 G = F →
      ∀ m, aux_sym_5547 m ≤ (C : ℤ) * (d + 1) → measureIntegralLinearMapDef M d m G = 0) → F = 0

def auxDef_6465 (level : ℕ → ℕ) (slope : ℕ → ℕ → ℕ) : Prop :=
  ∀ g, 0 < level g ∧ 4 ∣ level g ∧ ∀ M, 0 < M → level g ∣ M → AuxNs5418 g M (slope g M)

abbrev zmodDef_301 (g M : ℕ) : Type :=
  Equiv.Perm (aux_sym_10374 g M) × (aux_sym_10374 g M → ZMod (8 * M ^ 2)) × ZMod (8 * M ^ 2) × ZMod (8 * M ^ 2)

def auxDef_13695 (g : ℕ) : ℕ := g * (g + 1) / 2

def auxDef_13584 (g M : ℕ) : ℕ := (M ^ (2 * g)).factorial * (8 * M ^ 2) ^ (M ^ (2 * g)) * (8 * M ^ 2) ^ 2

def auxDef_5889 (g M r k C : ℕ) : ℕ := 2 * auxDef_13584 g M * (8 * M ^ 2) * (3 * C * k * r) ^ auxDef_13695 g

def auxDef_3127 (g M r k C : ℕ) : ℕ := r * k * (auxDef_5889 g M r k C - 1)

def auxDef_12927 (g M r k H E C : ℕ) : ℕ :=
  2 ^ (auxDef_13695 g * r) * (2 ^ auxDef_13695 g * H) ^ auxDef_3127 g M r k C *
    (C * (auxDef_3127 g M r k C + 1) + 1) ^ ((E + auxDef_13695 g) * auxDef_3127 g M r k C + auxDef_13695 g * r)

def aux_decl_846 (g M r k H E C : ℕ) : ℕ :=
  auxDef_5889 g M r k C ^ (r - 1) * auxDef_5889 g M r k C ^ (r - 1) * (auxDef_12927 g M r k H E C + 1)

def auxDef_2130 (g M k H E C δ : ℕ) : ℕ :=
  auxDef_3127 g M (auxDef_13695 g + 2) k C +
    aux_decl_846 g M (auxDef_13695 g + 2) k H E C * δ ^ auxDef_3127 g M (auxDef_13695 g + 2) k C

def auxDef_7509 (g : ℕ) : ℕ := g.factorial * 2 ^ ((auxDef_13695 g + g + 1) * (2 * g + 4))

def auxDef_9154 (g : ℕ) : ℕ := (auxDef_13695 g + 1) * (2 * g + 4)

def auxDef_1891 (g : ℕ) : ℕ := auxDef_13695 g + 1 + 2 * (g + 1)

def auxDef_6591 (g : ℕ) : ℕ := (auxDef_13695 g + 1).factorial * 2 ^ ((auxDef_13695 g + g + 1) * (2 * auxDef_1891 g + 2 * auxDef_13695 g + 4))

def auxDef_4773 (g : ℕ) : ℕ := (auxDef_13695 g + 1) * (2 * auxDef_1891 g + 2 * auxDef_13695 g + 4)

def auxDef_6511 (slope : ℕ → ℕ → ℕ) (g M : ℕ) : ℕ :=
  auxDef_2130 g M 1 (2 ^ g) 0 (max 1 (slope g M)) 1 +
    auxDef_2130 g M (auxDef_1891 g) (auxDef_6591 g) (auxDef_4773 g) (max 1 (slope g M)) (M ^ (2 * auxDef_13695 g)) +
    auxDef_2130 g M (g + 2) (auxDef_7509 g) (auxDef_9154 g) (max 1 (slope g M)) (M ^ g) +
    auxDef_2130 (g + 1) M 1 (2 ^ (g + 1)) 0 (max 1 (slope (g + 1) M)) 1

def auxDef_1856 (level : ℕ → ℕ) (g : ℕ) : ℕ := level g * level (g + 1)

def finsetSumDef_90 (slope : ℕ → ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ g ∈ Finset.range (t + 2), ∑ M ∈ Finset.range (t + 1), auxDef_6511 slope g M

end aux_sym_5167.aux_sym_6953.AuxNs110
