module
public import Proofs.MvPolynomial.MvpolyMatrixDet161

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs3151.AuxNs963

open MvPolynomial

def mvpolyDef_74 : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (s : AuxNs134 ρ) (n : ℕ)
    (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F) (b : Fin (r + 1)) (a : Fin s.N),
    (mvpolyAevalSumDef_2 s z y b a).IsHomogeneous s.m

def AuxNs4891 : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (g : MvPolynomial (Fin (r + 1)) F)
    (s : AuxNs134 ρ), s.mvpolyAevalDef_60 g → ∀ (L : Type) [Field L] [Algebra F L] (n : ℕ) (z : Fin (r + 1) → L)
    (y : Fin n → Fin (r + 1) → L) (b : Fin (r + 1)) (t : Fin n → L), (∀ j, AuxNs332 ρ z (y j)) → aeval z g ≠ 0 →
    z b ≠ 0 → matrixDetDef_6 z y ≠ 0 → (∀ a, aeval (Sum.elim z (∑ j, t j • y j)) (s.σ a b) = 0) → t = 0

def mvpolyDef_222 : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (g : MvPolynomial (Fin (r + 1)) F)
    (s : AuxNs134 ρ), s.mvpolyAevalDef_60 g → ∀ (n : ℕ) (b : Fin (r + 1)) (j : Fin n) (I : Fin (n + 1) → Fin (r + 1)),
    mvpolyDef_350 r j * rename Sum.inl g * auxDef_11781 n b * matrixDetDef_6 (auxDef_11781 n) auxDef_6763 I ∈
      (mvpolyIdealDef_35 s n b).radical

def auxDef_13323 : Prop := AuxNs4891 → mvpolyDef_222

def auxDef_4572 : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (g : MvPolynomial (Fin (r + 1)) F)
    (s : AuxNs134 ρ) (n : ℕ), 0 < n →
    (∀ (b : Fin (r + 1)) (j : Fin n) (I : Fin (n + 1) → Fin (r + 1)),
      mvpolyDef_350 r j * rename Sum.inl g * auxDef_11781 n b * matrixDetDef_6 (auxDef_11781 n) auxDef_6763 I ∈
        (mvpolyIdealDef_35 s n b).radical) →
    ∃ N₀ : ℕ, ∀ (b : Fin (r + 1)) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F), (∀ j, AuxNs332 ρ z (y j)) →
      eval z g ≠ 0 → z b ≠ 0 → matrixDetDef_6 z y ≠ 0 → ∀ q : MvPolynomial (Fin n) F, q.IsHomogeneous N₀ →
        q ∈ Ideal.span (Set.range (mvpolyAevalSumDef_2 s z y b))

def AuxNs5774 : Prop := mvpolyIdealDef_14 → auxDef_4572

def mvpolyMatrixSumDef_8 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F)
    (s : AuxNs134 ρ) (n : ℕ) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F) (G : Matrix (Fin n) (Fin n) F)
    (c : Fin n → F) (b : Fin (r + 1)), (∀ j, AuxNs332 ρ z (y j)) →
    (∀ a, mvpolyAevalSumDef_2 s z (fun j => ∑ k, G j k • y k + c j • z) b a = subst G.transpose (mvpolyAevalSumDef_2 s z y b a)) ∧
      ∀ p, aux_sym_4174 z (fun j => ∑ k, G j k • y k + c j • z) p = subst G.transpose (aux_sym_4174 z y p)

end aux_sym_5167.AuxNs3151.AuxNs963
