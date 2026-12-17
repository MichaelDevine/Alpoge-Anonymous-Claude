module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs32
open MvPolynomial

def mvpolyEvalDef_40 : Prop := ∀ (F σ : Type) [Field F] [CharZero F] [Fintype σ] (P : MvPolynomial σ F) (D : ℕ),
  P ≠ 0 → P.totalDegree ≤ D → ∃ n : σ → ℕ, (∀ i, n i ≤ D) ∧ eval (fun i => (n i : F)) P ≠ 0

def mvpolyOptionAevalDef_17 : Prop := ∀ (k K σ : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] (t : K)
  (z : σ → K) (P : MvPolynomial (Option σ) k) (D : ℕ), P ≠ 0 → P.totalDegree ≤ D →
    aeval (fun o : Option σ => o.elim t z) P = 0 →
      ∃ n : σ → ℕ, (∀ i, n i ≤ D) ∧ IsIntegral (Algebra.adjoin k (Set.range fun i => z i - (n i : K) * t)) t

def auxDef_5180 : Prop := mvpolyEvalDef_40 → mvpolyOptionAevalDef_17

variable (G : ℕ → ℕ)

def auxDef_11548 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
  (z : ι → E.K) (j : ι), E.AuxStruct302 g c → E.AuxStruct302 g z → ¬ AlgebraicIndependent (gen c) z →
    ∃ n : ι → ℕ, (∀ i, n i ≤ G g ∧ aux_sym_9536 (G g) E.y (z i - (n i : E.K) * z j)) ∧
      IsIntegral (Algebra.adjoin (gen c) (Set.range fun i : {i // i ≠ j} => z i - (n i : E.K) * z j)) (z j)

def auxDef_11037 : Prop :=
  ∀ G G', Lift G G' → AuxNs2804 G → AuxNs595 G → mvpolyOptionAevalDef_17 → auxDef_11548 G'

def AuxNs2459 : Prop := ∀ (F : ℕ → ℕ), Monotone F → (∀ b, b ≤ F b) → ∀ E : AuxNs1828,
  (∀ (b : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K) (j : ι), E.AuxStruct302 b c → E.AuxStruct302 b z →
    ¬ AlgebraicIndependent (gen c) z → ∃ n : ι → ℕ, (∀ i, n i ≤ F b ∧ aux_sym_9536 (F b) E.y (z i - (n i : E.K) * z j)) ∧
      IsIntegral (Algebra.adjoin (gen c) (Set.range fun i : {i // i ≠ j} => z i - (n i : E.K) * z j)) (z j)) →
  ∀ (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K), E.AuxStruct302 g c → E.AuxStruct302 g z →
    ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.AuxStruct302 (F^[Fintype.card ι] g) (fun k => ∑ i, ℓ k i * z i) ∧
      AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
      ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i)

def auxDef_10140 : Prop :=
  mvpolyEvalDef_40 → auxDef_5180 → auxDef_11037 → AuxNs2459 → auxDef_12386

end aux_sym_5167.V.aux_sym_7037.AuxNs32
