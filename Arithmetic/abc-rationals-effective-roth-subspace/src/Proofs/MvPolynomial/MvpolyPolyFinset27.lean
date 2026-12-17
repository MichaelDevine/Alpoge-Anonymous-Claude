import Proofs.NumberField.NumberFieldMvpolyPoly117
import Proofs.General.AuxLemmas1329

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.aux_sym_2892
open aux_sym_5167 MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_9190.AuxNs896
open Fintype (card)

def aux_sym_174 {ι K : Type} [CommRing K] [Fintype ι] {s : ℕ} (x : ι → K) (t : Fin s → K) :
    ι ⊕ Option (Fin s) → MvPolynomial ι K :=
  Sum.elim X fun o => o.elim (∑ l, C (x l) * X l) fun i => C (t i)

def aux_sym_7399 {ι K : Type} [CommRing K] [Fintype ι] {s : ℕ} (μ : ι → ℕ) (x : ι → K)
    (t : Fin s → K) :
    ι ⊕ Option (Fin s) → K :=
  Sum.elim (fun l => (μ l : K)) fun o => o.elim (∑ l, (μ l : K) * x l) t

variable (a : ℕ) (G : ℕ → ℕ)

def AuxNs2558 : Prop := ∀ (g s : ℕ) (F K γ ι : Type) [Field F] [CharZero F] [Field K]
    [Algebra F K] [Fintype γ]
  [Fintype ι] (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K), card ι ≤ a →
  (∀ i, aux_sym_388 g (ρ i)) → mvpolyFinsetAevalDef_14 (Finset.univ.map e)
      (fun i => AuxNs3157.AuxNs47.subst c (ρ i)) x →
    ∃ P : MvPolynomial (γ ⊕ (ι ⊕ Option (Fin s))) ℤ, aux_sym_388 (G g) P ∧ AuxNs3157.AuxNs47.subst
        c P ≠ 0 ∧
      aeval (aux_sym_174 x (x ∘ e)) (AuxNs3157.AuxNs47.subst c P) = 0

def AuxNs1053 : Prop := ∀ (s : ℕ) (F K ι : Type) [Field F] [CharZero F] [Field K]
    [Algebra F K] [Fintype ι]
  (W : MvPolynomial (ι ⊕ Option (Fin s)) F) (x : ι → K) (t : Fin s → K), W ≠ 0 →
      AlgebraicIndependent F t →
  aeval (aux_sym_174 x t) W = 0 → ∃ (V : MvPolynomial (ι ⊕ Option (Fin s)) F) (μ : ι → ℕ), V ∣ W ∧
    (∃ α, V.coeff α = 1) ∧ (∀ l, μ l ≤ W.totalDegree) ∧ aeval (aux_sym_7399 μ x t) V = 0 ∧
    aeval (aux_sym_7399 μ x t) (pderiv (.inr none) V) ≠ 0 ∧
    ∀ l, x l * aeval (aux_sym_7399 μ x t) (pderiv (.inr none) V) =
        -aeval (aux_sym_7399 μ x t) (pderiv (.inl l) V)

def AuxNs4881 : Prop := ∀ (s : ℕ) (F K : Type) [Field F] [Field K] [Algebra F K]
  (W : MvPolynomial (Option (Fin s)) F) (ϑ : K) (t : Fin s → K), W ≠ 0 → AlgebraicIndependent F t →
  aeval (fun o : Option (Fin s) => o.elim ϑ t) W = 0 → ∃ V :
    MvPolynomial (Option (Fin s)) F, V ∣ W ∧ (∃ α, V.coeff α = 1) ∧
        aeval (fun o : Option (Fin s) => o.elim ϑ t) V = 0 ∧ 0 < V.degreeOf none ∧
    ∀ b : Polynomial (MvPolynomial (Fin s) F), b.natDegree < V.degreeOf none →
      b.eval₂ (aeval t).toRingHom ϑ = 0 → b = 0

def auxDef_8073 : Prop := ∀ a G, AuxNs6762 a G → AuxNs5243 a G → AuxNs2558 a G^[2]

end aux_sym_4781.aux_sym_9190.aux_sym_2892
