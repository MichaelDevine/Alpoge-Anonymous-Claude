import Proofs.LaurentSeries.LaurentRingHomAlgHom
import Proofs.General.AuxDefs43
import Proofs.IntermediateField.IntermediateFieldDerivationAlgHomDefs

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_7037
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968
open Cone

variable {g : ℕ}

def AuxStruct209.aux_sym_313 {R : Type} [CommRing R] {N : ℕ} (C : AuxStruct209 R g) (co : Fin N → ℕ × ℤ) (p : Fin N) : R :=
  C.c (co p).1 (co p).2

def AuxStruct209.AuxNs2025 {R : Type} [CommRing R] (C : AuxStruct209 R g) (S : Finset ℕ) : Prop :=
  C.AuxNs91 ∧ C.AuxNs124 ∧ C.AuxNs285 ∧ C.aux_sym_7455 = S

structure AuxNs566 (g : ℕ) (S₀ : Finset ℕ) (Q : System) (co : Fin Q.N → ℕ × ℤ) (cell : Fin Q.r → Finset ℕ) : Prop where
  box : Set.range co = aux_sym_8337 g ∧ (∀ p, Q.wt p = (co p).2) ∧ ∀ p, p ∈ Q.aux_sym_8326 ↔ co p ∈ finsetDef_352 g
  aux_sym_9480 : Q.W = small g ∧ Q.E = small g * (1 + ∑ i ∈ S₀, i)
  cells : cell Q.base = S₀ ∧ Function.Injective cell ∧ Set.range cell = {S | auxDef_2399 g S}
  point : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L),
    (∀ i, aeval x (Q.eqn i) = 0) ↔ ∃ C : AuxStruct209 L g, C.AuxNs2025 S₀ ∧ C.aux_sym_313 co = x
  aux_sym_4531 : ∀ (L : Type) [Field L] [CharZero L] (C : AuxStruct209 L g), C.AuxNs2025 S₀ → ∀ z,
    z ∈ Q.aux_sym_4531 (C.aux_sym_313 co) ↔ ∃ b D, C.AuxNs6072 (cell z.1) b D ∧ D.aux_sym_313 co = z.2
  aux_sym_2534 : ∀ (L : Type) [Field L] [CharZero L] (C : AuxStruct209 L g) S b, C.AuxNs2025 S₀ → Q.AuxNs6072 (C.aux_sym_313 co) S b →
    ∀ v : Fin Q.N ⊕ Fin Q.A → L,
      (∀ i, ∑ l, v l * aeval (Sum.elim (C.aux_sym_313 co) b) (pderiv (Sum.inr l) (Q.aux_sym_3958 S i)) = 0) → v = 0
  discr : ∀ (R : Type) [CommRing R] (D : AuxStruct209 R g) S, IsUnit (small g : R) → D.AuxNs91 → D.AuxNs285 → D.aux_sym_7455 = cell S →
    D.AuxNs1743 fun l => aeval (D.aux_sym_313 co) (Q.δ S l)

def auxDef_175 : Prop := ∀ G G', AuxNs156 1 G G' → ∀ (g : ℕ) (S₀ : Finset ℕ), 0 < g → auxDef_2399 g S₀ →
  ∃ Q co cell, AuxNs566 g S₀ Q co cell ∧ Q.AuxNs32 (G' g)

def auxDef_10378 (P : System → Prop) : Prop := ∀ g S₀ Q co cell, 0 < g → AuxNs566 g S₀ Q co cell → P Q

def AuxNs1591 (Q : System) {R : Type} [CommRing R] (x : Fin Q.N → R) {len : ℕ} (w : Fin 5 → Fin len → R) (m : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (ρ : R →+* L), Q.aux_decl_954 (ρ ∘ x) ∧ (∀ i, ∃ l, ρ (w i l) ≠ 0) ∧
    ∀ O : ValuationSubring L, (∀ l, ∃ l', O.valuation (ρ (w 3 l)) ≤ O.valuation (ρ (w 2 l'))) ∧ (Q.AuxNs55 (ρ ∘ x) →
      (∀ a, Q.AuxNs1162 (ρ ∘ x) O a ↔ ∀ l', ∃ l, O.valuation (a ^ m * ρ (w 1 l')) ≤ O.valuation (ρ (w 0 l))) ∧
      (Q.aux_sym_8606 (ρ ∘ x) O ↔ ∃ l', ∀ l, O.valuation (ρ (w 2 l)) ≤ O.valuation (ρ (w 3 l'))))

def algHomSubalgebraDef_2 : Prop := ∀ (Q : System) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (c : ℕ)
  (x : Fin Q.N → K), Q.AuxNs263 → Q.aux_decl_954 x → Q.AuxNs55 (algebraMap K L ∘ x) → (Q.aux_sym_4531 (algebraMap K L ∘ x)).encard ≤ c →
    ∃ (R : Subalgebra ℚ K) (x' : Fin Q.N → R) (len : ℕ) (w : Fin 5 → Fin len → R), R.FG ∧ (∀ p, (x' p : K) = x p) ∧
      AuxNs1591 Q x' w (Q.aux_sym_217 c) ∧ insert 0 (Set.range fun l => (w 4 l : K)) = insert 0 (Set.range (Q.pow x))

def aux_sym_257 {R X : Type} [CommRing R] {len : ℕ} (ρ : X → R →+* ℂ) (w : Fin len → R) (x : X) : ℝ :=
  Real.log (AuxNs5459.aux_sym_1914 fun l => ρ x (w l))

def ringHomComplexDef_32 : Prop := ∀ g S₀ Q co cell, 0 < g → AuxNs566 g S₀ Q co cell → ∀ (R : Type) [CommRing R] [Algebra ℚ R]
  [Algebra.FiniteType ℚ R] (C : AuxStruct209 R g) (len m n : ℕ) (w : Fin 5 → Fin len → R) (X : Type) [TopologicalSpace X]
  (U : aux_sym_2191 X n) (ρ : X → R →+* ℂ), C.AuxNs2025 S₀ → 0 < m → AuxNs1591 Q (C.aux_sym_313 co) w m → U.mvpolyEvalDef_9 →
  (∀ a, U.AuxNs3221 fun x => ρ x a) → auxDef_475 U (fun x => C.map (ρ x))
    ((m : ℝ)⁻¹ • (aux_sym_257 ρ (w 0) - aux_sym_257 ρ (w 1))) (aux_sym_257 ρ (w 2) - aux_sym_257 ρ (w 3))

def AuxStruct209.aux_sym_127 (C : AuxStruct209 ℂ g) : ℝ := ∑ p ∈ aux_sym_8337 g with 0 < p.2, ‖C.c p.1 p.2‖ ^ (2 * (small g / p.2.toNat))

def complexLogFinsetDef : Prop := ∀ (g n : ℕ) (S₀ : Finset ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (C : X → AuxStruct209 ℂ g)
  (ψ : X → ℝ), 0 < g → U.auxDef_10289 → U.AuxNs627 ψ → (∀ j w, U.AuxNs3221 fun x => (C x).c j w) →
  (∀ x ∈ U.Ω, (C x).AuxNs2025 S₀ ∧ IsIntegrallyClosed (C x).ring) →
  (∀ σ, U.auxDef_9398 σ → ∃ N e C', AuxNs6188 (C ∘ σ) N e C' ∧ complexEventuallyNhdsDef_13 σ ψ (-e / N)) →
    (∀ ε > (0 : ℝ), U.aux_sym_7037 ((small g * (1 + ∑ i ∈ S₀, i) : ℕ) • ψ - (fun x => Real.log (C x).aux_sym_127) + ε • U.α)) ∧
    (n = 1 → U.Le ψ 0 → U.Le 0 ψ → ∃ D, ∀ x ∈ U.Ω, C x = D)

def auxDef_10736 : Prop := ∀ (g r : ℕ) (ε B : ℝ), 0 < g →
  (∀ S₀, auxDef_2399 g S₀ → ∃ Q co cell, AuxNs566 g S₀ Q co cell ∧ Q.finrankDef_64 r ε B) →
    PointHeightAt2 g r ε (B + r * (2 ^ (4 * g + 4) ^ 2 + 2 * small g))

def auxDef_12809 : Prop := ∀ s g : ℕ, 0 < g → g ≤ s → PointHeightAt2 g s (1 / (s + 1)) (ack 19 (s + 5))

end aux_sym_5167.aux_sym_7962.AuxNs3968
