import Proofs.PolynomialRings.GenusCombinatoricsGraphEq
import Proofs.LinearRecurrence.LinearRecurrenceNs140CoreArithmeticNs72

noncomputable section

open Set Filter Topology Metric IsLocalRing
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.ArtinGaloisNs2220
open Cone

structure CoreArithmeticNs3974 : Type 1 where
  K : Type
  [field : Field K]
  [char : CharZero K]
  ι : K →+* Germ (𝓝[≠] (0 : ℂ)) ℂ
  range : ∀ f : ℂ → ℂ, (∃ a, ι a = f) ↔ MeromorphicAt f 0
  O : ValuationSubring K
  mem : ∀ a, a ∈ O ↔ ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ ι a = f
  s : Kˣ
  coord : ι s = (id : ℂ → ℂ)
  ev : O →+* ℂ
  value : ∀ (a : O) (f : ℂ → ℂ), AnalyticAt ℂ f 0 → ι a = f → ev a = f 0

attribute [instance] CoreArithmeticNs3974.field CoreArithmeticNs3974.char

def CoreArithmeticNs3974.CoreArithmeticNs3258 (G : CoreArithmeticNs3974) {R : Type} [CommRing R] (ρ : ℂ → R →+* ℂ) (N : ℕ) (ρ' : R →+* G.K) : Prop :=
  ∀ a, G.ι (ρ' a) = (fun s => ρ (s ^ N) a : ℂ → ℂ)

def CoreArithmeticNs3974.WittSubspaceNs156 (G : CoreArithmeticNs3974) (N : ℕ) (τ : G.K → G.K) : Prop :=
  ∀ a (f : ℂ → ℂ), G.ι a = f → G.ι (τ a) = (fun s => f (s ^ N) : ℂ → ℂ)

def IsValExistsPred64 {K ι : Type} [Field K] (O : ValuationSubring K) (s : Kˣ) (a : ι → K) (n : ℤ) : Prop :=
  (∀ l, O.valuation (a l) ≤ O.valuation (s ^ n : Kˣ)) ∧ ∃ l, O.valuation (a l) = O.valuation (s ^ n : Kˣ)

def CoreArithmeticNs1794 {K : Type} [Field K] (O : ValuationSubring K) (ev : O →+* ℂ) : Prop :=
  IsDiscreteValuationRing O ∧ (∀ c : ℚ, (c : K) ∈ O) ∧ Function.Surjective ev ∧ RingHom.ker ev = maximalIdeal O

def IsSchemesCurvesExistsPred150 : Prop := Nonempty CoreArithmeticNs3974

def IsConvexMeasureEqPred240 : Prop := ∀ G : CoreArithmeticNs3974, CoreArithmeticNs1794 G.O G.ev ∧ G.O.valuation G.s < 1 ∧
  (∀ a ≠ (0 : G.K), ∃ n : ℤ, G.O.valuation a = G.O.valuation (G.s ^ n : G.Kˣ)) ∧
  (∀ N > 0, ∃ τ : G.K →+* G.K, G.WittSubspaceNs156 N τ ∧ ∀ a, G.O.valuation (τ a) = G.O.valuation a ^ N) ∧
  ∀ (R : Type) [CommRing R] (ρ : ℂ → R →+* ℂ), (∀ a, MeromorphicAt (fun s => ρ s a) 0) → ∃ ρ', G.CoreArithmeticNs3258 ρ 1 ρ'

def IsCoreArithmeticExistsPred136 : Prop := ∀ (G : CoreArithmeticNs3974) (R X : Type) [CommRing R] (ρ : X → R →+* ℂ) (σ : ℂ → X) (N len : ℕ) ρ'
  (w : Fin len → R), 0 < N → G.CoreArithmeticNs3258 (ρ ∘ σ) N ρ' → (∃ l, ρ' (w l) ≠ 0) →
    ∃ n, IsValExistsPred64 G.O G.s (ρ' ∘ w) n ∧ IsLogNormAbsEventuallyPred σ (mvpolyPolyIdealDef ρ w) (n / N)

def IsCoreArithmeticExistsPred518 : Prop := ∀ (G : CoreArithmeticNs3974) (L : Type) [Field L] [Algebra G.K L], FiniteDimensional G.K L →
  ∃ N > 0, ∃ τ : L →+* G.K, G.WittSubspaceNs156 N (τ ∘ algebraMap G.K L)

def CoreArithmeticNs3958 : Prop := ∀ (G : CoreArithmeticNs3974) (S : Subalgebra ℚ G.K), S.FG → ∃ r > (0 : ℝ), ∃ e : ℂ → S →+* ℂ, ∀ a,
  DifferentiableOn ℂ (fun s => e s a) (ball 0 r \ {0}) ∧ G.ι a = (fun s => e s a : ℂ → ℂ) ∧
    ∀ h : a.1 ∈ G.O, DifferentiableOn ℂ (Function.update (fun s => e s a) 0 (G.ev ⟨a, h⟩)) (ball 0 r)

def InjStruct42 : Prop := ∀ (K : Type) [Field K] (g : ℕ) (C D : CoreArithmeticNs2430 K g) (μ : Kˣ) Φ, 0 < g → C.MatrixLinearNs62 D μ Φ →
  D.f (2 * g) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 → ∃ T : Finset K, ∀ (S : Type) [CommRing S] (ρ : S →+* K)
    (C₀ D₀ : CoreArithmeticNs2430 S g) (μ₀ : Sˣ), Function.Injective ρ → ↑T ⊆ range ρ → IsUnit (small g : S) → C₀.CoreArithmeticModelNs → D₀.CoreArithmeticModelNs →
      C₀.map ρ = C → D₀.map ρ = D → ρ μ₀ = μ → ∃ Φ₀, C₀.MatrixLinearNs62 D₀ μ₀ Φ₀

def IsCoreArithmeticExistsPred156 : Prop := ∀ (G : CoreArithmeticNs3974) (g N : ℕ) (e : ℤ) (R : Type) [CommRing R] [Algebra ℚ R] [Algebra.FiniteType ℚ R]
  (C : CoreArithmeticNs2430 R g) (ρ : ℂ → R →+* ℂ) ρ' (D : CoreArithmeticNs2430 G.O g) Φ, 0 < g → 0 < N → C.CoreArithmeticModelNs → G.CoreArithmeticNs3258 ρ N ρ' → D.CoreArithmeticModelNs → D.PolynomialRingsNs74 →
  (C.map ρ').MatrixLinearNs62 (D.map G.O.subtype) (G.s ^ e) Φ → ∃ C', IsModel (fun s => C.map (ρ s)) N e C' ∧ C' 0 = D.map G.ev

def IsCoreArithmeticExistsPred220 : Prop := ∀ g > 0, (∀ (R R' ι : Type) [CommRing R] [CommRing R'] (ρ : R →+* R') (C : CoreArithmeticNs2430 R g)
    (C' : ι → CoreArithmeticNs2430 R g), IsUnit (small g : R) → C.CoreArithmeticModelNs → C.IsPolynomialRingsExistsPred114 C' → (C.map ρ).IsPolynomialRingsExistsPred114 fun a => (C' a).map ρ) ∧
  ∀ (G : CoreArithmeticNs3974) (C : CoreArithmeticNs2430 G.K g), C.CoreArithmeticModelNs → ∃ N > 0, ∃ (τ : G.K →+* G.K) (r : ℕ) (C' : Fin r → CoreArithmeticNs2430 G.K g),
    G.WittSubspaceNs156 N τ ∧ (C.map τ).IsPolynomialRingsExistsPred114 C'

def IsCoreArithmeticPropPred30 (P : ∀ {g r : ℕ} {K : Type} [Field K] (Q : System), (Fin Q.N → ℕ × ℤ) → CoreArithmeticNs2430 K g → (Fin r → CoreArithmeticNs2430 K g) →
    Prop) : Prop := ∀ g S₀ Q co cell, 0 < g → ArtinGaloisNs138 g S₀ Q co cell → ∀ (K : Type) [Field K] [CharZero K] (r : ℕ)
  (C : CoreArithmeticNs2430 K g) (C' : Fin r → CoreArithmeticNs2430 K g), C.IsForm S₀ → Q.IsWittSubspacePropPred52 (C.combinatorics_graph_eq_of_finrank_lem co) → C.IsPolynomialRingsExistsPred114 C' → P Q co C C'

def WittSubspaceWeightsNs4 : Prop := IsCoreArithmeticPropPred30 fun {g r _} _ Q co C C' => Q.CombinatoricsGraphNs2 (C.combinatorics_graph_eq_of_finrank_lem co) ∧ 0 < r ∧
  Prod.snd '' Q.forms (C.combinatorics_graph_eq_of_finrank_lem co) = range (fun a => (C' a).combinatorics_graph_eq_of_finrank_lem co) ∧ ∀ a, ∃ p ∈ matrixLinearDef_1268 g, (C' a).c p.1 p.2 ≠ 0

def PolynomialRingsNs10 : Prop := IsCoreArithmeticPropPred30 fun {g _ K} _ Q co C C' => ∀ (O : ValuationSubring K) (s : Kˣ), O.valuation s < 1 →
  (∀ a j w, (C' a).c j w ≠ 0 → ∃ n : ℤ, O.valuation ((C' a).c j w) = O.valuation (s ^ n : Kˣ) ^ small g) → ∃ e : ℤ,
    (∀ j : ℤ, Q.Below (C.combinatorics_graph_eq_of_finrank_lem co) O (s ^ j : Kˣ) ↔ -e ≤ j) ∧
    (∃ a, ∀ p ∈ matrixLinearDef_1268 g, ((s ^ e : Kˣ) : K) ^ p.2 * (C' a).c p.1 p.2 ∈ O) ∧
    ∀ a, ∃ p ∈ matrixLinearDef_1268 g, 1 ≤ O.valuation (((s ^ e : Kˣ) : K) ^ p.2 * (C' a).c p.1 p.2)

def IsValExistsPred118 : Prop := IsCoreArithmeticPropPred30 fun {g _ K} _ Q co C C' => ∀ (O : ValuationSubring K) (ev : O →+* ℂ) (μ : Kˣ),
  CoreArithmeticNs1794 O ev → (∃ a, ∀ p ∈ matrixLinearDef_1268 g, (μ : K) ^ p.2 * (C' a).c p.1 p.2 ∈ O) →
  (∀ a, ∃ p ∈ matrixLinearDef_1268 g, 1 ≤ O.valuation ((μ : K) ^ p.2 * (C' a).c p.1 p.2)) → ∃ (D : CoreArithmeticNs2430 O g) (Φ : _), D.CoreArithmeticModelNs ∧
    D.PolynomialRingsNs74 ∧ C.MatrixLinearNs62 (D.map O.subtype) μ Φ ∧ ¬(D.map ev).ArtinGaloisNs2700 ∧
    (μ = 1 → IsIntegrallyClosed (D.map ev).ring → Q.CoreArithmeticNs3170 (C.combinatorics_graph_eq_of_finrank_lem co) O)

def IsCoreArithmeticExistsPred494 : Prop := IsCoreArithmeticPropPred30 fun {g _ K} _ Q co C _ => ∀ (O : ValuationSubring K) (ev : O →+* ℂ), CoreArithmeticNs1794 O ev →
  Q.CoreArithmeticNs3170 (C.combinatorics_graph_eq_of_finrank_lem co) O → ∃ (D : CoreArithmeticNs2430 O g) (Φ : _), D.CoreArithmeticModelNs ∧ D.PolynomialRingsNs74 ∧ C.MatrixLinearNs62 (D.map O.subtype) 1 Φ ∧
    IsIntegrallyClosed (D.map ev).ring

end Arithmetic2.MilnorWood.Genus.ArtinGaloisNs2220
