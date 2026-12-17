import Proofs.MvPolynomial.MvpolyLaurentRingHom2
import Proofs.Polynomial.PolyComplexAnalytic4

noncomputable section

open Set Filter Topology Metric IsLocalRing
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs4853
open Cone

structure AuxNs6829 : Type 1 where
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

attribute [instance] AuxNs6829.field AuxNs6829.char

def AuxNs6829.AuxNs5559 (G : AuxNs6829) {R : Type} [CommRing R] (ρ : ℂ → R →+* ℂ) (N : ℕ) (ρ' : R →+* G.K) : Prop :=
  ∀ a, G.ι (ρ' a) = (fun s => ρ (s ^ N) a : ℂ → ℂ)

def AuxNs6829.AuxNs1018 (G : AuxNs6829) (N : ℕ) (τ : G.K → G.K) : Prop :=
  ∀ a (f : ℂ → ℂ), G.ι a = f → G.ι (τ a) = (fun s => f (s ^ N) : ℂ → ℂ)

def auxDef_7863 {K ι : Type} [Field K] (O : ValuationSubring K) (s : Kˣ) (a : ι → K) (n : ℤ) : Prop :=
  (∀ l, O.valuation (a l) ≤ O.valuation (s ^ n : Kˣ)) ∧ ∃ l, O.valuation (a l) = O.valuation (s ^ n : Kˣ)

def AuxNs3083 {K : Type} [Field K] (O : ValuationSubring K) (ev : O →+* ℂ) : Prop :=
  IsDiscreteValuationRing O ∧ (∀ c : ℚ, (c : K) ∈ O) ∧ Function.Surjective ev ∧ RingHom.ker ev = maximalIdeal O

def auxDef_13295 : Prop := Nonempty AuxNs6829

def auxDef_13218 : Prop := ∀ G : AuxNs6829, AuxNs3083 G.O G.ev ∧ G.O.valuation G.s < 1 ∧
  (∀ a ≠ (0 : G.K), ∃ n : ℤ, G.O.valuation a = G.O.valuation (G.s ^ n : G.Kˣ)) ∧
  (∀ N > 0, ∃ τ : G.K →+* G.K, G.AuxNs1018 N τ ∧ ∀ a, G.O.valuation (τ a) = G.O.valuation a ^ N) ∧
  ∀ (R : Type) [CommRing R] (ρ : ℂ → R →+* ℂ), (∀ a, MeromorphicAt (fun s => ρ s a) 0) → ∃ ρ', G.AuxNs5559 ρ 1 ρ'

def ringHomComplexDef_14 : Prop := ∀ (G : AuxNs6829) (R X : Type) [CommRing R] (ρ : X → R →+* ℂ) (σ : ℂ → X) (N len : ℕ) ρ'
  (w : Fin len → R), 0 < N → G.AuxNs5559 (ρ ∘ σ) N ρ' → (∃ l, ρ' (w l) ≠ 0) →
    ∃ n, auxDef_7863 G.O G.s (ρ' ∘ w) n ∧ complexEventuallyNhdsDef_13 σ (aux_sym_257 ρ w) (n / N)

def ringHomAlgHomDef_73 : Prop := ∀ (G : AuxNs6829) (L : Type) [Field L] [Algebra G.K L], FiniteDimensional G.K L →
  ∃ N > 0, ∃ τ : L →+* G.K, G.AuxNs1018 N (τ ∘ algebraMap G.K L)

def AuxNs6801 : Prop := ∀ (G : AuxNs6829) (S : Subalgebra ℚ G.K), S.FG → ∃ r > (0 : ℝ), ∃ e : ℂ → S →+* ℂ, ∀ a,
  DifferentiableOn ℂ (fun s => e s a) (ball 0 r \ {0}) ∧ G.ι a = (fun s => e s a : ℂ → ℂ) ∧
    ∀ h : a.1 ∈ G.O, DifferentiableOn ℂ (Function.update (fun s => e s a) 0 (G.ev ⟨a, h⟩)) (ball 0 r)

def laurentRingHomFinsetDef : Prop := ∀ (K : Type) [Field K] (g : ℕ) (C D : AuxStruct209 K g) (μ : Kˣ) Φ, 0 < g → C.AuxNs199 D μ Φ →
  D.f (2 * g) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 → ∃ T : Finset K, ∀ (S : Type) [CommRing S] (ρ : S →+* K)
    (C₀ D₀ : AuxStruct209 S g) (μ₀ : Sˣ), Function.Injective ρ → ↑T ⊆ range ρ → IsUnit (small g : S) → C₀.AuxNs91 → D₀.AuxNs91 →
      C₀.map ρ = C → D₀.map ρ = D → ρ μ₀ = μ → ∃ Φ₀, C₀.AuxNs199 D₀ μ₀ Φ₀

def auxDef_4072 : Prop := ∀ (G : AuxNs6829) (g N : ℕ) (e : ℤ) (R : Type) [CommRing R] [Algebra ℚ R] [Algebra.FiniteType ℚ R]
  (C : AuxStruct209 R g) (ρ : ℂ → R →+* ℂ) ρ' (D : AuxStruct209 G.O g) Φ, 0 < g → 0 < N → C.AuxNs91 → G.AuxNs5559 ρ N ρ' → D.AuxNs91 → D.AuxNs285 →
  (C.map ρ').AuxNs199 (D.map G.O.subtype) (G.s ^ e) Φ → ∃ C', AuxNs6188 (fun s => C.map (ρ s)) N e C' ∧ C' 0 = D.map G.ev

def ringHomDef_62 : Prop := ∀ g > 0, (∀ (R R' ι : Type) [CommRing R] [CommRing R'] (ρ : R →+* R') (C : AuxStruct209 R g)
    (C' : ι → AuxStruct209 R g), IsUnit (small g : R) → C.AuxNs91 → C.ringHomDef_38 C' → (C.map ρ).ringHomDef_38 fun a => (C' a).map ρ) ∧
  ∀ (G : AuxNs6829) (C : AuxStruct209 G.K g), C.AuxNs91 → ∃ N > 0, ∃ (τ : G.K →+* G.K) (r : ℕ) (C' : Fin r → AuxStruct209 G.K g),
    G.AuxNs1018 N τ ∧ (C.map τ).ringHomDef_38 C'

def auxDef_4260 (P : ∀ {g r : ℕ} {K : Type} [Field K] (Q : System), (Fin Q.N → ℕ × ℤ) → AuxStruct209 K g → (Fin r → AuxStruct209 K g) →
    Prop) : Prop := ∀ g S₀ Q co cell, 0 < g → AuxNs566 g S₀ Q co cell → ∀ (K : Type) [Field K] [CharZero K] (r : ℕ)
  (C : AuxStruct209 K g) (C' : Fin r → AuxStruct209 K g), C.AuxNs2025 S₀ → Q.aux_decl_954 (C.aux_sym_313 co) → C.ringHomDef_38 C' → P Q co C C'

def AuxNs5246 : Prop := auxDef_4260 fun {g r _} _ Q co C C' => Q.AuxNs55 (C.aux_sym_313 co) ∧ 0 < r ∧
  Prod.snd '' Q.aux_sym_4531 (C.aux_sym_313 co) = range (fun a => (C' a).aux_sym_313 co) ∧ ∀ a, ∃ p ∈ finsetDef_352 g, (C' a).c p.1 p.2 ≠ 0

def AuxNs32 : Prop := auxDef_4260 fun {g _ K} _ Q co C C' => ∀ (O : ValuationSubring K) (s : Kˣ), O.valuation s < 1 →
  (∀ a j w, (C' a).c j w ≠ 0 → ∃ n : ℤ, O.valuation ((C' a).c j w) = O.valuation (s ^ n : Kˣ) ^ small g) → ∃ e : ℤ,
    (∀ j : ℤ, Q.AuxNs1162 (C.aux_sym_313 co) O (s ^ j : Kˣ) ↔ -e ≤ j) ∧
    (∃ a, ∀ p ∈ finsetDef_352 g, ((s ^ e : Kˣ) : K) ^ p.2 * (C' a).c p.1 p.2 ∈ O) ∧
    ∀ a, ∃ p ∈ finsetDef_352 g, 1 ≤ O.valuation (((s ^ e : Kˣ) : K) ^ p.2 * (C' a).c p.1 p.2)

def ringHomComplexDef_69 : Prop := auxDef_4260 fun {g _ K} _ Q co C C' => ∀ (O : ValuationSubring K) (ev : O →+* ℂ) (μ : Kˣ),
  AuxNs3083 O ev → (∃ a, ∀ p ∈ finsetDef_352 g, (μ : K) ^ p.2 * (C' a).c p.1 p.2 ∈ O) →
  (∀ a, ∃ p ∈ finsetDef_352 g, 1 ≤ O.valuation ((μ : K) ^ p.2 * (C' a).c p.1 p.2)) → ∃ (D : AuxStruct209 O g) (Φ : _), D.AuxNs91 ∧
    D.AuxNs285 ∧ C.AuxNs199 (D.map O.subtype) μ Φ ∧ ¬(D.map ev).aux_sym_9380 ∧
    (μ = 1 → IsIntegrallyClosed (D.map ev).ring → Q.aux_sym_8606 (C.aux_sym_313 co) O)

def ringHomComplexDef_61 : Prop := auxDef_4260 fun {g _ K} _ Q co C _ => ∀ (O : ValuationSubring K) (ev : O →+* ℂ), AuxNs3083 O ev →
  Q.aux_sym_8606 (C.aux_sym_313 co) O → ∃ (D : AuxStruct209 O g) (Φ : _), D.AuxNs91 ∧ D.AuxNs285 ∧ C.AuxNs199 (D.map O.subtype) 1 Φ ∧
    IsIntegrallyClosed (D.map ev).ring

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs4853
