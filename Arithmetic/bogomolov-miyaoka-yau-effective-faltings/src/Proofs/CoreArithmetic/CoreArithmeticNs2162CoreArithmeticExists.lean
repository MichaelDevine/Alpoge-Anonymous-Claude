import Proofs.PolynomialRings.CoreArithmeticNs2162Value2
import Proofs.CoreArithmetic.ArtinGaloisNs2220CoreArithmeticNs3974

noncomputable section

open Set
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162
open Cone Genus Genus.ArtinGaloisNs2220

def IsCoreArithmeticExistsPred86 : Prop := ∀ (G : CoreArithmeticNs3974) (g n N : ℕ) (e : ℤ) (R : Type) [CommRing R] [Algebra ℚ R]
  [Algebra.FiniteType ℚ R] (M : SchemesCurvesNs12 R g n) (ρ : ℂ → R →+* ℂ) ρ' (D : SchemesCurvesNs12 G.O g n) Φ, 0 < g → 0 < N → M.CoreArithmeticModelNs →
  G.CoreArithmeticNs3258 ρ N ρ' → D.CoreArithmeticModelNs → D.PolynomialRingsNs74 → (M.map ρ').MatrixLinearNs62 (D.map G.O.subtype) (G.s ^ e) Φ →
    ∃ M', IsModel (fun s => M.map (ρ s)) N e M' ∧ M' 0 = D.map G.ev

def IsCoreArithmeticLtPred6 : Prop := ∀ (g n : ℕ) (R R' ι : Type) [CommRing R] [CommRing R'] (ρ : R →+* R') (M : SchemesCurvesNs12 R g n),
  0 < g → IsUnit (small g : R) → M.CoreArithmeticModelNs → (M.map ρ).CoreArithmeticModelNs ∧ (∀ S b D, M.CoreArithmeticNs3540 S b D → (M.map ρ).CoreArithmeticNs3540 S (ρ ∘ b) (D.map ρ)) ∧
    ∀ M' : ι → SchemesCurvesNs12 R g n, M.IsPolynomialRingsExistsPred114 M' → (M.map ρ).IsPolynomialRingsExistsPred114 fun a => (M' a).map ρ

def IsCoreArithmeticPropPred54 (P : ∀ {g n r : ℕ} {K : Type} [Field K] (Q : System), (Fin Q.N → WittSubspaceNs16 n) → SchemesCurvesNs12 K g n →
    (Fin r → SchemesCurvesNs12 K g n) → Prop) : Prop := ∀ g n S₀ Q co cell, 0 < g → ArtinGaloisNs138 g n S₀ Q co cell → ∀ (K : Type)
  [Field K] [CharZero K] (r : ℕ) (M : SchemesCurvesNs12 K g n) (M' : Fin r → SchemesCurvesNs12 K g n), M.IsForm S₀ →
    Q.IsWittSubspacePropPred52 (M.wittSubspaceDef_20 ∘ co) → M.IsPolynomialRingsExistsPred114 M' → P Q co M M'

def IsCoreArithmeticExistsPred440 : Prop := IsCoreArithmeticPropPred54 fun {g n r _} _ Q co M M' => Q.CombinatoricsGraphNs2 (M.wittSubspaceDef_20 ∘ co) ∧ 0 < r ∧
  Prod.snd '' Q.forms (M.wittSubspaceDef_20 ∘ co) = range (fun a => (M' a).wittSubspaceDef_20 ∘ co) ∧ ∀ a, ∃ p ∈ matrixLinearDef_1268 g n, (M' a).wittSubspaceDef_20 p ≠ 0

def IsValIffPred18 : Prop := IsCoreArithmeticPropPred54 fun {g n _ K} _ Q co M M' => ∀ (O : ValuationSubring K) (s : Kˣ), O.valuation s < 1 →
  (∀ a p, (M' a).wittSubspaceDef_20 p ≠ 0 → ∃ l : ℤ, O.valuation ((M' a).wittSubspaceDef_20 p) = O.valuation (s ^ l : Kˣ) ^ small g) → ∃ e : ℤ,
    (∀ j : ℤ, Q.Below (M.wittSubspaceDef_20 ∘ co) O (s ^ j : Kˣ) ↔ -e ≤ j) ∧
    (∃ a, ∀ p ∈ matrixLinearDef_1268 g n, ((s ^ e : Kˣ) : K) ^ p.mvpolyPolyIdealDef * (M' a).wittSubspaceDef_20 p ∈ O) ∧
    ∀ a, ∃ p ∈ matrixLinearDef_1268 g n, 1 ≤ O.valuation (((s ^ e : Kˣ) : K) ^ p.mvpolyPolyIdealDef * (M' a).wittSubspaceDef_20 p)

def IsValExistsPred38 : Prop := IsCoreArithmeticPropPred54 fun {g n _ K} _ Q co M M' => ∀ (O : ValuationSubring K) (ev : O →+* ℂ) (μ : Kˣ),
  CoreArithmeticNs1794 O ev → (∃ a, ∀ p ∈ matrixLinearDef_1268 g n, (μ : K) ^ p.mvpolyPolyIdealDef * (M' a).wittSubspaceDef_20 p ∈ O) →
  (∀ a, ∃ p ∈ matrixLinearDef_1268 g n, 1 ≤ O.valuation ((μ : K) ^ p.mvpolyPolyIdealDef * (M' a).wittSubspaceDef_20 p)) → ∃ (D : SchemesCurvesNs12 O g n) (Φ : _),
    D.CoreArithmeticModelNs ∧ D.PolynomialRingsNs74 ∧ M.MatrixLinearNs62 (D.map O.subtype) μ Φ ∧ ¬(D.map ev).ArtinGaloisNs2700 ∧
    (μ = 1 → (D.map ev).CoreArithmeticNs1634 → Q.CoreArithmeticNs3170 (M.wittSubspaceDef_20 ∘ co) O)

def IsCoreArithmeticExistsPred224 : Prop := IsCoreArithmeticPropPred54 fun {g n _ K} _ Q co M _ => ∀ (O : ValuationSubring K) (ev : O →+* ℂ), CoreArithmeticNs1794 O ev →
  Q.CoreArithmeticNs3170 (M.wittSubspaceDef_20 ∘ co) O → ∃ (D : SchemesCurvesNs12 O g n) (Φ : _), D.CoreArithmeticModelNs ∧ D.PolynomialRingsNs74 ∧ M.MatrixLinearNs62 (D.map O.subtype) 1 Φ ∧
    (D.map ev).CoreArithmeticNs1634

end Arithmetic2.MilnorWood.CoreArithmeticNs2162
