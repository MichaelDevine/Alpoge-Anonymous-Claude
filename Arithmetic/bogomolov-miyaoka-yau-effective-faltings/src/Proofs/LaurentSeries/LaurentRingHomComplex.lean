import Proofs.MvPolynomial.MvpolyLaurentLocalRing
import Proofs.LaurentSeries.LaurentLocalRingRingHomDefs

noncomputable section

open Set
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3697
open Cone AuxNs3968 AuxNs3968.AuxNs4853

def ringHomComplexDef_11 : Prop := ∀ (G : AuxNs6829) (g n N : ℕ) (e : ℤ) (R : Type) [CommRing R] [Algebra ℚ R]
  [Algebra.FiniteType ℚ R] (M : aux_sym_126 R g n) (ρ : ℂ → R →+* ℂ) ρ' (D : aux_sym_126 G.O g n) Φ, 0 < g → 0 < N → M.AuxNs91 →
  G.AuxNs5559 ρ N ρ' → D.AuxNs91 → D.AuxNs285 → (M.map ρ').AuxNs199 (D.map G.O.subtype) (G.s ^ e) Φ →
    ∃ M', AuxNs6188 (fun s => M.map (ρ s)) N e M' ∧ M' 0 = D.map G.ev

def ringHomDef_16 : Prop := ∀ (g n : ℕ) (R R' ι : Type) [CommRing R] [CommRing R'] (ρ : R →+* R') (M : aux_sym_126 R g n),
  0 < g → IsUnit (small g : R) → M.AuxNs91 → (M.map ρ).AuxNs91 ∧ (∀ S b D, M.AuxNs6072 S b D → (M.map ρ).AuxNs6072 S (ρ ∘ b) (D.map ρ)) ∧
    ∀ M' : ι → aux_sym_126 R g n, M.ringHomDef_38 M' → (M.map ρ).ringHomDef_38 fun a => (M' a).map ρ

def auxDef_8756 (P : ∀ {g n r : ℕ} {K : Type} [Field K] (Q : System), (Fin Q.N → AuxNs73 n) → aux_sym_126 K g n →
    (Fin r → aux_sym_126 K g n) → Prop) : Prop := ∀ g n S₀ Q co cell, 0 < g → AuxNs566 g n S₀ Q co cell → ∀ (K : Type)
  [Field K] [CharZero K] (r : ℕ) (M : aux_sym_126 K g n) (M' : Fin r → aux_sym_126 K g n), M.AuxNs2025 S₀ →
    Q.aux_decl_954 (M.aux_sym_201 ∘ co) → M.ringHomDef_38 M' → P Q co M M'

def auxDef_11696 : Prop := auxDef_8756 fun {g n r _} _ Q co M M' => Q.AuxNs55 (M.aux_sym_201 ∘ co) ∧ 0 < r ∧
  Prod.snd '' Q.aux_sym_4531 (M.aux_sym_201 ∘ co) = range (fun a => (M' a).aux_sym_201 ∘ co) ∧ ∀ a, ∃ p ∈ finsetDef_352 g n, (M' a).aux_sym_201 p ≠ 0

def auxDef_6675 : Prop := auxDef_8756 fun {g n _ K} _ Q co M M' => ∀ (O : ValuationSubring K) (s : Kˣ), O.valuation s < 1 →
  (∀ a p, (M' a).aux_sym_201 p ≠ 0 → ∃ l : ℤ, O.valuation ((M' a).aux_sym_201 p) = O.valuation (s ^ l : Kˣ) ^ small g) → ∃ e : ℤ,
    (∀ j : ℤ, Q.AuxNs1162 (M.aux_sym_201 ∘ co) O (s ^ j : Kˣ) ↔ -e ≤ j) ∧
    (∃ a, ∀ p ∈ finsetDef_352 g n, ((s ^ e : Kˣ) : K) ^ p.aux_sym_257 * (M' a).aux_sym_201 p ∈ O) ∧
    ∀ a, ∃ p ∈ finsetDef_352 g n, 1 ≤ O.valuation (((s ^ e : Kˣ) : K) ^ p.aux_sym_257 * (M' a).aux_sym_201 p)

def ringHomComplexDef_20 : Prop := auxDef_8756 fun {g n _ K} _ Q co M M' => ∀ (O : ValuationSubring K) (ev : O →+* ℂ) (μ : Kˣ),
  AuxNs3083 O ev → (∃ a, ∀ p ∈ finsetDef_352 g n, (μ : K) ^ p.aux_sym_257 * (M' a).aux_sym_201 p ∈ O) →
  (∀ a, ∃ p ∈ finsetDef_352 g n, 1 ≤ O.valuation ((μ : K) ^ p.aux_sym_257 * (M' a).aux_sym_201 p)) → ∃ (D : aux_sym_126 O g n) (Φ : _),
    D.AuxNs91 ∧ D.AuxNs285 ∧ M.AuxNs199 (D.map O.subtype) μ Φ ∧ ¬(D.map ev).aux_sym_9380 ∧
    (μ = 1 → (D.map ev).AuxNs2807 → Q.aux_sym_8606 (M.aux_sym_201 ∘ co) O)

def ringHomComplexDef_27 : Prop := auxDef_8756 fun {g n _ K} _ Q co M _ => ∀ (O : ValuationSubring K) (ev : O →+* ℂ), AuxNs3083 O ev →
  Q.aux_sym_8606 (M.aux_sym_201 ∘ co) O → ∃ (D : aux_sym_126 O g n) (Φ : _), D.AuxNs91 ∧ D.AuxNs285 ∧ M.AuxNs199 (D.map O.subtype) 1 Φ ∧
    (D.map ev).AuxNs2807

end aux_sym_5167.aux_sym_7962.AuxNs3697
