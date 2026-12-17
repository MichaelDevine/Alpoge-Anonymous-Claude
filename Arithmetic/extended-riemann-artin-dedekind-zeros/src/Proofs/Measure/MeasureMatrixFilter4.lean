module

public import Proofs.Measure.MeasureMatrixZmod14

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

def aux_sym_109 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) : ℕ :=
  Finset.univ.sup fun p : κ × ι => (t p.1 p.2).natAbs
open Classical in
def aux_sym_2340 (ι κ : Type) : Matrix ι (ι ⊕ κ) ℤ := fun i j => if j = .inl i then 1 else 0
open Classical in
def aux_sym_8832 (ι κ : Type) : Matrix (ι ⊕ κ) κ ℤ := fun j k => if j = .inr k then 1 else 0

open Classical in
def aux_sym_2775 (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : Matrix κ ι R := fun k i => if e i = k then 1 else 0
open Classical in
def matrixLogFinsetDef {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) : ℝ :=
  ∑ k, Real.log (1 + (Finset.univ.filter fun i => g k i ≠ 0).card)

namespace aux_sym_279
variable (A : aux_sym_279) {ι κ : Type} [Fintype ι] [Fintype κ]
def matrixEnnrealNnrealDef_2 (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ≥0∞ :=
  (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ (S.map (aux_sym_9362 ℚ t))) ((A.aux_sym_2528 ℓ S).map t)
def auxDef_10820 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ≥0∞ :=
  ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * A.matrixEnnrealNnrealDef_2 ℓ t S
def auxDef_9267 (ℓ : Nat.Primes) (S S' : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.aux_sym_2528 ℓ (S ⊔ S')) (A.aux_sym_2528 ℓ S ⊔ A.aux_sym_2528 ℓ S')).toReal
variable {A}
abbrev aux_sym_4418 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.M.Sub κ := AuxStruct26.Sub.map (aux_sym_9362 ℚ t) S
abbrev aux_decl_255 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.M.Sub ι := S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ t) ⊥
abbrev flat (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub κ := AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ (aux_sym_8832 ι κ)) S
abbrev aux_sym_8652 (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub ι := AuxStruct26.Sub.map (aux_sym_9362 ℚ (aux_sym_2340 ι κ)) S
abbrev aux_decl_290 (e : ι ≃ κ) (S : A.M.Sub ι) : A.M.Sub κ := AuxStruct26.Sub.map (aux_sym_2775 ℚ e) S
abbrev aux_decl_764 (S : A.M.Sub ι) (S' : A.M.Sub κ) : A.M.Sub (ι ⊕ κ) := AuxStruct26.Sub.aux_sym_6126 S S'
abbrev aux_sym_5050 (n : ℕ) (S : A.M.Sub ι) : A.M.Sub (ι × Fin n) := AuxStruct26.Sub.aux_decl_151 fun _ : Fin n => S
end aux_sym_279

open aux_sym_279 in
structure AuxNs273 (A : aux_sym_279) where
  deg : ∀ {ι : Type} [Fintype ι], A.M.Sub ι → ℝ
  summable : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι), A.AuxNs457 S → A.auxDef_10820 t S ≠ ∞
  nonpos : ∀ {ι} [Fintype ι] (S : A.M.Sub ι), A.AuxNs457 S → deg S ≤ 0
  aux_sym_6126 : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ), A.AuxNs457 S → A.AuxNs457 S' →
    deg (aux_decl_764 S S') = deg S + deg S'
  reindex : ∀ {ι κ} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι), A.AuxNs457 S → deg (aux_decl_290 e S) = deg S
  act : ∀ g {ι} [Fintype ι] (S : A.M.Sub ι), A.AuxNs457 S → deg ((A.act.hom g).app ι S) = deg S
  step : ∀ U ∈ A.aux_decl_72, -Real.binEntropy (aux_sym_3844.aux_sym_6360 U) ≤ deg U
  aux_sym_4418 : ∀ {ι κ} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι), A.AuxNs457 S →
    Function.Injective g.mulVec →
    deg S + A.aux_sym_358 g S - aux_sym_3844.aux_sym_6360 S * Real.log (aux_sym_109 g) - matrixLogFinsetDef g ≤ deg (aux_sym_279.aux_sym_4418 g S)
  cut : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)), A.AuxNs457 S →
    deg S + A.aux_sym_358 (aux_sym_2340 ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2 ≤ deg (flat S) + deg (aux_sym_8652 S)

end aux_sym_4249
