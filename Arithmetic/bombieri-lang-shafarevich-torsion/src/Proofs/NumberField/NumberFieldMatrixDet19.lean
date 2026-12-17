import Proofs.Matrix.MatrixSubmoduleLinearMap26
import Proofs.Computability.ComputableListSum3
import Proofs.NumberField.NumberFieldMatrixDetDefs2

namespace AuxNs4304

open AuxNs2092.K aux_sym_1701 Matrix SchemeGaloisNs NumberField Height Module CategoryTheory

def numberFieldFinrankRingHomDef_26 {g : ℕ} {ι : Type} (F : ι → V (Fin g) → ℂ) (a : V (Fin g)) (η : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ j : ℕ in Filter.atTop, ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ι → L),
    AuxNs352 i y (F · (j • a)) → logHeight y ≤ finrank ℚ L * ((η + ε) * j ^ 2)

noncomputable def matrixComplexDef_182 {g : ℕ} (N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (b : aux_sym_6119 (Fin g) N) (a : V (Fin g)) : ℂ :=
  aux_sym_296 N Ω ((N : ℝ) • a) b

namespace AuxNs3983

variable {g k g' k' : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : AuxNs3983 g k Γ)

noncomputable def auxDef_170 : AddSubgroup (V (Fin g)) := X.lattice.map linearMapDef_43.toAddMonoidHom

def auxDef_8468 (σ : Γ) (a a' : V (Fin g)) : Prop := ∀ r ≠ 0, Even r → ∃ κ : ℂ, κ ≠ 0 ∧ ∀ F F',
  AuxNs3529 X.Ω X.lattice (r ^ 2) F → AuxNs3529 X.Ω X.lattice (r ^ 2) F' →
    AuxNs2310 σ.1 (X.action σ) F F' → σ.1 (F a) = κ * F' a'

def AuxNs5938 (a : V (Fin g)) : Prop := ∀ σ, X.auxDef_8468 σ a a

def AuxNs5301 (σ : Γ) {ι : Type} (F : ι → V (Fin g) → ℂ) : Prop :=
  ∃ d : ℂ, d ≠ 0 ∧ ∀ l, AuxNs2310 σ.1 (X.action σ) (F l) (d • F l)

structure AuxNs5205 (r : ℕ) {ι : Type} (F : ι → V (Fin g) → ℂ) : Prop where
  ne_zero : r ≠ 0
  even : Even r
  form : ∀ l, AuxNs3529 X.Ω X.lattice (r ^ 2) (F l)
  aux_sym_10934 : ∃ H : Subgroup Γ, H.index ≠ 0 ∧ ∀ σ ∈ H, X.AuxNs5301 σ F

def AuxNs6367 (a : V (Fin g)) (η : ℝ) : Prop := 0 ≤ η ∧ ∀ (r : ℕ) (ι : Type) [Fintype ι] (F : ι → V (Fin g) → ℂ),
  X.AuxNs5205 r F → numberFieldFinrankRingHomDef_26 F a (r ^ 2 * η)

structure Hom (Y : AuxNs3983 g' k' Γ) (X : AuxNs3983 g k Γ) where
  aux_sym_1762 : aux_sym_9092 (Fin g') →ₗ[ℚ] aux_sym_9092 (Fin g)
  real : V (Fin g') →ₗ[ℝ] V (Fin g)
  fld_2614 : ∀ a, real (aux_sym_152 a) = aux_sym_152 (aux_sym_1762 a)
  linear : ∃ N : Matrix (Fin g) (Fin g') ℂ, ∀ a, aux_sym_5201 X.Ω (real a) = N *ᵥ aux_sym_5201 Y.Ω a
  lattice : ∀ a ∈ Y.lattice, aux_sym_1762 a ∈ X.lattice
  action : ∀ σ (a a' : aux_sym_9092 (Fin g')), Y.action σ a = a' → X.action σ (aux_sym_1762 a) = aux_sym_1762 a'

variable {X} in
structure Hom.AuxNs437 {Y : AuxNs3983 g' k' Γ} (φ : Hom Y X) : Prop where
  isometry : ∀ a b, sym (φ.real a) (φ.real b) = sym a b
  reflects : ∀ a, φ.aux_sym_1762 a ∈ X.lattice → a ∈ Y.lattice

def auxDef_2291 (r : ℕ) (a : V (Fin g)) : Prop :=
  ∀ F, AuxNs3529 X.Ω X.lattice (r ^ 2) F → (∀ j : ℕ, F (j • a) = 0) → F = 0

def auxDef_9319 (σ : Γ) (p : ℕ) : Prop := ∀ (n : ℕ) y, ¬ p ∣ n → n • y = 0 → X.action σ y = y

def ringHomPrimeComplexDef_3 (S : Finset ℕ) : Prop := ∀ (e : aux_sym_4014 →+* ℂ) (p : ℕ) [Fact p.Prime] (ι : aux_sym_4014 →+* PadicAlgCl p) (σ : Γ)
  (γ : RingAut aux_sym_4014), p ∉ S → (∀ z, σ.1 (e z) = e (γ z)) → ringHomPrimeNormDef_7 ι 1 γ → X.auxDef_9319 σ p

structure AuxNs4488 (D : ℕ) (H : ℝ) : Prop where
  aux_sym_1156 : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L),
    AuxNs352 i y (aux_sym_1156 8 X.Ω) ∧ finrank ℚ L ≤ D ∧ logHeight y ≤ H
  aux_sym_5528 : ∃ S, X.ringHomPrimeComplexDef_3 S ∧ 1 + ∑ p ∈ S, Real.log p ≤ H

def AuxNs329 (a : V (Fin g)) (B : ℕ) (η : ℝ) : Prop := ∃ ν, 0 < ν ∧ ν ≤ B ∧ (ν • a ∈ X.auxDef_170 ∨ ∃ g' ≤ g, ∃ k' ≤ B,
  ∃ (Y : AuxNs3983 g' k' Γ) (φ : Hom Y X) (b : _), φ.AuxNs437 ∧ ν • a - φ.real b ∈ X.auxDef_170 ∧ Y.AuxNs4488 B (B * η))

end AuxNs3983

structure AuxNs6204 {K : AuxStruct297} {A : AuxNs4256 K} {σ : K →+* ℂ} {m g : ℕ} (c : AuxNs6103 A.X (Fin m))
    (u : (Fin g → ℂ) →+ aux_sym_3628 A σ) (k : ℕ) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  linear : Matrix (Fin g) (Fin g) ℂ
  cover : V (Fin g) →+ aux_sym_3628 A σ
  form : Fin m → V (Fin g) → ℂ
  aux_sym_5808 : aux_sym_4990 Ω
  det_ne_zero : linear.det ≠ 0
  ne_zero : k ≠ 0
  aux_sym_7629 : ∀ a, cover a = u (linear *ᵥ aux_sym_5201 Ω a)
  kernel : ∀ a, cover a = 0 → ∃ l, a = aux_sym_5846 l
  exponent : ∀ l, cover (k • aux_sym_5846 l) = 0
  aux_sym_9165 : ∀ a, c.AuxNs2941 (cover a).aux_decl_92 (form · a)
  aux_sym_4241 : ∀ i, aux_sym_8435 Ω 1 (form i)
  periodic : ∀ l, cover l = 0 → ∃ χ : ℂ, ∀ i, aux_sym_79 1 l (form i) = χ • form i

namespace AuxNs6204

variable {K : AuxStruct297} {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {m g k : ℕ} {c : AuxNs6103 A.X (Fin m)}
  {u : (Fin g → ℂ) →+ aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014))} (Z : AuxNs6204 c u k)

def aux_decl_263 (i : Fin 4 → Fin m) (a : V (Fin g)) : ℂ :=
  Z.form (i 0) a * Z.form (i 1) (-a) * (Z.form (i 2) a * Z.form (i 3) (-a))

def AuxNs3684 (σ : RingAut ℂ) (a a' : V (Fin g)) : Prop := (Z.cover a').aux_decl_92 = schemeRingHomDef_27 (σ : ℂ →+* ℂ) ≫ (Z.cover a).aux_decl_92

structure AuxNs3158 (X : AuxNs3983 g k (aux_sym_34 (e '' K))) : Prop where
  period : X.Ω = Z.Ω
  periods : ∀ a, a ∈ X.auxDef_170 ↔ Z.cover a = 0
  action : ∀ σ (a a' : aux_sym_9092 (Fin g)), X.action σ a = a' ↔ Z.AuxNs3684 σ.1 (aux_sym_152 a) (aux_sym_152 a')

def auxDef_14182 (P : aux_sym_3628 A (RingHom.id K)) (a : V (Fin g)) : Prop :=
  (Z.cover a).aux_decl_92 = schemeRingHomDef_27 (e.comp (algebraMap K aux_sym_4014)) ≫ P.aux_decl_92

end AuxNs6204

section Bounds

open Finset

def auxDef_12550 (g k d : ℕ) : ℕ := (d * auxDef_13393 g k (2 * aux_sym_5756 g)).factorial

variable (e C : ℕ → ℕ → ℕ)

def listSumDef_7 (g N d : ℕ) : ℕ := ((List.range (d + 1)).map fun t => auxDef_11806 (e t) g N (auxDef_13897 g N d)).sum +
  (1 + sumDef_48 (3 ^ (1 + listSumDef_4 e C g N d * 2 + 4 ^ g * d + d)))

def sumDef_220 (d t : ℕ) : ℕ := 2 * (∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  (listSumDef_7 e C g (2 * aux_sym_5756 g) (auxDef_12550 g k d) + 2) * (2 * aux_sym_5756 g) ^ 2).factorial

def sumDef_54 (d t : ℕ) : ℕ := ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  let N := 2 * aux_sym_5756 g
  let D := auxDef_12550 g k d
  (auxDef_6428 D + 2 * 64 ^ g + 2) * (((16 * (N * k) ^ 2) ^ g) ^ 2 + (4 ^ g * D + 2) * auxDef_2374 e C g N D) *
    (D * N ^ 2) + D

def aux_decl_739 (d G : ℕ) (x : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let δ := (aux_sym_5676 (G + x.1 + sumDef_220 e C d (G + x.1))).factorial
  (x.1 * x.1 * δ, x.2.1 * δ, x.2.2 + x.1 + x.2.1 + x.2.1 ^ 2 * sumDef_54 e C d (G + x.1))

def aux_sym_6090 (G d : ℕ) : ℕ := ((aux_decl_739 e C d G)^[G + 1] (1, 1, 1)).2.2

def auxDef_450 (g d : ℕ) : ℕ := 128 * (d + 1) * aux_sym_6090 e C (8 * g) d

end Bounds

end AuxNs4304
