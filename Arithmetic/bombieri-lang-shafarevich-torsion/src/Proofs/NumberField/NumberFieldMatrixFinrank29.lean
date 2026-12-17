import Proofs.NumberField.NumberFieldMatrixDet19
import Proofs.NumberField.NumberFieldMatrixFinrank21
import Proofs.General.AuxLemmas502

namespace AuxNs4304.AuxNs98

open AuxNs2092.K aux_sym_1701 Matrix SchemeGaloisNs NumberField Height Module CategoryTheory AlgebraicGeometry AuxNs3983 IsDedekindDomain

abbrev subgroupComplexDef_15 (p : ∀ {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}, AuxNs3983 g k Γ → Prop) : Prop :=
  ∀ g k Γ (X : AuxNs3983 g k Γ), p X

def AuxNs3075 : Prop := subgroupComplexDef_15 fun {g _ _} X => ∃ (m : ℕ) (ψ : Fin m → V (Fin g) → ℂ) (f : _ → Fin m → ℂ) (Λ : _),
  Submodule.span ℂ (Set.range ψ) = matrixSubmoduleComplexDef_3 X.Ω X.lattice (16 ^ 2) ∧ AuxNs1173 f Λ ∧
    (∀ a, aux_sym_5201 X.Ω a ∈ Λ ↔ a ∈ X.auxDef_170) ∧ ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (aux_sym_5201 X.Ω a)

def AuxNs648 : Prop := subgroupComplexDef_15 fun X => ∀ σ a, ∃ a', X.auxDef_8468 σ a a'

def AuxNs3325 : Prop := subgroupComplexDef_15 fun {g _ _} X => ∀ σ,
  (∀ a a' b b', X.auxDef_8468 σ a a' → b - a ∈ X.auxDef_170 → (X.auxDef_8468 σ b b' ↔ b' - a' ∈ X.auxDef_170)) ∧
    (∀ a a' : aux_sym_9092 (Fin g), X.action σ a = a' → X.auxDef_8468 σ (aux_sym_152 a) (aux_sym_152 a')) ∧ ∀ a a', X.auxDef_8468 σ a a' → X.auxDef_8468 σ⁻¹ a' a

def AuxNs5962 : Prop := subgroupComplexDef_15 fun X => ∀ σ a a' b b', X.auxDef_8468 σ a a' → X.auxDef_8468 σ b b' → X.auxDef_8468 σ (a - b) (a' - b')

def AuxNs6624 : Prop := subgroupComplexDef_15 fun {g k Γ} X => ∀ N ≠ 0, Even N → X.AuxNs5205 N (matrixComplexDef_182 N X.Ω) ∧
  (∀ a, ∃ b, matrixComplexDef_182 N X.Ω b a ≠ 0) ∧ ∀ d, Γ.index ≠ 0 → Γ.index ≤ d →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ), finrank ℚ L ≤ (d * auxDef_13393 g k N).factorial ∧
      ∀ a, X.AuxNs5938 a → ∃ y, AuxNs352 i y (matrixComplexDef_182 N X.Ω · a)

def AuxNs1969 : Prop := ∀ (ι L L' : Type) [Fintype ι] [Field L] [NumberField L] [Field L'] [NumberField L']
  (i : L →+* ℂ) (i' : L' →+* ℂ) (v : ι → ℂ) y y', AuxNs352 i y v → AuxNs352 i' y' v →
    logHeight y / finrank ℚ L = logHeight y' / finrank ℚ L'

def AuxNs303 : Prop := subgroupComplexDef_15 fun {g _ Γ} X => ∀ (r s : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ]
  (F : ι → V (Fin g) → ℂ) (G : κ → V (Fin g) → ℂ), Γ.index ≠ 0 → X.AuxNs5205 r F → X.AuxNs5205 s G →
    (∀ a, ∃ l, F l a ≠ 0) → ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (c : ℝ), ∀ a, X.AuxNs5938 a →
      ∃ x y, AuxNs352 i x (F · a) ∧ AuxNs352 i y (G · a) ∧ r ^ 2 * logHeight y ≤ s ^ 2 * logHeight x + c

def AuxNs2969 : Prop := subgroupComplexDef_15 fun {g _ Γ} X => ∀ a (η : ℝ), X.AuxNs5938 a →
  (∀ (r : ℕ) (ι : Type) [Fintype ι] (F : ι → V (Fin g) → ℂ), Γ.index ≠ 0 → X.AuxNs5205 r F → (∀ x, ∃ l, F l x ≠ 0) →
    numberFieldFinrankRingHomDef_26 F a (r ^ 2 * η) → X.AuxNs6367 a η) ∧ ∀ (ν : ℕ) a', ν ≠ 0 → ν • a - a' ∈ X.auxDef_170 →
      X.AuxNs5938 a' ∧ (X.AuxNs6367 a η → X.AuxNs6367 a' (ν ^ 2 * η))

def AuxNs4722 : Prop := subgroupComplexDef_15 fun {_ _ Γ} X => ∀ g' k' (Y : AuxNs3983 g' k' Γ) (φ : Hom Y X) b, φ.AuxNs437 →
  (X.AuxNs5938 (φ.real b) ↔ Y.AuxNs5938 b) ∧ (Γ.index ≠ 0 → Y.AuxNs5938 b → ∀ η, X.AuxNs6367 (φ.real b) η ↔ Y.AuxNs6367 b η)

def AuxNs3902 : Prop := subgroupComplexDef_15 fun {g _ Γ} X => ∃ (W : AuxNs3983 (8 * g) 1 Γ) (ψ : Hom X W) (χ : Hom W X),
  ψ.AuxNs437 ∧ ∀ a, χ.real (ψ.real a) = a

def AuxNs4224 : Prop := subgroupComplexDef_15 fun {g k _} X => ∀ r t a, g + k + r ≤ t → r ≠ 0 → Even r → X.AuxNs5938 a →
  ¬ X.auxDef_2291 r a → ∃ (p : _) (q : V (Fin g) →ₗ[ℝ] V (Fin g)), X.MatrixLinearMapComplexStruct2 p (aux_sym_5676 t).factorial ∧
    (∀ x, aux_sym_152 (p x) = q (aux_sym_152 x)) ∧ ∃ x, (aux_sym_5676 t).factorial • a - q x ∈ X.auxDef_170

def AuxNs5894 : Prop := subgroupComplexDef_15 fun {g k Γ} X => ∀ c p (q : V (Fin g) →ₗ[ℝ] V (Fin g)), c ≠ 0 →
  X.MatrixLinearMapComplexStruct2 p c → (∀ x, aux_sym_152 (p x) = q (aux_sym_152 x)) →
    ∃ g' < g, ∃ (Y : AuxNs3983 g' (k * k * c) Γ) (φ : Hom Y X), φ.AuxNs437 ∧ ∀ x, ∃ b, φ.real b = q x

abbrev aux_sym_6479 (e C : ℕ → ℕ → ℕ) : Prop := ∀ t, AuxNs2565.numberFieldMvpolyMatrixDef_39 t (e t) (C t)

def AuxNs798 : Prop := ∀ e C (g N d : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (L : Type) [Field L]
  [NumberField L] (i : L →+* ℂ) (y : ℕ → aux_sym_6119 (Fin g) N → L) (η : ℝ), aux_sym_6479 e C → g ≠ 0 → 2 * aux_sym_5756 g ≤ N →
  4 ∣ N → aux_sym_4990 Ω → finrank ℚ L ≤ d → (∀ j, AuxNs352 i (y j) (aux_sym_296 N Ω (j • a))) → numberFieldEventuallyFilterDef y η →
  AuxNs2506 N (listSumDef_7 e C g N d) Ω (fun j : ℕ => j • a) → 1 + logHeight (y 0) ≤ auxDef_2374 e C g N d * η ∧
    ∀ j : ℕ, logHeight (y j) ≤ η * j ^ 2 + logHeight (y 0) + 4 ^ g * d

def AuxNs1604 : Prop := subgroupComplexDef_15 fun {g k _} X => ∀ r N n a, N ≠ 0 → Even N → r ≠ 0 →
  ((n + 2) * N ^ 2).factorial ∣ r → X.auxDef_2291 r a → AuxNs2506 N n X.Ω (fun j : ℕ => j • (N : ℝ) • a) ∧ ∀ σ, X.AuxNs5938 a →
    (∀ j < (16 * (N * k) ^ 2) ^ g, ∃ κ : ℂ, σ.1 ∘ (matrixComplexDef_182 N X.Ω · (j • a)) = κ • (matrixComplexDef_182 N X.Ω · (j • a))) →
      X.AuxNs5301 σ (matrixComplexDef_182 N X.Ω)

def ringHomPrimeNormDef_4 {L ι : Type} [Field L] {p : ℕ} [Fact p.Prime] (f : L →+* PadicAlgCl p) (y : ι → L) : Prop :=
  ∀ b b', y b ≠ 0 → y b' ≠ 0 → ‖f (y b)‖ = ‖f (y b')‖

def AuxNs1426 : Prop := ∀ (g p : ℕ) [Fact p.Prime] (Ω : Matrix (Fin g) (Fin g) ℂ) (e : aux_sym_4014 →+* ℂ)
  (ι : aux_sym_4014 →+* PadicAlgCl p) (y : aux_sym_6119 (Fin g) 8 → aux_sym_4014) (σ : RingAut ℂ) (γ : RingAut aux_sym_4014) (a a' : aux_sym_9092 (Fin g)) (n : ℕ) (κ : ℂ),
  aux_sym_4990 Ω → p ≠ 2 → AuxNs352 e y (aux_sym_1156 8 Ω) → ringHomPrimeNormDef_4 ι y → (∀ z, σ (e z) = e (γ z)) → ringHomPrimeNormDef_7 ι 1 γ → ¬ p ∣ n →
  n • (a - a') ∈ AuxStruct291 _ → σ ∘ (matrixComplexDef_182 4 Ω · (aux_sym_152 a)) = κ • (matrixComplexDef_182 4 Ω · (aux_sym_152 a')) → a - a' ∈ AuxStruct291 _

def AuxNs6683 : Prop := ∀ (L : Type) [Field L] [NumberField L],
  (∀ (ι : Type) [Fintype ι] (y : ι → L), ∃ S : Finset ℕ, ∑ p ∈ S, Real.log p ≤ 2 * Fintype.card ι * logHeight y ∧
    ∀ (p : ℕ) [Fact p.Prime] (f : L →+* PadicAlgCl p), p ∉ S → ringHomPrimeNormDef_4 f y) ∧
  (∃ S : Finset ℕ, ∑ p ∈ S, Real.log p ≤ Real.log |(discr L : ℝ)| ∧ ∀ (p : ℕ) [Fact p.Prime] (f : L →+* aux_sym_4014)
    (ι : aux_sym_4014 →+* PadicAlgCl p) (γ : RingAut aux_sym_4014), p ∉ S → ringHomPrimeNormDef_7 ι 1 γ → ∀ z, γ (f z) = f z) ∧
  ∀ S : Finset ℕ, ∃ T : Finset (HeightOneSpectrum (𝓞 L)), ∑ w ∈ T, Real.log (Ideal.absNorm w.asIdeal) ≤
    finrank ℚ L * ∑ p ∈ S, Real.log p ∧ ∀ w ∉ T, ∀ p ∈ S, p.Prime → (p : 𝓞 L) ∉ w.asIdeal

def AuxNs962 : Prop := ∀ e C, aux_sym_6479 e C → subgroupComplexDef_15 fun {g k Γ} X => ∀ d t a (η : ℝ), g ≠ 0 → g + k ≤ t →
  Γ.index ≠ 0 → Γ.index ≤ d → X.AuxNs5938 a → X.AuxNs6367 a η → X.auxDef_2291 (sumDef_220 e C d t) a →
    X.AuxNs4488 (sumDef_54 e C d t) (sumDef_54 e C d t * η)

def auxDef_13673 : Prop := ∀ e C, aux_sym_6479 e C → ∀ G Γ (X : AuxNs3983 G 1 Γ) d a (η : ℝ), Γ.index ≠ 0 → Γ.index ≤ d →
  X.AuxNs5938 a → X.AuxNs6367 a η → X.AuxNs329 a (aux_sym_6090 e C G d) η

def matrixSubmoduleComplexDef {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (U : Submodule ℚ (aux_sym_9092 (Fin g))) : Prop :=
  ∀ v ∈ Submodule.span ℝ (aux_sym_152 '' U), ∀ w, aux_sym_5201 Ω w = Complex.I • aux_sym_5201 Ω v → w ∈ Submodule.span ℝ (aux_sym_152 '' U)

def AuxNs4974 : Prop := subgroupComplexDef_15 fun {g _ _} X => ∀ (U : Submodule ℚ (aux_sym_9092 (Fin g))) (ν : ℕ), U ≠ ⊤ → ν ≠ 0 →
  matrixSubmoduleComplexDef X.Ω U → ∃ r ≠ 0, Even r ∧ ∃ F ≠ 0, AuxNs3529 X.Ω X.lattice (r ^ 2) F ∧
    ∀ x, ∀ v ∈ Submodule.span ℝ (aux_sym_152 '' U), ν • x - v ∈ X.auxDef_170 → F x = 0

def AuxNs2341 {g k Γ} (X : AuxNs3983 g k Γ) (S : Set (V (Fin g))) : Prop :=
  ∀ r ≠ 0, Even r → ∀ F, AuxNs3529 X.Ω X.lattice (r ^ 2) F → (∀ x ∈ S, F x = 0) → F = 0

def AuxNs96 : Prop := subgroupComplexDef_15 fun {g _ Γ} X => ∀ a (ν : ℕ), g ≠ 0 → ν ≠ 0 →
  AuxNs2341 X (.range fun ρ : Hom X X => ρ.real a) → ν • a ∉ X.auxDef_170 ∧ ∀ g' k' (Y : AuxNs3983 g' k' Γ)
    (φ : Hom Y X) b, ν • a - φ.real b ∈ X.auxDef_170 → ∀ S, Y.ringHomPrimeComplexDef_3 S → X.ringHomPrimeComplexDef_3 S

def AuxNs2684 : Prop := subgroupComplexDef_15 fun {g _ Γ} X => ∀ G (W : AuxNs3983 G 1 Γ) (ψ : Hom X W) (χ : Hom W X) g' k'
  (Y : AuxNs3983 g' k' Γ) (φ : Hom Y W) a b (ν : ℕ), ψ.AuxNs437 → (∀ x, χ.real (ψ.real x) = x) → φ.AuxNs437 →
  ν ≠ 0 → AuxNs2341 X (.range fun j : ℤ => j • a) → ν • ψ.real a - φ.real b ∈ W.auxDef_170 →
    ∃ (N : Matrix (Fin g') (Fin g) ℂ) (Q : Matrix (Fin g) (Fin g') ℂ), Q * N = k' • 1 ∧
      (∀ x ∈ X.auxDef_170, ∃ l, N *ᵥ aux_sym_5201 X.Ω x = aux_sym_5201 Y.Ω (aux_sym_5846 l)) ∧
        ∀ l, ∃ x ∈ X.auxDef_170, Q *ᵥ aux_sym_5201 Y.Ω (aux_sym_5846 l) = aux_sym_5201 X.Ω x

abbrev numberFieldRingHomAlgHomDef_18 (p : ∀ {K : AuxStruct297} [NumberField K] {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {m : ℕ}, AuxNs6103 A.X (Fin m) →
    ((Fin (dim A) → ℂ) →+ aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014))) → Prop) : Prop :=
  ∀ (K : AuxStruct297) [NumberField K] (A : AuxNs4256 K) (e : aux_sym_4014 →+* ℂ) m (c : AuxNs6103 A.X (Fin m)) U (t : Fin (dim A) → _) u,
    RingHomComplexDerivStruct (U := U) t u → p (e := e) c u

def AuxNs6016 : Prop := numberFieldRingHomAlgHomDef_18 fun c u => ∃ k, Nonempty (AuxNs6204 c u k)

def AuxNs6242 : Prop := numberFieldRingHomAlgHomDef_18 fun c u => ∀ k (Z : AuxNs6204 c u k), ∃ X, Z.AuxNs3158 X

def AuxNs1616 : Prop := numberFieldRingHomAlgHomDef_18 fun c u => ∀ k (Z : AuxNs6204 c u k) X, Z.AuxNs3158 X →
  X.AuxNs5205 2 Z.aux_decl_263 ∧ (∀ a, ∃ i, Z.aux_decl_263 i a ≠ 0) ∧ ∀ σ a a', X.auxDef_8468 σ a a' ↔ Z.AuxNs3684 σ.1 a a'

def AuxNs792 : Prop := numberFieldRingHomAlgHomDef_18 fun {K _ A e m} c u => ∀ k (Z : AuxNs6204 c u k) X (P : aux_sym_3628 A (RingHom.id K)),
  Z.AuxNs3158 X → ∃ a, X.AuxNs5938 a ∧ ∀ j : ℤ, Z.auxDef_14182 (j • P) (j • a) ∧ (j • a ∈ X.auxDef_170 ↔ j • P = 0) ∧
    ∀ y y' : Fin m → K, c.AuxNs2941 (j • P).aux_decl_92 y → c.AuxNs2941 (-(j • P)).aux_decl_92 y' → ∃ w,
      AuxNs352 (e.comp (algebraMap K aux_sym_4014)) w (Z.aux_decl_263 · (j • a)) ∧ logHeight w = 2 * (logHeight y + logHeight y')

def AuxNs6780 : Prop := numberFieldRingHomAlgHomDef_18 fun {K _ A _ _} c u => ∀ k (Z : AuxNs6204 c u k) X (α : Type)
  (P : α → aux_sym_3628 A (RingHom.id K)) (a : α → _), Z.AuxNs3158 X → (∀ j, Z.auxDef_14182 (P j) (a j)) →
    (∀ O : A.X.left.Opens, (O : Set A.X.left).Nonempty → ∃ j, ⊤ ≤ (P j).aux_decl_92 ⁻¹ᵁ O) → AuxNs2341 X (.range a)

def AuxNs1231 : Prop := numberFieldRingHomAlgHomDef_18 fun {_ _ A _ _} c u => ∀ k (Z : AuxNs6204 c u k) X
  (f : Grp.mk A.X ⟶ Grp.mk A.X), Z.AuxNs3158 X →
    ∃ ρ : Hom X X, ∀ a, (Z.cover (ρ.real a)).hom = (Z.cover a).hom ≫ f.hom.hom

def AuxNs5974 : Prop := numberFieldRingHomAlgHomDef_18 fun {K _ A _ _} c u => ∀ k (Z : AuxNs6204 c u k) X S (w : AuxNs5604 K), Z.AuxNs3158 X →
  X.ringHomPrimeComplexDef_3 S → (∀ p ∈ S, p.Prime → (p : 𝓞 K) ∉ w.asIdeal) → AuxNs6688 A w

def AuxNs6857 : Prop := ∀ g (Ω : AuxNs4536.AuxNs1421 g) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) y,
  AuxNs352 i y (aux_sym_1156 8 Ω.1) → AuxNs4536.numberFieldFinrankRingHomDef_10 Ω (128 * finrank ℚ L) (128 * logHeight y)

def AuxNs560 : Prop := ∀ (g N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (L : Type) [Field L] [NumberField L]
  (i : L →+* ℂ) (y : ℕ → aux_sym_6119 (Fin g) N → L), aux_sym_4990 Ω → N ≠ 0 → 4 ∣ N → (∀ j, AuxNs352 i (y j) (aux_sym_296 N Ω (j • a))) →
    ∃ η : ℝ, Filter.Tendsto (fun j : ℕ => logHeight (y j) / j ^ 2) Filter.atTop (nhds η)

open AuxNs4536 in
def AuxNs3439 : Prop := ∀ e C, aux_sym_6479 e C → auxDef_5716 (auxDef_450 e C) ∧ idealLogFinsetDef_3 (auxDef_450 e C) ∧
  auxDef_8407 (auxDef_450 e C) ∧
    ∀ c, AuxNs4536.AuxNs403 c → logDef_93 fun g d => auxDef_450 e C g d * (c (g, d, 1) + 1)

def AuxNs6858 : Prop := ∀ e C : ℕ → ℕ → ℕ, (Computable₂ e → Computable₂ C → Computable₂ (auxDef_450 e C)) ∧
  ∀ G, aux_sym_223.aux_sym_8606 G → (∀ t n, e t n ≤ G (t + n)) → (∀ t n, C t n ≤ G (t + n)) →
    ∀ g d, auxDef_450 e C g d ≤ aux_sym_223.aux_sym_1727^[3] G (g + d)

open AuxNs4536 in
def auxDef_185 : Prop := ∀ c c' : ℕ → ℕ → ℕ, (∀ g d, c g d ≤ c' g d) → (auxDef_5716 c → auxDef_5716 c') ∧
  (idealLogFinsetDef_3 c → idealLogFinsetDef_3 c') ∧ (auxDef_8407 c → auxDef_8407 c') ∧
    (logDef_93 c → logDef_93 c')

def auxDef_255 : Prop := AuxNs4536.AuxNs1812 ∧ AuxNs3439 ∧ AuxNs6858 ∧ auxDef_185

end AuxNs4304.AuxNs98
