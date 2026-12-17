import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix3
import Proofs.NumberField.NumberFieldMatrixLinearMapInjective2

namespace AuxNs4304

open AuxNs2092.K Matrix SchemeGaloisNs NumberField MvPolynomial

def AuxNs4983 (ζ : aux_sym_4014) {g N M s : ℕ} (w : aux_sym_6119 (Fin g) s → aux_sym_6119 (Fin g) N → aux_sym_4014) : Prop := ∃ (e : aux_sym_4014 →+* ℂ) (Ω : _) (κ : ℂ),
  e ζ = ex (1 / M ^ 2) ∧ aux_sym_4990 Ω ∧ κ ≠ 0 ∧ ∀ l b, aux_sym_296 N Ω (aux_decl_185 M (aux_sym_6445.up l)) b = κ * e (w l b)

abbrev auxDef_13180 (g k : ℕ) : Type := aux_sym_6119 (Fin g) (16 * k * aux_sym_608 g k)

def auxDef_4401 (g q d : ℕ) : ℕ := auxDef_1742 g (16 * q) * d + 8 * d + d * d + 1

namespace AuxNs5881
variable {g k m m' : ℕ} (c : AuxNs5881 g k m) (c' : AuxNs5881 g k m')

structure AuxNs3805 (ζ : aux_sym_4014) (q R : ℕ) : Prop where
  dvd : q * q * R.factorial ∣ k
  exponent : ∀ a, (∃ t, aux_sym_6445.up a = q • t) → a ∈ c.classes
  table : AuxNs4983 ζ (M := aux_sym_608 g k) c.table

def AuxNs2020 (q d : ℕ) (S : Set (auxDef_13180 g k × auxDef_13180 g k)) : Prop :=
  (∀ l, (∃ t, aux_sym_6445.up l = q • t) → ∃ l', (l, l') ∈ S) ∧ ∃ G : Fin m' → (Fin d → Fin m) → aux_sym_4014,
    (∃ i, ∑ μ, G i μ * ∏ t, c.origin (μ t) ≠ 0) ∧ ∀ p ∈ S, ∀ i j,
      (∑ μ, G i μ * ∏ t, c.value (μ t) p.1) * c'.value j p.2 = (∑ μ, G j μ * ∏ t, c.value (μ t) p.1) * c'.value i p.2

def aux_sym_9908 (s : RingAut aux_sym_4014) (l l' : auxDef_13180 g k) : Prop :=
  ∀ i j, s (c.value i l) * c.value j l' = s (c.value j l) * c.value i l'

structure AuxNs442 (K : AuxStruct297) (q d : ℕ) (S : Set (auxDef_13180 g k × auxDef_13180 g k)) : Prop where
  zero : ∃ p ∈ S, aux_sym_6445.up p.1 = 0 ∧ aux_sym_6445.up p.2 = 0
  double : ∀ p ∈ S, ∃ p' ∈ S, (∃ t, aux_sym_6445.up p'.1 = 2 • (aux_sym_6445.up p.1 + (8 * k * aux_sym_608 g k) • t)) ∧
    ∃ t, aux_sym_6445.up p'.2 = 2 • (aux_sym_6445.up p.2 + (8 * k * aux_sym_608 g k) • t)
  aux_sym_940 : ∀ s : AuxNs181 K, ∀ p ∈ S, ∃ p' ∈ S, c.aux_sym_9908 s.1 p.1 p'.1 ∧ c'.aux_sym_9908 s.1 p.2 p'.2
  forward : c.AuxNs2020 c' q d S
  backward : c'.AuxNs2020 c q d (Prod.swap ⁻¹' S)

def aux_decl_673 (K : AuxStruct297) (q d : ℕ) : Prop := ∃ S, c.AuxNs442 c' K q d S

end AuxNs5881

def numberFieldDef_168 : Prop := ∀ (K : AuxStruct297) [NumberField K] n n' g k m m' q d ζ (c : AuxNs5881 g k m)
  (c' : AuxNs5881 g k m') (A B : AuxNs4256 K), c.AuxNs91 K n → c'.AuxNs91 K n' → c.AuxNs3805 ζ q (auxDef_4401 g q d) →
    c'.AuxNs3805 ζ q (auxDef_4401 g q d) → c.AuxNs566 A → c'.AuxNs566 B → c.aux_decl_673 c' K q d → AuxNs6453 A B

variable (β : ℕ → ℕ)

def AuxNs2785 (H : ℕ → ℕ → ℕ) : Prop := ∀ n k, numberFieldFinrankRingHomDef_20 (β n) n fun {K A e g} F =>
  ∀ (B : AuxNs4256 K) (F' : AuxNs4899 B e g) χ E E', AuxNs947 χ → AuxNs1974 F.complex E k.factorial →
    AuxNs1974 F'.complex E' k.factorial → (∀ s, AuxNs3118 (F.law s) (χ s) E E) →
    (∀ s, AuxNs3118 (F'.law s) (χ s) E' E') → AuxNs6453 A B → ∃ a : Matrix (AuxNs257 g) (AuxNs257 g) ℤ, IsUnit a ∧
      AuxNs246 F.complex F'.complex a ∧ (∀ s, AuxNs2408 (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (H n k • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef ∧
          (F.complexᵀ * (H n k • (aᵀ * E' * a) - E).map ((↑) : ℤ → ℝ)).PosSemidef

def numberFieldFinrankDef_7 (D : ℕ → ℕ → ℕ) : Prop := ∀ (K : AuxStruct297) [NumberField K] n r r' g k m m' q R ζ (c : AuxNs5881 g k m)
  (c' : AuxNs5881 g k m') (A B : AuxNs4256 K), Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → g ≤ β n →
    auxDef_3244 (β n) n A → c.AuxNs91 K r → c'.AuxNs91 K r' → c.AuxNs3805 ζ q R → c'.AuxNs3805 ζ q R → c.AuxNs566 A → c'.AuxNs566 B →
      AuxNs6453 A B → c.aux_decl_673 c' K q (D n q)

def numberFieldFinrankDef_71 (q : ℕ → ℕ) (H : ℕ → ℕ → ℕ) : Prop := ∀ (K : AuxStruct297) [NumberField K] n (A : AuxNs4256 K) k R ζ, 2 ≤ n →
  Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → auxDef_3244 (β n) n A → k ≠ 0 →
    q n * q n * R.factorial ∣ k → IsPrimitiveRoot ζ (2 * aux_sym_608 (dim A) k ^ 2) →
      ∃ m, ∃ c : AuxNs5881 (dim A) k m, c.AuxNs91 K n ∧ c.aux_sym_270 (H n k) ∧ c.AuxNs566 A ∧ c.AuxNs3805 ζ (q n) R

structure AuxNs852 (g q m : ℕ) (C : Type) [AddCommGroup C] (Γ : Subgroup (RingAut ℂ)) where
  cover : aux_sym_280 g q C ⊥
  ψ : Fin m → V (Fin g) → ℂ
  action : Γ →* Module.End ℤ C
  aux_sym_2293 : cover.AuxNs3886 ψ
  conjugate : ∀ σ a a', action σ (cover.map a) = cover.map a' →
    ∃ c : ℂ, ∀ i, σ.1 (ψ i (16 • a)) = c * ψ i (16 • a')

namespace AuxNs852
variable {g q k m m' : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C'] {Γ : Subgroup (RingAut ℂ)}
  (Y : AuxNs852 g q m C Γ) (Y' : AuxNs852 g q m' C' Γ)

def aux_sym_9165 (a : V (Fin g)) (i : Fin m) : ℂ := Y.ψ i (16 • a)

def AuxNs1323 (e : aux_sym_4014 →+* ℂ) (c : AuxNs5881 g k m) : Prop :=
  ∀ i l, Y.ψ i (aux_decl_185 (aux_sym_608 g k) (aux_sym_6445.up l)) = e (c.value i l)

structure AuxNs6401 (U : V (Fin g) →ₗ[ℝ] V (Fin g)) : Prop where
  linear : ∃ T : Matrix (Fin g) (Fin g) ℂ, ∀ a, aux_sym_5201 Y'.cover.Ω (U a) = T *ᵥ aux_sym_5201 Y.cover.Ω a
  kernel : ∀ a, Y.cover.map a = 0 → Y'.cover.map (U a) = 0
  action : ∀ σ (n : ℕ) a a', n ≠ 0 → Y.cover.map (n • a) = 0 → Y.action σ (Y.cover.map a) = Y.cover.map a' →
    Y'.action σ (Y'.cover.map (U a)) = Y'.cover.map (U a')

def auxDef_8468 (d : ℕ) (S : Set (C × C')) (G : Fin m' → MvPolynomial (Fin m) ℂ) : Prop :=
  (∀ i, (G i).IsHomogeneous d) ∧ (∃ i, eval (Y.aux_sym_9165 0) (G i) ≠ 0) ∧
    ∀ a a', (Y.cover.map a, Y'.cover.map a') ∈ S → ∃ c : ℂ, ∀ i, eval (Y.aux_sym_9165 a) (G i) = c * Y'.aux_sym_9165 a' i

def IsDense (R : ℕ) (S : Set C) : Prop := ∀ r ≤ R, ∀ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous r →
  (∀ a, Y.cover.map a ∈ S → eval (Y.aux_sym_9165 a) Q = 0) → ∀ a, eval (Y.aux_sym_9165 a) Q = 0

structure AuxNs1349 (d : ℕ) (S : Set (C × C')) : Prop where
  zero : 0 ∈ S
  double : ∀ p ∈ S, 2 • p ∈ S
  aux_sym_940 : ∀ σ, ∀ p ∈ S, (Y.action σ p.1, Y'.action σ p.2) ∈ S
  dense : Y.IsDense (auxDef_4401 g q d) (Prod.fst '' S)
  aux_sym_9975 : ∃ G, Y.auxDef_8468 Y' d S G

def aux_sym_38 (U : V (Fin g) →ₗ[ℝ] V (Fin g)) : Set (C × C') := Set.range fun a => (Y.cover.map a, Y'.cover.map (U a))

end AuxNs852

variable {K : AuxStruct297} {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {g q m : ℕ} (F : AuxNs4899 A e g)

def AuxNs4899.AuxNs3886 (Y : AuxNs852 g q m (aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014))) (aux_sym_34 (e '' K))) : Prop :=
  (∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ a, Y.cover.map a = F.exp (N *ᵥ aux_sym_5201 Y.cover.Ω a)) ∧
    ∀ σ P, (Y.action σ P).aux_decl_92 = CategoryTheory.CategoryStruct.comp (schemeRingHomDef_27 (σ.1 : ℂ →+* ℂ)) P.aux_decl_92

structure AuxNs4899.AuxNs2025 (Ω N : Matrix (Fin g) (Fin g) ℂ) (T : (AuxNs257 g → ℝ) ≃ₗ[ℝ] V (Fin g))
    (E : Matrix (AuxNs257 g) (AuxNs257 g) ℤ) : Prop where
  linear : ∀ x, N *ᵥ aux_sym_5201 Ω (T x) = F.period *ᵥ fun i => (x i : ℂ)
  integral : ∀ x : AuxNs257 g → ℤ, ∃ l, T (fun i => x i) = aux_sym_5846 l
  form : ∀ x y, sym (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y

end AuxNs4304
