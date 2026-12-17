import Proofs.WittVector.WittMvpolySubmodule66
import Proofs.NumberField.NumberFieldPlaceMvpolyMem5
import Proofs.NumberField.NumberFieldFinrankLog20

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat.AuxNs21
open MvPolynomial NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 Module IsDedekindDomain

section Defs
variable {F : Type} [Field F] [NumberField F]
def auxDef_8222 (v : HeightOneSpectrum (𝓞 F)) : ℕ := multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F))
structure AuxNs311 (x : F) (θ : ℝ) (a b : 𝓞 F) : Prop where
  eq : x * ((a + b : 𝓞 F) : F) = a ∧ a * b * (a + b) ≠ 0
  mem : a ∈ numberFieldIdealDef_3 F ∧ b ∈ numberFieldIdealDef_3 F
  le : aux_sym_2211 a ≤ θ ∧ aux_sym_2211 b ≤ θ ∧ aux_sym_2211 (a + b) ≤ θ ∧ numberFieldFinrankLogDef_47 2 F ≤ θ
  ge : ∀ v : InfinitePlace F, Real.exp (θ - 3) ≤ max (v a) (v b)
def aux_decl_682 {r : ℕ} (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) : AuxNs4792 r → 𝓞 F := Sum.elim ![a, b] fun x => t x.2
structure AuxNs5708 {r : ℕ} (f : aux_sym_371 r) (θ : ℝ) (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) : Prop where
  flat : t 3 = 1 ∧ ∀ i, auxDef_11231 2 (t i) ∧ aux_sym_2211 (t i) ≤ f.aux_sym_257 i * θ
  rel : aeval (aux_decl_682 a b t) f.aux_sym_282 = 0
  form : ∀ s, aeval (aux_decl_682 a b t) (f.aux_sym_198 s) ≠ 0 ∧ aux_sym_2211 (aeval (aux_decl_682 a b t) (f.aux_sym_198 s)) ≤ f.auxDef_5871 s * θ
def aevalDef_31 {r : ℕ} (f : aux_sym_371 r) (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) (s : Fin 6) : ℝ :=
  aux_sym_61 v (aeval (aux_decl_682 a b t) (f.aux_sym_198 s))
def placeLogAevalDef {r : ℕ} (f : aux_sym_371 r) (θ : ℝ) (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) (v : InfinitePlace F) (s : Fin 6) : ℝ :=
  f.auxDef_5871 s * θ - Real.log (v ((aeval (aux_decl_682 a b t) (f.aux_sym_198 s) : 𝓞 F) : F))
end Defs
def AuxNs1035 {r : ℕ} (f : aux_sym_371 r) (m δ y : ℕ) : Prop := f.isLeft ∧ δ + 1 ≤ f.e * y ∧ y ≤ max m (δ + 1) ∧
  if f.shift then m = 0 ∧ f.e = δ + 1 ∧ f.k = 1 ∧ y = 1 else f.k * y ≤ m
def aux_sym_7170 {r : ℕ} (f : aux_sym_371 r) (m δ y : ℕ) : ℕ := if f.shift then δ else max (f.e * y) (δ + 1 + m - f.k * y)

def AuxNs122 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  ∃ a b, AuxNs311 x (aux_sym_4157.ht x + numberFieldFinrankLogDef_47 2 F) a b
def AuxNs6374 : Prop := ∀ (r m δ : ℕ) (j : Fin 3), 2 ≤ r → ∃ (f : aux_sym_371 r) (y : ℕ), f.aux_sym_288 = j ∧ AuxNs1035 f m δ y ∧
  r * aux_sym_7170 f m δ y ≤ r * min m 1 + (r + 2) * δ + m
def AuxNs770 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
  (c : HeightOneSpectrum (𝓞 F) → 𝓞 F) (e : HeightOneSpectrum (𝓞 F) → ℕ) (I : Ideal (𝓞 F)) (η : F) (ν : ℝ), I ≠ ⊥ →
  ∑ v ∈ S, e v * aux_sym_127 v + Real.log (Ideal.absNorm I) + ∑ v : InfinitePlace F, v.mult * Real.posLog (v η) ≤ finrank ℚ F * ν →
  ∃ z : 𝓞 F, z ≠ 0 ∧ (∀ v ∈ S, z - c v ∈ v.asIdeal ^ e v) ∧ (∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ I → z ∈ v.asIdeal ^ j) ∧
    ∀ v : InfinitePlace F, v z * max 1 (v η) ≤ 3 * finrankExpDef F * Real.exp ν
def numberFieldFinsetDef_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (f : aux_sym_371 r)
  (S : Finset (HeightOneSpectrum (𝓞 F))) (m y : HeightOneSpectrum (𝓞 F) → ℕ), AuxNs311 x θ a b → f.isLeft →
  (∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ aux_sym_61 v (![a, b, a + b] f.aux_sym_288) = aux_sym_61 v (![b, a, a] f.aux_sym_288) + m v ∧
    AuxNs1035 f (m v) (auxDef_8222 v) (y v)) → ∃ t, AuxNs5708 f θ a b t ∧ ∀ v ∈ S,
    f.AuxStruct289 (aevalDef_31 f a b t v) (aevalDef_31 f a b t v 0 + aevalDef_31 f a b t v 1 - aux_sym_7170 f (m v) (auxDef_8222 v) (y v)) ∧
    ∑ s, aevalDef_31 f a b t v s ≤ 6 * aux_sym_61 v (a * b * (a + b)) + 3 * aux_sym_7170 f (m v) (auxDef_8222 v) (y v)
def AuxNs1942 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (j : Fin 3), 2 ≤ r →
  4 * r ≤ θ → AuxNs311 x θ a b → ∃ t, AuxNs5708 (.inr j : aux_sym_371 r) θ a b t ∧ ∀ v : InfinitePlace F,
    (∀ i, v ((![a, b, a + b] j : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F)) →
    let o := placeLogAevalDef (.inr j : aux_sym_371 r) θ a b t v
    aux_sym_371.AuxStruct289 (.inr j : aux_sym_371 r) o (o 0 + o 1 - (o 0 / r + 6 * r)) ∧ o 1 ≤ 4 ∧ ∑ s, o s ≤ 3 * o 0 + 20 * r
def AuxNs788 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F)
  (S : Finset (HeightOneSpectrum (𝓞 F))) (j : HeightOneSpectrum (𝓞 F) → Fin 3) (m : HeightOneSpectrum (𝓞 F) → ℕ)
  (j' : InfinitePlace F → Fin 3), AuxNs311 x θ a b → (∀ v, v ∈ S ↔ a * b * (a + b) ∈ v.asIdeal) →
  (∀ v ∈ S, (∀ i, aux_sym_61 v (![a, b, a + b] i) ≤ aux_sym_61 v (![a, b, a + b] (j v))) ∧
    aux_sym_61 v (![a, b, a + b] (j v)) = aux_sym_61 v (![b, a, a] (j v)) + m v) →
  (∀ (v : InfinitePlace F) i, v ((![a, b, a + b] (j' v) : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F)) →
  let P := ∑ v : InfinitePlace F, v.mult * (θ - Real.log (v ((![a, b, a + b] (j' v) : 𝓞 F) : F)))
  finrank ℚ F * (θ - aux_sym_4157.ht x - 4) ≤ ∑ v ∈ S, aux_sym_61 v (![b, a, a] (j v)) * aux_sym_127 v ∧
  finrank ℚ F * (3 * aux_sym_4157.ht x - 8) ≤ ∑ v ∈ S, m v * aux_sym_127 v + P ∧
  ∑ v ∈ S, aux_sym_61 v (a * b * (a + b)) * aux_sym_127 v + P ≤ finrank ℚ F * (3 * θ) ∧
  ∑ v ∈ S, (min (m v) 1 : ℕ) * aux_sym_127 v ≤ finrank ℚ F * aux_sym_4157.finrankIdealLogDef_6 x ∧
  ∑ v ∈ S, auxDef_8222 v * aux_sym_127 v ≤ finrank ℚ F * numberFieldFinrankLogDef_102 F

def aux_decl_196 (r : ℕ) : ℕ := 10 ^ 5 * r
def auxDef_10076 (r : ℕ) : ℕ := (aux_decl_196 r * auxDef_11620 r + 1) ^ 6
def auxDef_868 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ), 10 ≤ r →
  AuxNs311 x θ a b → θ ≤ 500 * aux_sym_4157.ht x → 40 * r ^ 2 ≤ aux_sym_4157.ht x →
  aux_sym_4157.finrankIdealLogDef_6 x + (1 + 2 / r) * numberFieldFinrankLogDef_102 F ≤ (1 / 2 - 4 / r) * aux_sym_4157.ht x →
  ∃ c : aux_sym_280 F 2 (auxDef_10076 r) (AuxNs4792 r) (aux_sym_371 r) (aux_sym_371 r) (Fin 6 → Fin (aux_decl_196 r * auxDef_11620 r + 1)),
    c.θ = θ ∧ (∀ i, c.z (.inl i) = ![a, b] i ∧ c.w (.inl i) = 1) ∧ ∀ (p : ℕ) [Fact p.Prime], auxDef_10076 r < p →
      ∀ (B A : Fin 3 → MvPolynomial (Fin 2) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)) (P : AuxNs1114 p 2 (AuxNs4792 r)), (∀ v, auxDef_9103 (B v) (A v)) →
      (∀ f : aux_sym_371 r, aux_sym_172 (B f.aux_sym_288) (A f.aux_sym_288) (symbol p 2 f.aux_decl_90) (symbol p 2 f.snd) = P) → c.auxDef_11207 p (P ^ aux_decl_196 r)
def aux_sym_5647 (t : ℕ) : ℕ := 30 * (t + 1)
def auxDef_2952 (C : ℕ → ℕ → ℕ) (t : ℕ) : ℕ := C (auxDef_10076 (aux_sym_5647 t)) (auxDef_10076 (aux_sym_5647 t)) + 40 * aux_sym_5647 t ^ 2

def auxDef_11073 : Prop := numberFieldPlaceProdDef_3 → AuxNs122
def auxDef_2882 : Prop := numberFieldPlaceProdDef_2 → AuxNs770
def AuxNs6836 : Prop := auxDef_5163 → AuxNs4999 → AuxNs2682 → AuxNs770 → numberFieldFinsetDef_6
def auxDef_9954 : Prop := auxDef_5163 → AuxNs4999 → AuxNs2682 → numberFieldPlaceProdDef_3 → AuxNs1942
def AuxNs2294 : Prop := AuxNs4999 → AuxNs2682 → AuxNs6374 → numberFieldFinsetDef_6 → AuxNs1942 → AuxNs788 → AuxNs4990 →
  AuxNs1782 → AuxNs3547 → auxDef_868
def AuxNs1009 : Prop := AuxNs1159 → AuxNs122 → auxDef_868 → AuxNs5881 → ∀ (E : ℕ) (C : ℕ → ℕ → ℕ), 2 ≤ E →
  (∀ a, 3 ≤ a → numberFieldFinrankRingHomDef_27 E 2 a (C a)) → SlopeTwoWithInternal (auxDef_2952 C) E

end aux_sym_5167.Flat.AuxNs21
