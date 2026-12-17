import Proofs.NumberField.NumberFieldPlaceMvpoly91
import Proofs.NumberField.NumberFieldPlaceMvpoly72
import Proofs.WittVector.WittNumberFieldMvpoly23
import Proofs.WittVector.WittMvpolyMatrix33

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat.One
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 Module IsDedekindDomain
open aux_sym_5167.AuxNs477 aux_sym_5167.AuxNs477.AuxNs306
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

abbrev aux_sym_371 (r : ℕ) : Type := Fin 3 × Option (Fin (r ^ 2))
abbrev AuxNs4792 (r : ℕ) : Type := Fin 2 ⊕ aux_sym_371 r × Fin 3
def aux_sym_196 : Fin 3 → ℤ := ![0, 1, -1]
def aux_sym_215 {R : Type} [CommRing R] (j : Fin 3) (a b : R) : R := b - aux_sym_196 j * a
namespace aux_sym_371
variable {r : ℕ} (f : aux_sym_371 r)
def e : ℕ := f.2.elim r (· + 1)
def aux_sym_257 : Fin 3 → ℕ := f.2.elim ![1, 2, r + 1] fun _ => ![4, 8 * f.e + 9, 12 * f.e + 8]
def aux_sym_282 : MvPolynomial (AuxNs4792 r) ℤ :=
  X (.inr (f, 2)) * aux_sym_215 f.1 (X (.inl 0)) (X (.inl 1)) - X (.inr (f, 0)) ^ f.e * X (.inr (f, 1))
def aux_sym_5421 (s l m : ℕ) : ℕ := aux_sym_4230 m * ((f.e - 1) * l - s * f.e) - (f.e + m + 1)
end aux_sym_371
def aux_sym_257 (r : ℕ) : AuxNs4792 r → ℕ := Sum.elim (fun _ => 1) fun x => x.1.aux_sym_257 x.2
structure AuxNs311 {F : Type} [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) : Prop where
  eq : 2 * x * b = (b - a : 𝓞 F) ∧ ∀ j, aux_sym_215 j a b ≠ 0
  mem : Δ ∣ a ∧ Δ ∣ b ∧ Δ ≠ 0 ∧ 32 * (aux_sym_2211 Δ + Real.log (3 * finrankExpDef F)) ≤ θ
  le : aux_sym_2211 a ≤ θ ∧ ∀ j, aux_sym_2211 (aux_sym_215 j a b) ≤ θ
  ge : ∀ v : InfinitePlace F, Real.exp (θ - 5) ≤ max (v a) (v b)
def AuxNs5708 {F : Type} [Field F] [NumberField F] {r : ℕ} (f : aux_sym_371 r) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) (t : Fin 3 → 𝓞 F) :
    Prop := (∀ i, t i ≠ 0 ∧ Δ ∣ t i ∧ aux_sym_2211 (t i) ≤ f.aux_sym_257 i * θ) ∧ t 2 * aux_sym_215 f.1 a b = t 0 ^ f.e * t 1

def AuxNs1535 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (f : aux_sym_371 r) (P : AuxStruct4 (aux_sym_7932 p) (auxDef_2553 2 (m + 1))), 1 ≤ r →
  4 * (r ^ 2 + 2) * auxDef_12073 s l m + 1 ≤ k → P ∈ wittSubmoduleIInfDef p (aux_sym_7932 p) m (fun j => (aux_sym_196 j : AuxNs265 p)) (r ^ 2) l (aux_sym_4230 m) s →
  AuxNs562 p (m + 1) k aux_sym_371.aux_sym_282 (aux_sym_257 r) (X (.inr (f, 2)) ^ auxDef_12073 s l m)
    (fun _ : Unit => X (.inr (f, 0)) ^ f.aux_sym_5421 s l m) (fun _ => f.aux_sym_5421 s l m * f.aux_sym_257 0) Finset.univ
    (auxDef_79 s l m + auxDef_12073 s l m * f.aux_sym_257 2)
    (ev (aux_sym_7932 p) (auxDef_2553 2 (m + 1)) (fun i => aux_sym_3790 p (fun _ : AuxNs4792 r => m + 1) (aux_sym_7932 p) (.inl i)) P)
def AuxNs122 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (ν : ℝ), x ≠ 0 → x ≠ 1 → Δ ≠ 0 →
  4 * (aux_sym_2211 Δ + Real.log (3 * finrankExpDef F)) ≤ ν → 8 * ν ≤ aux_sym_4157.ht x → ∃ a b, AuxNs311 x Δ (aux_sym_4157.ht x + ν) a b ∧
    Real.log (Ideal.absNorm (Ideal.span {a, b})) ≤ finrank ℚ F * (ν + 1)
def numberFieldFinsetDef_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (f : aux_sym_371 r)
  (S : Finset (HeightOneSpectrum (𝓞 F))) (y : HeightOneSpectrum (𝓞 F) → ℕ), AuxNs311 x Δ θ a b → f.2.isSome →
  (∀ v ∈ S, 0 < y v ∧ aux_sym_61 v Δ ≤ y v ∧ f.e * y v ≤ aux_sym_61 v (aux_sym_215 f.1 a b)) →
  ∃ t, AuxNs5708 f Δ θ a b t ∧ ∀ v ∈ S, aux_sym_61 v (t 0) = y v ∧ aux_sym_61 v (t 2) = aux_sym_61 v Δ
def AuxNs1942 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (j : Fin 3),
  2 ≤ r → 4 * r ≤ θ → AuxNs311 x Δ θ a b → ∃ t, AuxNs5708 ((j, none) : aux_sym_371 r) Δ θ a b t ∧ ∀ v : InfinitePlace F,
    r * Real.log (v (t 0)) ≤ (r - 1) * θ + Real.log (v ((aux_sym_215 j a b : 𝓞 F) : F)) ∧ (r + 1) * θ - 2 * r ≤ Real.log (v (t 2))
def AuxNs788 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F), AuxNs311 x Δ θ a b →
  ∃ (S : Finset (HeightOneSpectrum (𝓞 F))) (j : HeightOneSpectrum (𝓞 F) → Fin 3) (j' : InfinitePlace F → Fin 3),
    let G := ∑ v ∈ S, aux_sym_61 v (aux_sym_215 (j v) a b) * aux_sym_127 v +
      ∑ v : InfinitePlace F, v.mult * (θ - Real.log (v ((aux_sym_215 (j' v) a b : 𝓞 F) : F)))
    finrank ℚ F * (3 * aux_sym_4157.ht x - 20) ≤ G ∧ G ≤ finrank ℚ F * (3 * θ) ∧
    ∑ v ∈ S, aux_sym_127 v ≤ finrank ℚ F * aux_sym_4157.finrankIdealLogDef_6 x ∧ ∑ v ∈ S, aux_sym_61 v Δ * aux_sym_127 v ≤ finrank ℚ F * aux_sym_2211 Δ

def aux_sym_5647 (t : ℕ) : ℕ := auxDef_4097 3 t
def aux_decl_250 (t : ℕ) : ℕ := auxDef_3824 (auxDef_10092 3) 3 t
def order (t : ℕ) : ℕ := auxDef_9730 3 (aux_decl_250 t) + 1
def aux_decl_297 (t : ℕ) : ℕ := max (10 * aux_sym_5647 t ^ 2) (order t)
def aux_sym_327 (t : ℕ) : ℕ :=
  20 * aux_sym_5647 t ^ 2 * auxDef_12073 (auxDef_10092 3) (aux_decl_250 t) (auxDef_9730 3 (aux_decl_250 t)) + auxDef_9187 3 (aux_decl_250 t)
def aux_sym_177 (t : ℕ) : ℕ := aux_sym_5647 t * (aux_sym_5647 t ^ 2 + order t)
def auxDef_868 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (t : ℕ), x ≠ 0 → x ≠ 1 →
  aux_sym_177 t * numberFieldFinrankLogDef_47 (order t) F ≤ aux_sym_4157.ht x → aux_sym_4157.finrankIdealLogDef_6 x ≤ (1 - 1 / (t + 1)) * aux_sym_4157.ht x →
  ∃ c : aux_sym_280 F (order t) (aux_sym_327 t) (AuxNs4792 (aux_sym_5647 t)) (aux_sym_371 (aux_sym_5647 t)) (aux_sym_371 (aux_sym_5647 t)) Unit,
    aux_sym_4157.ht x ≤ c.θ ∧ c.aux_decl_869 .inl ∧ ∀ (p : ℕ) [Fact p.Prime], aux_sym_327 t < p →
      ∃ (h : MvPolynomial (Fin 2) (aux_sym_7932 p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ aux_sym_327 t ∧
        aux_sym_2528 p (fun _ : AuxNs4792 (aux_sym_5647 t) => order t) (aux_sym_7932 p) (rename .inl h) ∈
          Submodule.span (aux_sym_7932 p) {P | c.auxDef_11207 p P} * submoduleDef_45 p _ (aux_sym_7932 p) 1 (aux_sym_327 t)
def auxDef_1331 (t : ℕ) : ℕ := 40 * order (t + 1) ^ 3 * aux_sym_177 (t + 1)

def auxDef_11073 : Prop := numberFieldPlaceProdDef_3 → AuxNs122
def AuxNs6836 : Prop := AuxNs21.AuxNs770 → numberFieldFinsetDef_6
def auxDef_9954 : Prop := numberFieldPlaceProdDef_3 → AuxNs1942
def AuxNs2294 : Prop := numberFieldLogDef_26 → AuxNs122 → numberFieldFinsetDef_6 → AuxNs1942 → AuxNs788 → AuxNs1535 →
  auxDef_4770 3 (auxDef_10092 3) (auxDef_9730 3) (auxDef_9187 3) → auxDef_868
def AuxNs3610 : Prop := auxDef_868 → ∀ (E : ℕ → ℕ) (C : ℕ → ℕ → ℕ), (∀ t, 2 ≤ E t) →
  (∀ t, numberFieldMvpolyFinrankDef_119 (E t) (order (t + 1)) (aux_decl_297 (t + 1)) (C t)) →
  SlopeOneWithInternal auxDef_1331 (fun t => C t (aux_sym_327 (t + 1)) + auxDef_1331 t) E
def AuxNs6109 : Prop := ∀ t, auxDef_1331 t ≤ 2 ^ (2 ^ 13 * (t + 2))

end aux_sym_5167.Flat.One
