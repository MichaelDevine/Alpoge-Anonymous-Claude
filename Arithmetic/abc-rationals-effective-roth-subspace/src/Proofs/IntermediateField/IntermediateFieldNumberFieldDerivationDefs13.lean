import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation4
import Proofs.NumberField.NumberFieldMvpolyPoly50

noncomputable section
namespace aux_sym_4781.AuxNs4211
open aux_sym_5167 aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module WithZero aux_sym_5167.D

structure AuxStruct209 (Ω : Type) [Field Ω] [Algebra aux_sym_4014 Ω] where
  t : Ω
  transcendental : Transcendental aux_sym_4014 t
  finite : FiniteDimensional aux_sym_4014⟮t⟯ Ω
  d : Derivation aux_sym_4014 Ω Ω
  fld_1546 : d t = 1

namespace AuxStruct209
variable {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω] (C : AuxStruct209 Ω)

def aux_sym_327 : ℕ := finrank aux_sym_4014⟮C.t⟯ Ω
def Over (v : aux_sym_9762 Ω) (b : aux_sym_4014) (e : ℕ) : Prop :=
  0 < e ∧ v.1 (C.t - algebraMap aux_sym_4014 Ω b) = exp (-e : ℤ)
def expDef_19 : Prop := ∀ v : aux_sym_9762 Ω, 1 < v.1 C.t → v.1 C.t = exp (1 : ℤ)
def auxDef_5007 (s : Ω) : Prop := IsIntegral (Algebra.adjoin aux_sym_4014 {C.t}) s ∧ aux_sym_4014⟮C.t, s⟯ = ⊤ ∧
  ∀ v b e, C.Over v b e → 2 ≤ e → v.1 (C.d s) = exp (e - 1 : ℤ)
def aux_decl_178 (ρ : Ω) (N M : ℕ) (w : Ω) : Ω :=
  ((List.range N).flatMap fun e => (List.range M).map fun i => (e + 1, M - i)).foldl
    (fun u (p : ℕ × ℕ) => p.1 * ρ * C.d u + p.2 * C.d ρ * u) w
end AuxStruct209

section Model
variable {K : Type} [Field K] [NumberField K]

def AuxNs302 (P : (𝓞 K)[X][X]) (n : ℕ) (Λ : ℝ) : Prop :=
  P.natDegree ≤ n ∧ ∀ i, (P.coeff i).natDegree ≤ n ∧
  ∀ j, Real.log (max 1 (house (((P.coeff i).coeff j : 𝓞 K) : K))) ≤ Λ

def aux_sym_42 {L : Type} [Field L] (φ : K →+* L) (t y : L) (P : (𝓞 K)[X][X]) : L :=
  P.eval₂ (eval₂RingHom (φ.comp (algebraMap (𝓞 K) K)) t) y

variable (K) in
structure AuxNs400 (δ : ℕ) (Λ : ℝ) where
  g : (𝓞 K)[X][X]
  B : (𝓞 K)[X][X]
  Δ : (𝓞 K)[X]
  R : (𝓞 K)[X]
  monic : g.Monic
  degree : g.natDegree ≤ δ
  weight : ∀ i, (g.coeff i).natDegree ≤ δ * (g.natDegree - i)
  aux_sym_1393 : g ∣ B * derivative g - C Δ
  ne_zero : Δ ≠ 0
  separable : (R.map (algebraMap (𝓞 K) K)).Separable
  zeros : ∃ n, Δ.map (algebraMap (𝓞 K) K) ∣ R.map (algebraMap (𝓞 K) K) ^ n
  sized : AuxNs302 g (2 * δ ^ 3) Λ ∧ AuxNs302 B (2 * δ ^ 3) Λ ∧ AuxNs302 (C Δ) (2 * δ ^ 3) Λ ∧
      AuxNs302 (C R) (2 * δ ^ 3) Λ

def AuxNs400.AuxNs4317 {δ : ℕ} {Λ : ℝ} (M : AuxNs400 K δ Λ) (i : K →+* aux_sym_4014) {Ω : Type} [Field Ω]
    [Algebra aux_sym_4014 Ω] (C : AuxStruct209 Ω)
    (y : Ω) : Prop :=
  aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp i) C.t y M.g = 0 ∧ aux_sym_4014⟮C.t, y⟯ = ⊤ ∧ C.aux_sym_327 = M.g.natDegree
end Model

def auxDef_14189 : Prop := ∀ (Ω : Type) [Field Ω] [Algebra aux_sym_4014 Ω] (C : AuxStruct209 Ω),
  (∀ v : aux_sym_9762 Ω, v.1 C.t ≤ 1 → ∃ b e, C.Over v b e) ∧ (∀ v b e, C.Over v b e → e ≤ C.aux_sym_327) ∧
  (∀ b, {v | ∃ e, C.Over v b e}.encard ≤ C.aux_sym_327) ∧
  ∀ w : Ω, (∀ v : aux_sym_9762 Ω, v.1 C.t ≤ 1 → v.1 w ≤ 1) → IsIntegral (Algebra.adjoin aux_sym_4014 {C.t}) w

def auxDef_9075 : Prop := ∀ (Ω : Type) [Field Ω] [Algebra aux_sym_4014 Ω] (C : AuxStruct209 Ω) (v : aux_sym_9762 Ω)
    (b : aux_sym_4014) (e : ℕ) (j : ℤ)
  (w : Ω), C.Over v b e → v.1 w = exp (-j) → v.1
      (e * (C.t - algebraMap aux_sym_4014 Ω b) * C.d w - j * w) < v.1 w

def polyExpAevalDef : Prop := ∀ (Ω : Type) [Field Ω] [Algebra aux_sym_4014 Ω] (C : AuxStruct209 Ω) (v : aux_sym_9762 Ω) (b : aux_sym_4014)
    (e N M : ℕ)
  (R : aux_sym_4014[X]) (w : Ω), C.Over v b e → e ≤ N → R.eval b = 0 → (derivative R).eval b ≠ 0 →
    (v.1 w ≤ exp (M : ℤ) → v.1 (C.aux_decl_178 (aeval C.t R) N M w) ≤ 1) ∧
    (v.1 w ≤ 1 → v.1 (C.aux_decl_178 (aeval C.t R) N M w) = v.1 w)
def auxDef_4660 : Prop := auxDef_9075 → polyExpAevalDef

def AuxNs6724 : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ : ℝ) (M : AuxNs400 K δ Λ)
    (i : K →+* aux_sym_4014)
  (Ω : Type) [Field Ω] [Algebra aux_sym_4014 Ω] (C : AuxStruct209 Ω) (y : Ω) (v : aux_sym_9762 Ω) (b : aux_sym_4014) (e : ℕ),
      M.AuxNs4317 i C y →
    C.Over v b e → 2 ≤ e → aux_sym_42 i b 0 (.C M.Δ) = 0 ∧ ∃ c : Fin (2 * δ ^ 3 + 1) × Fin δ → aux_sym_4014,
      v.1 ((∑ p, c p • (C.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) / aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp i) C.t y
          (.C M.Δ)) = exp (-1 : ℤ)

def auxDef_85 : Prop := ∀ (Ω : Type) [Field Ω] [Algebra aux_sym_4014 Ω] (C : AuxStruct209 Ω) (g : ℕ) (s : Ω)
    (S : Finset aux_sym_4014), 2 ≤ g →
  AuxNs3968 Ω g → C.expDef_19 → C.auxDef_5007 s → (∀ v b e, C.Over v b e → 2 ≤ e → b ∈ S) →
    2 ≤ C.aux_sym_327 ∧ ∃ l ≤ S.card * C.aux_sym_327, ∀ A B : aux_sym_4014[X], B ≠ 0 →
      (Algebra.norm aux_sym_4014⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A →
          2 * C.aux_sym_327 < B.natDegree

def AuxNs3519 : Prop := ∀ (K : Type) [Field K] [NumberField K] (i : K →+* aux_sym_4014) (Ω : Type) [Field Ω]
    [Algebra aux_sym_4014 Ω]
  (C : AuxStruct209 Ω) (s : Ω) (a l : ℕ) (G : (AuxStruct153 K)[X]), 1 ≤ a → 2 ≤ C.aux_sym_327 → AuxNs781 a C.aux_sym_327 G →
      aux_sym_4014⟮C.t, s⟯ = ⊤ →
    G.eval₂ (MvPolynomial.eval₂Hom ((algebraMap aux_sym_4014 Ω).comp i) ![1, C.t]) s = 0 →
    (∀ A B : aux_sym_4014[X], B ≠ 0 → (Algebra.norm aux_sym_4014⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B =
        aeval C.t A →
      2 * C.aux_sym_327 < B.natDegree) →
    AuxStruct29 a C.aux_sym_327 G 0 (-1) (MvPolynomial.C (l : K) * MvPolynomial.X 0 ^ (a - 1))

def auxDef_520 : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* aux_sym_4014)
    (G : MvPolynomial (Fin 2) K)
  (H : ℝ), G.totalDegree ≤ δ → auxDef_9401 (MvPolynomial.map i G) → (∀ m, aux_sym_4157.ht (G.coeff m) ≤ H) →
    ∃ (M : AuxNs400 K δ ((δ * finrank ℚ K + 2) ^ 14 * (H + 1))) (Ω : Type) (_ : Field Ω)
        (_ : Algebra aux_sym_4014 Ω) (C : AuxStruct209 Ω)
      (y : Ω) (g : ℕ), M.AuxNs4317 i C y ∧ C.expDef_19 ∧ 2 ≤ g ∧ AuxNs3968 Ω g ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, aux_sym_4157.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1) ∨
        ∃ t₀ y₀ : K, aux_sym_42 (RingHom.id K) t₀ y₀ M.g = 0 ∧ aux_sym_4157.ht (P j) ≤
            (δ + 2) ^ 6 * (H + 1 + aux_sym_4157.ht t₀)

def numberFieldRingHomAlgHomDef_12 : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ L : ℝ) (M : AuxNs400 K δ Λ)
    (i : K →+* aux_sym_4014)
  (Ω : Type) [Field Ω] [Algebra aux_sym_4014 Ω] (C : AuxStruct209 Ω) (y : Ω) (A : (𝓞 K)[X][X]), M.AuxNs4317 i C y →
    AuxNs302 A (2 * δ ^ 3) L → ∃ A' : (𝓞 K)[X][X], AuxNs302 A' (14 * δ ^ 8) (L + (δ + 2) ^ 10 * (Λ + 1)) ∧
      let ev := aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp i) C.t y
      C.aux_decl_178 (ev (.C M.R)) δ (2 * δ ^ 4) (ev A / ev (.C M.Δ)) =
          ev A' / ev (.C M.Δ) ^ (2 * δ ^ 5 + 1)

def numberFieldRingHomAlgHomDef_20 : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ : ℝ) (M : AuxNs400 K δ Λ)
    (i : K →+* aux_sym_4014)
  (Ω : Type) [Field Ω] [Algebra aux_sym_4014 Ω] (C : AuxStruct209 Ω) (y : Ω), M.AuxNs4317 i C y →
    ∃ A : (𝓞 K)[X][X], AuxNs302 A (14 * δ ^ 8) ((δ + 2) ^ 12 * (Λ + 1)) ∧
      let ev := aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp i) C.t y
      C.auxDef_5007 (ev A / ev (.C M.Δ) ^ (2 * δ ^ 5 + 1))
def auxDef_328 : Prop := auxDef_14189 → auxDef_9075 → polyExpAevalDef → AuxNs6724 → numberFieldRingHomAlgHomDef_12 →
    numberFieldRingHomAlgHomDef_20

def numberFieldMvpolyRingHomDef_3 : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ m n : ℕ) (Λ L : ℝ)
    (M : AuxNs400 K δ Λ)
  (i : K →+* aux_sym_4014) (Ω : Type) [Field Ω] [Algebra aux_sym_4014 Ω] (C : AuxStruct209 Ω) (y : Ω) (A : (𝓞 K)[X][X]),
      M.AuxNs4317 i C y →
    AuxNs302 A m L → n ≤ m →
    let ev := aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp i) C.t y
    IsIntegral (Algebra.adjoin aux_sym_4014 {C.t}) (ev A / ev (.C M.Δ) ^ n) →
    ∃ G : (AuxStruct153 K)[X], AuxNs781 (2 * δ * m) C.aux_sym_327 G ∧ coeffSumDef G ≤ (m + δ + 2) ^ 14 * (L + Λ + 1) ∧
      G.eval₂ (MvPolynomial.eval₂Hom ((algebraMap aux_sym_4014 Ω).comp i) ![1, C.t])
          (ev A / ev (.C M.Δ) ^ n) = 0 ∧
      ∀ t₀ y₀ : K, aux_sym_42 (RingHom.id K) t₀ y₀ M.g = 0 →
        aux_sym_4157.ht t₀ ≤ Λ + 1 ∨ ∃ s₀ : K, G.eval₂ (MvPolynomial.eval ![1, t₀]) s₀ = 0

def numberFieldMvpolyFinrankDef_78 : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* aux_sym_4014)
    (G : MvPolynomial (Fin 2) K)
  (H : ℝ), G.totalDegree ≤ δ → auxDef_9401 (MvPolynomial.map i G) → (∀ m, aux_sym_4157.ht (G.coeff m) ≤ H) →
    ∃ N ≤ δ, ∃ (G' : (AuxStruct153 K)[X]) (α β : K) (lam : AuxStruct153 K), AuxStruct29 (28 * δ ^ 9) N G' α β lam ∧
      coeffSumDef G' + aux_sym_4157.ht α + aux_sym_4157.ht β + mvpolyCoeffSumDef lam ≤ (δ * finrank ℚ K + 2) ^ 200 * (H + 1) ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, aux_sym_4157.ht (P j) ≤
          (δ * finrank ℚ K + 2) ^ 200 * (H + 1) ∨
        ∃ s t : K, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧ aux_sym_4157.ht (P j) ≤
            (δ + 2) ^ 6 * (H + 1 + aux_sym_4157.ht t)
def auxDef_11646 : Prop :=
  auxDef_520 → AuxNs6724 → numberFieldRingHomAlgHomDef_20 → numberFieldMvpolyRingHomDef_3 → auxDef_85 → AuxNs3519 → numberFieldMvpolyFinrankDef_78

end aux_sym_4781.AuxNs4211
