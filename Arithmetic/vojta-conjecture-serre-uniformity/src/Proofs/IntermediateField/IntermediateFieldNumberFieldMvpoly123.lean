import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs3
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly128
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly127
import Proofs.WittVector.WittNumberFieldMvpolyDefs

noncomputable section
namespace aux_sym_5167.AuxNs4750
open NumberField Polynomial IntermediateField Module AuxNs5932 D

def aux_sym_953 {R : Type} [CommRing R] (A : R[X][X]) (e : ℕ) : Prop := ∀ j, A.coeff j ≠ 0 → (A.coeff j).natDegree + j ≤ e

def AuxNs6245 (G : MvPolynomial (Fin 2) aux_sym_4014) {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω] (x y : Ω) : Prop :=
  Irreducible G ∧ Transcendental aux_sym_4014 x ∧ aux_sym_4014⟮x, y⟯ = ⊤ ∧ MvPolynomial.aeval ![x, y] G = 0

def AuxNs1290 : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* aux_sym_4014) (G : MvPolynomial (Fin 2) K)
  (H : ℝ) (Ω : Type) [Field Ω] [Algebra aux_sym_4014 Ω] (x y : Ω), G.totalDegree ≤ δ → (∀ m, aux_sym_4157.ht (G.coeff m) ≤ H) →
    AuxNs6245 (MvPolynomial.map i G) x y →
    ∃ (M : AuxNs400 K δ ((δ * finrank ℚ K + 2) ^ 20 * (H + 1))) (C : AuxStruct209 Ω) (κ : ℕ) (a₀ : 𝓞 K), κ ≤ δ ∧ a₀ ≠ 0 ∧
      Real.log (max 1 (house (a₀ : K))) ≤ (δ * finrank ℚ K + 2) ^ 20 * (H + 1) ∧ C.t = x - κ * y ∧
      M.AuxNs4317 i C (algebraMap aux_sym_4014 Ω (i a₀) * y) ∧ aux_sym_953 M.g M.g.natDegree ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → aux_sym_42 (RingHom.id K) (P 0 - κ * P 1) (a₀ * P 1) M.g = 0

def auxDef_85 : Prop := ∀ (Ω : Type) [Field Ω] [Algebra aux_sym_4014 Ω] (C : AuxStruct209 Ω) (g n : ℕ) (s : Ω) (S : Finset aux_sym_4014),
  AuxNs3968 Ω g → {v : aux_sym_9762 Ω | 1 < v.1 C.t}.encard = n → 2 < 2 * g + n → C.auxDef_5007 s →
  (∀ v b e, C.Over v b e → 2 ≤ e → b ∈ S) →
    2 ≤ C.aux_sym_327 ∧ ∃ l ≤ S.card * C.aux_sym_327, ∀ A B : aux_sym_4014[X], B ≠ 0 →
      (Algebra.norm aux_sym_4014⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A → C.aux_sym_327 < B.natDegree

def AuxNs3519 : Prop := ∀ (K : Type) [Field K] [NumberField K] (i : K →+* aux_sym_4014) (Ω : Type) [Field Ω] [Algebra aux_sym_4014 Ω]
  (C : AuxStruct209 Ω) (s : Ω) (a l : ℕ) (G : (AuxStruct153 K)[X]), 1 ≤ a → 2 ≤ C.aux_sym_327 → AuxNs781 a C.aux_sym_327 G → aux_sym_4014⟮C.t, s⟯ = ⊤ →
    G.eval₂ (MvPolynomial.eval₂Hom ((algebraMap aux_sym_4014 Ω).comp i) ![1, C.t]) s = 0 →
    (∀ A B : aux_sym_4014[X], B ≠ 0 → (Algebra.norm aux_sym_4014⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A →
      C.aux_sym_327 < B.natDegree) →
    AuxStruct29 a C.aux_sym_327 l (aux_sym_3706 G) ∧ Irreducible ((aux_sym_3706 G).map (mapRingHom (algebraMap K (AlgebraicClosure K)))) ∧
      auxDef_168 (aux_sym_3706 G) ≤ coeffSumDef G ∧ ∀ t₀ s₀ : K, G.eval₂ (MvPolynomial.eval ![1, t₀]) s₀ = aux_sym_7609 (aux_sym_3706 G) t₀ s₀

def AuxNs5662 : Prop :=
  AuxNs6724 → numberFieldRingHomAlgHomDef_20 → numberFieldMvpolyRingHomDef_3 → AuxNs1290 → auxDef_85 → AuxNs3519 → AuxNs166 → AuxNs1421

def mvpolyEvalDef_13 : Prop := ∀ (δ H g n : ℕ) (f : MvPolynomial (Fin 2) ℤ), AuxNs302 f δ H →
  auxDef_11957 (MvPolynomial.map (Int.castRingHom aux_sym_4014) f) g n → 2 < 2 * g + n → ∀ z : Fin 2 → ℤ, MvPolynomial.eval z f = 0 →
    ∀ j, |z j| ≤ 2 ^ ((15 * (δ + 1)) ^ (45 * 10 ^ 15) * (H + 1))
def AuxNs1906 : Prop := AuxNs1421 → mvpolyEvalDef_13

def mvpolyDef_309 : Prop := ∀ G : MvPolynomial (Fin 2) aux_sym_4014,
  (Irreducible G → (∃ a b : aux_sym_4014, a ≠ 0 ∧ G = MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b) ∨ ∃ g n, auxDef_11957 G g n) ∧
  ∀ g n, auxDef_11957 G g n → 1 ≤ n

def top {R : Type} [CommRing R] (A : R[X][X]) (e : ℕ) : R[X] :=
  ∑ j ∈ Finset.range (e + 1), monomial j ((A.coeff j).coeff (e - j))
def val {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω] (t y : Ω) (A : aux_sym_4014[X][X]) : Ω :=
  A.eval₂ (eval₂RingHom (algebraMap aux_sym_4014 Ω) t) y
def Flat {δ : ℕ} {Λ : ℝ} (M : AuxNs400 ℚ δ Λ) : Prop := aux_sym_953 M.g M.g.natDegree ∧
  ((top M.g M.g.natDegree).map ((algebraMap ℚ aux_sym_4014).comp (algebraMap (𝓞 ℚ) ℚ))).Separable
def auxDef_2803 {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω] (o : aux_sym_9762 Ω) (u : Ω) : Prop :=
  o.1 u = WithZero.exp (1 : ℤ) ∧ ∀ v : aux_sym_9762 Ω, v ≠ o → v.1 u ≤ 1

def polyAlgHomDef_11 : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : AuxNs400 ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra aux_sym_4014 Ω] (C : AuxStruct209 Ω) (y : Ω),
  M.AuxNs4317 (algebraMap ℚ aux_sym_4014) C y → aux_sym_953 M.g M.g.natDegree →
    ∃ (M' : AuxNs400 ℚ δ ((δ + 2) ^ 20 * (Λ + 1))) (C' : AuxStruct209 Ω) (b : ℕ), b ≤ 2 * δ ^ 3 ∧ C'.t = (C.t - b)⁻¹ ∧
      M'.AuxNs4317 (algebraMap ℚ aux_sym_4014) C' (y * C'.t) ∧ Flat M'

def aux_decl_392 : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : AuxNs400 ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra aux_sym_4014 Ω] (C : AuxStruct209 Ω) (y : Ω),
  M.AuxNs4317 (algebraMap ℚ aux_sym_4014) C y → ∃ (r n : ℕ) (A : Fin r → (𝓞 ℚ)[X][X]), r ≤ (δ + 2) ^ 6 ∧ n ≤ (δ + 2) ^ 12 ∧
    let ev := aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp (algebraMap ℚ aux_sym_4014)) C.t y
    (∀ ν, AuxNs5932.AuxNs302 (A ν) ((δ + 2) ^ 20) ((δ + 2) ^ 30 * (Λ + 1)) ∧
      IsIntegral (Algebra.adjoin aux_sym_4014 {C.t}) (ev (A ν) / ev (.C M.Δ) ^ n)) ∧
    ∀ w : Ω, IsIntegral (Algebra.adjoin aux_sym_4014 {C.t}) w →
      ∃ (α : aux_sym_4014[X][X]) (c : Fin r → aux_sym_4014), w = val C.t y α + ∑ ν, c ν • (ev (A ν) / ev (.C M.Δ) ^ n)
def auxDef_13959 : Prop := auxDef_14189 → auxDef_9075 → polyExpAevalDef → AuxNs6724 → numberFieldRingHomAlgHomDef_12 → aux_decl_392

def auxDef_5750 : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : AuxNs400 ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra aux_sym_4014 Ω] (C : AuxStruct209 Ω) (y : Ω),
  M.AuxNs4317 (algebraMap ℚ aux_sym_4014) C y → Flat M → C.expDef_19 ∧ (∀ v : aux_sym_9762 Ω, v.1 y ≤ max 1 (v.1 C.t)) ∧
    ∃ θ : aux_sym_9762 Ω → aux_sym_4014, Set.BijOn θ {v | 1 < v.1 C.t}
        {η | ((top M.g M.g.natDegree).map ((algebraMap ℚ aux_sym_4014).comp (algebraMap (𝓞 ℚ) ℚ))).eval η = 0} ∧
      ∀ (A : aux_sym_4014[X][X]) (e : ℕ), A.natDegree < M.g.natDegree →
        (aux_sym_953 A e ↔ ∀ v : aux_sym_9762 Ω, 1 < v.1 C.t → v.1 (val C.t y A) ≤ WithZero.exp (e : ℤ)) ∧
        (aux_sym_953 A e → ∀ v : aux_sym_9762 Ω, 1 < v.1 C.t →
          (v.1 (val C.t y A) < WithZero.exp (e : ℤ) ↔ (top A e).eval (θ v) = 0))

def AuxNs6693 : Prop := ∀ (Ω : Type) [Field Ω] [Algebra aux_sym_4014 Ω] (C : AuxStruct209 Ω) (o : aux_sym_9762 Ω),
  (AuxNs3968 Ω 0 → ∃ u, auxDef_2803 o u) ∧ ∀ u, auxDef_2803 o u → aux_sym_4014⟮u⟯ = ⊤ ∧
    ∃ Q : aux_sym_4014[X], Q ≠ 0 ∧ Q.natDegree ≤ C.aux_sym_327 ∧ ∀ φ : Ω, (∀ v : aux_sym_9762 Ω, v.1 φ ≤ max 1 (v.1 C.t)) →
      ∃ A : aux_sym_4014[X], A.natDegree ≤ C.aux_sym_327 ∧ φ * aeval u Q = aeval u A

def numberFieldRingHomAlgHomDef_16 : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : AuxNs400 ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra aux_sym_4014 Ω] (C : AuxStruct209 Ω)
  (y : Ω), M.AuxNs4317 (algebraMap ℚ aux_sym_4014) C y → Flat M → AuxNs3968 Ω 0 →
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (i : E →+* aux_sym_4014) (A : (𝓞 E)[X][X]) (n : ℕ) (o : aux_sym_9762 Ω),
      n ≤ (δ + 2) ^ 12 ∧ AuxNs5932.AuxNs302 A ((δ + 2) ^ 40) ((δ + 2) ^ 100 * (Λ + 1)) ∧
      auxDef_2803 o (aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp i) C.t y A /
        aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp (algebraMap ℚ aux_sym_4014)) C.t y (.C M.Δ) ^ n)
def auxDef_3816 : Prop := auxDef_14189 → aux_decl_392 → auxDef_5750 → AuxNs6693 → AuxNs1834 → numberFieldRingHomAlgHomDef_16

def AuxNs158 {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω] (x y : Ω) (δ : ℕ) (L : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (i : E →+* aux_sym_4014) (A B Q : E[X]) (u : Ω), aux_sym_4014⟮u⟯ = ⊤ ∧ Q ≠ 0 ∧
    (∀ P ∈ [A, B, Q], P.natDegree ≤ δ ∧ ∀ k, aux_sym_4157.ht (P.coeff k) ≤ L) ∧
    x * aeval u (Q.map i) = aeval u (A.map i) ∧ y * aeval u (Q.map i) = aeval u (B.map i)

def algHomDef_198 : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : AuxNs400 ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra aux_sym_4014 Ω] (C : AuxStruct209 Ω)
  (y : Ω), M.AuxNs4317 (algebraMap ℚ aux_sym_4014) C y → Flat M → AuxNs3968 Ω 0 → AuxNs158 C.t y δ ((δ + 2) ^ 150 * (Λ + 1))
def auxDef_10789 : Prop := numberFieldRingHomAlgHomDef_16 → auxDef_5750 → AuxNs6693 → AuxNs1834 → algHomDef_198

def mvpolyDef_135 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ) (Ω : Type) [Field Ω] [Algebra aux_sym_4014 Ω] (x y : Ω),
  AuxNs302 f δ H → AuxNs6245 (MvPolynomial.map (Int.castRingHom aux_sym_4014) f) x y → AuxNs3968 Ω 0 →
    AuxNs158 x y δ ((δ + 2) ^ 200 * (H + 1))
def AuxNs2851 : Prop := AuxNs1290 → polyAlgHomDef_11 → algHomDef_198 → mvpolyDef_135

end aux_sym_5167.AuxNs4750
