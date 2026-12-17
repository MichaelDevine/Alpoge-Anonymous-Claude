import Proofs.Galois.GaloisMvpolyMatrixDefs
import Proofs.Scheme.SchemeIntermediateFieldDerivation
import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule2

noncomputable section

open Matrix IntermediateField Set aux_sym_9017 AuxNs5267.aux_sym_2504.J
open AuxNs5946 (aux_sym_7787)

namespace aux_sym_7646.K

section Defs
variable (k : Type) {E : Type} [Field k] [Field E] [Algebra k E] {n m q : ℕ}

def auxDef_2167 (y : Fin q → E) (μ : ValuationSubring E → ℕ) : Prop := adjoin k (range y) = ⊤ ∧
  (∀ O, (∀ i, y i ∈ O) → μ O = 1) ∧ {O | ¬ (∀ i, y i ∈ O) ∧ μ O ≠ 0}.Finite

def aux_sym_2464 (z : Fin n → E) (μ : ValuationSubring E → ℕ) (w : ∀ O : ValuationSubring E, O.ValueGroup)
    (π : (Fin m → Fin n) → E) : Prop := ∀ O (u : Fin n → E) i D, aux_sym_2744 k O u i → AuxNs2909 O (u i) → AuxStruct153 (k := k) u D → ∀ I,
  O.valuation (aux_decl_828 π (fun s a => D (I s) (z a)) * u i ^ (wt I i - wt I i ⌈/⌉ μ O)) ≤ w O

variable {k}

def aux_sym_6058 (D : Fin n → Derivation k E E) (μ : ValuationSubring E → ℕ) (x : Fin q → E) : Prop :=
  ∃ M > 0, ∃ g ≠ 0, aux_sym_1905 D μ M (fun O => (ht x O)⁻¹) g

def aux_decl_856 (D : Fin n → Derivation k E E) (μ : ValuationSubring E → ℕ) (𝒜 : Set (ValuationSubring E)) : Prop :=
  (∀ O ∈ 𝒜, ∃ (u : Fin n → E) (i : Fin n), aux_sym_2744 k O u i ∧ AuxNs2909 O (u i)) ∧ (∀ f, {O ∈ 𝒜 | f ∉ O}.Finite) ∧
    {O ∈ 𝒜 | ¬ ∀ j, AuxNs5301 (D j) O univ}.Finite ∧ ∀ M g, (∀ O ∈ 𝒜, ∀ π, AuxNs2909 O π → aux_sym_6738 D O M (g * π ^ (M - M ⌈/⌉ μ O)) 1) → aux_sym_1905 D μ M (fun _ => 1) g

variable {L : Type} [Field L] [Algebra k L] [Algebra E L]

structure aux_decl_578 (O : ValuationSubring E) (μ : ℕ) (v : AbsoluteValue L ℝ) (F : Subfield L)
    (ξ : Fin n → Derivation k L L) : Prop where
  val : ∀ a b, v (algebraMap E L a) ≤ v (algebraMap E L b) ↔ O.valuation a ≤ O.valuation b
  sub : ∀ a, algebraMap E L a ∈ F
  keep : ∀ j, ∀ a ∈ F, ξ j a ∈ F ∧ (v a ≤ 1 → v (ξ j a) ≤ 1)
  comm : ∀ i j a, ξ i (ξ j a) = ξ j (ξ i a)
  frame : ∃ (u : Fin n → E) (i : Fin n) (D : Fin n → Derivation k E E) (s : L), aux_sym_2744 k O u i ∧ AuxNs2909 O (u i) ∧ AuxStruct153 u D ∧
    (∀ j a, ξ j (algebraMap E L a) = (if j = i then s else 1) * algebraMap E L (D j a)) ∧
    (∀ c : ℕ, v s ^ c ≤ v (algebraMap E L (u i)) ^ (c - c ⌈/⌉ μ)) ∧
      v s ^ max μ 1 = v (algebraMap E L (u i)) ^ (max μ 1 - max μ 1 ⌈/⌉ μ)

variable (k L) in
structure AuxNs157 (n : ℕ) (μ : ValuationSubring E → ℕ) where
  A : RingHomLogSumStruct E L
  O : A.P → ValuationSubring E
  F : A.P → Subfield L
  ξ : A.P → Fin n → Derivation k L L
  emb : ∀ p, A.e p = algebraMap E L
  germ : ∀ p, aux_decl_578 (O p) (μ (O p)) (A.v p) (F p) (ξ p)

variable {μ : ValuationSubring E → ℕ}

def AuxNs157.co (X : AuxNs157 k L n μ) (z : Fin n → E) (p : X.A.P) : Matrix (Fin n) (Fin n) L :=
  of fun j a => X.ξ p j (algebraMap E L (z a))

def AuxNs157.aux_decl_136 (X : AuxNs157 k L n μ) (x : Fin q → E) : ℝ :=
  ∑ᶠ p, Real.log (⨆ i, X.A.v p (algebraMap E L (aux_sym_4033.aux_sym_62 x i)))

structure aux_decl_654 (X : AuxNs157 k L n μ) {r : ℕ} (η : Fin r → Derivation k E E) (c : X.A.P → Matrix (Fin r) (Fin r) L)
    (ε : ℝ) : Prop where
  pos : 0 < ε
  ind : LinearIndependent E η
  fld_1284 : matrixDetDef_26 X.A c
  slope : auxDef_10132 X.A c univ (-ε)
  lattice : ∀ p i, ∃ κ : Fin n → L, (∀ j, κ j ∈ X.F p ∧ X.A.v p (κ j) ≤ 1) ∧
    ∀ a, ∑ j, κ j * X.ξ p j (algebraMap E L a) = ∑ j, c p i j * algebraMap E L (η j a)
  closed : ∀ i j, ∃ b : Fin r → E, ∀ a, η i (η j a) - η j (η i a) = ∑ l, b l * η l a

def aux_sym_3864 {r : ℕ} {J : Type} [Fintype J] (η : Fin r → Derivation k E E) (a b : J → E) (w : List (Fin r)) : E :=
  ∑ j, a j * w.foldr (fun i f => η i f) (b j)

def auxDef_6611 {r : ℕ} (η : Fin r → Derivation k E E) (x : Fin q → E) : Prop := ∃ C : ℕ, ∀ (N : ℕ) (J : Type) [Fintype J]
  (a b : J → E), (∀ j, a j ∈ Submodule.span k (range (aux_sym_4033.aux_sym_62 x)) ^ N ∧ b j ∈ Submodule.span k (range (aux_sym_4033.aux_sym_62 x)) ^ N) →
    (∀ w : List (Fin r), w.length ≤ C * N → aux_sym_3864 η a b w = 0) → ∀ w, aux_sym_3864 η a b w = 0

end Defs

def derivationDef_122 (Q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (n q : ℕ) (_ : Fin n → E) (_ : Fin n → Derivation k E E)
    (_ : Fin q → E) (_ : ValuationSubring E → ℕ), Prop) : Prop := ∀ (k E : Type) [Field k] [CharZero k] [Field E]
  [Algebra k E] (n q : ℕ) z D y μ, AuxStruct153 z D → auxDef_2167 k y μ → Q k E n q z D y μ

def AuxStruct20 : Prop := derivationDef_122 fun _ _ _ _ _ _ _ _ D _ μ => ∃ 𝒜, aux_decl_856 D μ 𝒜

def auxDef_14225 : Prop := ∀ (P : Type) (Γ : AddSubgroup (P →₀ ℚ)) (H K : P →₀ ℚ), 0 ≤ H →
  (∀ p, ∃ γ ∈ Γ, ∃ c : ℕ, Finsupp.single p 1 ≤ γ + c • H) → (∃ N > 0, ∃ γ ∈ Γ, H ≤ γ + (N : ℕ) • K) ∨
    ∃ w : P → ℝ, (∀ p, 0 ≤ w p) ∧ (∀ γ ∈ Γ, (γ.sum fun p a => w p * a) = 0) ∧ (H.sum fun p a => w p * a) = 1 ∧
      (K.sum fun p a => w p * a) ≤ 0

def algHomExpDef_2 : Prop := ∀ (E L : Type) [Field E] [Field L] [Algebra E L] [Algebra.IsAlgebraic E L] (O : ValuationSubring E)
  (π : E) (w : ℝ), IsDiscreteValuationRing O → AuxNs2909 O π → 0 < w → ∃ v : AbsoluteValue L ℝ, IsNonarchimedean v ∧
    v (algebraMap E L π) = Real.exp (-w) ∧
      ∀ a b, v (algebraMap E L a) ≤ v (algebraMap E L b) ↔ O.valuation a ≤ O.valuation b

def Germ : Prop := ∀ (k E L : Type) [Field k] [CharZero k] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
  [IsScalarTower k E L] [IsAlgClosure E L] (n μ : ℕ) (O : ValuationSubring E) (u : Fin n → E) (i : Fin n)
  (v : AbsoluteValue L ℝ), AuxNs15 k E → aux_sym_2744 k O u i → AuxNs2909 O (u i) → IsNonarchimedean v →
  (∀ a b, v (algebraMap E L a) ≤ v (algebraMap E L b) ↔ O.valuation a ≤ O.valuation b) →
    ∃ (F : Subfield L) (ξ : Fin n → Derivation k L L), aux_decl_578 O μ v F ξ

def auxDef_10151 : Prop := derivationDef_122 fun k E _ _ _ n _ z D _ μ => ∀ (l : ℕ) (x : Fin l → E),
  Algebra.IsAlgebraic (adjoin k (range x)) E → aux_sym_6058 D μ x ∨ ∃ X : AuxNs157 k (AlgebraicClosure E) n μ,
    matrixDetDef_26 X.A (X.co z) ∧ X.aux_decl_136 x = 1 ∧ aux_sym_377 X.A (X.co z) (1 : Matrix (Fin n) (Fin n) E) ≤ 0

def auxDef_12717 (Q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (n : ℕ) (_ : Fin n → E) (μ : ValuationSubring E → ℕ)
    (_ : AuxNs157 k (AlgebraicClosure E) n μ), Prop) : Prop := ∀ (k E : Type) [Field k] [CharZero k] [Field E] [Algebra k E]
  (n : ℕ) (z : Fin n → E) D μ (X : AuxNs157 k (AlgebraicClosure E) n μ), AuxStruct153 (k := k) z D → matrixDetDef_26 X.A (X.co z) →
    Q k E n z μ X

def aux_sym_368 : Prop := auxDef_12717 fun k E _ _ _ n z μ X => ∀ (l m : ℕ) (x : Fin l → E) (π : (Fin m → Fin n) → E), π ≠ 0 →
  aux_sym_2464 k z μ (fun O => (ht x O)⁻¹) π → 0 < X.aux_decl_136 x → ¬ auxDef_10132 X.A (X.co z) univ 0

def derivationMatrixDef : Prop := auxDef_12717 fun k E _ _ _ n z _ X => aux_sym_377 X.A (X.co z) (1 : Matrix (Fin n) (Fin n) E) ≤ 0 →
  ¬ auxDef_10132 X.A (X.co z) univ 0 → ∃ (r : ℕ) (η : Fin r → Derivation k E E) (c : _) (ε : ℝ), 0 < r ∧ r < n ∧ aux_decl_654 X η c ε

def AuxNs1114 : Prop := auxDef_12717 fun k E _ _ _ _ _ _ X => ∀ (r l : ℕ) (η : Fin r → Derivation k E E) c ε (x : Fin l → E),
  aux_decl_654 X η c ε → auxDef_6611 η x

def auxDef_10079 : Prop := ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (n l : ℕ) (x : Fin l → E), Algebra.trdeg k E = n →
  ∃ C : ℕ, ∀ N, Module.finrank k ↥(Submodule.span k (range (aux_sym_4033.aux_sym_62 x)) ^ N) ≤ C * (N + 1) ^ n

def auxDef_1330 (Q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (n r : ℕ) (_ : Fin n → E)
    (_ : Fin r → Derivation k E E), Prop) : Prop := ∀ (k E : Type) [Field k] [CharZero k] [Field E] [Algebra k E] (n r : ℕ)
  (z : Fin n → E) D (η : Fin r → Derivation k E E), AuxStruct153 (k := k) z D → LinearIndependent E η →
    (∀ i j, ∃ b : Fin r → E, ∀ a, η i (η j a) - η j (η i a) = ∑ l, b l * η l a) → Q k E n r z η

def Flat {k E : Type} [Field k] [Field E] [Algebra k E] {r : ℕ} (η : Fin r → Derivation k E E) (u : Fin (r + 1) → E) :
    Prop := ∃ P : MvPolynomial (Fin (r + 1)) E, P ≠ 0 ∧
  ∀ w, aux_sym_3864 η (fun α : P.support => P.coeff α) (fun α => ∏ i, u i ^ α.1 i) w = 0

def AuxNs20 : Prop := auxDef_1330 fun _ _ _ _ _ n r z η => auxDef_6611 η z → ∀ f : Fin (r + 1) → Fin n, Flat η (z ∘ f)

def AuxNs340 : Prop := auxDef_1330 fun k E _ _ _ n r z η => (∀ f : Fin (r + 1) → Fin n, Flat η (z ∘ f)) →
  ∃ (Ω : IntermediateField k E) (y : Fin r → E) (D : Fin r → Derivation Ω E E), (∀ a ∈ Ω, ∀ i, η i a = 0) ∧ AuxNs15 k Ω ∧
    AuxNs360 Ω E ∧ AuxStruct153 y D

def AuxNs206 : Prop := AuxNs6835 fun k Ω E _ _ _ _ _ _ => ∀ (n r m : ℕ) (z : Fin n → E) D (y : Fin r → E) D' μ w
  (π : (Fin m → Fin n) → E), AuxStruct153 (k := k) z D → AuxStruct153 (k := Ω) y D' → π ≠ 0 → aux_sym_2464 k z μ w π →
    ∃ (m' : ℕ) (π' : (Fin m' → Fin r) → E), π' ≠ 0 ∧ aux_sym_2464 Ω y μ w π'

def auxDef_2076 : Prop := derivationDef_122 fun k E _ _ _ _ _ _ D _ μ => ∀ (l : ℕ) (x : Fin l → E),
  Algebra.IsAlgebraic (adjoin k (range x)) E → aux_sym_6058 D μ x → aux_sym_3305 D μ

def auxDef_9181 (Q : ∀ (Ω R : Type) [Field Ω] [Field R] [Algebra aux_sym_7787 Ω] [Algebra Ω R] [Algebra aux_sym_7787 R] (d r q : ℕ)
    (_ : Fin d → Ω) (_ : Fin r → R) (_ : Fin r → Derivation Ω R R) (_ : Fin q → R) (_ : ValuationSubring R → ℕ), Prop) :
    Prop := ∀ (Ω R : Type) [Field Ω] [Field R] [Algebra aux_sym_7787 Ω] [Algebra Ω R] [Algebra aux_sym_7787 R] [IsScalarTower aux_sym_7787 Ω R]
  (d r q : ℕ) t z D y μ, AuxNs15 aux_sym_7787 Ω → IsTranscendenceBasis aux_sym_7787 t → AuxStruct153 z D → AuxNs360 Ω R → auxDef_2167 Ω y μ → aux_sym_3305 D μ →
    Q Ω R d r q t z D y μ

def auxDef_8777 : Prop := auxDef_9181 fun Ω R _ _ _ _ _ _ _ _ t z D y μ => ∃ ν : aux_sym_2916 Ω R, aux_sym_10109 aux_sym_7787 ν t z D ∧
  (∀ O, aux_sym_10287 Ω O → ν.aux_sym_62 O = μ O) ∧ ∀ (I L : Type) [Field L] [Algebra Ω L] ι O, (∀ i j, ι i (y j) ∈ O) → ν I L ι O = 1

def auxDef_190 (k : Type) {Ω R : Type} [Field k] [Field Ω] [Field R] [Algebra Ω R] [Algebra k R] {r : ℕ}
    (D : Fin r → Derivation Ω R R) (μ : ValuationSubring R → ℕ) : Prop := ∃ m > 0, ∃ (l : ℕ) (b : Fin l → R)
  (γ : ValuationSubring R → R), (∀ O, γ O ≠ 0 ∧ ((∀ i, b i ∈ O) → γ O = 1)) ∧ ∀ s : ℕ, ∃ G ≠ 0,
    aux_sym_1905 D μ (m * (s + 1)) (fun _ => 1) G ∧ ∀ O (n : ℕ) (u : Fin n → R) i, aux_sym_2744 k O u i → ¬ aux_sym_10583.Over Ω O →
      aux_sym_6738 D O (m * (s + 1)) G (O.valuation (γ O))

def algHomSumProdDef : Prop := auxDef_9181 fun Ω R _ _ _ _ _ _ _ _ t z _ y _ => ∀ (l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R),
  ∃ (l' : ℕ) (b' : Fin l' → R), ∀ (m s : ℕ), auxDef_3532 aux_sym_7787 Ω R (Fin (s + 1)) fun L _ _ _ _ ι => ∀ (a : (Fin (s + 1) → Fin r) → Ω) D,
    AuxStruct153 (k := aux_sym_7787) (aux_sym_9017.Z t z ι) D → (∀ O, aux_sym_10287 aux_sym_7787 O → (∀ i, algebraMap Ω L (b i) ∈ O) → (∀ i j, ι i (y j) ∈ O) →
      aux_sym_6738 D O m (∑ J, a J • ∏ i, ι i (ψ (J i))) 1) → ∀ O : ValuationSubring R, aux_sym_10583.Over aux_sym_7787 O → (∀ i, b' i ∈ O) →
        ∑ J, a J • ∏ i, ψ (J i) ∈ O

def derivationRingHomAlgHomDef_20 : Prop := auxDef_2177 fun k _ => ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R]
  [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → Ω) (y : κ → R)
  (D : κ → Derivation Ω R R), AuxNs15 k Ω → IsTranscendenceBasis k t → AuxStruct153 y D → AuxNs360 Ω R → ∀ (O : ValuationSubring R) i₀,
    aux_sym_2744 k O (Sum.elim (algebraMap Ω R ∘ t) y) (.inl i₀) → ∀ n, auxDef_3532 k Ω R (Fin (n + 1)) fun L _ _ _ _ ι =>
      let T := {O' : ValuationSubring L | aux_sym_2744 k O' (aux_sym_9017.Z t y ι) (.inl i₀) ∧ ∀ i, O'.comap (ι i : R →+* L) = O}
      (∀ (A : Type) [Fintype A] (f : A → Fin (n + 1) → R), (∀ O' ∈ T, ∑ a, ∏ i, ι i (f a i) ∈ O') → ∑ a, ∏ i, f a i ∈ O) ∧
        (AuxNs2909 O (algebraMap Ω R (t i₀)) → ∀ O' ∈ T, ∀ D, AuxStruct153 (k := k) (aux_sym_9017.Z t y ι) D → ∀ a, AuxNs5301 (D a) O' univ)

def AuxNs385 : Prop := auxDef_9181 fun _ _ _ _ _ _ _ _ _ _ _ _ D _ μ => auxDef_190 aux_sym_7787 D μ

def intermediateFieldDerivationDef_14 : Prop := auxDef_12717 fun k E _ _ _ _ _ μ X => ∀ (r : ℕ) (η : Fin r → Derivation k E E) c ε (Ω : IntermediateField k E)
  (y : Fin r → E) (D : Fin r → Derivation Ω E E), 0 < r → aux_decl_654 X η c ε → (∀ a ∈ Ω, ∀ i, η i a = 0) → AuxStruct153 y D → ¬ auxDef_190 k D μ

def auxDef_4246 : Prop := derivationDef_122 fun k E _ _ _ n _ z D _ μ => ∀ [Algebra aux_sym_7787 k] (l m : ℕ) (x : Fin l → E)
  (π : (Fin m → Fin n) → E), AuxNs15 aux_sym_7787 k → Algebra.IsAlgebraic (adjoin k (range x)) E → π ≠ 0 →
    aux_sym_2464 k z μ (fun O => (ht x O)⁻¹) π → aux_sym_6058 D μ x

def auxDef_5243 (Q : ∀ (k E K : Type) [Field k] [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] (_p _r : ℕ),
    Prop) : Prop := AuxNs6835 fun k E K _ _ _ _ _ _ => AuxNs15 k K → ∀ p r : ℕ, Algebra.trdeg k E = p → Algebra.trdeg E K = r →
      Q k E K p r

def algHomComapDef_11 : Prop := auxDef_5243 fun k E K _ _ _ _ _ _ p r => ∀ (h_step_47882 : ValuationSubring E) (u : Fin p → E) i, aux_sym_2744 k h_step_47882 u i →
  (∃ (O : ValuationSubring K) (w : Fin r → K), O.comap (algebraMap E K) = h_step_47882 ∧
    aux_sym_2744 k O (Sum.elim (algebraMap E K ∘ u) w) (.inl i)) ∧ ∀ (O : ValuationSubring K) (n : ℕ) (u' : Fin n → K) i',
      aux_sym_2744 k O u' i' → O.comap (algebraMap E K) = h_step_47882 → ∃ w : Fin r → K, aux_sym_2744 k O (Sum.elim (algebraMap E K ∘ u) w) (.inl i)

def AuxNs4657 : Prop := auxDef_2564 fun k K σ _ _ _ _ _ => ∀ O (u : σ → K) i D π, aux_sym_2744 k O u i → AuxStruct153 (k := k) u D → AuxNs2909 O π → ∀ j a,
  (if j = i then u i else 1) * D j a / a ∈ O ∧ (a ∈ O → (if j = i then u i / π else 1) * D j a ∈ O)

def auxDef_1317 {E K : Type} [Field E] [Field K] [Algebra E K] (O : ValuationSubring K) (e : ℕ) : Prop := ∀ π₀ π,
  AuxNs2909 (O.comap (algebraMap E K)) π₀ → AuxNs2909 O π → O.valuation (algebraMap E K π₀) = O.valuation π ^ e

def algHomComapDef_13 : Prop := auxDef_5243 fun k E K _ _ _ _ _ _ p _ => ∀ (m q : ℕ) (τ : Fin p → E) (π : (Fin m → Fin p) → E)
  (y : Fin q → E) (ℬ : Set (ValuationSubring K)), IsTranscendenceBasis k τ → adjoin k (range y) = ⊤ → range τ ⊆ range y →
  range π ⊆ range y → ℬ.Finite → (∀ O ∈ ℬ, (∃ (n : ℕ) (u : Fin n → K) (i : Fin n), aux_sym_2744 k O u i) ∧
    ¬ ∀ i, algebraMap E K (y i) ∈ O) → (∀ O : ValuationSubring K, aux_sym_4033.Over k O →
      derivationSumDef_8 k O {z | O ∈ ℬ → O.valuation z = 1} (algebraMap E K ∘ τ) (algebraMap E K ∘ π)) →
  ∃ μ, auxDef_2167 k y μ ∧ aux_sym_2464 k τ μ (fun O => (ht τ O)⁻¹) π ∧
    ∀ O ∈ ℬ, ∃ e, auxDef_1317 (E := E) O e ∧ 0 < μ (O.comap (algebraMap E K)) ∧ μ (O.comap (algebraMap E K)) ≤ e

def AuxNs1271 : Prop := auxDef_5243 fun k E K _ _ _ _ _ _ p _ => ∀ (q : ℕ) (τ : Fin p → E) D (y : Fin q → E)
  (A : Subalgebra k K) [IsFractionRing A K], AuxStruct153 (k := k) τ D → A.FG → ∃ ℬ : Set (ValuationSubring K), ℬ.Finite ∧
    (∀ O ∈ ℬ, (A : Set K) ⊆ O ∧ (∃ (n : ℕ) (u : Fin n → K) (i : Fin n), aux_sym_2744 k O u i) ∧ ¬ ∀ i, algebraMap E K (y i) ∈ O) ∧
    ∀ μ M g (δ : Fin p → Derivation k K K), auxDef_2167 k y μ → (∀ O ∈ ℬ, ∃ e, auxDef_1317 (E := E) O e ∧
      0 < μ (O.comap (algebraMap E K)) ∧ μ (O.comap (algebraMap E K)) ≤ e) → aux_sym_1905 D μ M (fun _ => 1) g →
      (∀ i, ∀ a ∈ A, δ i a ∈ A) → IsIntegral A (algebraMap E K g * aux_sym_7980 δ (algebraMap E K ∘ τ) ^ M)

def auxDef_1343 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (p m : ℕ) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), AuxNs15 k K → AlgebraicIndependent k τ →
  (∀ O : ValuationSubring K, aux_sym_4033.Over k O → derivationSumDef_8 k O univ τ π) → ∀ I, IsAlgebraic (adjoin k (range τ)) (π I)

def derivationMatrixDetDef_20 : Prop := ∀ (K : Type) [Field K] [Algebra aux_sym_7787 K] (p m c : ℕ) (A : Fin c → Subalgebra aux_sym_7787 K)
  [∀ ν, IsFractionRing (A ν) K] (τ : Fin p → K) (π : (Fin m → Fin p) → K), AuxNs15 aux_sym_7787 K → (∀ ν, (A ν).FG) →
  AlgebraicIndependent aux_sym_7787 τ → π ≠ 0 → (∀ O : ValuationSubring K, aux_sym_4033.Over aux_sym_7787 O →
    derivationSumDef_8 aux_sym_7787 O {z | (∃ ν, (A ν : Set K) ⊆ O) → O.valuation z = 1} τ π) → ∃ (M : ℕ) (f : K), 0 < M ∧ f ≠ 0 ∧
    (∀ O : ValuationSubring K, aux_sym_4033.Over aux_sym_7787 O → ∃ (h : Fin p → K) (N : Matrix (Fin p) (Fin p) K), (∀ b, h b ≠ 0 ∧
      ∀ D : Derivation aux_sym_7787 K K, ∑ a, N b a * D (τ a) = D (h b) / h b) ∧
        ∀ i, O.valuation (f * aux_sym_4033.aux_sym_62 τ i) ≤ O.valuation N.det ^ M) ∧
    ∀ ν (δ : Fin p → Derivation aux_sym_7787 K K), (∀ i, ∀ a ∈ A ν, δ i a ∈ A ν) →
      ∀ i, IsIntegral (A ν) (f * aux_sym_4033.aux_sym_62 τ i * aux_sym_7980 δ τ ^ M)

def auxDef_6560 : Prop := ∀ (K : Type) [Field K] [CharZero K] (p m : ℕ) (𝒯 : Set (Set K)) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), AuxNs15 ℚ K → 𝒯.Finite → (∀ T ∈ 𝒯, T.Finite ∧ adjoin ℚ T = ⊤) → AlgebraicIndependent ℚ τ → π ≠ 0 →
  (∀ O : ValuationSubring K, aux_sym_4033.Over ℚ O → derivationSumDef_8 ℚ O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ π) →
    ∃ (M : ℕ) (f : K), f ≠ 0 ∧ ∀ O : ValuationSubring K, aux_sym_4033.Over ℚ O →
      ∃ ρ, aux_sym_4033.Frame ℚ O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ ρ ∧ ∀ i, f * aux_sym_4033.aux_sym_62 τ i * ρ ^ M ∈ O

end aux_sym_7646.K
