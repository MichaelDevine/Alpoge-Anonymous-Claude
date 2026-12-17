import Proofs.Measure.MeasurableMeasureIntegral21

noncomputable section

open MvPolynomial Topology aux_sym_4033 MeasureTheory Matrix
open Filter hiding map

namespace aux_sym_7646

section Defs
variable {k A J' : Type} [Field k] [CommRing A] {σ : AuxNs38} {p : ℕ}

def aux_decl_828 {ι : Type} [Fintype ι] [DecidableEq ι] (π : (ι → Fin p) → A) (v : ι → Fin p → A) : A :=
  ∑ I, π I * ∏ i, v i (I i)

variable [Algebra k ℂ] [Algebra k A]

def aux_decl_308 {N : ℕ} (δ : Fin p → Derivation k A A) (G : J' → aux_sym_123 N A) (φ : A →ₐ[k] ℂ) (v : Fin p → ℂ) : J' → aux_sym_7951 N :=
  ∑ a, v a • aux_sym_10091 (φ : A →+* ℂ) fun j => aux_decl_520 (δ a) (G j)

def complex_aux_5 (ϑ : complexDef_8 σ J') (δ : Fin p → Derivation k A A) (G' : J' → aux_sym_123 σ.N' A) (P : AuxNs4935 σ A) (φ : A →ₐ[k] ℂ) {j : ℕ}
    (v : Fin j → Fin p → ℂ) : complexDef_525 := ϑ (aux_sym_10091 (φ : A →+* ℂ) G') (P.aux_sym_10091 (φ : A →+* ℂ)) j fun i => aux_decl_308 δ G' φ (v i)

variable {K L : Type} [Field K] [Field L]

def derivationMatrixAlgHomDef (k : Type) [Field k] [Algebra k L] [Algebra K L] (O : ValuationSubring L) (Z : Set K) (τ : Fin p → K) {m : ℕ}
    (π : (Fin m → Fin p) → L) : Prop := ∃ (q : ℕ) (z : Fin q → K) (c : Fin p → Fin q → L)
  (M M' : Matrix (Fin p) (Fin p) L), (∀ i, z i ≠ 0 ∧ z i ∈ Z) ∧ (∀ b i, c b i ∈ O) ∧
  (∀ (D : Derivation k L L) (b : Fin p),
    ∑ a, M b a * D (algebraMap K L (τ a)) = ∑ i, c b i * (D (algebraMap K L (z i)) / algebraMap K L (z i))) ∧
  M' * Mᵀ = 1 ∧ ∀ i (I : Fin m → Fin p), algebraMap K L (aux_sym_62 τ i) * aux_decl_828 π (fun t => M' (I t)) ∈ O

def derivationSumDef_8 (k : Type) [Field k] [Algebra k K] (O : ValuationSubring K) (Z : Set K) (τ : Fin p → K) {m : ℕ}
    (π : (Fin m → Fin p) → K) : Prop := ∃ (q : ℕ) (z : Fin q → K) (t : Fin p → Fin q → K), (∀ i, z i ≠ 0 ∧ z i ∈ Z) ∧
  (∀ (D : Derivation k K K) (a : Fin p), D (τ a) = ∑ i, t a i * (D (z i) / z i)) ∧
    ∀ i (I : Fin m → Fin q), aux_sym_62 τ i * aux_decl_828 π (fun s a => t a (I s)) ∈ O

end Defs

def derivationSubalgebraComplexDef_2 (Q : ∀ (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (p m : ℕ) (A : Subalgebra k E)
    (_ : Fin p → A) (_ : Fin p → Derivation k E E) (_ : Fin p → Derivation k A A) (_ : Fin m → A), Prop) : Prop :=
  ∀ (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (p m : ℕ) (A : Subalgebra k E) (τ : Fin p → A)
    (δ₀ : Fin p → Derivation k E E) (δ : Fin p → Derivation k A A) (y : Fin m → A), AuxNs311 (fun i => (τ i : E)) δ₀ →
    AuxNs5473 (fun i => (τ i : E)) δ₀ (fun i => (y i : E)) A → (∀ i (x : A), (δ i x : E) = δ₀ i x) → Q k E p m A τ δ₀ δ y

def auxDef_8798 : Prop := derivationSubalgebraComplexDef_2 fun k _ _ _ _ _ _ _ A τ _ _ y => ∃ (B : ℝ) (c : ℕ), 1 ≤ B ∧ ∀ (φ : A →ₐ[k] ℂ) (R : ℝ),
  1 ≤ R → (∀ i, ‖φ (y i)‖ ≤ R) → ∃ Φ, auxDef_2664 τ (Metric.ball (fun i => φ (τ i)) (B * R ^ c)⁻¹) Φ ∧
    Φ (fun i => φ (τ i)) = φ ∧ ∀ w ∈ Metric.ball (fun i => φ (τ i)) (B * R ^ c)⁻¹, ∀ i, ‖Φ w (y i) - φ (y i)‖ ≤ 1 / 2

def mvpolyComplexDerivDef_4 : Prop := derivationSubalgebraComplexDef_2 fun k E _ _ _ _ p _ A τ _ δ _ => ∀ (U : Set (Fin p → ℂ)) (Φ : _ → A →ₐ[k] ℂ),
  auxDef_2664 τ U Φ → (∀ w ∈ U, ∀ x v, fderiv ℂ (fun w' => Φ w' x) w v = ∑ a, v a * Φ w (δ a x)) ∧
    ∀ (Δ : MvPolynomial (Fin p) k) (A' : Subalgebra k E) (h : A ≤ A'), Δ ≠ 0 →
      A' = Algebra.adjoin k (insert (aeval (fun i => (τ i : E)) Δ)⁻¹ (A : Set E)) →
      (∀ φ φ' : A' →ₐ[k] ℂ, aeval (fun i => φ (Subalgebra.inclusion h (τ i))) Δ ≠ 0 ∧
        (φ.comp (Subalgebra.inclusion h) = φ'.comp (Subalgebra.inclusion h) → φ = φ')) ∧
      ∃ Φ' : _ → A' →ₐ[k] ℂ, auxDef_2664 (fun i => Subalgebra.inclusion h (τ i)) {w ∈ U | aeval w Δ ≠ 0} Φ' ∧
        ∀ w ∈ U, aeval w Δ ≠ 0 → (Φ' w).comp (Subalgebra.inclusion h) = Φ w

def algHomComplexFrequentlyDef : Prop := derivationSubalgebraComplexDef_2 fun k _ _ _ _ _ _ _ A τ _ _ _ => ∀ g : A, g ≠ 0 → (∃ φ : A →ₐ[k] ℂ, φ g ≠ 0) ∧
  ∀ (U) (Φ : _ → A →ₐ[k] ℂ), auxDef_2664 τ U Φ → ∀ w ∈ U, ∃ᶠ w' in 𝓝 w, Φ w' g ≠ 0

def auxDef_10510 : Prop := ∀ (p : ℕ) (k A J J' : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] [Fintype J]
  [Fintype J'] (U : Set (Fin p → ℂ)) (Φ : (Fin p → ℂ) → A →ₐ[k] ℂ), IsOpen U →
  (∀ x, AnalyticOnNhd ℂ (fun w => Φ w x) U) →
  (∀ (N n d a b : ℕ) (G : J → aux_sym_123 N A), auxDef_2101 n d a b G → auxDef_2101 n d 0 0 G ∧
    aux_decl_738 n d a b U (fun w => aux_sym_10091 (Φ w : A →+* ℂ) G) ∧ ∀ (q : ℕ) (δ : Fin q → Derivation k A A) (c : Fin q → ℂ) w v,
      (∀ x, fderiv ℂ (fun w' => Φ w' x) w v = ∑ i, c i * Φ w (δ i x)) →
        aux_sym_2737 d (fun w => aux_sym_10091 (Φ w : A →+* ℂ) G) w v = aux_decl_308 δ G (Φ w) c) ∧
  ∀ (σ : AuxNs38) (G : J → aux_sym_123 σ.N A) (G' : J' → aux_sym_123 σ.N' A) (P : AuxNs4935 σ A), auxDef_2101 σ.n σ.d 0 0 G →
    auxDef_2101 (σ.r * σ.n) σ.d' 0 0 G' → AuxStruct46 G G' P → AuxNs151 U (fun w => aux_sym_10091 (Φ w : A →+* ℂ) G)
      (fun w => aux_sym_10091 (Φ w : A →+* ℂ) G') fun w => P.aux_sym_10091 (Φ w : A →+* ℂ)

structure ComplexStruct5 (k : Type) {A J J' : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] {σ : AuxNs38} (u u' : ℕ)
    (θ : aux_sym_318 σ.N' J') (ϑ : complexDef_8 σ J') (ν : (J' → aux_sym_7951 σ.N') → AuxNs4935 σ ℂ → ℝ) (G : J → aux_sym_123 σ.N A) (G' : J' → aux_sym_123 σ.N' A)
    (P : AuxNs4935 σ A) : Prop where
  iter : MeasurableIntegralMatrixStruct J u u' θ ϑ ν
  base : auxDef_2101 σ.n σ.d 0 0 G
  top : auxDef_2101 (σ.r * σ.n) σ.d' 0 0 G'
  patch : AuxStruct46 G G' P
  ne : ringHomAlgHomComplexDef_9 k G' P

def algHomComplexNormDef_2 : Prop := ∀ (s N n d u u' : ℕ) (e : AuxNs5078 s N (N - (n + 1)) d), ∃ u₁ : ℕ,
  derivationSubalgebraComplexDef_2 fun k _ _ _ _ _ p _ A _ _ δ _ => ∀ (N' d' r q e' : ℕ) (l S) (J' : Type) [Fintype J'] θ ϑ ν (F : aux_sym_6570 s N A) G'
    (P : AuxNs4935 ⟨N, n, d, N', d', r, q, e', l, S⟩ A) (g : GL (Fin N) A), ComplexStruct5 (J' := J') k u u' θ ϑ ν (aux_sym_6351 d F) G' P →
    auxDef_4469 d F → auxDef_2101 n d 0 0 (aux_sym_6351 d (aux_sym_6299 g.val F)) → ∃ B : ℝ, ∀ (φ : A →ₐ[k] ℂ) (t : Fin e.t) (j : ℕ)
      (v : Fin j → Fin p → ℂ) (R ρ : ℝ), 1 ≤ R → 0 < ρ → (∀ α, ‖φ ((aux_sym_6299 g.val F).coeff α)‖ ≤ R ∧
        ∀ i, ‖∑ a, v i a * φ (δ a ((aux_sym_6299 g.val F).coeff α))‖ ≤ ρ) →
      ‖complex_aux_5 ϑ δ G' P φ v‖ * ‖φ (mvpolyRingHomCoeffDef (aux_sym_6299 g.val F) (e.φ t))‖ ^ (u' * j) ≤ (B * R ^ u₁ * ρ) ^ j * ‖complex_aux_5 ϑ δ G' P φ ![]‖

def derivationMatrixRingHomDef_2 : Prop := ∀ (N n d p : ℕ) (J : Type) [Fintype J] (c : ℝ) (θ : aux_sym_318 N J) (k E : Type) [Field k]
  [Algebra k ℂ] [Field E] [Algebra k E] (G₀ : J → aux_sym_123 N E), ComplexNormStruct3 n d 0 0 c θ → auxDef_2101 n d 0 0 G₀ →
  ∃ T : Set E, T.Finite ∧ ∀ (A' A : Subalgebra k E) (e : E) (D : Fin p → Derivation k E E)
    (δ : Fin p → Derivation k A A) (M : Matrix (Fin p) (Fin p) A) (G : J → aux_sym_123 N A), derivationSubalgebraDef_7 T A' e D → A' ≤ A →
    e⁻¹ ∈ A → aux_sym_10091 (A.val : A →+* E) G = G₀ → (∀ b (x : A), D b x = ∑ a, (M b a : E) * δ a x) →
      ∃ (q : ℕ) (y : Fin q → A) (B : ℝ), (∀ i, (y i : E) ∈ A') ∧ ∀ (φ : A →ₐ[k] ℂ) b,
        ‖θ (aux_sym_10091 (φ : A →+* ℂ) G) (aux_decl_308 δ G φ fun a => φ (M b a))‖ ^ 2 ≤ B * ∑ i, ‖φ (y i)‖ ^ 2

def integralMvpolyComplexDef_2 : Prop := ∀ p : ℕ, ∃ C : ℝ, ∀ (v : (Fin p → ℂ) → ℝ) (w₀ : Fin p → ℂ) (r K B : ℝ) (Δ : MvPolynomial (Fin p) ℂ),
  0 < r → K * r ^ 2 ≤ 1 → eval w₀ Δ ≠ 0 → (∀ w ∈ Metric.ball w₀ r, eval w Δ ≠ 0 → ContinuousAt v w ∧ 0 < v w ∧ v w ≤ B ∧
    ∀ z, complexAnalyticEventuallyDef_2 (fun t => v (w + t • z)) 0 (-(K * ‖z‖ ^ 2))) →
    ENNReal.ofReal (v w₀ * r ^ (2 * p)) ≤
      ENNReal.ofReal C * ∫⁻ w in {w ∈ Metric.ball w₀ r | eval w Δ ≠ 0}, ENNReal.ofReal (v w)

def auxDef_107 : Prop := ∀ (p : ℕ) (w₀ : Fin p → ℂ) (r : ℝ) (Δ : MvPolynomial (Fin p) ℂ),
  IsPreconnected {w ∈ Metric.ball w₀ r | eval w Δ ≠ 0}

def aux_sym_388 : Prop := derivationSubalgebraComplexDef_2 fun k E _ _ _ _ p _ A₀ τ _ _ y => ∀ c : ℕ, ∃ κ : ℕ, ∀ (Δ : MvPolynomial (Fin p) k)
  (A : Subalgebra k E) (h : A₀ ≤ A) (δ : Fin p → Derivation k A A) (σ : AuxNs38) (J J' : Type) [Fintype J] [Fintype J']
  u u' θ ϑ ν (G : J → aux_sym_123 σ.N A) (G' : J' → aux_sym_123 σ.N' A) (P : AuxNs4935 σ A) (B₀ : ℝ), Δ ≠ 0 →
  A = Algebra.adjoin k (insert (aeval (fun i => (τ i : E)) Δ)⁻¹ (A₀ : Set E)) →
  (∀ (U) (Φ : _ → A →ₐ[k] ℂ), auxDef_2664 (fun i => Subalgebra.inclusion h (τ i)) U Φ → ∀ w ∈ U, ∀ x v,
    fderiv ℂ (fun w' => Φ w' x) w v = ∑ a, v a * Φ w (δ a x)) → ComplexStruct5 k u u' θ ϑ ν G G' P →
  complexNormDef_36 k (fun i => Subalgebra.inclusion h (y i)) G G' P →
  ringHomComplexNormDef_4 k κ (fun i => Subalgebra.inclusion h (τ i)) (fun i => Subalgebra.inclusion h (y i)) G' P →
  (∀ (φ : A →ₐ[k] ℂ) (R : ℝ) v, 1 ≤ R → (∀ i, ‖φ (Subalgebra.inclusion h (y i))‖ ≤ R) →
    ‖complex_aux_5 ϑ δ G' P φ ![v]‖ ≤ B₀ * R ^ c * ‖v‖ * ‖complex_aux_5 ϑ δ G' P φ ![]‖) →
    ∃ B : ℝ, ∀ φ : A →ₐ[k] ℂ,
      ‖complex_aux_5 ϑ δ G' P φ ![]‖ ^ 2 * (1 + ∑ i, ‖φ (Subalgebra.inclusion h (τ i))‖ ^ 2) ≤ B

def derivationSubalgebraComplexDef (Q : ∀ (E : Type) [Field E] [Algebra ℂ E] (p m : ℕ) (A : Subalgebra ℂ E) (_ : Fin p → A)
    (_ : Fin p → Derivation ℂ E E) (_ : Fin p → Derivation ℂ A A) (_ : Fin m → A), Prop) : Prop :=
  ∀ (E : Type) [Field E] [Algebra ℂ E] (p m : ℕ) (A : Subalgebra ℂ E) (τ : Fin p → A)
    (δ₀ : Fin p → Derivation ℂ E E) (δ : Fin p → Derivation ℂ A A) (y : Fin m → A), AuxNs311 (fun i => (τ i : E)) δ₀ →
    AuxNs5473 (fun i => (τ i : E)) δ₀ (fun i => (y i : E)) A → (∀ i (x : A), (δ i x : E) = δ₀ i x) → Q E p m A τ δ₀ δ y

def algHomComplexAnalyticDef : Prop := derivationSubalgebraComplexDef fun E _ _ _ _ A τ _ _ y => ∀ (W : (A →ₐ[ℂ] ℂ) → ℝ) (π : (A →ₐ[ℂ] ℂ) → ℂ) (B : ℝ) (c : ℕ),
  (∃ φ, 0 < W φ) → (∀ φ R, 1 ≤ R → (∀ i, ‖φ (y i)‖ ≤ R) → 0 ≤ W φ ∧ (1 + ‖π φ‖ ^ 2) * W φ ≤ B * R ^ c) →
  (∀ U Φ, auxDef_2664 τ U Φ → ∀ w ∈ U, ContinuousAt (fun w' => W (Φ w')) w ∧
    (W (Φ w) = 0 → ∃ C : ℝ, ∀ᶠ w' in 𝓝 w, W (Φ w') ≤ C * ‖w' - w‖) ∧ (0 < W (Φ w) →
      AnalyticAt ℂ (fun w' => π (Φ w')) w ∧ ∀ z, complexAnalyticEventuallyDef_2 (fun t => W (Φ (w + t • z))) 0 0)) →
    ∃ f g : A, g ≠ 0 ∧ ∀ φ : A →ₐ[ℂ] ℂ, φ g ≠ 0 → 0 < W φ ∧ π φ = φ f / φ g

def algHomComplexEventuallyDef : Prop := derivationSubalgebraComplexDef fun _ _ _ _ _ A τ _ _ _ => ∀ ν : (A →ₐ[ℂ] ℂ) → ℝ,
  (∀ U Φ, auxDef_2664 τ U Φ → ∀ w ∈ U, ∀ᶠ w' in 𝓝 w, ν (Φ w') = ν (Φ w)) → ∀ φ φ', ν φ = ν φ'

structure aux_decl_869 {A J' : Type} [CommRing A] [Algebra ℂ A] {σ : AuxNs38} {p j ρ : ℕ} (ϑ : complexDef_8 σ J')
    (δ : Fin p → Derivation ℂ A A) (G' : J' → aux_sym_123 σ.N' A) (P : AuxNs4935 σ A) (W : (A →ₐ[ℂ] ℂ) → ℝ)
    (f : (Fin ρ × Fin j → Fin p) → A) (g : A) : Prop where
  pos : 0 < ρ ∧ g ≠ 0 ∧ ∃ I, f I = g
  last : ∀ φ (v : Fin (j + 1) → Fin p → ℂ), complex_aux_5 ϑ δ G' P φ v = 0
  gram : ∀ φ : A →ₐ[ℂ] ℂ, φ g ≠ 0 → 0 < W φ ∧ ∀ v : Fin ρ × Fin j → Fin p → ℂ,
    W φ * ‖aux_decl_828 (fun I => φ (f I)) v‖ ^ 2 = matrixDetComplexDef_69 fun a => complex_aux_5 ϑ δ G' P φ fun i => v (a, i)

def AuxNs36 : Prop := derivationSubalgebraComplexDef fun _ _ _ p _ A _ _ δ y => ∀ (σ : AuxNs38) (J J' : Type) [Fintype J] [Fintype J'] u u' θ ϑ ν
  (G : J → aux_sym_123 σ.N A) (G' : J' → aux_sym_123 σ.N' A) (P : AuxNs4935 σ A) (B : ℝ) (c : ℕ), ComplexStruct5 ℂ u u' θ ϑ ν G G' P →
  (∀ (φ : A →ₐ[ℂ] ℂ) (R : ℝ) (j : ℕ) (I : Fin j → Fin p), 1 ≤ R → (∀ i, ‖φ (y i)‖ ≤ R) →
    ‖complex_aux_5 ϑ δ G' P φ fun i => Pi.single (I i) 1‖ ≤ (B * R ^ c) ^ (j + 1)) →
    ∃ (j ρ : ℕ) (W : _) (f : (Fin ρ × Fin j → Fin p) → A) (g : A), aux_decl_869 ϑ δ G' P W f g

def derivationComplexNormDef_2 : Prop := ∀ (A J J' : Type) [CommRing A] [Algebra ℂ A] [Fintype J] [Fintype J'] (σ : AuxNs38) (p j ρ : ℕ)
  u u' θ ϑ ν (τ : Fin p → A) (δ : Fin p → Derivation ℂ A A) (G : J → aux_sym_123 σ.N A) (G' : J' → aux_sym_123 σ.N' A) (P : AuxNs4935 σ A) W
  (f : (Fin ρ × Fin j → Fin p) → A) (g : A), ComplexStruct5 ℂ u u' θ ϑ ν G G' P → aux_decl_869 ϑ δ G' P W f g → IsUnit g →
  (∀ a b, δ a (τ b) = if a = b then 1 else 0) → derivationMatrixDetDef_4 δ fun φ => W φ * (1 + ∑ i, ‖φ (τ i)‖ ^ 2) ^ ρ

def auxDef_4412 {k A J' κ : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] [Fintype κ] {σ : AuxNs38} {p : ℕ}
    (ϑ : complexDef_8 σ J') (ν : (J' → aux_sym_7951 σ.N') → AuxNs4935 σ ℂ → ℝ) (δ : Fin p → Derivation k A A) (G' : J' → aux_sym_123 σ.N' A)
    (P : AuxNs4935 σ A) (M : Matrix (Fin p) (Fin p) A) (a : κ → A) (b : A) : Prop := ∃ B : ℝ, ∀ (φ : A →ₐ[k] ℂ) (j : ℕ)
  (I : Fin j → Fin p), ‖complex_aux_5 ϑ δ G' P φ fun i c => φ (M (I i) c)‖ ^ 2 * ‖φ b‖ ^ (2 * j) ≤
    (B * (1 + ν (aux_sym_10091 (φ : A →+* ℂ) G') (P.aux_sym_10091 (φ : A →+* ℂ)) ^ 2) * ∑ β, ‖φ (a β)‖ ^ 2) ^ j * ‖complex_aux_5 ϑ δ G' P φ ![]‖ ^ 2

def sum_aux_2 : Prop := derivationSubalgebraComplexDef_2 fun k _ _ _ _ _ p _ A _ _ δ _ => ∀ (σ : AuxNs38) (J J' κ : Type) [Fintype J] [Fintype J']
  [Fintype κ] u u' θ ϑ ν (G : J → aux_sym_123 σ.N A) (G' : J' → aux_sym_123 σ.N' A) (P : AuxNs4935 σ A) (M : Matrix (Fin p) (Fin p) A)
  (a : κ → A) (B : ℝ), ComplexStruct5 k u u' θ ϑ ν G G' P → (∀ (φ : A →ₐ[k] ℂ) b,
    ‖θ (aux_sym_10091 (φ : A →+* ℂ) G') (aux_decl_308 δ G' φ fun c => φ (M b c))‖ ^ 2 ≤ B * ∑ i, ‖φ (a i)‖ ^ 2) → auxDef_4412 ϑ ν δ G' P M a 1

def sumDef_187 : Prop := derivationSubalgebraComplexDef_2 fun k _ _ _ _ _ p _ A _ _ δ _ => ∀ (s N n d N' d' r q e' : ℕ) (l S) (J' : Type)
  [Fintype J'] u u' θ ϑ ν (e : AuxNs5078 s N (N - (n + 1)) d) (F : aux_sym_6570 s N A) G' (P : AuxNs4935 ⟨N, n, d, N', d', r, q, e', l, S⟩ A)
  (g : GL (Fin N) A) (t : Fin e.t) (M : Matrix (Fin p) (Fin p) A), ComplexStruct5 (J' := J') k u u' θ ϑ ν (aux_sym_6351 d F) G' P →
  auxDef_4469 d F → auxDef_2101 n d 0 0 (aux_sym_6351 d (aux_sym_6299 g.val F)) → ∃ (m : ℕ) (a : Fin m → A),
    (∀ C : Subring A, (∀ α, (aux_sym_6299 g.val F).coeff α ∈ C ∧ ∀ i, ∑ c, M i c * δ c ((aux_sym_6299 g.val F).coeff α) ∈ C) →
      ∀ β, a β ∈ C) ∧ auxDef_4412 ϑ ν δ G' P M a (mvpolyRingHomCoeffDef (aux_sym_6299 g.val F) (e.φ t) ^ u')

def derivationMatrixRingHomDef : Prop := ∀ (k k' A A' J J' : Type) [Field k] [Field k'] [Algebra k ℂ] [Algebra k' ℂ] [CommRing A]
  [CommRing A'] [Algebra k A] [Algebra k' A'] [Fintype J] [Fintype J'] (σ : AuxNs38) (p : ℕ) u u' θ ϑ ν (j : A →+* A')
  (δ : Fin p → Derivation k A A) (δ' : Fin p → Derivation k' A' A') (G : J → aux_sym_123 σ.N A) (G' : J' → aux_sym_123 σ.N' A)
  (P : AuxNs4935 σ A) (res : (A' →ₐ[k'] ℂ) → A →ₐ[k] ℂ), (∀ φ x, res φ x = φ (j x)) → (∀ a x, δ' a (j x) = j (δ a x)) →
  ComplexStruct5 k u u' θ ϑ ν G G' P → ComplexStruct5 k' u u' θ ϑ ν (aux_sym_10091 j G) (aux_sym_10091 j G') (P.aux_sym_10091 j) ∧
    (∀ φ (i : ℕ) (v : Fin i → Fin p → ℂ), complex_aux_5 ϑ δ' (aux_sym_10091 j G') (P.aux_sym_10091 j) φ v = complex_aux_5 ϑ δ G' P (res φ) v) ∧
    ∀ (κ : Type) [Fintype κ] (M : Matrix (Fin p) (Fin p) A) (a : κ → A) b, auxDef_4412 ϑ ν δ G' P M a b →
      auxDef_4412 ϑ ν δ' (aux_sym_10091 j G') (P.aux_sym_10091 j) (M.map j) (j ∘ a) (j b)

def derivationRingHomAlgHomDef_12 : Prop := derivationDef_97 fun s N n d _ _ p E _ _ τ δ F => ∀ [Algebra aux_sym_4014 ℂ], ∃ (N' d' r q e q' u u' : ℕ)
  (l : _) (S : _) (c : ℝ) (θ : aux_sym_318 N' (Fin q')) (ϑ : _) (ν : _) (G' : Fin q' → aux_sym_123 N' E),
  ComplexNormStruct3 (r * n) d' 0 0 c θ ∧ auxDef_2101 (r * n) d' 0 0 G' ∧ ∀ T : Set E, T.Finite → ∃ (m : ℕ) (A : Subalgebra aux_sym_4014 E)
    (τ₁ : Fin p → A) (y : Fin m → A) (δ₁ : Fin p → Derivation aux_sym_4014 A A) (F₁ : aux_sym_6570 s N A) (G₁ : Fin q' → aux_sym_123 N' A)
    (P : AuxNs4935 ⟨N, n, d, N', d', r, q, e, l, S⟩ A) (B : ℝ), (fun i => (τ₁ i : E)) = τ ∧
    AuxNs5473 τ δ (fun i => (y i : E)) A ∧ T ⊆ A ∧ (∀ i (x : A), (δ₁ i x : E) = δ i x) ∧ map (A.val : A →+* E) F₁ = F ∧
    aux_sym_10091 (A.val : A →+* E) G₁ = G' ∧ ComplexStruct5 aux_sym_4014 u u' θ ϑ ν (aux_sym_6351 d F₁) G₁ P ∧
      ∀ φ : A →ₐ[aux_sym_4014] ℂ, ‖complex_aux_5 ϑ δ₁ G₁ P φ ![]‖ ^ 2 * (1 + ∑ i, ‖φ (τ₁ i)‖ ^ 2) ≤ B

def derivationMatrixAlgHomDef_2 (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (p : ℕ) (A : Subalgebra k E) (τ : Fin p → A)
    (δ : Fin p → Derivation k A A) : Prop := ∀ (σ : AuxNs38) (J J' H : Type) [Fintype J] [Fintype J'] [Fintype H]
  (κ : H → Type) [∀ h, Fintype (κ h)] u u' θ ϑ ν (G : J → aux_sym_123 σ.N A) (G' : J' → aux_sym_123 σ.N' A) (P : AuxNs4935 σ A)
  (M : H → Matrix (Fin p) (Fin p) A) (a : ∀ h, κ h → A) (b : H → A) (B : ℝ), 0 < p → ComplexStruct5 k u u' θ ϑ ν G G' P →
  (∀ φ : A →ₐ[k] ℂ, ‖complex_aux_5 ϑ δ G' P φ ![]‖ ^ 2 * (1 + ∑ i, ‖φ (τ i)‖ ^ 2) ≤ B) →
  (∀ h, auxDef_4412 ϑ ν δ G' P (M h) (a h) (b h)) → (∃ h, M h = 1 ∧ IsUnit (b h)) →
    ∃ (m : ℕ) (π : (Fin m → Fin p) → E), π ≠ 0 ∧ ∀ O : ValuationSubring E, Over k O → ∀ h, (∀ β, (a h β : E) ∈ O) →
      O.valuation (b h : E) = 1 → ∀ i (I : Fin m → Fin p), (aux_sym_62 τ i : A) * aux_decl_828 π (fun t c => (M h (I t) c : E)) ∈ O

def complexDef_22 : Prop := derivationSubalgebraComplexDef fun E _ _ p _ A τ _ δ _ => derivationMatrixAlgHomDef_2 ℂ E p A τ δ

def ringHomAlgHomComplexDef_12 : Prop := ∀ (k E : Type) [Field k] [IsAlgClosed k] [Algebra k ℂ] [Field E] [Algebra k E] (p : ℕ)
  (τ : Fin p → E) (δ : Fin p → Derivation k E E), AuxNs311 τ δ → ∃ (E' : Type) (_ : Field E') (_ : Algebra ℂ E')
    (j : E →+* E') (δ' : Fin p → Derivation ℂ E' E'), AuxNs311 (j ∘ τ) δ' ∧
    (∀ c, j (algebraMap k E c) = algebraMap ℂ E' (algebraMap k ℂ c)) ∧ (∀ a x, δ' a (j x) = j (δ a x)) ∧
    IntermediateField.adjoin ℂ (Set.range j) = ⊤ ∧
    (∀ x : E', (∀ O : ValuationSubring E', Over ℂ O → Set.range j ⊆ O → x ∈ O) → x ∈ Submodule.span ℂ (Set.range j)) ∧
    ∀ O : ValuationSubring E, Over k O → ∃ O' : ValuationSubring E', Over ℂ O' ∧ O'.comap j = O ∧
      ∀ (q : ℕ) (c : Fin q → ℂ) (x : Fin q → E), LinearIndependent k c → ∑ i, c i • j (x i) ∈ O' → ∀ i, x i ∈ O

def auxDef_8913 : Prop := derivationSubalgebraComplexDef_2 fun k E _ _ _ _ p _ A τ _ δ _ => IsAlgClosed k → derivationMatrixAlgHomDef_2 k E p A τ δ

def AuxNs2660 : Prop := ∀ (k E : Type) [Field k] [CharZero k] [Field E] [Algebra k E] (p : ℕ) (τ : Fin p → E) (T : Set E),
  (⊤ : IntermediateField k E).FG → IsTranscendenceBasis k τ → T.Finite →
    ∃ (q : ℕ) (A : Fin q → Subalgebra k E) (e : Fin q → E) (D : Fin q → Fin p → Derivation k E E) (z : Fin q → Fin p → E),
      (∀ ν, derivationSubalgebraDef_7 T (A ν) (e ν) (D ν)) ∧ ∀ O : ValuationSubring E, Over k O → ∃ ν, (∀ a ∈ A ν, a ∈ O) ∧
        (∀ b i, D ν b (z ν i) / z ν i ∈ O) ∧ O.valuation (Matrix.of fun b i => D ν b (z ν i) / z ν i).det = 1

def matrixCoeffDef_4 : Prop := derivationDef_97 fun s N n d _ _ p E _ _ τ δ F => ∀ (J : Type) [Finite J] (h : J → GL (Fin N) E), 0 < p →
  ∃ (m : ℕ) (π : (Fin m → Fin p) → E), π ≠ 0 ∧ ∀ O : ValuationSubring E, Over aux_sym_4014 O →
    (∃ (z : Fin p → E) (M' : Matrix (Fin p) (Fin p) E), M' * (Matrix.of fun a b => δ a (z b) / z b) = 1 ∧
      ∀ i (I : Fin m → Fin p), aux_sym_62 τ i * aux_decl_828 π (fun t => M' (I t)) ∈ O) ∧
    ∀ j, AuxNs6688 (N - (n + 1)) d O (aux_sym_6299 (h j).val F) → ∃ (α : Fin p → aux_sym_384 s N →₀ ℕ) (M' : Matrix (Fin p) (Fin p) E),
      M' * (Matrix.of fun a b => δ a ((aux_sym_6299 (h j).val F).coeff (α b))) = 1 ∧
        ∀ i (I : Fin m → Fin p), aux_sym_62 τ i * aux_decl_828 π (fun t => M' (I t)) ∈ O

def derivationMatrixCoeffDef_2 : Prop := ∀ (s N n d a b p : ℕ) (L J : Type) [Field L] [CharZero L] [IsAlgClosed L] [Finite J]
  (τ : Fin p → L) (F : aux_sym_6570 s N L) (h : J → GL (Fin N) L), 0 < a → 0 < b → 0 < p → AlgebraicIndependent ℚ τ →
  AuxNs2921 n d a b F → (∀ (D : Derivation ℚ L L) Y, derivationCoeffSumDef D F = mvpolyMatrixSumDef_6 Y F → ∀ a, D (τ a) = 0) →
  (∀ D : Derivation ℚ L L, (∀ a, D (τ a) = 0) → derivationCoeffSumDef D F = 0 ∧ ∀ j i i', D ((h j).val i i') = 0) →
  ∃ (m : ℕ) (π : (Fin m → Fin p) → L), π ≠ 0 ∧ ∀ O : ValuationSubring L, Over ℚ O →
    (∃ (z : Fin p → L) (M M' : Matrix (Fin p) (Fin p) L), M' * Mᵀ = 1 ∧
      (∀ (D : Derivation ℚ L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
        ∀ i (I : Fin m → Fin p), aux_sym_62 τ i * aux_decl_828 π (fun t => M' (I t)) ∈ O) ∧
    ∀ j, AuxNs6688 (N - (n + 1)) d O (aux_sym_6299 (h j).val F) → ∃ (α : Fin p → aux_sym_384 s N →₀ ℕ) (M M' : Matrix (Fin p) (Fin p) L),
      M' * Mᵀ = 1 ∧ (∀ (D : Derivation ℚ L L) b, ∑ a, M b a * D (τ a) = D ((aux_sym_6299 (h j).val F).coeff (α b))) ∧
        ∀ i (I : Fin m → Fin p), aux_sym_62 τ i * aux_decl_828 π (fun t => M' (I t)) ∈ O

def algHomComapDef_7 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (p m : ℕ) (τ : Fin p → K)
  (π : (Fin m → Fin p) → AlgebraicClosure K), π ≠ 0 → ∃ (m' : ℕ) (π' : (Fin m' → Fin p) → K), π' ≠ 0 ∧
    ∀ (O : ValuationSubring K) (Z : Set K), (∀ O' : ValuationSubring (AlgebraicClosure K),
      O'.comap (algebraMap K _) = O → derivationMatrixAlgHomDef k O' Z τ π) → derivationSumDef_8 k O Z τ π'

def intermediateFieldAlgHomCoeffDef : Prop := ∀ (s N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (F : aux_sym_6570 s N K) (𝒯 : Set (Set K)), 0 < a →
  0 < b → AuxNs2921 n d a b F → 𝒯.Finite →
  (∀ T ∈ 𝒯, ∀ O : ValuationSubring K, Over ℚ O → T ⊆ O → auxDef_105 (N - (n + 1)) d O F) →
    ∃ (p m : ℕ) (τ : Fin p → K) (π : (Fin m → Fin p) → K) (g : GL (Fin N) (AlgebraicClosure K)),
      AlgebraicIndependent ℚ τ ∧ π ≠ 0 ∧
      (∀ α, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
        ((aux_sym_6299 g.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) ∧
      ∀ O : ValuationSubring K, Over ℚ O → derivationSumDef_8 ℚ O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ π

def intermediateFieldMvpolyIdealDef_10 : Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (MvPolynomial (Fin N) K))
  (𝒯 : Set (Set K)), 0 < a → 0 < b → AuxNs6188 n d a b I → mvpolyIdealDef_45 I → 𝒯.Finite →
  (∀ T ∈ 𝒯, ∀ O : ValuationSubring K, Over ℚ O → T ⊆ O → AuxNs919 n d a b O I) →
    ∃ (p m : ℕ) (τ : Fin p → K) (π : (Fin m → Fin p) → K) (h : GL (Fin N) (AlgebraicClosure K))
      (G : Set (MvPolynomial (Fin N) (AlgebraicClosure K))), AlgebraicIndependent ℚ τ ∧ π ≠ 0 ∧
      (∀ f ∈ G, ∀ α, IsAlgebraic
        (IntermediateField.adjoin ℚ (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a))) (f.coeff α)) ∧
      (∀ f, f ∈ move h (I.map (map (algebraMap K (AlgebraicClosure K)))) ↔ aux_sym_305 (Ideal.span G) f) ∧
      ∀ O : ValuationSubring K, Over ℚ O → derivationSumDef_8 ℚ O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ π

end aux_sym_7646
