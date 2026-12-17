import Proofs.MvPolynomial.MvpolyMatrixDet128

noncomputable section

open MvPolynomial Topology aux_sym_4033 MeasureTheory
open Filter hiding map
open scoped InnerProductSpace

namespace aux_sym_7646

structure AuxNs38 where
  (N n d N' d' r q e : ℕ)
  l : Fin q → Fin r → Fin N
  S : Fin q → Fin r → Fin n → Fin N

structure AuxNs4935 (σ : AuxNs38) (A : Type) [CommRing A] where
  h : Fin σ.q → aux_sym_123 σ.N' A
  u : Fin σ.q → aux_sym_123 σ.N' A
  ψ : Fin σ.q → Fin σ.r → Fin σ.N → aux_sym_123 σ.N' A

variable {σ : AuxNs38} {A J J' : Type} [CommRing A] {p : ℕ}

def AuxNs4935.aux_sym_10091 {B : Type} [CommRing B] (φ : A →+* B) (P : AuxNs4935 σ A) : AuxNs4935 σ B :=
  ⟨fun β => map φ (P.h β), fun β => map φ (P.u β), fun β i j => map φ (P.ψ β i j)⟩

def AuxNs4935.aux_sym_283 (P : AuxNs4935 σ A) {k : Type} [Field k] (φ : A →+* k) (β : Fin σ.q) (x : Fin σ.N' → k) (i : Fin σ.r) :
    Fin σ.N → k := fun j => eval₂ φ x (P.ψ β i j) / eval₂ φ x (P.h β)

def AuxNs4935.aux_sym_198 (P : AuxNs4935 σ A) {k : Type} [Field k] (φ : A →+* k) (β : Fin σ.q) (x : Fin σ.N' → k)
    (w : Fin σ.r × Fin σ.n → Fin σ.N' → k) : k := eval₂ φ x (P.u β) / eval₂ φ x (P.h β) *
  (Matrix.of fun a b : Fin σ.r × Fin σ.n => ∑ m, eval₂ φ x (P.h β * pderiv m (P.ψ β b.1 (σ.S β b.1 b.2)) -
    P.ψ β b.1 (σ.S β b.1 b.2) * pderiv m (P.h β)) / eval₂ φ x (P.h β) ^ 2 * w a m).det

structure AuxStruct46 (G : J → aux_sym_123 σ.N A) (G' : J' → aux_sym_123 σ.N' A) (P : AuxNs4935 σ A) : Prop where
  hom : ∀ β, (P.h β).IsHomogeneous σ.e ∧ (P.u β).IsHomogeneous σ.e ∧
    ∀ i, P.ψ β i (σ.l β i) = P.h β ∧ ∀ j, (P.ψ β i j).IsHomogeneous σ.e
  aux_sym_8060 : ∀ (k : Type) [Field k] (φ : A →+* k) x, aux_sym_7508 (gen G') φ x → (∃ β, eval₂ φ x (P.h β) ≠ 0) ∧
    ∀ β, eval₂ φ x (P.h β) ≠ 0 → (∀ i, aux_sym_7508 (gen G) φ (P.aux_sym_283 φ β x i)) ∧ ∀ β', eval₂ φ x (P.h β') ≠ 0 →
      (∀ i, ∃ t : k, P.aux_sym_283 φ β' x i = t • P.aux_sym_283 φ β x i) ∧
        ∀ w, (∀ a, w a ∈ aux_decl_207 (gen G') φ x) → P.aux_sym_198 φ β' x w = P.aux_sym_198 φ β x w

structure AuxNs151 (U : Set (Fin p → ℂ)) (G : (Fin p → ℂ) → J → aux_sym_7951 σ.N) (G' : (Fin p → ℂ) → J' → aux_sym_7951 σ.N')
    (P : (Fin p → ℂ) → AuxNs4935 σ ℂ) : Prop where
  base : aux_decl_738 σ.n σ.d 0 0 U G
  top : aux_decl_738 (σ.r * σ.n) σ.d' 0 0 U G'
  holo : ∀ β, complexCoeffDef_6 U (fun y => (P y).h β) ∧ complexCoeffDef_6 U (fun y => (P y).u β) ∧ ∀ i j, complexCoeffDef_6 U fun y => (P y).ψ β i j
  patch : ∀ y ∈ U, AuxStruct46 (G y) (G' y) (P y)

abbrev complexDef_8 (σ : AuxNs38) (J' : Type) : Type :=
  (J' → aux_sym_7951 σ.N') → AuxNs4935 σ ℂ → ∀ j : ℕ, MultilinearMap ℂ (fun _ : Fin j => J' → aux_sym_7951 σ.N') complexDef_525

def aux_sym_333 (ϑ : complexDef_8 σ J') (G' : (Fin p → ℂ) → J' → aux_sym_7951 σ.N') (P : (Fin p → ℂ) → AuxNs4935 σ ℂ) (y : Fin p → ℂ) {j : ℕ}
    (v : Fin j → Fin p → ℂ) : complexDef_525 := ϑ (G' y) (P y) j fun i => aux_sym_2737 σ.d' G' y (v i)

def complexDef_330 (J J' : Type) (Q : ∀ (p : ℕ) (_ : Set (Fin p → ℂ)) (_ : (Fin p → ℂ) → J → aux_sym_7951 σ.N)
    (_ : (Fin p → ℂ) → J' → aux_sym_7951 σ.N') (_ : (Fin p → ℂ) → AuxNs4935 σ ℂ), Prop) : Prop :=
  ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G G' P, AuxNs151 U G G' P → Q p U G G' P

structure MeasurableIntegralMatrixStruct (J : Type) (u u' : ℕ) (θ : aux_sym_318 σ.N' J') (ϑ : complexDef_8 σ J') (ν : (J' → aux_sym_7951 σ.N') → AuxNs4935 σ ℂ → ℝ) : Prop where
  nil : complexDef_330 J J' fun _ U _ G' P => ∀ y ∈ U, ∀ v : Fin (σ.r * σ.n + 1) → _, aux_sym_333 ϑ G' P y v = 0
  const : complexDef_330 J J' fun _ U _ G' P => ∀ y ∈ U, ∀ᶠ y' in 𝓝 y, ν (G' y') (P y') = ν (G' y) (P y)
  step : complexDef_330 J J' fun _ U _ G' P => ∀ y ∈ U, ∀ (j : ℕ) (v₀) (v : Fin j → _),
    ‖aux_sym_333 ϑ G' P y (Fin.cons v₀ v : Fin (j + 1) → _)‖ ≤ ν (G' y) (P y) * ‖aux_sym_5344 σ.d' θ G' y v₀‖ * ‖aux_sym_333 ϑ G' P y v‖
  aux_sym_5811 : complexDef_330 J J' fun p U _ G' P => ∀ y ∈ U, ∃ (m : ℕ) (T : (Fin p → ℂ) → (Fin m → ℂ) →ₗ[ℂ] complexDef_525),
    (∀ a b, ContinuousAt (fun y' => ⟪T y' a, T y' b⟫_ℂ) y) ∧ Function.Injective (T y) ∧ ∀ (j : ℕ) (v : Fin j → _),
      ∃ η : (Fin p → ℂ) → Fin m → ℂ, AnalyticAt ℂ η y ∧ ∀ᶠ y' in 𝓝 y, aux_sym_333 ϑ G' P y' v = T y' (η y')
  last : complexDef_330 J J' fun p U _ G' P => ∀ y ∈ U, ∀ (j m : ℕ) (v : Fin m → Fin j → Fin p → ℂ),
    (∀ a v₀, aux_sym_333 ϑ G' P y (Fin.cons v₀ (v a) : Fin (j + 1) → _) = 0) → 0 < matrixDetComplexDef_69 (fun a => aux_sym_333 ϑ G' P y (v a)) → ∀ w,
      complexAnalyticEventuallyDef_2 (fun t => matrixDetComplexDef_69 fun a => aux_sym_333 ϑ G' P (y + t • w) (v a)) 0 0
  first : complexDef_330 J J' fun _ U _ G' P => ∀ y ∈ U, aux_sym_333 ϑ G' P y ![] ≠ 0 → ∀ w,
    complexAnalyticEventuallyDef_2 (fun t => ‖aux_sym_333 ϑ G' P (y + t • w) ![]‖ ^ 2) 0 (-(‖aux_sym_333 ϑ G' P y ![w]‖ ^ 2 / ‖aux_sym_333 ϑ G' P y ![]‖ ^ 2))
  ne : complexDef_330 J J' fun _ U _ G' P => ∀ y ∈ U, aux_sym_333 ϑ G' P y ![] = 0 → ∀ x ∈ aux_decl_194 (G' y), ∀ β w,
    (∀ a, w a ∈ aux_decl_207 (gen (G' y)) (RingHom.id ℂ) x) → (P y).aux_sym_198 (RingHom.id ℂ) β x w = 0
  link : ∃ B : ℝ, complexDef_330 J J' fun p U G G' P => ∀ (G₁ : (Fin p → ℂ) → J → aux_sym_7951 σ.N)
    (g : (Fin p → ℂ) → Matrix (Fin σ.N) (Fin σ.N) ℂ), aux_decl_738 σ.n σ.d 0 0 U G₁ →
    (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ aux_decl_194 (G₁ y) ↔ (g y).mulVec x ∈ aux_decl_194 (G y)) →
    ∀ y ∈ U, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ) (R ρ : ℝ), 1 ≤ R → 0 ≤ ρ →
      (∀ m α, ‖(G₁ y m).coeff α‖ ≤ R ∧ ∀ i, ‖(aux_sym_2737 σ.d G₁ y (v i) m).coeff α‖ ≤ 1) →
      (∀ x ∈ aux_decl_194 (G₁ y), ‖x‖ = 1 → ∃ (ι : Fin (σ.N - (σ.n + 1)) → J) (κ : Fin (σ.N - (σ.n + 1)) → Fin σ.N),
        ρ ≤ ‖eval x (aux_sym_14 (G₁ y) ι κ)‖) →
      ‖aux_sym_333 ϑ G' P y v‖ * ρ ^ (u' * j) ≤ (B * R ^ u) ^ j * ‖aux_sym_333 ϑ G' P y ![]‖
  sup : complexDef_330 J J' fun _ U G G' P => ∀ y ∈ U, ∀ s : ℝ, (∀ x ∈ aux_decl_194 (G' y), ∀ β, eval x ((P y).h β) ≠ 0 →
      ∀ w : Fin σ.r → Fin (σ.n + 1) → Fin σ.N → ℂ,
        (∀ i, (∀ a, w i a ∈ aux_decl_207 (gen (G y)) (RingHom.id ℂ) ((P y).aux_sym_283 (RingHom.id ℂ) β x i)) ∧
          ∀ S : Fin (σ.n + 1) → Fin σ.N,
            ‖(Matrix.of fun a b => w i a (S b)).det‖ ≤ ‖(P y).aux_sym_283 (RingHom.id ℂ) β x i‖ ^ (σ.n + 1)) →
        ‖eval x ((P y).u β) / eval x ((P y).h β) *
          ∏ i, (Matrix.of fun a b => w i a ((Fin.cons (σ.l β i) (σ.S β i) : Fin (σ.n + 1) → _) b)).det‖ ≤ s) →
    ‖aux_sym_333 ϑ G' P y ![]‖ ^ 2 ≤ ν (G' y) (P y) * s ^ 2
  mass : complexDef_330 J J' fun p U _ G' P => Nonempty (Fin σ.q) →
    ∃ (D : ℕ → Set ((Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ)))
      (x : ℕ → (Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ) → Fin σ.N' → ℂ) (β : ℕ → Fin σ.q),
      (∀ i, MeasurableSet (D i) ∧ ∀ z ∈ D i, z.1 ∈ U ∧ AnalyticAt ℂ (x i) z ∧ eval (x i z) ((P z.1).h (β i)) ≠ 0 ∧
        (∀ᶠ z' in 𝓝 z, x i z' ∈ aux_decl_194 (G' z'.1)) ∧
        ∀ i', ∀ z' ∈ D i', ∀ t : ℂ, z'.1 = z.1 → x i' z' = t • x i z → i' = i ∧ z' = z) ∧
      ∀ y ∈ U, ENNReal.ofReal (‖aux_sym_333 ϑ G' P y ![]‖ ^ 2) ≤ ∑' i, ∫⁻ z in {z | (y, z) ∈ D i},
        ‖(P y).aux_sym_198 (RingHom.id ℂ) (β i) (x i (y, z)) fun a => fderiv ℂ (x i) (y, z) (0, Pi.single a 1)‖ₑ ^ 2

def aux_sym_10866 : Prop := ∀ N n d : ℕ, ∃ u u' : ℕ, ∀ (σ : AuxNs38) (J J' : Type) [Fintype J] [Fintype J'], σ.N = N → σ.n = n →
  σ.d = d → ∃ (c : ℝ) (θ : aux_sym_318 σ.N' J') (ϑ : complexDef_8 σ J') (ν : (J' → aux_sym_7951 σ.N') → AuxNs4935 σ ℂ → ℝ),
    ComplexNormStruct3 (σ.r * σ.n) σ.d' 0 0 c θ ∧ MeasurableIntegralMatrixStruct J u u' θ ϑ ν

end aux_sym_7646
