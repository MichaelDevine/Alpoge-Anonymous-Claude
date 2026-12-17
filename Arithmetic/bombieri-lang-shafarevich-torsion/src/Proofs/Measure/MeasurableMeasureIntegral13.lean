import Proofs.Measure.MeasurableMeasureIntegral32
import Proofs.Measure.MeasurableMeasureIntegralDefs6

noncomputable section

open MvPolynomial Topology aux_sym_4033 MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped InnerProductSpace ContDiff ComplexOrder

namespace aux_sym_7646

variable {σ : AuxNs38} {J' : Type}

def aux_sym_995.aux_sym_209 (J : Type) (ϑ : complexDef_8 σ J') : Prop :=
  complexDef_330 J J' fun _ U _ G' P => ∀ y ∈ U, ∀ v : Fin (σ.r * σ.n + 1) → _, aux_sym_333 ϑ G' P y v = 0
def aux_sym_995.const (J : Type) (ν : (J' → aux_sym_7951 σ.N') → AuxNs4935 σ ℂ → ℝ) : Prop :=
  complexDef_330 J J' fun _ U _ G' P => ∀ y ∈ U, ∀ᶠ y' in 𝓝 y, ν (G' y') (P y') = ν (G' y) (P y)
def aux_sym_995.aux_sym_302 (J : Type) (θ : aux_sym_318 σ.N' J') (ϑ : complexDef_8 σ J') (ν : (J' → aux_sym_7951 σ.N') → AuxNs4935 σ ℂ → ℝ) : Prop :=
  complexDef_330 J J' fun _ U _ G' P => ∀ y ∈ U, ∀ (j : ℕ) (v₀) (v : Fin j → _),
    ‖aux_sym_333 ϑ G' P y (Fin.cons v₀ v : Fin (j + 1) → _)‖ ≤ ν (G' y) (P y) * ‖aux_sym_5344 σ.d' θ G' y v₀‖ * ‖aux_sym_333 ϑ G' P y v‖
def aux_sym_995.aux_sym_5811 (J : Type) (ϑ : complexDef_8 σ J') : Prop :=
  complexDef_330 J J' fun p U _ G' P => ∀ y ∈ U, ∃ (m : ℕ) (T : (Fin p → ℂ) → (Fin m → ℂ) →ₗ[ℂ] complexDef_525),
    (∀ a b, ContinuousAt (fun y' => ⟪T y' a, T y' b⟫_ℂ) y) ∧ Function.Injective (T y) ∧ ∀ (j : ℕ) (v : Fin j → _),
      ∃ η : (Fin p → ℂ) → Fin m → ℂ, AnalyticAt ℂ η y ∧ ∀ᶠ y' in 𝓝 y, aux_sym_333 ϑ G' P y' v = T y' (η y')
def aux_sym_995.aux_decl_348 (J : Type) (ϑ : complexDef_8 σ J') : Prop :=
  complexDef_330 J J' fun p U _ G' P => ∀ y ∈ U, ∀ (j m : ℕ) (v : Fin m → Fin j → Fin p → ℂ),
    (∀ a v₀, aux_sym_333 ϑ G' P y (Fin.cons v₀ (v a) : Fin (j + 1) → _) = 0) → 0 < matrixDetComplexDef_69 (fun a => aux_sym_333 ϑ G' P y (v a)) → ∀ w,
      complexAnalyticEventuallyDef_2 (fun t => matrixDetComplexDef_69 fun a => aux_sym_333 ϑ G' P (y + t • w) (v a)) 0 0
def aux_sym_995.first (J : Type) (ϑ : complexDef_8 σ J') : Prop :=
  complexDef_330 J J' fun _ U _ G' P => ∀ y ∈ U, aux_sym_333 ϑ G' P y ![] ≠ 0 → ∀ w,
    complexAnalyticEventuallyDef_2 (fun t => ‖aux_sym_333 ϑ G' P (y + t • w) ![]‖ ^ 2) 0 (-(‖aux_sym_333 ϑ G' P y ![w]‖ ^ 2 / ‖aux_sym_333 ϑ G' P y ![]‖ ^ 2))
def aux_sym_995.aux_sym_82 (J : Type) (ϑ : complexDef_8 σ J') : Prop :=
  complexDef_330 J J' fun _ U _ G' P => ∀ y ∈ U, aux_sym_333 ϑ G' P y ![] = 0 → ∀ x ∈ aux_decl_194 (G' y), ∀ β w,
    (∀ a, w a ∈ aux_decl_207 (gen (G' y)) (RingHom.id ℂ) x) → (P y).aux_sym_198 (RingHom.id ℂ) β x w = 0
def aux_sym_995.aux_sym_307 (J : Type) (u u' : ℕ) (ϑ : complexDef_8 σ J') : Prop :=
  ∃ B : ℝ, complexDef_330 J J' fun p U G G' P => ∀ (G₁ : (Fin p → ℂ) → J → aux_sym_7951 σ.N)
    (g : (Fin p → ℂ) → Matrix (Fin σ.N) (Fin σ.N) ℂ), aux_decl_738 σ.n σ.d 0 0 U G₁ →
    (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ aux_decl_194 (G₁ y) ↔ (g y).mulVec x ∈ aux_decl_194 (G y)) →
    ∀ y ∈ U, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ) (R ρ : ℝ), 1 ≤ R → 0 ≤ ρ →
      (∀ m α, ‖(G₁ y m).coeff α‖ ≤ R ∧ ∀ i, ‖(aux_sym_2737 σ.d G₁ y (v i) m).coeff α‖ ≤ 1) →
      (∀ x ∈ aux_decl_194 (G₁ y), ‖x‖ = 1 → ∃ (ι : Fin (σ.N - (σ.n + 1)) → J) (κ : Fin (σ.N - (σ.n + 1)) → Fin σ.N),
        ρ ≤ ‖eval x (aux_sym_14 (G₁ y) ι κ)‖) →
      ‖aux_sym_333 ϑ G' P y v‖ * ρ ^ (u' * j) ≤ (B * R ^ u) ^ j * ‖aux_sym_333 ϑ G' P y ![]‖
def aux_sym_995.aux_decl_213 (J : Type) (ϑ : complexDef_8 σ J') (ν : (J' → aux_sym_7951 σ.N') → AuxNs4935 σ ℂ → ℝ) : Prop :=
  complexDef_330 J J' fun _ U G G' P => ∀ y ∈ U, ∀ s : ℝ, (∀ x ∈ aux_decl_194 (G' y), ∀ β, eval x ((P y).h β) ≠ 0 →
      ∀ w : Fin σ.r → Fin (σ.n + 1) → Fin σ.N → ℂ,
        (∀ i, (∀ a, w i a ∈ aux_decl_207 (gen (G y)) (RingHom.id ℂ) ((P y).aux_sym_283 (RingHom.id ℂ) β x i)) ∧
          ∀ S : Fin (σ.n + 1) → Fin σ.N,
            ‖(Matrix.of fun a b => w i a (S b)).det‖ ≤ ‖(P y).aux_sym_283 (RingHom.id ℂ) β x i‖ ^ (σ.n + 1)) →
        ‖eval x ((P y).u β) / eval x ((P y).h β) *
          ∏ i, (Matrix.of fun a b => w i a ((Fin.cons (σ.l β i) (σ.S β i) : Fin (σ.n + 1) → _) b)).det‖ ≤ s) →
    ‖aux_sym_333 ϑ G' P y ![]‖ ^ 2 ≤ ν (G' y) (P y) * s ^ 2
def aux_sym_995.aux_sym_127 (J : Type) (ϑ : complexDef_8 σ J') : Prop :=
  complexDef_330 J J' fun p U _ G' P => Nonempty (Fin σ.q) →
    ∃ (D : ℕ → Set ((Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ)))
      (x : ℕ → (Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ) → Fin σ.N' → ℂ) (β : ℕ → Fin σ.q),
      (∀ i, MeasurableSet (D i) ∧ ∀ z ∈ D i, z.1 ∈ U ∧ AnalyticAt ℂ (x i) z ∧ eval (x i z) ((P z.1).h (β i)) ≠ 0 ∧
        (∀ᶠ z' in 𝓝 z, x i z' ∈ aux_decl_194 (G' z'.1)) ∧
        ∀ i', ∀ z' ∈ D i', ∀ t : ℂ, z'.1 = z.1 → x i' z' = t • x i z → i' = i ∧ z' = z) ∧
      ∀ y ∈ U, ENNReal.ofReal (‖aux_sym_333 ϑ G' P y ![]‖ ^ 2) ≤ ∑' i, ∫⁻ z in {z | (y, z) ∈ D i},
        ‖(P y).aux_sym_198 (RingHom.id ℂ) (β i) (x i (y, z)) fun a => fderiv ℂ (x i) (y, z) (0, Pi.single a 1)‖ₑ ^ 2

end aux_sym_7646

namespace aux_sym_7646.aux_sym_8701
open aux_sym_4033.aux_sym_8701

variable {σ : AuxNs38} {J J' : Type}

def aux_sym_7649 (p : E (σ.r * σ.n) → E σ.N') (y : E (σ.r * σ.n)) (a : Fin σ.r × Fin σ.n) : E σ.N' := aux_decl_36 p y (finProdFinEquiv a)

def ringHomComplexEvalDef_3 (G' : J' → aux_sym_7951 σ.N') (P : AuxNs4935 σ ℂ) {Z : AuxNs6851 (σ.r * σ.n)} (ε : Z.M → aux_sym_5046 σ.N') (Ω : Z.M → ℂ) : Prop :=
  AuxNs103 (n := σ.r * σ.n) Ω ∧ ∀ (c : AuxStruct121 (σ.r * σ.n) Z.M) p x β, complexDerivDef_28 c → aux_sym_5591 G' ε c p x → eval (p (c x)) (P.h β) ≠ 0 →
    detComplexDef_3 Ω c (c x) = P.aux_sym_198 (RingHom.id ℂ) β (p (c x)) (aux_sym_7649 p (c x))
def ringHomComplexEvalDef (G' : J' → aux_sym_7951 σ.N') (P : AuxNs4935 σ ℂ) {M : Type} (ε : M → aux_sym_5046 σ.N') (g : aux_sym_5046 σ.N) (e : Fin σ.r → M → aux_sym_5046 σ.N) :
    Prop := ∀ x ∈ aux_decl_194 G', ∀ β z i, eval x (P.h β) ≠ 0 → ε z = aux_sym_3763 x → e i z = aux_sym_3763 (g *ᵥ P.aux_sym_283 (RingHom.id ℂ) β x i)

structure AuxStruct29 (σ : AuxNs38) (J' : Type) where
  m : ℕ
  𝒢 : AuxNs3443 (σ.r * σ.n) (Fin m → ℂ)
  Z : (J' → aux_sym_7951 σ.N') → AuxNs6851 (σ.r * σ.n)
  ε : ∀ G', (Z G').M → aux_sym_5046 σ.N'
  K : ∀ G', AuxNs400 𝒢 (Z G')
  Ω : ∀ G', AuxNs4935 σ ℂ → (Z G').M → ℂ
  e : ∀ G', AuxNs4935 σ ℂ → Fin σ.r → (Z G').M → aux_sym_5046 σ.N
  γ : ∀ G', AuxNs4935 σ ℂ → Fin σ.r → (Z G').M → aux_sym_5046 (σ.r * σ.n)
  θ : aux_sym_318 σ.N' J'
  ϑ : complexDef_8 σ J'

def AuxStruct29.ν (D : AuxStruct29 σ J') (G' : J' → aux_sym_7951 σ.N') (P : AuxNs4935 σ ℂ) : ℝ := √((D.K G').aux_sym_332 : ℝ) +
  (σ.N : ℝ) ^ ((σ.n + 1) * σ.r) * |∫ x, (∑ i, D.γ G' P i x).det.re / ((D.Z G').g x).det.re ∂(D.K G').μ|

def AuxStruct29.AuxNs149 (D : AuxStruct29 σ J') (J : Type) : Prop := ∀ G',
  (∃ (Z' : AuxNs6851 (σ.r * σ.n)) (ε' : Z'.M → aux_sym_5046 σ.N'), AuxNs244 σ.d' G' Z' ε') → AuxNs244 σ.d' G' (D.Z G') (D.ε G') ∧
    (∀ k, (D.K G').aux_sym_332 = k → ∃ (b : Fin k → Completion (D.K G').S) (ι : EuclideanSpace ℂ (Fin k × Fin k) →ₗᵢ[ℂ] complexDef_525)
      (ι' : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] complexDef_525), (D.K G').P.AuxNs564 b ∧
      (∀ ξ μ, auxDef_6963 σ.d' G' ξ (D.ε G') μ → D.θ G' ξ = ((√(k : ℝ) : ℝ) : ℂ)⁻¹ • ι (aux_sym_317 (auxDef_10385 b ((D.K G').aux_sym_1211 μ)))) ∧
      ∀ P (j : ℕ) (ξ : Fin j → _) (μ : Fin j → _), (∀ i, auxDef_6963 σ.d' G' (ξ i) (D.ε G') (μ i)) →
        D.ϑ G' P j ξ = ι' (ev ((D.K G').aux_sym_205 b (List.ofFn μ) (D.Ω G' P)))) ∧
    ∀ (G : J → aux_sym_7951 σ.N) P, AuxStruct46 G G' P → ringHomComplexEvalDef_3 G' P (D.ε G') (D.Ω G' P) ∧ ringHomComplexEvalDef G' P (D.ε G') 1 (D.e G' P) ∧
      ∀ i, nhdsDef_4 (D.e G' P i) (D.γ G' P i)

def auxDef_5036 (q : ∀ (σ : AuxNs38) (J J' : Type) [Fintype J] [Fintype J'] (h_step_52147 : AuxStruct29 σ J'), Prop) : Prop :=
  ∀ (σ : AuxNs38) (J J' : Type) [Fintype J] [Fintype J'] (D : AuxStruct29 σ J'), D.AuxNs149 J → q σ J J' D

def complexDef_496 (q : ∀ (σ : AuxNs38) (J J' : Type) (_G : J → aux_sym_7951 σ.N) (h_step_5279 : J' → aux_sym_7951 σ.N') (_P : AuxNs4935 σ ℂ)
    (Z : AuxNs6851 (σ.r * σ.n)) (_ε : Z.M → aux_sym_5046 σ.N'), Prop) : Prop := ∀ (σ : AuxNs38) (J J' : Type) (G : J → aux_sym_7951 σ.N)
  (G' : J' → aux_sym_7951 σ.N') (P : AuxNs4935 σ ℂ) (Z : AuxNs6851 (σ.r * σ.n)) (ε : Z.M → aux_sym_5046 σ.N'), AuxStruct46 G G' P → AuxNs244 σ.d' G' Z ε →
    q σ J J' G G' P Z ε

def ringHomComplexAnalyticDef : Prop := ∀ (σ : AuxNs38) (J J' : Type), aux_sym_7646.complexDef_330 (σ := σ) J J' fun p U _ _ P => ∀ y ∈ U, ∀ x β,
  AnalyticAt ℂ (fun q : E σ.N' × E p => eval q.1 ((P q.2).h β)) (x, y) ∧
  (∀ a : ℂ, a ≠ 0 → eval (a • x) ((P y).h β) = a ^ σ.e * eval x ((P y).h β) ∧
    (P y).aux_sym_283 (RingHom.id ℂ) β (a • x) = (P y).aux_sym_283 (RingHom.id ℂ) β x) ∧
  (eval x ((P y).h β) ≠ 0 → (∀ i, AnalyticAt ℂ (fun q : E σ.N' × E p => (P q.2).aux_sym_283 (RingHom.id ℂ) β q.1 i) (x, y)) ∧
    ∀ w, AnalyticAt ℂ (fun q : (E σ.N' × E p) × (Fin σ.r × Fin σ.n → E σ.N') =>
      (P q.1.2).aux_sym_198 (RingHom.id ℂ) β q.1.1 q.2) ((x, y), w))

def auxDef_6473 : Prop := complexDef_496 fun σ _ _ _ G' P _ ε => (∃ Ω, ringHomComplexEvalDef_3 G' P ε Ω) ∧
  (ringHomComplexEvalDef_3 G' P ε 0 → ∀ x ∈ aux_decl_194 G', ∀ β w, (∀ a, w a ∈ aux_decl_207 (gen G') (RingHom.id ℂ) x) →
    P.aux_sym_198 (RingHom.id ℂ) β x w = 0) ∧
  ∀ (p : E (σ.r * σ.n) → E σ.N') y β, AnalyticAt ℂ p y → eval (p y) (P.h β) ≠ 0 →
    (∀ i, AnalyticAt ℂ (fun z => P.aux_sym_283 (RingHom.id ℂ) β (p z) i) y) ∧ P.aux_sym_198 (RingHom.id ℂ) β (p y) (aux_sym_7649 p y) =
      eval (p y) (P.u β) / eval (p y) (P.h β) * (Matrix.of fun a b : Fin σ.r × Fin σ.n =>
        aux_decl_36 (fun z => P.aux_sym_283 (RingHom.id ℂ) β (p z) b.1) y (finProdFinEquiv a) (σ.S β b.1 b.2)).det
def detRingHomComplexDef : Prop := complexDef_496 fun σ _ _ _ G' P Z ε => ∀ g : aux_sym_5046 σ.N, g.det ≠ 0 → (∃ e, ringHomComplexEvalDef G' P ε g e) ∧
  ∀ e, ringHomComplexEvalDef G' P ε g e → (∀ i x, ∃ c q, complexAnalyticEventuallyDef (e i) c q x) ∧
    ∀ (c : AuxStruct121 (σ.r * σ.n) Z.M) p x β i, complexDerivDef_28 c → aux_sym_5591 G' ε c p x → eval (p (c x)) (P.h β) ≠ 0 →
      complexAnalyticEventuallyDef (e i) c (fun y => g *ᵥ P.aux_sym_283 (RingHom.id ℂ) β (p y) i) x

def auxDef_2184 : Prop := ∀ (σ : AuxNs38) (J J' : Type), ∃ D : AuxStruct29 σ J', D.AuxNs149 J

def complexDerivDef_16 : Prop := auxDef_5036 fun σ J J' _ _ D => aux_sym_7646.complexDef_330 J J' fun p U _ G' P => ∀ (s : E p) (O : Set (E p)) Φ A c₀ c φ Q,
  O ⊆ U → DetComplexAnalyticStruct G' O (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) s Φ A c₀ c φ Q → ∀ q ∈ A, ∃ A', IsOpen A' ∧ q ∈ A' ∧
    A' ⊆ A ∧ ∃ F : E (σ.r * σ.n) × E p → ℂ, ContDiffOn ℝ ∞ F A' ∧
      (∀ q ∈ A', DifferentiableAt ℂ (fun t => F (q.1, t)) q.2) ∧
      ∀ (t : O) y, (y, t.1) ∈ A' → detComplexDef_3 (D.Ω (G' t) (P t)) (c t) (φ (y, t)) = F (y, t)
def traceEventuallyNhdsDef_2 : Prop := auxDef_5036 fun _ J J' _ _ D => aux_sym_7646.complexDef_330 J J' fun p U _ G' P => ∀ (s : E p) (O : Set (E p)) (hs : s ∈ O)
  (Φ : ∀ t : O, (D.Z (G' s)).M ≃ₜ (D.Z (G' t)).M), O ⊆ U → Φ ⟨s, hs⟩ = Homeomorph.refl _ →
  (∀ x, ∃ A c₀ c φ Q, DetComplexAnalyticStruct G' O (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) s Φ A c₀ c φ Q ∧ x ∈ c₀.source ∧
    (c₀ x, s) ∈ A) →
  ∀ᶠ t in 𝓝 s, ∀ (ht : t ∈ O) i x, trace (D.e (G' s) (P s) i x * D.e (G' t) (P t) i (Φ ⟨t, ht⟩ x)) ≠ 0

def traceEventuallyNhdsDef : Prop := auxDef_5036 fun σ J J' _ _ D => aux_sym_7646.complexDef_330 J J' fun p U _ G' P => ∀ s ∈ U, ∃ O : Set (E p), s ∈ O ∧
  O ⊆ U ∧ ∃ Φ μ', ComplexStruct2 O (fun t => D.Z (G' t)) (D.Z (G' s)) Φ μ' {fun t => D.Ω (G' t) (P t)} ∧
    (∀ t ∈ O, ∀ v μ, auxDef_6963 σ.d' (G' t) (aux_sym_2737 σ.d' G' t v) (D.ε (G' t)) μ → auxDef_2403 (μ' t v - μ)) ∧
    ∀ᶠ t in 𝓝 s, ∀ (ht : t ∈ O) i x, trace (D.e (G' s) (P s) i x * D.e (G' t) (P t) i (Φ ⟨t, ht⟩ x)) ≠ 0
def matrixLinearMapComplexDef : Prop := auxDef_5036 fun σ J J' _ _ D => aux_sym_7646.complexDef_330 J J' fun p U _ G' P => ∀ s ∈ U, ∃ (k : ℕ) (O : Set (E p))
  (θ' : E p → E p →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ) (x : E p → Fin k → ℂ), s ∈ O ∧
    MatrixLinearMapComplexStruct (σ.r * σ.n) k O θ' (fun _ => {x}) ∧ ∀ t ∈ O, (D.K (G' t)).aux_sym_332 = k ∧
      (∀ v, ‖aux_sym_317 (θ' t v)‖ = √(k : ℝ) * ‖aux_sym_5344 σ.d' D.θ G' t v‖) ∧ ∃ ι' : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] complexDef_525,
        ∀ (j : ℕ) (v : Fin j → E p), aux_sym_333 D.ϑ G' P t v = ι' (ev ((List.ofFn fun i => θ' t (v i)).prod *ᵥ x t))

def integralDetContinuousDef : Prop := auxDef_5036 fun _ J J' _ _ D => aux_sym_7646.complexDef_330 J J' fun _ U _ G' P => ∀ y ∈ U,
  Continuous (fun x => ‖D.Ω (G' y) (P y) x‖ ^ 2 / ((D.Z (G' y)).g x).det.re) ∧ ‖aux_sym_333 D.ϑ G' P y ![]‖ ^ 2 =
    ∫ x, ‖D.Ω (G' y) (P y) x‖ ^ 2 / ((D.Z (G' y)).g x).det.re ∂(D.K (G' y)).μ

def auxDef_9499 : Prop := ∀ (σ : AuxNs38) (J J' : Type) [Fintype J'], aux_sym_7646.complexDef_330 (σ := σ) J J' fun p U _ G' P =>
  Nonempty (Fin σ.q) → ∃ (Q : ℕ → E (σ.r * σ.n) × E p → E σ.N') (β : ℕ → Fin σ.q) (A : ℕ → Set (E (σ.r * σ.n) × E p)),
    (∀ i, MeasurableSet (A i) ∧ (∃ Ω D O l L, AuxNs1349 G' Ω D O l L (Q i) ∧ O ⊆ U ∧ A i ⊆ D ×ˢ O) ∧ ∀ z ∈ A i,
      eval (Q i z) ((P z.2).h (β i)) ≠ 0 ∧ ∀ i', ∀ z' ∈ A i', ∀ a : ℂ, z'.2 = z.2 → Q i' z' = a • Q i z → i' = i ∧ z' = z) ∧
    ∀ t ∈ U, ∀ x ∈ aux_decl_194 (G' t), ∃ i y, ∃ a : ℂ, (y, t) ∈ A i ∧ x = a • Q i (y, t)

def detDef_5 : Prop := complexDef_496 fun σ J _ G G' P Z ε => ∀ (G₁ : J → aux_sym_7951 σ.N) (X : AuxNs6851 σ.n) (ε₁ : X.M → aux_sym_5046 σ.N) (g : aux_sym_5046 σ.N) Ω,
  AuxNs244 σ.d G₁ X ε₁ → g.det ≠ 0 → (∀ x, x ∈ aux_decl_194 G₁ ↔ g *ᵥ x ∈ aux_decl_194 G) → ringHomComplexEvalDef_3 G' P ε Ω →
    ∃ ψ : Fin σ.r → Z.M → X.M, ringHomComplexEvalDef G' P ε g⁻¹ (fun i z => ε₁ (ψ i z)) ∧ detComplexDerivDef_11 ψ Ω

def push {p : ℕ} (P : E p → AuxNs4935 σ ℂ) (g : E p → aux_sym_5046 σ.N) (β : Fin σ.q) (i : Fin σ.r) (q : E σ.N' × E p) : E σ.N :=
  (g q.2)⁻¹ *ᵥ (P q.2).aux_sym_283 (RingHom.id ℂ) β q.1 i

def evalDef_23 {N : ℕ} (G ξ : J → aux_sym_7951 N) (x ν : E N) : Prop :=
  x ∈ aux_decl_194 G ∧ (∀ j, aux_sym_3888 G x ν j + eval x (ξ j) = 0) ∧ ∀ w, aux_sym_3888 G x w = 0 → complexDef_530 x ν w = 0

def detComplexDerivDef_5 (q : ∀ (σ : AuxNs38) (Z : AuxNs6851 (σ.r * σ.n)) (X : AuxNs6851 σ.n) (h_step_29491 : Fin σ.r → Z.M → X.M)
    (_μ : Z.M → E (σ.r * σ.n) →L[ℝ] E (σ.r * σ.n)) (h_step_15438 : X.M → E σ.n →L[ℝ] E σ.n)
    (h_step_31965 : (Fin σ.r → Z.M → E σ.n) → Prop), Prop) : Prop :=
  ∀ (σ : AuxNs38) (J J' : Type) [Fintype J] [Fintype J'], aux_sym_7646.complexDef_330 (σ := σ) J J' fun p U G G' P =>
  ∀ (G₁ : E p → J → aux_sym_7951 σ.N) (g : E p → aux_sym_5046 σ.N), aux_sym_7646.aux_decl_738 σ.n σ.d 0 0 U G₁ →
    (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ aux_decl_194 (G₁ y) ↔ g y *ᵥ x ∈ aux_decl_194 (G y)) → ∀ y ∈ U,
    ∀ (Z : AuxNs6851 (σ.r * σ.n)) (ε : Z.M → aux_sym_5046 σ.N') (X : AuxNs6851 σ.n) (ε₁ : X.M → aux_sym_5046 σ.N) (ψ : Fin σ.r → Z.M → X.M) v μ ν,
      AuxNs244 σ.d' (G' y) Z ε → AuxNs244 σ.d (G₁ y) X ε₁ → ringHomComplexEvalDef (G' y) (P y) ε (g y)⁻¹ (fun i z => ε₁ (ψ i z)) →
      (∀ i, Continuous (ψ i)) → auxDef_6963 σ.d' (G' y) (aux_sym_2737 σ.d' G' y v) ε μ → auxDef_6963 σ.d (G₁ y) (aux_sym_2737 σ.d G₁ y v) ε₁ ν →
      q σ Z X ψ μ ν fun w => ∀ z i x η β (c' : AuxStruct121 σ.n X.M) p₁ (s : ℂ), ε z = aux_sym_3763 x →
        evalDef_23 (G' y) (aux_sym_2737 σ.d' G' y v) x η → eval x ((P y).h β) ≠ 0 → complexDerivDef_28 c' → aux_sym_5591 (G₁ y) ε₁ c' p₁ (ψ i z) →
        push P g β i (x, y) = s • p₁ (c' (ψ i z)) → auxDef_3953 c' (c' (ψ i z)) (w i z) =
          aux_decl_538 p₁ (fun _ => s⁻¹ • fderiv ℂ (push P g β i) (x, y) (η, v)) (c' (ψ i z))

def detComplexAnalyticDef : Prop := ∀ (σ : AuxNs38) (J J' : Type) [Fintype J] [Fintype J'], aux_sym_7646.complexDef_330 (σ := σ) J J' fun p U G G' P =>
  ∀ (G₁ : E p → J → aux_sym_7951 σ.N) (g : E p → aux_sym_5046 σ.N), aux_sym_7646.aux_decl_738 σ.n σ.d 0 0 U G₁ →
    (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ aux_decl_194 (G₁ y) ↔ g y *ᵥ x ∈ aux_decl_194 (G y)) → ∀ y ∈ U, ∀ x ∈ aux_decl_194 (G' y), ∀ β i,
      eval x ((P y).h β) ≠ 0 → AnalyticAt ℂ (push P g β i) (x, y) ∧ push P g β i (x, y) ∈ aux_decl_194 (G₁ y) ∧ ∀ v η,
        (∀ j, aux_sym_3888 (G' y) x η j + eval x (aux_sym_2737 σ.d' G' y v j) = 0) →
        (∀ j, aux_sym_3888 (G₁ y) (push P g β i (x, y)) (fderiv ℂ (push P g β i) (x, y) (η, v)) j +
          eval (push P g β i (x, y)) (aux_sym_2737 σ.d G₁ y v j) = 0) ∧
        ∀ β' (a b : ℂ), a ≠ 0 → eval (a • x) ((P y).h β') ≠ 0 → ∃ a' b' : ℂ,
          push P g β' i (a • x, y) = a' • push P g β i (x, y) ∧ fderiv ℂ (push P g β' i) (a • x, y) (a • η + b • x, v) =
            a' • fderiv ℂ (push P g β i) (x, y) (η, v) + b' • push P g β i (x, y)
def auxDef_8701 : Prop := detComplexDerivDef_5 fun _ _ _ _ _ _ H => ∃ w, H w
def auxDef_8593 : Prop := detComplexDerivDef_5 fun _ _ _ ψ μ ν _ => derivDef_4 ψ μ ν

structure AuxStruct109 : Prop extends AuxStruct47 where
  (aux_sym_8455 : ringHomComplexAnalyticDef) (aux_sym_10725 : auxDef_6473) (aux_sym_8426 : detRingHomComplexDef) (aux_sym_7910 : traceEventuallyNhdsDef) (AuxNs2366 : matrixLinearMapComplexDef) (AuxNs2307 : integralDetContinuousDef) (AuxNs674 : auxDef_9499) (AuxNs760 : detDef_5) (AuxNs6908 : auxDef_8593)

structure AuxNs4332 : Prop where
  aux_sym_8455 : ringHomComplexAnalyticDef
  aux_sym_10725 : AuxStruct47 → auxDef_6473
  aux_sym_8426 : AuxStruct47 → auxDef_6473 → detRingHomComplexDef
  aux_sym_8725 : AuxStruct47 → auxDef_6473 → detRingHomComplexDef → auxDef_2184
  fld_1018 : AuxStruct47 → ringHomComplexAnalyticDef → complexDerivDef_16
  AuxNs4912 : AuxStruct47 → ringHomComplexAnalyticDef → traceEventuallyNhdsDef_2
  aux_sym_7910 : AuxStruct47 → complexDerivDef_16 → traceEventuallyNhdsDef_2 → traceEventuallyNhdsDef
  AuxNs2366 : AuxStruct47 → traceEventuallyNhdsDef → matrixLinearMapComplexDef
  AuxNs2307 : AuxStruct47 → integralDetContinuousDef
  AuxNs674 : AuxStruct47 → ringHomComplexAnalyticDef → auxDef_9499
  AuxNs760 : AuxStruct47 → auxDef_6473 → detRingHomComplexDef → detDef_5
  AuxNs6908 : AuxStruct47 → ringHomComplexAnalyticDef → detComplexAnalyticDef
  AuxNs4480 : AuxStruct47 → detComplexAnalyticDef → auxDef_8701
  AuxNs6690 : AuxStruct47 → detComplexAnalyticDef → auxDef_8701 → auxDef_8593
  AuxNs2739 : AuxStruct109 → auxDef_5036 fun _ J _ _ _ D => aux_sym_995.aux_sym_209 J D.ϑ ∧ aux_sym_995.aux_sym_302 J D.θ D.ϑ D.ν ∧ aux_sym_995.aux_sym_5811 J D.ϑ
  AuxNs1971 : AuxStruct109 → auxDef_5036 fun _ J _ _ _ D => aux_sym_995.aux_decl_348 J D.ϑ ∧ aux_sym_995.first J D.ϑ
  AuxNs3389 : AuxStruct109 → auxDef_5036 fun _ J _ _ _ D => aux_sym_995.const J D.ν ∧ aux_sym_995.aux_sym_82 J D.ϑ
  aux_sym_4603 : AuxStruct109 → auxDef_5036 fun _ J _ _ _ D => aux_sym_995.aux_decl_213 J D.ϑ D.ν
  AuxNs6787 : AuxStruct109 → auxDef_5036 fun _ J _ _ _ D => aux_sym_995.aux_sym_127 J D.ϑ
  fld_1302 : AuxStruct109 → ∀ N n d : ℕ, ∃ u u' : ℕ, auxDef_5036 fun σ J _ _ _ D => σ.N = N → σ.n = n → σ.d = d → aux_sym_995.aux_sym_307 J u u' D.ϑ

theorem AuxNs4332.aux_sym_6589 (R : AuxNs4332) (o : AuxStruct47) (tm : auxDef_9687) : aux_sym_7646.aux_sym_10866 := by
  have aux_sym_7014 := R.aux_sym_10725 o
  have aux_sym_619 := R.aux_sym_8426 o aux_sym_7014
  have aux_sym_6603 := R.aux_sym_7910 o (R.fld_1018 o R.aux_sym_8455) (R.AuxNs4912 o R.aux_sym_8455)
  have h_step_28937 := R.AuxNs6908 o R.aux_sym_8455
  have q : AuxStruct109 := ⟨o, R.aux_sym_8455, aux_sym_7014, aux_sym_619, aux_sym_6603, R.AuxNs2366 o aux_sym_6603, R.AuxNs2307 o, R.AuxNs674 o R.aux_sym_8455, R.AuxNs760 o aux_sym_7014 aux_sym_619, R.AuxNs6690 o h_step_28937 (R.AuxNs4480 o h_step_28937)⟩
  intro N n d
  obtain ⟨u, u', hl⟩ := R.fld_1302 q N n d
  refine ⟨u, u', fun σ J J' _ _ hN hn hd => ?_⟩
  obtain ⟨D, hD⟩ := R.aux_sym_8725 o aux_sym_7014 aux_sym_619 σ J J'
  obtain ⟨κ, hκ⟩ := tm (σ.r * σ.n) σ.N' σ.d' J' D.θ ⟨D.m, D.𝒢, D.Z, D.ε, D.K, fun G' hG => ⟨(hD G' hG).1, fun k hk =>
    let ⟨b, ι, _, h1, h2, _⟩ := (hD G' hG).2.1 k hk; ⟨b, ι, h1, h2⟩⟩⟩ 0 0
  have a := R.AuxNs2739 q σ J J' D hD
  have b := R.AuxNs1971 q σ J J' D hD
  have e := R.AuxNs3389 q σ J J' D hD
  exact ⟨κ, D.θ, D.ϑ, D.ν, hκ, a.1, e.1, a.2.1, a.2.2, b.1, b.2, e.2, hl σ J J' D hD hN hn hd, R.aux_sym_4603 q σ J J' D hD,
    R.AuxNs6787 q σ J J' D hD⟩

end aux_sym_7646.aux_sym_8701
