import Proofs.MatrixLinear.CoreArithmeticNs3214CoreArithmeticExists
import Proofs.ConvexMeasure.ProjectiveVarietiesWittSubspaceNs8

noncomputable section

open MvPolynomial Topology SmoothHypersurfaces MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped InnerProductSpace ContDiff ComplexOrder

namespace ProjectiveVarieties

variable {σ : WittSubspaceNs8} {J' : Type}

def ConvexMeasureGenNs.witt_subspace_exists_lem_2 (J : Type) (ϑ : ConvexMeasureStruct4 σ J') : Prop :=
  IsTensorLiouvilleEqPred48 J J' fun _ U _ G' P => ∀ y ∈ U, ∀ v : Fin (σ.r * σ.n + 1) → _, mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P y v = 0
def ConvexMeasureGenNs.const (J : Type) (ν : (J' → MatrixLinearNs2040 σ.N') → ConvexMeasureNs1584 σ ℂ → ℝ) : Prop :=
  IsTensorLiouvilleEqPred48 J J' fun _ U _ G' P => ∀ y ∈ U, ∀ᶠ y' in 𝓝 y, ν (G' y') (P y') = ν (G' y) (P y)
def ConvexMeasureGenNs.matrix_linear_eq_lem_192 (J : Type) (θ : ConvexMeasureNs86 σ.N' J') (ϑ : ConvexMeasureStruct4 σ J') (ν : (J' → MatrixLinearNs2040 σ.N') → ConvexMeasureNs1584 σ ℂ → ℝ) : Prop :=
  IsTensorLiouvilleEqPred48 J J' fun _ U _ G' P => ∀ y ∈ U, ∀ (j : ℕ) (v₀) (v : Fin j → _),
    ‖mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P y (Fin.cons v₀ v : Fin (j + 1) → _)‖ ≤ ν (G' y) (P y) * ‖mvpolyPolyDef_720 σ.d' θ G' y v₀‖ * ‖mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P y v‖
def ConvexMeasureGenNs.artin_galois_prop_lem_1672 (J : Type) (ϑ : ConvexMeasureStruct4 σ J') : Prop :=
  IsTensorLiouvilleEqPred48 J J' fun p U _ G' P => ∀ y ∈ U, ∃ (m : ℕ) (T : (Fin p → ℂ) → (Fin m → ℂ) →ₗ[ℂ] ComplexAnalyticStruct16),
    (∀ a b, ContinuousAt (fun y' => ⟪T y' a, T y' b⟫_ℂ) y) ∧ Function.Injective (T y) ∧ ∀ (j : ℕ) (v : Fin j → _),
      ∃ η : (Fin p → ℂ) → Fin m → ℂ, AnalyticAt ℂ η y ∧ ∀ᶠ y' in 𝓝 y, mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P y' v = T y' (η y')
def ConvexMeasureGenNs.matrix_linear_prop_of_mvpoly_poly_lem_14 (J : Type) (ϑ : ConvexMeasureStruct4 σ J') : Prop :=
  IsTensorLiouvilleEqPred48 J J' fun p U _ G' P => ∀ y ∈ U, ∀ (j m : ℕ) (v : Fin m → Fin j → Fin p → ℂ),
    (∀ a v₀, mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P y (Fin.cons v₀ (v a) : Fin (j + 1) → _) = 0) → 0 < matrixDetDef_84 (fun a => mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P y (v a)) → ∀ w,
      IsEuclidExpNormEventuallyPred (fun t => matrixDetDef_84 fun a => mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P (y + t • w) (v a)) 0 0
def ConvexMeasureGenNs.first (J : Type) (ϑ : ConvexMeasureStruct4 σ J') : Prop :=
  IsTensorLiouvilleEqPred48 J J' fun _ U _ G' P => ∀ y ∈ U, mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P y ![] ≠ 0 → ∀ w,
    IsEuclidExpNormEventuallyPred (fun t => ‖mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P (y + t • w) ![]‖ ^ 2) 0 (-(‖mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P y ![w]‖ ^ 2 / ‖mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P y ![]‖ ^ 2))
def ConvexMeasureGenNs.matrix_linear_ne_zero_of_matrix_lem_2 (J : Type) (ϑ : ConvexMeasureStruct4 σ J') : Prop :=
  IsTensorLiouvilleEqPred48 J J' fun _ U _ G' P => ∀ y ∈ U, mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P y ![] = 0 → ∀ x ∈ cone_2 (G' y), ∀ β w,
    (∀ a, w a ∈ tangent_2 (gen (G' y)) (RingHom.id ℂ) x) → (P y).sum_eq_lem_32 (RingHom.id ℂ) β x w = 0
def ConvexMeasureGenNs.core_arithmetic_eq_of_matrix_zmod_lem (J : Type) (u u' : ℕ) (ϑ : ConvexMeasureStruct4 σ J') : Prop :=
  ∃ B : ℝ, IsTensorLiouvilleEqPred48 J J' fun p U G G' P => ∀ (G₁ : (Fin p → ℂ) → J → MatrixLinearNs2040 σ.N)
    (g : (Fin p → ℂ) → Matrix (Fin σ.N) (Fin σ.N) ℂ), ComplexAnalyticStruct8 σ.n σ.d 0 0 U G₁ →
    (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ cone_2 (G₁ y) ↔ (g y).mulVec x ∈ cone_2 (G y)) →
    ∀ y ∈ U, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ) (R ρ : ℝ), 1 ≤ R → 0 ≤ ρ →
      (∀ m α, ‖(G₁ y m).coeff α‖ ≤ R ∧ ∀ i, ‖(derivCoeffSumDef σ.d G₁ y (v i) m).coeff α‖ ≤ 1) →
      (∀ x ∈ cone_2 (G₁ y), ‖x‖ = 1 → ∃ (ι : Fin (σ.N - (σ.n + 1)) → J) (κ : Fin (σ.N - (σ.n + 1)) → Fin σ.N),
        ρ ≤ ‖eval x (mvpolyPolyMvpolyDef (G₁ y) ι κ)‖) →
      ‖mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P y v‖ * ρ ^ (u' * j) ≤ (B * R ^ u) ^ j * ‖mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P y ![]‖
def ConvexMeasureGenNs.abs_eq_lem_14 (J : Type) (ϑ : ConvexMeasureStruct4 σ J') (ν : (J' → MatrixLinearNs2040 σ.N') → ConvexMeasureNs1584 σ ℂ → ℝ) : Prop :=
  IsTensorLiouvilleEqPred48 J J' fun _ U G G' P => ∀ y ∈ U, ∀ s : ℝ, (∀ x ∈ cone_2 (G' y), ∀ β, eval x ((P y).h β) ≠ 0 →
      ∀ w : Fin σ.r → Fin (σ.n + 1) → Fin σ.N → ℂ,
        (∀ i, (∀ a, w i a ∈ tangent_2 (gen (G y)) (RingHom.id ℂ) ((P y).IsConvexMeasureExistsPred2 (RingHom.id ℂ) β x i)) ∧
          ∀ S : Fin (σ.n + 1) → Fin σ.N,
            ‖(Matrix.of fun a b => w i a (S b)).det‖ ≤ ‖(P y).IsConvexMeasureExistsPred2 (RingHom.id ℂ) β x i‖ ^ (σ.n + 1)) →
        ‖eval x ((P y).u β) / eval x ((P y).h β) *
          ∏ i, (Matrix.of fun a b => w i a ((Fin.cons (σ.l β i) (σ.S β i) : Fin (σ.n + 1) → _) b)).det‖ ≤ s) →
    ‖mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P y ![]‖ ^ 2 ≤ ν (G' y) (P y) * s ^ 2
def ConvexMeasureGenNs.mass_2 (J : Type) (ϑ : ConvexMeasureStruct4 σ J') : Prop :=
  IsTensorLiouvilleEqPred48 J J' fun p U _ G' P => Nonempty (Fin σ.q) →
    ∃ (D : ℕ → Set ((Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ)))
      (x : ℕ → (Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ) → Fin σ.N' → ℂ) (β : ℕ → Fin σ.q),
      (∀ i, MeasurableSet (D i) ∧ ∀ z ∈ D i, z.1 ∈ U ∧ AnalyticAt ℂ (x i) z ∧ eval (x i z) ((P z.1).h (β i)) ≠ 0 ∧
        (∀ᶠ z' in 𝓝 z, x i z' ∈ cone_2 (G' z'.1)) ∧
        ∀ i', ∀ z' ∈ D i', ∀ t : ℂ, z'.1 = z.1 → x i' z' = t • x i z → i' = i ∧ z' = z) ∧
      ∀ y ∈ U, ENNReal.ofReal (‖mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P y ![]‖ ^ 2) ≤ ∑' i, ∫⁻ z in {z | (y, z) ∈ D i},
        ‖(P y).sum_eq_lem_32 (RingHom.id ℂ) (β i) (x i (y, z)) fun a => fderiv ℂ (x i) (y, z) (0, Pi.single a 1)‖ₑ ^ 2

end ProjectiveVarieties

namespace ProjectiveVarieties.CoreArithmeticNs3214
open SmoothHypersurfaces.CoreArithmeticNs3214

variable {σ : WittSubspaceNs8} {J J' : Type}

def matrixLinearDef_1116 (p : E (σ.r * σ.n) → E σ.N') (y : E (σ.r * σ.n)) (a : Fin σ.r × Fin σ.n) : E σ.N' := derivDef p y (finProdFinEquiv a)

def IsConvexMeasureEqPred172 (G' : J' → MatrixLinearNs2040 σ.N') (P : ConvexMeasureNs1584 σ ℂ) {Z : MatrixLinearNs2890 (σ.r * σ.n)} (ε : Z.M → CoreArithmeticNs1920 σ.N') (Ω : Z.M → ℂ) : Prop :=
  CoreArithmeticNs54 (n := σ.r * σ.n) Ω ∧ ∀ (c : ComplexAnalyticNs64 (σ.r * σ.n) Z.M) p x β, IsDiffMemPred c → ConvexMeasureNs1122 G' ε c p x → eval (p (c x)) (P.h β) ≠ 0 →
    detDef_4 Ω c (c x) = P.sum_eq_lem_32 (RingHom.id ℂ) β (p (c x)) (matrixLinearDef_1116 p (c x))
def IsConvexMeasurePropPred14 (G' : J' → MatrixLinearNs2040 σ.N') (P : ConvexMeasureNs1584 σ ℂ) {M : Type} (ε : M → CoreArithmeticNs1920 σ.N') (g : CoreArithmeticNs1920 σ.N) (e : Fin σ.r → M → CoreArithmeticNs1920 σ.N) :
    Prop := ∀ x ∈ cone_2 G', ∀ β z i, eval x (P.h β) ≠ 0 → ε z = matrix_linear_iff_of_submodule_lem_24 x → e i z = matrix_linear_iff_of_submodule_lem_24 (g *ᵥ P.IsConvexMeasureExistsPred2 (RingHom.id ℂ) β x i)

structure Data2 (σ : WittSubspaceNs8) (J' : Type) where
  m : ℕ
  𝒢 : ConvexMeasureNs1070 (σ.r * σ.n) (Fin m → ℂ)
  Z : (J' → MatrixLinearNs2040 σ.N') → MatrixLinearNs2890 (σ.r * σ.n)
  ε : ∀ G', (Z G').M → CoreArithmeticNs1920 σ.N'
  K : ∀ G', ArtinGaloisNs80 𝒢 (Z G')
  Ω : ∀ G', ConvexMeasureNs1584 σ ℂ → (Z G').M → ℂ
  e : ∀ G', ConvexMeasureNs1584 σ ℂ → Fin σ.r → (Z G').M → CoreArithmeticNs1920 σ.N
  γ : ∀ G', ConvexMeasureNs1584 σ ℂ → Fin σ.r → (Z G').M → CoreArithmeticNs1920 (σ.r * σ.n)
  θ : ConvexMeasureNs86 σ.N' J'
  ϑ : ConvexMeasureStruct4 σ J'

def Data2.ν (D : Data2 σ J') (G' : J' → MatrixLinearNs2040 σ.N') (P : ConvexMeasureNs1584 σ ℂ) : ℝ := √((D.K G').artinGaloisDef_56 : ℝ) +
  (σ.N : ℝ) ^ ((σ.n + 1) * σ.r) * |∫ x, (∑ i, D.γ G' P i x).det.re / ((D.Z G').g x).det.re ∂(D.K G').μ|

def Data2.ConvexMeasureSitesNs2 (D : Data2 σ J') (J : Type) : Prop := ∀ G',
  (∃ (Z' : MatrixLinearNs2890 (σ.r * σ.n)) (ε' : Z'.M → CoreArithmeticNs1920 σ.N'), MatrixLinearNs80 σ.d' G' Z' ε') → MatrixLinearNs80 σ.d' G' (D.Z G') (D.ε G') ∧
    (∀ k, (D.K G').artinGaloisDef_56 = k → ∃ (b : Fin k → Completion (D.K G').S) (ι : EuclideanSpace ℂ (Fin k × Fin k) →ₗᵢ[ℂ] ComplexAnalyticStruct16)
      (ι' : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] ComplexAnalyticStruct16), (D.K G').P.IsFrame b ∧
      (∀ ξ μ, IsTensorLiouvilleExistsPred34 σ.d' G' ξ (D.ε G') μ → D.θ G' ξ = ((√(k : ℝ) : ℝ) : ℂ)⁻¹ • ι (suppCoeffDef (matrixLinearDef_1188 b ((D.K G').sumDef_80 μ)))) ∧
      ∀ P (j : ℕ) (ξ : Fin j → _) (μ : Fin j → _), (∀ i, IsTensorLiouvilleExistsPred34 σ.d' G' (ξ i) (D.ε G') (μ i)) →
        D.ϑ G' P j ξ = ι' (ev ((D.K G').IsSubmoduleIffPred b (List.ofFn μ) (D.Ω G' P)))) ∧
    ∀ (G : J → MatrixLinearNs2040 σ.N) P, ConvexMeasureStruct14 G G' P → IsConvexMeasureEqPred172 G' P (D.ε G') (D.Ω G' P) ∧ IsConvexMeasurePropPred14 G' P (D.ε G') 1 (D.e G' P) ∧
      ∀ i, IsMatrixLinearExistsPred230 (D.e G' P i) (D.γ G' P i)

def IsConvexMeasureEqPred88 (q : ∀ (σ : WittSubspaceNs8) (J J' : Type) [Fintype J] [Fintype J'] (h_step_hyp_58908 : Data2 σ J'), Prop) : Prop :=
  ∀ (σ : WittSubspaceNs8) (J J' : Type) [Fintype J] [Fintype J'] (D : Data2 σ J'), D.ConvexMeasureSitesNs2 J → q σ J J' D

def IsConvexMeasurePropPred30 (q : ∀ (σ : WittSubspaceNs8) (J J' : Type) (_G : J → MatrixLinearNs2040 σ.N) (h_step_hyp_6046 : J' → MatrixLinearNs2040 σ.N') (_P : ConvexMeasureNs1584 σ ℂ)
    (Z : MatrixLinearNs2890 (σ.r * σ.n)) (_ε : Z.M → CoreArithmeticNs1920 σ.N'), Prop) : Prop := ∀ (σ : WittSubspaceNs8) (J J' : Type) (G : J → MatrixLinearNs2040 σ.N)
  (G' : J' → MatrixLinearNs2040 σ.N') (P : ConvexMeasureNs1584 σ ℂ) (Z : MatrixLinearNs2890 (σ.r * σ.n)) (ε : Z.M → CoreArithmeticNs1920 σ.N'), ConvexMeasureStruct14 G G' P → MatrixLinearNs80 σ.d' G' Z ε →
    q σ J J' G G' P Z ε

def IsConvexMeasureNeZeroPred4 : Prop := ∀ (σ : WittSubspaceNs8) (J J' : Type), ProjectiveVarieties.IsTensorLiouvilleEqPred48 (σ := σ) J J' fun p U _ _ P => ∀ y ∈ U, ∀ x β,
  AnalyticAt ℂ (fun q : E σ.N' × E p => eval q.1 ((P q.2).h β)) (x, y) ∧
  (∀ a : ℂ, a ≠ 0 → eval (a • x) ((P y).h β) = a ^ σ.e * eval x ((P y).h β) ∧
    (P y).IsConvexMeasureExistsPred2 (RingHom.id ℂ) β (a • x) = (P y).IsConvexMeasureExistsPred2 (RingHom.id ℂ) β x) ∧
  (eval x ((P y).h β) ≠ 0 → (∀ i, AnalyticAt ℂ (fun q : E σ.N' × E p => (P q.2).IsConvexMeasureExistsPred2 (RingHom.id ℂ) β q.1 i) (x, y)) ∧
    ∀ w, AnalyticAt ℂ (fun q : (E σ.N' × E p) × (Fin σ.r × Fin σ.n → E σ.N') =>
      (P q.1.2).sum_eq_lem_32 (RingHom.id ℂ) β q.1.1 q.2) ((x, y), w))

def IsMatrixExistsPred110 : Prop := IsConvexMeasurePropPred30 fun σ _ _ _ G' P _ ε => (∃ Ω, IsConvexMeasureEqPred172 G' P ε Ω) ∧
  (IsConvexMeasureEqPred172 G' P ε 0 → ∀ x ∈ cone_2 G', ∀ β w, (∀ a, w a ∈ tangent_2 (gen G') (RingHom.id ℂ) x) →
    P.sum_eq_lem_32 (RingHom.id ℂ) β x w = 0) ∧
  ∀ (p : E (σ.r * σ.n) → E σ.N') y β, AnalyticAt ℂ p y → eval (p y) (P.h β) ≠ 0 →
    (∀ i, AnalyticAt ℂ (fun z => P.IsConvexMeasureExistsPred2 (RingHom.id ℂ) β (p z) i) y) ∧ P.sum_eq_lem_32 (RingHom.id ℂ) β (p y) (matrixLinearDef_1116 p y) =
      eval (p y) (P.u β) / eval (p y) (P.h β) * (Matrix.of fun a b : Fin σ.r × Fin σ.n =>
        derivDef (fun z => P.IsConvexMeasureExistsPred2 (RingHom.id ℂ) β (p z) b.1) y (finProdFinEquiv a) (σ.S β b.1 b.2)).det
def IsDetExistsPred8 : Prop := IsConvexMeasurePropPred30 fun σ _ _ _ G' P Z ε => ∀ g : CoreArithmeticNs1920 σ.N, g.det ≠ 0 → (∃ e, IsConvexMeasurePropPred14 G' P ε g e) ∧
  ∀ e, IsConvexMeasurePropPred14 G' P ε g e → (∀ i x, ∃ c q, IsMatrixLinearEventuallyPred (e i) c q x) ∧
    ∀ (c : ComplexAnalyticNs64 (σ.r * σ.n) Z.M) p x β i, IsDiffMemPred c → ConvexMeasureNs1122 G' ε c p x → eval (p (c x)) (P.h β) ≠ 0 →
      IsMatrixLinearEventuallyPred (e i) c (fun y => g *ᵥ P.IsConvexMeasureExistsPred2 (RingHom.id ℂ) β (p y) i) x

def IsConvexMeasureExistsPred20 : Prop := ∀ (σ : WittSubspaceNs8) (J J' : Type), ∃ D : Data2 σ J', D.ConvexMeasureSitesNs2 J

def IsDiffExistsPred2 : Prop := IsConvexMeasureEqPred88 fun σ J J' _ _ D => ProjectiveVarieties.IsTensorLiouvilleEqPred48 J J' fun p U _ G' P => ∀ (s : E p) (O : Set (E p)) Φ A c₀ c φ Q,
  O ⊆ U → TensorLiouvilleStruct32 G' O (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) s Φ A c₀ c φ Q → ∀ q ∈ A, ∃ A', IsOpen A' ∧ q ∈ A' ∧
    A' ⊆ A ∧ ∃ F : E (σ.r * σ.n) × E p → ℂ, ContDiffOn ℝ ∞ F A' ∧
      (∀ q ∈ A', DifferentiableAt ℂ (fun t => F (q.1, t)) q.2) ∧
      ∀ (t : O) y, (y, t.1) ∈ A' → detDef_4 (D.Ω (G' t) (P t)) (c t) (φ (y, t)) = F (y, t)
def IsConvexMeasureEventuallyPred12 : Prop := IsConvexMeasureEqPred88 fun _ J J' _ _ D => ProjectiveVarieties.IsTensorLiouvilleEqPred48 J J' fun p U _ G' P => ∀ (s : E p) (O : Set (E p)) (hs : s ∈ O)
  (Φ : ∀ t : O, (D.Z (G' s)).M ≃ₜ (D.Z (G' t)).M), O ⊆ U → Φ ⟨s, hs⟩ = Homeomorph.refl _ →
  (∀ x, ∃ A c₀ c φ Q, TensorLiouvilleStruct32 G' O (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) s Φ A c₀ c φ Q ∧ x ∈ c₀.source ∧
    (c₀ x, s) ∈ A) →
  ∀ᶠ t in 𝓝 s, ∀ (ht : t ∈ O) i x, trace (D.e (G' s) (P s) i x * D.e (G' t) (P t) i (Φ ⟨t, ht⟩ x)) ≠ 0

def IsConvexMeasureEventuallyPred2 : Prop := IsConvexMeasureEqPred88 fun σ J J' _ _ D => ProjectiveVarieties.IsTensorLiouvilleEqPred48 J J' fun p U _ G' P => ∀ s ∈ U, ∃ O : Set (E p), s ∈ O ∧
  O ⊆ U ∧ ∃ Φ μ', ConvexMeasureStruct24 O (fun t => D.Z (G' t)) (D.Z (G' s)) Φ μ' {fun t => D.Ω (G' t) (P t)} ∧
    (∀ t ∈ O, ∀ v μ, IsTensorLiouvilleExistsPred34 σ.d' (G' t) (derivCoeffSumDef σ.d' G' t v) (D.ε (G' t)) μ → IsConvexMeasureExistsPred22 (μ' t v - μ)) ∧
    ∀ᶠ t in 𝓝 s, ∀ (ht : t ∈ O) i x, trace (D.e (G' s) (P s) i x * D.e (G' t) (P t) i (Φ ⟨t, ht⟩ x)) ≠ 0
def IsEuclidMatrixNormExistsPred : Prop := IsConvexMeasureEqPred88 fun σ J J' _ _ D => ProjectiveVarieties.IsTensorLiouvilleEqPred48 J J' fun p U _ G' P => ∀ s ∈ U, ∃ (k : ℕ) (O : Set (E p))
  (θ' : E p → E p →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ) (x : E p → Fin k → ℂ), s ∈ O ∧
    MatrixStruct64 (σ.r * σ.n) k O θ' (fun _ => {x}) ∧ ∀ t ∈ O, (D.K (G' t)).artinGaloisDef_56 = k ∧
      (∀ v, ‖suppCoeffDef (θ' t v)‖ = √(k : ℝ) * ‖mvpolyPolyDef_720 σ.d' D.θ G' t v‖) ∧ ∃ ι' : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] ComplexAnalyticStruct16,
        ∀ (j : ℕ) (v : Fin j → E p), mvpoly_poly_tot_deg_ne_zero_lem D.ϑ G' P t v = ι' (ev ((List.ofFn fun i => θ' t (v i)).prod *ᵥ x t))

def IsContDetNormMemPred : Prop := IsConvexMeasureEqPred88 fun _ J J' _ _ D => ProjectiveVarieties.IsTensorLiouvilleEqPred48 J J' fun _ U _ G' P => ∀ y ∈ U,
  Continuous (fun x => ‖D.Ω (G' y) (P y) x‖ ^ 2 / ((D.Z (G' y)).g x).det.re) ∧ ‖mvpoly_poly_tot_deg_ne_zero_lem D.ϑ G' P y ![]‖ ^ 2 =
    ∫ x, ‖D.Ω (G' y) (P y) x‖ ^ 2 / ((D.Z (G' y)).g x).det.re ∂(D.K (G' y)).μ

def IsMeasurableExistsPred4 : Prop := ∀ (σ : WittSubspaceNs8) (J J' : Type) [Fintype J'], ProjectiveVarieties.IsTensorLiouvilleEqPred48 (σ := σ) J J' fun p U _ G' P =>
  Nonempty (Fin σ.q) → ∃ (Q : ℕ → E (σ.r * σ.n) × E p → E σ.N') (β : ℕ → Fin σ.q) (A : ℕ → Set (E (σ.r * σ.n) × E p)),
    (∀ i, MeasurableSet (A i) ∧ (∃ Ω D O l L, MatrixLinearNs506 G' Ω D O l L (Q i) ∧ O ⊆ U ∧ A i ⊆ D ×ˢ O) ∧ ∀ z ∈ A i,
      eval (Q i z) ((P z.2).h (β i)) ≠ 0 ∧ ∀ i', ∀ z' ∈ A i', ∀ a : ℂ, z'.2 = z.2 → Q i' z' = a • Q i z → i' = i ∧ z' = z) ∧
    ∀ t ∈ U, ∀ x ∈ cone_2 (G' t), ∃ i y, ∃ a : ℂ, (y, t) ∈ A i ∧ x = a • Q i (y, t)

def IsDetIffPred2 : Prop := IsConvexMeasurePropPred30 fun σ J _ G G' P Z ε => ∀ (G₁ : J → MatrixLinearNs2040 σ.N) (X : MatrixLinearNs2890 σ.n) (ε₁ : X.M → CoreArithmeticNs1920 σ.N) (g : CoreArithmeticNs1920 σ.N) Ω,
  MatrixLinearNs80 σ.d G₁ X ε₁ → g.det ≠ 0 → (∀ x, x ∈ cone_2 G₁ ↔ g *ᵥ x ∈ cone_2 G) → IsConvexMeasureEqPred172 G' P ε Ω →
    ∃ ψ : Fin σ.r → Z.M → X.M, IsConvexMeasurePropPred14 G' P ε g⁻¹ (fun i z => ε₁ (ψ i z)) ∧ IsContDetDerivEventuallyPred2 ψ Ω

def push {p : ℕ} (P : E p → ConvexMeasureNs1584 σ ℂ) (g : E p → CoreArithmeticNs1920 σ.N) (β : Fin σ.q) (i : Fin σ.r) (q : E σ.N' × E p) : E σ.N :=
  (g q.2)⁻¹ *ᵥ (P q.2).IsConvexMeasureExistsPred2 (RingHom.id ℂ) β q.1 i

def IsConvexMeasureEqZeroPred20 {N : ℕ} (G ξ : J → MatrixLinearNs2040 N) (x ν : E N) : Prop :=
  x ∈ cone_2 G ∧ (∀ j, derivSumDef_2 G x ν j + eval x (ξ j) = 0) ∧ ∀ w, derivSumDef_2 G x w = 0 → tensorLiouvilleDef_162 x ν w = 0

def IsConvexMeasurePropPred24 (q : ∀ (σ : WittSubspaceNs8) (Z : MatrixLinearNs2890 (σ.r * σ.n)) (X : MatrixLinearNs2890 σ.n) (h_step_hyp_33494 : Fin σ.r → Z.M → X.M)
    (_μ : Z.M → E (σ.r * σ.n) →L[ℝ] E (σ.r * σ.n)) (h_step_hyp_17498 : X.M → E σ.n →L[ℝ] E σ.n)
    (h_step_hyp_36244 : (Fin σ.r → Z.M → E σ.n) → Prop), Prop) : Prop :=
  ∀ (σ : WittSubspaceNs8) (J J' : Type) [Fintype J] [Fintype J'], ProjectiveVarieties.IsTensorLiouvilleEqPred48 (σ := σ) J J' fun p U G G' P =>
  ∀ (G₁ : E p → J → MatrixLinearNs2040 σ.N) (g : E p → CoreArithmeticNs1920 σ.N), ProjectiveVarieties.ComplexAnalyticStruct8 σ.n σ.d 0 0 U G₁ →
    (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ cone_2 (G₁ y) ↔ g y *ᵥ x ∈ cone_2 (G y)) → ∀ y ∈ U,
    ∀ (Z : MatrixLinearNs2890 (σ.r * σ.n)) (ε : Z.M → CoreArithmeticNs1920 σ.N') (X : MatrixLinearNs2890 σ.n) (ε₁ : X.M → CoreArithmeticNs1920 σ.N) (ψ : Fin σ.r → Z.M → X.M) v μ ν,
      MatrixLinearNs80 σ.d' (G' y) Z ε → MatrixLinearNs80 σ.d (G₁ y) X ε₁ → IsConvexMeasurePropPred14 (G' y) (P y) ε (g y)⁻¹ (fun i z => ε₁ (ψ i z)) →
      (∀ i, Continuous (ψ i)) → IsTensorLiouvilleExistsPred34 σ.d' (G' y) (derivCoeffSumDef σ.d' G' y v) ε μ → IsTensorLiouvilleExistsPred34 σ.d (G₁ y) (derivCoeffSumDef σ.d G₁ y v) ε₁ ν →
      q σ Z X ψ μ ν fun w => ∀ z i x η β (c' : ComplexAnalyticNs64 σ.n X.M) p₁ (s : ℂ), ε z = matrix_linear_iff_of_submodule_lem_24 x →
        IsConvexMeasureEqZeroPred20 (G' y) (derivCoeffSumDef σ.d' G' y v) x η → eval x ((P y).h β) ≠ 0 → IsDiffMemPred c' → ConvexMeasureNs1122 (G₁ y) ε₁ c' p₁ (ψ i z) →
        push P g β i (x, y) = s • p₁ (c' (ψ i z)) → convexMeasureDef_260 c' (c' (ψ i z)) (w i z) =
          tensorLiouvilleDef_46 p₁ (fun _ => s⁻¹ • fderiv ℂ (push P g β i) (x, y) (η, v)) (c' (ψ i z))

def IsAnalyticDetIffPred : Prop := ∀ (σ : WittSubspaceNs8) (J J' : Type) [Fintype J] [Fintype J'], ProjectiveVarieties.IsTensorLiouvilleEqPred48 (σ := σ) J J' fun p U G G' P =>
  ∀ (G₁ : E p → J → MatrixLinearNs2040 σ.N) (g : E p → CoreArithmeticNs1920 σ.N), ProjectiveVarieties.ComplexAnalyticStruct8 σ.n σ.d 0 0 U G₁ →
    (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ cone_2 (G₁ y) ↔ g y *ᵥ x ∈ cone_2 (G y)) → ∀ y ∈ U, ∀ x ∈ cone_2 (G' y), ∀ β i,
      eval x ((P y).h β) ≠ 0 → AnalyticAt ℂ (push P g β i) (x, y) ∧ push P g β i (x, y) ∈ cone_2 (G₁ y) ∧ ∀ v η,
        (∀ j, derivSumDef_2 (G' y) x η j + eval x (derivCoeffSumDef σ.d' G' y v j) = 0) →
        (∀ j, derivSumDef_2 (G₁ y) (push P g β i (x, y)) (fderiv ℂ (push P g β i) (x, y) (η, v)) j +
          eval (push P g β i (x, y)) (derivCoeffSumDef σ.d G₁ y v j) = 0) ∧
        ∀ β' (a b : ℂ), a ≠ 0 → eval (a • x) ((P y).h β') ≠ 0 → ∃ a' b' : ℂ,
          push P g β' i (a • x, y) = a' • push P g β i (x, y) ∧ fderiv ℂ (push P g β' i) (a • x, y) (a • η + b • x, v) =
            a' • fderiv ℂ (push P g β i) (x, y) (η, v) + b' • push P g β i (x, y)
def IsConvexMeasureExistsPred100 : Prop := IsConvexMeasurePropPred24 fun _ _ _ _ _ _ H => ∃ w, H w
def IsConvexMeasureEqPred158 : Prop := IsConvexMeasurePropPred24 fun _ _ _ ψ μ ν _ => IsDerivExistsPred4 ψ μ ν

structure ConvexMeasureStruct46 : Prop extends MatrixLinearStruct34 where
  (CoreArithmeticNs3124 : IsConvexMeasureNeZeroPred4) (MatrixLinearSysNs : IsMatrixExistsPred110) (ArtinGaloisNs2428 : IsDetExistsPred8) (CoreArithmeticNs2932 : IsConvexMeasureEventuallyPred2) (ArtinGaloisNs1022 : IsEuclidMatrixNormExistsPred) (ArtinGaloisNs990 : IsContDetNormMemPred) (ArtinGaloisNs188 : IsMeasurableExistsPred4) (PolynomialRingsNs226 : IsDetIffPred2) (PolynomialRingsNs2342 : IsConvexMeasureEqPred158)

structure ConvexMeasureNs1364 : Prop where
  CoreArithmeticNs3124 : IsConvexMeasureNeZeroPred4
  MatrixLinearSysNs : MatrixLinearStruct34 → IsMatrixExistsPred110
  ArtinGaloisNs2428 : MatrixLinearStruct34 → IsMatrixExistsPred110 → IsDetExistsPred8
  TensorLiouvilleNs172 : MatrixLinearStruct34 → IsMatrixExistsPred110 → IsDetExistsPred8 → IsConvexMeasureExistsPred20
  val_fld_2286 : MatrixLinearStruct34 → IsConvexMeasureNeZeroPred4 → IsDiffExistsPred2
  PolynomialRingsNs1668 : MatrixLinearStruct34 → IsConvexMeasureNeZeroPred4 → IsConvexMeasureEventuallyPred12
  CoreArithmeticNs2932 : MatrixLinearStruct34 → IsDiffExistsPred2 → IsConvexMeasureEventuallyPred12 → IsConvexMeasureEventuallyPred2
  ArtinGaloisNs1022 : MatrixLinearStruct34 → IsConvexMeasureEventuallyPred2 → IsEuclidMatrixNormExistsPred
  ArtinGaloisNs990 : MatrixLinearStruct34 → IsContDetNormMemPred
  ArtinGaloisNs188 : MatrixLinearStruct34 → IsConvexMeasureNeZeroPred4 → IsMeasurableExistsPred4
  PolynomialRingsNs226 : MatrixLinearStruct34 → IsMatrixExistsPred110 → IsDetExistsPred8 → IsDetIffPred2
  PolynomialRingsNs2342 : MatrixLinearStruct34 → IsConvexMeasureNeZeroPred4 → IsAnalyticDetIffPred
  PolynomialRingsNs1538 : MatrixLinearStruct34 → IsAnalyticDetIffPred → IsConvexMeasureExistsPred100
  PolynomialRingsNs2268 : MatrixLinearStruct34 → IsAnalyticDetIffPred → IsConvexMeasureExistsPred100 → IsConvexMeasureEqPred158
  ComplexAnalyticNs70 : ConvexMeasureStruct46 → IsConvexMeasureEqPred88 fun _ J _ _ _ D => ConvexMeasureGenNs.witt_subspace_exists_lem_2 J D.ϑ ∧ ConvexMeasureGenNs.matrix_linear_eq_lem_192 J D.θ D.ϑ D.ν ∧ ConvexMeasureGenNs.artin_galois_prop_lem_1672 J D.ϑ
  ArtinGaloisNs812 : ConvexMeasureStruct46 → IsConvexMeasureEqPred88 fun _ J _ _ _ D => ConvexMeasureGenNs.matrix_linear_prop_of_mvpoly_poly_lem_14 J D.ϑ ∧ ConvexMeasureGenNs.first J D.ϑ
  ArtinGaloisNs1504 : ConvexMeasureStruct46 → IsConvexMeasureEqPred88 fun _ J _ _ _ D => ConvexMeasureGenNs.const J D.ν ∧ ConvexMeasureGenNs.matrix_linear_ne_zero_of_matrix_lem_2 J D.ϑ
  MatrixLinearNs1178 : ConvexMeasureStruct46 → IsConvexMeasureEqPred88 fun _ J _ _ _ D => ConvexMeasureGenNs.abs_eq_lem_14 J D.ϑ D.ν
  ConvexMeasureNs2192 : ConvexMeasureStruct46 → IsConvexMeasureEqPred88 fun _ J _ _ _ D => ConvexMeasureGenNs.mass_2 J D.ϑ
  prop_fld_1012 : ConvexMeasureStruct46 → ∀ N n d : ℕ, ∃ u u' : ℕ, IsConvexMeasureEqPred88 fun σ J _ _ _ D => σ.N = N → σ.n = n → σ.d = d → ConvexMeasureGenNs.core_arithmetic_eq_of_matrix_zmod_lem J u u' D.ϑ

theorem ConvexMeasureNs1364.core_arithmetic_eq_lem_15176 (R : ConvexMeasureNs1364) (o : MatrixLinearStruct34) (tm : IsTensorLiouvilleExistsPred54) : ProjectiveVarieties.ArtinGaloisNs3144 := by
  have matrix_linear_mem_lem_1776 := R.MatrixLinearSysNs o
  have matrix_linear_ne_zero_lem_38 := R.ArtinGaloisNs2428 o matrix_linear_mem_lem_1776
  have polynomialRingsDef_754 := R.CoreArithmeticNs2932 o (R.val_fld_2286 o R.CoreArithmeticNs3124) (R.PolynomialRingsNs1668 o R.CoreArithmeticNs3124)
  have h_eq_hyp_4998 := R.PolynomialRingsNs2342 o R.CoreArithmeticNs3124
  have q : ConvexMeasureStruct46 := ⟨o, R.CoreArithmeticNs3124, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, polynomialRingsDef_754, R.ArtinGaloisNs1022 o polynomialRingsDef_754, R.ArtinGaloisNs990 o, R.ArtinGaloisNs188 o R.CoreArithmeticNs3124, R.PolynomialRingsNs226 o matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38, R.PolynomialRingsNs2268 o h_eq_hyp_4998 (R.PolynomialRingsNs1538 o h_eq_hyp_4998)⟩
  intro N n d
  obtain ⟨u, u', hl⟩ := R.prop_fld_1012 q N n d
  refine ⟨u, u', fun σ J J' _ _ hN hn hd => ?_⟩
  obtain ⟨D, hD⟩ := R.TensorLiouvilleNs172 o matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 σ J J'
  obtain ⟨κ, hκ⟩ := tm (σ.r * σ.n) σ.N' σ.d' J' D.θ ⟨D.m, D.𝒢, D.Z, D.ε, D.K, fun G' hG => ⟨(hD G' hG).1, fun k hk =>
    let ⟨b, ι, _, h1, h2, _⟩ := (hD G' hG).2.1 k hk; ⟨b, ι, h1, h2⟩⟩⟩ 0 0
  have a := R.ComplexAnalyticNs70 q σ J J' D hD
  have b := R.ArtinGaloisNs812 q σ J J' D hD
  have e := R.ArtinGaloisNs1504 q σ J J' D hD
  exact ⟨κ, D.θ, D.ϑ, D.ν, hκ, a.1, e.1, a.2.1, a.2.2, b.1, b.2, e.2, hl σ J J' D hD hN hn hd, R.MatrixLinearNs1178 q σ J J' D hD,
    R.ConvexMeasureNs2192 q σ J J' D hD⟩

end ProjectiveVarieties.CoreArithmeticNs3214
