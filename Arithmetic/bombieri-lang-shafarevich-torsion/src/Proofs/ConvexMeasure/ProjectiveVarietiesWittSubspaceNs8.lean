import Proofs.MatrixLinear.ProjectiveVarietiesDefsCombinatoricsGraphNs8

noncomputable section

open MvPolynomial Topology SmoothHypersurfaces MeasureTheory
open Filter hiding map
open scoped InnerProductSpace

namespace ProjectiveVarieties

structure WittSubspaceNs8 where
  (N n d N' d' r q e : ℕ)
  l : Fin q → Fin r → Fin N
  S : Fin q → Fin r → Fin n → Fin N

structure ConvexMeasureNs1584 (σ : WittSubspaceNs8) (A : Type) [CommRing A] where
  h : Fin σ.q → CombinatoricsGraphNs8 σ.N' A
  u : Fin σ.q → CombinatoricsGraphNs8 σ.N' A
  ψ : Fin σ.q → Fin σ.r → Fin σ.N → CombinatoricsGraphNs8 σ.N' A

variable {σ : WittSubspaceNs8} {A J J' : Type} [CommRing A] {p : ℕ}

def ConvexMeasureNs1584.complexAnalyticDef_134 {B : Type} [CommRing B] (φ : A →+* B) (P : ConvexMeasureNs1584 σ A) : ConvexMeasureNs1584 σ B :=
  ⟨fun β => map φ (P.h β), fun β => map φ (P.u β), fun β i j => map φ (P.ψ β i j)⟩

def ConvexMeasureNs1584.IsConvexMeasureExistsPred2 (P : ConvexMeasureNs1584 σ A) {k : Type} [Field k] (φ : A →+* k) (β : Fin σ.q) (x : Fin σ.N' → k) (i : Fin σ.r) :
    Fin σ.N → k := fun j => eval₂ φ x (P.ψ β i j) / eval₂ φ x (P.h β)

def ConvexMeasureNs1584.sum_eq_lem_32 (P : ConvexMeasureNs1584 σ A) {k : Type} [Field k] (φ : A →+* k) (β : Fin σ.q) (x : Fin σ.N' → k)
    (w : Fin σ.r × Fin σ.n → Fin σ.N' → k) : k := eval₂ φ x (P.u β) / eval₂ φ x (P.h β) *
  (Matrix.of fun a b : Fin σ.r × Fin σ.n => ∑ m, eval₂ φ x (P.h β * pderiv m (P.ψ β b.1 (σ.S β b.1 b.2)) -
    P.ψ β b.1 (σ.S β b.1 b.2) * pderiv m (P.h β)) / eval₂ φ x (P.h β) ^ 2 * w a m).det

structure ConvexMeasureStruct14 (G : J → CombinatoricsGraphNs8 σ.N A) (G' : J' → CombinatoricsGraphNs8 σ.N' A) (P : ConvexMeasureNs1584 σ A) : Prop where
  hom : ∀ β, (P.h β).IsHomogeneous σ.e ∧ (P.u β).IsHomogeneous σ.e ∧
    ∀ i, P.ψ β i (σ.l β i) = P.h β ∧ ∀ j, (P.ψ β i j).IsHomogeneous σ.e
  matrix_linear_nonempty_lem_12 : ∀ (k : Type) [Field k] (φ : A →+* k) x, ArtinGaloisNs2186 (gen G') φ x → (∃ β, eval₂ φ x (P.h β) ≠ 0) ∧
    ∀ β, eval₂ φ x (P.h β) ≠ 0 → (∀ i, ArtinGaloisNs2186 (gen G) φ (P.IsConvexMeasureExistsPred2 φ β x i)) ∧ ∀ β', eval₂ φ x (P.h β') ≠ 0 →
      (∀ i, ∃ t : k, P.IsConvexMeasureExistsPred2 φ β' x i = t • P.IsConvexMeasureExistsPred2 φ β x i) ∧
        ∀ w, (∀ a, w a ∈ tangent_2 (gen G') φ x) → P.sum_eq_lem_32 φ β' x w = P.sum_eq_lem_32 φ β x w

structure AbelianHeightsNs8 (U : Set (Fin p → ℂ)) (G : (Fin p → ℂ) → J → MatrixLinearNs2040 σ.N) (G' : (Fin p → ℂ) → J' → MatrixLinearNs2040 σ.N')
    (P : (Fin p → ℂ) → ConvexMeasureNs1584 σ ℂ) : Prop where
  base : ComplexAnalyticStruct8 σ.n σ.d 0 0 U G
  top : ComplexAnalyticStruct8 (σ.r * σ.n) σ.d' 0 0 U G'
  holo : ∀ β, IsAnalyticCoeffEqPred U (fun y => (P y).h β) ∧ IsAnalyticCoeffEqPred U (fun y => (P y).u β) ∧ ∀ i j, IsAnalyticCoeffEqPred U fun y => (P y).ψ β i j
  patch : ∀ y ∈ U, ConvexMeasureStruct14 (G y) (G' y) (P y)

abbrev ConvexMeasureStruct4 (σ : WittSubspaceNs8) (J' : Type) : Type :=
  (J' → MatrixLinearNs2040 σ.N') → ConvexMeasureNs1584 σ ℂ → ∀ j : ℕ, MultilinearMap ℂ (fun _ : Fin j => J' → MatrixLinearNs2040 σ.N') ComplexAnalyticStruct16

def mvpoly_poly_tot_deg_ne_zero_lem (ϑ : ConvexMeasureStruct4 σ J') (G' : (Fin p → ℂ) → J' → MatrixLinearNs2040 σ.N') (P : (Fin p → ℂ) → ConvexMeasureNs1584 σ ℂ) (y : Fin p → ℂ) {j : ℕ}
    (v : Fin j → Fin p → ℂ) : ComplexAnalyticStruct16 := ϑ (G' y) (P y) j fun i => derivCoeffSumDef σ.d' G' y (v i)

def IsTensorLiouvilleEqPred48 (J J' : Type) (Q : ∀ (p : ℕ) (_ : Set (Fin p → ℂ)) (_ : (Fin p → ℂ) → J → MatrixLinearNs2040 σ.N)
    (_ : (Fin p → ℂ) → J' → MatrixLinearNs2040 σ.N') (_ : (Fin p → ℂ) → ConvexMeasureNs1584 σ ℂ), Prop) : Prop :=
  ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G G' P, AbelianHeightsNs8 U G G' P → Q p U G G' P

structure NormStruct8 (J : Type) (u u' : ℕ) (θ : ConvexMeasureNs86 σ.N' J') (ϑ : ConvexMeasureStruct4 σ J') (ν : (J' → MatrixLinearNs2040 σ.N') → ConvexMeasureNs1584 σ ℂ → ℝ) : Prop where
  nil : IsTensorLiouvilleEqPred48 J J' fun _ U _ G' P => ∀ y ∈ U, ∀ v : Fin (σ.r * σ.n + 1) → _, mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P y v = 0
  const : IsTensorLiouvilleEqPred48 J J' fun _ U _ G' P => ∀ y ∈ U, ∀ᶠ y' in 𝓝 y, ν (G' y') (P y') = ν (G' y) (P y)
  step : IsTensorLiouvilleEqPred48 J J' fun _ U _ G' P => ∀ y ∈ U, ∀ (j : ℕ) (v₀) (v : Fin j → _),
    ‖mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P y (Fin.cons v₀ v : Fin (j + 1) → _)‖ ≤ ν (G' y) (P y) * ‖mvpolyPolyDef_720 σ.d' θ G' y v₀‖ * ‖mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P y v‖
  artin_galois_prop_lem_1672 : IsTensorLiouvilleEqPred48 J J' fun p U _ G' P => ∀ y ∈ U, ∃ (m : ℕ) (T : (Fin p → ℂ) → (Fin m → ℂ) →ₗ[ℂ] ComplexAnalyticStruct16),
    (∀ a b, ContinuousAt (fun y' => ⟪T y' a, T y' b⟫_ℂ) y) ∧ Function.Injective (T y) ∧ ∀ (j : ℕ) (v : Fin j → _),
      ∃ η : (Fin p → ℂ) → Fin m → ℂ, AnalyticAt ℂ η y ∧ ∀ᶠ y' in 𝓝 y, mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P y' v = T y' (η y')
  last : IsTensorLiouvilleEqPred48 J J' fun p U _ G' P => ∀ y ∈ U, ∀ (j m : ℕ) (v : Fin m → Fin j → Fin p → ℂ),
    (∀ a v₀, mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P y (Fin.cons v₀ (v a) : Fin (j + 1) → _) = 0) → 0 < matrixDetDef_84 (fun a => mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P y (v a)) → ∀ w,
      IsEuclidExpNormEventuallyPred (fun t => matrixDetDef_84 fun a => mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P (y + t • w) (v a)) 0 0
  first : IsTensorLiouvilleEqPred48 J J' fun _ U _ G' P => ∀ y ∈ U, mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P y ![] ≠ 0 → ∀ w,
    IsEuclidExpNormEventuallyPred (fun t => ‖mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P (y + t • w) ![]‖ ^ 2) 0 (-(‖mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P y ![w]‖ ^ 2 / ‖mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P y ![]‖ ^ 2))
  ne : IsTensorLiouvilleEqPred48 J J' fun _ U _ G' P => ∀ y ∈ U, mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P y ![] = 0 → ∀ x ∈ cone_2 (G' y), ∀ β w,
    (∀ a, w a ∈ tangent_2 (gen (G' y)) (RingHom.id ℂ) x) → (P y).sum_eq_lem_32 (RingHom.id ℂ) β x w = 0
  link : ∃ B : ℝ, IsTensorLiouvilleEqPred48 J J' fun p U G G' P => ∀ (G₁ : (Fin p → ℂ) → J → MatrixLinearNs2040 σ.N)
    (g : (Fin p → ℂ) → Matrix (Fin σ.N) (Fin σ.N) ℂ), ComplexAnalyticStruct8 σ.n σ.d 0 0 U G₁ →
    (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ cone_2 (G₁ y) ↔ (g y).mulVec x ∈ cone_2 (G y)) →
    ∀ y ∈ U, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ) (R ρ : ℝ), 1 ≤ R → 0 ≤ ρ →
      (∀ m α, ‖(G₁ y m).coeff α‖ ≤ R ∧ ∀ i, ‖(derivCoeffSumDef σ.d G₁ y (v i) m).coeff α‖ ≤ 1) →
      (∀ x ∈ cone_2 (G₁ y), ‖x‖ = 1 → ∃ (ι : Fin (σ.N - (σ.n + 1)) → J) (κ : Fin (σ.N - (σ.n + 1)) → Fin σ.N),
        ρ ≤ ‖eval x (mvpolyPolyMvpolyDef (G₁ y) ι κ)‖) →
      ‖mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P y v‖ * ρ ^ (u' * j) ≤ (B * R ^ u) ^ j * ‖mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P y ![]‖
  sup : IsTensorLiouvilleEqPred48 J J' fun _ U G G' P => ∀ y ∈ U, ∀ s : ℝ, (∀ x ∈ cone_2 (G' y), ∀ β, eval x ((P y).h β) ≠ 0 →
      ∀ w : Fin σ.r → Fin (σ.n + 1) → Fin σ.N → ℂ,
        (∀ i, (∀ a, w i a ∈ tangent_2 (gen (G y)) (RingHom.id ℂ) ((P y).IsConvexMeasureExistsPred2 (RingHom.id ℂ) β x i)) ∧
          ∀ S : Fin (σ.n + 1) → Fin σ.N,
            ‖(Matrix.of fun a b => w i a (S b)).det‖ ≤ ‖(P y).IsConvexMeasureExistsPred2 (RingHom.id ℂ) β x i‖ ^ (σ.n + 1)) →
        ‖eval x ((P y).u β) / eval x ((P y).h β) *
          ∏ i, (Matrix.of fun a b => w i a ((Fin.cons (σ.l β i) (σ.S β i) : Fin (σ.n + 1) → _) b)).det‖ ≤ s) →
    ‖mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P y ![]‖ ^ 2 ≤ ν (G' y) (P y) * s ^ 2
  mass : IsTensorLiouvilleEqPred48 J J' fun p U _ G' P => Nonempty (Fin σ.q) →
    ∃ (D : ℕ → Set ((Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ)))
      (x : ℕ → (Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ) → Fin σ.N' → ℂ) (β : ℕ → Fin σ.q),
      (∀ i, MeasurableSet (D i) ∧ ∀ z ∈ D i, z.1 ∈ U ∧ AnalyticAt ℂ (x i) z ∧ eval (x i z) ((P z.1).h (β i)) ≠ 0 ∧
        (∀ᶠ z' in 𝓝 z, x i z' ∈ cone_2 (G' z'.1)) ∧
        ∀ i', ∀ z' ∈ D i', ∀ t : ℂ, z'.1 = z.1 → x i' z' = t • x i z → i' = i ∧ z' = z) ∧
      ∀ y ∈ U, ENNReal.ofReal (‖mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P y ![]‖ ^ 2) ≤ ∑' i, ∫⁻ z in {z | (y, z) ∈ D i},
        ‖(P y).sum_eq_lem_32 (RingHom.id ℂ) (β i) (x i (y, z)) fun a => fderiv ℂ (x i) (y, z) (0, Pi.single a 1)‖ₑ ^ 2

def ArtinGaloisNs3144 : Prop := ∀ N n d : ℕ, ∃ u u' : ℕ, ∀ (σ : WittSubspaceNs8) (J J' : Type) [Fintype J] [Fintype J'], σ.N = N → σ.n = n →
  σ.d = d → ∃ (c : ℝ) (θ : ConvexMeasureNs86 σ.N' J') (ϑ : ConvexMeasureStruct4 σ J') (ν : (J' → MatrixLinearNs2040 σ.N') → ConvexMeasureNs1584 σ ℂ → ℝ),
    ContSuppStruct (σ.r * σ.n) σ.d' 0 0 c θ ∧ NormStruct8 J u u' θ ϑ ν

end ProjectiveVarieties
