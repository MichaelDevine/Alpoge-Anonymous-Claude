import Proofs.TensorLiouville.SmoothHypersurfacesMatrixLinearNs2040
import Proofs.MatrixLinear.CoreArithmeticNs3214MatrixLinearNs42

noncomputable section

open MvPolynomial Filter Topology MeasureTheory Matrix
open scoped InnerProductSpace

namespace SmoothHypersurfaces.CoreArithmeticNs3214

variable {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

def size (F : MatrixLinearNs2040 n) : ℝ := ∑ α ∈ F.support, ‖F.coeff α‖

def AbelianHeightsNs284 (F : MatrixLinearNs2040 n) : Prop := ∀ x : Fin n → ℂ, (∀ i, eval x (pderiv i F) = 0) → x = 0

def IsTendstoCoeffNormIffPred : Prop := ∀ n d : ℕ, (∀ (F G : MatrixLinearNs2040 n) (a : ℂ) α, ‖F.coeff α‖ ≤ size F ∧ size (F + G) ≤ size F + size G ∧
    size (a • F) = ‖a‖ * size F) ∧
  (∃ s : Finset (Fin n →₀ ℕ), (∀ α ∈ s, (monomial α (1 : ℂ)).IsHomogeneous d) ∧ ∀ F : MatrixLinearNs2040 n, F.IsHomogeneous d →
    F = ∑ α ∈ s, F.coeff α • monomial α (1 : ℂ) ∧ size F = ∑ α ∈ s, ‖F.coeff α‖) ∧
  (∀ (T : Type) (l : Filter T) (Φ : T → MatrixLinearNs2040 n) (F : MatrixLinearNs2040 n), F.IsHomogeneous d → (∀ᶠ t in l, (Φ t).IsHomogeneous d) →
    (IsTendstoCoeffEventuallyPred d l Φ F ↔ Tendsto (fun t => size (Φ t - F)) l (𝓝 0))) ∧
  ∀ (Φ : ℂ → MatrixLinearNs2040 n) (t₀ : ℂ), MatrixLinearStruct96 d Φ t₀ → IsTendstoCoeffEventuallyPred d (𝓝 t₀) Φ (Φ t₀) ∧ (∃ η : ℂ → MatrixLinearNs2040 n, MatrixLinearStruct96 d η t₀ ∧
    ∀ᶠ t in 𝓝 t₀, IsHasDerivCoeffEqPred Φ (η t) t) ∧ ∀ η, IsHasDerivCoeffEqPred Φ η t₀ → η.IsHomogeneous d ∧
      ∃ C : ℝ, ∀ᶠ t in 𝓝 t₀, size (Φ t - Φ t₀ - (t - t₀) • η) ≤ C * ‖t - t₀‖ ^ 2

def IsNormExistsPred : Prop := ∀ (n d : ℕ) (B₀ : MatrixLinearNs2040 n →ₗ[ℂ] ℂ) (B₁ : MatrixLinearNs2040 n →ₗ[ℂ] MatrixLinearNs2040 n →ₗ[ℂ] ℂ)
  (B₂ : MatrixLinearNs2040 n →ₗ[ℂ] MatrixLinearNs2040 n →ₗ[ℂ] MatrixLinearNs2040 n →ₗ[ℂ] ℂ), (∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ξ : MatrixLinearNs2040 n, ζ.IsHomogeneous d → ξ.IsHomogeneous d →
    ‖B₀ ξ‖ ≤ C * size ξ ∧ ‖B₁ ζ ξ‖ ≤ C * size ζ * size ξ ∧ ‖B₂ ζ ζ ξ‖ ≤ C * size ζ ^ 2 * size ξ) ∧
  ∀ (ζ ξ : ℂ → MatrixLinearNs2040 n) (t₀ : ℂ), MatrixLinearStruct96 d ζ t₀ → MatrixLinearStruct96 d ξ t₀ →
    AnalyticAt ℂ (fun t => B₀ (ξ t) + B₁ (ζ t) (ξ t) + B₂ (ζ t) (ζ t) (ξ t)) t₀

def IsArtinGaloisIffPred110 : Prop := ∀ (n d : ℕ) (F : MatrixLinearNs2040 n), 1 ≤ d → F.IsHomogeneous d → (IsSmoothForm F ↔ AbelianHeightsNs284 F) ∧
  (AbelianHeightsNs284 F → ∀ i, ∃ N : ℕ, (X i : MatrixLinearNs2040 n) ^ N ∈ Ideal.span (Set.range fun j => pderiv j F))

def IsDerivNormExistsPred2 : Prop := ∀ (n d : ℕ) (F : MatrixLinearNs2040 n), 1 ≤ d → IsForm d F → ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ ζ : MatrixLinearNs2040 n,
  ζ.IsHomogeneous d → size ζ < δ → IsForm d (F + ζ) ∧
    ∀ x : Fin n → ℂ, ε * ‖x‖ ^ (d - 1) * ‖x‖ ≤ ‖fun i => eval x (pderiv i (F + ζ))‖ * ‖x‖

def IsConvexMeasureExistsPred134 : Prop := ∀ (n d : ℕ) (r : MatrixLinearNs2040 n → ℕ), 1 ≤ d → (∀ F, IsForm d F → ∃ δ > (0 : ℝ), ∀ ζ : MatrixLinearNs2040 n,
  ζ.IsHomogeneous d → size ζ < δ → r (F + ζ) = r F) → ∀ F G, IsForm d F → IsForm d G → r F = r G

def MvpolyPolyMatrixStruct4 : Prop := ∀ (A : Type) [CommRing A] (n d : ℕ) (g g' : Matrix (Fin n) (Fin n) A)
  (F : MvPolynomial (Fin n) A), subst 1 F = F ∧ subst g (subst g' F) = subst (g' * g) F ∧
  (F.IsHomogeneous d → (subst g F).IsHomogeneous d) ∧ (IsUnit g → IsSmoothForm F → IsSmoothForm (subst g F)) ∧
  (∀ j, pderiv j (subst g F) = ∑ i, g i j • subst g (pderiv i F)) ∧ (∀ x, eval x (subst g F) = eval (g *ᵥ x) F) ∧
  ∀ (B : Type) [CommRing B] (φ : A →+* B), map φ (subst g F) = subst (g.map φ) (map φ F)

def IsMatrixTendstoEqPred2 : Prop := ∀ n d : ℕ, (∀ (g : ℂ → Matrix (Fin n) (Fin n) ℂ) (Φ : ℂ → MatrixLinearNs2040 n) (t₀ : ℂ),
    (∀ i j, AnalyticAt ℂ (fun t => g t i j) t₀) → MatrixLinearStruct96 d Φ t₀ → MatrixLinearStruct96 d (fun t => subst (g t) (Φ t)) t₀) ∧
  (∀ (T : Type) (l : Filter T) (g : T → Matrix (Fin n) (Fin n) ℂ) (g₀ : Matrix (Fin n) (Fin n) ℂ) (Φ : T → MatrixLinearNs2040 n)
    (F : MatrixLinearNs2040 n), Tendsto g l (𝓝 g₀) → IsTendstoCoeffEventuallyPred d l Φ F → IsTendstoCoeffEventuallyPred d l (fun t => subst (g t) (Φ t)) (subst g₀ F)) ∧
  ∀ (g Y : Matrix (Fin n) (Fin n) ℂ) (Φ : ℂ → MatrixLinearNs2040 n) (η : MatrixLinearNs2040 n) (t₀ : ℂ), MatrixLinearStruct96 d Φ t₀ → IsHasDerivCoeffEqPred Φ η t₀ →
    IsHasDerivCoeffEqPred (fun t => subst g (Φ t)) (subst g η) t₀ ∧
    IsHasDerivCoeffEqPred (fun t => subst (1 + (t - t₀) • Y) (Φ t)) (η + ∑ i, ∑ j, Y i j • (X j * pderiv i (Φ t₀))) t₀

def IsDerivTotDegNormExistsPred : Prop := ∀ (n d : ℕ) (F g : MatrixLinearNs2040 n), 2 ≤ d → IsForm d F → g.totalDegree ≤ d - 1 →
  ∃ C ≥ (0 : ℝ), ∀ x, ‖eval x g‖ ^ 2 ≤ C * ∑ i, ‖eval x (pderiv i F)‖ ^ 2 + C

def CoreArithmeticNs498 : Prop := ∀ (σ R : Type) [Ring R] [Algebra ℂ R] (z : σ → R), (∀ i j, Commute (z i) (z j)) →
  ∃ φ : MvPolynomial σ ℂ →ₐ[ℂ] R, ∀ i, φ (X i) = z i

variable (n S) in
structure ArtinGaloisNs80 where
  (c c' e e' : Fin n ⊕ Fin n → Module.End ℂ S)
  π : ℕ → Module.End ℂ S
  m : MatrixLinearNs2040 n →ₐ[ℂ] Module.End ℂ S
  m' : MatrixLinearNs2040 n → Module.End ℂ S
  w : S
  l : S →ₗ[ℂ] ℂ
  alg : MatrixLinearStruct258 c c' π
  top : SubmoduleTendstoStruct c c' π
  val_fld_1192 : IsTendstoNormExistsPred c
  matrix_linear_le_lem_378 : MatrixLinearStruct322 e e'
  mvpoly_poly_eq_lem_1066 : ∀ i j, Commute (e i) (c j) ∧ Commute (e i) (c' j) ∧ Commute (e' i) (c j) ∧ Commute (e' i) (c' j)
  prop_fld_1412 : ∀ i, m (X i) = c' (.inl i) + c (.inr i)
  artin_galois_exists_lem_864 : ∀ g, MatrixLinearNs42 (m g) (m' g)
  computable_eq_lem_878 : ∀ i, c i w = 0
  e_w : ∀ i, e (.inr i) w = 0
  prop_fld_1026 : l w = 1
  prop_fld_1698 : ∀ i u, l (e (.inl i) u) = 0
  prop_fld_1312 : ∀ i u, l (c (.inr i) u) = l (c' (.inl i) u)

namespace ArtinGaloisNs80
variable (M : ArtinGaloisNs80 n S)

def p (i : Fin n) : Module.End ℂ S := (1 / 2 : ℂ) • (M.c (.inl i) - M.c' (.inr i))
def p' (i : Fin n) : Module.End ℂ S := (1 / 2 : ℂ) • (M.c' (.inl i) - M.c (.inr i))
def A (ζ : MatrixLinearNs2040 n) : Module.End ℂ S := ∑ i, M.e (.inl i) * M.m (pderiv i ζ)
def A' (ζ : MatrixLinearNs2040 n) : Module.End ℂ S := ∑ i, M.e' (.inl i) * M.m' (pderiv i ζ)
def D (F : MatrixLinearNs2040 n) : Module.End ℂ S := M.A F - ∑ i, M.e (.inr i) * M.p' i
def D' (F : MatrixLinearNs2040 n) : Module.End ℂ S := M.A' F - ∑ i, M.e' (.inr i) * M.p i
def P (F : MatrixLinearNs2040 n) : Module.End ℂ S := ∑ i, M.e (.inl i) * M.p i + ∑ i, M.e (.inr i) * M.m' (pderiv i F)
def P' (F : MatrixLinearNs2040 n) : Module.End ℂ S := ∑ i, M.e' (.inl i) * M.p' i + ∑ i, M.e' (.inr i) * M.m (pderiv i F)

structure ConvexMeasureStruct114 : Prop where
  prop_fld_1238 : ∀ i, MatrixLinearNs42 (M.p i) (M.p' i)
  add' : ∀ g h, M.m' (g + h) = M.m' g + M.m' h
  convex_measure_prop_lem_1232 : ∀ (a : ℂ) g, M.m' (a • g) = starRingEnd ℂ a • M.m' g
  mul' : ∀ g h, M.m' (g * h) = M.m' g * M.m' h
  one' : M.m' 1 = 1
  X' : ∀ i, M.m' (X i) = M.c (.inl i) + M.c' (.inr i)
  mm : ∀ g h, Commute (M.m g) (M.m h) ∧ Commute (M.m g) (M.m' h) ∧ Commute (M.m' g) (M.m' h)
  cm : ∀ i g, M.c (.inl i) * M.m g - M.m g * M.c (.inl i) = M.m (pderiv i g) ∧ Commute (M.c (.inr i)) (M.m g) ∧
    Commute (M.c' (.inl i)) (M.m g) ∧ M.m g * M.c' (.inr i) - M.c' (.inr i) * M.m g = M.m (pderiv i g)
  val_le_lem_230 : ∀ i g, M.c (.inr i) * M.m' g - M.m' g * M.c (.inr i) = M.m' (pderiv i g) ∧ Commute (M.c (.inl i)) (M.m' g) ∧
    Commute (M.c' (.inr i)) (M.m' g) ∧ M.m' g * M.c' (.inl i) - M.c' (.inl i) * M.m' g = M.m' (pderiv i g)
  pm : ∀ i g, M.p i * M.m g - M.m g * M.p i = M.m (pderiv i g) ∧ Commute (M.p' i) (M.m g) ∧
    Commute (M.p i) (M.m' g) ∧ M.m' g * M.p' i - M.p' i * M.m' g = M.m' (pderiv i g)
  pp : ∀ i j, Commute (M.p i) (M.p j) ∧ Commute (M.p i) (M.p' j) ∧ Commute (M.p' i) (M.p' j)
  em : ∀ s g, Commute (M.e s) (M.m g) ∧ Commute (M.e s) (M.m' g) ∧ Commute (M.e' s) (M.m g) ∧ Commute (M.e' s) (M.m' g)
  tensor_liouville_eq_lem : ∀ s i, Commute (M.e s) (M.p i) ∧ Commute (M.e s) (M.p' i) ∧ Commute (M.e' s) (M.p i) ∧ Commute (M.e' s) (M.p' i)
  enorm : ∀ s u, ‖M.e s u‖ ≤ ‖u‖ ∧ ‖M.e' s u‖ ≤ ‖u‖
  artinGaloisDef_1494 : ∀ g u, ‖M.m' g u‖ = ‖M.m g u‖
  matrixLinearDef_206 : ∀ i u, ‖M.p' i u‖ = ‖M.p i u‖

def MatrixLinearNs102 (d : ℕ) (F : MatrixLinearNs2040 n) : Prop :=
  (∀ g : MatrixLinearNs2040 n, g.totalDegree ≤ d - 1 → ∃ C, ∀ u, ‖M.m g u‖ ≤ C * normDef_18 (M.D F) (M.D' F) u) ∧
    ∀ i, ∃ C, ∀ u, ‖M.p i u‖ ≤ C * normDef_18 (M.D F) (M.D' F) u

end ArtinGaloisNs80

def IsConvexMeasureEqPred122 (Q : ∀ (n : ℕ) (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S], ArtinGaloisNs80 n S → Prop) : Prop :=
  ∀ (n : ℕ) (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (M : ArtinGaloisNs80 n S), Q n S M

def IsConvexMeasureExistsPred10 : Prop := ∀ n : ℕ, ∃ (S : Type) (_ : NormedAddCommGroup S) (_ : InnerProductSpace ℂ S),
  Nonempty (ArtinGaloisNs80 n S)

def CoreArithmeticNs134 : Prop := IsConvexMeasureEqPred122 fun _ _ _ _ M => M.ConvexMeasureStruct114

def IsDerivSumEqPred : Prop := IsConvexMeasureEqPred122 fun n _ _ _ M => ∀ F : MatrixLinearNs2040 n, ∀ L, L = ∑ i, M.p' i * M.p i +
    ∑ i, M.m' (pderiv i F) * M.m (pderiv i F) + ∑ i, ∑ j, (M.e (.inl i) * M.e' (.inr j) * M.m (pderiv i (pderiv j F)) +
      M.e (.inr i) * M.e' (.inl j) * M.m' (pderiv i (pderiv j F))) →
  M.D F * M.D' F + M.D' F * M.D F = L ∧ M.P F * M.P' F + M.P' F * M.P F = L

def IsConvexMeasureEqPred106 : Prop := IsConvexMeasureEqPred122 fun n _ _ _ M => ∀ F : MatrixLinearNs2040 n, MatrixLinearStruct78 (M.D F) (M.D' F) (M.P F) (M.P' F)

def IsDerivEqZeroPred6 : Prop := IsConvexMeasureEqPred122 fun n _ _ _ M => ∀ F ζ : MatrixLinearNs2040 n,
  IsConvexMeasureLtPred28 (M.D F) (M.D' F) (M.P F) (M.P' F) (M.m ζ) (M.m' ζ) (M.A ζ) (M.A' ζ) ∧ M.D (F + ζ) = M.D F + M.A ζ ∧
    M.D' (F + ζ) = M.D' F + M.A' ζ ∧ (∀ i, M.m (pderiv i F) = M.D F * M.e' (.inl i) + M.e' (.inl i) * M.D F) ∧
      ∀ u, M.l (M.D F u) = 0

def PolynomialRingsNs106 : Prop := ∀ n : ℕ, ∃ μ : Measure (Fin n → ℂ), ∀ α β : Fin n → ℕ,
  Integrable (fun x => ∏ i, (x i ^ α i * starRingEnd ℂ (x i) ^ β i)) μ ∧
    ∫ x, ∏ i, (x i ^ α i * starRingEnd ℂ (x i) ^ β i) ∂μ = if α = β then ∏ i, ((α i).factorial : ℂ) else 0

def IsProdEqZeroPred2 : Prop := IsConvexMeasureEqPred122 fun n _ _ _ M => ∀ (α β : Fin n →₀ ℕ) u v, (∀ i, M.c i u = 0) → (∀ i, M.c i v = 0) →
  ⟪M.m (monomial β 1) v, M.m (monomial α 1) u⟫_ℂ = (if α = β then ∏ i, ((α i).factorial : ℂ) else 0) * ⟪v, u⟫_ℂ

def AbelianHeightsNs18 : Prop := IsConvexMeasureEqPred122 fun n S _ _ M => (∀ k u, ∃ (s : ℕ) (g h : Fin s → MatrixLinearNs2040 n) (v : Fin s → S),
  (∀ a i, M.c i (v a) = 0) ∧ M.π k u = ∑ a, M.m (g a) (M.m' (h a) (v a))) ∧
    ∀ (g : MatrixLinearNs2040 n) u, Tendsto (fun k => M.m g (M.π k u)) atTop (𝓝 (M.m g u))

def IsNormSumLePred10 : Prop := IsConvexMeasureEqPred122 fun n _ _ _ M => ∀ (g : MatrixLinearNs2040 n) (h : Fin n → MatrixLinearNs2040 n) (a b : ℝ),
  (∀ x, ‖eval x g‖ ^ 2 ≤ a * ∑ i, ‖eval x (h i)‖ ^ 2 + b) → ∀ u, ‖M.m g u‖ ^ 2 ≤ a * ∑ i, ‖M.m (h i) u‖ ^ 2 + b * ‖u‖ ^ 2

def IsConvexMeasureLePred20 : Prop := IsConvexMeasureEqPred122 fun n _ _ _ M => ∀ (d : ℕ) (F : MatrixLinearNs2040 n), 2 ≤ d → IsForm d F → M.MatrixLinearNs102 d F

def Uniform2 : Prop := IsConvexMeasureEqPred122 fun n _ _ _ M => ∀ (d : ℕ) (F : MatrixLinearNs2040 n), 2 ≤ d → M.MatrixLinearNs102 d F → ∃ C > (0 : ℝ),
  ∀ ζ : MatrixLinearNs2040 n, ζ.IsHomogeneous d → ∀ u v, ‖M.A ζ u‖ ≤ C * size ζ * normDef_18 (M.D F) (M.D' F) u ∧
    ‖M.A' ζ u‖ ≤ C * size ζ * normDef_18 (M.D F) (M.D' F) u ∧
      ‖⟪v, M.m ζ u⟫_ℂ‖ ≤ C * size ζ * normDef_18 (M.D F) (M.D' F) v * normDef_18 (M.D F) (M.D' F) u

def IsConvexMeasureExistsPred50 : Prop := IsConvexMeasureEqPred122 fun n S _ _ M => ∀ (d : ℕ) (F : MatrixLinearNs2040 n), 2 ≤ d → F.IsHomogeneous d → M.MatrixLinearNs102 d F →
  ∃ h : WittSubspaceLawsNs2 S, h.D = M.D F ∧ h.D' = M.D' F

def IsDerivExistsPred18 : Prop := IsConvexMeasureEqPred122 fun n S _ _ M => ∀ (d : ℕ) (F ξ : MatrixLinearNs2040 n) (φ : MatrixLinearNs2040 n →ₐ[ℂ] Module.End ℂ S), 1 ≤ d →
  (∀ i, φ (X i) = (2 : ℂ) • M.c (.inr i)) → F.IsHomogeneous d → ξ.IsHomogeneous d → ξ ∉ tangent_2 F →
    ∃ q, (∀ i, M.e (.inr i) q = 0 ∧ φ (pderiv i F) q = 0) ∧ φ ξ q = M.w

def Closed2 : Prop := IsConvexMeasureEqPred122 fun n _ _ _ M => ∀ (d : ℕ) (F ξ : MatrixLinearNs2040 n), 1 ≤ d → F.IsHomogeneous d → ξ.IsHomogeneous d →
  ξ ∉ tangent_2 F → ∃ u, M.D F u = 0 ∧ M.l (M.m ξ u) = 1

def IsFrame {r : ℕ} (h : WittSubspaceLawsNs2 S) (b : Fin r → S) : Prop :=
  Orthonormal ℂ b ∧ ∀ u, h.H u = ∑ i, ⟪b i, u⟫_ℂ • b i

def matrixDef {r : ℕ} (b : Fin r → S) (Y : Module.End ℂ S) : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j => ⟪b i, Y (b j)⟫_ℂ

def matrixNormSumDef {r : ℕ} (v : Fin r → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

def TorusFourierNs6 {r : ℕ} (T U V : Matrix (Fin r) (Fin r) ℂ) (ε : ℝ) : Prop := Vᴴ * U = 1 ∧
  (∀ β, matrixNormSumDef (U *ᵥ β) ≤ matrixNormSumDef β + matrixNormSumDef (Tᴴ *ᵥ β) - matrixNormSumDef (T *ᵥ β) + ε * matrixNormSumDef β) ∧
    ∀ β, matrixNormSumDef (V *ᵥ β) ≤ matrixNormSumDef β + matrixNormSumDef (T *ᵥ β) - matrixNormSumDef (Tᴴ *ᵥ β) + ε * matrixNormSumDef β

def ConvexMeasureNs86 : Prop := IsConvexMeasureEqPred122 fun n S _ _ M => ∀ (d r : ℕ) (F : MatrixLinearNs2040 n) (h : WittSubspaceLawsNs2 S) (b : Fin r → S), 1 ≤ d → IsForm d F →
  h.D = M.D F → IsFrame h b → (∀ ξ η, Commute (matrixDef b (M.m ξ)) (matrixDef b (M.m η))) ∧
    ∀ ξ : MatrixLinearNs2040 n, ξ.IsHomogeneous d → IsNilpotent (matrixDef b (M.m ξ)) ∧ (matrixDef b (M.m ξ) = 0 ↔ ξ ∈ tangent_2 F)

def Frames2 : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S],
  (∀ (h : WittSubspaceLawsNs2 S) (r : ℕ), Module.finrank ℂ (LinearMap.range h.H) = r → ∃ b : Fin r → S, IsFrame h b) ∧
  ∀ (h h₁ : WittSubspaceLawsNs2 S) (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), MatrixLinearNs300 h h₁ P P' x x' A A' δ →
    Module.finrank ℂ (LinearMap.range h₁.H) = Module.finrank ℂ (LinearMap.range h.H) ∧
    ∀ (r : ℕ) (b b₁ : Fin r → S), IsFrame h b → IsFrame h₁ b₁ → ∃ U V, TorusFourierNs6 (matrixDef b x) U V (20 * δ ^ 3) ∧
      ∀ (y : Module.End ℂ S) (c : ℝ), Commute y h₁.D → (∀ u v, ‖⟪v, y u⟫_ℂ‖ ≤ c * normDef_18 h.D h.D' v * normDef_18 h.D h.D' u) →
        ∀ i j, ‖(Vᴴ * matrixDef b₁ y * U - matrixDef b (mvpoly_poly_ideal_eq_zero_lem_10 (h.D' * h.G) A y)) i j‖ ≤ 20 * c * δ ^ 3

structure MatrixStruct64 (d r : ℕ) (θ : MatrixLinearNs2040 n → MatrixLinearNs2040 n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) : Prop where
  comm : ∀ F ξ η, IsForm d F → Commute (θ F ξ) (θ F η)
  nil : ∀ F ξ, IsForm d F → ξ.IsHomogeneous d → IsNilpotent (θ F ξ)
  ker : ∀ F ξ, IsForm d F → ξ.IsHomogeneous d → (θ F ξ = 0 ↔ ξ ∈ tangent_2 F)
  frame : ∀ F, IsForm d F → ∃ (B₁ : MatrixLinearNs2040 n →ₗ[ℂ] MatrixLinearNs2040 n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (B₂ : MatrixLinearNs2040 n →ₗ[ℂ] MatrixLinearNs2040 n →ₗ[ℂ] MatrixLinearNs2040 n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (C δ : ℝ), 0 ≤ C ∧ 0 < δ ∧
    ∀ ζ : MatrixLinearNs2040 n, ζ.IsHomogeneous d → size ζ < δ → ∃ U V, TorusFourierNs6 (θ F ζ) U V (C * size ζ ^ 3) ∧
      ∀ ξ : MatrixLinearNs2040 n, ξ.IsHomogeneous d → ∀ i j,
        ‖(Vᴴ * θ (F + ζ) ξ * U - (θ F ξ + B₁ ζ ξ + B₂ ζ ζ ξ)) i j‖ ≤ C * size ζ ^ 3 * size ξ

def IsMatrixExistsPred206 : Prop := ∀ n d : ℕ, 2 ≤ d → ∃ (r : ℕ) (θ : MatrixLinearNs2040 n → MatrixLinearNs2040 n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ), MatrixStruct64 d r θ

end SmoothHypersurfaces.CoreArithmeticNs3214
