import Proofs.MvPolynomial.MvpolyMatrixDet103
import Proofs.Submodule.SubmoduleLinearMapComplex4

noncomputable section

open MvPolynomial Filter Topology MeasureTheory Matrix
open scoped InnerProductSpace

namespace aux_sym_4033.aux_sym_8701

variable {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

def size (F : aux_sym_7951 n) : ℝ := ∑ α ∈ F.support, ‖F.coeff α‖

def AuxNs3282 (F : aux_sym_7951 n) : Prop := ∀ x : Fin n → ℂ, (∀ i, eval x (pderiv i F) = 0) → x = 0

def aux_decl_493 : Prop := ∀ n d : ℕ, (∀ (F G : aux_sym_7951 n) (a : ℂ) α, ‖F.coeff α‖ ≤ size F ∧ size (F + G) ≤ size F + size G ∧
    size (a • F) = ‖a‖ * size F) ∧
  (∃ s : Finset (Fin n →₀ ℕ), (∀ α ∈ s, (monomial α (1 : ℂ)).IsHomogeneous d) ∧ ∀ F : aux_sym_7951 n, F.IsHomogeneous d →
    F = ∑ α ∈ s, F.coeff α • monomial α (1 : ℂ) ∧ size F = ∑ α ∈ s, ‖F.coeff α‖) ∧
  (∀ (T : Type) (l : Filter T) (Φ : T → aux_sym_7951 n) (F : aux_sym_7951 n), F.IsHomogeneous d → (∀ᶠ t in l, (Φ t).IsHomogeneous d) →
    (eventuallyDef_16 d l Φ F ↔ Tendsto (fun t => size (Φ t - F)) l (𝓝 0))) ∧
  ∀ (Φ : ℂ → aux_sym_7951 n) (t₀ : ℂ), aux_decl_578 d Φ t₀ → eventuallyDef_16 d (𝓝 t₀) Φ (Φ t₀) ∧ (∃ η : ℂ → aux_sym_7951 n, aux_decl_578 d η t₀ ∧
    ∀ᶠ t in 𝓝 t₀, complexDerivCoeffDef Φ (η t) t) ∧ ∀ η, complexDerivCoeffDef Φ η t₀ → η.IsHomogeneous d ∧
      ∃ C : ℝ, ∀ᶠ t in 𝓝 t₀, size (Φ t - Φ t₀ - (t - t₀) • η) ≤ C * ‖t - t₀‖ ^ 2

def linearMapComplexAnalyticDef : Prop := ∀ (n d : ℕ) (B₀ : aux_sym_7951 n →ₗ[ℂ] ℂ) (B₁ : aux_sym_7951 n →ₗ[ℂ] aux_sym_7951 n →ₗ[ℂ] ℂ)
  (B₂ : aux_sym_7951 n →ₗ[ℂ] aux_sym_7951 n →ₗ[ℂ] aux_sym_7951 n →ₗ[ℂ] ℂ), (∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ξ : aux_sym_7951 n, ζ.IsHomogeneous d → ξ.IsHomogeneous d →
    ‖B₀ ξ‖ ≤ C * size ξ ∧ ‖B₁ ζ ξ‖ ≤ C * size ζ * size ξ ∧ ‖B₂ ζ ζ ξ‖ ≤ C * size ζ ^ 2 * size ξ) ∧
  ∀ (ζ ξ : ℂ → aux_sym_7951 n) (t₀ : ℂ), aux_decl_578 d ζ t₀ → aux_decl_578 d ξ t₀ →
    AnalyticAt ℂ (fun t => B₀ (ξ t) + B₁ (ζ t) (ξ t) + B₂ (ζ t) (ζ t) (ξ t)) t₀

def auxDef_12058 : Prop := ∀ (n d : ℕ) (F : aux_sym_7951 n), 1 ≤ d → F.IsHomogeneous d → (mvpolyDef_82 F ↔ AuxNs3282 F) ∧
  (AuxNs3282 F → ∀ i, ∃ N : ℕ, (X i : aux_sym_7951 n) ^ N ∈ Ideal.span (Set.range fun j => pderiv j F))

def mvpolyComplexNormDef_4 : Prop := ∀ (n d : ℕ) (F : aux_sym_7951 n), 1 ≤ d → AuxNs2025 d F → ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ ζ : aux_sym_7951 n,
  ζ.IsHomogeneous d → size ζ < δ → AuxNs2025 d (F + ζ) ∧
    ∀ x : Fin n → ℂ, ε * ‖x‖ ^ (d - 1) * ‖x‖ ≤ ‖fun i => eval x (pderiv i (F + ζ))‖ * ‖x‖

def auxDef_11785 : Prop := ∀ (n d : ℕ) (r : aux_sym_7951 n → ℕ), 1 ≤ d → (∀ F, AuxNs2025 d F → ∃ δ > (0 : ℝ), ∀ ζ : aux_sym_7951 n,
  ζ.IsHomogeneous d → size ζ < δ → r (F + ζ) = r F) → ∀ F G, AuxNs2025 d F → AuxNs2025 d G → r F = r G

def mvpolyMatrixRingHomDef_2 : Prop := ∀ (A : Type) [CommRing A] (n d : ℕ) (g g' : Matrix (Fin n) (Fin n) A)
  (F : MvPolynomial (Fin n) A), subst 1 F = F ∧ subst g (subst g' F) = subst (g' * g) F ∧
  (F.IsHomogeneous d → (subst g F).IsHomogeneous d) ∧ (IsUnit g → mvpolyDef_82 F → mvpolyDef_82 (subst g F)) ∧
  (∀ j, pderiv j (subst g F) = ∑ i, g i j • subst g (pderiv i F)) ∧ (∀ x, eval x (subst g F) = eval (g *ᵥ x) F) ∧
  ∀ (B : Type) [CommRing B] (φ : A →+* B), map φ (subst g F) = subst (g.map φ) (map φ F)

def mvpolyMatrixComplexDef_51 : Prop := ∀ n d : ℕ, (∀ (g : ℂ → Matrix (Fin n) (Fin n) ℂ) (Φ : ℂ → aux_sym_7951 n) (t₀ : ℂ),
    (∀ i j, AnalyticAt ℂ (fun t => g t i j) t₀) → aux_decl_578 d Φ t₀ → aux_decl_578 d (fun t => subst (g t) (Φ t)) t₀) ∧
  (∀ (T : Type) (l : Filter T) (g : T → Matrix (Fin n) (Fin n) ℂ) (g₀ : Matrix (Fin n) (Fin n) ℂ) (Φ : T → aux_sym_7951 n)
    (F : aux_sym_7951 n), Tendsto g l (𝓝 g₀) → eventuallyDef_16 d l Φ F → eventuallyDef_16 d l (fun t => subst (g t) (Φ t)) (subst g₀ F)) ∧
  ∀ (g Y : Matrix (Fin n) (Fin n) ℂ) (Φ : ℂ → aux_sym_7951 n) (η : aux_sym_7951 n) (t₀ : ℂ), aux_decl_578 d Φ t₀ → complexDerivCoeffDef Φ η t₀ →
    complexDerivCoeffDef (fun t => subst g (Φ t)) (subst g η) t₀ ∧
    complexDerivCoeffDef (fun t => subst (1 + (t - t₀) • Y) (Φ t)) (η + ∑ i, ∑ j, Y i j • (X j * pderiv i (Φ t₀))) t₀

def mvpolyEvalDef_2 : Prop := ∀ (n d : ℕ) (F g : aux_sym_7951 n), 2 ≤ d → AuxNs2025 d F → g.totalDegree ≤ d - 1 →
  ∃ C ≥ (0 : ℝ), ∀ x, ‖eval x g‖ ^ 2 ≤ C * ∑ i, ‖eval x (pderiv i F)‖ ^ 2 + C

def AuxNs958 : Prop := ∀ (σ R : Type) [Ring R] [Algebra ℂ R] (z : σ → R), (∀ i j, Commute (z i) (z j)) →
  ∃ φ : MvPolynomial σ ℂ →ₐ[ℂ] R, ∀ i, φ (X i) = z i

variable (n S) in
structure AuxNs400 where
  (c c' e e' : Fin n ⊕ Fin n → Module.End ℂ S)
  π : ℕ → Module.End ℂ S
  m : aux_sym_7951 n →ₐ[ℂ] Module.End ℂ S
  m' : aux_sym_7951 n → Module.End ℂ S
  w : S
  l : S →ₗ[ℂ] ℂ
  alg : ComplexStruct6 c c' π
  top : SubmoduleLinearMapComplexStruct c c' π
  aux_sym_2253 : complexTendstoNhdsDef_8 c
  aux_sym_1814 : ComplexStruct7 e e'
  aux_sym_4538 : ∀ i j, Commute (e i) (c j) ∧ Commute (e i) (c' j) ∧ Commute (e' i) (c j) ∧ Commute (e' i) (c' j)
  fld_1794 : ∀ i, m (X i) = c' (.inl i) + c (.inr i)
  aux_sym_9170 : ∀ g, AuxStruct17 (m g) (m' g)
  aux_sym_7312 : ∀ i, c i w = 0
  e_w : ∀ i, e (.inr i) w = 0
  fld_1321 : l w = 1
  fld_2155 : ∀ i u, l (e (.inl i) u) = 0
  fld_1676 : ∀ i u, l (c (.inr i) u) = l (c' (.inl i) u)

namespace AuxNs400
variable (M : AuxNs400 n S)

def p (i : Fin n) : Module.End ℂ S := (1 / 2 : ℂ) • (M.c (.inl i) - M.c' (.inr i))
def p' (i : Fin n) : Module.End ℂ S := (1 / 2 : ℂ) • (M.c' (.inl i) - M.c (.inr i))
def A (ζ : aux_sym_7951 n) : Module.End ℂ S := ∑ i, M.e (.inl i) * M.m (pderiv i ζ)
def A' (ζ : aux_sym_7951 n) : Module.End ℂ S := ∑ i, M.e' (.inl i) * M.m' (pderiv i ζ)
def D (F : aux_sym_7951 n) : Module.End ℂ S := M.A F - ∑ i, M.e (.inr i) * M.p' i
def D' (F : aux_sym_7951 n) : Module.End ℂ S := M.A' F - ∑ i, M.e' (.inr i) * M.p i
def P (F : aux_sym_7951 n) : Module.End ℂ S := ∑ i, M.e (.inl i) * M.p i + ∑ i, M.e (.inr i) * M.m' (pderiv i F)
def P' (F : aux_sym_7951 n) : Module.End ℂ S := ∑ i, M.e' (.inl i) * M.p' i + ∑ i, M.e' (.inr i) * M.m (pderiv i F)

structure MvpolyComplexNormStruct2 : Prop where
  fld_1593 : ∀ i, AuxStruct17 (M.p i) (M.p' i)
  add' : ∀ g h, M.m' (g + h) = M.m' g + M.m' h
  aux_sym_7795 : ∀ (a : ℂ) g, M.m' (a • g) = starRingEnd ℂ a • M.m' g
  mul' : ∀ g h, M.m' (g * h) = M.m' g * M.m' h
  one' : M.m' 1 = 1
  X' : ∀ i, M.m' (X i) = M.c (.inl i) + M.c' (.inr i)
  mm : ∀ g h, Commute (M.m g) (M.m h) ∧ Commute (M.m g) (M.m' h) ∧ Commute (M.m' g) (M.m' h)
  cm : ∀ i g, M.c (.inl i) * M.m g - M.m g * M.c (.inl i) = M.m (pderiv i g) ∧ Commute (M.c (.inr i)) (M.m g) ∧
    Commute (M.c' (.inl i)) (M.m g) ∧ M.m g * M.c' (.inr i) - M.c' (.inr i) * M.m g = M.m (pderiv i g)
  aux_sym_8320 : ∀ i g, M.c (.inr i) * M.m' g - M.m' g * M.c (.inr i) = M.m' (pderiv i g) ∧ Commute (M.c (.inl i)) (M.m' g) ∧
    Commute (M.c' (.inr i)) (M.m' g) ∧ M.m' g * M.c' (.inl i) - M.c' (.inl i) * M.m' g = M.m' (pderiv i g)
  pm : ∀ i g, M.p i * M.m g - M.m g * M.p i = M.m (pderiv i g) ∧ Commute (M.p' i) (M.m g) ∧
    Commute (M.p i) (M.m' g) ∧ M.m' g * M.p' i - M.p' i * M.m' g = M.m' (pderiv i g)
  pp : ∀ i j, Commute (M.p i) (M.p j) ∧ Commute (M.p i) (M.p' j) ∧ Commute (M.p' i) (M.p' j)
  em : ∀ s g, Commute (M.e s) (M.m g) ∧ Commute (M.e s) (M.m' g) ∧ Commute (M.e' s) (M.m g) ∧ Commute (M.e' s) (M.m' g)
  aux_sym_2 : ∀ s i, Commute (M.e s) (M.p i) ∧ Commute (M.e s) (M.p' i) ∧ Commute (M.e' s) (M.p i) ∧ Commute (M.e' s) (M.p' i)
  enorm : ∀ s u, ‖M.e s u‖ ≤ ‖u‖ ∧ ‖M.e' s u‖ ≤ ‖u‖
  aux_sym_10002 : ∀ g u, ‖M.m' g u‖ = ‖M.m g u‖
  aux_sym_1470 : ∀ i u, ‖M.p' i u‖ = ‖M.p i u‖

def AuxNs314 (d : ℕ) (F : aux_sym_7951 n) : Prop :=
  (∀ g : aux_sym_7951 n, g.totalDegree ≤ d - 1 → ∃ C, ∀ u, ‖M.m g u‖ ≤ C * aux_sym_7789 (M.D F) (M.D' F) u) ∧
    ∀ i, ∃ C, ∀ u, ‖M.p i u‖ ≤ C * aux_sym_7789 (M.D F) (M.D' F) u

end AuxNs400

def auxDef_6393 (Q : ∀ (n : ℕ) (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S], AuxNs400 n S → Prop) : Prop :=
  ∀ (n : ℕ) (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (M : AuxNs400 n S), Q n S M

def auxDef_520 : Prop := ∀ n : ℕ, ∃ (S : Type) (_ : NormedAddCommGroup S) (_ : InnerProductSpace ℂ S),
  Nonempty (AuxNs400 n S)

def AuxNs263 : Prop := auxDef_6393 fun _ _ _ _ M => M.MvpolyComplexNormStruct2

def mvpolySumDef_2 : Prop := auxDef_6393 fun n _ _ _ M => ∀ F : aux_sym_7951 n, ∀ L, L = ∑ i, M.p' i * M.p i +
    ∑ i, M.m' (pderiv i F) * M.m (pderiv i F) + ∑ i, ∑ j, (M.e (.inl i) * M.e' (.inr j) * M.m (pderiv i (pderiv j F)) +
      M.e (.inr i) * M.e' (.inl j) * M.m' (pderiv i (pderiv j F))) →
  M.D F * M.D' F + M.D' F * M.D F = L ∧ M.P F * M.P' F + M.P' F * M.P F = L

def auxDef_5731 : Prop := auxDef_6393 fun n _ _ _ M => ∀ F : aux_sym_7951 n, ComplexStruct4 (M.D F) (M.D' F) (M.P F) (M.P' F)

def mvpolyDef_200 : Prop := auxDef_6393 fun n _ _ _ M => ∀ F ζ : aux_sym_7951 n,
  aux_decl_715 (M.D F) (M.D' F) (M.P F) (M.P' F) (M.m ζ) (M.m' ζ) (M.A ζ) (M.A' ζ) ∧ M.D (F + ζ) = M.D F + M.A ζ ∧
    M.D' (F + ζ) = M.D' F + M.A' ζ ∧ (∀ i, M.m (pderiv i F) = M.D F * M.e' (.inl i) + M.e' (.inl i) * M.D F) ∧
      ∀ u, M.l (M.D F u) = 0

def AuxNs417 : Prop := ∀ n : ℕ, ∃ μ : Measure (Fin n → ℂ), ∀ α β : Fin n → ℕ,
  Integrable (fun x => ∏ i, (x i ^ α i * starRingEnd ℂ (x i) ^ β i)) μ ∧
    ∫ x, ∏ i, (x i ^ α i * starRingEnd ℂ (x i) ^ β i) ∂μ = if α = β then ∏ i, ((α i).factorial : ℂ) else 0

def complexProdDef_18 : Prop := auxDef_6393 fun n _ _ _ M => ∀ (α β : Fin n →₀ ℕ) u v, (∀ i, M.c i u = 0) → (∀ i, M.c i v = 0) →
  ⟪M.m (monomial β 1) v, M.m (monomial α 1) u⟫_ℂ = (if α = β then ∏ i, ((α i).factorial : ℂ) else 0) * ⟪v, u⟫_ℂ

def AuxNs267 : Prop := auxDef_6393 fun n S _ _ M => (∀ k u, ∃ (s : ℕ) (g h : Fin s → aux_sym_7951 n) (v : Fin s → S),
  (∀ a i, M.c i (v a) = 0) ∧ M.π k u = ∑ a, M.m (g a) (M.m' (h a) (v a))) ∧
    ∀ (g : aux_sym_7951 n) u, Tendsto (fun k => M.m g (M.π k u)) atTop (𝓝 (M.m g u))

def auxDef_5332 : Prop := auxDef_6393 fun n _ _ _ M => ∀ (g : aux_sym_7951 n) (h : Fin n → aux_sym_7951 n) (a b : ℝ),
  (∀ x, ‖eval x g‖ ^ 2 ≤ a * ∑ i, ‖eval x (h i)‖ ^ 2 + b) → ∀ u, ‖M.m g u‖ ^ 2 ≤ a * ∑ i, ‖M.m (h i) u‖ ^ 2 + b * ‖u‖ ^ 2

def auxDef_1663 : Prop := auxDef_6393 fun n _ _ _ M => ∀ (d : ℕ) (F : aux_sym_7951 n), 2 ≤ d → AuxNs2025 d F → M.AuxNs314 d F

def auxDef_122 : Prop := auxDef_6393 fun n _ _ _ M => ∀ (d : ℕ) (F : aux_sym_7951 n), 2 ≤ d → M.AuxNs314 d F → ∃ C > (0 : ℝ),
  ∀ ζ : aux_sym_7951 n, ζ.IsHomogeneous d → ∀ u v, ‖M.A ζ u‖ ≤ C * size ζ * aux_sym_7789 (M.D F) (M.D' F) u ∧
    ‖M.A' ζ u‖ ≤ C * size ζ * aux_sym_7789 (M.D F) (M.D' F) u ∧
      ‖⟪v, M.m ζ u⟫_ℂ‖ ≤ C * size ζ * aux_sym_7789 (M.D F) (M.D' F) v * aux_sym_7789 (M.D F) (M.D' F) u

def auxDef_4910 : Prop := auxDef_6393 fun n S _ _ M => ∀ (d : ℕ) (F : aux_sym_7951 n), 2 ≤ d → F.IsHomogeneous d → M.AuxNs314 d F →
  ∃ h : aux_sym_3661 S, h.D = M.D F ∧ h.D' = M.D' F

def mvpolyAlgHomComplexDef_15 : Prop := auxDef_6393 fun n S _ _ M => ∀ (d : ℕ) (F ξ : aux_sym_7951 n) (φ : aux_sym_7951 n →ₐ[ℂ] Module.End ℂ S), 1 ≤ d →
  (∀ i, φ (X i) = (2 : ℂ) • M.c (.inr i)) → F.IsHomogeneous d → ξ.IsHomogeneous d → ξ ∉ aux_decl_207 F →
    ∃ q, (∀ i, M.e (.inr i) q = 0 ∧ φ (pderiv i F) q = 0) ∧ φ ξ q = M.w

def aux_sym_223 : Prop := auxDef_6393 fun n _ _ _ M => ∀ (d : ℕ) (F ξ : aux_sym_7951 n), 1 ≤ d → F.IsHomogeneous d → ξ.IsHomogeneous d →
  ξ ∉ aux_decl_207 F → ∃ u, M.D F u = 0 ∧ M.l (M.m ξ u) = 1

def AuxNs564 {r : ℕ} (h : aux_sym_3661 S) (b : Fin r → S) : Prop :=
  Orthonormal ℂ b ∧ ∀ u, h.H u = ∑ i, ⟪b i, u⟫_ℂ • b i

def aux_decl_68 {r : ℕ} (b : Fin r → S) (Y : Module.End ℂ S) : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j => ⟪b i, Y (b j)⟫_ℂ

def aux_sym_1914 {r : ℕ} (v : Fin r → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

def AuxNs1177 {r : ℕ} (T U V : Matrix (Fin r) (Fin r) ℂ) (ε : ℝ) : Prop := Vᴴ * U = 1 ∧
  (∀ β, aux_sym_1914 (U *ᵥ β) ≤ aux_sym_1914 β + aux_sym_1914 (Tᴴ *ᵥ β) - aux_sym_1914 (T *ᵥ β) + ε * aux_sym_1914 β) ∧
    ∀ β, aux_sym_1914 (V *ᵥ β) ≤ aux_sym_1914 β + aux_sym_1914 (T *ᵥ β) - aux_sym_1914 (Tᴴ *ᵥ β) + ε * aux_sym_1914 β

def aux_sym_318 : Prop := auxDef_6393 fun n S _ _ M => ∀ (d r : ℕ) (F : aux_sym_7951 n) (h : aux_sym_3661 S) (b : Fin r → S), 1 ≤ d → AuxNs2025 d F →
  h.D = M.D F → AuxNs564 h b → (∀ ξ η, Commute (aux_decl_68 b (M.m ξ)) (aux_decl_68 b (M.m η))) ∧
    ∀ ξ : aux_sym_7951 n, ξ.IsHomogeneous d → IsNilpotent (aux_decl_68 b (M.m ξ)) ∧ (aux_decl_68 b (M.m ξ) = 0 ↔ ξ ∈ aux_decl_207 F)

def AuxNs100 : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S],
  (∀ (h : aux_sym_3661 S) (r : ℕ), Module.finrank ℂ (LinearMap.range h.H) = r → ∃ b : Fin r → S, AuxNs564 h b) ∧
  ∀ (h h₁ : aux_sym_3661 S) (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), AuxNs894 h h₁ P P' x x' A A' δ →
    Module.finrank ℂ (LinearMap.range h₁.H) = Module.finrank ℂ (LinearMap.range h.H) ∧
    ∀ (r : ℕ) (b b₁ : Fin r → S), AuxNs564 h b → AuxNs564 h₁ b₁ → ∃ U V, AuxNs1177 (aux_decl_68 b x) U V (20 * δ ^ 3) ∧
      ∀ (y : Module.End ℂ S) (c : ℝ), Commute y h₁.D → (∀ u v, ‖⟪v, y u⟫_ℂ‖ ≤ c * aux_sym_7789 h.D h.D' v * aux_sym_7789 h.D h.D' u) →
        ∀ i j, ‖(Vᴴ * aux_decl_68 b₁ y * U - aux_decl_68 b (aux_sym_3864 (h.D' * h.G) A y)) i j‖ ≤ 20 * c * δ ^ 3

structure MatrixLinearMapComplexStruct (d r : ℕ) (θ : aux_sym_7951 n → aux_sym_7951 n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) : Prop where
  comm : ∀ F ξ η, AuxNs2025 d F → Commute (θ F ξ) (θ F η)
  nil : ∀ F ξ, AuxNs2025 d F → ξ.IsHomogeneous d → IsNilpotent (θ F ξ)
  ker : ∀ F ξ, AuxNs2025 d F → ξ.IsHomogeneous d → (θ F ξ = 0 ↔ ξ ∈ aux_decl_207 F)
  frame : ∀ F, AuxNs2025 d F → ∃ (B₁ : aux_sym_7951 n →ₗ[ℂ] aux_sym_7951 n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (B₂ : aux_sym_7951 n →ₗ[ℂ] aux_sym_7951 n →ₗ[ℂ] aux_sym_7951 n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (C δ : ℝ), 0 ≤ C ∧ 0 < δ ∧
    ∀ ζ : aux_sym_7951 n, ζ.IsHomogeneous d → size ζ < δ → ∃ U V, AuxNs1177 (θ F ζ) U V (C * size ζ ^ 3) ∧
      ∀ ξ : aux_sym_7951 n, ξ.IsHomogeneous d → ∀ i j,
        ‖(Vᴴ * θ (F + ζ) ξ * U - (θ F ξ + B₁ ζ ξ + B₂ ζ ζ ξ)) i j‖ ≤ C * size ζ ^ 3 * size ξ

def matrixLinearMapComplexDef_20 : Prop := ∀ n d : ℕ, 2 ≤ d → ∃ (r : ℕ) (θ : aux_sym_7951 n → aux_sym_7951 n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ), MatrixLinearMapComplexStruct d r θ

end aux_sym_4033.aux_sym_8701
