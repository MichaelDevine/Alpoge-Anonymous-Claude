import Proofs.Measure.MeasurableMeasureIntegrable162
import Proofs.Submodule.SubmodulePrimeInnerProd
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly162
import Proofs.Matrix.MatrixDetTrace37

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278
open Matrix Complex
open W hiding AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672
open aux_sym_10665 (aux_sym_5701 aux_sym_364 aux_sym_4497 aux_decl_156 aux_sym_6806)
open MeasureTheory Filter Topology RealInnerProductSpace

structure aux_sym_96 (G : Type) [Group G] where
  H : Type
  [nm : NormedAddCommGroup H]
  [aux_sym_6129 : InnerProductSpace ℝ H]
  [cp : CompleteSpace H]
  π : G →* (H ≃ₗᵢ[ℝ] H)
attribute [instance] aux_sym_96.nm aux_sym_96.aux_sym_6129 aux_sym_96.cp
def aux_sym_96.aux_sym_34 {G : Type} [Group G] (R : aux_sym_96 G) (A : Set G) (v : R.H) : Prop := ∀ g ∈ A, R.π g v = v
def auxDef_10322 (P : ∀ (𝒢 : Type) [Group 𝒢] [TopologicalSpace 𝒢] [MeasurableSpace 𝒢], Measure 𝒢 → Subgroup 𝒢 → Prop) : Prop :=
  ∀ (𝒢 : Type) [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] [T2Space 𝒢] [LocallyCompactSpace 𝒢]
    [SecondCountableTopology 𝒢] [MeasurableSpace 𝒢] [BorelSpace 𝒢] (ν : Measure 𝒢) [ν.IsHaarMeasure] (Γ : Subgroup 𝒢)
    [DiscreteTopology Γ], P 𝒢 ν Γ
def measurableSumDef : Prop := auxDef_10322 fun 𝒢 _ _ _ ν Γ => ∃ F, IsFundamentalDomain Γ F ν ∧ ∀ (B B' : ℕ → Set 𝒢) (m : ℕ → ℕ),
  (∀ i, MeasurableSet (B' i)) → (∀ g, ∃ γ ∈ Γ, ∃ i, 0 < m i ∧ γ * g ∈ B i) → (∀ i, ∀ g ∈ B i, m i ≤ {γ ∈ Γ | γ * g ∈ B' i}.encard) →
    ν F ≤ ∑' i, ν (B' i) / m i
def auxDef_380 : Prop := auxDef_10322 fun 𝒢 _ _ _ ν Γ => ∀ (Δ : Subgroup 𝒢) (Λ : ℕ → Subgroup 𝒢) F (κ : 𝒢 → ℝ), Γ ≤ Δ → Λ 0 = Γ → Antitone Λ →
  (∀ j, (Λ j).relIndex Γ ≠ 0 ∧ ∀ α ∈ Δ, ∃ i, ∀ γ ∈ Λ i, α⁻¹ * γ * α ∈ Λ j) → IsFundamentalDomain Γ F ν → ν F < ⊤ → Continuous κ →
  HasCompactSupport κ → (∀ g, 0 ≤ κ g ∧ κ g ≤ 1) → ∃ (R : aux_sym_96 Δ) (k : 𝒢 → R.H) (e : R.H),
    Dense {v | ∃ j, R.aux_sym_34 {α | α.1 ∈ Λ j} v} ∧ R.aux_sym_34 Set.univ e ∧ ‖e‖ = 1 ∧ ∀ g, R.aux_sym_34 {α | α.1 ∈ Γ} (k g) ∧
      ⟪k g, e⟫ * ν.real F = ∫ x, κ x ∂ν ∧ ((∀ γ ∈ Γ, ∀ x, κ x ≠ 0 → κ (g⁻¹ * γ * g * x) ≠ 0 → γ = 1) → ‖k g‖ ^ 2 ≤ ⟪k g, e⟫) ∧
      ∀ g', (∀ α, ⟪R.π α (k g), k g'⟫ ≠ 0 → ∃ γ ∈ Γ, ∃ γ' ∈ Γ, ∃ x, κ x ≠ 0 ∧ κ (g'⁻¹ * (γ' * α * γ) * g * x) ≠ 0) ∧
        ∀ v j, R.aux_sym_34 {α | α.1 ∈ Λ j} v → Dense (Subtype.val '' {α | R.π α v = v}) → ⟪v, k g⟫ = ⟪v, k g'⟫
def auxDef_3369 : Prop := ∀ (Δ G : Type) [Group Δ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (p : Δ →* G) (R : aux_sym_96 Δ),
  DenseRange p → Dense {v | ∃ O ∈ 𝓝 (1 : G), R.aux_sym_34 (p ⁻¹' O) v} → ∃ π : G →* (R.H ≃ₗᵢ[ℝ] R.H), (∀ α, π (p α) = R.π α) ∧
    ∀ v, Continuous (π · v) ∧ ∀ O, IsOpen O → R.aux_sym_34 (p ⁻¹' O) v → ∀ g ∈ O, π g v = v
def auxDef_3883 : Prop := ∀ (G : Type) [Group G] (R : aux_sym_96 G) (x z : Fin 3 → G) (r j : ℕ) (u v u₀ : R.H), r.Prime → 16 ≤ r →
  (∀ i, x i * x (i + 1) = x (i + 1) * x i * z i ∧ Commute (z i) (x i) ∧ Commute (z i) (x (i + 1)) ∧
    Dense {w | ∃ m, R.π (z i ^ r ^ m) w = w}) → R.aux_sym_34 (Set.range x) u₀ → (∀ w, R.aux_sym_34 (Set.range x) w → ⟪u - u₀, w⟫ = 0) →
  ‖u‖ * ‖v‖ < 2 ^ j * |⟪u₀, v⟫| → ∃ s : List (G × G), s.length = j + 1 ∧
    (∀ p ∈ s, p.1 ∈ Subgroup.zpowers (x 2) ∧ p.2 ∈ Subgroup.closure {x 0, x 1}) ∧ ⟪R.π (s.map fun p => p.1 * p.2).prod u, v⟫ ≠ 0
def aux_sym_8992 : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (r : ℕ) [Fact r.Prime],
  (∀ (x : Fin 3 → Fin 3 → ℚ_[r] → G) (S : Subgroup G), IsClosed (S : Set G) → (∀ i j, i ≠ j → Continuous (x i j) ∧ ∀ a b,
    x i j (a + b) = x i j a * x i j b ∧ ∀ k, k ≠ i → k ≠ j → x i j a * x j k b * (x i j a)⁻¹ * (x j k b)⁻¹ = x i k (a * b)) → x 0 1 1 ∈ S → x 1 2 1 ∈ S →
    x 2 0 (r : ℚ_[r])⁻¹ ∈ S → ∀ i j a, i ≠ j → x i j a ∈ S) ∧ ∀ (R : aux_sym_96 G) v a g, Continuous (R.π · v) → R.π a v = v →
      Tendsto (fun m : ℕ => a ^ m * g * (a ^ m)⁻¹) atTop (𝓝 1) → R.π g v = v
def expISupDef : Prop := ∀ (K : Type) [Field K] [CharZero K] n (E F H : aux_sym_5046 n K), IsNilpotent E → IsNilpotent F → E * F - F * E = H →
  let x := fun A : aux_sym_5046 n K => IsNilpotent.exp A
  (Commute H E → Commute H F → IsNilpotent H ∧ x E * x F = x F * x E * x H) ∧ (H * E - E * H = (2 : K) • E →
    H * F - F * H = -((2 : K) • F) → ⨆ m : ℤ, Module.End.eigenspace H.mulVecLin m = ⊤ ∧ ∀ (t : K) (m : ℤ) v, t ≠ 0 →
      H *ᵥ v = (m : K) • v → (x (t • E) * x (-t⁻¹ • F) * x (t • E) * (x (-E) * x F * x (-E))) *ᵥ v = t ^ m • v)
section
variable (D : AuxStruct54) {r : ℕ} [Fact r.Prime]
def aux_sym_10624 (Z : aux_sym_3583 D.n ℚ_[r]) : aux_sym_5046 D.n ℚ_[r] := IsNilpotent.exp (ad D.L ℚ_[r] Z)
structure aux_sym_9301 (Z : Fin 3 → Fin 3 → aux_sym_3583 D.n ℚ_[r]) (a : aux_sym_3583 D.n ℚ_[r]) : Prop where
  rel : ∀ i j, i ≠ j → ad D.L _ (Z i j) ^ 3 = 0 ∧ ad D.L _ (Z i j) ^ 2 *ᵥ Z j i = -((2 : ℚ_[r]) • Z i j) ∧ ∀ k, k ≠ i → k ≠ j →
    ad D.L _ (Z i j) *ᵥ Z j k = Z i k ∧ ad D.L _ (Z i j) *ᵥ Z i k = 0 ∧ ad D.L _ (Z i j) *ᵥ Z k j = 0
  all : ∀ W : Submodule ℚ_[r] (aux_sym_3583 D.n ℚ_[r]), Z 0 1 ∈ W → (∀ b, ∀ w ∈ W, ad D.L _ b *ᵥ w ∈ W) → W = ⊤
  aux_sym_1814 : (minpoly ℚ_[r] (ad D.L _ a)).Separable ∧ ad D.L _ a *ᵥ ad D.L _ (Z 0 1) *ᵥ Z 1 0 = 0 ∧
    ∀ b b', ad D.L _ a *ᵥ b = 0 → ad D.L _ a *ᵥ b' = 0 → ad D.L _ b *ᵥ b' = 0
end
def primeNormDef_9 : Prop := ∀ D₀, auxDef_194 D₀ → AuxNs3581 D₀ → ∃ (r : ℕ) (_ : Fact r.Prime), 16 ≤ r ∧ ∀ n, ∃ c : ℕ, ∀ D ι X, auxDef_194 D → D.n ≤ n →
  aux_sym_8415 D₀ D ι X X → ∃ Z a, aux_sym_9301 D (r := r) Z a ∧ ∀ g ∈ Algebra.adjoin ℤ_[r] (Set.range fun p : Fin 3 × Fin 3 => ad D.L ℚ_[r] (Z p.1 p.2)),
    ∀ i j, ‖g i j‖ ≤ (X + 2) ^ c
def auxDef_13882 : Prop := ∀ (D : AuxStruct54) (r : ℕ) [Fact r.Prime] (S : Submonoid (aux_sym_5046 D.n ℚ_[r])) (N : Set (aux_sym_3583 D.n ℚ_[r])),
  (∀ Z ∈ N, IsNilpotent (ad D.L _ Z) ∧ ∀ t : ℚ_[r], aux_sym_10624 D (t • Z) ∈ S) → (∀ W, Lie.Sub D.L W → (∀ Z ∈ N, Z ∈ W) → W = ⊤) →
    ∃ ε > 0, ∀ g, Lie.AuxNs120 D.L g → E.aux_sym_7106 ε g 1 → g ∈ closure (S : Set (aux_sym_5046 D.n ℚ_[r]))
def auxDef_191 : Prop := ∀ (D : AuxStruct54) (M : ℕ) (τ : aux_sym_5046 D.n ℚ), auxDef_194 D → 0 < M → D.AuxNs199 D τ → (∃ x ∈ D.X, aux_sym_816 τ x = x) → ¬ IsOfFinOrder τ →
  aux_sym_11009 D ⊆ closure (aux_sym_1372 '' Submonoid.closure (insert τ (aux_sym_3395 '' D.aux_sym_5807 M)))
def auxDef_10593 : Prop := auxDef_144 → aux_sym_5566.aux_sym_9564 → auxDef_191
def auxDef_8263 : Prop := ∀ (D : AuxStruct54) (r : ℕ) [Fact r.Prime] Z a (S : Subgroup (GL (Fin D.n) ℚ_[r])), auxDef_194 D → 3 < r → aux_sym_9301 D Z a →
  IsClosed (S : Set (GL (Fin D.n) ℚ_[r])) → (∀ i j (t : ℚ_[r]) g, i ≠ j → g.1 = aux_sym_10624 D (t • Z i j) → g ∈ S) →
  (∀ s ∈ S, ∀ Y g, IsNilpotent (ad D.L _ Y) → g.1 = aux_sym_10624 D Y → Tendsto (fun m : ℕ => s ^ m * g * (s ^ m)⁻¹) atTop (𝓝 1) → g ∈ S) →
    (∃ j, ∀ γ ∈ D.aux_sym_5807 (3 * r ^ j), ∃ g ∈ S, g.1 = E.aux_sym_274 (aux_sym_3395 γ)) ∧
      aux_sym_11009 D ⊆ closure (aux_sym_1372 '' {α ∈ E.aux_sym_3254 D r 3 | ∃ g ∈ S, g.1 = E.aux_sym_274 α})
def auxDef_13975 : Prop := expISupDef → auxDef_13882 → E.auxDef_8584 → auxDef_191 → auxDef_8263
def auxDef_4962 : Prop := AuxNs1431 fun c D X => ∃ (p : ℕ → aux_sym_3583 D.n ℝ) (m : ℕ → ℕ), (∀ y ∈ D.X, ∃ γ ∈ D.aux_sym_5807 3, ∃ i, 0 < m i ∧ aux_sym_995 D 1 (aux_sym_47 γ y) (p i)) ∧
  (∀ i, p i ∈ D.X ∧ ∀ y, aux_sym_995 D 1 y (p i) → m i ≤ {γ ∈ D.aux_sym_5807 3 | aux_sym_995 D c (aux_sym_47 γ y) (p i)}.encard) ∧
    ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ (X + 2) ^ c
def auxDef_3272 : Prop := aux_sym_8323 → auxDef_144 → AuxNs1720 → finsetCardDef_78 → auxDef_4082 → auxDef_4023 → measurableSumDef → auxDef_380 → auxDef_3369 → auxDef_3883 → aux_sym_8992 → expISupDef → primeNormDef_9 → E.auxDef_6171 → auxDef_8263 → auxDef_4962 → auxDef_2554

structure aux_sym_9917 (D : AuxStruct54) (J : aux_sym_3583 D.n ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) (e f : ι → aux_sym_3583 D.n ℂ) : Prop where
  det : A.det ≠ 0 ∧ J ∈ D.X
  rel : ∀ i j, ad D.L ℂ (ad D.L ℂ (e j) *ᵥ f j) *ᵥ e i = A i j • e i ∧ ad D.L ℂ (ad D.L ℂ (e j) *ᵥ f j) *ᵥ f i = -(A i j • f i) ∧
    (i ≠ j → ad D.L ℂ (e i) *ᵥ f j = 0)
  aux_sym_1588 : ∀ i, e i ≠ 0 ∧ ∃ c : ℂ, (N.aux_sym_5344 D J).map ofReal *ᵥ star (e i) = c • f i
  gen : ∀ W, Lie.Sub D.L W → (∀ i, e i ∈ W ∧ f i ∈ W) → W = ⊤
def complexDef_451 : Prop := ∀ D J m (A : aux_sym_5046 m ℤ) e f, aux_sym_9917 D J A e f → ∃ e' f', aux_sym_9917 D J A e' f' ∧
  ∀ i, ad D.L ℂ (aux_sym_135 J) *ᵥ e' i = 0 ∨ ad D.L ℂ (aux_sym_135 J) *ᵥ e' i = I • e' i
def AuxNs4090 (D : AuxStruct54) (g : aux_sym_5046 D.n ℝ) : Prop := ∀ (m : ℕ) (W : Submodule ℂ ((Fin m → Fin D.n) → ℂ)),
  (∀ h ∈ aux_sym_11009 D, ∀ w ∈ W, aux_sym_10665.G.aux_sym_7793 (Fin m) (h.map ofReal) *ᵥ w ∈ W) → ∀ w ∈ W, aux_sym_10665.G.aux_sym_7793 (Fin m) (g.map ofReal) *ᵥ w ∈ W
def auxDef_5343 : Prop := ∀ (D : AuxStruct54) (α : aux_sym_5046 D.n ℚ) (q : ℕ), D.AuxNs199 D α → q.Coprime 3 → IsIntegral ℤ (((q : ℚ) / 3) • (α - 1)) → AuxNs4090 D (aux_sym_1372 α)
def auxDef_7877 : Prop := ∀ D J m (A : aux_sym_5046 m ℤ) e f, aux_sym_9917 D J A e f → ∀ g, aux_sym_4497 D g → AuxNs4090 D g → g ∈ aux_sym_11009 D
def auxDef_6543 : Prop := auxDef_144 → auxDef_5343
def auxDef_2835 : Prop := auxDef_144 → complexDef_451 → auxDef_7877

end aux_sym_6671.aux_sym_10278
