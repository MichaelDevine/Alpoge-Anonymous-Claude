module

public import Proofs.MatrixLinear.MatrixLinearNs370AlgClosureLoc6
public import Proofs.ConvexMeasure.ConvexMeasureNs826IsometricConvexMeasure620Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2544
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs826

section ConvexMeasureNs1594
variable {K : Type} [Field K] {N : ConvexMeasureNs826.{0} K} {Γ T : Type}

def IsMatrixEqPred40 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) :
    N.Sub κ :=
  ⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun k => t k i) ((x i).step (α i))

theorem convex_measure_prop_lem_798 {N' : ConvexMeasureNs826.{0} K} (φ : N.toCoreArithmeticNs170.Hom N'.toCoreArithmeticNs170)
    (h : ∀ A : N.Sub Unit, matrixLinearDef_900 (M := N') (φ.app Unit A) = matrixLinearDef_900 A) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) :
    φ.app κ (IsMatrixEqPred40 t x α) = IsMatrixEqPred40 t (fun i => matrix_linear_prop_lem_2170 φ h (x i)) α := by
  simp only [IsMatrixEqPred40, ConvexMeasureNs826.convex_measure_eq_lem_2530, CoreArithmeticNs170.Hom.matrix_linear_mem_lem_858, ConvexMeasureNs826.convex_measure_eq_lem_6416]
def IsMatrixEqZeroPred8 (x : T → N.F) (σ : Γ → T → T) : Prop :=
  ∀ (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (a : ι → T) (α : ι → ℝ),
    matrixLinearDef_900 (IsMatrixEqPred40 t (fun i => x (σ g (a i))) α) = matrixLinearDef_900 (IsMatrixEqPred40 t (fun i => x (a i)) α)

private theorem witt_subspace_exists_lem_194 {x : T → N.F} {o : T} (ho : x o = 0) (c : Option (T × ℝ)) :
    c.elim ⊤ (fun q => (x q.1).step q.2) = (x (c.elim o Prod.fst)).step (c.elim 0 Prod.snd) := by
  cases c with
  | none => simp [ho, FilteredRingGrading.convex_measure_ne_zero_lem_168]
  | some q => rfl

theorem convex_measure_eq_lem_4188 {x : T → N.F} {σ : Γ → T → T} (inv : IsMatrixEqZeroPred8 x σ) {o : T} (ho : x o = 0)
    (hσ : ∀ g, x (σ g o) = 0)
    (gen : ∀ (ι : Type) [Fintype ι],
      N.ConvexMeasureGenNs (Set.range fun q : T × ℝ => (x q.1).step q.2) ι = Set.univ) (g : Γ) :
    ∃ ψ : N.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170, (∀ τ α, ψ.app Unit ((x τ).step α) = (x (σ g τ)).step α) ∧
      ∀ (ι : Type) [Fintype ι] (A : N.Sub ι), matrixLinearDef_900 (M := N) (ψ.app ι A) = matrixLinearDef_900 A := by
  refine (ConvexMeasureNs826.artin_galois_eq_lem_14 N N (fun c => c.elim ⊤ fun q => (x q.1).step q.2)
    (fun c => c.elim ⊤ fun q => (x (σ g q.1)).step q.2) rfl rfl
    (fun ι _ => Set.eq_univ_of_univ_subset ((gen ι).ge.trans (ConvexMeasureNs826.ConvexMeasureGenNs.mono
      (Set.range_subset_iff.2 fun q => ConvexMeasureNs826.convex_measure_mem_lem_376 (.gen ⟨some q, rfl⟩)))))
    fun a t => ?_).imp fun ψ h => ⟨fun τ α => h.1 (some (τ, α)), h.2⟩
  simp only [witt_subspace_exists_lem_194 ho, witt_subspace_exists_lem_194 (x := fun τ => x (σ g τ)) (hσ g)]
  exact (inv g t _ _).symm
theorem convex_measure_exists_lem_480 [Group Γ] {x : T → N.F} {σ : Γ → T → T} (one : ∀ τ, σ 1 τ = τ)
    (mul : ∀ g h τ, σ (g * h) τ = σ g (σ h τ)) (inv : IsMatrixEqZeroPred8 x σ) {o : T}
    (ho : ∀ g, x (σ g o) = 0) :
    ∃ (M₀ : ConvexMeasureNs826.{0} K) (φ : M₀.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
      (hφ : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), matrixLinearDef_900 (M := N) (φ.app ι S) = matrixLinearDef_900 S)
      (a : ConvexMeasureNs1594 Γ M₀) (x₀ : T → M₀.F),
      M₀.mass_2 = N.mass_2 ∧ (∀ τ, matrix_linear_prop_lem_2170 φ (hφ Unit) (x₀ τ) = x τ) ∧
        ∀ g τ, a.convexMeasureDef_370 g (x₀ τ) = x₀ (σ g τ) := by
  let 𝒰 : Set (N.Sub Unit) := Set.range fun q : T × ℝ => (x q.1).step q.2
  have hx : ∀ τ, x τ ∈ Set.range (matrix_linear_prop_lem_2170 (N.convexMeasureDef_748 𝒰) (convex_measure_mem_lem_338 Unit)) := fun τ => by
    rw [ConvexMeasureNs826.abs_mem_lem_402]
    exact fun α => ConvexMeasureNs826.convex_measure_mem_lem_376 (.gen ⟨(τ, α), rfl⟩)
  choose x₀ hx₀ using hx
  have inv₀ : IsMatrixEqZeroPred8 x₀ σ := by
    intro g ι κ _ _ t b α
    rw [← convex_measure_mem_lem_338 κ, ← convex_measure_mem_lem_338 κ,
      convex_measure_prop_lem_798 _ (convex_measure_mem_lem_338 Unit), convex_measure_prop_lem_798 _ (convex_measure_mem_lem_338 Unit)]
    simpa only [hx₀] using inv g t b α
  have h_step_hyp_44844 : ∀ (ι : Type) [Fintype ι],
      (N.gen 𝒰).ConvexMeasureGenNs (Set.range fun q : T × ℝ => (x₀ q.1).step q.2) ι = Set.univ := fun ι _ =>
    ConvexMeasureNs826.convex_measure_eq_lem_3176 (Set.forall_mem_range.2 fun q =>
      ⟨_, ⟨q, rfl⟩, congrArg (FilteredRingGrading.step · q.2) (hx₀ q.1)⟩)
  have h_step_hyp_41162 : ∀ g, x₀ (σ g o) = 0 := fun g =>
    (ConvexMeasureNs826.convex_measure_eq_lem_3730 _ _).injective (by rw [hx₀, ho, ConvexMeasureNs826.convex_measure_eq_zero_lem_734])
  have h_step_hyp_55278 : x₀ o = 0 := by simpa only [one] using h_step_hyp_41162 1
  choose ψ hψ polynomial_rings_prop_lem_2038 using fun g => convex_measure_eq_lem_4188 inv₀ h_step_hyp_55278 h_step_hyp_41162 h_step_hyp_44844 g
  have matrix_linear_le_lem_796 : ψ 1 = CoreArithmeticNs170.Hom.polynomial_rings_eq_lem_6 _ := ConvexMeasureNs826.convex_measure_eq_lem_3146 h_step_hyp_44844 (polynomial_rings_prop_lem_2038 1) (ConvexMeasureNs826.ConvexMeasureNs748.polynomial_rings_eq_lem_6 _)
    (Set.forall_mem_range.2 fun q => by simp only [hψ, one, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_188])
  have hmul : ∀ g h, ψ (g * h) = (ψ g).comp (ψ h) := fun g h =>
    ConvexMeasureNs826.convex_measure_eq_lem_3146 h_step_hyp_44844 (polynomial_rings_prop_lem_2038 _) (ConvexMeasureNs826.ConvexMeasureNs748.comp (polynomial_rings_prop_lem_2038 h) (polynomial_rings_prop_lem_2038 g))
      (Set.forall_mem_range.2 fun q => by simp only [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_36, hψ, mul])
  exact ⟨N.gen 𝒰, N.convexMeasureDef_748 𝒰, convex_measure_mem_lem_338,
    ⟨⟨ψ, fun _ _ _ => by rw [matrix_linear_le_lem_796, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_188], fun _ _ _ _ _ => by rw [hmul, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_36]⟩,
      polynomial_rings_prop_lem_2038⟩, x₀, convex_measure_mem_lem_338.mass_2.symm, hx₀,
    fun g τ => FilteredRingGrading.ext (funext fun α => hψ g τ α)⟩
end ConvexMeasureNs1594

variable {p : ℕ} [Fact p.Prime]
abbrev Tag (p : ℕ) [Fact p.Prime] : Type := ArtinGaloisStruct14 p ⊕ {φ : PolynomialRingsNs232 p // MatrixLinearNs2146 p φ}

theorem zmod_iff_lem_62 (g : MatrixLinearNs2728 p) {φ : PolynomialRingsNs232 p} (h : MatrixLinearNs2146 p φ) :
    MatrixLinearNs2146 p (φ ∘ₗ g.1.symm.toLinearMap) := by
  have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2
  refine ⟨fun h0 => h.1 (LinearMap.ext fun v => ?_), ?_⟩
  · simpa using LinearMap.congr_fun h0 (g.1 v)
  · filter_upwards [h.2, hg] with n hn hn'
    simp [g.1.symm_apply_eq.2 hn'.symm, hn]
theorem convex_measure_iff_of_zmod_lem {c : ZMod p} (hc : c ≠ 0) {φ : PolynomialRingsNs232 p} :
    MatrixLinearNs2146 p (c • φ) ↔ MatrixLinearNs2146 p φ := by
  simp [MatrixLinearNs2146, hc]
theorem convex_measure_eq_lem_5268 (i : ℕ) : MatrixLinearNs2146 p (IsZmodEventuallyPred p i) := by
  refine ⟨fun h => by simpa [IsZmodEventuallyPred, e] using LinearMap.congr_fun h (e p i),
    eventually_atTop.2 ⟨i + 1, fun n hn => by
      simp [IsZmodEventuallyPred, e, Finsupp.single_apply, show n ≠ i by omega]⟩⟩
theorem core_arithmetic_eq_lem_8044 : MatrixLinearNs2146 p (IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p 1) := by
  refine ⟨fun h => by simpa [IsZmodEventuallyPred, e, Finsupp.single_apply] using LinearMap.congr_fun h (e p 0),
    eventually_atTop.2 ⟨2, fun n hn => by
      simp [IsZmodEventuallyPred, e, Finsupp.single_apply, show n ≠ 0 by omega, show n ≠ 1 by omega]⟩⟩
def Tag.move (g : MatrixLinearNs2728 p) : Tag p → Tag p
  | .inl d => .inl (g.1 d)
  | .inr φ => .inr ⟨φ.1 ∘ₗ g.1.symm.toLinearMap, zmod_iff_lem_62 g φ.2⟩

private theorem ideal_eq_lem_112 (τ : Tag p) : Tag.move 1 τ = τ := by
  cases τ <;> rfl

private theorem move_mul (g h : MatrixLinearNs2728 p) (τ : Tag p) :
    Tag.move (g * h) τ = Tag.move g (Tag.move h τ) := by
  cases τ <;> rfl

structure ConvexMeasureNs1300 {N : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (F : ArtinGaloisStruct14 p → N.F) (H : PolynomialRingsNs232 p → N.F) : Prop where
  integral_ne_zero_lem_4 : F 0 = 0
  inv : IsMatrixEqZeroPred8 (Sum.elim F fun φ => H φ.1) Tag.move
  convex_measure_eq_lem_2454 : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  convex_measure_ne_zero_lem_106 : ∀ (c : ZMod p) φ, c ≠ 0 → MatrixLinearNs2146 p φ → H (c • φ) = H φ
  mean : (F (e p 0)).integrable_integral_eq_of_tendsto_lem = 0
  matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs (F (e p 0)) (H (IsZmodEventuallyPred p 0))
  prop_fld_870 : tensorLiouvilleDef_126 (F (e p 0)) (F (e p 1)) = 0
  prop_fld_1788 : tensorLiouvilleDef_126 (F (e p 0)) (H (IsZmodEventuallyPred p 1)) = 0
  prop_fld_784 : tensorLiouvilleDef_126 (H (IsZmodEventuallyPred p 0)) (H (IsZmodEventuallyPred p 1)) = 0
  convex_measure_eq_of_lin_indep_zmod_lem_2 : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  prop_fld_2308 : H (IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p 1) ⊞₂ H (IsZmodEventuallyPred p 1) = H (IsZmodEventuallyPred p 0) ⊞₂ H (IsZmodEventuallyPred p 1)

open Classical in
theorem ConvexMeasureNs1300.convex_measure_ne_zero_lem_190 {N : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (hN : N.mass_2 = 1) {F : ArtinGaloisStruct14 p → N.F}
    {H : PolynomialRingsNs232 p → N.F} (h : ConvexMeasureNs1300 F H) :
    ∃ Z : ConvexMeasureNs198 p N, (∀ d, d ≠ 0 → Z.F 1 d = F d) ∧ ∀ φ, MatrixLinearNs2146 p φ → Z.H 1 φ = H φ := by
  obtain ⟨M₀, j, hj, a, x₀, hm, hx, ha⟩ :=
    @convex_measure_exists_lem_480 (AlgClosureLoc6 p) _ N (MatrixLinearNs2728 p) (Tag p) _ (Sum.elim F fun φ => H φ.1) Tag.move
      ideal_eq_lem_112 move_mul       h.inv (.inl 0) fun g => by simp [Tag.move, h.integral_ne_zero_lem_4]
  have inj := (ConvexMeasureNs826.convex_measure_eq_lem_3730 j (hj Unit)).injective
  have I : ∀ τ τ', tensorLiouvilleDef_126 (x₀ τ) (x₀ τ') =
      tensorLiouvilleDef_126 (Sum.elim F (fun φ => H φ.1) τ) (Sum.elim F (fun φ => H φ.1) τ') :=
    fun τ τ' => by rw [← ConvexMeasureNs826.convex_measure_eq_lem_2520 j (hj Unit), hx, hx]
  let X : ConvexMeasureNs34 a :=
    { F := fun d => x₀ (.inl d)
      H := fun ψ => if hψ : MatrixLinearNs2146 p ψ then x₀ (.inr ⟨ψ, hψ⟩) else 0
      prop_fld_178 := fun g d _ => ha g (.inl d)
      prop_fld_2368 := fun g ψ hψ => by simp only [dif_pos hψ, dif_pos (zmod_iff_lem_62 g hψ)]; exact ha g _
      convex_measure_eq_lem_2454 := fun c d hc => inj (by rw [hx, hx]; exact h.convex_measure_eq_lem_2454 c d hc)
      convex_measure_ne_zero_lem_106 := fun c ψ hc => by
        by_cases hψ : MatrixLinearNs2146 p ψ
        · simp only [dif_pos hψ, dif_pos ((convex_measure_iff_of_zmod_lem hc).2 hψ)]
          exact inj (by rw [hx, hx]; exact h.convex_measure_ne_zero_lem_106 c ψ hc hψ)
        · simp only [dif_neg hψ, dif_neg (mt (convex_measure_iff_of_zmod_lem hc).1 hψ)]
      mean := by rw [← ConvexMeasureNs826.convex_measure_iff_lem_26 j (hj Unit), hx]; exact h.mean
      matrix_linear_eq_lem_3368 := by
        simp only [dif_pos (convex_measure_eq_lem_5268 0)]
        rw [← ConvexMeasureNs826.convex_measure_iff_lem_266 j (hj Unit), hx, hx]; exact h.matrix_linear_eq_lem_3368
      prop_fld_870 := (I _ _).trans h.prop_fld_870
      prop_fld_1788 := by simp only [dif_pos (convex_measure_eq_lem_5268 1)]; exact (I _ _).trans h.prop_fld_1788
      prop_fld_784 := by
        simp only [dif_pos (convex_measure_eq_lem_5268 0), dif_pos (convex_measure_eq_lem_5268 1)]
        exact (I _ _).trans h.prop_fld_784
      convex_measure_eq_of_lin_indep_zmod_lem_2 := inj (by simp only [ConvexMeasureNs826.convex_measure_eq_lem_1150, hx]; exact h.convex_measure_eq_of_lin_indep_zmod_lem_2)
      prop_fld_2308 := by
        simp only [dif_pos core_arithmetic_eq_lem_8044, dif_pos (convex_measure_eq_lem_5268 0), dif_pos (convex_measure_eq_lem_5268 1)]
        exact inj (by simp only [ConvexMeasureNs826.convex_measure_eq_lem_1150, hx]; exact h.prop_fld_2308) }
  have hm₀ : M₀.mass_2 = 1 := hm.trans hN
  obtain ⟨B⟩ := MatrixLinearNs370.convex_measure_ne_zero_lem_190 hm₀ X
  exact ⟨⟨M₀, hm₀, a, X, B, j, hj⟩, fun d hd => (ConvexMeasureNs198.convex_measure_eq_lem_380 _ hd).trans (hx (.inl d)),
    fun ψ hψ => (ConvexMeasureNs198.zmod_ne_zero_lem_2 _ hψ).trans ((congrArg _ (dif_pos hψ)).trans (hx _))⟩
end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2544
