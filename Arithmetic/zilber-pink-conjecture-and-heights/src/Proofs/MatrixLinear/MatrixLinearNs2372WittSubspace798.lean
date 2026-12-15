import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ToC

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private def wittSubspaceDef_798 (f : ℝ →ₗ[ℚ] ℚ) : AbelianHeightsNs14 g ℝ →ₗ[ℚ] AbelianHeightsNs14 g ℚ := f.mapMatrix

private lemma matrix_linear_exists_lem_1054 {x : ℝ} (h : ∀ f : ℝ →ₗ[ℚ] ℚ, f x = 0) : x = 0 :=
  (Module.forall_dual_apply_eq_zero_iff ℚ x).1 h

private lemma matrix_linear_exists_lem_1196 : ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 1 := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 ≠ 0 := by
    by_contra h
    exact one_ne_zero (matrix_linear_exists_lem_1054 fun f => by_contra fun hf => h ⟨f, hf⟩)
  exact ⟨(f 1)⁻¹ • f, by simp [hf]⟩

private lemma matrix_linear_eq_lem_5192 (f : ℝ →ₗ[ℚ] ℚ) (c : ℝ) (A : AbelianHeightsNs14 g ℚ) :
    wittSubspaceDef_798 f (c • toR A) = f c • A := by
  ext i j
  have : c * (A i j : ℝ) = A i j • c := by rw [Rat.smul_def, mul_comm]
  simp [wittSubspaceDef_798, toR, this, mul_comm]

private lemma matrix_linear_mem_of_submodule_lem_174 {U : Submodule ℚ (AbelianHeightsNs14 g ℚ)} {Y : AbelianHeightsNs14 g ℝ}
    (hY : Y ∈ submoduleDef_216 (U : Set (AbelianHeightsNs14 g ℚ))) (f : ℝ →ₗ[ℚ] ℚ) : wittSubspaceDef_798 f Y ∈ U := by
  suffices ∀ c : ℝ, wittSubspaceDef_798 f (c • Y) ∈ U by simpa using this 1
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    intro c
    show wittSubspaceDef_798 f (c • toR A) ∈ U
    rw [matrix_linear_eq_lem_5192]
    exact U.smul_mem _ hA
  | zero => intro c; simp
  | add x y _ _ hx hy => intro c; rw [smul_add, map_add]; exact U.add_mem (hx c) (hy c)
  | smul a x _ hx => intro c; rw [smul_smul]; exact hx _

private lemma matrix_linear_mem_of_submodule_lem_120 {U : Submodule ℚ (AbelianHeightsNs14 g ℚ)} {Y : AbelianHeightsNs14 g ℝ}
    (h : ∀ f : ℝ →ₗ[ℚ] ℚ, wittSubspaceDef_798 f Y ∈ U) : Y ∈ submoduleDef_216 (U : Set (AbelianHeightsNs14 g ℚ)) := by
  classical
  set b := Module.Basis.ofVectorSpace ℚ ℝ
  let S : Finset _ := Finset.univ.biUnion fun p : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g) =>
    (b.repr (Y p.1 p.2)).support
  have hY : Y = ∑ i ∈ S, b i • toR (wittSubspaceDef_798 (b.coord i) Y) := by
    ext k l
    have hsub : (b.repr (Y k l)).support ⊆ S :=
      Finset.subset_biUnion_of_mem (fun p : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g) =>
        (b.repr (Y p.1 p.2)).support) (Finset.mem_univ (k, l))
    have key := b.linearCombination_repr (Y k l)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hsub _
      (fun i _ => zero_smul ℚ (b i))] at key
    rw [Matrix.sum_apply]
    conv_lhs => rw [← key]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [wittSubspaceDef_798, toR, Rat.smul_def, mul_comm]
  rw [hY]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h _, rfl⟩)

private lemma matrix_linear_eq_lem_2230 (f : ℝ →ₗ[ℚ] ℚ) (B : AbelianHeightsNs14 g ℚ) (Y : AbelianHeightsNs14 g ℝ) :
    f (toR B * Y).trace = (B * wittSubspaceDef_798 f Y).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show (toR B i j) * Y j i = B i j • Y j i by simp [toR, Rat.smul_def], map_smul]
  simp [wittSubspaceDef_798, smul_eq_mul]

private lemma lin_indep_prop_lem_62 {k : ℕ} {v : Fin k → AbelianHeightsNs14 g ℚ} (core_arithmetic_eq_lem_15176 : LinearIndependent ℚ v) :
    LinearIndependent ℝ (toR ∘ v) := by
  rw [Fintype.linearIndependent_iff] at core_arithmetic_eq_lem_15176 ⊢
  intro c hc i
  apply matrix_linear_exists_lem_1054
  intro f
  have h := congrArg (wittSubspaceDef_798 f) hc
  simp only [Function.comp_apply, map_sum, map_zero, matrix_linear_eq_lem_5192] at h
  exact core_arithmetic_eq_lem_15176 (fun j => f (c j)) h i

private lemma submodule_eq_lem_388 (s : Set (AbelianHeightsNs14 g ℚ)) :
    submoduleDef_216 (Submodule.span ℚ s : Set (AbelianHeightsNs14 g ℚ)) = Submodule.span ℝ (toR '' s) := by
  apply le_antisymm
  · unfold submoduleDef_216
    apply Submodule.span_le.mpr
    rintro _ ⟨A, hA, rfl⟩
    show A.map (Rat.cast : ℚ → ℝ) ∈ Submodule.span ℝ (toR '' s)
    induction hA using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero =>
      have h0 : (0 : AbelianHeightsNs14 g ℚ).map (Rat.cast : ℚ → ℝ) = 0 := by ext i j; simp
      rw [h0]; exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      have hxy : (x + y).map (Rat.cast : ℚ → ℝ) =
          x.map (Rat.cast : ℚ → ℝ) + y.map (Rat.cast : ℚ → ℝ) := by ext i j; simp
      rw [hxy]; exact add_mem hx hy
    | smul q x _ hx =>
      have hq : (q • x).map (Rat.cast : ℚ → ℝ) = (q : ℝ) • x.map (Rat.cast : ℚ → ℝ) := by
        ext i j; simp
      rw [hq]; exact Submodule.smul_mem _ _ hx
  · unfold submoduleDef_216
    exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

private lemma finrank_eq_of_submodule_lem_16 (U : Submodule ℚ (AbelianHeightsNs14 g ℚ)) :
    Module.finrank ℝ (submoduleDef_216 (U : Set (AbelianHeightsNs14 g ℚ))) = Module.finrank ℚ U := by
  let b := Module.finBasis ℚ U
  have h_mem_hyp_2074 : Submodule.span ℚ (Set.range (fun i => (b i : AbelianHeightsNs14 g ℚ))) = U := by
    have hr : Set.range (fun i => (b i : AbelianHeightsNs14 g ℚ)) = U.subtype '' Set.range b := by
      rw [← Set.range_comp]; rfl
    rw [hr, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  conv_lhs => rw [← h_mem_hyp_2074]
  have hli : LinearIndependent ℝ (toR ∘ fun i => (b i : AbelianHeightsNs14 g ℚ)) :=
    lin_indep_prop_lem_62 (b.linearIndependent.map' U.subtype U.ker_subtype)
  rw [submodule_eq_lem_388, ← Set.range_comp, finrank_span_eq_card hli]
  simp

private def matrixDef_16 (φ : Module.Dual ℚ (AbelianHeightsNs14 g ℚ)) : AbelianHeightsNs14 g ℚ :=
  Matrix.of fun i j => φ (Matrix.single j i 1)

private lemma matrix_linear_eq_lem_5864 (φ : Module.Dual ℚ (AbelianHeightsNs14 g ℚ)) (A : AbelianHeightsNs14 g ℚ) :
    φ A = (matrixDef_16 φ * A).trace := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum, Matrix.trace, Matrix.diag, Matrix.mul_apply, matrixDef_16, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hs : Matrix.single j i (A j i) = A j i • Matrix.single j i (1 : ℚ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, smul_eq_mul, mul_comm]

private lemma matrix_linear_iff_of_submodule_lem_20 (U : Submodule ℚ (AbelianHeightsNs14 g ℚ)) :
    ∃ T : Finset (AbelianHeightsNs14 g ℚ), ∀ A, A ∈ U ↔ ∀ B ∈ T, (B * A).trace = 0 := by
  classical
  let D := U.dualAnnihilator
  let derivDef_20 := Module.finBasis ℚ D
  refine ⟨Finset.univ.image (fun i => matrixDef_16 (derivDef_20 i : Module.Dual ℚ (AbelianHeightsNs14 g ℚ))), fun A => ?_⟩
  simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, ← matrix_linear_eq_lem_5864]
  constructor
  · intro hA i
    exact (Submodule.mem_dualAnnihilator _).mp (derivDef_20 i).2 A hA
  · intro h
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := U), Submodule.mem_dualCoannihilator]
    intro φ hφ
    have schemes_curves_eq_lem_3492 : (LinearMap.applyₗ (R := ℚ) A).comp D.subtype = 0 :=
      derivDef_20.ext fun i => by simpa using h i
    simpa using LinearMap.congr_fun schemes_curves_eq_lem_3492 ⟨φ, hφ⟩

private lemma abs_iff_lem_214 (T : Set (AbelianHeightsNs14 g ℚ)) (Y : AbelianHeightsNs14 g ℝ) :
    Y ∈ submoduleDef_216 {A | ∀ B ∈ T, (B * A).trace = 0} ↔ ∀ B ∈ T, (toR B * Y).trace = 0 := by
  let W : Submodule ℚ (AbelianHeightsNs14 g ℚ) :=
    { carrier := {A | ∀ B ∈ T, (B * A).trace = 0}
      add_mem' := fun ha hb B hB => by rw [mul_add, trace_add, ha B hB, hb B hB, add_zero]
      zero_mem' := fun B _ => by simp
      smul_mem' := fun c A ha B hB => by rw [mul_smul_comm, trace_smul, ha B hB, smul_zero] }
  change Y ∈ submoduleDef_216 (W : Set (AbelianHeightsNs14 g ℚ)) ↔ _
  constructor
  · intro hY B hB
    exact matrix_linear_exists_lem_1054 fun f => by rw [matrix_linear_eq_lem_2230]; exact matrix_linear_mem_of_submodule_lem_174 hY f B hB
  · intro h
    exact matrix_linear_mem_of_submodule_lem_120 fun f B hB => by rw [← matrix_linear_eq_lem_2230, h B hB, map_zero]

private lemma submodule_abs_mem_lem_26 (𝔩 : Lie g) {Y : AbelianHeightsNs14 g ℝ} (hY : Y ∈ matrixLinearDef_666 𝔩) : toC Y ∈ core_arithmetic_le_lem 𝔩 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact Submodule.subset_span ⟨A, hA, rfl⟩
  | zero => simp [toC]
  | add x y _ _ hx hy =>
    have : toC (x + y) = toC x + toC y := by ext; simp [toC]
    rw [this]; exact add_mem hx hy
  | smul a x _ hx =>
    have : toC (a • x) = (a : ℂ) • toC x := by ext; simp [toC]
    rw [this]; exact Submodule.smul_mem _ _ hx

private lemma matrix_linear_mem_lem_1316 (𝔩 : Lie g) {W : AbelianHeightsNs14 g ℂ} (hW : W ∈ core_arithmetic_le_lem 𝔩) (c : ℂ) :
    (c • W).map re ∈ matrixLinearDef_666 𝔩 ∧ (c • W).map im ∈ matrixLinearDef_666 𝔩 := by
  induction hW using Submodule.span_induction generalizing c with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have hR : toR A ∈ matrixLinearDef_666 𝔩 := Submodule.subset_span ⟨A, hA, rfl⟩
    have h1 : (c • toC (toR A)).map re = c.re • toR A := by ext; simp [toC, toR]
    have h2 : (c • toC (toR A)).map im = c.im • toR A := by ext; simp [toC, toR]
    rw [h1, h2]
    exact ⟨Submodule.smul_mem _ _ hR, Submodule.smul_mem _ _ hR⟩
  | zero =>
    have h : ((c • (0 : AbelianHeightsNs14 g ℂ)).map re) = 0 ∧ (c • (0 : AbelianHeightsNs14 g ℂ)).map im = 0 := by
      constructor <;> ext <;> simp
    rw [h.1, h.2]; exact ⟨zero_mem _, zero_mem _⟩
  | add x y _ _ hx hy =>
    have h1 : (c • (x + y)).map re = (c • x).map re + (c • y).map re := by ext; simp
    have h2 : (c • (x + y)).map im = (c • x).map im + (c • y).map im := by ext; simp
    rw [h1, h2]
    exact ⟨add_mem (hx c).1 (hy c).1, add_mem (hx c).2 (hy c).2⟩
  | smul a x _ hx =>
    rw [smul_smul]; exact hx (c * a)

private lemma matrix_linear_iff_lem_470 (𝔩 : Lie g) (Y Z : AbelianHeightsNs14 g ℝ) :
    toC Y + I • toC Z ∈ core_arithmetic_le_lem 𝔩 ↔ Y ∈ matrixLinearDef_666 𝔩 ∧ Z ∈ matrixLinearDef_666 𝔩 := by
  constructor
  · intro h
    have h1 : ((1 : ℂ) • (toC Y + I • toC Z)).map re = Y := by ext; simp [toC]
    have h2 : ((1 : ℂ) • (toC Y + I • toC Z)).map im = Z := by ext; simp [toC]
    have := matrix_linear_mem_lem_1316 𝔩 h 1
    rw [h1, h2] at this
    exact this
  · rintro ⟨hY, IsConvexMeasureExistsPred82⟩
    exact add_mem (submodule_abs_mem_lem_26 𝔩 hY) (Submodule.smul_mem _ _ (submodule_abs_mem_lem_26 𝔩 IsConvexMeasureExistsPred82))

private lemma submodule_iff_lem_44 (𝔩 : Lie g) (A : AbelianHeightsNs14 g ℚ) : toR A ∈ matrixLinearDef_666 𝔩 ↔ A ∈ 𝔩 := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span ⟨A, h, rfl⟩⟩
  obtain ⟨f, hf⟩ := matrix_linear_exists_lem_1196
  have := matrix_linear_mem_of_submodule_lem_174 (U := 𝔩.toSubmodule) h f
  rwa [← one_smul ℝ (toR A), matrix_linear_eq_lem_5192, hf, one_smul] at this

private lemma matrix_linear_mem_lem_566 (𝔩 : Lie g) {Y Z : AbelianHeightsNs14 g ℝ} (hY : Y ∈ matrixLinearDef_666 𝔩) (IsConvexMeasureExistsPred82 : Z ∈ matrixLinearDef_666 𝔩) :
    Y * Z - Z * Y ∈ matrixLinearDef_666 𝔩 := by
  have gen : ∀ A ∈ 𝔩, ∀ W ∈ matrixLinearDef_666 𝔩, toR A * W - W * toR A ∈ matrixLinearDef_666 𝔩 := by
    intro A hA W hW
    induction hW using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B, hB, rfl⟩ := hx
      have hAB : toR A * toR B - toR B * toR A = toR ⁅A, B⁆ := by
        change (Rat.castHom ℝ).mapMatrix A * (Rat.castHom ℝ).mapMatrix B -
          (Rat.castHom ℝ).mapMatrix B * (Rat.castHom ℝ).mapMatrix A = (Rat.castHom ℝ).mapMatrix ⁅A, B⁆
        rw [Ring.lie_def, map_sub, map_mul, map_mul]
      show toR A * toR B - toR B * toR A ∈ matrixLinearDef_666 𝔩
      rw [hAB]
      exact Submodule.subset_span ⟨_, 𝔩.lie_mem hA hB, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => convert add_mem hx hy using 1; noncomm_ring
    | smul a x _ hx =>
      convert Submodule.smul_mem _ a hx using 1
      rw [mul_smul_comm, smul_mul_assoc, smul_sub]
  induction hY using Submodule.span_induction with
  | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact gen A hA Z IsConvexMeasureExistsPred82
  | zero => simp
  | add x y _ _ hx hy => convert add_mem hx hy using 1; noncomm_ring
  | smul a x _ hx =>
    convert Submodule.smul_mem _ a hx using 1
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]

private lemma matrix_linear_subset_lem_4 (𝔩 : Lie g) :
    (matrixLinearDef_666 𝔩 : Set (AbelianHeightsNs14 g ℝ)) ⊆ closure (toR '' (𝔩 : Set (AbelianHeightsNs14 g ℚ))) := by
  set S := toR '' (𝔩 : Set (AbelianHeightsNs14 g ℚ))
  have matrix_linear_le_lem_250 : ∀ x ∈ closure S, ∀ y ∈ closure S, x + y ∈ closure S := by
    intro x hx y hy
    refine map_mem_closure₂ continuous_add hx hy ?_
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨A + B, add_mem hA hB, by ext; simp [toR]⟩
  have log_height_finrank_le_lem_62 : ∀ (q : ℚ), ∀ x ∈ closure S, (q : ℝ) • x ∈ closure S := by
    intro q x hx
    refine map_mem_closure (continuous_const_smul (q : ℝ)) hx ?_
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨q • A, Submodule.smul_mem _ _ hA, by ext; simp [toR]⟩
  have supp_deg_mem_lem : ∀ (c : ℝ), ∀ x ∈ closure S, c • x ∈ closure S := by
    intro c x hx
    have polynomial_rings_eq_lem_148 : IsClosed {c : ℝ | c • x ∈ closure S} :=
      isClosed_closure.preimage (continuous_id.smul continuous_const)
    have hsub : closure (Set.range ((↑) : ℚ → ℝ)) ⊆ {c : ℝ | c • x ∈ closure S} :=
      closure_minimal (by rintro _ ⟨q, rfl⟩; exact log_height_finrank_le_lem_62 q x hx) polynomial_rings_eq_lem_148
    rw [Rat.denseRange_cast.closure_range] at hsub
    exact hsub (Set.mem_univ c)
  let M : Submodule ℝ (AbelianHeightsNs14 g ℝ) :=
    { carrier := closure S
      add_mem' := fun hx hy => matrix_linear_le_lem_250 _ hx _ hy
      zero_mem' := subset_closure ⟨0, zero_mem _, by ext; simp [toR]⟩
      smul_mem' := fun c x hx => supp_deg_mem_lem c x hx }
  have hle : matrixLinearDef_666 𝔩 ≤ M := Submodule.span_le.mpr (fun _ ⟨A, hA, hx⟩ => subset_closure ⟨A, hA, hx⟩)
  exact hle

theorem artin_galois_eq_lem_5302 : ArtinGaloisNs1838 := by
  intro g
  refine ⟨fun U => ⟨finrank_eq_of_submodule_lem_16 U, matrix_linear_iff_of_submodule_lem_20 U⟩, abs_iff_lem_214,
    fun 𝔩 => ⟨matrix_linear_iff_lem_470 𝔩, submodule_iff_lem_44 𝔩, fun Y hY Z IsConvexMeasureExistsPred82 => matrix_linear_mem_lem_566 𝔩 hY IsConvexMeasureExistsPred82,
      Submodule.le_topologicalClosure _, matrix_linear_subset_lem_4 𝔩⟩⟩

end MatrixLinearNs2372
