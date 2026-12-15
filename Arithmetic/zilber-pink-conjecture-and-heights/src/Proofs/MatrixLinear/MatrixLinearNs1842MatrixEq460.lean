import Proofs.TensorLiouville.OptimalSubvarietiesPolynomialRingsMem
import Proofs.AbelianHeights.MatrixLinearNs1842PrimeAbsStruct

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex MatrixLinearNs2372
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

lemma matrix_eq_lem_460 {G : ℕ} (A B : AbelianHeightsNs14 G ℚ) : OptimalSubvarieties.toC (A * B) = OptimalSubvarieties.toC A * OptimalSubvarieties.toC B := Matrix.map_mul (f := Rat.castHom ℂ)
lemma matrix_linear_eq_lem_13344 {G : ℕ} (A B : AbelianHeightsNs14 G ℚ) : OptimalSubvarieties.toC (A - B) = OptimalSubvarieties.toC A - OptimalSubvarieties.toC B := by ext i j; simp [OptimalSubvarieties.toC]
lemma matrix_linear_mem_lem_1566 {G : ℕ} {𝔩 : Lie G} (h : ∀ A ∈ 𝔩, PolynomialRingsNs660 A) {X : AbelianHeightsNs14 G ℂ} (hX : X ∈ core_arithmetic_le_lem 𝔩) : PolynomialRingsNs660 X := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have := congrArg (Rat.castHom ℂ).mapMatrix (h A hA)
    have e : (Rat.castHom ℂ).mapMatrix (J (Fin G) ℚ) = J (Fin G) ℂ := by
      ext (i | i) (j | j) <;> simp [J, Matrix.one_apply, apply_ite]
    rw [map_add, map_mul, map_mul, map_zero, e] at this
    exact this
  | zero => simp [PolynomialRingsNs660]
  | add x y _ _ a b => unfold PolynomialRingsNs660 at *; rw [transpose_add, add_mul, mul_add]; linear_combination (norm := abel) a + b
  | smul c x _ a => unfold PolynomialRingsNs660 at *; rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, a, smul_zero]

section
variable (l : coreArithmeticDef_1042)
include l
lemma polynomial_rings_ne_zero_lem_164 {A : AbelianHeightsNs14 (g + r) ℚ} : A ∈ LieSubalgebra.lieSpan ℚ _ {A : AbelianHeightsNs14 (g + r) ℚ | IsTensorLiouvilleExistsPred10 A} ↔ IsTensorLiouvilleExistsPred10 A := by
  obtain ⟨𝔭, h, -⟩ := (l.val_fld_3830 g r).2.1
  exact ⟨fun a => (h A).1 (LieSubalgebra.lieSpan_le.2 (fun B b => (h B).2 b) a), fun a => LieSubalgebra.subset_lieSpan a⟩
lemma matrix_linear_le_lem_262 {𝔩 𝔨 : Lie (g + r)} (a : ∀ A ∈ 𝔩, IsTensorLiouvilleExistsPred10 A) (b : ∀ A ∈ 𝔨, IsTensorLiouvilleExistsPred10 A) : ∀ A ∈ 𝔩 ⊔ 𝔨, IsTensorLiouvilleExistsPred10 A := fun _ h =>
  (polynomial_rings_ne_zero_lem_164 l).1 ((show 𝔩 ⊔ 𝔨 ≤ LieSubalgebra.lieSpan ℚ _ _ from
    sup_le (fun A x => (polynomial_rings_ne_zero_lem_164 l).2 (a A x)) fun A x => (polynomial_rings_ne_zero_lem_164 l).2 (b A x)) h)
lemma matrix_linear_le_lem_1318 {𝔲 : Sub r} (hu : PolynomialRingsNs2078 𝔲) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) : OptimalSubvarieties.ConvexMeasureNs1540 (combinatorics_graph_mem_lem_360 𝔲 T) T ∧ tensorLiouvilleDef_70 𝔲 T ≤ combinatorics_graph_mem_lem_360 𝔲 T :=
  have a := (((l.val_fld_3830 g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1
  have le : tensorLiouvilleDef_70 𝔲 T ≤ combinatorics_graph_mem_lem_360 𝔲 T := le_inf (LieSubalgebra.le_normalizer _) fun A x => (polynomial_rings_ne_zero_lem_164 l).2 (a.2.1 A x)
  ⟨a.up le fun _ x => (polynomial_rings_ne_zero_lem_164 l).1 x.2, le⟩
lemma matrix_linear_subset_lem_80 {𝔲 : Sub r} (hu : PolynomialRingsNs2078 𝔲) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) : OptimalSubvarieties.submoduleAbsDef (combinatorics_graph_mem_lem_360 𝔲 T) T ⊆ OptimalSubvarieties.submoduleAbsDef (tensorLiouvilleDef_70 𝔲 T) T := by
  have a := (((l.val_fld_3830 g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1
  obtain ⟨b, le⟩ := matrix_linear_le_lem_1318 l hu hT
  refine ((l.val_fld_546 g r _ T (b.matrix_linear_prop_lem_2132 l)).2.2.2.1 _ (a.matrix_linear_prop_lem_2132 l)).2.2.2.1.2 ?_
  rw [inf_eq_right.2 le]
  refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨A, hA, rfl⟩
  have R : matrixLinearDef_1292 T * matrixDef_106 T = I • matrixDef_106 T := (((l.val_fld_5166 g r T hT).2.1 _).2 rfl).1
  have e : matrixDef_792 T = (matrixDef_106 T)ᵀ * J (Fin (g + r)) ℂ := by
    rw [matrixDef_106, transpose_fromRows, J, fromCols_mul_fromBlocks, hT.1.eq]; simp [matrixDef_792]
  have L : matrixDef_792 T * matrixLinearDef_1292 T = -(I • matrixDef_792 T) := by
    rw [e, Matrix.mul_assoc, eq_neg_of_add_eq_zero_right (matrix_linear_mem_lem_1566 (fun A x => (a.2.1 A x).1) a.2.2), Matrix.mul_neg,
      ← Matrix.mul_assoc, ← transpose_mul, R, transpose_smul, Matrix.smul_mul]
  have m : ∀ X ∈ core_arithmetic_le_lem (tensorLiouvilleDef_70 𝔲 T), matrixDef_792 T * (OptimalSubvarieties.toC A * X - X * OptimalSubvarieties.toC A) * matrixDef_106 T ∈ submodule_abs_mem_lem_20 (tensorLiouvilleDef_70 𝔲 T) T := fun X hX => by
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B, hB, rfl⟩ := hx
      rw [← matrix_eq_lem_460, ← matrix_eq_lem_460, ← matrix_linear_eq_lem_13344]
      exact Submodule.subset_span ⟨_, (LieSubalgebra.mem_normalizer_iff _ A).1 hA.1 B hB, rfl⟩
    | zero => simp
    | add x y _ _ a b =>
      rw [mul_add, add_mul, add_sub_add_comm, Matrix.mul_add, Matrix.add_mul]; exact add_mem a b
    | smul c x _ a =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c a
  have := Submodule.smul_mem _ (2 * I)⁻¹ (m _ a.2.2)
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, L, Matrix.mul_assoc _ (matrixLinearDef_1292 T), R, Matrix.mul_smul,
    Matrix.neg_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.smul_mul, sub_neg_eq_add, ← add_smul, ← two_mul, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero), one_smul] at this
  exact this
lemma matrix_linear_le_lem_2026 (𝔲 : Sub r) {𝔩 : Lie (g + r)} (h : ∀ A ∈ 𝔩, IsTensorLiouvilleExistsPred10 A) : 𝔩 ≤ (subsetEqualIndicator g 𝔲).normalizer := fun A hA => by
  obtain ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, -⟩ := l.val_fld_388 g r
  obtain ⟨s, c, hc⟩ := h A hA
  obtain ⟨a, v, S, ha, -, rfl⟩ := (log_sum_prod_exists_lem ℚ A (-c)).1 ⟨s, by simpa using hc⟩
  refine (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => ?_
  obtain ⟨S', hS, rfl⟩ := (abelian_heights_eq_lem_2914 𝔲 B).1 hB
  rw [Ring.lie_def, (m1 ℚ (-c) 0 0 a 0 v 0 S S').2.2.2.2 ha (by simp [PolynomialRingsNs660])]
  exact (abelian_heights_eq_lem_2914 𝔲 _).2 ⟨(2 * c) • S', 𝔲.smul_mem _ hS, by simp [matrixLinearDef_962]⟩
lemma finrank_lt_lem_90 {𝔲 : Sub r} (hu : PolynomialRingsNs2078 𝔲) {T : ArtinGaloisNs1088 (g + r)} {𝔩 : Lie (g + r)} (h : OptimalSubvarieties.ArtinGaloisNs1668 𝔩 T)
    (s : OptimalSubvarieties.submoduleAbsDef 𝔩 T ⊆ OptimalSubvarieties.submoduleAbsDef (tensorLiouvilleDef_70 𝔲 T) T) : OptimalSubvarieties.ArtinGaloisNs1668 (subsetEqualIndicator g 𝔲 ⊔ 𝔩) T ∧ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲 ⊔ 𝔩) T ⊆ OptimalSubvarieties.submoduleAbsDef (tensorLiouvilleDef_70 𝔲 T) T ∧
      (¬ OptimalSubvarieties.submoduleAbsDef 𝔩 T ⊆ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) T → Module.finrank ℚ 𝔲 < OptimalSubvarieties.finrankDef_12 (subsetEqualIndicator g 𝔲 ⊔ 𝔩) T) := by
  obtain ⟨a, n, d, -⟩ := ((l.val_fld_3830 g r).2.2 T h.1).2.2.2.2.2 𝔲 hu
  have i := ((l.val_fld_546 g r _ T h).2.2.2.1 _ (a.matrix_linear_prop_lem_2132 l)).1
  obtain ⟨n1, e1⟩ := ((l.val_fld_546 g r _ T n).2.2.2.1 _ h).2.2.2.2 (matrix_linear_le_lem_2026 l 𝔲 h.2.1)
  obtain ⟨-, e2⟩ := ((l.val_fld_546 g r _ T n).2.2.2.1 _ i).2.2.2.2 (matrix_linear_le_lem_2026 l 𝔲 i.2.1)
  have matrix_linear_eq_lem_9940 := tensor_liouville_le_lem_246 l h (a.matrix_linear_prop_lem_2132 l) s
  have matrix_linear_eq_lem_662 := finrank_submodule_le_lem_6 (show subsetEqualIndicator g 𝔲 ⊔ 𝔩 ⊓ tensorLiouvilleDef_70 𝔲 T ≤ (subsetEqualIndicator g 𝔲 ⊔ 𝔩) ⊓ tensorLiouvilleDef_70 𝔲 T from
    sup_le (le_inf le_sup_left le_sup_right) (inf_le_inf_right _ le_sup_right)) T
  have matrix_linear_eq_lem_8308 := finrank_submodule_le_lem_6 (show subsetEqualIndicator g 𝔲 ⊓ (𝔩 ⊓ tensorLiouvilleDef_70 𝔲 T) ≤ subsetEqualIndicator g 𝔲 ⊓ 𝔩 from inf_le_inf_left _ inf_le_left) T
  refine ⟨n1, ((l.val_fld_546 g r _ T n1).2.2.2.1 _ (a.matrix_linear_prop_lem_2132 l)).2.2.2.1.2 (by omega), fun c => ?_⟩
  have := ((l.val_fld_546 g r _ T h).2.2.2.1 _ n).2.2.2.1.not.1 c
  rw [inf_comm] at this
  omega
lemma matrix_linear_eq_lem_5964 {𝔲 : Sub r} (hu : PolynomialRingsNs2078 𝔲) {p T : ArtinGaloisNs1088 (g + r)} (hp : p ∈ absDef_574 g r) (h : T ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) p) :
    OptimalSubvarieties.submoduleAbsDef (tensorLiouvilleDef_70 𝔲 T) T = OptimalSubvarieties.submoduleAbsDef (tensorLiouvilleDef_70 𝔲 p) p := by
  have a := (((l.val_fld_3830 g r).2.2 p hp).2.2.2.2.2 𝔲 hu).1
  have b := (((l.val_fld_3830 g r).2.2 T h.1).2.2.2.2.2 𝔲 hu).1
  have a' := a.artin_galois_iff_lem_678.1 (submodule_exists_lem_20 le_sup_right p h)
  have b' := b.artin_galois_iff_lem_678.1 (submodule_exists_lem_20 le_sup_right T ⟨hp, by simpa using neg_mem h.2⟩)
  have e : tensorLiouvilleDef_70 𝔲 T = tensorLiouvilleDef_70 𝔲 p := le_antisymm (sup_le (a'.matrix_linear_le_lem_1848 l) le_sup_right) (sup_le (b'.matrix_linear_le_lem_1848 l) le_sup_right)
  rw [e, a.closed_eq_lem_28 a']
lemma matrix_linear_mem_lem_670 (𝔲 : Sub r) : ∃ c : ℕ, ∀ (𝔩 : Lie (g + r)) N, (∀ A ∈ 𝔩, IsTensorLiouvilleExistsPred10 A) → MatrixLinearNs466 𝔩 N → MatrixLinearNs466 (subsetEqualIndicator g 𝔲 ⊔ 𝔩) (N + c) := by
  have fix : ∀ γ : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 γ → ∀ A ∈ subsetEqualIndicator g 𝔲, combinatoricsGraphDef_32 γ.1 * A * combinatoricsGraphDef_32 γ⁻¹.1 = A := fun γ hγ A hA => by
    obtain ⟨S, -, rfl⟩ := ((l.val_fld_388 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨a, ha, b, c, -, e⟩ := (((l.val_fld_346 g r).1 ℚ).1 _).1 ((l.val_fld_346 g r).2.2.1 γ hγ).1
    have := (((l.val_fld_346 g r).1 ℚ).2.2 a ha b c).2.2 0 0 0 S (by simp [PolynomialRingsNs660])
    rw [← e] at this
    rw [this, Matrix.mul_assoc, ← matrix_eq_lem_772, mul_inv_cancel, show combinatoricsGraphDef_32 (1 : IsMultiplicativeSpectrumPoint (g + r)).1 = 1 from
      Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
    simp [matrixLinearDef_962]
  obtain ⟨c, γ₀, h0, hc⟩ := (l.val_fld_1900 g r).1 (subsetEqualIndicator g 𝔲)
  refine ⟨c, fun 𝔩 N hp ⟨γ, h1, hN⟩ => ⟨γ, h1, ?_⟩⟩
  have norm_sum_eq_lem_28 := matrix_linear_le_lem_2026 l 𝔲 hp
  let 𝔰 : Lie (g + r) :=
    { toSubmodule := (subsetEqualIndicator g 𝔲).toSubmodule ⊔ 𝔩.toSubmodule
      lie_mem' := fun {x y} hx hy => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
        obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
        refine Submodule.mem_sup.2 ⟨⁅a, a'⁆ + ⁅a, b'⁆ + ⁅b, a'⁆, add_mem (add_mem ((subsetEqualIndicator g 𝔲).lie_mem ha ha')
          ((LieSubalgebra.mem_normalizer_iff' _ _).1 (norm_sum_eq_lem_28 hb') a ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (norm_sum_eq_lem_28 hb) a' ha'),
          ⁅b, b'⁆, 𝔩.lie_mem hb hb', ?_⟩
        rw [add_lie, lie_add, lie_add]; abel }
  have le : subsetEqualIndicator g 𝔲 ⊔ 𝔩 ≤ 𝔰 := sup_le (fun _ x => Submodule.mem_sup_left x) fun _ x => Submodule.mem_sup_right x
  refine le_trans (b := 𝔰.toSubmodule) le (sup_le (hc.trans (Submodule.span_mono ?_)) (hN.trans (Submodule.span_mono ?_)))
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_left (b := 𝔩) a, B, fun i j => (b i j).trans (by push_cast; omega), by rw [e, fix _ h0 A a, fix _ h1 A a]⟩
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_right (a := subsetEqualIndicator g 𝔲) a, B, fun i j => (b i j).trans (by push_cast; omega), e⟩
end

lemma abs_le_lem_1282 {c c' : ℝ} {τ : ArtinGaloisNs1088 g} (h : CombinatoricsGraphNs10 c τ) (hc : c' ≤ c) (c0 : 0 < c') : CombinatoricsGraphNs10 c' τ :=
  ⟨h.1, fun i => hc.trans (h.2.1 i), fun i j => (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (h.2.2.1 i j),
    fun m => (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun i _ =>
      mul_nonneg (c0.le.trans (hc.trans (h.2.1 i))) (sq_nonneg _))).trans (h.2.2.2.1 m), h.2.2.2.2⟩
theorem convexMeasureDef_42 (q : MatrixLinearNs2372.ComplexAnalyticNs108.IsArtinGaloisIffPred76) (go : IsAbelianHeightsLtPred4) (lc : IsFinrankExistsPred20) : CoreArithmeticNs1734 := by
  have one : ∀ G, ConvexMeasureNs412 fun M => ∃ c 𝒯, CoreArithmeticNs3170 G M c 𝒯 ∧ ∀ U, U ∈ 𝒯 ↔ MatrixLinearNs2372.ComplexAnalyticNs108.IsCardExistsPred94 U := fun G =>
    ConvexMeasureNs412.mono (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (q G) (go G)) fun M _ ⟨⟨𝒯, lv, hq⟩, c₁, _, h⟩ => by
      obtain ⟨-, -, c, c', -, c0, le, -, red, -, b⟩ := id lv
      rcases le_total c' c₁ with e | e
      · obtain ⟨C, δ, d0, d⟩ := b.decay
        exact ⟨c₁, 𝒯, ⟨lv, h.red, { b with decay := ⟨C, δ, d0, fun τ x => d τ (abs_le_lem_1282 x e c0)⟩ }, h.low, h.galois_mem_lem_4⟩, hq⟩
      · obtain ⟨C, C0, d⟩ := h.low
        exact ⟨c', 𝒯, ⟨lv, ⟨c0, fun τ x => (red τ x).imp fun _ y => abs_le_lem_1282 y le c0⟩, b,
          ⟨C, C0, fun τ x => d τ (abs_le_lem_1282 x e h.red.1)⟩, h.galois_mem_lem_4⟩, hq⟩
  intro g
  refine ConvexMeasureNs412.mono (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (one g) (one (g + g))) (lc (g + g)))
    (⟨64, by norm_num, fun _ _ h => h⟩ : ConvexMeasureNs412 (64 ∣ ·))) fun M _ h => ⟨h.2, ?_, h.1.2⟩
  rintro G (rfl | rfl)
  exacts [h.1.1.1, h.1.1.2]
end OptimalSubvarieties.MatrixLinearNs1842
