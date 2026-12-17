import Proofs.Matrix.MatrixSubmoduleLinearMap59
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.G
open Matrix Complex aux_sym_9078 Filter Topology
open aux_sym_9078.aux_sym_5475 (aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_4569 AuxStruct302 auxDef_6169 aux_decl_677 aux_sym_7674 submoduleDef_133 aux_sym_4596 auxDef_6215 aux_sym_192 aux_sym_907 AuxNs457)
open aux_sym_9078.aux_sym_6091.G hiding aux_decl_215 aux_sym_216
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

structure aux_sym_2504 : Prop where
  (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (aux_sym_3185 : auxDef_11251) (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_4723 : auxDef_8349) (aux_sym_5558 : auxDef_2417) (aux_sym_629 : auxDef_5463)
section
variable {K : Type} [Field K] [CharZero K] [Algebra ℚ K]
omit [Algebra ℚ K] in
theorem aux_eq_lem_11479 : aux_sym_3549 K (aux_sym_154 g r ℚ) = aux_sym_154 g r K := eq_of_ring_hom_lem_286 (Rat.castHom K)
omit [Algebra ℚ K] in
theorem aux_eq_lem_14472 : aux_sym_3549 K (pp g r ℚ) = pp g r K := of_ring_hom_lem_25 (Rat.castHom K)
omit [Algebra ℚ K] in
theorem aux_lem_22403 {G : ℕ} {A : AuxNs196 G ℚ} (h : aux_sym_2941 A) : aux_sym_2941 (aux_sym_3549 K A) := by
  have := congrArg (aux_sym_3549 K) h
  rwa [eq_of_matrix_lem_646, aux_sym_9370, aux_sym_9370, aux_eq_lem_13394, matrix_eq_zero_lem_22] at this
omit [CharZero K] in
theorem of_linear_map_lem_22 {G : ℕ} {Y : AuxNs196 G K} (h : aux_sym_2941 Y) (l : K →ₗ[ℚ] ℚ) : aux_sym_2941 (Y.map l) := by
  have := congrArg (fun M : AuxNs196 G K => M.map l) h
  simp only [← aux_eq_lem_13394 (K := K), aux_sym_4899, eq_of_linear_map_lem_84, eq_of_linear_map_lem_82, Matrix.map_zero _ (map_zero l)] at this
  exact this
omit [Algebra ℚ K] in
theorem aux_sym_7290.aux_sym_3549 {c : ℚ} {A : AuxNs196 (g + r) ℚ} (h : aux_sym_7290 c A) : aux_sym_7290 (c : K) (aux_sym_3549 K A) :=
  ⟨aux_lem_22403 h.1, by rw [← aux_eq_lem_11479, ← aux_sym_9370, h.2, eq_of_matrix_lem_400]⟩
theorem aux_sym_7290.aux_sym_2765 {c : K} {Y : AuxNs196 (g + r) K} (h : aux_sym_7290 c Y) (l : K →ₗ[ℚ] ℚ) : aux_sym_7290 (l c) (Y.map l) :=
  ⟨of_linear_map_lem_22 h.1 l, by rw [← eq_of_linear_map_lem_82, aux_eq_lem_11479, h.2, ← aux_eq_lem_11479, eq_of_matrix_linear_map_lem_4]⟩
end
def aux_sym_187 (g r : ℕ) : Lie (g + r) := aux_decl_596 (fun A => ∃ c, aux_sym_7290 c A) ⟨0, aux_lem_15934⟩ (fun _ _ ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.add k⟩)
  (fun c _ ⟨_, h⟩ => ⟨_, h.smul c⟩) fun _ _ ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.aux_sym_1028 k⟩
theorem aux_lem_25848 {𝔲 : Sub r} {T : aux_sym_3628 (g + r)} {A : AuxNs196 (g + r) ℚ} :
    A ∈ aux_sym_10014 𝔲 T ↔ (∀ b ∈ aux_sym_2974 𝔲 T, A * b - b * A ∈ aux_sym_2974 𝔲 T) ∧ auxDef_2505 A :=
  (LieSubalgebra.mem_inf _ _ _).trans (and_congr aux_iff_lem_2036 ⟨fun h => aux_iff_lem_698.2
    (LieSubalgebra.lieSpan_le (K := aux_sym_187 g r).2 (fun _ h => aux_iff_lem_698.1 h) h), fun h => LieSubalgebra.subset_lieSpan h⟩)
theorem complex_iff_lem_91 {G : ℕ} {𝔩 : Lie G} {Y : AuxNs196 G ℂ} : Y ∈ aux_sym_2832.aux_sym_13 𝔩 ↔ ∀ l : ℂ →ₗ[ℚ] ℚ, Y.map l ∈ 𝔩 :=
  linear_map_iff_of_matrix_submodule_lem (U := 𝔩.toSubmodule)
theorem aux_sym_4536 {G : ℕ} {𝔩 : Lie G} {A : AuxNs196 G ℚ} (h : A ∈ 𝔩) : aux_sym_3549 ℂ A ∈ aux_sym_2832.aux_sym_13 𝔩 := aux_sym_8489 (U := 𝔩.toSubmodule) h
theorem aux_lem_4604 {G : ℕ} {𝔩 h_step_24355 : Lie G} (h : 𝔩 ≤ h_step_24355) : aux_sym_2832.aux_sym_13 𝔩 ≤ aux_sym_2832.aux_sym_13 h_step_24355 := Submodule.span_mono (Set.image_mono h)
theorem aux_lem_9387 {G : ℕ} {U V W : Lie G} (h : ∀ A ∈ U, ∀ B ∈ V, A * B - B * A ∈ W) :
    ∀ Y ∈ aux_sym_2832.aux_sym_13 U, ∀ Z ∈ aux_sym_2832.aux_sym_13 V, Y * Z - Z * Y ∈ aux_sym_2832.aux_sym_13 W :=
  mem_of_matrix_submodule_lem_16 (U := U.toSubmodule) (V := V.toSubmodule) (W := W.toSubmodule) h
theorem exists_of_complex_lem_5 {𝔩 : Lie (g + r)} (h : ∀ A ∈ 𝔩, auxDef_2505 A) {Y : AuxNs196 (g + r) ℂ} (hY : Y ∈ aux_sym_2832.aux_sym_13 𝔩) : ∃ c, aux_sym_7290 c Y := by
  induction hY using Submodule.span_induction with
  | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; obtain ⟨c, hc⟩ := aux_iff_lem_698.1 (h A hA); exact ⟨_, hc.aux_sym_3549⟩
  | zero => exact ⟨0, aux_lem_15934⟩
  | add x y _ _ hx hy => exact ⟨_, hx.choose_spec.add hy.choose_spec⟩
  | smul a x _ hx => exact ⟨_, hx.choose_spec.smul a⟩
theorem aux_lem_16361 {A : AuxNs196 (g + r) ℚ} (h : auxDef_2505 A) {γ : aux_sym_5458 (g + r)} (k : AuxNs3229 γ) : auxDef_2505 (auxDef_13176 ℚ γ A) :=
  aux_iff_lem_698.2 ((aux_iff_lem_698.1 h).imp fun _ h => h.aux_sym_7833 k)
theorem aux_lem_7235 {m n k : Type} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n k ℝ) : aux_sym_267 (A * B) = aux_sym_267 A * aux_sym_267 B :=
  Matrix.map_mul (f := ofRealHom)
theorem eq_of_matrix_lem_208 {m n : Type} (A B : Matrix m n ℝ) : aux_sym_267 (A - B) = aux_sym_267 A - aux_sym_267 B := by ext; simp [aux_sym_267]
theorem complex_eq_of_matrix_lem_76 {m n : Type} (A : Matrix m n ℚ) : aux_sym_267 (aux_sym_3549 ℝ A) = aux_sym_3549 ℂ A := by ext; simp [aux_sym_267]
theorem complex_eq_lem_739 {G : ℕ} (γ : aux_sym_5458 G) (A : AuxNs196 G ℝ) : aux_sym_267 (auxDef_13176 ℝ γ A) = auxDef_13176 ℂ γ (aux_sym_267 A) := by
  rw [auxDef_13176, aux_lem_7235, aux_lem_7235, ← aux_eq_lem_8148 (K := ℝ) γ, ← aux_eq_lem_8148 (K := ℝ) γ⁻¹, complex_eq_of_matrix_lem_76, complex_eq_of_matrix_lem_76, aux_eq_lem_8148, aux_eq_lem_8148]; rfl

namespace aux_sym_2504
variable (F : aux_sym_2504) {T : aux_sym_3628 (g + r)} {𝔲 : Sub r}
include F
theorem aux_lem_32166 (h : T ∈ aux_sym_10858 g r) : aux_sym_2832.aux_sym_7570 (aux_sym_2832.aux_decl_364 T) T := ((F.aux_sym_8362 g r).2.2 T h).1
theorem aux_le_lem_7911 (h : T ∈ aux_sym_10858 g r) {𝔥 : Lie (g + r)} (k : aux_sym_8744 T ∈ aux_sym_2832.aux_sym_13 𝔥) : aux_sym_2832.aux_decl_364 T ≤ 𝔥 := ((F.aux_sym_8362 g r).2.2 T h).2.1 𝔥 k
theorem aux_lem_23028 (h : T ∈ aux_sym_10858 g r) (u : aux_sym_9860 𝔲) : aux_sym_2832.aux_sym_7570 (aux_sym_2974 𝔲 T) T := (((F.aux_sym_8362 g r).2.2 T h).2.2.2.2.2 𝔲 u).1
theorem aux_sym_9307 {𝔥 : Lie (g + r)} (h : aux_sym_2832.aux_sym_7570 𝔥 T) : aux_sym_2832.aux_sym_5787 𝔥 T := (((F.aux_sym_8362 g r).2.2 T h.1).2.2.1 𝔥 h).1
theorem aux_iff_lem_1782 (h : T ∈ aux_sym_10858 g r) {𝔩 : Lie (g + r)} (k : ∀ A ∈ 𝔩, auxDef_2505 A) : aux_sym_2832.aux_sym_5787 𝔩 T ↔ aux_sym_2832.aux_decl_364 T ≤ 𝔩.normalizer :=
  ((F.aux_sym_8362 g r).2.2 T h).2.2.2.1 𝔩 k
theorem aux_lem_31698 (h : T ∈ aux_sym_10858 g r) : aux_sym_7290 (-I) (aux_sym_8744 T) :=
  ⟨(exists_of_complex_lem_5 (F.aux_lem_32166 h).2.1 (F.aux_lem_32166 h).2.2).choose_spec.1, aux_sym_3911.1 (((F.aux_sym_3185 g r T h).2.1 _).2 rfl).2.2⟩
theorem aux_lem_21552 (h : T ∈ aux_sym_10858 g r) : aux_sym_8744 T * aux_sym_8744 T = -1 := by
  have d := (F.aux_sym_3185 g r T h).1.isUnit
  have e : (fromBlocks (I • 1) 0 0 (-I • 1) : AuxNs196 (g + r) ℂ) * fromBlocks (I • 1) 0 0 (-I • 1) = -1 := by
    rw [← fromBlocks_one, fromBlocks_neg, fromBlocks_multiply]; simp [smul_smul]
  unfold aux_sym_8744
  generalize (fromBlocks (I • 1) 0 0 (-I • 1) : AuxNs196 (g + r) ℂ) = D at e
  linear_combination (norm := noncomm_ring) aux_sym_7649 T * D * nonsing_inv_mul _ d * D * (aux_sym_7649 T)⁻¹ + aux_sym_7649 T * e * (aux_sym_7649 T)⁻¹
    - mul_nonsing_inv _ d
theorem aux_eq_lem_15271 {R : Type} [Field R] (c : R) (a : AuxNs196 g R) (v : aux_sym_2832.aux_sym_8656 g r R) (S : AuxNs4330 r R) : aux_sym_8626 (aux_sym_241 c a v S) = a :=
  ((F.m1 g r).1 R c c c a a v v S S).2.2.1
theorem aux_eq_lem_12134 (h : T ∈ aux_sym_10858 g r) : aux_sym_8626 (aux_sym_8744 T) = aux_sym_267 (aux_sym_822 (aux_sym_358 T)) := by rw [(F.aux_sym_3185 g r T h).2.2.1, F.aux_eq_lem_15271]
theorem aux_sym_9366 {γ : aux_sym_5458 (g + r)} (k : AuxNs3229 γ) : aux_decl_405 (aux_sym_345 γ.1) := ((F.aux_sym_1112 g r).2.2.1 γ k).1
theorem aux_sym_4863 {G : ℕ} (γ : AuxNs196 G ℤ) (τ : aux_sym_3628 G) : aux_sym_47 γ τ = complexDef_601 (aux_sym_345 γ) τ := (F.aux_sym_1247 G).1 γ τ
theorem aux_sym_3423 (h : T ∈ aux_sym_10858 g r) {γ : aux_sym_5458 (g + r)} (k : AuxNs3229 γ) :
    aux_sym_47 γ.1 T ∈ aux_sym_10858 g r ∧ aux_sym_8744 (aux_sym_47 γ.1 T) = auxDef_13176 ℂ γ (aux_sym_8744 T) := by
  obtain ⟨a, b, -⟩ := (F.aux_sym_3185 g r T h).2.2.2 _ (F.aux_sym_9366 k)
  rw [F.aux_sym_4863, b, show aux_sym_2832.toC (aux_sym_345 γ.1) = aux_sym_2041 ℂ γ from aux_eq_lem_8148 γ, aux_eq_lem_2959]
  exact ⟨a, rfl⟩
theorem aux_eq_lem_6882 (h : T ∈ aux_sym_10858 g r) {γ δ : aux_sym_5458 (g + r)} (k : AuxNs3229 γ) (k' : AuxNs3229 δ) :
    aux_sym_47 (γ * δ).1 T = aux_sym_47 γ.1 (aux_sym_47 δ.1 T) := by
  rw [F.aux_sym_4863, F.aux_sym_4863, F.aux_sym_4863, Submonoid.coe_mul, aux_sym_6091.G.aux_sym_2869]
  exact ((F.aux_sym_3185 g r T h).2.2.2 _ (F.aux_sym_9366 k')).2.2 _ (F.aux_sym_9366 k)
theorem aux_eq_lem_4093 (h : T ∈ aux_sym_10858 g r) {γ : aux_sym_5458 (g + r)} (k : AuxNs3229 γ) : aux_sym_47 (γ⁻¹).1 (aux_sym_47 γ.1 T) = T := by
  rw [← F.aux_eq_lem_6882 h (aux_lem_7420 k) k, inv_mul_cancel, aux_sym_6091.G.aux_sym_324 F.aux_sym_1247]
theorem aux_eq_lem_10667 (h : T ∈ aux_sym_10858 g r) {γ : aux_sym_5458 (g + r)} (k : AuxNs3229 γ) {γ₀ : aux_sym_5458 g} (e : γ₀.1 = aux_sym_8626 γ.1) :
    aux_sym_358 (aux_sym_47 γ.1 T) = aux_sym_47 γ₀.1 (aux_sym_358 T) := by
  obtain ⟨a, b⟩ := F.aux_sym_3423 h k
  obtain ⟨c, d⟩ := aux_eq_lem_16387 F.aux_sym_1247 γ₀ (τ := aux_sym_358 T) h.2
  refine (F.l1 g).2.1 a.2 c (Matrix.map_injective ofReal_injective ?_)
  change aux_sym_267 (aux_sym_822 (aux_sym_358 _)) = aux_sym_267 _
  rw [← F.aux_eq_lem_12134 a, b, aux_eq_lem_3118 (F.aux_lem_31698 h) k e, F.aux_eq_lem_12134 h, d, complex_eq_lem_739]
theorem continuous_lem_85 : ContinuousOn aux_sym_8744 (aux_sym_10858 g r) := fun T h => by
  have c1 : Continuous (aux_sym_1179 : aux_sym_3628 (g + r) → _) := continuous_matrix fun a b => by
    rcases a with a | a
    · exact continuous_id.matrix_elem a b
    · exact continuous_const
  have c2 : Continuous (aux_sym_7649 : aux_sym_3628 (g + r) → _) := continuous_matrix fun a b => by
    rcases b with b | b
    · exact c1.matrix_elem a b
    · induction b using Fin.addCases with
      | left b => simpa [aux_sym_7649] using (c1.matrix_elem a (Fin.castAdd r b)).star
      | right b => simpa [aux_sym_7649] using continuous_const
  have e : (fun T : aux_sym_3628 (g + r) => (aux_sym_7649 T)⁻¹) = fun T => ((aux_sym_7649 T).det)⁻¹ • (aux_sym_7649 T).adjugate := by
    funext σ; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have aux_sym_10146 : ContinuousAt (fun T : aux_sym_3628 (g + r) => (aux_sym_7649 T)⁻¹) T :=
    e ▸ ((c2.matrix_det.continuousAt).inv₀ (F.aux_sym_3185 g r T h).1).smul c2.matrix_adjugate.continuousAt
  exact ((c2.continuousAt.mul continuousAt_const).mul aux_sym_10146).continuousWithinAt
theorem aux_lem_3344 {R : Type} [Field R] {c : R} {A : AuxNs196 (g + r) R} (h : aux_sym_7290 c A) :
    ∃ (v : aux_sym_2832.aux_sym_8656 g r R) (S : AuxNs4330 r R), aux_sym_2941 (aux_sym_8626 A) ∧ S.IsSymm ∧ A = aux_sym_241 (-c) (aux_sym_8626 A) v S := by
  obtain ⟨a, v, S, h1, h2, h3⟩ := ((F.m1 g r).2.1 R A (-c)).1 ⟨h.1, by rw [neg_neg]; exact aux_sym_3911.2 h.2⟩
  have : aux_sym_8626 A = a := by rw [h3, F.aux_eq_lem_15271]
  exact ⟨v, S, this ▸ h1, h2, this ▸ h3⟩
theorem aux_lem_16282 {R : Type} [Field R] (c c' : R) {a a' : AuxNs196 g R} (v v' : aux_sym_2832.aux_sym_8656 g r R) (S S' : AuxNs4330 r R) (h : aux_sym_2941 a)
    (h' : aux_sym_2941 a') : aux_sym_241 c a v S * aux_sym_241 c' a' v' S' - aux_sym_241 c' a' v' S' * aux_sym_241 c a v S =
      aux_sym_241 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (aux_sym_6869 v v' + (2 * c') • S - (2 * c) • S') :=
  ((F.m1 g r).1 R c c' c a a' v v' S S').2.2.2.2 h h'
theorem aux_mem_lem_2480 {A u : AuxNs196 (g + r) ℚ} (h : auxDef_2505 A) (hu : u ∈ aux_decl_215 g 𝔲) : A * u - u * A ∈ aux_decl_215 g 𝔲 := by
  obtain ⟨c, h⟩ := aux_iff_lem_698.1 h
  obtain ⟨v, S, h1, -, h3⟩ := F.aux_lem_3344 h
  obtain ⟨S', k, rfl⟩ := ((F.m1 g r).2.2.1 𝔲 u).1 hu
  refine ((F.m1 g r).2.2.1 𝔲 _).2 ⟨(2 * c) • S', 𝔲.smul_mem _ k, ?_⟩
  rw [h3, F.aux_lem_16282 _ _ _ _ _ _ h1 aux_lem_26010]
  simp [aux_sym_6869]
theorem aux_le_lem_6824 (h : T ∈ aux_sym_10858 g r) (u : aux_sym_9860 𝔲) : aux_sym_2974 𝔲 T ≤ aux_sym_10014 𝔲 T := fun A hA =>
  aux_lem_25848.2 ⟨fun _ hb => aux_sym_10238 hA hb, (F.aux_lem_23028 h u).2.1 A hA⟩
theorem aux_lem_18207 (h : T ∈ aux_sym_10858 g r) (u : aux_sym_9860 𝔲) : aux_sym_2832.aux_sym_7570 (aux_sym_10014 𝔲 T) T :=
  ⟨h, fun _ hA => (aux_lem_25848.1 hA).2, aux_lem_4604 (F.aux_le_lem_6824 h u) (F.aux_lem_23028 h u).2.2⟩
theorem mem_of_complex_lem_176 (h : T ∈ aux_sym_10858 g r) (u : aux_sym_9860 𝔲) {Y : AuxNs196 (g + r) ℂ} (k : Y ∈ aux_sym_2832.aux_sym_13 (aux_sym_10014 𝔲 T)) :
    Y * aux_sym_8744 T - aux_sym_8744 T * Y ∈ aux_sym_2832.aux_sym_13 (aux_sym_2974 𝔲 T) := aux_lem_9387 (fun _ hA => (aux_lem_25848.1 hA).1) Y k _ (F.aux_lem_23028 h u).2.2
theorem mem_of_complex_lem_134 (h : T ∈ aux_sym_10858 g r) (u : aux_sym_9860 𝔲) {A : AuxNs196 (g + r) ℚ} (hA : auxDef_2505 A)
    (k : aux_sym_3549 ℂ A * aux_sym_8744 T - aux_sym_8744 T * aux_sym_3549 ℂ A ∈ aux_sym_2832.aux_sym_13 (aux_sym_10014 𝔲 T)) : A ∈ aux_sym_10014 𝔲 T := by
  have aux_sym_5555 := F.mem_of_complex_lem_176 h u (aux_lem_4604 (F.aux_le_lem_6824 h u) (F.mem_of_complex_lem_176 h u k))
  have aux_sym_3657 : aux_sym_3549 ℂ A * aux_sym_8744 T - aux_sym_8744 T * aux_sym_3549 ℂ A ∈ aux_sym_2832.aux_sym_13 (aux_sym_2974 𝔲 T) := by
    refine (Submodule.smul_mem_iff _ (show ((4 : ℕ) : ℂ) ≠ 0 by norm_num)).1 ?_
    rw [Nat.cast_smul_eq_nsmul]
    convert neg_mem aux_sym_5555 using 1
    have s := F.aux_lem_21552 h
    generalize aux_sym_8744 T = j at *
    generalize aux_sym_3549 ℂ A = a
    linear_combination (norm := noncomm_ring) a * j * s - 3 * j * a * s + 3 * s * a * j - s * j * a
  have : aux_sym_2974 𝔲 T ≤ aux_sym_212 A (aux_sym_2974 𝔲 T) := sup_le (F.aux_le_lem_7911 h (aux_lem_4229 (F.aux_lem_23028 h u).2.2 aux_sym_3657)) fun x hx =>
    ⟨(le_sup_right : aux_decl_215 g 𝔲 ≤ aux_sym_2974 𝔲 T) hx, (le_sup_right : aux_decl_215 g 𝔲 ≤ aux_sym_2974 𝔲 T) (F.aux_mem_lem_2480 hA hx)⟩
  exact aux_lem_25848.2 ⟨fun b hb => (this hb).2, hA⟩
theorem aux_mem_lem_2343 (h : T ∈ aux_sym_10858 g r) (u : aux_sym_9860 𝔲) {A : AuxNs196 (g + r) ℚ} (hA : auxDef_2505 A) (k : A ∈ (aux_sym_10014 𝔲 T).normalizer) :
    A ∈ aux_sym_10014 𝔲 T := F.mem_of_complex_lem_134 h u hA (aux_lem_9387 (fun _ hA => aux_iff_lem_2036.1 hA) _ (aux_sym_4536 k) _ (F.aux_lem_18207 h u).2.2)
theorem aux_subset_lem_193 (h : T ∈ aux_sym_10858 g r) (u : aux_sym_9860 𝔲) : aux_sym_2832.aux_sym_179 (aux_sym_10014 𝔲 T) T ⊆ aux_sym_2832.aux_sym_179 (aux_sym_2974 𝔲 T) T := by
  refine ((F.aux_sym_5558 g r _ T (F.aux_sym_9307 (F.aux_lem_18207 h u))).2.2.2.1 _ (F.aux_sym_9307 (F.aux_lem_23028 h u))).2.2.2.1.2 ?_
  rw [inf_eq_right.2 (F.aux_le_lem_6824 h u)]
  refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨A, hA, rfl⟩
  have r1 : aux_sym_8744 T * aux_sym_1179 T = I • aux_sym_1179 T := (((F.aux_sym_3185 g r T h).2.1 _).2 rfl).1
  have e : aux_sym_9036 T = (aux_sym_1179 T)ᵀ * J (Fin (g + r)) ℂ := by
    rw [aux_sym_1179, transpose_fromRows, h.1.eq, J, fromCols_mul_fromBlocks]; simp [aux_sym_9036]
  have r2 : aux_sym_9036 T * aux_sym_8744 T = -(I • aux_sym_9036 T) := by
    rw [e, Matrix.mul_assoc, eq_neg_of_add_eq_zero_right (F.aux_lem_31698 h).1, Matrix.mul_neg, ← Matrix.mul_assoc,
      ← transpose_mul, r1, transpose_smul, Matrix.smul_mul]
  let f : AuxNs196 (g + r) ℂ →ₗ[ℂ] aux_sym_3628 (g + r) :=
    ⟨⟨fun Y => aux_sym_9036 T * Y * aux_sym_1179 T, fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul]⟩, fun _ _ => by simp⟩
  have k : aux_sym_9036 T * (aux_sym_3549 ℂ A * aux_sym_8744 T - aux_sym_8744 T * aux_sym_3549 ℂ A) * aux_sym_1179 T ∈ aux_sym_5617 (aux_sym_2974 𝔲 T) T :=
    mem_of_matrix_submodule_lem_21 (U := (aux_sym_2974 𝔲 T).toSubmodule) f (aux_sym_5617 (aux_sym_2974 𝔲 T) T) (fun B hB => Submodule.subset_span ⟨B, hB, rfl⟩) _ (F.mem_of_complex_lem_176 h u (aux_sym_4536 hA))
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc _ (aux_sym_8744 T), r2, ← Matrix.mul_assoc, Matrix.mul_assoc _ (aux_sym_8744 T), r1,
    Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, sub_neg_eq_add, ← add_smul] at k
  exact (Submodule.smul_mem_iff _ (by simp [← two_mul])).1 k
theorem aux_lem_30314 (h : T ∈ aux_sym_10858 g r) {γ : aux_sym_5458 (g + r)} (k : AuxNs3229 γ) : aux_sym_9078.aux_sym_8668 (aux_sym_345 γ.1) (aux_sym_2974 𝔲 T) (aux_sym_2974 𝔲 (aux_sym_47 γ.1 T)) := by
  rw [F.aux_sym_4863]; exact (F.aux_sym_4723 g r _ (F.aux_sym_9366 k)).2.2.1 𝔲 T h
theorem aux_lem_32856 (h : T ∈ aux_sym_10858 g r) {γ : aux_sym_5458 (g + r)} (k : AuxNs3229 γ) : aux_sym_9078.aux_sym_8668 (aux_sym_345 γ.1) (aux_sym_10014 𝔲 T) (aux_sym_10014 𝔲 (aux_sym_47 γ.1 T)) := by
  have c := aux_iff_lem_2104 (F.aux_lem_30314 (𝔲 := 𝔲) h k)
  refine aux_lem_8405 fun A => ?_
  rw [aux_lem_25848, aux_lem_25848]
  refine ⟨fun ⟨a, b⟩ => ⟨fun x hx => ?_, aux_lem_16361 b k⟩, fun ⟨a, b⟩ => ⟨fun x hx => ?_, ?_⟩⟩
  · have := (c _).1 (a (auxDef_13176 ℚ γ⁻¹ x) ((c _).2 (by rwa [aux_eq_lem_9726])))
    rwa [aux_eq_lem_1212, aux_eq_lem_9726] at this
  · rw [c, aux_eq_lem_1212]; exact a _ ((c x).1 hx)
  · have := aux_lem_16361 b (aux_lem_7420 k)
    rwa [aux_eq_lem_3584] at this
theorem aux_lem_3931 (h : T ∈ aux_sym_10858 g r) : ∃ w ∈ aux_sym_2832.aux_decl_364 T, aux_sym_7290 (-1) w ∧ aux_sym_8626 w = 0 := by
  obtain ⟨l, hl⟩ := linear_map_eq_lem_28 ℝ
  refine ⟨_, complex_iff_lem_91.1 (F.aux_lem_32166 h).2.2 (l ∘ₗ imLm.restrictScalars ℚ), ?_, ?_⟩
  · have := (F.aux_lem_31698 h).aux_sym_2765 (l ∘ₗ imLm.restrictScalars ℚ)
    simpa [hl] using this
  · change (aux_sym_8626 (aux_sym_8744 T)).map (l ∘ₗ imLm.restrictScalars ℚ) = (0 : AuxNs196 g ℚ)
    rw [F.aux_eq_lem_12134 h]; ext; simp [aux_sym_267]
end aux_sym_2504

end aux_sym_2832.aux_sym_7288.G
