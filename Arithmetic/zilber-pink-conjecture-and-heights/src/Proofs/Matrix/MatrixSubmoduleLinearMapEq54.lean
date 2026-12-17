import Proofs.Matrix.MatrixSubmoduleLinearMapIff11
import Proofs.Matrix.MatrixTraceSubmoduleMem7
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_5475.aux_sym_8961
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem of_matrix_lem_213 {R R' : Type} [Field R] [Field R'] (f : R →+* R') (a : AuxNs196 g R) (v : aux_sym_8656 g r R)
    (v' : Matrix (Fin r) (aux_sym_6975 g) R) (S c d : AuxNs4330 r R) :
    (aux_sym_7739 a v v' S c d).map f = aux_sym_7739 (a.map f) (v.map f) (v'.map f) (S.map f) (c.map f) (d.map f) := by
  ext i j
  obtain ⟨i, rfl⟩ := (aux_sym_7858 g r).surjective i
  obtain ⟨j, rfl⟩ := (aux_sym_7858 g r).surjective j
  simp only [aux_sym_7739, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp
theorem aux_eq_lem_3985 : aux_sym_2832.toC (1 : AuxNs196 g ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem aux_eq_lem_12556 (v : aux_sym_8656 g r ℚ) (s : AuxNs4330 r ℚ) : aux_sym_2832.toC (aux_sym_175 1 v s) = aux_sym_175 1 (v.map Rat.cast) (s.map Rat.cast) := by
  have h : (vᵀ * J (Fin g) ℚ).map (Rat.cast : ℚ → ℂ) = (v.map (Rat.cast : ℚ → ℂ))ᵀ * J (Fin g) ℂ :=
    eq_of_matrix_lem_722 (Rat.castHom ℂ).toAddMonoidHom vᵀ
  have o : (1 : AuxNs4330 r ℚ).map (Rat.castHom ℂ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
  refine (of_matrix_lem_213 (Rat.castHom ℂ) _ _ _ _ _ _).trans ?_
  rw [aux_sym_175, o, ← h, ← eq_of_matrix_lem_2, Matrix.mul_one, Matrix.mul_one]
  congr 1
  · exact aux_eq_lem_3985
  · ext i j; simp
  · ext i j; simp
theorem complex_eq_lem_409 {G : ℕ} (γ : aux_sym_5458 G) : aux_sym_2832.toC (aux_sym_345 γ.1) = aux_sym_2041 ℂ γ := by ext i j; simp [aux_sym_2832.toC, aux_sym_345, aux_sym_2041]

structure aux_sym_2504 (α α' : AuxNs196 (g + r) ℚ) : Prop where
  aux_sym_9366 : aux_decl_405 α
  mul : α * α' = 1
  conj : ∀ t a x (S : AuxNs4330 r ℂ), aux_sym_2941 a → S.IsSymm → ∃ x' S', S'.IsSymm ∧
    aux_sym_2832.toC α * aux_sym_241 t a x S * aux_sym_2832.toC α' = aux_sym_241 t a x' S'
theorem aux_sym_53 (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) (v : aux_sym_8656 g r ℚ) {s : AuxNs4330 r ℚ} (hs : s.IsSymm) : aux_sym_2504 (aux_sym_175 1 v s) (aux_sym_175 1 (-v) (-s)) := by
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := (aux_sym_1112 g r).1 ℚ
  have h : aux_sym_175 1 v s * aux_sym_175 1 (-v) (-s) = 1 := by
    rw [(aux_sym_3657 1 (one_mem _) v s).2.1, ← aux_eq_lem_14275, Matrix.one_mul, Matrix.one_mul, map_neg, aux_eq_lem_14275, aux_eq_zero_lem_964,
      add_neg_cancel, add_neg_cancel, neg_zero, smul_zero, add_zero, aux_sym_5555]
  refine ⟨(aux_sym_5336 _).2 ⟨1, one_mem _, v, s, hs, rfl⟩, h, fun t a x S ha hS => ⟨_, _, ?_, by
    rw [aux_eq_lem_12556 v s, ((((aux_sym_1112 g r).1 ℂ).2.2 1 (one_mem _) _ _).2.2 t a x S ha), ← aux_eq_lem_12556, Matrix.mul_assoc, ← aux_sym_1751,
      h, aux_eq_lem_3985, Matrix.mul_one, inv_one, Matrix.mul_one, Matrix.one_mul a]⟩⟩
  exact ((hS.add (aux_lem_19593 m1 _ _)).sub ((aux_lem_19593 m1 _ _).smul _)).add ((hs.map _).smul _)
theorem aux_sym_7637 (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) (v : aux_sym_8656 g r ℚ) {s : AuxNs4330 r ℚ} (hs : s.IsSymm) :
    ∃ α', aux_sym_2504 (aux_sym_175 1 v s) α' ∧ aux_sym_2504 α' (aux_sym_175 1 v s) :=
  ⟨_, aux_sym_53 m1 aux_sym_1112 v hs, by simpa only [neg_neg] using aux_sym_53 m1 aux_sym_1112 (-v) hs.neg⟩
theorem aux_sym_2504.aux_decl_219 {α α' : AuxNs196 (g + r) ℚ} (h : aux_sym_2504 α α') : aux_sym_2832.toC α * aux_sym_2832.toC α' = 1 := by rw [← aux_sym_1751, h.mul, aux_eq_lem_3985]
def aux_sym_4629 {K : Type} [Field K] (a a' : AuxNs196 g K) : AuxNs196 g K →ₗ[K] AuxNs196 g K :=
  LinearMap.mulRight K a' ∘ₗ LinearMap.mulLeft K a
theorem aux_eq_lem_3197 {K : Type} [Field K] (a a' y : AuxNs196 g K) : aux_sym_4629 a a' y = a * y * a' := rfl
theorem aux_lem_9933 {K : Type} [Field K] {a a' : AuxNs196 g K} (h : a' * a = 1) (y z : AuxNs196 g K) :
    aux_sym_4629 a a' (y * z) = aux_sym_4629 a a' y * aux_sym_4629 a a' z := by
  simp only [aux_eq_lem_3197, Matrix.mul_assoc, ← Matrix.mul_assoc a' a, h, Matrix.one_mul]
theorem aux_eq_lem_9440 {K : Type} [Field K] {a a' : AuxNs196 g K} (h : a * a' = 1) (y : AuxNs196 g K) : aux_sym_4629 a a' (aux_sym_4629 a' a y) = y := by
  simp only [aux_eq_lem_3197, Matrix.mul_assoc, ← Matrix.mul_assoc a a', h, Matrix.one_mul, Matrix.mul_one]
theorem aux_eq_lem_11232 (a a' y : AuxNs196 g ℚ) : aux_sym_2832.toC (aux_sym_4629 a a' y) = aux_sym_4629 (aux_sym_2832.toC a) (aux_sym_2832.toC a') (aux_sym_2832.toC y) := by
  rw [aux_eq_lem_3197, aux_eq_lem_3197, aux_sym_1751, aux_sym_1751]

theorem mem_of_submodule_subgroup_lem (m1 : auxDef_11792) {Γ : Subgroup (aux_sym_5458 (g + r))} {A : AuxNs196 (g + r) ℚ} (h : aux_decl_547 Γ A) (V : Submodule ℂ (AuxNs196 (g + r) ℂ))
    {t : ℂ} {a : AuxNs196 g ℂ} {v : aux_sym_8656 g r ℂ} {S : AuxNs4330 r ℂ} (ha : aux_sym_2941 a) (hS : S.IsSymm)
    (hV : ∀ γ ∈ Γ, auxDef_13176 ℂ γ (aux_sym_241 t a v S) - aux_sym_241 t a v S ∈ V) : aux_sym_2832.toC A * aux_sym_241 t a v S - aux_sym_241 t a v S * aux_sym_2832.toC A ∈ V := by
  obtain ⟨n, c, γ, hγ, h⟩ := h
  have h1 := mem_of_matrix_submodule_lem_19 (LinearMap.eqLocus (LinearMap.mulLeft ℂ (aux_sym_2832.toC A) - LinearMap.mulRight ℂ (aux_sym_2832.toC A))
    (∑ i, (c i : ℂ) • (aux_sym_4629 (aux_sym_2041 ℂ (γ i)) (aux_sym_2041 ℂ (γ i)⁻¹) - LinearMap.id))) (aux_sym_241 t a v S) fun l => by
      have h2 := ((m1 g r).2.1 ℚ _ (l t)).2 ⟨_, _, _, aux_lem_22712 l.toAddMonoidHom ha, hS.map _,
        aux_eq_lem_12282 l.toAddMonoidHom t a v S⟩
      have h3 := congrArg (Algebra.linearMap ℚ ℂ).mapMatrix (h _ ⟨h2.1, _, h2.2⟩)
      have e : ∀ x : AuxNs196 (g + r) ℚ, (Algebra.linearMap ℚ ℂ).mapMatrix x = aux_sym_2832.toC x := fun _ => rfl
      rw [map_sum] at h3
      simp only [map_smul] at h3
      simp only [e, aux_sym_10480, aux_sym_1751, complex_eq_lem_409, ← Rat.cast_smul_eq_qsmul ℂ] at h3
      rw [LinearMap.mem_eqLocus, LinearMap.sum_apply]
      exact h3
  rw [LinearMap.mem_eqLocus, LinearMap.sum_apply] at h1
  exact (congrArg (· ∈ V) h1).mpr (V.sum_mem fun i _ => V.smul_mem _ (hV _ (hγ i)))

theorem aux_lem_29753 : auxDef_3709 := by
  intro m1 aux_sym_1112 aux_sym_3185 aux_sym_4723 aux_sym_6802 g r B Γ 𝔩 𝔫 H M hH h_step_39246 hUp T hT A hA
  obtain ⟨v₀, s₀, B₁, L, hs, aux_sym_9805, hC⟩ := M.shape
  obtain ⟨α', F, F'⟩ := aux_sym_7637 m1 aux_sym_1112 v₀ hs
  generalize aux_sym_175 1 v₀ s₀ = α at *
  have aux_sym_9197 : ∀ X, X ∈ mk false 𝔫 B₁ L ↔ aux_sym_4629 α α' X ∈ 𝔩 := fun X => by
    rw [hC X, Matrix.inv_eq_right_inv F.mul]; rfl
  have aux_sym_2752 : aux_sym_8668 α' 𝔩 (mk false 𝔫 B₁ L) := fun X => by
    rw [aux_sym_9197, Matrix.inv_eq_right_inv F'.mul, ← aux_eq_lem_3197, aux_eq_lem_9440 F.mul]
  have hm : T ∈ aux_sym_10858 g r := (M.aux_sym_9307 T hT).1.1
  obtain ⟨d1, -, -, k⟩ := aux_sym_3185 g r T hm
  obtain ⟨aux_sym_5336, aux_sym_5555, -⟩ := k α' F'.aux_sym_9366
  obtain ⟨x, hx, e⟩ := aux_sym_6802 g r 𝔫 B₁ L (complexDef_601 α' T) (H.comap (aux_sym_4629 (aux_sym_2832.toC α) (aux_sym_2832.toC α'))) aux_sym_9805
    ((((aux_sym_4723 g r α' F'.aux_sym_9366).2.2.2 _ _ aux_sym_2752).2.2 T hm).1 (M.aux_sym_9307 T hT).1) M.aux_sym_3853
    (fun a ha b hb => by
      rw [Submodule.mem_comap, map_sub, aux_lem_9933 F'.aux_decl_219, aux_lem_9933 F'.aux_decl_219]
      exact hH _ ha _ hb)
    (fun y hy => by
      obtain ⟨a, v, S, h1, h2, h3, h4⟩ := hUp _ hy
      obtain ⟨v', S', h5, aux_sym_10106⟩ := F'.conj 0 a v S h1 h2
      exact ⟨a, v', S', h1, h5, by rw [← aux_sym_10106, ← h3, ← aux_eq_lem_3197, aux_eq_lem_9440 F'.aux_decl_219], h4⟩)
    (fun X hX V t a v S ha hS h1 h2 => by
      obtain ⟨v', S', h5, aux_sym_10106⟩ := F.conj t a v S ha hS
      have h7 : ∀ x ∈ H, aux_sym_4629 (aux_sym_2832.toC α') (aux_sym_2832.toC α) x ∈ H.comap (aux_sym_4629 (aux_sym_2832.toC α) (aux_sym_2832.toC α')) := fun x hx => by
        rwa [Submodule.mem_comap, aux_eq_lem_9440 F.aux_decl_219]
      have h_step_21241 := mem_of_submodule_subgroup_lem m1 (M.span _ ((aux_sym_9197 X).1 hX)) (V.comap (aux_sym_4629 (aux_sym_2832.toC α') (aux_sym_2832.toC α))) (t := t) (v := v') ha h5
        fun γ hγ => h_step_39246 γ hγ _ _ (fun x hx z hz => by
          rw [Submodule.mem_comap, map_sub, aux_lem_9933 F.aux_decl_219, aux_lem_9933 F.aux_decl_219]
          exact h1 _ (h7 x hx) _ hz) fun x hx => by
          rw [Submodule.mem_comap, map_sub, aux_lem_9933 F.aux_decl_219, aux_lem_9933 F.aux_decl_219, ← aux_sym_10106, ← aux_eq_lem_3197, aux_eq_lem_9440 F'.aux_decl_219]
          exact h2 _ (h7 x hx)
      rwa [Submodule.mem_comap, map_sub, aux_lem_9933 F.aux_decl_219, aux_lem_9933 F.aux_decl_219, ← aux_sym_10106, ← aux_eq_lem_3197, aux_eq_lem_11232, aux_eq_lem_9440 F'.aux_decl_219,
        aux_eq_lem_9440 F'.aux_decl_219] at h_step_21241)
    (aux_sym_4629 α' α A) ((aux_sym_9197 _).2 (by rwa [aux_eq_lem_9440 F.mul]))
  refine ⟨_, hx, ?_⟩
  rw [← sub_eq_zero, ← aux_lem_20678, aux_lem_29810 (aux_sym_3185 g r _ aux_sym_5336).1, aux_sym_5555, Matrix.inv_eq_right_inv F'.aux_decl_219, ← aux_eq_lem_3197 (aux_sym_2832.toC α'),
    aux_eq_lem_11232] at e
  have h1 := congrArg (aux_sym_4629 (aux_sym_2832.toC α) (aux_sym_2832.toC α')) e
  have o : aux_sym_4629 (aux_sym_2832.toC α) (aux_sym_2832.toC α') 1 = 1 := by rw [aux_eq_lem_3197, Matrix.mul_one, F.aux_decl_219]
  rw [aux_lem_9933 F'.aux_decl_219, aux_lem_9933 F'.aux_decl_219, map_sub, map_sub, map_add, map_smul, o, aux_eq_lem_9440 F.aux_decl_219, aux_eq_lem_9440 F.aux_decl_219,
    map_zero] at h1
  rwa [← sub_eq_zero, ← aux_lem_20678, aux_lem_29810 d1]

theorem aux_eq_lem_11055 (m1 : auxDef_11792) (aux_sym_3185 : auxDef_11251) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) :
    ∃ v S, S.IsSymm ∧ aux_sym_8744 T = aux_sym_241 I (aux_sym_267 (aux_sym_822 (aux_sym_358 T))) v S := by
  refine ⟨_, _, IsSymm.sub (IsSymm.smul ?_ _) (((aux_lem_19593 m1 _ _).map _).smul _), (aux_sym_3185 g r T hT).2.2.1⟩
  refine (hT.1.submatrix _).add (IsSymm.smul ?_ _)
  rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose, add_comm]

theorem aux_lem_11949 : auxDef_6077 := by
  intro aux_sym_1247 _ _ m1 aux_sym_1112 aux_sym_3185 _ _ g r B Γ 𝔩 𝔫 M T hT h_step_24355 hB
  obtain ⟨v₀, s₀, B₁, L, hs, aux_sym_9805, hC⟩ := M.shape
  obtain ⟨α', F, F'⟩ := aux_sym_7637 m1 aux_sym_1112 v₀ hs
  generalize aux_sym_175 1 v₀ s₀ = α at *
  have aux_sym_9197 : ∀ X, X ∈ mk false 𝔫 B₁ L ↔ aux_sym_4629 α α' X ∈ 𝔩 := fun X => by
    rw [hC X, Matrix.inv_eq_right_inv F.mul]; rfl
  have hm : ∀ T ∈ B, T ∈ aux_sym_10858 g r := fun T hT => (M.aux_sym_9307 T hT).1.1
  have hG : ∀ T ∈ B, ∃ v S, aux_sym_4629 (aux_sym_2832.toC α) (aux_sym_2832.toC α') (aux_sym_241 I (aux_sym_267 (aux_sym_822 (aux_sym_358 T))) v S) = aux_sym_8744 T := fun T hT => by
    obtain ⟨v, S, h1, h2⟩ := aux_eq_lem_11055 m1 aux_sym_3185 (hm T hT)
    obtain ⟨v', S', -, h3⟩ := F'.conj I _ v S (aux_lem_26333 (τ := aux_sym_358 T) (hm T hT).2.1) h1
    exact ⟨v', S', by rw [← h3, ← aux_eq_lem_3197, aux_eq_lem_9440 F.aux_decl_219, h2]⟩
  have down : ∀ (𝔨 : Lie (g + r)) a v S, aux_sym_4629 (aux_sym_2832.toC α) (aux_sym_2832.toC α') (aux_sym_241 0 a v S) ∈ aux_sym_2832.aux_sym_13 𝔨 → ∀ l : ℂ →ₗ[ℚ] ℚ,
      aux_sym_4629 α α' (aux_sym_241 0 (a.map l) (v.map l) (S.map l)) ∈ 𝔨 := fun 𝔨 a v S h l => by
    have h1 := aux_lem_7480 h l
    have h2 : (aux_sym_241 0 a v S).map l = aux_sym_241 (l 0) (a.map l) (v.map l) (S.map l) := aux_eq_lem_12282 l.toAddMonoidHom 0 a v S
    rwa [aux_eq_lem_3197, aux_sym_2832.toC, aux_sym_2832.toC, eq_of_matrix_linear_map_lem_19, eq_of_matrix_linear_map_lem_17, h2, map_zero] at h1
  have h_step_42392 : ∀ A ∈ 𝔩, aux_sym_2832.toC A * aux_sym_8744 T - aux_sym_8744 T * aux_sym_2832.toC A ∈ aux_sym_2832.aux_sym_13 h_step_24355 := fun A hA => by
    obtain ⟨v, S, h1, h2⟩ := aux_eq_lem_11055 m1 aux_sym_3185 (hm T hT)
    rw [h2]
    refine mem_of_submodule_subgroup_lem m1 (M.span A hA) _ (aux_lem_26333 (τ := aux_sym_358 T) (hm T hT).2.1) h1 fun γ hγ => ?_
    have h3 := (hB ((M.aux_sym_940 γ hγ).2.1 T hT)).2
    rwa [(aux_sym_1247 _).1, ((aux_sym_3185 g r T (hm T hT)).2.2.2 _ ((aux_sym_1112 g r).2.2.1 γ (M.aux_sym_940 γ hγ).1).1).2.1, complex_eq_lem_409, aux_eq_lem_2959,
      h2] at h3
  obtain ⟨l, hl⟩ := linear_map_eq_lem_3
  obtain ⟨v₁, S₁, aux_sym_4939⟩ := hG T hT
  have aux_sym_5952 : aux_sym_2941 (aux_sym_267 (aux_sym_822 (aux_sym_358 T))) := aux_lem_26333 (τ := aux_sym_358 T) (hm T hT).2.1
  have key : ∀ v ∈ B₁, ∀ S ∈ L, ∃ S', (v = 0 → S' = (2 : ℚ) • S) ∧ S' ∈ L ∧ aux_sym_4629 α α' (aux_sym_241 0 0 v S') ∈ h_step_24355 := by
    intro v aux_sym_6589 S hS
    have hA := (aux_sym_9197 _).1 ((aux_iff_lem_40 m1 aux_sym_9805 _).2 ⟨0, 𝔫.zero_mem, v, aux_sym_6589, S, hS, rfl⟩)
    have h1 := h_step_42392 _ hA
    have h2 := (aux_sym_2832.aux_sym_13 𝔩).neg_mem ((M.aux_sym_9307 T hT).1.2.2 _ hA)
    rw [neg_sub] at h2
    rw [← aux_sym_4939, aux_eq_lem_11232, ← aux_lem_9933 F'.aux_decl_219, ← aux_lem_9933 F'.aux_decl_219, ← map_sub, aux_eq_lem_4327, aux_eq_zero_lem_203, aux_lem_16282 m1 aux_lem_26010 aux_sym_5952,
      Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero, sub_self] at h1 h2
    have h3 := down _ _ _ _ h1 (l ∘ₗ imLm.restrictScalars ℚ)
    have h4 := down _ _ _ _ h2 (l ∘ₗ imLm.restrictScalars ℚ)
    have e : (0 - aux_sym_267 (aux_sym_822 (aux_sym_358 T)) * v.map (Rat.cast : ℚ → ℂ) + I • v.map (Rat.cast : ℚ → ℂ) - (0 : ℂ) • v₁).map
        (l ∘ₗ imLm.restrictScalars ℚ) = v := by
      rw [← eq_of_matrix_lem_287, ← aux_lem_7235]
      ext i j
      simp [aux_sym_267, hl]
    rw [e, Matrix.map_zero _ (map_zero _)] at h3 h4
    obtain ⟨_, -, _, -, S', hS', h5⟩ := (aux_iff_lem_40 m1 aux_sym_9805 _).1 ((aux_sym_9197 _).2 h4)
    refine ⟨_, fun h0 => ?_, (aux_lem_4175 m1 h5).2.2 ▸ hS', h3⟩
    rw [h0, matrix_complex_eq_zero_lem_12, aux_eq_zero_lem_2029]
    ext i j
    simpa using hl (2 * S i j)
  have hL : ∀ S ∈ L, aux_sym_4629 α α' (aux_sym_241 0 0 0 S) ∈ h_step_24355 := fun S hS => by
    obtain ⟨S', h1, -, h2⟩ := key 0 B₁.zero_mem _ (L.smul_mem (2 : ℚ)⁻¹ hS)
    rwa [h1 rfl, smul_inv_smul₀ two_ne_zero] at h2
  have hV : ∀ v ∈ B₁, ∀ S ∈ L, aux_sym_4629 α α' (aux_sym_241 0 0 v S) ∈ h_step_24355 := fun v aux_sym_6589 S hS => by
    obtain ⟨S', -, h1, h2⟩ := key v aux_sym_6589 S hS
    have h3 := h_step_24355.add_mem h2 (hL _ (L.sub_mem hS h1))
    rwa [← map_add, aux_sym_7463 m1, add_zero, add_zero, add_zero, add_sub_cancel] at h3
  let 𝔪 : Lie g :=
    { matrixSubmoduleDef_12 g ℚ ⊓ h_step_24355.toSubmodule.comap (aux_sym_4629 α α' ∘ₗ linearMapDef_123 m1 ℚ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _) with
      lie_mem' := fun {x y} hx hy => by
        have h1 : aux_sym_4629 α α' (aux_sym_241 0 x 0 0) * aux_sym_4629 α α' (aux_sym_241 0 y 0 0) - aux_sym_4629 α α' (aux_sym_241 0 y 0 0) * aux_sym_4629 α α' (aux_sym_241 0 x 0 0) ∈ h_step_24355 :=
          h_step_24355.lie_mem hx.2 hy.2
        have h2 : xᵀ * J (Fin g) ℚ + J (Fin g) ℚ * x = 0 := hx.1
        have h3 : yᵀ * J (Fin g) ℚ + J (Fin g) ℚ * y = 0 := hy.1
        rw [← aux_lem_9933 F'.mul, ← aux_lem_9933 F'.mul, ← map_sub, aux_lem_15513 m1 hx.1 hy.1, Matrix.mul_zero, Matrix.mul_zero,
          sub_self, aux_eq_zero_lem_1303] at h1
        refine ⟨?_, h1⟩
        change (x * y - y * x)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (x * y - y * x) = 0
        rw [transpose_sub, transpose_mul, transpose_mul]
        linear_combination (norm := noncomm_ring) yᵀ * h2 - xᵀ * h3 + h2 * y - h3 * x }
  have hn : 𝔫 ≤ 𝔪 := M.least 𝔪 fun T₁ h₁ T₂ h₂ => mem_of_matrix_submodule_lem_19 _ _ fun l' => by
    refine of_matrix_submodule_lem_13 (U := 𝔪.toSubmodule) ?_
    obtain ⟨w₁, R₁, e₁⟩ := hG T₁ h₁
    obtain ⟨w₂, R₂, e₂⟩ := hG T₂ h₂
    have h1 := (aux_sym_2832.aux_sym_13 h_step_24355).sub_mem (hB h₂).2 (hB h₁).2
    have h2 := ((M.aux_sym_9307 T₁ h₁).2.1 h₂).2
    rw [sub_sub_sub_cancel_right] at h1
    rw [← e₁, ← e₂, ← map_sub, aux_lem_32800 m1, sub_self, ← eq_of_matrix_lem_208] at h1 h2
    have h3 := down _ _ _ _ h1 (l' ∘ₗ reLm.restrictScalars ℚ)
    obtain ⟨a, ha, v, aux_sym_6589, S, hS, h5⟩ := (aux_iff_lem_40 m1 aux_sym_9805 _).1 ((aux_sym_9197 _).2 (down _ _ _ _ h2 (l' ∘ₗ reLm.restrictScalars ℚ)))
    have aux_sym_10106 : (aux_sym_822 (aux_sym_358 T₂) - aux_sym_822 (aux_sym_358 T₁)).map l' = a := (aux_lem_4175 m1 h5).1
    rw [h5] at h3
    have h7 := h_step_24355.sub_mem h3 (hV v aux_sym_6589 S hS)
    rw [← map_sub, aux_lem_32800 m1, sub_self, sub_self, sub_self, sub_zero] at h7
    rw [aux_sym_10106]
    exact ⟨aux_sym_9805.1 a ha, h7⟩
  intro A hA
  obtain ⟨a, ha, v, aux_sym_6589, S, hS, e⟩ := (aux_iff_lem_40 m1 aux_sym_9805 _).1 ((aux_sym_9197 (aux_sym_4629 α' α A)).2 (by rwa [aux_eq_lem_9440 F.mul]))
  have h1 : aux_sym_4629 α α' (aux_sym_241 0 a 0 0) ∈ h_step_24355 := (hn ha).2
  have h2 := h_step_24355.add_mem h1 (hV v aux_sym_6589 S hS)
  rwa [← map_add, aux_sym_7463 m1, add_zero, add_zero, zero_add, zero_add, ← e, aux_eq_lem_9440 F.mul] at h2

theorem aux_lem_11789 : auxDef_8386 := by
  intro aux_sym_1247 aux_sym_5791 aux_sym_6849 c2 aux_sym_1112 aux_sym_9946 g r B Γ 𝔩 𝔫 M ⟨T, hT⟩ γ hγ h4
  obtain ⟨p1, p2, aux_sym_838⟩ := M.aux_sym_940 γ hγ
  obtain ⟨aux_sym_1323, γ₀, -, -, aux_sym_1492, -⟩ := (aux_sym_1112 g r).2.2.1 γ p1
  obtain ⟨⟨hm, -⟩, -, ht, hw⟩ := M.aux_sym_9307 T hT
  obtain ⟨aux_sym_5336, -, aux_sym_5555⟩ := (aux_sym_1112 g r).1 ℚ
  obtain ⟨γ', h1, b, c, h2, h3⟩ := (aux_sym_5336 _).1 aux_sym_1323
  have h5 : γ' = aux_sym_345 γ₀.1 := by rw [← (aux_sym_5555 γ' h1 b c).1, ← h3, aux_sym_1492]; rfl
  subst h5
  have aux_sym_10106 : aux_sym_358 (aux_sym_47 γ.1 T) = complexDef_601 (aux_sym_345 γ₀.1) (aux_sym_358 T) := by
    obtain ⟨a1, a2, -⟩ := (aux_sym_9946 g r).1 T hm
    conv_lhs => rw [(aux_sym_1247 _).1, h3, ← a1, ((aux_sym_9946 g r).2.1 _ ht.1.1 _ _ a2).2.2.2.2 _ h1 b c h2]
    ext i j
    simp [aux_sym_358, aux_sym_283]
  rw [← aux_sym_1492] at aux_sym_838 h4
  have h7 : aux_sym_47 γ₀.1 '' aux_sym_9078.aux_sym_179 𝔫 (aux_sym_358 T) = aux_sym_9078.aux_sym_179 𝔫 (aux_sym_358 T) := by
    rw [funext ((aux_sym_1247 g).1 γ₀.1), (((aux_sym_6849 g _ h1).2.2 _ _ aux_sym_838).2.2 _ ht.1.1).2.2.2.1, ← aux_sym_10106]
    exact ((aux_sym_5791 g 𝔫 _ ht.1).2.1 _ (hw _ (p2 T hT))).2.1
  have h_step_21241 : aux_sym_8626 (aux_sym_2041 ℂ γ) = aux_sym_2041 ℂ γ₀ := by rw [aux_sym_2041, aux_sym_2041, aux_sym_1492]; rfl
  rw [h_step_21241]
  refine ⟨fun z hz => by rw [← complex_eq_lem_409, ← aux_sym_1751, ← aux_sym_1751, (c2 g 𝔫 _ γ₀ ht h7).2 h4 z hz], fun a ha => ?_⟩
  rw [aux_eq_lem_2959]
  refine aux_lem_4604 ((aux_sym_2832.aux_sym_13 𝔫).comap (aux_sym_4629 (aux_sym_2041 ℂ γ₀) (aux_sym_2041 ℂ γ₀⁻¹))) (fun A hA => ?_) ha
  have h_step_256 := (aux_sym_838 A).1 hA
  rw [show (aux_sym_345 γ₀.1)⁻¹ = aux_sym_345 γ₀⁻¹.1 from aux_eq_lem_2959 ℚ γ₀] at h_step_256
  rw [Submodule.mem_comap, ← complex_eq_lem_409, ← complex_eq_lem_409, ← aux_eq_lem_11232]
  exact aux_mem_lem_975 h_step_256

end aux_sym_2832.aux_sym_5475.aux_sym_8961
