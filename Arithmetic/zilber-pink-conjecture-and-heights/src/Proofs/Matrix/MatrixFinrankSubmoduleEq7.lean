import Proofs.Matrix.MatrixTraceSubmoduleLe8
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_6390
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r r' : ℕ}

section
variable {k m n K : Type} [Field K] [CharZero K]
theorem eq_of_linear_map_lem_23 (l : K →ₗ[ℚ] ℚ) (q : ℚ) (x : K) : l (q * x) = q * l x := by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem aux_sym_10091 [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n K} :
    Y ∈ aux_sym_9204 K U ↔ ∀ l : K →ₗ[ℚ] ℚ, Y.map l ∈ U := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      exact fun l => Set.mem_of_eq_of_mem (Matrix.ext fun i j => (congrArg l (mul_one _).symm).trans
        ((eq_of_linear_map_lem_23 l (A i j) 1).trans (mul_comm _ _))) (U.smul_mem (l 1) hA)
    | zero => exact fun l => Matrix.map_zero l (map_zero l) ▸ U.zero_mem
    | add x y _ _ hx hy => exact fun l => Matrix.map_add l (map_add l) x y ▸ U.add_mem (hx l) (hy l)
    | smul c x _ hx => exact fun l => hx (l ∘ₗ LinearMap.mulLeft ℚ c)
  · let b := Module.Basis.ofVectorSpace ℚ K
    refine Set.mem_of_eq_of_mem (Matrix.ext fun i j => ?_) ((aux_sym_9204 K U).sum_mem
      (t := Finset.univ.biUnion fun p : m × n => (b.repr (Y p.1 p.2)).support)
      fun k _ => Submodule.smul_mem _ (b k) (Submodule.subset_span ⟨_, h (b.coord k), rfl⟩))
    conv_lhs => rw [← b.linearCombination_repr (Y i j), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset (b.repr (Y i j)) (Finset.subset_biUnion_of_mem
        (fun p : m × n => (b.repr (Y p.1 p.2)).support) (Finset.mem_univ (i, j))) (fun k a => a • b k)
        fun _ _ => zero_smul _ _]
    simp only [Matrix.sum_apply, Matrix.smul_apply, map_apply, Module.Basis.coord_apply, Rat.smul_def, smul_eq_mul,
      mul_comm]
theorem aux_eq_lem_16515 [Fintype m] (l : K →ₗ[ℚ] ℚ) (A : Matrix m k ℚ) (y : Matrix m n K) :
    ((A.map (Rat.cast : ℚ → K))ᵀ * y).map l = Aᵀ * y.map l := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum, transpose_apply, eq_of_linear_map_lem_23]
theorem aux_eq_lem_8276 [Fintype m] (l : K →ₗ[ℚ] ℚ) (y : Matrix k m K) (A : Matrix m n ℚ) :
    (y * A.map (Rat.cast : ℚ → K)).map l = y.map l * A := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum, mul_comm (y _ _), eq_of_linear_map_lem_23, mul_comm (l _)]
theorem eq_of_matrix_lem_310 (D : Matrix m n ℚ) : aux_sym_267 (aux_sym_4062 D) = D.map (Rat.cast : ℚ → ℂ) := Matrix.ext fun _ _ => ofReal_ratCast _
theorem aux_lem_7235 [Fintype m] (A : Matrix k m ℝ) (B : Matrix m n ℝ) : aux_sym_267 (A * B) = aux_sym_267 A * aux_sym_267 B :=
  Matrix.map_mul (f := ofRealHom)
theorem aux_eq_lem_15563 [Fintype m] (A : Matrix k m ℚ) (B : Matrix m n ℚ) : aux_sym_4062 (A * B) = aux_sym_4062 A * aux_sym_4062 B :=
  Matrix.map_mul (f := Rat.castHom ℝ)
end
theorem aux_eq_lem_12282 (l : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (a : AuxNs196 g ℂ) (v : aux_sym_8656 g r ℂ) (S : AuxNs4330 r ℂ) :
    (aux_sym_241 c a v S).map l = aux_sym_241 (l c) (a.map l) (v.map l) (S.map l) := by
  have h1 : (vᵀ * J (Fin g) ℂ).map l = (v.map l)ᵀ * J (Fin g) ℚ := by
    rw [← aux_eq_lem_13354 ℂ, ← eq_of_matrix_lem_758, aux_eq_lem_8276, aux_eq_lem_13354]
    rfl
  ext i j
  obtain ⟨x, rfl⟩ := (aux_sym_7858 g r).surjective i
  obtain ⟨y, rfl⟩ := (aux_sym_7858 g r).surjective j
  rw [map_apply, aux_sym_241, aux_sym_241, aux_eq_lem_305, aux_eq_lem_305, ← h1]
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp [one_apply, apply_ite l]
section
variable {R : Type} [Field R] (D : Matrix (Fin r) (Fin r') R)
def aux_decl_314 : AuxNs4330 r R →ₗ[R] AuxNs4330 r' R := mulRightLinearMap _ R D ∘ₗ mulLeftLinearMap _ R Dᵀ
theorem aux_lem_4726 {S : AuxNs4330 r R} (h : S.IsSymm) : (Dᵀ * S * D).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, h.eq, Matrix.mul_assoc]
theorem aux_eq_lem_4265 (x y : aux_sym_8656 g r R) : aux_sym_6869 (x * D) (y * D) = Dᵀ * aux_sym_6869 x y * D := by
  simp only [aux_sym_6869, transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
def aux_decl_26 (m1 : auxDef_11792) : (R × AuxNs196 g R × aux_sym_8656 g r R × AuxNs4330 r R) →ₗ[R] AuxNs196 (g + r') R :=
  linearMapDef_123 R m1 ∘ₗ LinearMap.id.prodMap (LinearMap.id.prodMap ((mulRightLinearMap _ R D).prodMap (aux_decl_314 D)))
theorem aux_eq_lem_15351 (m1 : auxDef_11792) (x y : R × AuxNs196 g R × aux_sym_8656 g r R × AuxNs4330 r R) (h : aux_sym_2941 x.2.1) (h' : aux_sym_2941 y.2.1) :
    ∃ z, linearMapDef_123 R m1 z = ⁅linearMapDef_123 R m1 x, linearMapDef_123 R m1 y⁆ ∧ aux_decl_26 D m1 z = ⁅aux_decl_26 D m1 x, aux_decl_26 D m1 y⁆ := by
  obtain ⟨c, a, v, S⟩ := x
  obtain ⟨c', a', v', S'⟩ := y
  have e : ∀ (c : R) (a : AuxNs196 g R) v S, aux_decl_26 D m1 (c, a, v, S) = aux_sym_241 c a (v * D) (Dᵀ * S * D) := fun _ _ _ _ => rfl
  refine ⟨(_, _, _, _), (aux_lem_16282 c c' v v' S S' m1 h h').symm, ?_⟩
  rw [e, e, e, aux_lem_16282 _ _ _ _ _ _ m1 h h']
  simp only [aux_eq_lem_4265, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc]
end
theorem aux_eq_lem_2231 (τ : aux_sym_3628 g) (v : aux_sym_8656 g r ℝ) (s : aux_sym_3628 r) : aux_sym_5578 (aux_sym_283 τ v s) = aux_sym_9036 τ * aux_sym_267 v := by
  ext i j
  simp only [aux_sym_5578, aux_sym_283, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂]
theorem aux_lem_31147 (τ : aux_sym_3628 g) (v : aux_sym_8656 g r ℝ) (s : aux_sym_3628 r) : (aux_sym_283 τ v s).submatrix (Fin.natAdd g) (Fin.natAdd g) =
    s - (2 : ℂ)⁻¹ • ((aux_sym_267 v.toRows₂)ᵀ * (aux_sym_9036 τ * aux_sym_267 v) + (aux_sym_9036 τ * aux_sym_267 v)ᵀ * aux_sym_267 v.toRows₂) := by
  ext i j
  simp only [aux_sym_283, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₂]

variable (D : Matrix (Fin r) (Fin r') ℚ) (m1 : auxDef_11792) {𝔩 𝔪 : Lie (g + r)} {T : aux_sym_3628 (g + r)}
theorem aux_mem_lem_2636 {c a v S} (h : aux_sym_241 c a v S ∈ 𝔩) : aux_sym_241 c a (v * D) (Dᵀ * S * D) ∈ aux_sym_68 D 𝔩 :=
  LieSubalgebra.subset_lieSpan ⟨c, a, v, S, h, rfl⟩
theorem aux_lem_18244 (l : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (a : AuxNs196 g ℂ) (v : aux_sym_8656 g r ℂ) (S : AuxNs4330 r ℂ) :
    (aux_sym_241 c a (v * aux_sym_267 (aux_sym_4062 D)) ((aux_sym_267 (aux_sym_4062 D))ᵀ * S * aux_sym_267 (aux_sym_4062 D))).map l = aux_sym_241 (l c) (a.map l) (v.map l * D) (Dᵀ * S.map l * D) := by
  rw [aux_eq_lem_12282, eq_of_matrix_lem_310, aux_eq_lem_8276, aux_eq_lem_8276, aux_eq_lem_16515]
theorem aux_eq_lem_4228 (aux_sym_9946 : auxDef_13014) (hT : T ∈ aux_sym_10858 g r) : pull D T ∈ aux_sym_10858 g r' ∧ aux_sym_358 (pull D T) = aux_sym_358 T ∧
    aux_sym_4028 (pull D T) = aux_sym_4028 T * aux_sym_4062 D ∧ aux_sym_9323 (pull D T) = (aux_sym_267 (aux_sym_4062 D))ᵀ * aux_sym_9323 T * aux_sym_267 (aux_sym_4062 D) :=
  have h := (aux_sym_9946 g r').2.1 (aux_sym_358 T) hT.2 (aux_sym_4028 T * aux_sym_4062 D) _ (aux_lem_4726 (aux_sym_267 (aux_sym_4062 D)) ((aux_sym_9946 g r).1 T hT).2.1)
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
theorem aux_eq_lem_2269 (aux_sym_9946 : auxDef_13014) (aux_sym_3185 : auxDef_11251) (hT : T ∈ aux_sym_10858 g r) : ∃ v S, aux_sym_8744 T = aux_sym_241 I (aux_sym_267 (aux_sym_822 (aux_sym_358 T))) v S ∧
    aux_sym_8744 (pull D T) = aux_sym_241 I (aux_sym_267 (aux_sym_822 (aux_sym_358 T))) (v * aux_sym_267 (aux_sym_4062 D)) ((aux_sym_267 (aux_sym_4062 D))ᵀ * S * aux_sym_267 (aux_sym_4062 D)) := by
  obtain ⟨a0, a1, a2, a3⟩ := aux_eq_lem_4228 D aux_sym_9946 hT
  refine ⟨_, _, (aux_sym_3185 g r T hT).2.2.1, ?_⟩
  rw [(aux_sym_3185 g r' _ a0).2.2.1, a1, a2, a3, ← Matrix.mul_assoc (aux_sym_822 _), aux_eq_lem_4265]
  simp only [aux_lem_7235, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rfl
include m1
theorem aux_iff_lem_1789 (hp : ∀ A ∈ 𝔩, auxDef_2505 A) {A} : A ∈ aux_sym_68 D 𝔩 ↔ ∃ c a v S, aux_sym_241 c a v S ∈ 𝔩 ∧ A = aux_sym_241 c a (v * D) (Dᵀ * S * D) := by
  refine ⟨fun h => ?_, fun h => LieSubalgebra.subset_lieSpan h⟩
  obtain ⟨x, hx, rfl⟩ := (LieSubalgebra.lieSpan_le (s := {A | ∃ c a v S, aux_sym_241 c a v S ∈ 𝔩 ∧ A = aux_sym_241 c a (v * D) (Dᵀ * S * D)})
    (K := ⟨(𝔩.toSubmodule.comap (linearMapDef_123 ℚ m1)).map (aux_decl_26 D m1), by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    obtain ⟨z, h1, h2⟩ := aux_eq_lem_15351 D m1 x y (aux_lem_8514 m1 (hp _ hx)).1 (aux_lem_8514 m1 (hp _ hy)).1
    exact ⟨z, Set.mem_of_eq_of_mem (s := (𝔩 : Set _)) h1 (𝔩.lie_mem hx hy), h2⟩⟩)).2
    (fun _ ⟨c, a, v, S, h, e⟩ => ⟨(c, a, v, S), h, e.symm⟩) h
  exact ⟨_, _, _, _, hx, rfl⟩
theorem aux_mem_lem_1413 (hp : ∀ A ∈ 𝔩, auxDef_2505 A) : ∀ A ∈ aux_sym_68 D 𝔩, auxDef_2505 A := fun _ h =>
  let ⟨c, a, _, _, h, e⟩ := (aux_iff_lem_1789 D m1 hp).1 h
  (aux_iff_lem_698 m1).2 ⟨c, a, _, _, (aux_lem_8514 m1 (hp _ h)).1, aux_lem_4726 D (aux_lem_8514 m1 (hp _ h)).2, e⟩
theorem aux_lem_13849 (hp : ∀ A ∈ 𝔩, auxDef_2505 A) (hp' : ∀ A ∈ 𝔪, auxDef_2505 A) (h : 𝔪 ≤ 𝔩.normalizer) : aux_sym_68 D 𝔪 ≤ (aux_sym_68 D 𝔩).normalizer :=
  fun A hA => (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => by
    obtain ⟨c, a, v, S, h1, rfl⟩ := (aux_iff_lem_1789 D m1 hp').1 hA
    obtain ⟨c', a', v', S', h2, rfl⟩ := (aux_iff_lem_1789 D m1 hp).1 hB
    obtain ⟨z, e1, e2⟩ := aux_eq_lem_15351 D m1 (c, a, v, S) (c', a', v', S') (aux_lem_8514 m1 (hp' _ h1)).1 (aux_lem_8514 m1 (hp _ h2)).1
    exact Set.mem_of_eq_of_mem e2.symm (aux_mem_lem_2636 D (Set.mem_of_eq_of_mem e1 ((𝔩.mem_normalizer_iff _).1 (h h1) _ h2)))
theorem aux_eq_lem_13973 (aux_sym_9946 : auxDef_13014) (aux_sym_3185 : auxDef_11251) (aux_sym_8362 : finrankComplexIInfDef) (hT : T ∈ aux_sym_10858 g r) : aux_decl_364 (pull D T) = aux_sym_68 D (aux_decl_364 T) := by
  obtain ⟨v, S, e1, e2⟩ := aux_eq_lem_2269 D aux_sym_9946 aux_sym_3185 hT
  obtain ⟨a1, a2, -⟩ := (aux_sym_8362 g r).2.2 T hT
  obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := (aux_sym_8362 g r').2.2 _ (aux_eq_lem_4228 D aux_sym_9946 hT).1
  have h1 := (aux_sym_10091 (U := (aux_decl_364 (pull D T)).toSubmodule)).1 aux_sym_8407.2.2
  simp only [e2, aux_lem_18244] at h1
  refine le_antisymm (aux_sym_6691 _ ((aux_sym_10091 (U := (aux_sym_68 D (aux_decl_364 T)).toSubmodule)).2 fun l => ?_)) fun A hA => ?_
  · have := (aux_sym_10091 (U := (aux_decl_364 T).toSubmodule)).1 a1.2.2 l
    rw [e1, aux_eq_lem_12282] at this
    rw [e2, aux_lem_18244]
    exact aux_mem_lem_2636 D this
  obtain ⟨c, a, v', S', h2, rfl⟩ := (aux_iff_lem_1789 D m1 a1.2.1).1 hA
  obtain ⟨⟨c', a', v'', S''⟩, h3, e⟩ := a2 ⟨((aux_decl_364 (pull D T)).toSubmodule.comap (aux_decl_26 D m1)).map (linearMapDef_123 ℚ m1), by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    obtain ⟨z, h1, h2⟩ := aux_eq_lem_15351 D m1 x y (aux_lem_8514 m1 (aux_sym_8407.2.1 _ hx)).1 (aux_lem_8514 m1 (aux_sym_8407.2.1 _ hy)).1
    exact ⟨z, Set.mem_of_eq_of_mem (s := (aux_decl_364 (pull D T) : Set _)) h2 ((aux_decl_364 _).lie_mem hx hy), h1⟩⟩
    ((aux_sym_10091 (U := ((aux_decl_364 (pull D T)).toSubmodule.comap (aux_decl_26 D m1)).map (linearMapDef_123 ℚ m1))).2 fun l =>
      ⟨(_, _, _, _), h1 l, by rw [e1, aux_eq_lem_12282]; rfl⟩) h2
  obtain ⟨h4 | rfl, rfl, rfl, rfl⟩ := (aux_lem_4175 c' c a' a v'' v' S'' S' m1).1 e
  swap
  · exact h3
  subst h4
  obtain ⟨l, hl⟩ : ∃ l : ℝ →ₗ[ℚ] ℚ, l 1 = 1 := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℝ))
  have h5 := (aux_decl_364 _).add_mem h3 ((aux_decl_364 _).smul_mem (c - c') (h1 (l ∘ₗ imLm.restrictScalars ℚ)))
  refine Set.mem_of_eq_of_mem ?_ h5
  refine Eq.trans ?_ ((m1 g r').1 ℚ _ _ _ _ _ _ _ _ _).1.symm
  congr 1
  · simp [hl]
  · ext i j
    simp [aux_sym_267]
  · ext i j
    simp [Matrix.mul_apply]
  · ext i j
    simp [aux_decl_314, Matrix.mul_apply]
theorem aux_lem_2658 (aux_sym_9946 : auxDef_13014) (aux_sym_3185 : auxDef_11251) (aux_sym_8362 : finrankComplexIInfDef) (h : aux_sym_5787 𝔩 T) : aux_sym_5787 (aux_sym_68 D 𝔩) (pull D T) := by
  obtain ⟨a1, -, -, a2, -⟩ := (aux_sym_8362 g r).2.2 T h.1
  rw [((aux_sym_8362 g r').2.2 _ (aux_eq_lem_4228 D aux_sym_9946 h.1).1).2.2.2.1 _ (aux_mem_lem_1413 D m1 h.2.1), aux_eq_lem_13973 D m1 aux_sym_9946 aux_sym_3185 aux_sym_8362 h.1]
  exact aux_lem_13849 D m1 h.2.1 a1.2.1 ((a2 _ h.2.1).1 h)
theorem aux_subset_lem_221 (aux_sym_9946 : auxDef_13014) (aux_sym_3185 : auxDef_11251) (hT : T ∈ aux_sym_10858 g r) : pull D '' aux_sym_179 𝔩 T ⊆ aux_sym_179 (aux_sym_68 D 𝔩) (pull D T) := by
  rintro _ ⟨T', h, rfl⟩
  obtain ⟨v, S, e1, e2⟩ := aux_eq_lem_2269 D aux_sym_9946 aux_sym_3185 hT
  obtain ⟨v', S', h_step_44587, h_step_21217⟩ := aux_eq_lem_2269 D aux_sym_9946 aux_sym_3185 h.1
  refine ⟨(aux_eq_lem_4228 D aux_sym_9946 h.1).1, (aux_sym_10091 (U := (aux_sym_68 D 𝔩).toSubmodule)).2 fun l => ?_⟩
  have := (aux_sym_10091 (U := 𝔩.toSubmodule)).1 h.2 l
  rw [e1, h_step_44587, aux_lem_32800 _ _ _ _ _ _ _ _ m1, aux_eq_lem_12282] at this
  rw [e2, h_step_21217, aux_lem_32800 _ _ _ _ _ _ _ _ m1, ← Matrix.sub_mul, ← Matrix.sub_mul, ← Matrix.mul_sub, aux_lem_18244]
  exact aux_mem_lem_2636 D this

theorem finrank_eq_zero_lem (l1 : AuxNs382) (aux_sym_2187 : aux_sym_9078.aux_sym_6390) (aux_sym_3490 : aux_sym_1764) (aux_sym_5655 : AuxNs5713) (aux_sym_9946 : auxDef_13014) (aux_sym_3185 : auxDef_11251) (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_6905 : finrankComplexDef_5) (h : aux_sym_5787 𝔩 T)
    (hw : aux_sym_237 g r ∈ aux_decl_364 T) : aux_sym_179 (aux_sym_68 D 𝔩) (pull D T) ⊆ pull D '' aux_sym_179 𝔩 T ∧ ∀ 𝔢 : Sub r, aux_decl_215 g 𝔢 ≤ 𝔩 →
      (∀ S ∈ 𝔢, Dᵀ * S * D = 0) → aux_sym_5355 (aux_sym_68 D 𝔩) (pull D T) + Module.finrank ℚ 𝔢 ≤ aux_sym_5355 𝔩 T := by
  have hp := h.2.1
  have h' := aux_lem_2658 D m1 aux_sym_9946 aux_sym_3185 aux_sym_8362 h
  obtain ⟨a1, -, -, a2, -⟩ := (aux_sym_8362 g r).2.2 T h.1
  have hn := (a2 _ hp).1 h
  have hw' : aux_sym_237 g r' ∈ (aux_sym_68 D 𝔩).normalizer := aux_lem_13849 D m1 hp a1.2.1 hn (by
    simpa only [aux_sym_237, Matrix.zero_mul, Matrix.mul_zero] using aux_mem_lem_2636 D hw)
  obtain ⟨c0, c1, c2, aux_sym_10146⟩ := aux_eq_lem_4228 D aux_sym_9946 h.1
  obtain ⟨-, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := aux_sym_6905 g r T h.1
  obtain ⟨t, -, -, aux_sym_7089⟩ := aux_sym_5404 𝔩 hp (hn hw)
  obtain ⟨n1, aux_sym_3055, d1⟩ := aux_sym_7089 h
  obtain ⟨-, h_step_27774, h_step_37139, -⟩ := aux_sym_6905 g r' _ c0
  obtain ⟨t', -, -, h_step_18615⟩ := h_step_37139 _ h'.2.1 hw'
  obtain ⟨h_step_19918, h_step_32168, h_step_15848⟩ := h_step_18615 h'
  have aux_sym_6544 := ((aux_sym_6691 _ _ _ t).2.1 n1).1
  have h_step_44002 := ((h_step_27774 _ _ _ t').2.1 h_step_19918).1
  rw [c1] at h_step_44002 h_step_15848
  rw [c1, c2, aux_sym_10146] at h_step_32168
  have dec : ∀ {c a v S}, aux_sym_241 c a v S ∈ aux_sym_68 D 𝔩 → (∃ c', aux_sym_241 c' a 0 0 ∈ 𝔩) ∧
      v ∈ (aux_decl_233 𝔩).map (mulRightLinearMap _ ℚ D) ∧ S ∈ (aux_decl_287 𝔩).map (aux_decl_314 D) := fun h => by
    obtain ⟨c', a', v', S', h1, e⟩ := (aux_iff_lem_1789 D m1 hp).1 h
    obtain ⟨-, rfl, rfl, rfl⟩ := (aux_lem_4175 _ _ _ _ _ _ _ _ m1).1 e
    obtain ⟨aux_sym_5270, aux_sym_5336, aux_sym_5555⟩ := aux_sym_6678 m1 hp (hn hw) h1
    exact ⟨⟨_, aux_sym_5270⟩, ⟨_, aux_sym_5336, rfl⟩, _, aux_sym_5555, rfl⟩
  have f1 : aux_decl_233 (aux_sym_68 D 𝔩) ≤ _ := fun _ h => (dec ((aux_iff_lem_2098 m1).1 h)).2.1
  have f2 : aux_decl_287 (aux_sym_68 D 𝔩) ≤ _ := fun _ h => (dec ((aux_iff_lem_1600 m1).1 h)).2.2
  let ad := LinearMap.mulLeft ℝ (aux_sym_822 (aux_sym_358 T)) - LinearMap.mulRight ℝ (aux_sym_822 (aux_sym_358 T))
  have aux_sym_1305 : aux_sym_4713 (aux_decl_421 (aux_sym_68 D 𝔩)) ⊓ aux_sym_19 (aux_sym_358 T) ≤ aux_sym_4713 (aux_decl_421 𝔩) := fun Y hY => by
    have aux_sym_5336 : ad Y ∈ aux_sym_4713 (aux_decl_421 𝔩) := of_matrix_submodule_lem_3 (U := (aux_decl_421 (aux_sym_68 D 𝔩)).toSubmodule) _ ad (fun a ha => by
      obtain ⟨c, hc⟩ := (dec ((aux_iff_lem_178 m1 h'.2.1).1 ha)).1
      refine of_matrix_submodule_lem_3 (U := (aux_sym_9078.aux_decl_364 (aux_sym_358 T)).toSubmodule) _ (LinearMap.mulRight ℝ (aux_sym_4062 a) - LinearMap.mulLeft ℝ (aux_sym_4062 a))
        (fun x hx => ?_) _ ((aux_sym_3490 g).2.2.2.2 _ h.1.2).1.2.2
      have aux_sym_5555 := (aux_iff_lem_178 m1 a1.2.1).1 ((aux_sym_9087 hw).ge hx)
      have aux_sym_3657 := (𝔩.mem_normalizer_iff _).1 (hn aux_sym_5555) _ hc
      rw [aux_lem_16282 _ _ _ _ _ _ m1 (aux_lem_8514 m1 (a1.2.1 _ aux_sym_5555)).1 (aux_lem_8514 m1 (hp _ hc)).1] at aux_sym_3657
      have aux_sym_9236 := mem_of_matrix_lem_39 (K := (aux_decl_421 𝔩).toSubmodule) ((aux_iff_lem_178 m1 hp).2 (aux_sym_6678 m1 hp (hn hw) aux_sym_3657).1)
      rw [eq_of_matrix_lem_533, map_sub, ← eq_of_matrix_lem_533, ← eq_of_matrix_lem_533, aux_eq_lem_15563, aux_eq_lem_15563] at aux_sym_9236
      exact aux_sym_9236) Y hY.1
    have aux_sym_5555 : ad (ad Y) ∈ aux_sym_4713 (aux_decl_421 𝔩) := of_matrix_submodule_lem_3 (U := (aux_decl_421 𝔩).toSubmodule) _ ad aux_sym_6544.2.2 _ aux_sym_5336
    have aux_sym_3657 : Y * aux_sym_822 (aux_sym_358 T) = -(aux_sym_822 (aux_sym_358 T) * Y) := eq_neg_of_add_eq_zero_right hY.2
    have aux_sym_9236 : ∀ Z, aux_sym_822 (aux_sym_358 T) * (aux_sym_822 (aux_sym_358 T) * Z) = -Z := fun Z => by
      rw [← Matrix.mul_assoc, ((l1 g).1 _ aux_sym_6544.1).1, neg_one_mul]
    refine Set.mem_of_eq_of_mem ?_ ((aux_sym_4713 (aux_decl_421 𝔩)).smul_mem (-4⁻¹) aux_sym_5555)
    simp only [ad, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_sub, sub_mul, mul_assoc,
      aux_sym_3657, aux_sym_9236, mul_neg, neg_mul]
    module
  have _ := aux_sym_2187
  refine ⟨fun X hX => ?_, fun 𝔢 e1 e2 => ?_⟩
  · rw [h_step_32168] at hX
    obtain ⟨x0, x1, aux_sym_9368, aux_sym_9616⟩ := hX
    obtain ⟨h_step_20775, aux_sym_5336, aux_sym_5555, aux_sym_3657, -⟩ := (aux_sym_5655 g _ _).1 h_step_44002
    rw [← aux_sym_3657] at x1
    obtain ⟨x, hx, ex⟩ := of_matrix_submodule_lem_3 ((aux_sym_9204 ℝ (aux_decl_233 𝔩)).map (mulRightLinearMap _ ℝ (aux_sym_4062 D))) LinearMap.id (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := f1 hy
      exact ⟨_, mem_of_matrix_lem_39 hz, (aux_eq_lem_15563 z D).symm⟩) _ aux_sym_9368
    obtain ⟨y, hy, aux_sym_5223⟩ := of_matrix_submodule_lem_3 ((aux_sym_9204 ℂ (aux_decl_287 𝔩)).map (aux_decl_314 (aux_sym_267 (aux_sym_4062 D)))) LinearMap.id (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := f2 hy
      refine ⟨_, Submodule.subset_span ⟨z, hz, rfl⟩, ?_⟩
      rw [eq_of_matrix_lem_310]
      exact ((Matrix.map_mul (f := Rat.castHom ℂ)).trans 
        (congrArg (· * D.map (Rat.castHom ℂ)) (Matrix.map_mul (f := Rat.castHom ℂ) (L := Dᵀ) (M := z)))).symm)
      _ aux_sym_9616
    obtain ⟨aux_sym_3129, aux_sym_2778, y2, h_step_28263, -⟩ := (aux_sym_9946 g r).2.1 _ x1.1 (aux_sym_4028 T + x) _ (((aux_sym_9946 g r).1 T h.1).2.1.add (aux_lem_6210 ℂ t.2.1 y hy))
    refine ⟨_, aux_sym_3055.ge ⟨aux_sym_3129, ?_, by rwa [y2, add_sub_cancel_left], by rwa [h_step_28263, add_sub_cancel_left]⟩, ?_⟩
    · rw [aux_sym_2778]
      exact ⟨x1.1, le_of_matrix_submodule_lem_2 ℝ (A := h_step_20775.toSubmodule) (aux_sym_5555.2 _ ((inf_le_inf_right _
        (le_of_matrix_submodule_lem_2 ℝ (A := h_step_20775.toSubmodule) aux_sym_5336)).trans aux_sym_1305)) x1.2⟩
    · rw [pull, aux_sym_2778, y2, h_step_28263, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, show x * aux_sym_4062 D = aux_sym_4028 X - _ from ex,
        show (aux_sym_267 (aux_sym_4062 D))ᵀ * y * aux_sym_267 (aux_sym_4062 D) = aux_sym_9323 X - _ from aux_sym_5223, add_sub_cancel, add_sub_cancel]
      exact ((aux_sym_9946 g r').1 X x0).1
  · have aux_sym_5270 : aux_sym_9078.aux_sym_5355 (aux_decl_421 (aux_sym_68 D 𝔩)) (aux_sym_358 T) ≤ aux_sym_9078.aux_sym_5355 (aux_decl_421 𝔩) (aux_sym_358 T) :=
      Nat.div_le_div_right (Submodule.finrank_mono (le_inf aux_sym_1305 inf_le_right))
    have aux_sym_5336 := (Submodule.finrank_mono f1).trans (Submodule.finrank_map_le _ _)
    have aux_sym_5555 := Submodule.finrank_mono f2
    have aux_sym_3657 := LinearMap.finrank_range_add_finrank_ker ((aux_decl_314 D).domRestrict (aux_decl_287 𝔩))
    have aux_sym_9236 := Submodule.finrank_mono (s := 𝔢.comap (aux_decl_287 𝔩).subtype) (t := LinearMap.ker ((aux_decl_314 D).domRestrict (aux_decl_287 𝔩)))
      fun S hS => e2 S.1 hS
    rw [(Submodule.comapSubtypeEquivOfLe fun S hS =>
      (aux_iff_lem_1600 m1).2 (e1 (((m1 g r).2.2.1 𝔢 _).2 ⟨S, hS, rfl⟩))).finrank_eq] at aux_sym_9236
    rw [LinearMap.range_domRestrict] at aux_sym_3657
    linarith [(add_le_add aux_sym_5555 aux_sym_9236).trans_eq aux_sym_3657]

theorem aux_mem_lem_2070 (aux_sym_1112 : auxDef_12460) (b : aux_sym_8656 g r ℚ) {s : AuxNs4330 r ℚ} (hs : s.IsSymm) (hp : ∀ A ∈ 𝔩, auxDef_2505 A) (c : aux_sym_8668 (aux_sym_175 1 b s) 𝔩 𝔪) :
    ∀ A ∈ aux_sym_68 D 𝔩, aux_sym_175 1 (b * D) (Dᵀ * s * D) * A * (aux_sym_175 1 (b * D) (Dᵀ * s * D))⁻¹ ∈ aux_sym_68 D 𝔪 := fun A hA => by
  obtain ⟨t, a, v, S, h, rfl⟩ := (aux_iff_lem_1789 D m1 hp).1 hA
  have ha := (aux_lem_8514 m1 (hp _ h)).1
  rw [c, aux_lem_19807 aux_sym_1112 (one_mem _) b hs t ha] at h
  rw [aux_lem_19807 aux_sym_1112 (one_mem _) _ (aux_lem_4726 D hs) t ha]
  refine Set.mem_of_eq_of_mem ?_ (aux_mem_lem_2636 D h)
  simp only [inv_one, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc a, aux_eq_lem_4265, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
theorem aux_eq_lem_2412 (aux_sym_1247 : AuxNs459) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (aux_sym_3185 : auxDef_11251) (b : aux_sym_8656 g r ℚ) {s : AuxNs4330 r ℚ} (hs : s.IsSymm)
    (hT : T ∈ aux_sym_10858 g r) : pull D (complexDef_601 (aux_sym_175 1 b s) T) = complexDef_601 (aux_sym_175 1 (b * D) (Dᵀ * s * D)) (pull D T) := by
  obtain ⟨c0, c1, c2, aux_sym_10146⟩ := aux_eq_lem_4228 D aux_sym_9946 hT
  obtain ⟨a1, a2, a3⟩ := aux_sym_10015 aux_sym_1247 m1 aux_sym_9946 hT b hs
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_sym_10015 aux_sym_1247 m1 aux_sym_9946 c0 (b * D) (aux_lem_4726 D hs)
  rw [← ((aux_sym_9946 g r').1 _ ((aux_sym_3185 g r' _ c0).2.2.2 _ (aux_lem_23128 aux_sym_1112 (one_mem _) (b * D) (aux_lem_4726 D hs))).1).1, aux_sym_8407, aux_sym_6691, aux_sym_5404, c1, c2,
    aux_sym_10146, pull, a1, a2, a3, aux_eq_lem_15563, aux_eq_lem_15563, aux_eq_lem_15563, aux_eq_lem_4265, show aux_sym_4062 Dᵀ = (aux_sym_4062 D)ᵀ from rfl, ← Matrix.smul_mul,
    ← Matrix.mul_smul, ← Matrix.add_mul _ _ (aux_sym_4062 D), ← Matrix.add_mul _ _ (aux_sym_4062 D), ← Matrix.mul_add (aux_sym_4062 D)ᵀ, aux_lem_7235, aux_lem_7235,
    Matrix.mul_add, Matrix.add_mul _ _ (aux_sym_267 _)]
  rfl
omit m1 in
theorem aux_lem_18482 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_2187 : aux_sym_9078.aux_sym_6390) (aux_sym_3490 : aux_sym_1764) (aux_sym_5655 : AuxNs5713) (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (aux_sym_3185 : auxDef_11251)
    (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_4723 : auxDef_8349) (aux_sym_6905 : finrankComplexDef_5) : auxDef_1957 := by
  refine fun g r r' D => ⟨fun T hT => ?_, fun 𝔩 hp A => aux_iff_lem_1789 D m1 hp⟩
  have e := ((aux_sym_9946 g r).1 T hT).1
  have c0 := (aux_eq_lem_4228 D aux_sym_9946 hT).1
  refine ⟨c0, aux_eq_lem_13973 D m1 aux_sym_9946 aux_sym_3185 aux_sym_8362 hT, ?_, ?_, fun 𝔩 h => ⟨aux_lem_2658 D m1 aux_sym_9946 aux_sym_3185 aux_sym_8362 h, ?_⟩⟩
  · rw [← congrArg aux_sym_5578 e, pull, aux_eq_lem_2231, aux_eq_lem_2231, aux_lem_7235, Matrix.mul_assoc]
  · rw [← congrArg (fun X : aux_sym_3628 (g + r) => X.submatrix (Fin.natAdd g) (Fin.natAdd g)) e, pull, aux_lem_31147, aux_lem_31147,
      show (aux_sym_4028 T * aux_sym_4062 D).toRows₂ = (aux_sym_4028 T).toRows₂ * aux_sym_4062 D from rfl]
    simp only [aux_lem_7235, transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc]
  obtain ⟨⟨b, s, hs, hw⟩, -⟩ := aux_sym_6905 g r T hT
  have aux_sym_9366 := aux_lem_23128 aux_sym_1112 (one_mem _) b hs
  have pq' := aux_lem_23128 aux_sym_1112 (one_mem _) (b * D) (aux_lem_4726 D hs)
  obtain ⟨𝔪, c⟩ := exists_of_det_lem_2 (det_lem_19 aux_sym_9366) 𝔩
  obtain ⟨a1, -, a2, a3⟩ := ((aux_sym_4723 g r _ aux_sym_9366).2.2.2 _ _ c).2.2 T hT
  have c' : aux_sym_8668 (aux_sym_175 1 (b * D) (Dᵀ * s * D)) (aux_sym_68 D 𝔩) (aux_sym_68 D 𝔪) := fun A => ⟨aux_mem_lem_2070 D m1 aux_sym_1112 b hs h.2.1 c A, fun hA => by
    have := aux_mem_lem_2070 D m1 aux_sym_1112 (-b) hs.neg (a1 h).2.1 (aux_eq_lem_16315 aux_sym_1112 b s ▸ aux_lem_2776 (det_lem_19 aux_sym_9366) c) _ hA
    rwa [Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, ← aux_eq_lem_16315 aux_sym_1112, nonsing_inv_nonsing_inv _ (det_lem_19 pq'),
      Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ (det_lem_19 pq'),
      nonsing_inv_mul_cancel_left _ _ (det_lem_19 pq')] at this⟩
  obtain ⟨-, -, aux_sym_6691, aux_sym_5404⟩ := ((aux_sym_4723 g r' _ pq').2.2.2 _ _ c').2.2 _ c0
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := finrank_eq_zero_lem D m1 l1 aux_sym_2187 aux_sym_3490 aux_sym_5655 aux_sym_9946 aux_sym_3185 aux_sym_8362 aux_sym_6905 (a1 h) hw
  rw [aux_eq_lem_2412 D m1 aux_sym_1247 aux_sym_1112 aux_sym_9946 aux_sym_3185 b hs hT] at aux_sym_5336 aux_sym_5555
  rw [← a2, ← aux_sym_6691] at aux_sym_5336
  rw [a3, aux_sym_5404] at aux_sym_5555
  refine ⟨(aux_subset_lem_221 D m1 aux_sym_9946 aux_sym_3185 hT).antisymm fun X hX => ?_,
    fun 𝔢 h1 => aux_sym_5555 𝔢 ((iff_of_det_lem_3 (det_lem_19 aux_sym_9366) ((aux_sym_4723 g r _ aux_sym_9366).2.1 𝔢) c).1 h1)⟩
  obtain ⟨_, ⟨Y, hY, rfl⟩, e1⟩ := aux_sym_5336 ⟨X, hX, rfl⟩
  have can := fun Z aux_sym_5944 => aux_eq_lem_14895 aux_sym_1247 aux_sym_3185 aux_sym_4723 (aux_sym_4723 g r' _ pq').1 (T := Z) aux_sym_5944
  rw [nonsing_inv_nonsing_inv _ (det_lem_19 pq')] at can
  rw [aux_eq_lem_2412 D m1 aux_sym_1247 aux_sym_1112 aux_sym_9946 aux_sym_3185 b hs hY.1] at e1
  exact ⟨Y, hY, by rw [← can _ (aux_eq_lem_4228 D aux_sym_9946 hY.1).1, e1, can X hX.1]⟩

end aux_sym_2832.aux_sym_6390
