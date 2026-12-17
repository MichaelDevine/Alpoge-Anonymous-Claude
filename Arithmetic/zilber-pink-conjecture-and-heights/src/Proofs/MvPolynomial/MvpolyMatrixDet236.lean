import Proofs.MvPolynomial.MvpolyMatrixDet233

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_220
open Matrix Complex aux_sym_9078 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M k : ℕ} {μ : AuxNs4330 r ℚ} {f : aux_sym_3628 (g + r) → ℂ} {Q : Set (AuxNs4330 r ℚ)} {c : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}

def aux_sym_255 (o : aux_sym_6554 r) : AuxNs4330 r ℚ := Matrix.of fun i j => aux_sym_317 o i * aux_sym_317 o j / 2
theorem complex_eq_lem_190 (o : aux_sym_6554 r) (S : aux_sym_3628 r) :
    aux_sym_6144 (aux_sym_255 o) S = ex ((fun j => (aux_sym_317 o j : ℂ)) ⬝ᵥ S *ᵥ (fun j => (aux_sym_317 o j : ℂ)) / 2) := by
  change ex _ = _
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_div,
    aux_sym_255, Matrix.map_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
def AuxNs11 (μ : AuxNs4330 r ℚ) : Prop := μ.IsSymm ∧ ∀ Y : AuxNs4330 r ℝ, Y.PosDef → 0 ≤ (aux_sym_4062 μ * Y).trace
theorem aux_lem_21953 (t : ℚ) (o : aux_sym_6554 r) : AuxNs11 ((t * t) • aux_sym_255 o) := by
  refine ⟨Matrix.IsSymm.ext fun i j => by simp [aux_sym_255, mul_comm], fun Y h => ?_⟩
  have := h.posSemidef.dotProduct_mulVec_nonneg fun j => (t : ℝ) * aux_sym_317 o j
  refine (half_pos one_pos).le |> fun p => (mul_nonneg p this).trans_eq ?_
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, aux_sym_255, aux_sym_4062,
    Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, star_trivial, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
theorem aux_lem_24860 : AuxNs3239 fun _ => {μ : AuxNs4330 r ℚ | AuxNs11 μ} :=
  ⟨⟨isSymm_zero, fun Y _ => by simp [aux_sym_4062]⟩, fun _ _ a h b h' => ⟨h.1.add h'.1, fun Y p => by
    rw [aux_sym_4062, Matrix.map_add _ Rat.cast_add, Matrix.add_mul, trace_add]; exact add_nonneg (h.2 Y p) (h'.2 Y p)⟩⟩
theorem aux_lem_17794 : AuxNs3239 fun _ => (Set.univ : Set (AuxNs4330 r ℚ)) := ⟨trivial, fun _ _ _ _ _ _ => trivial⟩

theorem aux_sym_2649 (aux_sym_8407 : aux_sym_10729) {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) (x : aux_sym_3063 g r M) :
    co M T x = aux_sym_347 M (aux_sym_358 T) (aux_sym_4028 T *ᵥ fun j => aux_sym_317 x.1 j) x.2 * aux_sym_6144 (aux_sym_255 x.1) (aux_sym_9323 T) := by
  rw [complex_eq_lem_190]; exact (((aux_sym_8407 g r).1 T h).2.2.2 M x).1
theorem aux_eq_lem_8891 (aux_sym_8407 : aux_sym_10729) {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) (x : aux_sym_6119 g M) : co M T (none, x) = aux_sym_9136 M (aux_sym_358 T) x :=
  (((aux_sym_8407 g r).1 T h).2.2.2 M (none, x)).2
theorem AuxNs165.aux_eq_lem_6597 (H : AuxNs165) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) {S : aux_sym_3628 r} (hS : S.IsSymm) :
    aux_sym_4028 (T + aux_sym_161 g S) = aux_sym_4028 T := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep hT
  rw [← H.aux_eq_lem_15556 hτ v hs, H.aux_eq_lem_12786 hτ v hs, H.aux_eq_lem_12786 hτ v (hs.add hS)]
theorem norm_le_lem_116 (G : aux_sym_8606 g M c 𝒯) : ∃ δ : ℝ, 0 < δ ∧ ∀ τ : aux_sym_3628 g, AuxNs143 c τ → δ ≤ ‖aux_sym_9136 M τ‖ :=
  let ⟨_, δ, p, h⟩ := G.base.decay
  ⟨δ, p, fun τ a => let ⟨i, b⟩ := (h τ a).1; b.trans (norm_le_pi_norm _ i)⟩

theorem aux_le_lem_9239 (H : AuxNs165) (G : aux_sym_8606 g M c 𝒯) {C : ℝ} (p : 0 ≤ C) (h : ∀ γ, AuxNs3229 γ → ∀ T, auxDef_12497 c T →
    ‖f (aux_sym_47 γ.1 T)‖ ^ 2 ≤ ‖(den γ.1 T).det‖ ^ k * (C * ‖aux_sym_6144 μ (aux_sym_9323 T)‖) ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ aux_sym_10858 g r, ‖f T‖ ≤ C * ‖aux_sym_9136 M (aux_sym_358 T)‖ ^ k * ‖aux_sym_6144 μ (aux_sym_9323 T)‖ := by
  obtain ⟨δ, d0, hd⟩ := norm_le_lem_116 G
  refine ⟨C / δ ^ k, by positivity, fun T t => ?_⟩
  obtain ⟨γ, a, b⟩ := (H.aux_sym_9946 g r).2.2.2.2.2.2 c G.red.2 T t
  have e := H.aux_lem_31527 a (AuxNs3229.aux_decl_130 a) t
  rw [inv_mul_cancel, aux_sym_918.aux_sym_324 H.aux_sym_1247] at e
  have h1 := h _ (AuxNs3229.aux_decl_130 a) _ b
  have h2 := H.det_norm_eq_of_finset_lem_2 G.aux_sym_5190 (AuxNs3229.aux_decl_130 a) b.1 k
  rw [← e] at h1 h2
  rw [trace_norm_eq_lem, H.aux_lem_16850 a t, ← trace_norm_eq_lem] at h1
  have h3 : δ ^ (2 * k) ≤ ‖aux_sym_9136 M (aux_sym_358 (aux_sym_47 γ.1 T))‖ ^ (2 * k) := pow_le_pow_left₀ d0.le (hd _ b.2.1) _
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h1.trans ?_)
  rw [mul_pow, mul_pow, mul_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm k, h2, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (C ^ 2), mul_assoc]
  gcongr

theorem aux_lem_5727 (H : AuxNs165) (aux_sym_8407 : aux_sym_10729) (G : aux_sym_8606 g M c 𝒯) (aux_sym_9404 : DetComplexDerivStruct g r M 𝒯) (x : aux_sym_3063 g r M) :
    aux_sym_4396 M 1 (aux_sym_255 x.1) fun T => co M T x := by
  refine ⟨fun T t => (((aux_sym_8407 g r).1 _ t).2.2.1 _).differentiableAt.differentiableWithinAt, fun T t S s => ?_, ?_⟩
  · obtain ⟨a, b, d, -⟩ := H.aux_sym_3150 t s
    rw [aux_sym_2649 aux_sym_8407 a, aux_sym_2649 aux_sym_8407 t, b, d, H.aux_eq_lem_6597 t s, aux_eq_lem_6301]; ring
  · obtain ⟨C, c0, hC⟩ := G.low
    obtain ⟨e, e0, aux_sym_1403⟩ := aux_sym_9404.mono
    refine aux_le_lem_9239 H G c0.le fun γ a T t => ?_
    obtain ⟨π, ζ, z, -, h⟩ := aux_sym_1403 γ a
    obtain ⟨s, s1, s2⟩ := h T t.1
    have := s2 (x.1, (π x.1).symm x.2)
    simp only [Equiv.apply_symm_apply, Prod.mk.eta] at this
    have n1 : ‖ζ (x.1, (π x.1).symm x.2)‖ = 1 := norm_eq_one_of_pow_eq_one (z _) e0.ne'
    have aux_sym_6544 : ‖s‖ ^ 2 = ‖(den γ.1 T).det‖ := (pow_left_inj₀ (by positivity) (norm_nonneg _) e0.ne').1 (by
      rw [← pow_mul, ← norm_pow, s1, norm_pow])
    rw [this, norm_mul, norm_mul, n1, mul_one, mul_pow, aux_sym_6544, pow_one, aux_sym_2649 aux_sym_8407 t.1, norm_mul]
    gcongr
    exact (norm_le_pi_norm _ _).trans (hC _ t.2.1 _).2

theorem aux_sym_4396.aux_sym_198 (H : AuxNs165) (aux_sym_5344 : matrixNormDef) (l : AuxNs5727 g M 𝒯) {Γ : Subgroup (aux_sym_5458 (g + r))} (h : aux_sym_4396 M (2 * k) μ f) (p : AuxNs11 μ)
    (i : AuxNs262 Γ k f) : MatrixDetTraceStruct Γ k μ f := by
  refine ⟨h.aux_sym_5811, i, h.idx, fun γ a c c0 => ?_⟩
  obtain ⟨C, C0, b⟩ := h.aux_sym_2926
  choose D hD using fun x : aux_sym_6119 g M => aux_sym_5344 g (fun i => ((x i : ℕ) : ℚ) / M) c c0
  refine ⟨C * ‖D‖ ^ (2 * k), fun T t aux_sym_6886 => (b _ (H.aux_sym_7798 a t)).trans ?_⟩
  have n1 : ‖aux_sym_9136 M (aux_sym_358 T)‖ ≤ ‖D‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x =>
    (hD x _ t.2 (by
      convert aux_sym_6886.submatrix (Fin.castAdd r) using 1
      ext i j; simp [Matrix.one_apply])).trans ((le_abs_self _).trans (norm_le_pi_norm D x))
  have sg : T ∈ aux_sym_5808 (g + r) := ⟨t.1, by simpa using (PosDef.one.smul c0).add_posSemidef aux_sym_6886⟩
  have aux_sym_6544 : ‖aux_sym_6144 μ (aux_sym_9323 (aux_sym_47 γ.1 T))‖ ≤ 1 := by
    rw [trace_norm_eq_lem, H.aux_lem_16850 a t, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (by positivity) (p.2 _ (((H.aux_sym_9946 g r).1 T t).2.2.1.1 sg))
  rw [H.det_norm_eq_of_finset_lem_2 l a t, mul_comm (‖_‖ ^ k), ← mul_assoc]
  exact (mul_le_of_le_one_right (by positivity) aux_sym_6544).trans (by gcongr)

theorem aux_eq_lem_10447 {l m n : Type} [Fintype m] (A : Matrix l m ℝ) (B : Matrix m n ℂ) : (aux_sym_267 A * B).map im = A * B.map im := by
  ext i j; simp [aux_sym_267, Matrix.mul_apply, im_sum]
theorem of_matrix_lem_142 {P : Matrix (Fin g) (Fin g) ℝ} (h : P.PosSemidef) (a : Matrix (Fin g) (Fin r) ℝ) :
    (fromBlocks P (-(P * a)) (-(aᵀ * P)) (aᵀ * (P * a))).PosSemidef := by
  have := h.conjTranspose_mul_mul_same (fromCols (1 : Matrix (Fin g) (Fin g) ℝ) (-a))
  rw [conjTranspose_eq_transpose_of_trivial, transpose_fromCols, fromRows_mul, fromRows_mul_fromCols] at this
  simpa [Matrix.mul_assoc] using this
theorem aux_sym_1035 {τ : aux_sym_3628 g} (c0 : 0 < c) (h : AuxNs143 c τ) (v : aux_sym_8656 g r ℝ) (s : aux_sym_3628 r)
    (hs : s.map im = (c ^ 2 / 2) • 1 + c ^ 2 • (v.toRows₂ᵀ * v.toRows₂)) :
    ((aux_sym_283 τ v s).map im - (c ^ 2 / 2) • (1 : Matrix (Fin (g + r)) (Fin (g + r)) ℝ)).PosSemidef := by
  have aux_sym_7479 : (τ.map im)ᵀ = τ.map im := h.1.1.map _
  have p1 : (τ.map im - c ^ 2 • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (h.1.2.1.sub (by simp [Matrix.IsHermitian])) fun x => ?_
    rw [Matrix.sub_mulVec, dotProduct_sub, star_trivial, sub_nonneg, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, sq, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ c0.le) (h.2.2.2.1 x)
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by rw [← sq]; exact mul_le_mul_of_nonneg_right (h.2.1 i) (sq_nonneg _)
  have z : (aux_sym_9036 τ * aux_sym_267 v).map im = -(τ.map im * v.toRows₂) := by
    ext i j
    simp [aux_sym_9036, aux_sym_267, Matrix.mul_apply, im_sum, Fintype.sum_sum_type, Matrix.one_apply, apply_ite im, toRows₂]
  rw [aux_sym_283]
  generalize aux_sym_9036 τ * aux_sym_267 v = Z at z ⊢
  generalize v.toRows₂ = a at z hs ⊢
  have w : (s - (2 : ℂ)⁻¹ • ((aux_sym_267 a)ᵀ * Z + Zᵀ * aux_sym_267 a)).map im = s.map im + aᵀ * (τ.map im * a) := by
    have x : ((aux_sym_267 a)ᵀ * Z).map im = -(aᵀ * (τ.map im * a)) := by
      rw [← Matrix.mul_neg, ← z]; exact aux_eq_lem_10447 aᵀ _
    have b := congrArg transpose x
    rw [← transpose_map, transpose_mul, transpose_transpose, transpose_neg, transpose_mul, transpose_mul, aux_sym_7479,
      transpose_transpose, Matrix.mul_assoc] at b
    ext i j
    have a' := congrFun (congrFun x i) j
    have b' := congrFun (congrFun b i) j
    simp only [Matrix.map_apply, Matrix.neg_apply] at a' b'
    simp [a', b']; ring
  have p2 := (of_matrix_lem_142 p1 a).add ((of_matrix_lem_142 PosSemidef.one ((2 : ℝ) • a)).smul (show (0 : ℝ) ≤ c ^ 2 / 2 by positivity))
  convert p2.submatrix finSumFinEquiv.symm using 1
  rw [reindex_apply, ← submatrix_map, fromBlocks_map, transpose_map, z, w, hs,
    ← submatrix_one_equiv finSumFinEquiv.symm, ← fromBlocks_one]
  refine congrArg (fun A : Matrix (Fin g ⊕ Fin r) (Fin g ⊕ Fin r) ℝ => A.submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
    (a₁ := fromBlocks _ _ _ _ - (c ^ 2 / 2) • fromBlocks 1 0 0 1) ?_
  simp only [fromBlocks_smul, fromBlocks_add, sub_eq_add_neg, fromBlocks_neg, fromBlocks_inj, transpose_neg,
    transpose_smul, transpose_mul, aux_sym_7479, Matrix.one_mul, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> module

def aux_sym_6666 (c : ℝ) (v : aux_sym_8656 g r ℝ) : aux_sym_3628 r := I • aux_sym_267 ((c ^ 2 / 2) • 1 + c ^ 2 • (v.toRows₂ᵀ * v.toRows₂))
theorem aux_lem_22665 (c : ℝ) (v : aux_sym_8656 g r ℝ) : (aux_sym_6666 c v).IsSymm :=
  have : (v.toRows₂ᵀ * v.toRows₂).IsSymm := by rw [Matrix.IsSymm, transpose_mul, transpose_transpose]
  (aux_lem_20493 ((isSymm_one.smul (c ^ 2 / 2)).add (this.smul (c ^ 2)))).smul I
theorem aux_eq_lem_2642 (c : ℝ) (v : aux_sym_8656 g r ℝ) : (aux_sym_6666 c v).map im = (c ^ 2 / 2) • 1 + c ^ 2 • (v.toRows₂ᵀ * v.toRows₂) := by
  unfold aux_sym_6666
  generalize (c ^ 2 / 2) • (1 : AuxNs4330 r ℝ) + c ^ 2 • (v.toRows₂ᵀ * v.toRows₂) = Y
  ext i j; simp [aux_sym_267]
theorem aux_le_lem_1693 (c : ℝ) {v : aux_sym_8656 g r ℝ} (h : ∀ i j, |v i j| ≤ 1) (i j) : |((-aux_sym_6666 c v) i j).im| ≤ c ^ 2 / 2 + c ^ 2 * g := by
  have u : |(v.toRows₂ᵀ * v.toRows₂) i j| ≤ g := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (1 : ℝ) fun l _ => ?_).trans (by simp))
    rw [abs_mul]; exact mul_le_one₀ (h _ _) (abs_nonneg _) (h _ _)
  have w : |(1 : AuxNs4330 r ℝ) i j| ≤ 1 := by rw [Matrix.one_apply]; split_ifs <;> simp
  have e : (aux_sym_6666 c v i j).im = _ := congrFun (congrFun (aux_eq_lem_2642 c v) i) j
  rw [Matrix.neg_apply, neg_im, abs_neg, e, Matrix.add_apply]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity)]
  exacts [mul_le_of_le_one_right (by positivity) w, mul_le_mul_of_nonneg_left u (by positivity)]

theorem of_subgroup_lem_28 (H : AuxNs165) (G : aux_sym_8606 g M c 𝒯) {Γ : Subgroup (aux_sym_5458 (g + r))} (hΓ : subgroupDef_7 Γ)
    (h : MatrixDetTraceStruct Γ k μ f) : aux_sym_4396 M (2 * k) μ f := by
  obtain ⟨N, aux_sym_3759, hN⟩ := hΓ.2
  obtain ⟨G₀, aux_sym_6904, aux_sym_5381⟩ := aux_lem_184 (g := g) (r := r) N aux_sym_3759 AuxNs3229
  have c0 := G.red.1
  have : ∀ γ : aux_sym_5458 (g + r), ∃ C : ℝ, AuxNs3229 γ → ∀ T ∈ aux_sym_10858 g r,
      (T.map im - (c ^ 2 / 2) • (1 : Matrix (Fin (g + r)) (Fin (g + r)) ℝ)).PosSemidef →
        ‖f (aux_sym_47 γ.1 T)‖ ≤ C * ‖(den γ.1 T).det‖ ^ k := fun γ => by
    by_cases a : AuxNs3229 γ
    · exact (h.bdd γ a _ (by positivity)).imp fun _ b _ => b
    · exact ⟨0, fun b => absurd b a⟩
  choose C hC using this
  obtain ⟨B, hB⟩ := (aux_sym_6904.image C).bddAbove
  obtain ⟨E, aux_sym_5432, hE⟩ : ∃ E : ℝ, 0 ≤ E ∧ ∀ v : aux_sym_8656 g r ℝ, (∀ i j, |v i j| ≤ 1) → ‖aux_sym_6144 μ (-aux_sym_6666 c v)‖ ≤ E :=
    ⟨_, (Real.exp_pos _).le, fun v a => norm_exp_le_lem_43 μ _ (aux_le_lem_1693 c a)⟩
  refine ⟨h.holo, h.index, aux_le_lem_9239 H G (mul_nonneg (abs_nonneg B) aux_sym_5432) fun γ a T t => ?_⟩
  obtain ⟨γ', x, y, -, z⟩ := aux_sym_5381 γ a
  have ε := AuxNs3229.mul a (AuxNs3229.aux_decl_130 y)
  obtain ⟨η, rfl⟩ : ∃ η, γ = η * γ' := ⟨_, (inv_mul_cancel_right _ _).symm⟩
  rw [mul_inv_cancel_right] at z ε
  obtain ⟨t, aux_sym_3555, bv, -⟩ := t
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep t
  rw [H.aux_eq_lem_6941 hτ v hs] at aux_sym_3555
  rw [H.aux_eq_lem_12786 hτ v hs] at bv
  have aux_sym_8567 := hs.add (aux_lem_22665 c v).neg
  have m := H.aux_sym_208 hτ v (aux_lem_22665 c v)
  have b := (hC γ' y _ m (aux_sym_1035 c0 aux_sym_3555 _ _ (aux_eq_lem_2642 c v))).trans (mul_le_mul_of_nonneg_right
    ((hB ⟨γ', x, rfl⟩).trans (le_abs_self B)) (pow_nonneg (norm_nonneg _) k))
  have aux_sym_5336 := (H.aux_sym_3150 m aux_sym_8567).2.2.2 γ' y
  rw [← H.aux_eq_lem_15556 hτ v (aux_lem_22665 c v), show aux_sym_6666 c v + (s + -aux_sym_6666 c v) = s by abel] at aux_sym_5336
  have aux_sym_5555 : f _ = aux_sym_6144 μ _ * _ := h.index _ (H.aux_sym_7798 y m) _ aux_sym_8567
  rw [← aux_sym_5336.1, aux_eq_lem_6301] at aux_sym_5555
  rw [← aux_sym_5336.2] at b
  rw [mul_comm 2 k, pow_mul, ← mul_pow, H.aux_eq_lem_5798 hτ v hs]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [H.aux_lem_31527 y ε t, H.det_eq_lem y ε t, h.inv _ (hN _ ε z) _ (H.aux_sym_7798 y t), aux_sym_5555]
  simp only [norm_mul, norm_pow, mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left (hE v bv) (norm_nonneg _)) b (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) aux_sym_5432)) (pow_nonneg (norm_nonneg _) k)).trans_eq (by ring)

theorem eq_zero_of_complex_lem_152 (aux_sym_8407 : aux_sym_10729) (aux_sym_10622 : complexDef_390) (G : aux_sym_8606 g M c 𝒯) (aux_sym_9404 : DetComplexDerivStruct g r M 𝒯) (h : f ∈ aux_sym_10315 g M k Q)
    (hom : ∀ T ∈ aux_sym_10858 g r, ∀ T' ∈ aux_sym_10858 g r, ∀ s : ℂ, co M T' = s • co M T → f T' = s ^ k * f T) :
    F.aux_sym_223 (aux_sym_10858 g r) (F.aux_sym_4243 (co M)) {T ∈ aux_sym_10858 g r | f T = 0} := by
  obtain ⟨D, aux_sym_8744⟩ := aux_sym_9404.aux_sym_6938
  obtain ⟨u, w, -, rfl⟩ := complex_sum_eq_lem_11 h
  choose C C0 hC using fun μ => (w μ).aux_sym_2926
  choose N hN using fun μ : AuxNs4330 r ℚ => exists_nat_ge (2 * Real.pi * (∑ i, ∑ j, |(μ i j : ℝ)|) * D)
  refine aux_sym_10622 g r M c 𝒯 G _ k (∑ μ ∈ u.support, N μ) (∑ μ ∈ u.support, C μ) ?_ hom fun T t U hU X x a b => ?_
  · simp only [Finset.sum_apply]
    exact DifferentiableOn.fun_sum fun μ _ => (w μ).aux_sym_5811
  · rw [Finset.sum_apply, Finset.sum_mul, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun μ hμ => (hC μ T t).trans ?_
    have n1 : ‖aux_sym_9136 M (aux_sym_358 T)‖ ≤ ‖co M T‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
      aux_eq_lem_8891 aux_sym_8407 t i ▸ norm_le_pi_norm (co M T) _
    have x1 : 1 ≤ X := one_le_two.trans x
    have aux_sym_6544 : ‖aux_sym_6144 μ (aux_sym_9323 T)‖ ≤ X ^ ∑ μ ∈ u.support, N μ := by
      refine (norm_exp_le_lem_43 μ _ (aux_sym_8744 T t U hU X x a b)).trans (le_trans ?_
        (pow_le_pow_right₀ x1 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hμ)))
      rw [← Real.exp_log (pow_pos (one_pos.trans_le x1) _), Real.log_pow, ← mul_assoc]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hN μ) (Real.log_nonneg x1))
    have := C0 μ
    rw [mul_right_comm]
    gcongr

theorem wt (H : AuxNs165) (st : mvpolySubgroupComplexDef_13) (l : AuxNs5727 g M 𝒯) {θ : aux_sym_3628 (g + r) → aux_sym_3063 g r M → ℂ}
    (h0 : ∀ T ∈ aux_sym_10858 g r, ∀ x, θ T (none, x) = aux_sym_9136 M (aux_sym_358 T) x) : ∃ e, 0 < e ∧ ∀ γ, AuxNs3229 γ →
      (∀ T ∈ aux_sym_10858 g r, aux_sym_5591 (θ T) (θ (aux_sym_47 γ.1 T))) → ∀ T ∈ aux_sym_10858 g r, ∀ s, θ (aux_sym_47 γ.1 T) = s • θ T →
        s ^ (2 * e) = (den γ.1 T).det ^ e := by
  obtain ⟨e, e0, -, h⟩ := st g M 𝒯 l
  refine ⟨e, e0, fun γ a p T t s hs => ?_⟩
  obtain ⟨γ₀, b, c, d⟩ := H.aux_decl_456 a
  have k : ∀ T ∈ aux_sym_10858 g r, ∀ s : ℂ, θ (aux_sym_47 γ.1 T) = s • θ T → aux_sym_9136 M (aux_sym_47 γ₀.1 (aux_sym_358 T)) = s • aux_sym_9136 M (aux_sym_358 T) :=
    fun T t s hs => funext fun x => by rw [← H.aux_eq_lem_10667 d t, ← h0 _ (H.aux_sym_7798 a t), hs, Pi.smul_apply, h0 T t]; rfl
  have m : γ₀ ∈ aux_sym_472 g M := ((H.a2 g M 𝒯 l).1 γ₀).2 fun τ hτ => by
    obtain ⟨s, x, y⟩ := p _ (H.aux_sym_208 hτ 0 isSymm_zero)
    have := k _ (H.aux_sym_208 hτ 0 isSymm_zero) s y
    rw [H.aux_eq_lem_6941 hτ 0 isSymm_zero] at this
    exact ⟨s, x, this⟩
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ((H.a2 g M 𝒯 l).2.2.2.1 (aux_sym_358 T) t.2)
  have := (h 1 (X x) (isHomogeneous_X _ _)).inv γ₀ m (aux_sym_358 T) t.2
  simp only [eval_X, k T t s hs, Pi.smul_apply, smul_eq_mul, mul_pow, mul_one] at this
  rw [H.aux_lem_137 d]
  exact mul_right_cancel₀ (pow_ne_zero _ hx) this

end aux_sym_2832.aux_sym_220
