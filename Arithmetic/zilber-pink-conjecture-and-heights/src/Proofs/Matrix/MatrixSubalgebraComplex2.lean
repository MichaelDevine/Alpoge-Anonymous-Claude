import Proofs.Matrix.MatrixDetRingHomEq28

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace AuxNs1671.aux_sym_2591
open Matrix Complex aux_sym_6671
open aux_sym_9078 (aux_sym_6975 AuxNs196 aux_sym_3628 aux_sym_2941 aux_sym_5808 aux_sym_822 AuxNs382 aux_sym_9036 aux_sym_1179)
open aux_sym_9078.aux_sym_5475 (aux_sym_1184 sym)
open aux_sym_2832 (aux_sym_241 aux_sym_6869 auxDef_11792 auxDef_13014 auxDef_11251 aux_sym_267 aux_sym_358 aux_sym_4028 aux_sym_9323 aux_sym_10858 aux_sym_8656 AuxNs4330 aux_sym_7858)
variable {ι a b c d : Type} {z : ι → ℝ} {R : Subalgebra ℂ (ι → ℂ)} {g r : ℕ}
theorem up {C X : ℝ} {N N' : ℕ} (h : N ≤ N') : C * (1 + |X|) ^ N ≤ |C| * (1 + |X|) ^ N' :=
  mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (by simp) h) (by positivity) (abs_nonneg C)
def aux_sym_5800 (z : ι → ℝ) : Subalgebra ℂ (ι → ℂ) where
  carrier := {f | ∃ (C : ℝ) (N : ℕ), ∀ t, ‖f t‖ ≤ C * (1 + |z t|) ^ N}
  mul_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨C * C', N + N', fun t => (norm_mul_le _ _).trans
    ((mul_le_mul (h t) (h' t) (norm_nonneg _) ((norm_nonneg _).trans (h t))).trans_eq (by ring))⟩
  add_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨|C| + |C'|, N + N', fun t => (norm_add_le _ _).trans
    ((add_le_add ((h t).trans (up (N.le_add_right N'))) ((h' t).trans (up (N'.le_add_left N)))).trans_eq (by ring))⟩
  algebraMap_mem' c := ⟨‖c‖, 0, fun t => by simp⟩
def aux_sym_7730 (z X : ι → ℝ) : Prop := (fun t => (X t : ℂ)) ∈ aux_sym_5800 z
theorem aux_sym_10448 [Fintype a] {f : a → ι → ℂ} (h : ∀ k, f k ∈ R) : (fun t => ∑ k, f k t) ∈ R := Finset.sum_fn _ f ▸ sum_mem fun k _ => h k
variable {X Y : ι → ℝ} {f : ι → ℂ}
theorem aux_sym_7730.le (h : aux_sym_7730 z X) (e : ∀ t, ‖f t‖ ≤ X t) : f ∈ aux_sym_5800 z :=
  h.imp fun _ h => h.imp fun _ h t => (e t).trans ((le_abs_self _).trans ((norm_real _).ge.trans (h t)))
theorem aux_sym_10648 (h : f ∈ aux_sym_5800 z) : aux_sym_7730 z fun t => ‖f t‖ := h.imp fun _ h => h.imp fun _ h t => by simpa using h t
theorem aux_sym_7730.add (h : aux_sym_7730 z X) (h' : aux_sym_7730 z Y) : aux_sym_7730 z fun t => X t + Y t := by simp only [aux_sym_7730, ofReal_add]; exact add_mem h h'
theorem aux_decl_444 (x : ℝ) : aux_sym_7730 z fun _ => x := (aux_sym_5800 z).algebraMap_mem _
theorem aux_sym_7730.aux_sym_39 [Fintype a] {X : a → ι → ℝ} (h : ∀ k, aux_sym_7730 z (X k)) : aux_sym_7730 z fun t => ∑ k, X k t := by simpa only [aux_sym_7730, ofReal_sum] using aux_sym_10448 h
theorem aux_sym_7730.aux_sym_9569 (h : aux_sym_7730 z X) (C : ℝ) (N : ℕ) : aux_sym_7730 z fun t => C * X t ^ N := by
  simp only [aux_sym_7730, ofReal_mul, ofReal_pow]; exact mul_mem (aux_decl_444 C) (pow_mem h N)
theorem aux_sym_8261 [Fintype a] {p : ι → a → ℂ} (h : ∀ k, (fun t => p t k) ∈ aux_sym_5800 z) : aux_sym_7730 z fun t => ‖p t‖ := (aux_sym_7730.aux_sym_39 fun k => aux_sym_10648 (h k)).le fun t => by
  rw [norm_real, norm_norm]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => Finset.single_le_sum (fun k _ => norm_nonneg (p t k)) (Finset.mem_univ k)
def aux_sym_9930 (R : Subalgebra ℂ (ι → ℂ)) (F : ι → Matrix a b ℂ) : Prop := ∀ i j, (fun t => F t i j) ∈ R
variable {F F' : ι → Matrix a b ℂ}
theorem aux_sym_9930.mul [Fintype b] {F' : ι → Matrix b c ℂ} (h : aux_sym_9930 R F) (h' : aux_sym_9930 R F') : aux_sym_9930 R fun t => F t * F' t :=
  fun i j => aux_sym_10448 fun k => mul_mem (h i k) (h' k j)
theorem aux_sym_9930.aux_sym_4077 (h : aux_sym_9930 (aux_sym_5800 z) F) (i j) : aux_sym_7730 z (fun t => (F t).map re i j) ∧ aux_sym_7730 z fun t => (F t).map im i j :=
  ⟨(aux_sym_10648 (h i j)).le fun _ => (norm_real _).trans_le (abs_re_le_norm _), (aux_sym_10648 (h i j)).le fun _ => (norm_real _).trans_le (abs_im_le_norm _)⟩
theorem aux_le_lem_7593 [Fintype a] [Fintype b] {f : a → b → ℝ} (h : ∀ i j, 0 ≤ f i j) (i j) : f i j ≤ ∑ i, ∑ j, f i j :=
  (Finset.single_le_sum (fun j _ => h i j) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => h i j) (Finset.mem_univ i))
theorem aux_lem_19320 {Y : aux_sym_5046 g ℝ} (h : Y.PosDef) (i j) : |Y i j| ≤ Y i i + Y j j := by
  have a := h.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have b := h.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  have s : Y j i = Y i j := congrFun (congrFun h.1 i) j
  simp [mulVec_add, mulVec_sub, s] at a b
  exact abs_le.2 ⟨by linarith [h.diag_pos (i := i), h.diag_pos (i := j)], by linarith [h.diag_pos (i := i), h.diag_pos (i := j)]⟩
theorem aux_lem_17680 {Y : aux_sym_5046 g ℝ} (h : Y.PosDef) {B : ℝ} (p : 0 < B) (b : ∑ i, ∑ j, |Y⁻¹ i j| ≤ B) (m : aux_sym_3583 g ℝ) : m ⬝ᵥ m ≤ B * (m ⬝ᵥ Y *ᵥ m) := by
  have a := h.posSemidef.dotProduct_mulVec_nonneg (B • m - Y⁻¹ *ᵥ m)
  have e : Y *ᵥ Y⁻¹ *ᵥ m = m := by rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec]
  have s : (Y⁻¹ *ᵥ m) ⬝ᵥ Y *ᵥ m = m ⬝ᵥ m := by rw [dotProduct_mulVec, ← mulVec_transpose, show Yᵀ = Y from h.1, e]
  have q : ∀ i, m i * m i ≤ m ⬝ᵥ m := fun i => Finset.single_le_sum (fun k _ => mul_self_nonneg (m k)) (Finset.mem_univ i)
  have k : (Y⁻¹ *ᵥ m) ⬝ᵥ m ≤ (∑ i, ∑ j, |Y⁻¹ i j|) * (m ⬝ᵥ m) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul, mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
    rw [mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by nlinarith [q i, q j, mul_self_nonneg (m i + m j)],
      by nlinarith [q i, q j, mul_self_nonneg (m i - m j)]⟩) (abs_nonneg _)
  simp only [star_trivial, mulVec_sub, mulVec_smul, e, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, s, smul_eq_mul] at a
  have n : 0 ≤ m ⬝ᵥ m := Finset.sum_nonneg fun k _ => mul_self_nonneg (m k)
  exact le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_right b n]) p
theorem aux_sym_43 {G : ℕ} {τ : aux_sym_3628 G} (h : τ.IsSymm) : sym (aux_sym_1184 τ) = τ := by
  ext i j
  simp only [sym, aux_sym_1184, of_apply]
  split_ifs
  exacts [rfl, h.apply i j]
theorem aux_lem_19912 {τ : ι → aux_sym_3628 g} (m : ∀ t, τ t ∈ aux_sym_5808 g) (h : ∀ i j, aux_sym_7730 z fun t => aux_sym_822 (τ t) i j) : aux_sym_9930 (aux_sym_5800 z) τ := by
  have y : aux_sym_9930 (aux_sym_5800 z) fun t => aux_sym_267 ((τ t).map im) := fun i j =>
    ((aux_sym_10648 (h (.inl i) (.inr i))).add (aux_sym_10648 (h (.inl j) (.inr j)))).le fun t => by
      have k : ∀ i, (τ t).map im i i ≤ ‖(aux_sym_822 (τ t) (.inl i) (.inr i) : ℂ)‖ := fun i => by
        have := ((m t).2.inv.posSemidef.mul_mul_conjTranspose_same ((τ t).map re)).diag_nonneg (i := i)
        rw [show ((τ t).map re)ᴴ = (τ t).map re from (m t).1.map re] at this
        exact (le_add_of_nonneg_right this).trans ((neg_neg _).ge.trans ((neg_le_abs _).trans (norm_real _).ge))
      exact (norm_real _).trans_le ((aux_lem_19320 (m t).2 i j).trans (add_le_add (k i) (k j)))
  have x := aux_sym_9930.mul (F := fun t => aux_sym_267 ((τ t).map re * ((τ t).map im)⁻¹)) (fun i j => h (.inl i) (.inl j)) y
  intro i j
  convert add_mem (x i j) ((aux_sym_5800 z).smul_mem (y i j) I) using 2 with t
  change _ = (aux_sym_267 _ * aux_sym_267 _ : aux_sym_3628 g) i j + _
  rw [← aux_sym_5985, nonsing_inv_mul_cancel_right _ _ (m t).2.det_pos.ne'.isUnit]
  simp [aux_sym_267, mul_comm I]
theorem aux_sym_6938 (M : auxDef_11792) (aux_sym_7414 : auxDef_13014) (aux_sym_9823 : auxDef_11251) {T : ι → aux_sym_3628 (g + r)} (m : ∀ t, T t ∈ aux_sym_10858 g r) (h : aux_sym_9930 (aux_sym_5800 z) fun t => aux_sym_2832.aux_sym_8744 (T t))
    {S : AuxNs4330 r ℝ} (s : ∀ t, (aux_sym_9323 (T t)).map im = S) {F} (hF : aux_sym_2832.aux_sym_5475.complexNormDef_14 F) : (fun t => F (aux_sym_1184 (T t))) ∈ aux_sym_5800 z := by
  have k := h.aux_sym_4077
  simp only [fun t => (aux_eq_lem_2539 M aux_sym_9823 (m t)).1, fun t => (aux_eq_lem_2539 M aux_sym_9823 (m t)).2] at k
  have c : ∀ i j, aux_sym_7730 z fun t => aux_sym_822 (aux_sym_358 (T t)) i j := fun i j => by simpa only [aux_eq_lem_2899] using (k (aux_sym_7858 g r (.inl i)) (aux_sym_7858 g r (.inl j))).1
  have v : aux_sym_9930 (aux_sym_5800 z) fun t => aux_sym_267 (aux_sym_4028 (T t)) := fun i j => show aux_sym_7730 z fun t => aux_sym_4028 (T t) i j by
    simpa only [aux_eq_lem_16263] using (k (aux_sym_7858 g r (.inl i)) (aux_sym_7858 g r (.inr (.inr j)))).2
  have τ := aux_lem_19912 (fun t => (m t).2) c
  have σ : aux_sym_9930 (aux_sym_5800 z) fun t => aux_sym_9323 (T t) := fun i j => by
    convert add_mem ((aux_sym_5800 z).smul_mem (k (aux_sym_7858 g r (.inr (.inl i))) (aux_sym_7858 g r (.inr (.inr j)))).2 2⁻¹) ((aux_sym_5800 z).algebraMap_mem (S i j * I))
      using 2 with t
    simp [aux_sym_241, aux_sym_2832.aux_sym_7739, ← s t]
  have w := aux_sym_9930.mul (F := fun t => aux_sym_9036 (aux_sym_358 (T t))) (by
    rintro i (j | j)
    exacts [(aux_sym_5800 z).algebraMap_mem _, neg_mem (τ i j)]) v
  have u := aux_sym_9930.mul (F := fun t => (aux_sym_267 (aux_sym_4028 (T t)).toRows₂)ᵀ) (fun i j => v (.inr j) i) w
  have u' := aux_sym_9930.mul (F := fun t => (aux_sym_9036 (aux_sym_358 (T t)) * aux_sym_267 (aux_sym_4028 (T t)))ᵀ) (F' := fun t => aux_sym_267 (aux_sym_4028 (T t)).toRows₂) (fun i j => w j i)
    fun i j => v (.inr i) j
  have a : aux_sym_9930 (aux_sym_5800 z) T := fun i j => by
    rw [funext fun t => congrFun (congrFun ((aux_sym_7414 g r).1 _ (m t)).1.symm i) j]
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;>
      simp only [aux_sym_2832.aux_sym_283, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    exacts [τ i j, w i j, w j i, sub_mem (σ i j) ((aux_sym_5800 z).smul_mem (add_mem (u i j) (u' i j)) _)]
  obtain ⟨-, C, N, hF⟩ := hF
  refine ((((aux_decl_444 (1 + ∑ i, ∑ j, Real.exp |S i j|)).add (.aux_sym_39 fun i => .aux_sym_39 fun j => aux_sym_10648 (a i j))).add
    (.aux_sym_39 fun i => .aux_sym_39 fun j => aux_sym_10648 (c (.inr i) (.inl j)))).aux_sym_9569 C N).le fun t => ?_
  have p1 : 0 ≤ ∑ i, ∑ j, Real.exp |S i j| := by positivity
  have p2 : 0 ≤ ∑ i, ∑ j, ‖T t i j‖ := by positivity
  have aux_sym_838 : 0 ≤ ∑ i, ∑ j, ‖(aux_sym_822 (aux_sym_358 (T t)) (.inr i) (.inl j) : ℂ)‖ := by positivity
  have q := aux_le_lem_7593 fun i j => norm_nonneg (T t i j)
  refine hF _ ((aux_sym_43 (m t).1).symm ▸ m t :) _ (by linarith) ?_
  rw [aux_sym_2832.aux_sym_5475.normExpDef_8, aux_sym_9078.aux_sym_5475.aux_sym_1601, aux_sym_43 (m t).1, aux_sym_43 (τ := aux_sym_358 (T t)) (m t).2.1]
  refine ⟨⟨fun p => (q _ _).trans (by linarith), aux_lem_17680 (m t).2.2 (by linarith) ?_⟩, fun p => (q _ _).trans (by linarith), fun i j => ?_⟩
  · simp only [norm_real]
    exact le_add_of_nonneg_left (by linarith)
  · rw [show (aux_sym_9323 (T t) i j).im = S i j from congrFun (congrFun (s t) i) j]
    linarith [aux_le_lem_7593 (fun i j => (Real.exp_pos |S i j|).le) i j]
end AuxNs1671.aux_sym_2591
