import Proofs.Matrix.MatrixDetTrace45
import Proofs.Matrix.MatrixDetLinearMapLe6
import Proofs.Matrix.MatrixComplexTendstoEqZero

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10665.P
open Matrix Complex Filter Topology aux_sym_2281.B aux_sym_2281.MatrixDetNs56 AuxNs383.aux_sym_4958
open aux_sym_6671.N (AuxNs120 complexDef_122 aux_sym_8136 auxDef_11238)
open aux_sym_6671.Lie (aux_sym_8163)
open aux_sym_6671.aux_sym_298 (AuxStruct68 auxDef_11976)
variable {D : AuxStruct54} {y y₁ : aux_sym_3583 D.n ℝ} {M : ℕ}

theorem aux_lem_15246 {ι α : Type} [AddCommMonoid α] [TopologicalSpace α] {f g : ι → α} {a : α} (h : HasSum f a)
    (e : ∀ i, g i = f i) : HasSum g a := (funext e : g = f) ▸ h
theorem aux_lem_10244 {γ : aux_sym_5527 D.n} (h : auxDef_4889 D.L D.y₀ γ) : AuxNs120 D (aux_sym_7426 ℝ γ) := ⟨isUnit_det_of_right_inverse (aux_eq_lem_10532 γ).1, aux_eq_lem_13218 h⟩
theorem norm_le_lem_318 (hc : aux_sym_8163) : ∃ C, 0 ≤ C ∧ ∀ γ, auxDef_4889 D.L D.y₀ γ → ∀ y ∈ D.X, ∀ i j,
    |(γ.1 i j : ℝ)| ≤ C * ((1 + ‖y‖) * (1 + ‖aux_sym_47 γ y‖)) := by
  obtain ⟨C, h⟩ := aux_decl_373 (D := D)
  refine ⟨D.n * (C * C), mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg C), fun γ a y hy i j => ?_⟩
  obtain ⟨Y, -, b, rfl⟩ := (hc _ D.L _ D.mem).2.2.2.2.2.1 y hy
  generalize NormedSpace.exp (ad D.L ℝ Y) = e at b
  have u := (isUnit_iff_isUnit_det e).1 b.1
  have h1 := h (aux_sym_7426 ℝ γ * e) ⟨by rw [det_mul]; exact (aux_lem_10244 a).1.mul u, L.aux_sym_10576.mul (aux_eq_lem_13218 a) b.2⟩ i
  rw [← mulVec_mulVec] at h1
  refine (congrArg (fun A : aux_sym_5046 D.n ℝ => |A i j|) (mul_nonsing_inv_cancel_right e (aux_sym_7426 ℝ γ) u).symm).trans_le ?_
  beta_reduce
  rw [mul_apply]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => (abs_mul _ _).trans_le
      (mul_le_mul (h1 k).1 (h e ⟨u, b.2⟩ k j).2 (abs_nonneg _) ((abs_nonneg _).trans (h1 k).1))).trans_eq ?_))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, aux_sym_47]
  ring

theorem aux_decl_202 (lv : F.aux_sym_3085) (h3 : 3 ∣ M) (hy : y ∈ D.X) (γ : D.aux_sym_5807 M) (e : aux_sym_47 γ.1 y = y) : γ = 1 := by
  have a := aux_eq_lem_12043 (aux_lem_10244 (((lv D M).1 _).1 γ.2).1) y
  choose T hT using fun i j => (Int.natCast_dvd_natCast.2 h3).trans ((((lv D M).1 _).1 γ⁻¹.2).2 i j)
  have b : aux_sym_7426 ℝ γ.1⁻¹ = 1 + (3 : ℝ) • (of T).map (Int.cast : ℤ → ℝ) := Matrix.ext fun i j => by
    have := congrArg (Int.cast : ℤ → ℝ) (eq_add_of_sub_eq' (hT i j))
    refine this.trans ?_
    simp [one_apply]
  rw [show aux_sym_7426 ℝ γ.1 *ᵥ y = y from e, inv_eq_right_inv (aux_eq_lem_10532 γ.1).1, b] at a
  have z := aux_lem_14144 (aux_sym_283 hy).2 (of T) a.symm
  exact inv_eq_one.1 (Subtype.ext (Units.ext (sub_eq_zero.1 (Matrix.ext fun i j =>
    (hT i j).trans (mul_eq_zero_of_right _ (congrFun (congrFun z i) j))))))

theorem sum_mem_of_complex_norm_lem_2 (c : AuxStruct68 D) {ι : Type} {F : ι → aux_sym_3583 D.n ℝ → ℂ} (h : ∀ i, D.aux_sym_8435 (F i)) {u : ι → ℝ} (hu : Summable u) {q : ℕ}
    (b : ∀ i, 0 ≤ u i ∧ ∀ y ∈ D.X, ‖F i y‖ ≤ u i * (1 + ‖y‖) ^ q) :
    (fun y => ∑' i, F i y) ∈ D.aux_sym_4913 ∧ ∀ y ∈ D.X, Summable fun i => F i y := by
  classical
  refine ⟨⟨of_complex_filter_lem c (l := atTop) (of_complex_lem_818 h) fun K aux_sym_5336 aux_sym_5555 => ?_, _, q, fun y hy =>
    tsum_of_norm_bounded (hu.hasSum.mul_right _) fun i => (b i).2 y hy⟩,
    fun y hy => .of_norm_bounded (hu.mul_right _) fun i => (b i).2 y hy⟩
  obtain ⟨R, hR⟩ := aux_sym_5555.isBounded.exists_norm_le
  exact tendstoUniformlyOn_tsum (hu.mul_right ((1 + R) ^ q)) fun i y hy => ((b i).2 y (aux_sym_5336 hy)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (hR y hy)) q) (b i).1)

theorem continuous_lem_65 (ch : aux_sym_8136) : ContinuousOn (aux_decl_156 D) D.X :=
  ((((continuous_of_complex_lem _).comp ((continuous_lem_88.comp aux_lem_23687).matrix_mul aux_lem_23687)).matrix_det.norm).comp_continuousOn ((ch D).1 _ aux_sym_4150).1).congr
    fun y _ => aux_lem_5700 y

variable (M y₁) in
def aux_sym_4775 (γ : D.aux_sym_5807 M) (y : aux_sym_3583 D.n ℝ) : ℂ := D.aux_sym_9256 (aux_sym_6806 D y₁ * aux_sym_364 D γ.1) y / D.aux_sym_9256 (aux_sym_6806 D y₁) y
def aux_sym_255 (h : y₁ ∈ D.X) (y : aux_sym_3583 D.n ℝ) : ℝ := √(aux_decl_156 (aux_sym_8370 h) y)
theorem aux_le_lem_3754 (h : y₁ ∈ D.X) (y : aux_sym_3583 D.n ℝ) : 0 ≤ aux_sym_255 h y := Real.sqrt_nonneg _
theorem sum_of_complex_lem_6 (H : D.aux_sym_5807 M → ℂ) (k : ℕ) : (∑' γ, H γ / D.aux_sym_9256 (aux_sym_6806 D y₁ * aux_sym_364 D γ.1) y ^ k) * D.aux_sym_9256 (aux_sym_6806 D y₁) y ^ k =
    ∑' γ, H γ / aux_sym_4775 y₁ M γ y ^ k := by
  simp only [← tsum_mul_right, aux_sym_4775, div_pow, div_div_eq_mul_div, div_mul_eq_mul_div]

structure aux_sym_10496 : Prop where
  cn : auxDef_10560
  ch : aux_sym_8136
  aux_sym_1524 : auxDef_11238
  hc : aux_sym_8163
  aux_sym_1771 : auxDef_11976
  lv : F.aux_sym_3085
variable (H : aux_sym_10496) (h₁ : y₁ ∈ D.X)
include H
theorem aux_sym_10496.aux_decl_416 (γ : D.aux_sym_5807 M) : auxDef_4889 D.L D.y₀ γ.1 := (((H.lv D M).1 _).1 γ.2).1
theorem norm_eq_lem_46 (hy : y ∈ D.X) : (‖D.aux_sym_9256 (aux_sym_6806 D y₁) y‖ * aux_sym_255 h₁ y) ^ 2 = aux_decl_156 D y * aux_decl_156 D y₁ := by
  rw [mul_pow, aux_sym_255, Real.sq_sqrt (show 0 ≤ aux_decl_156 (aux_sym_8370 h₁) y from norm_nonneg _), mul_comm, mul_comm (aux_decl_156 D y)]
  exact aux_decl_255 H.ch H.aux_sym_1524 h₁ hy
include h₁
theorem aux_ne_zero_lem_449 (hy : y ∈ D.X) : D.aux_sym_9256 (aux_sym_6806 D y₁) y ≠ 0 := fun z =>
  (mul_pos (aux_lt_lem_909 H.ch H.aux_sym_1524 hy) (aux_lt_lem_909 H.ch H.aux_sym_1524 h₁)).ne' (by rw [← norm_eq_lem_46 H h₁ hy, z]; simp)
theorem aux_lt_lem_1054 (hy : y ∈ D.X) (ne : y ≠ y₁) : aux_sym_255 h₁ y < 1 := by
  have := (H.cn D).2.2.2.1 y₁ h₁ y hy ne.symm
  rw [← aux_decl_255 H.ch H.aux_sym_1524 h₁ hy, mul_lt_iff_lt_one_left (pow_pos (norm_pos_iff.2 (aux_ne_zero_lem_449 H h₁ hy)) 2)] at this
  exact (Real.sqrt_lt' one_pos).2 (this.trans_eq (one_pow 2).symm)
theorem aux_lem_14080 : aux_sym_255 h₁ y₁ = 1 := Real.sqrt_eq_one.2 (mul_right_cancel₀ (pow_ne_zero 2 (aux_lt_lem_909 H.ch H.aux_sym_1524 h₁).ne')
  ((aux_decl_255 H.ch H.aux_sym_1524 h₁ h₁).trans (by ring)))

theorem aux_sym_373 : aux_sym_25 D.X (fun γ : D.aux_sym_5807 M => aux_sym_47 γ.1) (aux_sym_4775 y₁ M) (aux_sym_255 h₁) fun y => 1 + ‖y‖ where
  mem γ y hy := aux_sym_9938 (H.aux_decl_416 γ) hy
  one y _ := aux_sym_324 y
  mul γ δ y hy := ⟨aux_sym_10662 _ _ y, by
    have := aux_ne_zero_lem_449 H h₁ (aux_sym_9938 (H.aux_decl_416 δ) hy)
    rw [aux_sym_4775, aux_sym_4775, aux_sym_4775, Subgroup.coe_mul, aux_sym_1428, ← mul_assoc, (aux_sym_8275 H.cn (H.aux_decl_416 δ) hy).2.1, (aux_sym_8275 H.cn (H.aux_decl_416 δ) hy).2.1 (aux_sym_6806 D y₁)]
    field_simp⟩
  aux_sym_3790 γ y hy := by
    have a := norm_pos_iff.2 (aux_ne_zero_lem_449 H h₁ hy)
    rw [aux_sym_4775, (aux_sym_8275 H.cn (H.aux_decl_416 γ) hy).2.1, norm_div, norm_mul, div_mul_eq_mul_div, div_eq_iff a.ne', mul_right_comm]
    refine (sq_eq_sq₀ (mul_nonneg (mul_nonneg (norm_nonneg _) (aux_le_lem_3754 h₁ _)) (norm_nonneg _))
      (mul_nonneg (aux_le_lem_3754 h₁ _) (norm_nonneg _))).1 ?_
    rw [mul_pow, norm_eq_lem_46 H h₁ (aux_sym_9938 (H.aux_decl_416 γ) hy), mul_comm (aux_sym_255 h₁ y), norm_eq_lem_46 H h₁ hy, ← (aux_sym_8275 H.cn (H.aux_decl_416 γ) hy).2.2,
      mul_right_comm]
  pos y hy := ⟨Real.sqrt_pos.2 (aux_lt_lem_909 (D := aux_sym_8370 h₁) H.ch H.aux_sym_1524 ((aux_eq_lem_1843 h₁).ge hy)), aux_sym_95 y⟩
  dec := by
    obtain ⟨C, c, h, -⟩ := (H.cn (aux_sym_8370 h₁)).2.2.2.2
    refine ⟨1 + C, 2, two_pos, fun y hy => ?_⟩
    obtain ⟨a, b, d, -⟩ := h y ((aux_eq_lem_1843 h₁).ge hy)
    rw [aux_sym_255, Real.sq_sqrt a.le]
    linarith
  sum := by
    obtain ⟨C, C0, h⟩ := norm_le_lem_318 (D := D) H.hc
    have n := fun γ : D.aux_sym_5807 M => Finset.sum_nonneg (s := Finset.univ)
      fun (p : Fin D.n × Fin D.n) _ => abs_nonneg (γ.1.1 p.1 p.2 : ℝ)
    obtain ⟨m, s⟩ := aux_exists_lem_451 (fun (γ : D.aux_sym_5807 M) (p : Fin D.n × Fin D.n) => γ.1.1 p.1 p.2)
      (fun γ δ e => Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun e (i, j))))
      (fun γ => 1 + ∑ p : Fin D.n × Fin D.n, |(γ.1.1 p.1 p.2 : ℝ)|) 1 1 (fun γ => le_add_of_nonneg_right (n γ)) fun γ p => by
        rw [one_mul, pow_one]
        exact (Finset.single_le_sum (f := fun p : Fin D.n × Fin D.n => |(γ.1.1 p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ p)).trans (le_add_of_nonneg_left zero_le_one)
    refine ⟨m, _, s.mul_left ((1 + (Finset.univ : Finset (Fin D.n × Fin D.n)).card * C) ^ m), fun γ y hy => ?_⟩
    have a := Finset.sum_le_card_nsmul Finset.univ _ _ fun (p : Fin D.n × Fin D.n) _ => h _ (H.aux_decl_416 γ) y hy p.1 p.2
    have b := one_le_mul_of_one_le_of_one_le (aux_sym_95 y) (aux_sym_95 (aux_sym_47 γ.1 y))
    have := n γ
    rw [nsmul_eq_mul] at a
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    rw [le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    linarith

theorem aux_sym_5695 (h3 : 3 ∣ M) : ∃ O ∈ 𝓝[D.X] y₁, ∀ F : D.aux_sym_5807 M → aux_sym_3583 D.n ℝ → ℂ, (∀ γ, D.aux_sym_8435 (F γ)) →
    (∃ (C : ℝ) (p : ℕ), ∀ γ, ∀ y ∈ D.X, ‖F γ y‖ ≤ C * ((1 + ‖y‖) * (1 + ‖aux_sym_47 γ.1 y‖)) ^ p) →
    (∀ᶠ k in atTop, (fun y => ∑' γ, F γ y / D.aux_sym_9256 (aux_sym_6806 D y₁ * aux_sym_364 D γ.1) y ^ k) ∈ D.aux_sym_4913 ∧
      ∀ y ∈ D.X, Summable fun γ => F γ y / D.aux_sym_9256 (aux_sym_6806 D y₁ * aux_sym_364 D γ.1) y ^ k) ∧
    TendstoUniformlyOn (fun k y => (∑' γ, F γ y / D.aux_sym_9256 (aux_sym_6806 D y₁ * aux_sym_364 D γ.1) y ^ k) * D.aux_sym_9256 (aux_sym_6806 D y₁) y ^ k) (F 1) atTop O := by
  have K := aux_sym_373 (M := M) H h₁
  have cm : ContinuousOn (aux_sym_255 h₁) D.X := ((continuous_lem_65 (D := aux_sym_8370 h₁) H.ch).mono (aux_eq_lem_1843 h₁).ge).sqrt
  obtain ⟨r, aux_sym_6612, r1, o⟩ := K.aux_sym_3679 (l := 𝓝[D.X] y₁) (x := y₁) (eventually_mem_nhdsWithin.and
    ((continuous_const.add continuous_norm).continuousWithinAt.eventually_le_const (lt_add_one _)))
    (aux_lem_14080 H h₁ ▸ cm y₁ h₁) (fun γ => (cm.comp (continuous_const.matrix_mulVec continuous_id).continuousOn (K.mem γ)) y₁ h₁)
    fun γ e => aux_lt_lem_1054 H h₁ (K.mem γ y₁ h₁) fun z => e (aux_decl_202 H.lv h3 h₁ γ z)
  refine ⟨_, o, fun F hF b => ⟨?_, by simp only [sum_of_complex_lem_6]; exact K.aux_sym_4795 b aux_sym_6612 r1 fun _ h => h⟩⟩
  obtain ⟨c, -⟩ := H.aux_sym_1771 D
  obtain ⟨C, n, h, -⟩ := (H.cn D).2.2.2.2
  have g1 := (h y₁ h₁).1
  filter_upwards [K.eventually_filter_le_lem_69 b] with k ⟨u, q, hu, e⟩
  refine sum_mem_of_complex_norm_lem_2 c (fun γ => aux_lem_2751 (hF γ) (mem_of_complex_lem_2 H.cn _).1 (fun y hy => (div_ne_zero_iff.1 (K.aux_sym_9316 γ hy)).1) k)
    (hu.mul_right ((|C| / aux_decl_156 D y₁) ^ k)) (q := q + n * k)
    fun γ => ⟨mul_nonneg (e γ).1 (by positivity), fun y hy => ?_⟩
  have a := (K.aux_sym_2804 (F γ y) k γ hy).trans_le ((e γ).2 y hy)
  have s := norm_eq_lem_46 H h₁ hy
  have p := mul_pos (norm_pos_iff.2 (aux_ne_zero_lem_449 H h₁ hy)) (K.pos y hy).1
  obtain ⟨g2, aux_sym_8244, -, aux_sym_10718, -⟩ := h y hy
  rw [aux_sym_4775, div_pow, div_div_eq_mul_div, ← div_mul_eq_mul_div, norm_mul, norm_pow, mul_assoc, ← mul_pow] at a
  have aux_sym_1654 := (h y₁ h₁).2.1
  generalize ‖D.aux_sym_9256 (aux_sym_6806 D y₁) y‖ * aux_sym_255 h₁ y = ν at a s p
  generalize aux_decl_156 D y = G at s g2 aux_sym_8244 aux_sym_10718
  generalize aux_decl_156 D y₁ = G₁ at s g1 aux_sym_1654 ⊢
  have n1 : ν ^ 2 ≤ ν := pow_le_of_le_one p.le
    ((sq_le_one_iff₀ p.le).1 (s.trans_le (mul_le_one₀ aux_sym_8244 g1.le aux_sym_1654))) two_ne_zero
  have z : 0 ≤ |C| / G₁ * (1 + ‖y‖) ^ n := mul_nonneg (div_nonneg (abs_nonneg C) g1.le) (by positivity)
  have aux_sym_6544 : 1 ≤ ν * (|C| / G₁ * (1 + ‖y‖) ^ n) := calc
    _ ≤ |C| * (1 + ‖y‖) ^ n * G := aux_sym_10718.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) g2.le)
    _ = ν ^ 2 * (|C| / G₁ * (1 + ‖y‖) ^ n) := by rw [s]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right n1 z
  refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) aux_sym_6544)).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right a (pow_nonneg z k)).trans_eq (by rw [mul_pow, pow_add, pow_mul]; ring)

theorem aux_sym_5146 (h3 : 3 ∣ M) : ∃ O ∈ 𝓝[D.X] y₁, ∀ f ∈ D.aux_sym_4913, ∃ E : ℕ → aux_sym_3583 D.n ℝ → ℂ,
    (∀ᶠ k in atTop, D.AuxStruct153 M k (E k) ∧ aux_sym_5701 D k (E k) ∧ ∀ y ∈ D.X,
      HasSum (fun γ : D.aux_sym_5807 M => f (aux_sym_47 γ.1 y) / D.aux_sym_9256 (aux_sym_6806 D y₁ * aux_sym_364 D γ.1) y ^ k) (E k y)) ∧
    TendstoUniformlyOn (fun k y => E k y * D.aux_sym_9256 (aux_sym_6806 D y₁) y ^ k) f atTop O ∧ ∀ y ∈ D.X, (∀ γ ∈ D.aux_sym_5807 M, aux_sym_47 γ y ≠ y₁) →
      Tendsto (fun k => ‖E k y‖ ^ 2 * (aux_decl_156 D y * aux_decl_156 D y₁) ^ k) atTop (𝓝 0) := by
  obtain ⟨O, o, s⟩ := aux_sym_5695 H h₁ h3
  obtain ⟨c, -⟩ := H.aux_sym_1771 D
  have K := aux_sym_373 (M := M) H h₁
  refine ⟨O, o, fun f hf => ?_⟩
  have b : ∃ (C : ℝ) (p : ℕ), ∀ γ : D.aux_sym_5807 M, ∀ y ∈ D.X, ‖f (aux_sym_47 γ.1 y)‖ ≤ C * ((1 + ‖y‖) * (1 + ‖aux_sym_47 γ.1 y‖)) ^ p :=
    let ⟨C, p, e⟩ := hf.2
    ⟨|C|, p, fun γ y hy => (e _ (K.mem γ y hy)).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_left (by positivity) (aux_sym_95 y)) p) (by positivity) (abs_nonneg C))⟩
  obtain ⟨s1, s2⟩ := s (fun γ y => f (aux_sym_47 γ.1 y)) (fun γ => (aux_mem_lem_2071 c (H.aux_decl_416 γ) hf).1) b
  have sq : ∀ k, ∀ y ∈ D.X, (‖∑' γ, f (aux_sym_47 γ.1 y) / aux_sym_4775 y₁ M γ y ^ k‖ * aux_sym_255 h₁ y ^ k) ^ 2 = ‖∑' γ : D.aux_sym_5807 M, f (aux_sym_47 γ.1 y) /
      D.aux_sym_9256 (aux_sym_6806 D y₁ * aux_sym_364 D γ.1) y ^ k‖ ^ 2 * (aux_decl_156 D y * aux_decl_156 D y₁) ^ k := fun k y hy => by
    rw [← sum_of_complex_lem_6, ← norm_eq_lem_46 H h₁ hy, norm_mul, norm_pow]
    ring
  refine ⟨fun k y => ∑' γ : D.aux_sym_5807 M, f (aux_sym_47 γ.1 y) / D.aux_sym_9256 (aux_sym_6806 D y₁ * aux_sym_364 D γ.1) y ^ k, ?_,
    s2.congr_right fun y _ => congrArg f (aux_sym_324 y), fun y hy ne => ?_⟩
  · filter_upwards [s1, K.aux_decl_379 hf.2] with k ⟨m, aux_sym_10448⟩ ⟨B, e⟩
    refine ⟨⟨m, fun δ hδ y hy => ?_⟩, ⟨B ^ 2 / aux_decl_156 D y₁ ^ k, fun y hy => ?_⟩, fun y hy => (aux_sym_10448 y hy).hasSum⟩
    · have l := K.aux_decl_3 (h := f) k ⟨δ, hδ⟩ hy
      simp only [aux_sym_1793, aux_sym_4826, ← sum_of_complex_lem_6] at l
      rw [aux_sym_4775, (aux_sym_8275 H.cn (H.aux_decl_416 ⟨δ, hδ⟩) hy).2.1, mul_left_comm, ← mul_pow, div_mul_cancel₀ _ (aux_ne_zero_lem_449 H h₁ hy), mul_pow] at l
      exact mul_right_cancel₀ (pow_ne_zero k (aux_ne_zero_lem_449 H h₁ (K.mem ⟨δ, hδ⟩ y hy))) (l.trans (by unfold aux_sym_364; ring))
    · rw [le_div_iff₀ (pow_pos (aux_lt_lem_909 H.ch H.aux_sym_1524 h₁) k), mul_assoc, ← mul_pow]
      exact (sq k y hy).symm.trans_le (pow_le_pow_left₀ (by unfold aux_sym_255; positivity) (e y hy) 2)
  · simpa only [sq _ y hy, zero_pow two_ne_zero] using
      (K.aux_sym_256 b hy fun γ => aux_lt_lem_1054 H h₁ (K.mem γ y hy) (ne _ γ.2)).pow 2
omit h₁

theorem aux_lem_23168 : aux_sym_4958 := fun _ _ _ h3 _ h₁ => let ⟨O, o, h⟩ := aux_sym_5146 H h₁ h3; ⟨_, O, o, fun _ => aux_ne_zero_lem_449 H h₁, h⟩
theorem aux_sym_5314 : ∀ (D : AuxStruct54) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∃ (g : aux_sym_5046 D.n ℂ), ∃ O ∈ 𝓝[D.X] y₁,
    ‖D.aux_sym_9256 g y₁‖ = aux_decl_156 D y₁ ∧ ∀ f ∈ D.aux_sym_4913, ∃ E : ℕ → aux_sym_3583 D.n ℝ → ℂ, (∀ᶠ k in atTop, D.AuxStruct153 M k (E k) ∧ aux_sym_5701 D k (E k)) ∧
      TendstoUniformlyOn (fun k y => E k y * D.aux_sym_9256 g y ^ k) f atTop O ∧ ∀ y ∈ D.X, (∀ γ ∈ D.aux_sym_5807 M, aux_sym_47 γ y ≠ y₁) →
        Tendsto (fun k => ‖E k y‖ ^ 2 * (aux_decl_156 D y * aux_decl_156 D y₁) ^ k) atTop (𝓝 0) := fun _ _ _ h3 _ h₁ =>
  let ⟨O, o, h⟩ := aux_sym_5146 H h₁ h3
  ⟨_, O, o, rfl, fun f hf => (h f hf).imp fun _ e => ⟨e.1.mono fun _ a => ⟨a.1, a.2.1⟩, e.2⟩⟩

theorem aux_lem_24604 : complexDef_430 := fun D M _ h3 y₁ h₁ => by
  obtain ⟨O, o, s⟩ := aux_sym_5695 H h₁ h3
  obtain ⟨c, -⟩ := H.aux_sym_1771 D
  obtain ⟨C, C0, h⟩ := norm_le_lem_318 (D := D) H.hc
  obtain ⟨C₁, n, h', -⟩ := (H.cn D).2.2.2.2
  obtain ⟨B, hB⟩ := aux_sym_6188 ((aux_sym_7783.aux_lem_229 fun y : D.X => (h' y y.2).2.2.2.2).map (aux_lem_23687.matrix_map continuous_norm) fun _ => rfl)
  have s' := fun i j => s (fun γ y => (aux_sym_364 D γ.1⁻¹ * E D (aux_sym_47 γ.1 y)) i j)
    (fun γ => (aux_mem_lem_2071 c (H.aux_decl_416 γ) (((aux_sym_10389.const (aux_sym_364 D γ.1⁻¹)).mul (aux_sym_6829 H.cn)) i j)).1) ⟨D.n * (C * B), 1, fun γ y hy => by
      have m := aux_sym_9938 (H.aux_decl_416 γ) hy
      have a := h _ (H.aux_decl_416 γ⁻¹) _ m i
      rw [← aux_sym_10662, Subgroup.coe_inv, inv_mul_cancel, aux_sym_324] at a
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => (norm_mul _ _).trans_le (mul_le_mul
        ((norm_intCast _).trans_le (a k)) (le_of_abs_le (hB ⟨_, m⟩ k j)) (norm_nonneg _) (by positivity))).trans_eq ?_)
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring⟩
  let G : ℕ → aux_sym_3583 D.n ℝ → aux_sym_5046 D.n ℂ := fun k y =>
    of fun i j => ∑' γ : D.aux_sym_5807 M, (aux_sym_364 D γ.1⁻¹ * E D (aux_sym_47 γ.1 y)) i j / D.aux_sym_9256 (aux_sym_6806 D y₁ * aux_sym_364 D γ.1) y ^ k
  have l : Tendsto (fun k => D.aux_sym_9256 (aux_sym_6806 D y₁) y₁ ^ k • G k y₁) atTop (𝓝 (aux_sym_364 D 1⁻¹ * E D (aux_sym_47 1 y₁))) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      ((s' i j).2.tendsto_at (mem_of_mem_nhdsWithin h₁ o)).congr fun k => mul_comm _ _
  rw [inv_one, aux_sym_324, show aux_sym_364 D 1 = 1 from aux_eq_lem_9070, one_mul] at l
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => (s' i j).1,
    ((continuous_id.matrix_det.tendsto _).comp l).eventually_ne (aux_lem_6142 H.ch H.aux_sym_1524 h₁).u.ne_zero] with k a d
  have hs : ∀ y ∈ D.X, HasSum (fun γ : D.aux_sym_5807 M => (D.aux_sym_9256 (aux_sym_6806 D y₁ * aux_sym_364 D γ.1) y ^ k)⁻¹ • (aux_sym_364 D γ.1⁻¹ * E D (aux_sym_47 γ.1 y)))
      (G k y) := fun y hy => Pi.hasSum.2 fun i => Pi.hasSum.2 fun j =>
    aux_lem_15246 ((a i j).2 y hy).hasSum fun γ => by simp only [div_eq_inv_mul]; rfl
  refine ⟨G k, fun i j => (a i j).1, fun z => d ((det_smul _ _).trans (mul_eq_zero_of_right _ z)), fun y hy =>
    ⟨(((hs y hy).mul_left _).mul_right _).unique (aux_lem_15246 hasSum_zero fun γ => ?_), fun δ hδ =>
      (hs _ (aux_sym_9938 (H.aux_decl_416 ⟨δ, hδ⟩) hy)).unique (aux_lem_15246 ((((Equiv.mulRight (⟨δ, hδ⟩ : D.aux_sym_5807 M)).hasSum_iff.2
        (hs y hy)).mul_left (aux_sym_364 D δ)).const_smul (D.aux_sym_9256 (aux_sym_364 D δ) y ^ k)) fun γ => ?_)⟩⟩
  · have m := (aux_sym_192 hy (aux_eq_lem_10405 (H.aux_decl_416 γ)).1 ((aux_eq_lem_10405 (H.aux_decl_416 γ)).2.2 y hy)).b
    rw [show (aux_sym_364 D γ.1)⁻¹ = aux_sym_364 D γ.1⁻¹ from inv_eq_right_inv (aux_eq_lem_10532 γ.1).1] at m
    beta_reduce
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_assoc, mul_assoc, ← (aux_lem_6142 H.ch H.aux_sym_1524 (aux_sym_9938 (H.aux_decl_416 γ) hy)).a,
      ← mul_assoc (aux_sym_364 D _), sub_mul, one_mul, aux_sym_5116 m, sub_self, smul_zero]
  · have z := aux_sym_8275 (γ := δ) H.cn (H.aux_decl_416 ⟨δ, hδ⟩) hy
    simp only [Function.comp, Equiv.coe_mulRight, Subgroup.coe_mul, Matrix.mul_smul, smul_smul, aux_sym_10662]
    rw [← mul_assoc (aux_sym_364 D δ), ← aux_sym_1428, _root_.mul_inv_rev, mul_inv_cancel_left, aux_sym_1428, ← mul_assoc (aux_sym_6806 D y₁), z.2.1, mul_pow,
      mul_inv, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero k z.1), mul_one]

end aux_sym_6671.aux_sym_10665.P
