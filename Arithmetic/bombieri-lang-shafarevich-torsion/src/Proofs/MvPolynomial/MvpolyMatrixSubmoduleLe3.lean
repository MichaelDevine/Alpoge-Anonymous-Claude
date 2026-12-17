import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26
import Proofs.MvPolynomial.MvpolyPolyMatrix84

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671
open Matrix Complex MvPolynomial
open aux_sym_9078 (aux_sym_5591 AuxNs1460 mvpolyComplexDistDef_12 aux_sym_6188 ex)
namespace aux_sym_122
open aux_sym_6671.L
variable {n : ℕ} {D : AuxStruct54} {U : aux_sym_5898 D.n} {x y : aux_sym_3583 D.n ℝ}

theorem aux_lem_31526 {ι κ : Type} [Finite ι] [Finite κ] (B : ℝ) : {v : ι → κ → ℤ | ∀ i j, |(v i j : ℝ)| ≤ B}.Finite :=
  (Set.Finite.pi' fun _ : ι => Set.Finite.pi' fun _ : κ => Set.finite_Icc (-⌈B⌉) ⌈B⌉).subset fun v h i j =>
    abs_le.1 (by exact_mod_cast (h i j).trans (Int.le_ceil B))
theorem aux_mem_lem_735 {W : aux_sym_5898 n} (h : ∀ a, aux_sym_7755 a ∈ W) (a : aux_sym_3583 n ℚ) : a ∈ W := by
  rw [pi_eq_sum_univ' a]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  convert h (Pi.single i 1) using 1
  funext j; simp [aux_sym_7755, Pi.single_apply]
theorem find (aux_sym_2767 : auxDef_1901) : F.auxDef_4529 := by
  intro D P c N c0
  obtain ⟨C, hC⟩ := aux_sym_2767 D P c c0
  refine ((aux_lem_31526 (C * N ^ 2)).image fun v : aux_sym_5046 D.n ℤ =>
    LinearMap.range (v.map (Int.cast : ℤ → ℚ)).mulVecLin).subset ?_
  rintro U ⟨d, y, r, o⟩
  obtain ⟨v, b, h⟩ := hC U y N r o d
  have m : ∀ a, v.map (Int.cast : ℤ → ℚ) *ᵥ a ∈ U := aux_mem_lem_735 (W := U.comap (v.map (Int.cast : ℤ → ℚ)).mulVecLin)
    fun a => by rw [Submodule.mem_comap, mulVecLin_apply, ← aux_eq_lem_11509]; exact (h a).1
  refine ⟨v, b, le_antisymm (by rintro _ ⟨a, rfl⟩; exact m a) fun a ha => ⟨(N : ℚ)⁻¹ • a, ?_⟩⟩
  have z := aux_sym_5360 o (sub_mem (U.smul_mem (N : ℚ) ha) (m a)) fun w hw => by
    have := aux_mem_lem_735 (W := LinearMap.ker ((Matrix.toLinearMap₂' ℚ (aux_sym_9261 D.L ℚ)).flip w ∘ₗ
      ((N : ℚ) • LinearMap.id - (v.map (Int.cast : ℤ → ℚ)).mulVecLin))) (fun a => by
        have := (h a).2 w hw
        rw [aux_eq_lem_11509] at this
        exact (Matrix.toLinearMap₂'_apply' _ _ _).trans this) a
    exact (Matrix.toLinearMap₂'_apply' _ _ _).symm.trans this
  rw [map_smul, mulVecLin_apply, ← sub_eq_zero.1 z, inv_smul_smul₀ (Nat.cast_ne_zero.2 d.1.ne')]

theorem aux_sym_3169 {Q : aux_sym_5046 n ℝ} (h : Q.PosDef) (u v : aux_sym_3583 n ℝ) : (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ (u ⬝ᵥ Q *ᵥ u) * (v ⬝ᵥ Q *ᵥ v) := by
  have s : v ⬝ᵥ Q *ᵥ u = u ⬝ᵥ Q *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ← conjTranspose_eq_transpose_of_trivial, h.1.eq, dotProduct_comm]
  have := discrim_le_zero (a := u ⬝ᵥ Q *ᵥ u) (b := 2 * (u ⬝ᵥ Q *ᵥ v)) (c := v ⬝ᵥ Q *ᵥ v) fun t => by
    have := h.posSemidef.dotProduct_mulVec_nonneg (t • u + v)
    simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, s] at this
    linarith
  rw [discrim] at this; linarith
theorem aux_le_lem_555 (h : x ∈ D.X) (u v : aux_sym_3583 D.n ℝ) :
    (u ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v) ^ 2 ≤ (u ⬝ᵥ D.aux_sym_6532 x *ᵥ u) * (v ⬝ᵥ D.aux_sym_6532 x *ᵥ v) := by
  have := aux_sym_3169 (aux_lem_24295 h) u (aux_sym_2332 D.L x *ᵥ v)
  rwa [aux_lem_31129 u (_ *ᵥ v), aux_lem_31129 (_ *ᵥ v), mulVec_mulVec v (aux_sym_2332 D.L x), aux_eq_lem_5418 (aux_sym_4841 h).1, one_mulVec, neg_sq,
    aux_eq_lem_3627 (_ *ᵥ v), ← aux_lem_31129 v] at this
def aux_sym_3459 (a : aux_sym_3583 n ℤ) : aux_sym_3583 n ℝ := aux_sym_8218 (aux_sym_7755 a)
theorem aux_eq_lem_7753 (γ : aux_sym_5527 n) (a : aux_sym_3583 n ℤ) : aux_sym_3459 (γ.1 *ᵥ a) = aux_sym_7426 ℝ γ *ᵥ aux_sym_3459 a := by
  funext i; simp [aux_sym_3459, aux_sym_8218, aux_sym_7755, mulVec, dotProduct]
theorem aux_sym_4440 (s2 : aux_sym_9078.aux_sym_7370) (P : aux_sym_5527 D.n) {c : ℝ} (c0 : 0 < c) {ν : ℝ} (n0 : 0 ≤ ν) : ∃ B : ℝ, ∀ x, D.aux_sym_22 P c x →
    ∀ (ι : Type) (b : ι → aux_sym_3583 D.n ℤ), (∀ l, aux_sym_3459 (b l) ⬝ᵥ D.aux_sym_6532 x *ᵥ aux_sym_3459 (b l) ≤ ν) →
      (∀ l, aux_sym_2332 D.L x *ᵥ aux_sym_3459 (b l) ∈ Submodule.span ℝ (Set.range fun l => aux_sym_3459 (b l))) →
        ∀ l j, |((P⁻¹.1 *ᵥ b l) j : ℝ)| ≤ B := by
  obtain ⟨C, hC⟩ := s2 (Fin D.n) c c0
  refine ⟨√(C * ν * ((ν + 1) / c)), ?_⟩
  rintro x ⟨hx, χ, w⟩ ι b hb st l j
  have e : aux_sym_7426 ℝ P *ᵥ aux_sym_3459 (P⁻¹.1 *ᵥ b l) = aux_sym_3459 (b l) := by rw [aux_eq_lem_7753, mulVec_mulVec, (aux_eq_lem_10532 P).1, one_mulVec]
  have q : ∀ u v, u ⬝ᵥ ((aux_sym_7426 ℝ P)ᵀ * D.aux_sym_6532 x * aux_sym_7426 ℝ P) *ᵥ v = (aux_sym_7426 ℝ P *ᵥ u) ⬝ᵥ D.aux_sym_6532 x *ᵥ aux_sym_7426 ℝ P *ᵥ v := fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]
  have := hC _ χ (aux_sym_3459 (P⁻¹.1 *ᵥ b l)) ((ν + 1) / c) ν w (by positivity) (by rw [q, e]; exact hb l) (fun i hi => by
    have s1 : aux_sym_3459 (Pi.single i 1 : aux_sym_3583 D.n ℤ) = Pi.single i 1 := by
      funext j; simp only [aux_sym_3459, aux_sym_8218, aux_sym_7755, Pi.single_apply]; split_ifs <;> simp
    refine ((one_mul _).symm.trans (single_dotProduct _ 1 i).symm).trans ?_
    rw [q, e, aux_lem_31129, neg_eq_zero]
    refine (Matrix.toLinearMap₂'_apply' _ _ _).symm.trans ((Submodule.span_le (p := LinearMap.ker
      (Matrix.toLinearMap₂' ℝ (aux_sym_9261 D.L ℝ) (aux_sym_7426 ℝ P *ᵥ Pi.single i 1)))).2 ?_ (st l))
    rintro _ ⟨m, rfl⟩
    refine (Matrix.toLinearMap₂'_apply' _ _ _).trans ?_
    have a := aux_le_lem_555 hx (aux_sym_7426 ℝ P *ᵥ Pi.single i 1) (aux_sym_3459 (b m))
    have a1 : c * ((aux_sym_7426 ℝ P *ᵥ Pi.single i 1) ⬝ᵥ D.aux_sym_6532 x *ᵥ aux_sym_7426 ℝ P *ᵥ Pi.single i 1) ≤ χ i := by
      rw [← q]
      exact le_trans (mul_le_mul_of_nonneg_left (by simpa using le_abs_self _) c0.le) (w.2.2.1 i i)
    have a2 := (aux_lem_24295 hx).posSemidef.dotProduct_mulVec_nonneg (aux_sym_7426 ℝ P *ᵥ Pi.single i 1)
    rw [star_trivial] at a2
    obtain ⟨z, hz⟩ : ∃ z : ℤ, (aux_sym_7426 ℝ P *ᵥ Pi.single i 1) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_sym_3459 (b m) = z :=
      ⟨(P.1 *ᵥ Pi.single i 1) ⬝ᵥ aux_sym_9261 D.L ℤ *ᵥ b m, by
        rw [← s1, ← aux_eq_lem_7753]; simp [aux_sym_3459, aux_sym_8218, aux_sym_7755, aux_sym_9261, dotProduct, mulVec]⟩
    rw [hz] at a ⊢
    rw [div_mul_eq_mul_div, div_lt_one c0] at hi
    have a3 : (z : ℝ) ^ 2 < 1 := lt_of_mul_lt_mul_left (a := c) (by
      nlinarith [mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left (hb m) a2)) c0.le,
        mul_le_mul_of_nonneg_right a1 n0, w.2.1 i]) c0.le
    have aux_sym_6438 : z ^ 2 < 1 := by exact_mod_cast a3
    exact_mod_cast (by nlinarith : z = 0)) j
  exact Real.abs_le_sqrt (by simpa [aux_sym_3459, aux_sym_8218, aux_sym_7755] using this)
theorem submodule_le_lem_3 (V : aux_sym_5898 n) : ∃ (s : ℕ) (z : Fin s → aux_sym_3583 n ℤ), (∀ i, aux_sym_7755 (z i) ∈ V) ∧
    aux_sym_4713 V ≤ Submodule.span ℝ (Set.range fun i => aux_sym_3459 (z i)) := by
  obtain ⟨s, t, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian V)
  choose d hd using fun i => IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) (t i)
  choose z hz using hd
  have e : ∀ i, aux_sym_7755 (z i) = ((d i : ℤ) : ℚ) • t i := fun i => funext fun j => by simpa [aux_sym_7755] using hz i j
  refine ⟨s, z, fun i => e i ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), Submodule.span_le.2 ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 ha
  refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨fun i => (r i : ℝ) / ((d i : ℤ) : ℝ), funext fun j => ?_⟩
  simp only [aux_sym_3459, e, aux_sym_8218, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ((d i : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero (d i))
  field_simp
theorem aux_lem_11524 {a z : aux_sym_3583 D.n ℝ} (ha : a ∈ aux_sym_4713 U) (hz : z ∈ aux_sym_4713 (D.aux_sym_5619 U)) : ad D.L ℝ a *ᵥ z = 0 := by
  rw [aux_eq_lem_10312, neg_eq_zero]
  refine aux_lem_7492 (ad D.L ℝ z).mulVecLin ⊥ (fun b hb => ?_) ha
  rw [Submodule.mem_bot, mulVecLin_apply, aux_eq_lem_10312, neg_eq_zero]
  refine aux_lem_7492 (ad D.L ℝ (aux_sym_8218 b)).mulVecLin ⊥ (fun w hw => ?_) hz
  have : ad D.L ℚ b *ᵥ w = 0 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hw b) hb
  rw [Submodule.mem_bot, mulVecLin_apply, aux_eq_lem_11692, ← eq_of_matrix_lem_167, this]
  funext i; simp [aux_sym_8218]
theorem aux_eq_lem_5950 (o : D.aux_sym_5787 (D.aux_sym_5619 U) y) (h : x - y ∈ aux_sym_4713 U) {z : aux_sym_3583 D.n ℝ} (hz : z ∈ aux_sym_4713 (D.aux_sym_5619 U)) :
    aux_sym_2332 D.L x *ᵥ z = aux_sym_2332 D.L y *ᵥ z := by
  have e : ∀ z ∈ aux_sym_4713 (D.aux_sym_5619 U), ad D.L ℝ x *ᵥ z = ad D.L ℝ y *ᵥ z := fun z hz => by
    rw [← sub_eq_zero, ← sub_mulVec, ← aux_sym_6328]; exact aux_lem_11524 h hz
  simp only [aux_sym_2332, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  rw [e z hz, e _ (aux_mem_lem_2277 o hz)]

theorem aux_lem_10147 (s2 : aux_sym_9078.aux_sym_7370) (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_6849 : F.aux_sym_11004) (fd : F.auxDef_4529) : F.auxDef_3095 := by
  intro D P c U y c0 o
  obtain ⟨⟨N, d⟩, -, ⟨a, ha, hz⟩, aux_sym_1860, -⟩ := aux_sym_10256 D U y o
  obtain ⟨s, z, aux_sym_7081, sp⟩ := submodule_le_lem_3 (D.aux_sym_5619 U)
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (sp hz)
  obtain ⟨B, hB⟩ := aux_sym_4440 s2 P c0 (ν := ∑ i, |aux_sym_3459 (z i) ⬝ᵥ D.aux_sym_6532 y *ᵥ aux_sym_3459 (z i)|) (by positivity)
  refine ((fd D P c N c0).image2 (fun U' (w : Fin s → aux_sym_3583 D.n ℤ) => D.aux_sym_179 U' (∑ i, r i • aux_sym_3459 (P.1 *ᵥ w i)))
    (aux_lem_31526 B)).subset ?_
  rintro _ ⟨⟨γ, h, rfl⟩, _, ⟨x, hx, rfl⟩, aux_sym_3555⟩
  have hm : aux_sym_10576 D.L (aux_sym_7426 ℝ γ) := aux_eq_lem_13218 h
  have aux_sym_5344 : ∀ i, aux_sym_2332 D.L (aux_sym_47 γ x) *ᵥ aux_sym_3459 (γ.1 *ᵥ z i) = aux_sym_7426 ℝ γ *ᵥ aux_sym_2332 D.L y *ᵥ aux_sym_3459 (z i) := fun i => by
    rw [aux_eq_lem_7753, show aux_sym_47 γ x = aux_sym_7426 ℝ γ *ᵥ x from rfl, hm.aux_sym_2332 (aux_eq_lem_10532 γ).1, mulVec_mulVec, mul_assoc, (aux_eq_lem_10532 γ).2, mul_one,
      ← mulVec_mulVec, aux_sym_3459, aux_eq_lem_5950 aux_sym_1860 hx.2 (aux_lem_33201 (aux_sym_7081 i))]
  refine ⟨_, ⟨aux_lem_17073 h d, _, aux_sym_3555, (aux_sym_79 lv aux_sym_6849 h ((aux_sym_5791 D U y o).1 x hx).1).1⟩, fun i => P⁻¹.1 *ᵥ γ.1 *ᵥ z i,
    hB _ aux_sym_3555 _ _ (fun i => ?_) fun i => ?_, ?_⟩
  · rw [aux_lem_31129, aux_sym_5344, aux_eq_lem_7753, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec _ (aux_sym_7426 ℝ γ)ᵀ,
      mulVec_mulVec _ (_ * _) (aux_sym_7426 ℝ γ), aux_eq_lem_15457 h, ← aux_lem_31129]
    exact (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |aux_sym_3459 (z i) ⬝ᵥ D.aux_sym_6532 y *ᵥ aux_sym_3459 (z i)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  · rw [aux_sym_5344]
    refine (Submodule.span_le (p := Submodule.comap (aux_sym_7426 ℝ γ).mulVecLin
      (Submodule.span ℝ (Set.range fun l => aux_sym_3459 (γ.1 *ᵥ z l))))).2 ?_ (sp (aux_mem_lem_1262 aux_sym_1860 (aux_lem_33201 (aux_sym_7081 i))))
    rintro _ ⟨l, rfl⟩
    exact Submodule.subset_span ⟨l, aux_eq_lem_7753 _ _⟩
  · rw [(aux_sym_79 lv aux_sym_6849 h o).2.1]
    refine (aux_eq_lem_15017 ?_).symm
    have : ∑ i, r i • aux_sym_3459 (P.1 *ᵥ P⁻¹.1 *ᵥ γ.1 *ᵥ z i) = aux_sym_7426 ℝ γ *ᵥ (y - a) := by
      rw [← hr, mulVec_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mulVec_mulVec _ P.1, Units.mul_inv, one_mulVec, aux_eq_lem_7753, mulVec_smul]
    rw [this, mulVec_sub, show aux_sym_47 γ y = aux_sym_7426 ℝ γ *ᵥ y from rfl, sub_sub_cancel]
    exact aux_mem_lem_127 ha

theorem lt_of_compact_lem_2 {K : Set (aux_sym_3583 D.n ℝ)} (kX : K ⊆ D.X) (aux_sym_5653 : IsCompact K) : ∃ c, 0 < c ∧ ∀ x ∈ K, D.aux_sym_22 1 c x := by
  have aux_sym_741 : Continuous fun x : aux_sym_3583 D.n ℝ => ad D.L ℝ x := (aux_sym_5248 D.L ℝ).continuous_of_finiteDimensional
  have cm : Continuous D.aux_sym_6532 := (continuous_const.mul (continuous_const.add ((aux_sym_741.pow 2).const_smul (2 : ℝ)))).neg
  obtain ⟨a, a0, ha⟩ := (aux_sym_5653.prod (isCompact_sphere (0 : aux_sym_3583 D.n ℝ) 1)).exists_forall_le'
    (f := fun p => p.2 ⬝ᵥ D.aux_sym_6532 p.1 *ᵥ p.2) (a := 0)
    (continuous_snd.dotProduct ((cm.comp continuous_fst).matrix_mulVec continuous_snd)).continuousOn fun p hp =>
      (aux_lem_24295 (kX hp.1)).dotProduct_mulVec_pos (ne_zero_of_mem_sphere one_ne_zero ⟨p.2, hp.2⟩)
  obtain ⟨B, hB⟩ := aux_sym_5653.exists_bound_of_continuousOn (f := fun x i j => D.aux_sym_6532 x i j) cm.continuousOn
  refine ⟨min (a / (D.n + 1)) (|B| + 1)⁻¹, by positivity, fun x hx => ⟨kX hx, fun _ => 1, ?_⟩⟩
  rw [show (1 : aux_sym_5527 D.n).1.map (Int.cast : ℤ → ℝ) = 1 from aux_eq_lem_9070, transpose_one, one_mul, mul_one]
  refine ⟨(conjTranspose_eq_transpose_of_trivial _).symm.trans (aux_lem_24295 (kX hx)).1, fun _ => one_pos, fun i j => ?_,
    fun m => ?_⟩
  · have : |D.aux_sym_6532 x i j| ≤ |B| + 1 := (((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => D.aux_sym_6532 x i j) i)).trans
      ((hB x hx).trans (le_abs_self B))).trans (lt_add_one _).le
    exact (mul_le_mul (min_le_right _ _) this (abs_nonneg _) (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
  · by_cases m0 : m = 0
    · simp [m0]
    have p := norm_pos_iff.2 m0
    have := ha (x, ‖m‖⁻¹ • m) ⟨hx, by simp [norm_smul, p.ne']⟩
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
    rw [← mul_assoc, ← mul_inv, le_inv_mul_iff₀ (mul_pos p p)] at this
    have s : ∑ i, 1 * m i ^ 2 ≤ (D.n + 1) * (‖m‖ * ‖m‖) :=
      (Finset.sum_le_card_nsmul _ _ (‖m‖ * ‖m‖) fun i _ => by
        rw [one_mul, ← sq_abs, sq]; exact mul_self_le_mul_self (abs_nonneg _) (norm_le_pi_norm m i)).trans (by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; nlinarith)
    refine (mul_le_mul (min_le_left _ _) s (by positivity) (by positivity)).trans (le_trans (le_of_eq ?_) this)
    field_simp
theorem aux_sym_5928 (lv : F.aux_sym_3085) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_6849 : F.aux_sym_11004) (ch : AuxStruct23.auxDef_11976) (o : D.aux_sym_5787 U y)
    (f : ∀ K ⊆ D.X, IsCompact K → (D.aux_sym_6206 (D.aux_sym_179 U y) K).Finite) {U' : aux_sym_5898 D.n} (o' : D.aux_sym_5787 U' x) {O : Set (aux_sym_3583 D.n ℝ)}
    (op : IsOpen O) (aux_sym_8180 : x ∈ O) (p : aux_sym_5527 D.n → Prop) (a : ∀ γ, p γ → auxDef_4889 D.L D.y₀ γ)
    (h : ∀ v ∈ O ∩ D.aux_sym_179 U' x, ∃ γ, p γ ∧ v ∈ aux_sym_47 γ '' D.aux_sym_179 U y) : ∃ γ, p γ ∧ D.aux_sym_179 U' x ⊆ aux_sym_47 γ '' D.aux_sym_179 U y := by
  obtain ⟨_, ⟨-, γ, b, rfl⟩, c⟩ := (aux_sym_5791 D U' x o').2.2 _ _ (op.inter Metric.isOpen_ball) ⟨aux_sym_8180, Metric.mem_ball_self one_pos⟩
    ((f _ Set.inter_subset_right ((isCompact_closedBall x 1).inter_right (ch D).2.2.1)).subset
      (Set.sep_subset _ fun Z => ∃ γ, p γ ∧ Z = aux_sym_47 γ '' D.aux_sym_179 U y))
    (by rintro _ ⟨-, γ, b, rfl⟩; exact ⟨_, _, (aux_sym_79 lv aux_sym_6849 (a γ b) o).1, (aux_sym_79 lv aux_sym_6849 (a γ b) o).2.1⟩) fun v aux_sym_6589 => by
      obtain ⟨γ, b, c⟩ := h v ⟨aux_sym_6589.1.1, aux_sym_6589.2⟩
      exact ⟨_, ⟨⟨⟨γ, a γ b, rfl⟩, v, c, Metric.ball_subset_closedBall aux_sym_6589.1.2, aux_sym_6589.2.1⟩, γ, b, rfl⟩, c⟩
  exact ⟨γ, b, c⟩
theorem aux_lem_14111 (lv : F.aux_sym_3085) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_6849 : F.aux_sym_11004) (ch : AuxStruct23.auxDef_11976) (aux_sym_7538 : F.auxDef_3095) : F.compactDef_3 := by
  intro D U y o
  have f : ∀ K ⊆ D.X, IsCompact K → (D.aux_sym_6206 (D.aux_sym_179 U y) K).Finite := fun K a b =>
    let ⟨c, c0, h⟩ := lt_of_compact_lem_2 a b
    (aux_sym_7538 D 1 c U y c0 o).subset fun _ m => ⟨m.1, m.2.mono (Set.inter_subset_inter_right _ h)⟩
  exact ⟨f, fun M U' y' o' s => aux_sym_5928 lv aux_sym_5791 aux_sym_6849 ch o f o' isOpen_univ trivial (· ∈ D.aux_sym_5807 M)
    (fun γ h => (((lv D M).1 γ).1 h).1) fun v aux_sym_6589 => let ⟨γ, a, w, b, e⟩ := s aux_sym_6589.2; ⟨γ, a, w, b, e.symm⟩⟩
theorem aux_lem_10766 (lv : F.aux_sym_3085) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_6849 : F.aux_sym_11004) (ch : AuxStruct23.auxDef_11976) (aux_sym_3939 : F.compactDef_3) : F.auxDef_1449 := by
  rintro D U y O o op ⟨x, aux_sym_8180, hx⟩
  by_contra ne
  have aux_sym_1524 : ∀ γ ∈ D.aux_sym_5807 3, auxDef_4889 D.L D.y₀ γ := fun γ h => (((lv D 3).1 γ).1 h).1
  obtain ⟨o', em⟩ := (aux_sym_5791 D U y o).1 x hx
  obtain ⟨γ, ⟨a, b⟩, c⟩ := aux_sym_5928 lv aux_sym_5791 aux_sym_6849 ch o (aux_sym_3939 D U y o).1 o' op aux_sym_8180
    (fun γ => γ ∈ D.aux_sym_5807 3 ∧ aux_sym_47 γ '' D.aux_sym_179 U y ≠ D.aux_sym_179 U y) (fun γ h => aux_sym_1524 γ h.1) fun v aux_sym_6589 => by
      rw [aux_eq_lem_15017 hx.2] at aux_sym_6589
      by_contra z
      refine ne ⟨v, aux_sym_6589.1, aux_sym_6589.2, fun γ a m => by_contra fun e => z ⟨γ⁻¹, ⟨inv_mem a, fun e' => e ?_⟩, _, m, ?_⟩⟩
      · conv_lhs => rw [← e', Set.image_image]
        simp only [← aux_sym_10662, mul_inv_cancel, aux_sym_324, Set.image_id']
      · rw [← aux_sym_10662, inv_mul_cancel, aux_sym_324]
  obtain ⟨t1, t2, aux_sym_9222⟩ := aux_sym_79 lv aux_sym_6849 (aux_sym_1524 γ a) o
  rw [t2] at b c
  have m := c (aux_mem_lem_1481 hx.1)
  obtain ⟨aux_sym_6212, e2⟩ := (aux_sym_5791 D _ _ t1).1 x m
  rw [← aux_eq_lem_15017 m.2] at b c
  exact b ((((aux_sym_5791 D U x o').2.1 _ aux_sym_6212 c).2 (by rw [e2, aux_sym_9222, em])).symm.trans (aux_eq_lem_15017 hx.2))
end aux_sym_122

end aux_sym_6671
