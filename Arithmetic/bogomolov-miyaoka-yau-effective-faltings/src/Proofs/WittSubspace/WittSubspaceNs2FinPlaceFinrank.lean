import Proofs.MatrixLinear.WittSubspaceNs2FinPlaceLe

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module CoreArithmeticNs3662 NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

def IsFinPlaceFinrankExistsPred8 : Prop := ∀ d J : ℕ, ∃ A : ℝ, 0 ≤ A ∧ IsMatrixLinearPropPred22 fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d →
  ∀ (P : WittSubspaceNs14 F) (X : Frame ArtinGaloisStruct462 K) (s r N g n₀ n₁ : ℕ) (b : Fin s → ArtinGaloisStruct462) (u : Fin r → Fin s → ArtinGaloisStruct462) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (S : Finset (FinitePlace F)) (κ : FinitePlace F → WittSubspaceNs18 g J), MatrixLinearStruct222 C X b N →
  MatrixLinearNs2602 F b u η → genus ArtinGaloisStruct462 K = g → 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, ∀ j, C.WittSubspaceNs42 F (e w j)) →
  CoreArithmeticNs236 F X b (convex_measure_le_of_zmod_lem n₀ n₁) e N B → (∀ l ∈ S, l N.factorial = 1 ∧ IsWittSubspaceExistsPred110 C X g l (κ l).ν (κ l).m) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    CoreArithmeticNs1004 g n₀ n₁ c q (A * (B + ∑ l ∈ S, val_iff_lem_8 l + IsSumLtPred F + 1)) ∧ ∀ l ∈ S, l q = l (P.π l) ∧ ∀ v, WittSubspaceWeightNs2 v l → ∀ k,
      CoreArithmeticNs156 v X b n₀ n₁ (matrix_linear_eq_lem_120 e (c k)) (up q) (κ l).ν u 0 (Real.log (v (up (P.π l / P.p l)))) ∧
        MatrixLinearReductionNs v X n₀ n₁ (matrix_linear_eq_lem_120 e (c k)) (up q) (κ l).ν (κ l).m 0

def IsFinPlaceFinrankExistsPred6 : Prop := ∀ d N₀ J : ℕ, ∃ A : ℝ, 0 ≤ A ∧ IsMatrixLinearPropPred22 fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d →
  ∀ (P : WittSubspaceNs14 F) (X : Frame ArtinGaloisStruct462 K) (s r g n₀ n₁ : ℕ) (b : Fin s → ArtinGaloisStruct462) (u : Fin r → Fin s → ArtinGaloisStruct462) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F → ℝ), MatrixLinearStruct222 C X b N₀ → MatrixLinearNs2602 F b u η → genus ArtinGaloisStruct462 K = g →
  2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, ∀ j, C.WittSubspaceNs42 F (e w j)) →
  CoreArithmeticNs236 F X b (convex_measure_le_of_zmod_lem n₀ n₁) e N₀ B → (∀ l, CoreArithmeticNs928 C X g l J (R l)) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    CoreArithmeticNs1004 g n₀ n₁ c q (A * (B + ht b + IsSumLtPred F + 1)) ∧ ∀ (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (l : FinitePlace F) (t : ℝ),
      IsNonarchimedean v → 0 < t → (∀ a : F, v (up a) = l a ^ t) →
        (2 * g - 2) * artin_galois_exists_lem_16 v b u r ≤ t * (R l * val_iff_lem_8 l + (2 * g - 2) * (P.matrix_linear_ne_zero_lem_412 l - Real.log (l N₀.factorial))) ∨
        v (N₀.factorial : ArtinGaloisStruct462) = 1 ∧ ∃ k, IsWittSubspaceExistsPred22 v X b n₀ n₁ (matrix_linear_eq_lem_120 e (c k)) (up q) J u
          (t * (R l * val_iff_lem_8 l + (2 * g - 2) * (P.matrix_linear_ne_zero_lem_412 l - Real.log (l N₀.factorial))))

theorem witt_subspace_prop_lem_996 (pl : WittSubspaceNs188) (V : Val.CoreArithmeticNs134) (hF : IsContMatrixAbsExistsPred2) (cg : IsFinPlaceLogNeZeroPred) (abs_lt_lem_418 : IsFinPlaceLePred4) (lm : IsFinPlaceLePred) :
    IsFinPlaceFinrankExistsPred8 := by
  intro d J
  obtain ⟨A, hA, hp⟩ := pl.patch d
  refine ⟨A * (J + 2), by positivity, ?_⟩
  intro F K _ _ _ _ _ _ n C hd P X s r N g n₀ n₁ b u η B e S ν h_step_hyp_59480 hmo hgen hg h₀ h₁ hodd log_height_finrank_le_lem_62 ⟨κ, hκ, h_step_hyp_27266, h_step_hyp_39124⟩ hS
  have hL := (pl.plain F).2.2.2.1
  have hB : 0 ≤ B := by simpa using h_step_hyp_27266 ∅
  have hn : 0 ≤ ∑ l ∈ S, val_iff_lem_8 l := Finset.sum_nonneg fun l _ => (P.fin_place_log_lt_lem l).le
  have matrix_eq_zero_lem_168 : 0 ≤ (J : ℝ) * (B + IsSumLtPred F + 1) := by positivity
  have hJ' : 0 ≤ (J : ℝ) * ∑ l ∈ S, val_iff_lem_8 l := by positivity
  have h4 : ∃ q : F, q ≠ 0 ∧ ht (fun _ : Fin g => up q) ≤ A * (J + 2) * (B + ∑ l ∈ S, val_iff_lem_8 l + IsSumLtPred F + 1) ∧
      ∀ l ∈ S, l q = l (P.π l) := by
    obtain ⟨z, hz, hz'⟩ := hp F hd Unit S (fun l _ => P.π l) val_iff_lem_8 fun l _ =>
      ⟨(P.fin_place_log_lt_lem l).le, fun _ => (P.core_arithmetic_eq_zero_lem_1046 l).le.trans (Real.one_le_exp (P.fin_place_log_lt_lem l).le)⟩
    have h_step_hyp_31188 : ht (fun x => up (z x)) ≤ A * (J + 2) * (B + ∑ l ∈ S, val_iff_lem_8 l + IsSumLtPred F + 1) := by
      refine hz'.trans ?_
      rw [Finset.sum_add_distrib, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hA
    have h5 : ∀ l ∈ S, l (z ()) = l (P.π l) := fun l hl => by
      have core_arithmetic_le_lem_1694 := hz l hl ()
      rw [← P.size] at core_arithmetic_le_lem_1694
      have y2 := l.add_le (z () - P.π l) (P.π l)
      have h_val_hyp_172 := l.add_le (z ()) (P.π l - z ())
      have IsWittSubspaceLtPred50 : l (P.π l - z ()) = l (z () - P.π l) := l.1.map_sub _ _
      rw [sub_add_cancel, max_eq_right core_arithmetic_le_lem_1694.le] at y2
      rw [add_sub_cancel, IsWittSubspaceLtPred50] at h_val_hyp_172
      exact le_antisymm y2 ((le_max_iff.1 h_val_hyp_172).resolve_right core_arithmetic_le_lem_1694.not_ge)
    by_cases h0 : z () = 0
    · refine ⟨1, one_ne_zero, (pl.part.1 _ _ _ _ fun j => by simp).2.trans h_step_hyp_31188, fun l hl => ?_⟩
      have := h5 l hl
      rw [h0, map_zero] at this
      exact (this.not_lt (P.nat_deg_exists_lem_2 l)).elim
    · exact ⟨z (), h0, (pl.part.1 Unit (Fin g) (fun x => up (z x)) (fun _ => up (z ()))
        fun j => .inr (.inr ⟨(), rfl⟩)).2.trans h_step_hyp_31188, h5⟩
  obtain ⟨q, hq, hq', hq''⟩ := h4
  have h1 : ∀ l, ∃ c₀ : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F, l ∈ S → (∀ w i j, l (c₀ w i j) ≤ Real.exp (κ l)) ∧
      ∀ c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
        (∀ w i j, l (c w i j - c₀ w i j) < Real.exp (-(κ l + (J + 1 : ℕ) * val_iff_lem_8 l))) →
          (∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, (c w).det ≠ 0) ∧ ∀ v β, WittSubspaceWeightNs2 v l → ⇑v = matrix_linear_le_lem_4 β →
            CoreArithmeticNs3170 β X b (convex_measure_le_of_zmod_lem n₀ n₁) (matrix_linear_eq_lem_120 e c) (ν l).ν ∧ MatrixLinearReductionNs v X n₀ n₁ (matrix_linear_eq_lem_120 e c) (up q) (ν l).ν (ν l).m 0 := fun l => by
    by_cases hl : l ∈ S
    swap
    · exact ⟨0, fun h => (hl h).elim⟩
    obtain ⟨v, t, core_arithmetic_eq_lem_15176, ht, ev, h_step_hyp_47996⟩ := h_step_hyp_39124 l (hS l hl).1
    obtain ⟨G, g1, g2⟩ := (hS l hl).2
    have coreArithmeticDef_2204 := abs_lt_lem_418 F K n C X s N g _ b l _ G h_step_hyp_59480 hgen hg (fun w => witt_subspace_le_lem_868 h₀ h₁) (hS l hl).1 g1
    obtain ⟨T, g1, -⟩ := g1
    obtain ⟨c₀, h, h'⟩ := lm F K n C X s g _ b l _ e G v t (κ l) h_step_hyp_59480.branch hgen hg (fun w => witt_subspace_le_lem_868 h₀ h₁)
      (by simp [convex_measure_le_of_zmod_lem]) log_height_finrank_le_lem_62 (fun w hw => (g1 w (witt_subspace_le_lem_868 h₀ h₁ hw)).2) coreArithmeticDef_2204 core_arithmetic_eq_lem_15176 ht ev h_step_hyp_47996
    have lq : l q < 1 := hq'' l hl ▸ P.core_arithmetic_eq_zero_lem_1046 l
    refine ⟨c₀, fun _ => ⟨h, fun c hc => ?_⟩⟩
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := h' c (q ^ (J + 1)) (by rw [map_pow]; exact pow_lt_one₀ (apply_nonneg _ _) lq J.succ_ne_zero)
      fun w _ i j => (mul_le_mul_of_nonneg_right (hc w i j).le (Real.exp_pos _).le).trans_eq (by
        rw [map_pow, hq'' l hl, P.size, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring)
    refine ⟨linear_recurrence_eq_lem_486, fun v β core_arithmetic_eq_lem_15176 hβ => ⟨linear_recurrence_eq_lem_500 v β core_arithmetic_eq_lem_15176 hβ, matrix_linear_prop_of_lin_indep_matrix_lem_2 core_arithmetic_eq_lem_15176.1 (b := b) ((core_arithmetic_eq_lem_15176.val_lt_of_irred_lem q).2 lq).le (ν l).combinatorics_graph_le_lem_680
      (((hF K X).1 g _ hgen hg (by omega)).2 _ (g1 _ (by omega)).1) (hβ ▸ (coreArithmeticDef_2204 v β core_arithmetic_eq_lem_15176 hβ).sum_ne_zero_of_abs_lem _ (by simp [convex_measure_le_of_zmod_lem]))
      (hβ ▸ (linear_recurrence_eq_lem_500 v β core_arithmetic_eq_lem_15176 hβ).sum_ne_zero_of_abs_lem _ (by simp [convex_measure_le_of_zmod_lem])) (by simpa only [map_pow] using linear_recurrence_eq_lem_320 v core_arithmetic_eq_lem_15176)
      (g2 n₀ n₁ h₀ h₁ hodd q v core_arithmetic_eq_lem_15176 lq (hq'' l hl ▸ P.top l))⟩⟩
  choose c₀ hc₀ using h1
  choose z hz hz' using fun w => hp F hd (Fin (dim g w) × Fin (dim g w)) S (fun l x => c₀ l w x.1 x.2)
    (fun l => κ l + (J + 1 : ℕ) * val_iff_lem_8 l) fun l hl => by
      have := mul_nonneg (J + 1).cast_nonneg (P.fin_place_log_lt_lem l).le
      exact ⟨add_nonneg (hκ l) this, fun x => ((hc₀ l hl).1 w _ _).trans (Real.exp_le_exp.2 (by linarith))⟩
  have h_step_hyp_31188 : ∀ w, ht (fun x => up (z w x)) ≤ A * (J + 2) * (B + ∑ l ∈ S, val_iff_lem_8 l + IsSumLtPred F + 1) := fun w => by
    have core_arithmetic_le_lem_1694 := h_step_hyp_27266 S
    refine (hz' w).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    push_cast
    exact mul_le_mul_of_nonneg_left (by nlinarith) hA
  rcases S.eq_empty_or_nonempty with rfl | ⟨l₀, hl₀⟩
  · exact ⟨fun _ _ => 1, q, ⟨hq, hq', fun _ w _ => ⟨by simp, fun i => (pl.part.1 _ _ _ _ fun j => by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]).2.trans (h_step_hyp_31188 w)⟩⟩, by simp⟩
  have h3 := fun l hl => (hc₀ l hl).2 (fun w => .of fun i j => z w (i, j)) fun w i j => hz w l hl (i, j)
  refine ⟨fun _ w => .of fun i j => z w (i, j), q, ⟨hq, hq', fun _ w hw => ⟨(h3 l₀ hl₀).1 w hw, fun i =>
    (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨(i, j), rfl⟩)).2.trans (h_step_hyp_31188 w)⟩⟩,
    fun l hl => ⟨hq'' l hl, fun v core_arithmetic_eq_lem_15176 k => ?_⟩⟩
  obtain ⟨β, hβ⟩ := V.val_fld_5240 ArtinGaloisStruct462 v (abs_sum_le_lem_98 core_arithmetic_eq_lem_15176.1)
  refine ⟨cg F K n C P X s r N g _ n₀ n₁ b u η _ q v β l h_step_hyp_59480 hmo (by omega) hodd core_arithmetic_eq_lem_15176 hβ hq
    (hq'' l hl ▸ P.core_arithmetic_eq_zero_lem_1046 l) (fun w hw j γ hγ => ?_) ((h3 l hl).2 v β core_arithmetic_eq_lem_15176 hβ).1, ((h3 l hl).2 v β core_arithmetic_eq_lem_15176 hβ).2⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_mul, C.mvpoly_poly_eq_lem_416, hγ, log_height_finrank_le_lem_62 w hw i γ hγ]

theorem witt_subspace_eq_lem_2236 (pl : WittSubspaceNs188) (mvpolyPolyDef_182 : WittSubspaceStruct314) (ce : IsFinPlaceFinrankExistsPred8) : IsFinPlaceFinrankExistsPred6 := by
  intro d N₀ J
  obtain ⟨A, hA, hce⟩ := ce d J
  choose Cb h_step_hyp_9860 h_step_hyp_23802 using fun s => mvpolyPolyDef_182.schemes_curves_prop_lem_1272 d s
  have hS : 0 ≤ ∑ s ∈ Finset.range (N₀ + 1), Cb s := Finset.sum_nonneg fun s _ => h_step_hyp_9860 s
  refine ⟨A * (∑ s ∈ Finset.range (N₀ + 1), Cb s + 1), by positivity, ?_⟩
  intro F K _ _ _ _ _ _ n C hd P X s r g n₀ n₁ b u η B e R h_step_hyp_59480 hmo hgen hg h₀ h₁ hodd log_height_finrank_le_lem_62 h_step_hyp_62602 hR
  obtain ⟨S₀, h_eq_hyp_2056, h_nat_deg_hyp_74⟩ := h_step_hyp_23802 s F hd b h_step_hyp_59480.points
  have hν : ∀ l, ∃ κ : WittSubspaceNs18 g J, R l < 2 * g - 2 → IsWittSubspaceExistsPred110 C X g l κ.ν κ.m ∧ κ.combinatorics_graph_le_lem_538 ≤ R l := fun l =>
    (hR l).elim (fun h => ⟨0, fun h' => (h'.not_ge h).elim⟩) fun ⟨κ, h⟩ => ⟨κ, fun _ => h⟩
  choose ν hν using hν
  obtain ⟨c, q, ⟨hq, hq', hc⟩, h_eq_hyp_6184⟩ := hce F K n C hd P X s r N₀ g n₀ n₁ b u η B e
    (S₀.filter fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1) ν h_step_hyp_59480 hmo hgen hg h₀ h₁ hodd log_height_finrank_le_lem_62 h_step_hyp_62602
    fun l hl => ⟨(Finset.mem_filter.1 hl).2.2, (hν l (Finset.mem_filter.1 hl).2.1).1⟩
  have hh : A * (B + ∑ l ∈ S₀.filter fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1, val_iff_lem_8 l + IsSumLtPred F + 1) ≤
      A * (∑ s ∈ Finset.range (N₀ + 1), Cb s + 1) * (B + ht b + IsSumLtPred F + 1) := by
    have polynomial_rings_eq_lem_496 : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
    have hL := (pl.plain F).2.2.2.1
    have hB : 0 ≤ B := by obtain ⟨κ, _, h, _⟩ := h_step_hyp_62602; simpa using h ∅
    have core_arithmetic_le_lem_1694 : Cb s ≤ ∑ s ∈ Finset.range (N₀ + 1), Cb s :=
      Finset.single_le_sum (fun s _ => h_step_hyp_9860 s) (Finset.mem_range.2 (by have := h_step_hyp_59480.le; omega))
    have y2 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset
      (fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1) S₀) fun l _ _ => (P.fin_place_log_lt_lem l).le).trans h_eq_hyp_2056
    have h_val_hyp_172 : Cb s * (ht b + 1) ≤ (∑ s ∈ Finset.range (N₀ + 1), Cb s) * (B + ht b + IsSumLtPred F + 1) :=
      mul_le_mul core_arithmetic_le_lem_1694 (by linarith) (by positivity) hS
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hA
  refine ⟨c, q, ⟨hq, hq'.trans hh, fun k w hw => ⟨(hc k w hw).1, fun i => ((hc k w hw).2 i).trans hh⟩⟩, ?_⟩
  clear hh hc hq' hce h_step_hyp_23802
  intro v l t core_arithmetic_eq_lem_15176 ht e
  have ha : WittSubspaceWeightNs2 v l := ⟨core_arithmetic_eq_lem_15176, t, ht, e⟩
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  obtain ⟨-, p1, p2⟩ := mvpolyPolyDef_182.pole v s r b u
  obtain ⟨p2, core_arithmetic_ne_zero_lem_70⟩ := p2 core_arithmetic_eq_lem_15176 _ (P.prime l).ne_zero (hmo.fin v core_arithmetic_eq_lem_15176 _ (P.prime l) (ha.witt_subspace_lt_lem_6 (P.lt l)))
  have hn := P.fin_place_log_lt_lem l
  have hr := P.log_le_of_fin_place_lem_4 l
  have val_fld_4070 : 0 < l (N₀.factorial : F) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 N₀.factorial_ne_zero)
  have hN1 : l (N₀.factorial : F) ≤ 1 := (ha.matrix_linear_le_lem_42 _).1 (by simpa using abs_sum_le_lem_98 core_arithmetic_eq_lem_15176 N₀.factorial)
  have hN := Real.log_nonpos val_fld_4070.le hN1
  have h_step_hyp_14068 : 0 ≤ R l * val_iff_lem_8 l := mul_nonneg ((hR l).elim hχ.trans fun ⟨κ, _, h⟩ => le_trans (add_nonneg
    (mul_nonneg hχ (sub_nonneg.2 κ.witt_subspace_le_lem_304)) (mul_nonneg zero_le_three κ.witt_subspace_le_lem_940)) h) hn.le
  have e1 : v (up (P.π l / P.p l)) = Real.exp (t * P.matrix_linear_ne_zero_lem_412 l) := by
    rw [e, WittSubspaceNs14.matrix_linear_ne_zero_lem_412, Real.rpow_def_of_pos (by rw [map_div₀]; exact div_pos (P.nat_deg_exists_lem_2 l) (P.convex_measure_lt_lem_2 l)), mul_comm]
  have all : artin_galois_exists_lem_16 v b u 1 ≤ t * (P.matrix_linear_ne_zero_lem_412 l + val_iff_lem_8 l) := by
    refine p1 _ (by positivity) fun a π => ?_
    have e2 : v (P.p l) = Real.exp (-(t * (P.matrix_linear_ne_zero_lem_412 l + val_iff_lem_8 l))) := by
      have := e (P.p l)
      rw [Real.rpow_def_of_pos (P.convex_measure_lt_lem_2 l), up, map_natCast (algebraMap F ArtinGaloisStruct462)] at this
      rw [this, P.fin_place_log_le_lem_2]; congr 1; ring
    have := core_arithmetic_ne_zero_lem_70 a π
    rw [map_mul, e2, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at this
    exact this
  have all' := mul_le_mul_of_nonneg_left (p2.trans all) hχ
  have matrix_linear_mem_lem_1776 := mul_nonneg ht.le (mul_nonneg hχ (neg_nonneg.2 hN))
  have matrix_linear_ne_zero_lem_38 := mul_nonneg ht.le h_step_hyp_14068
  by_cases c1 : R l < 2 * g - 2
  swap
  · have := not_lt.1 c1
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hn.le) ht.le
    exact .inl (by nlinarith)
  by_cases c2 : l (N₀.factorial : F) = 1
  swap
  · have h1 := Real.log_le_log val_fld_4070 (P.top l _ (hN1.lt_of_ne c2))
    rw [P.size, Real.log_exp] at h1
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hχ) ht.le
    exact .inl (by nlinarith)
  by_cases matrix_linear_eq_lem_12938 : l ∈ S₀
  swap
  · have h1 := h_nat_deg_hyp_74 l matrix_linear_eq_lem_12938 v ha
    have h2 := mvpolyPolyDef_182.unit F P s r b u η v l h_step_hyp_59480.points hmo ha h1
    have h3 : artin_galois_exists_lem_16 v b u r ≤ t * P.matrix_linear_ne_zero_lem_412 l := p2.trans (p1 _ (by positivity) fun a π => by
      by_cases hπ : π.1 = π.2
      · simp [convex_measure_le_lem_54, hπ, (Real.exp_pos _).le]
      · rw [convex_measure_le_lem_54, map_div₀, h1.2 _ _ hπ, div_one, ← e1, sub_eq_add_neg]
        exact (core_arithmetic_eq_lem_15176 _ _).trans (max_le (h2 a _) (by rw [v.map_neg]; exact h2 a _)))
    have := mul_le_mul_of_nonneg_left h3 hχ
    exact .inl (by nlinarith)
  obtain ⟨h1, h2⟩ := h_eq_hyp_6184 l (Finset.mem_filter.2 ⟨matrix_linear_eq_lem_12938, c1, c2⟩)
  obtain ⟨h3, h_eq_hyp_9622⟩ := h2 v ha ⟨0, by omega⟩
  rw [e1, Real.log_exp] at h3
  refine .inr ⟨ha.witt_subspace_eq_lem_4 c2, _, ν l, _, by positivity, h3, h_eq_hyp_9622, ?_⟩
  have h4 : tau_2 v (up q) = t * val_iff_lem_8 l := by
    rw [tau_2, e, h1, P.size, Real.log_rpow (Real.exp_pos _), Real.log_exp, mul_neg, neg_neg]
    exact max_eq_right (by positivity)
  have h5 := mul_le_mul_of_nonneg_right (hν l c1).2 (mul_pos ht hn).le
  have core_arithmetic_eq_lem_23628 := mul_nonneg (sub_nonneg.2 (ν l).witt_subspace_le_lem_304) (mul_pos ht hn).le
  have h7 := mul_le_mul_of_nonneg_left p2 hχ
  have h_dvd_hyp_98 : max (t * P.matrix_linear_ne_zero_lem_412 l) (artin_galois_exists_lem_16 v b u 1 - (ν l).α * (t * val_iff_lem_8 l)) ≤ t * P.matrix_linear_ne_zero_lem_412 l + (1 - (ν l).α) * (t * val_iff_lem_8 l) :=
    max_le (by linarith) (by linarith)
  have h_eq_hyp_32 := mul_le_mul_of_nonneg_left h_dvd_hyp_98 hχ
  rw [WittSubspaceNs18.combinatorics_graph_le_lem_538] at h5
  rw [h4]
  linarith

end Arithmetic2.Parshin.WittSubspaceNs2
