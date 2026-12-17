import Proofs.Matrix.MatrixComplexDeriv27
import Proofs.General.AuxModule159
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixSubgroupComplex12
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.V
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_6529.aux_sym_7990 aux_sym_9078.aux_sym_3096
open W (aux_sym_1372 aux_sym_816 auxDef_194 aux_sym_8415 matrixDef_334 AuxNs5263 aux_sym_5458 aux_sym_4831 aux_sym_2804 aux_sym_11009 aux_sym_995 auxDef_11092 AuxNs5355)
open aux_sym_10665 (aux_sym_364 aux_decl_156 auxDef_10560 aux_sym_4497)
def AuxNs3817 : Prop := auxDef_13748 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 16)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D => ∀ t z y k f (r ε : ℝ) (m : ℕ), aux_sym_10278.AuxNs262 D t z → y ∈ aux_sym_4831 D t → D.aux_sym_8435 f → (∀ x ∈ aux_sym_4831 D t, aux_sym_2804 D k f x ≤ 1) →
  c * aux_decl_452 D z y ≤ 1 → 0 < r → r ≤ 1 → (∀ x ∈ aux_sym_4831 D t, aux_sym_995 D r x z → aux_sym_2804 D k f x ≤ ε) →
    aux_sym_2804 D k f y ≤ 2 * (2 ^ (c * k) * ε) / r ^ m + 2 ^ (c * k) / 2 ^ m
theorem AuxNs3817.aux_sym_6542 : AuxNs3817  → aux_sym_8464  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs3817.coe : Coe (AuxNs3817 ) (aux_sym_8464 ) := ⟨AuxNs3817.aux_sym_6542⟩
theorem aux_lem_4712 (aux_sym_6806 : aux_sym_8323) (nm : AuxNs3008) (aux_sym_6458 : AuxNs2397) (aux_sym_9805 : normDef_20) : AuxNs3817 := fun n => by
  obtain ⟨⟨c₀, -, h0⟩, c₁, c1, h1⟩ := nm n, aux_sym_6458 n
  refine ⟨16 * c₁ + c₀, by omega, fun D hn t z y k f r ε m aux_sym_1850 hy hf b hc aux_sym_6612 r1 hε => ?_⟩
  obtain ⟨d, -, -, β, χ, ch⟩ := h1 D hn t z aux_sym_1850
  have aux_sym_7014 := aux_sym_1850.2.2.2
  have d0 : 0 ≤ aux_decl_452 D z y := aux_le_lem_9115 aux_sym_7014 _
  have d1 : c₁ * aux_decl_452 D z y ≤ (1 / 4) ^ 2 := by push_cast at hc; nlinarith [mul_nonneg c₀.cast_nonneg d0]
  obtain ⟨a, a1, rfl⟩ := ch.aux_sym_1139.2 y hy (by linarith)
  have p0 := (ch.pt 0 (Metric.mem_ball_self one_pos)).2.2
  simp only [ch.aux_sym_1139.1, zero_sub, norm_neg] at p0
  have a2 : ‖a‖ ≤ 1 / 4 := (le_abs_self _).trans (abs_le_of_sq_le_sq ((p0 a a1).1.trans d1) (by norm_num))
  have s1 : ∀ s : ℂ, ‖(4 * s) • a‖ ≤ ‖s‖ := fun s => by
    rw [norm_smul, norm_mul, Complex.norm_ofNat]; nlinarith [norm_nonneg s]
  have s2 : ∀ s ∈ Metric.ball (0 : ℂ) 1, (4 * s) • a ∈ Metric.ball (0 : Fin d → ℂ) 1 := fun s h =>
    mem_ball_zero_iff.2 ((s1 s).trans_lt (mem_ball_zero_iff.1 h))
  have aux_sym_7098 : ∀ ρ ≤ 1, ∀ s ∈ Metric.ball (0 : ℂ) ρ, aux_decl_452 D z (χ ((4 * s) • a)) ≤ ρ ^ 2 := fun ρ h s o =>
    (p0 _ (s2 s (Metric.ball_subset_ball h o))).2.trans (pow_le_pow_left₀ (norm_nonneg _) ((s1 s).trans (mem_ball_zero_iff.1 o).le) 2)
  have aux_sym_5811 : ∀ g, D.aux_sym_8435 g → DifferentiableOn ℂ (fun s : ℂ => g (χ ((4 * s) • a))) (Metric.ball 0 1) := fun g h => by
    obtain ⟨φ, h_step_7997, h_step_48764⟩ := ((aux_sym_6806 D z aux_sym_7014).1 g).1 h
    exact (h_step_7997.comp (f := fun s : ℂ => β ((4 * s) • a)) (by fun_prop) fun s o => ⟨_, (ch.pt _ (s2 s o)).1.1, (ch.pt _ (s2 s o)).2.1⟩).congr
      fun s o => (h_step_48764 _ (ch.pt _ (s2 s o)).1.1).trans (congrArg φ (ch.pt _ (s2 s o)).2.1)
  have q : ∀ s ∈ Metric.ball (0 : ℂ) 1, aux_sym_2804 D k f (χ ((4 * s) • a)) ≤ ‖aux_sym_3836 D k f z (χ ((4 * s) • a))‖ ∧
      ‖aux_sym_3836 D k f z (χ ((4 * s) • a))‖ ≤ 2 ^ ((16 * c₁ + c₀) * k) * aux_sym_2804 D k f (χ ((4 * s) • a)) := fun s o => by
    have x1 := (ch.pt _ (s2 s o)).1.1
    have aux_sym_9368 := aux_sym_7098 1 le_rfl s o
    generalize χ ((4 * s) • a) = x at *
    have aux_sym_9616 : 0 ≤ aux_decl_452 D z x := aux_le_lem_9115 aux_sym_7014 _
    obtain ⟨n1, aux_sym_6544, aux_sym_1186, -⟩ := h0 D hn x x1 z aux_sym_7014
    have aux_sym_9071 : aux_sym_7793 D x z ^ k ≤ 1 := pow_le_one₀ n1.le ((le_mul_of_one_le_right n1.le (le_add_of_nonneg_right (by positivity))).trans aux_sym_6544)
    have aux_sym_9878 : 1 ≤ 2 ^ (16 * c₁ + c₀) * aux_sym_7793 D x z := aux_sym_1186.trans ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_pow_right₀ one_le_two (by omega))) n1.le))
    have aux_sym_6223 := one_le_pow₀ (n := k) aux_sym_9878
    have aux_sym_9923 : aux_sym_7793 D x z ^ k ≤ √(aux_sym_7793 D x z ^ k) := (Real.le_sqrt' (pow_pos n1 k)).2 (by nlinarith [pow_pos n1 k])
    rw [mul_pow, ← pow_mul] at aux_sym_6223
    rw [complex_norm_eq_lem_56 D k f x z ((aux_sym_6806 D z aux_sym_7014).2.2.1 x x1).2.1 (norm_pos_iff.2 ((aux_sym_6806 D z aux_sym_7014).2.2.1 z aux_sym_7014).2.1), mul_left_comm]
    exact ⟨mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 aux_sym_9071), le_mul_of_one_le_right (norm_nonneg _) (aux_sym_6223.trans (by gcongr))⟩
  have := (q (1 / 4) (by norm_num)).1.trans (aux_sym_9805 m (fun s => aux_sym_3836 D k f z (χ ((4 * s) • a))) r _ _
    (((aux_sym_5811 f hf).mul ((aux_sym_5811 _ (of_complex_lem_568 D (aux_sym_10665.aux_sym_6806 D z))).pow k)).div_const _) aux_sym_6612 r1
    (fun s o => (q s o).2.trans (mul_le_of_le_one_right (by positivity) (b _ (ch.pt _ (s2 s o)).1)))
    (fun s o => (q s (Metric.ball_subset_ball r1 o)).2.trans (mul_le_mul_of_nonneg_left (hε _ (ch.pt _ (s2 s (Metric.ball_subset_ball r1 o))).1
      ⟨(ch.pt _ (s2 s (Metric.ball_subset_ball r1 o))).1.1, aux_sym_7098 r r1 s o⟩) (by positivity))) (1 / 4) (by norm_num))
  rwa [mul_one_div_cancel (by norm_num : (4 : ℂ) ≠ 0), one_smul] at this
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 1000000 in
theorem aux_lem_25586 (cn : auxDef_10560) (aux_sym_6806 : aux_sym_8323) (nm : AuxNs3008) (aux_sym_6458 : AuxNs2397) (aux_sym_9805 : normDef_20) (aux_sym_4473 : AuxNs2640) (aux_sym_4293 : AuxNs3929) (dec : AuxNs5200) (aux_sym_10973 : AuxNs5355) (aux_sym_8905 : AuxNs2434)
    (aux_sym_4037 : AuxNs6652) (aux_sym_3217 : AuxNs5313) : AuxNs2645 := fun D₀ y₀ t₀ C₀ n => by
  classical
  obtain ⟨⟨aux_sym_519, _, -, hB⟩, ⟨cN, _, -, hN⟩, ⟨aux_sym_10316, hD⟩, ⟨aux_sym_6769, hC⟩, ⟨aux_sym_6792, hP⟩, ⟨aux_sym_9065, hL⟩, ⟨h_step_42461, -, hO⟩, h_step_24890, -, hU⟩ :=
    aux_sym_3217 D₀ y₀ t₀ C₀ n, aux_sym_4037 D₀ y₀ t₀ C₀ n, dec n, aux_sym_4293 n, aux_lem_1724 aux_sym_8905 n, aux_sym_10973 n, aux_lem_4712 aux_sym_6806 nm aux_sym_6458 aux_sym_9805 n, nm n
  obtain ⟨c₁, p1⟩ : aux_sym_4729.aux_sym_10314.aux_sym_5800 fun W => (W + (W ^ cN * 2 ^ h_step_24890 + W ^ aux_sym_519)) ^ aux_sym_6792 + W := .aux_decl_157 <| show aux_sym_5800 _ from by
    repeat first | exact aux_sym_5800.const _ | exact aux_sym_5800.aux_decl_6 | apply aux_sym_5800.add | apply aux_sym_5800.mul | apply aux_sym_5800.pow
  obtain ⟨a, p2⟩ : aux_sym_4729.aux_sym_10314.aux_sym_5800 fun W => (aux_sym_9065 * W + 1) * ((W + 1 + (W ^ aux_sym_519 + W ^ cN + h_step_42461 + 1)) ^ aux_sym_6769 + 3) ^ aux_sym_6792 + (W + (W + 1 + W ^ aux_sym_519) ^ aux_sym_10316) := .aux_decl_157 <| show aux_sym_5800 _ from by
    repeat first | exact aux_sym_5800.const _ | exact aux_sym_5800.aux_decl_6 | apply aux_sym_5800.add | apply aux_sym_5800.mul | apply aux_sym_5800.pow
  obtain ⟨c₂, aux_sym_838⟩ : aux_sym_4729.aux_sym_10314.aux_sym_5800 fun M => (3 * M * a + 1) * (h_step_42461 * M + 3 * M * a * (cN * M) + 2 + 1) := .aux_decl_157 <| show aux_sym_5800 _ from by
    repeat first | exact aux_sym_5800.const _ | exact aux_sym_5800.aux_decl_6 | apply aux_sym_5800.add | apply aux_sym_5800.mul | apply aux_sym_5800.pow
  refine ⟨c₁ + c₂, (), trivial, fun D ι X t s hn b E B k₀ hk => ?_⟩
  have hX := b.2.2.2.2.1
  replace hk := (p1 _ (by omega)).trans ((Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)).trans hk)
  dsimp only at hk
  obtain ⟨-, aux_sym_3389, -, aux_sym_8407⟩ := hB D ι X t s hn b E
  obtain ⟨B', eB⟩ : ∃ B', B' = (X + B + 2) ^ aux_sym_519 + (X + 2) ^ cN + h_step_42461 + 1 := ⟨_, rfl⟩
  obtain ⟨S, s1, s2⟩ := hC D X hn s hX _ 1 B' (aux_sym_5190 D)
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939⟩ := hP D X hn s hX ((X + 2) ^ cN * 2 ^ h_step_24890 + (X + 2) ^ aux_sym_519) k₀ ((insert (aux_sym_816 ι y₀) (S.image (·.2))).filter
    (AuxNs5263 D _)) (fun y m => (Finset.mem_filter.1 m).2) ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_right _ _).trans hk))
  have aux_sym_7098 := (Finset.card_filter_le (insert (aux_sym_816 ι y₀) (S.image (·.2))) (AuxNs5263 D ((X + 2) ^ cN * 2 ^ h_step_24890 + (X + 2) ^ aux_sym_519))).trans
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans s1)))
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image] at aux_sym_10939
  generalize Finset.card _ = N at aux_sym_10939 aux_sym_7098
  refine ⟨u, ⟨u1, _, aux_sym_3389.1, aux_sym_4572 (aux_sym_10939 _ ⟨.inl rfl, aux_lem_18024 aux_sym_3389 (by omega)⟩)⟩, aux_sym_8753, fun Γ Y k f C i l L aux_sym_4565 h => ?_⟩
  obtain ⟨aux_sym_7635, aux_sym_4725, aux_sym_5959⟩ := (aux_sym_8407 i).2.2.2.2 B l aux_sym_4565
  refine ⟨aux_sym_2926 cn aux_sym_6806 nm aux_sym_4473 aux_sym_4293 dec s L aux_sym_7635 aux_sym_5959 h (by omega) u1 aux_sym_8753, fun aux_sym_5270 hC => ?_⟩
  rcases le_or_gt C 0 with C0 | C0
  · obtain ⟨_, y, m, -⟩ := hC.nonempty
    exact ⟨y, m, C0.trans (mul_nonneg (Real.exp_pos _).le (le_of_complex_lem_89 _ _ _ _))⟩
  obtain ⟨g1, x, x1, aux_sym_9368⟩ := complex_le_lem hC C0
  have g := of_complex_lem_169 h ((C⁻¹ : ℝ) : ℂ)
  have aux_sym_5344 := of_not_not fun n => ((hD D X hn s hX Γ Y l _ k 1 _ L aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_5270 g g1 x x1 n).trans aux_sym_8482).not_gt aux_sym_9368
  obtain ⟨y, aux_sym_2778, y2, h_step_28263⟩ := hN D ι X t s hn b E B _ k _ aux_sym_5270 g.1.1 i l aux_sym_4565 x x1 g1 aux_sym_5344
  obtain ⟨γ, h_step_37974, p, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620⟩ := s2 l y aux_sym_7635 (aux_lem_9774 aux_sym_5959 (by omega)) aux_sym_2778.2 (aux_lem_18024 y2 (by omega))
  have h_step_44019 := (D.aux_sym_5807 3).inv_mem h_step_37974
  have aux_sym_7014 := aux_lem_23017 h_step_44019 (aux_eq_lem_16500 aux_sym_1492) ⟨aux_sym_9620.1, aux_sym_4257⟩
  have aux_sym_619 : h_step_42461 * aux_decl_452 D (aux_sym_47 γ⁻¹ p.2) y ≤ 1 := by
    rw [((aux_sym_6806 D _ aux_sym_7014.1).2.2.1 y aux_sym_2778.1).2.2.1, ← aux_eq_lem_4767 h_step_37974, ← aux_sym_10665.P.aux_sym_10662, mul_inv_cancel, aux_sym_10665.P.aux_sym_324]
    refine (mul_le_mul_of_nonneg_left aux_sym_9620.2 h_step_42461.cast_nonneg).trans ?_
    rw [_root_.one_div_pow, mul_one_div]
    exact div_le_one_of_le₀ (by exact_mod_cast (show h_step_42461 ≤ B' by omega).trans (Nat.le_self_pow two_ne_zero _)) (by positivity)
  have aux_sym_2634 := aux_sym_10939 p.2 ⟨.inr ⟨p, aux_sym_1323, rfl⟩, aux_lem_18024 (T := (X + 2) ^ cN * 2 ^ h_step_24890) ⟨aux_sym_9620.1, fun v o => ((aux_lem_12720 h_step_37974 y2).2 v o).trans (by
    have w := (hU D hn _ (aux_sym_9938 (aux_decl_416 h_step_37974) aux_sym_2778.1) _ aux_sym_9620.1).2.2.2.1 (aux_sym_8218 (aux_sym_7755 v))
    have aux_sym_3055 := aux_lem_10156 aux_sym_9620
    have aux_sym_2416 := aux_le_lem_9115 aux_sym_9620.1 (aux_sym_8218 (aux_sym_7755 v))
    rw [((aux_sym_6806 D _ aux_sym_9620.1).2.2.1 _ (aux_sym_9938 (aux_decl_416 h_step_37974) aux_sym_2778.1)).2.2.1] at w
    rw [Nat.cast_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (w.trans (mul_le_mul_of_nonneg_right ?_ aux_sym_2416)) (Nat.cast_nonneg _)
    push_cast
    gcongr)⟩ (by omega)⟩
  rw [← aux_eq_lem_3502 cn h_step_44019 aux_sym_9620.1 (eq_of_subgroup_complex_lem_7 u1 h_step_44019 aux_sym_9620.1)] at aux_sym_2634
  generalize aux_sym_47 γ⁻¹ p.2 = z at aux_sym_7014 aux_sym_619 aux_sym_2634
  obtain ⟨M, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185⟩ := aux_sym_10243 X Y B k k₀ (by omega)
  have hW := (p2 _ (by omega)).trans (Nat.pow_le_pow_left aux_sym_3185 a)
  have hM := aux_sym_838 M m1
  rw [← pow_mul] at hW
  dsimp only at hW hM
  generalize 3 * M * a = J at hW hM
  have r1 := Nat.pow_le_pow_left (show X + B + 2 ≤ X + Y + B + k + k₀ + 2 by omega) aux_sym_519
  have r2 := Nat.pow_le_pow_left (show X + 2 ≤ X + Y + B + k + k₀ + 2 by omega) cN
  have aux_sym_1252 : (aux_sym_9065 * k₀ + 1) * (N + 2) ^ aux_sym_6792 ≤ 2 ^ J := le_trans (Nat.mul_le_mul (by gcongr; omega) (Nat.pow_le_pow_left
    (Nat.add_le_add_right (aux_sym_7098.trans (Nat.succ_le_succ (Nat.pow_le_pow_left (by omega) _))) 2) _)) ((Nat.le_add_right _ _).trans hW)
  have aux_sym_8663 : X + 2 + (X + Y + (X + B + 2) ^ aux_sym_519 + k + 1 + 2) ^ aux_sym_10316 ≤ 2 ^ J :=
    le_trans (Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _)) ((Nat.le_add_left _ _).trans hW)
  generalize (X + Y + (X + B + 2) ^ aux_sym_519 + k + 1 + 2) ^ aux_sym_10316 = Z at aux_sym_8663 h_step_28263
  generalize (N + 2) ^ aux_sym_6792 = H at aux_sym_1252 aux_sym_2634
  obtain ⟨m, em⟩ : ∃ m, m = h_step_42461 * k + J * (cN * k) + 2 := ⟨_, rfl⟩
  have aux_sym_1726 : (2 : ℝ) ^ ((J + 1) * (m + 1)) ≤ Real.exp ((k₀ + k + Real.log (B + Y + 2) + 2) ^ (c₁ + c₂)) := by
    refine (pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) _).trans ((Real.exp_one_pow _).trans_le
      (Real.exp_le_exp.2 (le_trans ?_ (pow_le_pow_left₀ M.cast_nonneg aux_sym_9946 _))))
    exact_mod_cast le_trans (by rw [em]; gcongr) (hM.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)))
  have aux_sym_9284 : (0 : ℝ) < 2 ^ J := by positivity
  by_contra! H
  have := hO D hn _ z y k _ (1 / 2 ^ J) (1 / (2 * 2 ^ m * (2 ^ J) ^ m)) m ⟨aux_sym_5026 aux_sym_7635, aux_eq_lem_11270 aux_sym_4725, aux_sym_7014.2, aux_sym_7014.1⟩ aux_sym_2778 g.1.1 g1 aux_sym_619 (by positivity)
    ((div_le_one aux_sym_9284).2 (one_le_pow₀ one_le_two)) fun x x1 aux_sym_9368 => by
      have v1 := (abs_le.1 (hL D hn _ _ _ _ (aux_sym_5026 aux_sym_7635) (aux_eq_lem_11270 aux_sym_4725) u1.1.1 (by omega) (by positivity) (fun y m => aux_sym_8753 y m.1) x x1 z aux_sym_7014 aux_sym_9368)).1
      have v2 := (mul_le_mul_of_nonneg_right aux_sym_1726 (le_of_complex_lem_89 _ _ _ _)).trans_lt (H x x1)
      have v3 : ((aux_sym_9065 : ℝ) * k₀ + 1) * 1 ≤ 2 ^ J * aux_sym_2804 D k₀ u z := (mul_le_mul_of_nonneg_left aux_sym_2634 (by positivity)).trans
        ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_1252) (le_of_complex_lem_89 _ _ _ _)))
      have aux_sym_5719 := mul_le_mul_of_nonneg_left v1 aux_sym_9284.le
      rw [mul_neg, mul_one_div, mul_div_cancel₀ _ aux_sym_9284.ne', mul_sub] at aux_sym_5719
      have aux_sym_3314 := mul_le_mul_of_nonneg_right (show 1 ≤ 2 ^ J * aux_sym_2804 D k₀ u x by linarith) (le_of_complex_lem_89 D k f x)
      rw [complex_eq_lem_448 C0, div_le_div_iff₀ C0 (by positivity), one_mul]
      refine le_trans ?_ v2.le
      rw [eq_of_complex_lem_434, show ∀ a b : ℝ, 2 ^ ((J + 1) * (m + 1)) * (a * b) = 2 ^ J * a * b * (2 * 2 ^ m * (2 ^ J) ^ m) from fun a b => by ring]
      gcongr
      linarith
  have e : (2 : ℝ) ^ m = 2 ^ (h_step_42461 * k) * (2 ^ J) ^ (cN * k) * 4 := by rw [em]; ring
  refine (aux_sym_9368.trans_le (h_step_28263.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (b := 2 ^ J) ?_ _) this (le_of_complex_lem_89 _ _ _ _)
    (by positivity)))).ne' ?_
  · exact_mod_cast le_trans (by omega) aux_sym_8663
  · rw [e, _root_.one_div_pow]
    field_simp
    norm_num
end aux_sym_6671.aux_sym_6529.V
