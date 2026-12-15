import Proofs.CoreArithmetic.CoreArithmeticNs4020DefsMatrixLinearNs1420Part2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908

namespace CoreArithmeticWordNs

section Word
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs] {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n C₀ : ℕ}

theorem abs_sum_exists_of_deg_lem (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀) (c : ℕ) [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)]
    (h_le_hyp_4588 : 36 * c + 183 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) : ∃ C' : ℕ, C' = 36 * c + 183 ∧
        (∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8,
    ∀ (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) {q q' : ℕ} (B : Box q q') (z : A.M.F) (R D : ℝ)
        (coeff_exists_lem_24 : ∀ p, (𝒮 p).W.M.F)
    (θ : ℝ≥0), 2 ≤ q → 2 ≤ q' → Real.log q + Real.log q' ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X B.Y) (coeff_exists_lem_24 p)) → (θ : ℝ) ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2) (3 * D + s.lam ^ C') ∧
        ConvexMeasureNs2124 (s.convexMeasureDef_126 c) fun p =>
      dist (B.g 6 • A.primeDef_126 p.1 w) ((𝒮 p).convexMeasureDef_4 (absDef_484 B.MatrixLinearNs2568 (IsZmodLePred10 θ B (coeff_exists_lem_24 p)))) ≤
          3 * dist (A.primeDef_126 p.1 z) ((𝒮 p).convexMeasureDef_4 (coeff_exists_lem_24 p)) + 20 ∧
        norm_integral_eq_of_measurable_lem (absDef_564 (IsZmodLePred10 θ B (coeff_exists_lem_24 p))) ≤ 3 * dist (A.primeDef_126 p.1 z) ((𝒮 p).convexMeasureDef_4 (coeff_exists_lem_24 p)) + 20) := by
  obtain ⟨C₁, h_step_hyp_24334, pre⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_prop_of_sum_lem_22 hA h₀ (c + 3)
      (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  obtain ⟨C₂, h_step_hyp_6592, proj⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_98 (n := n) hA h₀ (c + 3)
      (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  set m := C₁ + C₂
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [pre,
    proj,
    Arithmetic2.ConvexMeasureBoxNs.core_arithmetic_eq_of_prime_lem_4 (n := n) hA h₀ (c + 3) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_136 h₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 18 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3816 1 2 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 3 m (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 2 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_106 5 0 c (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_288]
    with s pre proj core_arithmetic_eq_of_prime_lem_4 computable_eq_lem_80 hl IsMatrixLinearExistsPred212 ht hm matrix_eq_zero_lem_168 small
        ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D coeff_exists_lem_24 θ hq hq' artinGaloisDef_934 hz hR hD fix hθ
  clear h_le_hyp_4588 h_step_hyp_24334 h_step_hyp_6592
  have h1 : 1 ≤ s.lam := by linarith
  have tensorPower : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have h_le_hyp_8912 : s.convexMeasureDef_126 (c + 3) ≤ 1 := by simpa [Sc.convexMeasureDef_126] using anti (Nat.zero_le (c + 3))
  have h_step_hyp_36 : 5 * s.convexMeasureDef_126 (c + 3) ≤ s.convexMeasureDef_126 c := by
    rw [pow_zero, mul_one] at small
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₂ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨tensorPower (by omega), tensorPower (by omega), by positivity⟩
  have low : 18 ≤ s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 :=
      hl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  have range : 3 * R + 3 * s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 ≤ s.lam ^ (c + 3) := by
    nlinarith [step c, step (c + 2), tensorPower (show c + 1 ≤ c + 2 by omega), tensorPower (show 2 ≤ c + 2 by omega),
      mul_le_mul_of_nonneg_left IsMatrixLinearExistsPred212 (show 0 ≤ s.lam by linarith),
          pow_nonneg (show 0 ≤ s.lam by linarith) c]
  have height : 3 * D + 3 * s.lam ^ m ≤ 2 * s.J ^ 2 := by nlinarith
  rw [← Lift.log_eq_lem_14 B hq hq'] at artinGaloisDef_934
  obtain ⟨v, h_step_hyp_45582, -, h_step_hyp_32020⟩ := pre (fun i => B.g (convexMeasureDef_106 i) • z) R D B.I θ (fun _ => hz.g hA _)
    (hR.trans (tensorPower (by omega))) hD artinGaloisDef_934 hθ
  obtain ⟨u, h_step_hyp_20952, -, h_step_hyp_59126⟩ := proj 𝒮 (IsPrimeLePred116 B.I) v _ _ (fun p => IsConvexMeasureExistsPred82 p.1 (fun i => (convexMeasureDef_106 i : ℤ))
    (fun i => B.g (convexMeasureDef_106 i) • coeff_exists_lem_24 p) 6 ⊞₂ θ • convexMeasureDef_424 (𝒮 p).W B.I) (discr_measurable_eq_lem _).1 h_step_hyp_45582 (by linarith)
        (by linarith)
  have h_step_hyp_20584 : Loc B.MatrixLinearNs2568 := Loc.convex_measure_eq_lem_1760 ⟨_, zmod_le_lem_72 q B.val_fld_4726⟩ _
  obtain ⟨w, h_step_hyp_57076, -, h_step_hyp_51234⟩ := proj 𝒮 B.MatrixLinearNs2568 u _ _ (fun p => IsZmodLePred10 θ B (coeff_exists_lem_24 p)) h_step_hyp_20584 h_step_hyp_20952 (by linarith)
      (by linarith)
  have h_eq_hyp_7520 := core_arithmetic_eq_of_prime_lem_4 𝒮 u _ _ (fun p => IsZmodLePred10 θ B (coeff_exists_lem_24 p)) h_step_hyp_20952 (by linarith) (by linarith)
  refine ⟨(B.g 6)⁻¹ • w, (h_step_hyp_57076.g hA _).mono (by linarith) (by linarith [step m]),
    (((h_step_hyp_32020.core_arithmetic_eq_lem_264 h_step_hyp_59126).core_arithmetic_eq_lem_264 h_step_hyp_51234).core_arithmetic_eq_lem_264 h_eq_hyp_7520).mono (by linarith [pos (c + 3)]) ?_⟩
  rintro p ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
  have h₁ := h₁ fun i => (𝒮 p).convexMeasureDef_4 (B.g (convexMeasureDef_106 i) • coeff_exists_lem_24 p)
  rw [← Lift.convex_measure_eq_lem_5104 B hq hq' (computable_eq_lem_80 p) _ (fix p), ConvexMeasureIncNs.convex_measure_eq_lem_510, ConvexMeasureIncNs.convex_measure_eq_zero_lem_566, ConvexMeasureIncNs.abs_mem_lem_372,
    ConvexMeasureIncNs.convex_measure_eq_of_inj_zmod_lem_4 _ (inj_zmod_mem_lem (computable_eq_lem_80 p))] at h₂
  have convexMeasureDef_462 : ∀ g : convexMeasureDef_312, dist (A.primeDef_126 p.1 (g • z)) ((𝒮 p).convexMeasureDef_4 (g • coeff_exists_lem_24 p)) =
      dist (A.primeDef_126 p.1 z) ((𝒮 p).convexMeasureDef_4 (coeff_exists_lem_24 p)) :=
    fun g => by rw [convex_measure_eq_lem_3732, ConvexMeasureIncNs.convex_measure_eq_lem_6066, _root_.dist_smul]
  simp only [convexMeasureDef_462, Fin.sum_univ_three] at h₁
  have h₂ := h₂.trans (add_le_add_left h₁ _)
  rw [convex_measure_eq_lem_3732, smul_inv_smul]
  exact ⟨by linarith, by linarith [pos (c + 3)]⟩
end Word

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {s : Sc} {n : ℕ}

omit [Fact p.Prime] in
theorem core_arithmetic_eq_of_zmod_lem_36 {m : ℕ} (h : m ≤ n) (E₁ E₂ : towerBound → ZMod (p ^ n)) (c : ℤ) :
    zmodZmodDef p m ∘ mvpolyPolyDef_42 E₁ E₂ c = mvpolyPolyDef_42 (zmodZmodDef p m ∘ E₁) (zmodZmodDef p m ∘ E₂) c := by
  have hr : ∀ x : ZMod (p ^ n), zmodZmodDef p m x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) x :=
      fun x => by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, zmodZmodDef]
  funext ω
  simp only [Function.comp, mvpolyPolyDef_42, hr, map_add, map_mul, map_intCast]

theorem core_arithmetic_ne_of_zmod_lem_2 {m : ℕ} [NeZero m] {E : towerBound → ZMod m} {V : towerBound → ℤ} (hE : Loc E) (hV : Loc V)
    (g : convexMeasureDef_312) :
    card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 g E ω ≠ matrixLinearDef_666 m (convex_measure_eq_lem_1760 g V) ω) = card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 m V ω) :=
  convex_measure_eq_lem_3330 g (ConvexMeasureNs72.convex_measure_eq_lem_6678 hE hV fun e v => e ≠ (v : ZMod m))

theorem convex_measure_le_of_zmod_lem_92 (h_step_hyp_6368 : CoreArithmeticNs2856) {CoreArithmeticNs632 : primeZmodDef_40 p} {lam η : ℝ}
    (S : ConvexMeasureIncNs CoreArithmeticNs632 n lam η) {m : ℕ}
    [NeZero m] {X : towerBound → ZMod m} (hX : MatrixLinearNs1134 X) {i : ℕ} (hi : i ≤ n) {x : ConvexMeasureNs1340 S.W i} (hx : Eqv x)
    {E₀ : towerBound → ZMod (p ^ n)} (h₀ : ConvexMeasureNs1482 s E₀ (core_arithmetic_iff_lem_206 X)) (r : CoreArithmeticNs632.M.F) (e : ℝ) : ∃ a : S.W.M.F, ConvexMeasureConeNs2 X a ∧
      ((∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 X) → dist r (S.convexMeasureDef_4 (x.up n E)) ≤ e) → dist r (S.convexMeasureDef_4 a) ≤ e) := by
  have ex : Eqv fun F : towerBound → ZMod (p ^ n) => x (zmodZmodDef p i ∘ F) := hx.comp (inj_zmod_eq_lem_18 hi)
  refine ⟨absDef_484 X (x.up n E₀), convex_measure_le_lem_1530 _ _, fun H => h_step_hyp_6368 S hX.1 h₀.1.1 (ex.polynomial_rings_exists_lem h₀.1) fun g hg => ?_⟩
  rw [ex g E₀ h₀.1]
  exact H _ (convex_measure_prop_of_zmod_lem_8 h₀ hX.1 (zmod_eq_lem_934 X) hg)

variable {W : primeZmodDef_40 p} [W.IsDense] {q q' : ℕ} [NeZero q] [NeZero q']

omit [W.IsDense] in
theorem core_arithmetic_prop_of_zmod_lem_24 {j : ℕ} {y : ConvexMeasureNs1340 W (j + 1)} {y' : ConvexMeasureNs1340 W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : towerBound → ZMod (p ^ (j + 1))} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E₂)) (v : Fin 3) :
    ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E E₂) (y (mvpolyPolyDef_42 E E₂ ((convexMeasureDef_106 v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂) :=
  convex_measure_eq_lem_178 ((hy.polynomial_rings_exists_lem (convex_measure_eq_lem_7176 hE _).computable_eq_lem_10).mono fun ω ω' h => by
      simp only [mvpolyPolyDef_42, Prod.mk.injEq] at h ⊢
      rw [h.1, h.2])
    (((hy'.comp (inj_zmod_eq_lem_18 (Nat.le_succ j))).polynomial_rings_exists_lem hE.snd).mono (ConvexMeasureNs506.inj_eq_lem_156 _ _))

theorem core_arithmetic_eq_of_zmod_lem_114 (hp : 7 ≤ p) {j : ℕ} (θ : ℝ≥0) {y : ConvexMeasureNs1340 W (j + 1)} {y' : ConvexMeasureNs1340 W j} (hy : Eqv y)
    (hy' : Eqv y')
    {E E₂ : towerBound → ZMod (p ^ (j + 1))} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E₂)) (g : convexMeasureDef_312) :
    g • zmodDef_208 θ y y' E E₂ = zmodDef_208 θ y y' (convex_measure_eq_lem_1760 g E) (convex_measure_eq_lem_1760 g E₂) := by
  rw [zmodDef_208, zmodDef_208, convex_measure_eq_lem_4742 hp hE.1 (core_arithmetic_prop_of_zmod_lem_24 hy hy' hE) θ g]
  congr 1
  funext v
  rw [convex_measure_eq_lem_3814, hy g _ (convex_measure_eq_lem_7176 hE _).computable_eq_lem_10, (hy'.comp (inj_zmod_eq_lem_18 (Nat.le_succ j))) g _ hE.snd]
  rfl

theorem polynomial_rings_prop_of_mvpoly_poly_lem_470 (h_step_hyp_1422 : CoreArithmeticStruct290) (B : Box q q') (hs : ConvexMeasureNs2232 s (p ^ n) q q')
    (hp : 7 ≤ p) {j : ℕ}
    (hj : j < n) {θ : ℝ≥0} {y : ConvexMeasureNs1340 W (j + 1)} {y' : ConvexMeasureNs1340 W j} (hy : Eqv y) (hy' : Eqv y')
    {a a' : W.M.F} {e : ℝ}
    (ha : ∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.X) → dist a (y.up n E) ≤ 2 * e)
    (ha' : ∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.Y) → dist a' (y'.up n E) ≤ 2 * e)
    (matrix_eq_lem_2288 : ConvexMeasureConeNs2 B.X a) (hfa' : ConvexMeasureConeNs2 B.Y a') {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E)
    (h_step_hyp_42726 : card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 B.MatrixLinearNs2568) ω) ≤ s.J⁻¹ ^ 4 / 2) :
    ∃ (g : convexMeasureDef_312) (E₂ : towerBound → ZMod (p ^ n)), convex_measure_eq_lem_1760 g B.MatrixLinearNs2568 = B.MatrixLinearNs2568 ∧ MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g E) E₂) ∧
      Indep B.Y (mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g E) B.MatrixLinearNs2568) ∧ Indep E₂ (mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g E) B.MatrixLinearNs2568) ∧
      dist (IsZmodLePred10 θ B (a ⊞₂ a')) (zmodDef_208 θ y y' (zmodZmodDef p (j + 1) ∘ convex_measure_eq_lem_1760 g E) (zmodZmodDef p (j + 1) ∘ E₂)) ≤
          12 * e := by
  have h_eq_hyp_2792 := hs.convex_measure_eq_lem_2300 B 6
  obtain ⟨g, hg, hi₁⟩ := h_step_hyp_1422 (T := zmodDef_102 B 6) (Z := B.Y) (E := E) h_eq_hyp_2792.mvpoly_poly_val_le_lem hE.1
  obtain ⟨H, hH, h_step_hyp_7008⟩ := hs.matrix_linear_exists_of_submodule_lem B.Y h_eq_hyp_2792.snd
  obtain ⟨g₂, hg₂, hi₂⟩ := h_step_hyp_1422 (T := B.Y) (Z := mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g E) (zmodDef_102 B 6)) (E := H) hi₁.symm hH.1
  set E₁ := convex_measure_eq_lem_1760 g E
  set E₂ := convex_measure_eq_lem_1760 g₂ H
  have h_step_hyp_31082 : Indep E₂ (mvpoly_poly_eq_lem_28 E₁ (zmodDef_102 B 6)) := ConvexMeasureNs506.convex_measure_eq_lem_6492 hi₂ (ConvexMeasureNs506.convex_measure_eq_lem_7102 _ _)
  have h_step_hyp_44568 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) :=
    convex_measure_iff_lem_102.2 ⟨hE.convex_measure_eq_lem_1760 g, hH.convex_measure_eq_lem_1760 g₂,
        (ConvexMeasureNs506.convex_measure_eq_lem_5114 h_step_hyp_31082 (ConvexMeasureNs506.convex_measure_eq_lem_7102 _ _)).symm⟩
  have val_fld_3066 := hs.zmod_eq_lem_1110 B
  have h_step_hyp_20584 : Loc (core_arithmetic_iff_lem_206 (zmodDef_102 B 6)) := h_eq_hyp_2792.computable_eq_lem_10.1.convex_measure_eq_lem_7476 (zmod_eq_lem_934 _)
  have h₁ : card_abs_prod_le_lem (fun ω => E₁ ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (zmodDef_102 B 6)) ω) ≤ s.J⁻¹ ^ 4 / 2 := by
    have := core_arithmetic_ne_of_zmod_lem_2 hE.1 h_step_hyp_20584 g
    rw [show convex_measure_eq_lem_1760 g (core_arithmetic_iff_lem_206 (zmodDef_102 B 6)) = core_arithmetic_iff_lem_206 (convex_measure_eq_lem_1760 g (zmodDef_102 B 6)) from rfl, show convex_measure_eq_lem_1760 g (zmodDef_102 B 6) =
        zmodDef_102 B 6 from hg] at this
    exact this.trans_le h_step_hyp_42726
  have h₂ : card_abs_prod_le_lem (fun ω => E₂ ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5 := by
    have := core_arithmetic_ne_of_zmod_lem_2 hH.1 val_fld_3066 g₂
    rw [show convex_measure_eq_lem_1760 g₂ (core_arithmetic_iff_lem_206 B.Y) = core_arithmetic_iff_lem_206 (convex_measure_eq_lem_1760 g₂ B.Y) from rfl, hg₂] at this
    exact this.trans_le h_step_hyp_7008
  have share := hs.share
  have ideal_zmod_eventually_lem : 0 ≤ s.J⁻¹ ^ 5 := hs.convex_measure_ne_lem_22
  have h_step_hyp_5650 : ConvexMeasureNs1482 s E₂ (core_arithmetic_iff_lem_206 B.Y) := ⟨hH.convex_measure_eq_lem_1760 g₂, h₂.trans (by linarith)⟩
  have hjn : j + 1 ≤ n := hj
  have mvpolyPolyMvpolyDef_202 : Eqv fun F : towerBound → ZMod (p ^ n) => y (zmodZmodDef p (j + 1) ∘ F) := hy.comp (inj_zmod_eq_lem_18 hjn)
  have label : ∀ v : Fin 3, dist (B.g (convexMeasureDef_106 v) • (a ⊞₂ a'))
      (y (mvpolyPolyDef_42 (zmodZmodDef p (j + 1) ∘ E₁) (zmodZmodDef p (j + 1) ∘ E₂) ((convexMeasureDef_106 v : ℤ) - 6)) ⊞₂ y'.up (j + 1)
          (zmodZmodDef p (j + 1) ∘ E₂)) ≤
        4 * e := fun v => by
    set F := mvpolyPolyDef_42 E₁ E₂ ((convexMeasureDef_106 v : ℤ) - 6)
    have hF : ConvexMeasureNs1482 s F (core_arithmetic_iff_lem_206 (zmodDef_102 B (convexMeasureDef_106 v))) := by
      refine ⟨(convex_measure_eq_lem_7176 h_step_hyp_44568 _).computable_eq_lem_10, ?_⟩
      refine (ConvexMeasureNs506.convex_measure_le_lem_1206 (ConvexMeasureNs506.convex_measure_ne_lem_36 (ConvexMeasureNs506.convex_measure_ne_lem_36 h₁ h₂)
          (hs.convex_measure_ne_lem_50 B le_rfl))
        (hs.convex_measure_ne_lem_50 B (zmod_ne_lem_70 v)) fun ω e₁ e₂ => ?_).trans (by linarith)
      simp only [not_or, not_not, matrixLinearDef_666] at e₁ e₂ ⊢
      simp only [F, mvpolyPolyDef_42, e₁.1.1, e₁.1.2, e₁.2, e₂]
      push_cast
      ring
    have back := ha _ (hs.convex_measure_eq_of_zmod_lem_154 B hF)
    have hu : MatrixLinearNs1134 (convex_measure_eq_lem_1760 (B.g (convexMeasureDef_106 v))⁻¹ F) := hF.1.convex_measure_eq_lem_1760 _
    rw [← _root_.dist_smul (B.g (convexMeasureDef_106 v)), mvpolyPolyMvpolyDef_202 _ _ hu, convex_measure_eq_lem_6624] at back
    rw [convex_measure_eq_lem_3814, hfa' _ (B.mvpolyPolyDef_312 _), ← core_arithmetic_eq_of_zmod_lem_36 hjn]
    have up' : y'.up (j + 1) (zmodZmodDef p (j + 1) ∘ E₂) = y'.up n E₂ := by
      simp only [ConvexMeasureNs1340.up]
      congr 1
      funext ω
      exact zmod_iff_lem_56 (Nat.le_succ j) hjn _
    rw [up']
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans (by linarith [ha' E₂ h_step_hyp_5650])
  have h_step_hyp_26298 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodZmodDef p (j + 1) ∘ E₁) (zmodZmodDef p (j + 1) ∘ E₂)) :=
      ConvexMeasureNs1282.zmod_le_lem_34 hjn hjn h_step_hyp_44568
  have artin_galois_le_lem_1872 : ∀ v : Fin 3, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X B.Y) (B.g (convexMeasureDef_106 v) • (a ⊞₂ a')) := fun v =>
    convex_measure_prop_lem_300 B (convex_measure_eq_lem_178 (matrix_eq_lem_2288.mono (ConvexMeasureNs506.convex_measure_eq_lem_7102 _ _))
        (hfa'.mono (ConvexMeasureNs506.inj_eq_lem_156 _ _))) _
  refine ⟨g, E₂, hg, h_step_hyp_44568, hi₁.symm, h_step_hyp_31082, ?_⟩
  have IsSumZmodLePred8 := sum_le_lem_1428 hp (B.deriv_norm_eventually_lem hs.two hs.core_arithmetic_eq_lem_9458).1 h_step_hyp_26298.1 artin_galois_le_lem_1872 (core_arithmetic_prop_of_zmod_lem_24 hy hy' h_step_hyp_26298) θ
  simp only [Fin.sum_univ_three] at IsSumZmodLePred8
  exact IsSumZmodLePred8.trans (by linarith [label 0, label 1, label 2])

end Prime
end CoreArithmeticWordNs
open CoreArithmeticWordNs

theorem core_arithmetic_prop_lem_1054 (h_step_hyp_22446 : IsCoreArithmeticLePred426) (h_step_hyp_35164 : IsLogLePred70)
    (h_step_hyp_25558 : CoreArithmeticStruct290)
    (h_step_hyp_15276 : CoreArithmeticNs2856) : CoreArithmeticWordNs := by
  intro K A d C n acc s hn h_step_hyp_48100 hC 𝒮 k j B θ v v' R D ς e y y₄ y' hA adm hk hk' hj hθ core_arithmetic_eq_lem_15176 hv' hR hD he
      heqv h_eq_hyp_4572
    hX hY
  obtain ⟨C₁, rfl, box⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2242 (C₀ := 10) hA le_rfl 2
      (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  obtain ⟨C₂, rfl, prod_mem_of_matrix_sum_lem⟩ := abs_sum_exists_of_deg_lem (n := n) (C₀ := 10) hA le_rfl 2
      (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  obtain ⟨box, prod_mem_of_matrix_sum_lem, sizes, computable_eq_lem_80, hl, ht, matrix_eq_zero_lem_168, small, -, -, pos, anti⟩ :=
      Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1
    (box.and <| prod_mem_of_matrix_sum_lem.and <| (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_892 n le_rfl).and <|
        (Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_136 le_rfl).and <|
      (Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 3 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))).and <|
      (Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))).and <|
      (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 3 8 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))
          (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))).and <|
      (Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_106 2 0 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))).and Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_288)
          s adm.ok
  obtain ⟨-, -, -, -, -, -, sum_prop_of_mvpoly_poly_lem_2, diff_on_diff_exists_lem_8⟩ := h_step_hyp_35164 adm
  have hjn : j + 1 ≤ n := hj
  have h1 : 1 ≤ s.lam := by linarith
  have hJ1 : 1 ≤ s.J := by nlinarith [one_le_pow₀ (n := 8) h1]
  have sz : ∀ p : PolynomialRingsNs922 10 s.J, ConvexMeasureNs2232 s (((p.1 : ℕ)) ^ n) (s.matrix_linear_le_lem_4 n 10 k) (s.matrix_linear_le_lem_4 n 10 1) :=
      fun p => sizes p 1 k le_rfl (by omega)
  have two := Sc.convex_measure_le_lem_1610 s n 10 k
  have core_arithmetic_eq_lem_9458 := Sc.convex_measure_le_lem_1610 s n 10 1
  have uXY := B.deriv_norm_eventually_lem two core_arithmetic_eq_lem_9458
  have hat : ∀ p : PolynomialRingsNs922 10 s.J, 2 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 / 2 := fun p => by
    linarith [(sz p).share, (sz p).convex_measure_ne_lem_22]
  have mono : Monotone fun i => (s.matrix_linear_le_lem_4 n 10 i : ℝ) := monotone_nat_of_le_succ fun i => by
    have := sum_prop_of_mvpoly_poly_lem_2 i
    have : (1 : ℝ) ≤ s.J ^ 45 := one_le_pow₀ hJ1
    nlinarith [(s.matrix_linear_le_lem_4 n 10 i).cast_nonneg (α := ℝ)]
  have h_log_le_hyp_998 : 0 ≤ Real.log (size n s 0) :=
      Real.log_nonneg (by exact_mod_cast (Sc.convex_measure_le_lem_1610 s n 10 _).trans' one_le_two)
  have artinGaloisDef_934 : Real.log (s.matrix_linear_le_lem_4 n 10 k) + Real.log (s.matrix_linear_le_lem_4 n 10 1) ≤ Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s ^ 2 := by
    have l₁ := Real.log_le_log (by show (0 : ℝ) < s.matrix_linear_le_lem_4 n 10 k; exact_mod_cast (show 0 < s.matrix_linear_le_lem_4 n 10
                                     k by omega)) (mono (show k ≤ 3 * n + 51 - 0 by omega))
    have l₂ := Real.log_le_log (by show (0 : ℝ) < s.matrix_linear_le_lem_4 n 10 1; exact_mod_cast (show 0 < s.matrix_linear_le_lem_4 n 10
                                     1 by omega)) (mono (show 1 ≤ 3 * n + 51 - 0 by omega))
    have : (1 : ℝ) ≤ n := by exact_mod_cast adm.order
    nlinarith
  have cen : ∀ p : PolynomialRingsNs922 10 s.J, ∃ a : (𝒮 p).W.M.F, ConvexMeasureConeNs2 B.X a ∧ ((∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.X) →
      dist (A.primeDef_126 p.1 v) ((𝒮 p).convexMeasureDef_4 ((y p).up n E)) ≤ e) → dist (A.primeDef_126 p.1 v) ((𝒮 p).convexMeasureDef_4 a) ≤
          e) := fun p => by
    obtain ⟨E₀, h_step_hyp_40588, hpr⟩ := (sz p).submoduleDef_50 B.X uXY.computable_eq_lem_10
    exact convex_measure_le_of_zmod_lem_92 h_step_hyp_15276 (𝒮 p) uXY.computable_eq_lem_10 hjn (heqv p).1
        ⟨h_step_hyp_40588, hpr.trans (by linarith [(sz p).share, (sz p).convex_measure_ne_lem_22])⟩ _ e
  have prop_fld_1056 : ∀ p : PolynomialRingsNs922 10 s.J, ∃ a : (𝒮 p).W.M.F, ConvexMeasureConeNs2 B.Y a ∧ ((∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.Y) →
      dist (A.primeDef_126 p.1 v') ((𝒮 p).convexMeasureDef_4 ((y' p).up n E)) ≤ e) → dist (A.primeDef_126 p.1 v') ((𝒮 p).convexMeasureDef_4 a) ≤
          e) := fun p => by
    obtain ⟨E₀, h_step_hyp_40588, hpr⟩ := (sz p).matrix_linear_exists_of_submodule_lem B.Y uXY.snd
    exact convex_measure_le_of_zmod_lem_92 h_step_hyp_15276 (𝒮 p) uXY.snd hj.le (heqv p).2
        ⟨h_step_hyp_40588, hpr.trans (by linarith [(sz p).share, (sz p).convex_measure_ne_lem_22])⟩ _ e
  choose a fa sum_le_lem_288 using cen
  choose a' fa' na' using prop_fld_1056
  have abelianHeightsDef_16 : ∀ p, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X B.Y) (a p ⊞₂ a' p) := fun p =>
    convex_measure_eq_lem_178 ((fa p).mono (ConvexMeasureNs506.convex_measure_eq_lem_7102 _ _)) ((fa' p).mono (ConvexMeasureNs506.inj_eq_lem_156 _ _))
  have sqrtNormIntegralDef : 9 ≤ s.lam ^ 2 := by nlinarith
  have CoreArithmeticNs2978 : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
  obtain ⟨z, h_step_hyp_51822, -, h_step_hyp_13772⟩ := box v v' R R D D core_arithmetic_eq_lem_15176 hv' (by linarith) (by linarith) (by linarith)
      (by linarith)
  obtain ⟨w, h_step_hyp_57076, h_step_hyp_50814⟩ := prod_mem_of_matrix_sum_lem 𝒮 B z _ _ (fun p => a p ⊞₂ a' p) θ two core_arithmetic_eq_lem_9458 artinGaloisDef_934 h_step_hyp_51822 (by nlinarith)
    (by rw [show 3 * 2 + 2 = 8 from rfl]; linarith) abelianHeightsDef_16 hθ
  have lt := one_le_pow₀ (n := 2) ht
  have val_fld_3436 : s.lam ^ 9 ≤ s.lam ^ 255 := pow_le_pow_right₀ h1 (by norm_num)
  refine ⟨B.g 6 • w, fun p => absDef_484 B.MatrixLinearNs2568 (IsZmodLePred10 θ B (a p ⊞₂ a' p)),
      (h_step_hyp_57076.g hA _).mono (by nlinarith [mul_le_mul hl lt (by norm_num) (by linarith)])
    (by rw [show 3 * 2 + 2 = 8 from rfl, show 36 * 2 + 183 = 255 from rfl]; nlinarith
          [pow_succ s.lam 8,
              mul_le_mul_of_nonneg_left hl (pow_nonneg (by linarith : (0 : ℝ) ≤ s.lam) 8)]),
                  fun p => convex_measure_le_lem_1530 _ _, (((h_step_hyp_13772.core_arithmetic_eq_lem_264 h_step_hyp_50814).core_arithmetic_eq_lem_264 hX).core_arithmetic_eq_lem_264 hY).mono
    (by rw [pow_zero, mul_one] at small; linarith) fun p ⟨⟨⟨hz, hw⟩, hx⟩, hy⟩ => ?_⟩
  have h_le_hyp_5996 : s.convexMeasureDef_126 2 ≤ 1 := by simpa [Sc.convexMeasureDef_126] using anti (Nat.zero_le 2)
  have mvpoly_poly_tot_deg_le_lem_236 : dist (A.primeDef_126 p.1 z) ((𝒮 p).convexMeasureDef_4 (a p ⊞₂ a' p)) ≤ 2 * e + 1 := by
    rw [ConvexMeasureIncNs.convex_measure_eq_lem_510]
    linarith [dist_triangle (A.primeDef_126 p.1 z) (A.primeDef_126 p.1 v ⊞₂ A.primeDef_126 p.1 v')
        ((𝒮 p).convexMeasureDef_4 (a p) ⊞₂ (𝒮 p).convexMeasureDef_4 (a' p)),
      convex_measure_eq_lem_7224 (A.primeDef_126 p.1 v) (A.primeDef_126 p.1 v') ((𝒮 p).convexMeasureDef_4 (a p)) ((𝒮 p).convexMeasureDef_4 (a' p)), sum_le_lem_288 p hx,
          na' p hy]
  have h_norm_le_hyp_32 := (h_eq_hyp_4572 p)
  have poly_prop_of_coeff_lem_4 : ∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.X) → dist (a p) ((y p).up n E) ≤ 2 * e := fun E hE => by
    rw [← ConvexMeasureIncNs.prime_iff_lem_38 (𝒮 p)]
    linarith [dist_triangle_left ((𝒮 p).convexMeasureDef_4 (a p)) ((𝒮 p).convexMeasureDef_4 ((y p).up n E)) (A.primeDef_126 p.1 v),
        hx E hE, sum_le_lem_288 p hx,
      dist_comm (A.primeDef_126 p.1 v) ((𝒮 p).convexMeasureDef_4 (a p))]
  have prop_fld_164 : ∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.Y) → dist (a' p) ((y' p).up n E) ≤ 2 * e := fun E hE => by
    rw [← ConvexMeasureIncNs.prime_iff_lem_38 (𝒮 p)]
    linarith [dist_triangle_left ((𝒮 p).convexMeasureDef_4 (a' p)) ((𝒮 p).convexMeasureDef_4 ((y' p).up n E)) (A.primeDef_126 p.1 v'),
        hy E hE, na' p hy,
      dist_comm (A.primeDef_126 p.1 v') ((𝒮 p).convexMeasureDef_4 (a' p))]
  have sum_ne_zero_of_abs_lem := fun E : towerBound → ZMod ((p.1 : ℕ) ^ n) => polynomial_rings_prop_of_mvpoly_poly_lem_470 (E := E) h_step_hyp_25558 B (sz p)
      (computable_eq_lem_80 p) hj (θ := θ) (heqv p).1 (heqv p).2 poly_prop_of_coeff_lem_4 prop_fld_164 (fa p) (fa' p)
  refine ⟨?_, fun E' E₂' h_exp_le_hyp_114 => ?_, fun E hE hpr => ?_⟩
  · rw [convex_measure_eq_lem_3732]
    exact hw.1.trans (by linarith)
  · obtain ⟨E₀, h_step_hyp_40588, hpr⟩ := (sz p).submoduleDef_50 (zmodDef_102 B 6) ((sz p).convex_measure_eq_lem_2300 B 6).computable_eq_lem_10
    obtain ⟨g, E₂, -, h_step_hyp_26298, -, -, hn⟩ := sum_ne_zero_of_abs_lem E₀ h_step_hyp_40588 (hpr.trans (hat p))
    obtain ⟨h, rfl, rfl⟩ := MatrixLinearNs1134.combinatorics_graph_eq_lem_380 (ConvexMeasureNs1282.zmod_le_lem_34 hjn hjn h_step_hyp_26298) h_exp_le_hyp_114
    rw [← core_arithmetic_eq_of_zmod_lem_114 (computable_eq_lem_80 p) θ (heqv p).1 (heqv p).2 (ConvexMeasureNs1282.zmod_le_lem_34 hjn hjn h_step_hyp_26298),
        (convex_measure_eq_lem_3160 _ _).1]
    linarith [convex_measure_le_lem_900 (zmodDef_208 θ (y p) (y' p) (zmodZmodDef (p.1 : ℕ) (j + 1) ∘ convex_measure_eq_lem_1760 g E₀)
        (zmodZmodDef (p.1 : ℕ) (j + 1) ∘ E₂))
      (IsZmodLePred10 θ B (a p ⊞₂ a' p)), dist_comm (zmodDef_208 θ (y p) (y' p) (zmodZmodDef (p.1 : ℕ) (j + 1) ∘ convex_measure_eq_lem_1760 g E₀)
               (zmodZmodDef (p.1 : ℕ) (j + 1) ∘ E₂))
      (IsZmodLePred10 θ B (a p ⊞₂ a' p)), hw.2]
  · obtain ⟨g, E₂, hg, h_step_hyp_26298, iY, h_step_hyp_31082, hn⟩ := sum_ne_zero_of_abs_lem E hE hpr
    have IsPolynomialRingsExistsPred342 := ConvexMeasureNs1282.zmod_le_lem_34 hjn hjn h_step_hyp_26298
    have hu : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.Y (zmodDef_102 B 6)) (IsZmodLePred10 θ B (a p ⊞₂ a' p)) := by
      have : ConvexMeasureConeNs2 (IsPrimeLePred116 B.I) (IsZmodLePred10 θ B (a p ⊞₂ a' p)) := by
        rw [Lift.convex_measure_eq_lem_5104 B two core_arithmetic_eq_lem_9458 (computable_eq_lem_80 p) θ (abelianHeightsDef_16 p)]
        exact convex_measure_le_lem_1530 _ _
      exact this.mono (ConvexMeasureNs506.convex_measure_eq_lem_1398 (B.combinatorics_graph_eq_lem_6060 two core_arithmetic_eq_lem_9458).2 (convex_measure_eq_lem_3412 B 6))
    have hc := (convex_measure_prop_lem_1080 (computable_eq_lem_80 p) IsPolynomialRingsExistsPred342.1 (core_arithmetic_prop_of_zmod_lem_24 (heqv p).1 (heqv p).2 IsPolynomialRingsExistsPred342) θ).mono
      (ConvexMeasureNs506.core_arithmetic_eq_lem_21136 (ConvexMeasureNs506.inj_eq_lem_156 _ _) (ConvexMeasureNs506.convex_measure_eq_lem_7102 _ _))
    have h_eq_hyp_3998 := convex_measure_eq_lem_3882 iY (ConvexMeasureNs506.inj_eq_lem_156 _ _) hu
    have h_eq_hyp_1774 := convex_measure_eq_lem_3882 (E := zmodZmodDef (p.1 : ℕ) (j + 1) ∘ convex_measure_eq_lem_1760 g E) (V := zmodZmodDef (p.1 : ℕ) (j + 1) ∘ E₂)
        (ConvexMeasureNs506.convex_measure_eq_lem_6492 h_step_hyp_31082 fun ω ω' h => congrArg (zmodZmodDef (p.1 : ℕ) (j + 1)) h)
      (fun ω ω' h => congrArg (zmodZmodDef (p.1 : ℕ) (j + 1)) (congrArg Prod.fst h)) hc
    have matrix_linear_eq_lem_662 : Eqv fun F : towerBound → ZMod ((p.1 : ℕ) ^ n) => y₄ p (zmodZmodDef (p.1 : ℕ) (j + 1) ∘ F) :=
        (h_eq_hyp_4572 p).1.comp (inj_zmod_eq_lem_18 hjn)
    have key : dist (absDef_484 B.MatrixLinearNs2568 (IsZmodLePred10 θ B (a p ⊞₂ a' p))) (y₄ p (zmodZmodDef (p.1 : ℕ) (j + 1) ∘ convex_measure_eq_lem_1760 g E)) ≤
        12 * e := by
      rw [(h_eq_hyp_4572 p).2 _ _ IsPolynomialRingsExistsPred342, ← h_eq_hyp_3998, zmodDef_208, ← h_eq_hyp_1774]
      exact (convex_measure_le_lem_992 _ _ _).trans hn
    rw [← _root_.dist_smul g, convex_measure_le_lem_1530 _ _ g hg]
    exact (matrix_linear_eq_lem_662 g E hE).symm ▸ key
end Arithmetic2.E.CoreArithmeticNs4020
