import Proofs.PolynomialRings.PolynomialRingsNs1402CoreArithmeticNs1934
import Proofs.WittSubspace.KSumIff54
import Proofs.PolynomialRings.CoreArithmeticNs2332AbsLeMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.ArtinGaloisNs188
open PureShimura PureShimura.L Matrix PureShimura.PolynomialRingsNs1568.K PureShimura.MatrixLinearNs1676.MatrixLinearNs2118 Filter Topology
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 CoreArithmeticNs40)
section
variable {κ κ' : Type} {a a' a'' : κ → ℂ} {b b' c c' : κ' → ℂ}
theorem mvpolyPolyIdealDef_138 : ConvexMeasureNs1122 a a' → ConvexMeasureNs1122 a' a := fun ⟨s, h, e⟩ => ⟨s⁻¹, inv_ne_zero h, by rw [e, inv_smul_smul₀ h]⟩
theorem IsConvexMeasureExistsPred2 : ConvexMeasureNs1122 a a' → ConvexMeasureNs1122 a' a'' → ConvexMeasureNs1122 a a'' := fun ⟨s, h, e⟩ ⟨t, h', e'⟩ => ⟨t * s, mul_ne_zero h' h, by rw [e', e, smul_smul]⟩
theorem suppCoeffSumDef_2 (h : ConvexMeasureNs1122 a a') (n : a ≠ 0) : a' ≠ 0 := let ⟨_, h, e⟩ := h; e ▸ smul_ne_zero h n
theorem matrix_linear_prop_lem_1048 (n : a ≠ 0) (n' : a' ≠ 0) (h : ∀ i j, a i * a' j = a j * a' i) : ConvexMeasureNs1122 a a' := by
  obtain ⟨i, hi : a i ≠ 0⟩ := Function.ne_iff.1 n
  have e : a' = (a' i / a i) • a := funext fun j => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]; linear_combination h i j
  exact ⟨_, fun z => n' (by rw [e, z, zero_smul]), e⟩
theorem matrix_linear_ne_zero_lem_188 (n : sumDef_8 a b c ≠ 0) (h : ConvexMeasureNs1122 (sumDef_8 a b c) (sumDef_8 a' b' c')) : ConvexMeasureNs1122 a a' ∧ ConvexMeasureNs1122 b b' ∧ ConvexMeasureNs1122 c c' := by
  obtain ⟨⟨i, j, k⟩, u : a i * (b j * c k) ≠ 0⟩ := Function.ne_iff.1 n
  obtain ⟨t, t0, e⟩ := h
  replace e : ∀ i j k, a' i * (b' j * c' k) = t * (a i * (b j * c k)) := fun i j k => congrFun e (i, j, k)
  have v := (e i j k).trans_ne (mul_ne_zero t0 u)
  simp only [mul_ne_zero_iff] at u v
  obtain ⟨⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩, v1, v2, v3⟩ := And.intro u v
  refine ⟨⟨t * (b j * c k) / (b' j * c' k), by positivity, funext fun l => ?_⟩, ⟨t * (a i * c k) / (a' i * c' k), by positivity,
    funext fun l => ?_⟩, t * (a i * b j) / (a' i * b' j), by positivity, funext fun l => ?_⟩ <;>
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (by positivity)]
  exacts [by linear_combination e l j k, by linear_combination e i l k, by linear_combination e i j l]
variable [Fintype κ] [Fintype κ']
theorem val_iff_lem_8 {t C : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C) (h : ∀ i, ‖a i‖ * t ≤ C) : ‖a‖ * t ≤ C := by
  have e : ∀ x : ℝ, x * t = ‖t‖ * x := fun x => by rw [Real.norm_of_nonneg ht, mul_comm]
  rw [e, ← norm_smul]
  exact (pi_norm_le_iff_of_nonneg hC).2 fun i => (norm_smul t (a i)).trans_le (e _ ▸ h i)
theorem norm_le_lem_908 : ‖a‖ * (‖b‖ * ‖c‖) ≤ ‖sumDef_8 a b c‖ := by
  refine val_iff_lem_8 (by positivity) (norm_nonneg _) fun i => ?_
  rw [mul_left_comm]
  refine val_iff_lem_8 (by positivity) (norm_nonneg _) fun j => ?_
  rw [← mul_assoc, mul_comm]
  refine val_iff_lem_8 (by positivity) (norm_nonneg _) fun k => le_of_eq_of_le ?_ (norm_le_pi_norm (sumDef_8 a b c) (i, j, k))
  simp only [sumDef_8, norm_mul]; ring
theorem abs_eq_lem_64 [DecidableEq κ'] (i : κ') : sumDef_8 a (Pi.single i 1) (Pi.single i 1) ⬝ᵥ sumDef_8 a' b c = (a ⬝ᵥ a') * (b i * c i) := by
  rw [dotProduct, dotProduct, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => (Finset.sum_eq_single (i, i) (fun p _ h => ?_) (by simp)).trans (by simp [sumDef_8, mul_assoc])
  obtain h | h := not_and_or.1 (mt Prod.ext_iff.2 h) <;> simp [sumDef_8, Pi.single_eq_of_ne h]
end
variable {D : PolynomialRingsNs280} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {α : CoreArithmeticNs1920 D.n ℚ} {M M' w w' r Δ : ℕ} {z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ}
theorem matrix_linear_lt_lem_442 (E : CoreArithmeticNs40 D M w z Δ) (p : 0 < M') (d : M ∣ M') : abelianHeightsDef_396 D M' w z :=
  ⟨fun i => witt_subspace_eq_lem_1516 (E.polynomial_rings_iff_lem_218 i) d, fun k f h => MatrixLinearNs1676.CoreArithmeticNs2332.abs_le_of_matrix_lem_4 (E.int M' k f p h)⟩
theorem matrix_linear_eq_lem_8024 {κ κ' : Type} [Fintype κ] [Fintype κ'] {a : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {b c : IsPolynomialRingsEqPred490 D.n ℝ → κ' → ℂ} (p : 0 < w) (ha : abelianHeightsDef_396 D M w a)
    (hb : abelianHeightsDef_396 D M w' b) (hc : abelianHeightsDef_396 D M w' c) : abelianHeightsDef_396 D M (w + (w' + w')) fun x => sumDef_8 (a x) (b x) (c x) := by
  refine ⟨fun i => witt_subspace_eq_lem_688 (ha.1 _) (witt_subspace_eq_lem_688 (hb.1 _) (hc.1 _)), fun k f h => ?_⟩
  obtain ⟨⟨C₁, h1⟩, ⟨C₂, h2⟩, C₃, h3⟩ := And.intro (ha.2 _ _ (mvpoly_poly_weighted_homog_eq_lem_16 h w)) (And.intro (hb.2 _ _ (mvpoly_poly_weighted_homog_eq_lem_16 h w')) (hc.2 _ _ (mvpoly_poly_weighted_homog_eq_lem_16 h w')))
  refine ⟨|C₁| * (|C₂| * |C₃|) + 1, fun y hy => le_of_pow_le_pow_left₀ (n := w + (w' + w')) (by omega) (by positivity) ?_⟩
  have u : ∀ {s C t : ℝ}, s ≤ C * t → 0 ≤ t → s ≤ |C| * t := fun h t => h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) t)
  have linear_recurrence_eq_lem_486 := u (h1 y hy) (by positivity)
  have linear_recurrence_eq_lem_500 := u (h2 y hy) (by positivity)
  have linear_recurrence_eq_lem_320 := u (h3 y hy) (by positivity)
  rw [norm_pow] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320
  rw [mul_pow, ← pow_mul, mul_comm k, pow_add ‖f y‖, pow_add ‖f y‖]
  generalize (w + (w' + w')) * k = n at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320
  calc _ ≤ |C₁| * ‖a y‖ ^ n * (|C₂| * ‖b y‖ ^ n * (|C₃| * ‖c y‖ ^ n)) := by gcongr
    _ = |C₁| * (|C₂| * |C₃|) * (‖a y‖ * (‖b y‖ * ‖c y‖)) ^ n := by ring
    _ ≤ _ := mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (le_add_of_nonneg_left (by positivity)) (by omega)))
      (pow_le_pow_left₀ (by positivity) norm_le_lem_908 n) (by positivity) (by positivity)
theorem matrix_linear_eq_zero_lem_376 {V : Type} [AddCommGroup V] [Module ℂ V] {T : Module.End ℂ V} {p : ℂ → Prop} (h : ¬p 1) {u : V} (e : T u = u)
    (m : u ∈ ⨆ l, ⨆ _ : p l, T.eigenspace l) : u = 0 := by
  have l : (⨆ l, ⨆ _ : p l, T.eigenspace l) ≤ ⨆ l, ⨆ _ : l ≠ 1, T.eigenspace l := biSup_mono fun l a b => h (b ▸ a)
  exact Submodule.disjoint_def.1 (T.eigenspaces_iSupIndep 1) u (Module.End.mem_eigenspace_iff.2 (e.trans (one_smul _ _).symm)) (l m)
theorem core_arithmetic_dvd_lem_34 {v : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (vp : v ∈ D.pp y) : D.pm y *ᵥ mvpoly_poly_eq_lem_10 v = (2 : ℂ)⁻¹ • (Complex.I • mvpoly_poly_eq_lem_10 (ad D.L ℝ y *ᵥ v) + mvpoly_poly_eq_lem_10 v) := by
  have e : mvpoly_poly_eq_lem_10 (-v) = -mvpoly_poly_eq_lem_10 v := funext fun _ => Complex.ofReal_neg _
  rw [PolynomialRingsNs280.pm, PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_400, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, ← matrix_linear_eq_of_matrix_lem_1158, ← matrix_linear_eq_of_matrix_lem_1158, matrix_linear_eq_lem_10982 hy vp, e, sub_neg_eq_add]
theorem matrix_linear_eq_lem_5578 (gp : CoreArithmeticNs3740.IsPolynomialRingsIffPred) (N : ArtinGaloisNs2082 D y α) (hy : y ∈ D.X) (hx : x ∈ D.X) (e : coreArithmeticDef_224 α x = x) : x = y := by
  obtain ⟨g1, g2, coreArithmeticDef_2204, O, π, -, p1, le⟩ := N
  obtain ⟨v, vp, ex, h⟩ := ((gp D).2.2.2.2 y hy).2.2.1 x hx
  replace h : submoduleMatrixMatrixDef_2 α *ᵥ v = v := h (submoduleMatrixMatrixDef_2 α) ((gp D).2.2.1 (submoduleMatrixMatrixDef_2 α) g2).1 e coreArithmeticDef_2204
  have h2 : submoduleMatrixMatrixDef_2 α *ᵥ ad D.L ℝ y *ᵥ v = ad D.L ℝ y *ᵥ v := by
    rw [mulVec_mulVec, submodule_abs_mem_lem_16 g1.1.2.2, show submoduleMatrixMatrixDef_2 α *ᵥ y = y from coreArithmeticDef_2204, ← mulVec_mulVec, h]
  have m := le (LinearMap.mem_range_self _ (mvpoly_poly_eq_lem_10 v))
  rw [mulVecLin_apply, core_arithmetic_dvd_lem_34 hy vp] at m
  generalize ad D.L ℝ y *ᵥ v = u at h2 m
  have k : ∀ a, submoduleMatrixMatrixDef_2 α *ᵥ a = a → (MatrixLinearNs826.coeff_deg_sum_mem_lem D α).mulVecLin (mvpoly_poly_eq_lem_10 a) = mvpoly_poly_eq_lem_10 a := fun a h => (matrix_linear_eq_of_matrix_lem_1158 (submoduleMatrixMatrixDef_2 α) a).symm.trans (congrArg mvpoly_poly_eq_lem_10 h)
  have z := matrix_linear_eq_zero_lem_376 (fun a => p1.ne (a.symm.trans (map_one _))) (by rw [map_smul, map_add, map_smul, k u h2, k v h]) m
  have v0 : v = 0 := funext fun i => by
    have : Complex.I * (u i : ℂ) + (v i : ℂ) = 0 := congrFun ((smul_eq_zero.1 z).resolve_left (by norm_num)) i
    simpa using congrArg Complex.re this
  rw [ex, v0, sum_eq_zero_lem_176, NormedSpace.exp_zero, one_mulVec]

theorem matrix_linear_eq_lem_3232 : IsPolynomialRingsEqPred640 := fun matrix_linear_le_of_matrix_lem_2 gp val_iff_lem_392 polynomial_rings_eventually_lem_80 D M w r z z' Δ M₁ w₁ r₁ z₁ Δ₁ α y hy E E₁ N val_iff_lem_160 dl core_arithmetic_eq_zero_lem_70 => by
  classical
  obtain ⟨-, M0, d3, polynomial_rings_lt_lem_158, -⟩ := E₁.pos
  have core_arithmetic_eq_lem_10620 := matrix_linear_eq_lem_8024 polynomial_rings_lt_lem_158 (matrix_linear_lt_lem_442 E₁ M0 dvd_rfl) (matrix_linear_lt_lem_442 E M0 val_iff_lem_160) dl
  obtain ⟨nz, -, coeff_eq_lem_556⟩ := val_iff_lem_392 D M₁ _ _ _ M0 d3 (by omega) core_arithmetic_eq_lem_10620
  obtain ⟨β, hβ⟩ := (matrix_linear_le_of_matrix_lem_2 D).1
  obtain ⟨cd, c⟩ := PolynomialRingsNs1568.K.ex matrix_linear_le_of_matrix_lem_2 hβ
  have core_arithmetic_le_lem_1308 : ∀ {M}, 3 ∣ M → D.core_arithmetic_eq_of_matrix_lem_476 M ≤ D.core_arithmetic_eq_of_matrix_lem_476 3 := fun d =>
    Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
  refine ⟨core_arithmetic_eq_lem_10620, fun p₁ p witt_subspace_eq_lem_336 q => ?_⟩
  obtain ⟨a, a0, matrixDetMatrixDef_20⟩ := E₁.core_arithmetic_eq_zero_lem_48 y hy
  obtain ⟨i, hi : p i ≠ 0⟩ := Function.ne_iff.1 (suppCoeffSumDef_2 q (prod_ne_zero_lem_6 E hy))
  have n0 : 0 < ‖(a ⬝ᵥ p₁) * (p i * p i)‖ := norm_pos_iff.2 (mul_ne_zero (by
    obtain ⟨s, s0, rfl⟩ := witt_subspace_eq_lem_336
    rw [dotProduct_smul]; exact mul_ne_zero s0 a0) (mul_ne_zero hi hi))
  obtain ⟨ε, ε0, hε⟩ := exists_pos_mul_lt n0 ‖sumDef_8 p₁ p p‖
  obtain ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := matrixDetMatrixDef_20 ε ε0
  have U : ∀ᶠ x in 𝓝 y, x ∈ D.X → ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, coreArithmeticDef_224 α x = arithmeticAction γ x → γ = 1 := ((continuous_id.prodMk
    (continuous_const.matrix_mulVec continuous_id : Continuous (coreArithmeticDef_224 α))).tendsto' y (y, y) (Prod.ext rfl N.2.2.1)).eventually (polynomial_rings_eventually_lem_80 D y hy)
  have V := linear_recurrence_eq_lem_500.eventually_forall_of_forall_eventually (x₀ := (p₁, p)) (P := fun q x => x ∈ D.X → ConvexMeasureNs1122 (z₁ x) q.1 → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M₁,
      arithmeticAction γ x ∈ D.X → ∀ γ' ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, coreArithmeticDef_224 α (arithmeticAction γ x) = arithmeticAction γ' (arithmeticAction γ x) → γ' = 1) fun x hx => by
    by_cases h : ConvexMeasureNs1122 (z₁ x) p₁
    · obtain ⟨γ, g, e⟩ := E₁.sep x (linear_recurrence_eq_lem_486 hx) y hy (IsConvexMeasureExistsPred2 h (mvpolyPolyIdealDef_138 witt_subspace_eq_lem_336))
      exact (((continuous_const.matrix_mulVec continuous_snd : Continuous fun t : _ × _ => arithmeticAction γ t.2).tendsto' ((p₁, p), x) y e.symm).eventually U).mono
        fun t u _ _ => ⟨γ, g, u⟩
    · obtain ⟨j, l, ne⟩ : ∃ j l, z₁ x j * p₁ l - z₁ x l * p₁ j ≠ 0 := by_contra fun n =>
        h (matrix_linear_prop_lem_1048 (prod_ne_zero_lem_6 E₁ (linear_recurrence_eq_lem_486 hx)) (suppCoeffSumDef_2 witt_subspace_eq_lem_336 (prod_ne_zero_lem_6 E₁ hy)) fun j l => by_contra fun m => n ⟨j, l, sub_ne_zero.2 m⟩)
      have matrix_linear_le_lem_368 : ∀ j l, ContinuousWithinAt (fun t : ((Fin r₁ → ℂ) × (Fin r → ℂ)) × IsPolynomialRingsEqPred490 D.n ℝ => z₁ t.2 j * t.1.1 l) {t | t.2 ∈ D.X} ((p₁, p), x) :=
        fun j l => ContinuousWithinAt.mul (f := fun t : _ × _ => z₁ t.2 j) (g := fun t : ((Fin r₁ → ℂ) × _) × _ => t.1.1 l)
          (ContinuousWithinAt.comp (g := fun x => z₁ x j) (f := Prod.snd) (x := ((p₁, p), x)) (c.cont_eq_lem (E₁.polynomial_rings_iff_lem_218 j).1.1 x (linear_recurrence_eq_lem_486 hx))
            continuousWithinAt_snd fun _ => id) (Continuous.continuousWithinAt (by fun_prop))
      refine (eventually_nhdsWithin_iff.1 (((matrix_linear_le_lem_368 j l).sub (matrix_linear_le_lem_368 l j)).tendsto.eventually_ne ne)).mono fun t u m ⟨s, _, e⟩ => (u m ?_).elim
      change z₁ t.2 j * t.1.1 l - z₁ t.2 l * t.1.1 j = 0
      rw [show t.1.1 = s • z₁ t.2 from e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  have W : ∀ᶠ t : (Fin r₁ → ℂ) × (Fin r → ℂ) in 𝓝 (p₁, p), ‖sumDef_8 t.1 t.2 t.2‖ * ε < ‖(a ⬝ᵥ t.1) * (t.2 i * t.2 i)‖ :=
    (isOpen_lt (f := fun t : (Fin r₁ → ℂ) × (Fin r → ℂ) => ‖sumDef_8 t.1 t.2 t.2‖ * ε) (g := fun t => ‖(a ⬝ᵥ t.1) * (t.2 i * t.2 i)‖)
      (by unfold sumDef_8; fun_prop) (by fun_prop)).mem_nhds hε
  filter_upwards [V, W] with t v u card_iff_lem_18
  obtain ⟨x, hx, pa⟩ := coeff_eq_lem_556 (sumDef_8 a (Pi.single i 1) (Pi.single i 1)) _ ε K linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 (fun x hx => by
    rw [abs_eq_lem_64, norm_mul, norm_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left norm_le_lem_908 ε0.le)
    rw [← mul_assoc ε]
    gcongr
    exacts [linear_recurrence_eq_lem_320 x hx, norm_le_pi_norm _ i, norm_le_pi_norm _ i]) card_iff_lem_18 (by rwa [abs_eq_lem_64, mul_comm ε])
  obtain ⟨γ, g, v⟩ := v x hx (linear_recurrence_eq_lem_486 hx) (matrix_linear_ne_zero_lem_188 (nz x (linear_recurrence_eq_lem_486 hx)) pa).1
  have m := CombinatoricsGraphNs1064.P.polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 (core_arithmetic_le_lem_1308 d3 g)) (linear_recurrence_eq_lem_486 hx)
  have e : sumDef_8 _ _ _ = D.detDef_26 (γ.1.map Int.cast) x ^ _ • sumDef_8 _ _ _ := funext fun o => (core_arithmetic_eq_lem_10620.1 o).2 γ g x (linear_recurrence_eq_lem_486 hx)
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := matrix_linear_ne_zero_lem_188 (nz _ m) (IsConvexMeasureExistsPred2 (mvpolyPolyIdealDef_138 ⟨_, fun h => nz _ m (by rw [e, h, zero_smul]), e⟩) pa)
  obtain ⟨γ', g', e'⟩ := E.sep _ m _ (N.1.1.2.2.2 _ m) (IsConvexMeasureExistsPred2 polynomial_rings_eq_lem_4406 (mvpolyPolyIdealDef_138 (IsConvexMeasureExistsPred2 (core_arithmetic_eq_zero_lem_70 _ m) polynomial_rings_eq_lem_3516)))
  have := matrix_linear_eq_lem_5578 gp N hy m (by rw [show coreArithmeticDef_224 α _ = _ from e', v m γ' (core_arithmetic_le_lem_1308 E.pos.2.2.1 g') e']; exact (congrArg (· *ᵥ _) matrix_eq_lem_1670).trans (one_mulVec _))
  exact this ▸ ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩

end PureShimuraBounds.PolynomialRingsNs1402.ArtinGaloisNs188
