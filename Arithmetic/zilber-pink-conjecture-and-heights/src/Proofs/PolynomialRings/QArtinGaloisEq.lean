import Proofs.PolynomialRings.QSumNeZero

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.Q
open Matrix hiding inv_zpow
open PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.K Filter
open MvPolynomial hiding funext
open PolynomialRingsNs1684 (ArtinGaloisNs2550 Eqv matrixMatrixDef_106 PolynomialRingsNs232 val_iff_lem_8 CoreArithmeticNs28)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open CombinatoricsGraphNs1064.P (CoreArithmeticNs3660)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p d M k κ j : ℕ} {α β : CoreArithmeticNs1920 D.n ℚ} {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {x : IsPolynomialRingsEqPred490 D.n ℝ}

theorem artin_galois_eq_lem_4584 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (sl : MatrixLinearNs806.SL) (IsMatrixSumEqPred2 : ArtinGaloisNs2080.IsMvpolyPolyAbsExistsPred12) (matrixDef_896 : MvpolyPolyCoeffStruct26) : IsMvpolyPolyFinrankExistsPred30 := by
  intro D C p v k M w m h3
  have b := (C.base M m h3).1
  obtain ⟨k', linear_recurrence_eq_lem_476, w'⟩ := b.full
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 v.hp.1.ne_zero
  have sc : ∀ κ f, D.ArtinGaloisNs1316 M (k * κ) f → ∀ᶠ j : ℕ in atTop, PolynomialRingsNs232 C v M κ ((p : ℂ) ^ j • f) := fun κ f a =>
    (core_arithmetic_eq_lem_244 v cn sl IsMatrixSumEqPred2 w m a).mono fun j h => (matrix_coeff_eq_of_mvpoly_poly_lem v (polynomial_rings_le_lem_340 w) h3).2 ⟨⟨(CoreArithmeticNs3660 D).smul_mem a.1 _, fun γ c y q => by
      simp only [Pi.smul_apply, a.2 γ c y q, smul_eq_mul]; ring⟩, fun y q => by
        rw [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, v.hp.2, inv_pow, inv_mul_le_iff₀
          (pow_pos (Nat.cast_pos.2 v.hp.1.pos) j)]
        exact h y q⟩
  refine ⟨fun κ f => ⟨fun a => ((matrix_coeff_eq_of_mvpoly_poly_lem v (polynomial_rings_le_lem_340 w) h3).1 a).1, fun a => (sc κ f a).exists.elim fun j h =>
    ⟨_, pow_ne_zero j p0, h⟩⟩, fun y q => ?_, fun S c y q n => ?_, fun u κ f i hu a => ⟨fun y c => (hu _).2 ?_,
      fun y₀ q n => ?_⟩⟩
  · obtain ⟨i, e⟩ := Function.ne_iff.1 (b.model.ne y q)
    obtain ⟨j, h⟩ := (eventually_all.2 fun a => sc k' _ ((congrArg (D.ArtinGaloisNs1316 M · _) (by
      rw [← Nat.mul_succ, Nat.succ_pred_eq_of_pos w.1, mul_comm])).mp
        (witt_subspace_eq_lem_688 (mvpoly_poly_weighted_homog_eq_lem_16 (polynomial_rings_le_lem_340 ⟨linear_recurrence_eq_lem_476, w'⟩ i) k.pred) (polynomial_rings_le_lem_340 ⟨linear_recurrence_eq_lem_476, w'⟩ a)))).exists
    exact ⟨k', fun x => p ^ j * C.θ M x i ^ k.pred, mul_ne_zero (pow_ne_zero j p0) (pow_ne_zero _ e), fun a =>
      (congrArg _ (funext fun x => (mul_assoc _ _ _).symm)).mp (h a)⟩
  · obtain ⟨T, t, rfl⟩ := (matrixDef_896 D M _ _ _ m h3 b S).2 c
    obtain ⟨f, a, e⟩ : ∃ f ∈ T, f y ≠ 0 := by
      by_contra! z
      exact n ⟨q, z⟩
    obtain ⟨i, P, h, -, rfl⟩ := t a
    obtain ⟨j, h⟩ := (sc (k' * i) _ (mul_comm _ k ▸ mvpoly_poly_weighted_homog_eq_lem_16 ((w' i _).2 ⟨P, h, fun _ _ => rfl⟩) k)).exists
    exact ⟨_, _, h, mul_ne_zero (pow_ne_zero j p0) (pow_ne_zero _ e), fun x z =>
      mul_eq_zero_of_right _ ((congrArg (· ^ k) (z.2 _ a)).trans (zero_pow w.1.ne'))⟩
  · have z := v.ν.pos c.2.1
    obtain ⟨-, l, e⟩ := fin_place_log_lt_lem (C := C) v c.1
    rw [map_div₀, map_pow, div_le_one (pow_pos z κ)]
    exact (a.2.1 y c.1).trans (pow_le_pow_left₀ (fin_place_log_lt_lem v c.1).1.le (e.trans_le ((div_le_one z).1
      ((map_div₀ v.ν _ _).symm.trans_le ((hu _).1 (c.2.2.1 l))))) κ)
  have t := witt_subspace_eq_lem_1516 (polynomial_rings_le_lem_340 w i) h3
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero linear_recurrence_eq_lem_476.ne'
  obtain ⟨P, p1, p2⟩ := (w' (k * κ) _).1 ((congrArg (D.ArtinGaloisNs1316 M · _) (by rw [Nat.succ_eq_add_one]; ring)).mp
    (witt_subspace_eq_lem_688 ((matrix_coeff_eq_of_mvpoly_poly_lem v (polynomial_rings_le_lem_340 w) h3).1 a).1 (mvpoly_poly_weighted_homog_eq_lem_16 t (κ * l))))
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (w' (k * κ) _).1 ((congrArg (D.ArtinGaloisNs1316 M · _) (by rw [Nat.succ_eq_add_one]; ring)).mp
    (mvpoly_poly_weighted_homog_eq_lem_16 t (κ + κ * l)))
  exact ⟨_, P, Q, p1, witt_subspace_eq_lem_336, (core_arithmetic_exists_lem_182 y₀ q).symm.trans_ne (pow_ne_zero _ n), fun y c z => by
    rw [← p2 y c, ← core_arithmetic_exists_lem_182 y c]
    simp only [pow_add]
    rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ z)]⟩

theorem polynomial_rings_eq_lem_496 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (sl : MatrixLinearNs806.SL) : IsPolynomialRingsEqPred1678 := fun norm_sum_eq_lem_28 cs D C _ _ => ⟨1, one_pos, fun p _ e _ _ j => by
  generalize e.v = v
  obtain ⟨k, w⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨T, t⟩ := (cs D (p ^ j) 3 three_pos).1
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 v.hp.1.one_lt
  obtain ⟨a, h⟩ := ((eventually_all_finset T).2 fun β _ => (eventually_imp_distrib_left (p := ArtinGaloisNs3002 D D (p ^ j) β)).2 fun b =>
    eventually_all.2 fun i => (show ∀ᶠ a : ℕ in atTop, ∀ y ∈ D.X, v.ν (cont_measurable_norm_eq_lem k β (C.θ 3 · i) y) ≤ p ^ a * val_iff_lem_8 C v y by
      obtain ⟨M, m, s⟩ := (sl D _ (core_arithmetic_eq_lem_7758 b)).1 3 three_pos
      obtain ⟨c, c0, h⟩ := ((norm_sum_eq_lem_28 D C p v k (M * 3) w (by omega) (dvd_mul_left _ _)).1 1 (cont_measurable_norm_eq_lem k β (C.θ 3 · i))).2
        (by rw [mul_one]; exact witt_subspace_eq_lem_1516 (s k _ (polynomial_rings_le_lem_340 w i)) (dvd_mul_right _ _))
      refine ((tendsto_pow_atTop_atTop_of_one_lt p1).eventually_ge_atTop (v.ν c)⁻¹).mono fun a q y z => le_trans ?_
        (mul_le_mul_of_nonneg_right q (fin_place_log_lt_lem v z).1.le)
      rw [le_inv_mul_iff₀ (v.ν.pos c0), ← map_mul, ← pow_one (val_iff_lem_8 C v y)]
      exact h.2.1 y z)).exists
  have u : ∀ α, ArtinGaloisNs3002 D D (p ^ j) α → ∀ y ∈ D.X, val_iff_lem_8 C v (mvpoly_poly_eq_lem_4 α y) ≤ p ^ a * val_iff_lem_8 C v y * v.ν (D.detDef_26 (coeff_deg_sum_mem_lem α) y) ^ k := fun α b y z => by
    obtain ⟨β, c, γ, g, e⟩ := t α b
    have b' : ArtinGaloisNs3002 D D (p ^ j) β := by
      have := complex_analytic_prop_lem_10 (matrix_linear_mem_lem_924 (inv_mem g)) b
      rwa [e, ← mul_assoc, show submoduleDef_162 γ⁻¹ * submoduleDef_162 γ = 1 from (L.matrix_linear_eq_lem_8980 γ).2, one_mul, one_mul] at this
    obtain ⟨-, i, q⟩ := fin_place_log_lt_lem (C := C) v (x := mvpoly_poly_eq_lem_4 α y) (b.2.1.2 y z)
    have := h β c b' i y z
    rwa [← polynomial_rings_eq_lem_5958 cn (polynomial_rings_le_lem_340 w i) g b' z, ← e, cont_measurable_norm_eq_lem, map_div₀, map_pow, div_le_iff₀ (pow_pos (v.ν.pos (polynomial_rings_ne_zero_lem_182 cn b z).1) k),
      ← q] at this
  refine ⟨a + a, k, polynomial_rings_le_lem_340 w, fun α b y z y' z' => ?_⟩
  have core_arithmetic_eq_lem_20322 := u _ (core_arithmetic_eq_lem_25606 b) (mvpoly_poly_eq_lem_4 α y') (b.2.1.2 y' z')
  have c := congrArg (v.ν · ^ k) ((polynomial_rings_ne_zero_lem_182 cn b z').2 α⁻¹)
  simp only [core_arithmetic_eq_lem_21856 b, matrix_mem_lem_142, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_21562 cn z', map_one, one_pow, map_mul, mul_pow] at c
  rw [← core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_21856 b, matrix_linear_ne_zero_lem_240] at core_arithmetic_eq_lem_20322
  have n1 := (fin_place_log_lt_lem (C := C) v z).1
  have polynomial_rings_not_lem_24 := (fin_place_log_lt_lem (C := C) v z').1
  refine (mul_le_mul (u α b y z) (mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_20322 (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  linear_combination (-(p : ℝ) ^ (a + a) * (val_iff_lem_8 C v (mvpoly_poly_eq_lem_4 α y') * (v.ν (D.detDef_26 (coeff_deg_sum_mem_lem α) y) ^ k * val_iff_lem_8 C v y))) * c⟩

theorem core_arithmetic_exists_lem_394 (hp : p.Prime) (h : ArtinGaloisNs3002 D D (p ^ j) α) {q} : CoreArithmeticNs816 q 1 (matrix_linear_prop_lem_860 p α) := by
  simpa only [Nat.cast_pow, norm_pow, polynomial_rings_exists_of_coeff_lem_6 hp, one_pow, inv_one] using norm_eq_lem_102 (q := q) h
theorem has_sum_eq_lem_32 (hp : p.Prime) {γ δ : matrixLinearDef_768 D.n} {k : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} (h : α ∈ CoreArithmeticNs1650 D j M k) (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (g' : δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) :
    submoduleDef_162 γ * α * submoduleDef_162 δ ∈ CoreArithmeticNs1650 D j M k :=
  ⟨by simpa only [one_mul, mul_one] using complex_analytic_prop_lem_10 (complex_analytic_prop_lem_10 (matrix_linear_mem_lem_924 g) h.1) (matrix_linear_mem_lem_924 g'), norm_le_lem_270.2 fun q => by
    simpa only [one_mul, mul_one, matrix_eq_lem_1392] using ((norm_le_lem_270.1 (matrix_eq_of_prime_lem_30 g hp) q).matrix_det_eq_zero_lem_2 (norm_le_lem_270.1 h.2 q) (norm_nonneg _) (core_arithmetic_mem_lem_976 γ)
      ((norm_le_lem_270.1 h.2 q).symm.core_arithmetic_eq_lem_12460 (norm_le_lem_1184 q M) (core_arithmetic_exists_lem_394 hp h.1))).matrix_det_eq_zero_lem_2 (norm_le_lem_270.1 (matrix_eq_of_prime_lem_30 g' hp) q) (norm_nonneg _)
        ((core_arithmetic_mem_lem_976 γ).polynomial_rings_eq_of_matrix_lem_20 (core_arithmetic_exists_lem_394 hp h.1)) matrix_linear_mem_lem_1998⟩

theorem card_prod_le_lem_40 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (sl : MatrixLinearNs806.SL) (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) : IsArtinGaloisExistsPred568 := by
  rintro D C p _ v j a M κ f u ⟨m, h3, cp⟩ ⟨k, w, hb⟩ F ⟨α, hα⟩
  classical
  obtain ⟨T, t1, t2, matrix_linear_le_lem_2088⟩ := (polynomial_rings_exists_lem_730 D 1 M m).2 p j u cp
  obtain ⟨f1, f2⟩ := (matrix_coeff_eq_of_mvpoly_poly_lem v w h3).1 F
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 v.hp.1.one_lt
  have p0 : (0 : ℝ) < p := one_pos.trans p1
  have sumDef_200 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have polynomial_rings_exists_of_coeff_lem_6 := fun x q => (fin_place_log_lt_lem (C := C) v (x := x) q).1
  have IsMatrixLinearLePred76 : ∀ β ∈ CoreArithmeticNs1650 D j M u, ∀ y ∈ D.X, mvpoly_poly_eq_lem_4 β y ∈ D.X := fun β b => b.1.2.1.2
  obtain ⟨R, hR⟩ : ∃ R : CoreArithmeticNs1920 D.n ℚ → IsPolynomialRingsEqPred490 D.n ℝ → ℝ, ∀ β y, R β y = val_iff_lem_8 C v (mvpoly_poly_eq_lem_4 β y) / (v.ν (D.detDef_26 (coeff_deg_sum_mem_lem β) y) ^ k * val_iff_lem_8 C v y) :=
    ⟨_, fun _ _ => rfl⟩
  have dp : ∀ β ∈ CoreArithmeticNs1650 D j M u, ∀ y ∈ D.X, 0 < v.ν (D.detDef_26 (coeff_deg_sum_mem_lem β) y) ^ k * val_iff_lem_8 C v y := fun β b y q =>
    mul_pos (pow_pos (v.ν.pos (polynomial_rings_ne_zero_lem_182 cn b.1 q).1) k) (polynomial_rings_exists_of_coeff_lem_6 y q)
  have sc : ∀ β ∈ CoreArithmeticNs1650 D j M u, ∃ c : ℂ, ∀ y ∈ D.X, v.ν c * R β y ≤ 1 ∧ 1 ≤ p ^ (a + 1) * (v.ν c * R β y) := fun β b => by
    have o : ∀ y ∈ D.X, ∀ y' ∈ D.X, R β y ≤ p ^ a * R β y' := fun y q y' q' => by
      rw [hR, hR, ← mul_div_assoc, div_le_div_iff₀ (dp β b y q) (dp β b y' q'), mul_assoc ((p : ℝ) ^ a)]
      exact hb β b.1 y q y' q'
    have u := fun y q => le_csSup ⟨_, Set.forall_mem_image.2 fun y q => o y q _ sumDef_200⟩ (Set.mem_image_of_mem (R β) (x := y) q)
    obtain ⟨n, n1, polynomial_rings_not_lem_24⟩ := exists_mem_Ioc_zpow ((hR β _ ▸ div_pos (polynomial_rings_exists_of_coeff_lem_6 _ (IsMatrixLinearLePred76 β b _ sumDef_200)) (dp β b _ sumDef_200)).trans_le (u _ sumDef_200)) p1
    refine ⟨(p : ℂ) ^ (n + 1), fun y q => ?_⟩
    rw [map_zpow₀, v.hp.2, inv_zpow, inv_mul_le_one₀ (zpow_pos p0 _), mul_left_comm, one_le_inv_mul₀ (zpow_pos p0 _),
      zpow_add_one₀ p0.ne', pow_succ, mul_right_comm]
    exact ⟨(u y q).trans (zpow_add_one₀ p0.ne' n ▸ polynomial_rings_not_lem_24), mul_le_mul_of_nonneg_right (n1.le.trans (csSup_le
      ⟨_, _, sumDef_200, rfl⟩ (Set.forall_mem_image.2 fun y' q' => o y' q' y q))) p0.le⟩
  choose! c hc using sc
  choose! ρ r1 r2 using matrix_linear_le_lem_2088
  have s0 : ∀ y ∈ D.X, 0 ≤ matrix_linear_le_lem_4 C v κ f y ∧ matrix_linear_le_lem_4 C v κ f y ≤ 1 := fun y q =>
    ⟨div_nonneg (v.ν.nonneg _) (pow_pos (polynomial_rings_exists_of_coeff_lem_6 y q) κ).le, (div_le_one (pow_pos (polynomial_rings_exists_of_coeff_lem_6 y q) κ)).2 (f2 y q)⟩
  have s1 : ∀ β ∈ CoreArithmeticNs1650 D j M u, ∀ y ∈ D.X, cont_measurable_norm_eq_lem (k * κ) (ρ β) f y = cont_measurable_norm_eq_lem (k * κ) β f y := fun β b y q => by
    obtain ⟨h, γ, g, e⟩ := r1 β b
    rw [← polynomial_rings_eq_lem_5958 cn f1 g (t2 h).1 q, ← e]
  have s2 : ∀ β ∈ CoreArithmeticNs1650 D j M u, ∀ y ∈ D.X, matrix_linear_le_lem_4 C v κ f (mvpoly_poly_eq_lem_4 (ρ β) y) = matrix_linear_le_lem_4 C v κ f (mvpoly_poly_eq_lem_4 β y) := fun β b y q => by
    obtain ⟨h, γ, g, e⟩ := r1 β b
    have z := IsMatrixLinearLePred76 _ (t2 h) y q
    have n0 := pow_ne_zero (k * κ) (v.ν.pos (matrix_eq_lem_2290 γ ▸ (polynomial_rings_ne_zero_lem_182 cn (matrix_linear_mem_lem_924 g) z).1)).ne'
    rw [congrArg (mvpoly_poly_eq_lem_4 · y) e, core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_4192, matrix_linear_le_lem_4, matrix_linear_le_lem_4, f1.2 γ g _ z, show val_iff_lem_8 C v (arithmeticAction γ _) = _ * val_iff_lem_8 C v _ from
      (iSup_congr fun i => (congrArg v.ν ((w i).2 γ (core_arithmetic_le_lem_6248 h3 g) _ z)).trans (map_mul _ _ _)).trans
        (Real.mul_iSup_of_nonneg (v.ν.nonneg _) _).symm, map_mul, map_pow, map_pow, mul_pow, ← pow_mul, mul_div_mul_left _ _ n0]
  have finrankDef_12 : ∀ β ∈ T, (fun y => c β ^ κ * cont_measurable_norm_eq_lem (k * κ) β f y) ∈ CoreArithmeticNs3660 D := fun β b =>
    (CoreArithmeticNs3660 D).smul_mem (((sl D _ (core_arithmetic_eq_lem_7758 (t2 b).1)).1 M m).choose_spec.2 _ f f1).1 _
  have e : ∀ y ∈ D.X, matrix_linear_le_lem_4 C v (T.card * κ) (fun y => ∏ β ∈ T, c β ^ κ * cont_measurable_norm_eq_lem (k * κ) β f y) y =
      ∏ β ∈ T, (v.ν (c β) * R β y) ^ κ * matrix_linear_le_lem_4 C v κ f (mvpoly_poly_eq_lem_4 β y) := fun y q => by
    rw [matrix_linear_le_lem_4, map_prod, mul_comm T.card, pow_mul, ← Finset.prod_const, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun β b => ?_
    have := (polynomial_rings_exists_of_coeff_lem_6 _ (IsMatrixLinearLePred76 β (t2 b) y q)).ne'
    simp only [hR, cont_measurable_norm_eq_lem, matrix_linear_le_lem_4, map_mul, map_pow, map_div₀, mul_pow, div_pow, pow_mul]
    field_simp
  have n0 : ∀ β ∈ T, ∀ y ∈ D.X, 0 ≤ v.ν (c β) * R β y := fun β b y q =>
    pos_of_mul_pos_right (one_pos.trans_le (hc β (t2 b) y q).2) (pow_pos p0 _).le |>.le
  have l1 : ∀ y ∈ D.X, ∀ β ∈ T, _ ≤ matrix_linear_le_lem_4 C v κ f (mvpoly_poly_eq_lem_4 β y) := fun y q β b => (e y q).trans_le (by
    have u := fun β b => mul_le_of_le_one_left (s0 _ (IsMatrixLinearLePred76 β (t2 b) y q)).1 (pow_le_one₀ (n := κ) (n0 β b y q) (hc β (t2 b) y q).1)
    have u0 := fun β b => mul_nonneg (pow_nonneg (n0 β b y q) κ) (s0 _ (IsMatrixLinearLePred76 β (t2 b) y q)).1
    rw [← Finset.mul_prod_erase T _ b]
    exact (mul_le_of_le_one_right (u0 β b) (Finset.prod_le_one₀ (fun β b => u0 β (Finset.mem_of_mem_erase b)) fun β b =>
      (u β (Finset.mem_of_mem_erase b)).trans (s0 _ (IsMatrixLinearLePred76 β (t2 (Finset.mem_of_mem_erase b)) y q)).2)).trans (u β b))
  have ne : T.Nonempty := ⟨_, (r1 α hα).1⟩
  refine ⟨T.card, fun y => ∏ β ∈ T, c β ^ κ * cont_measurable_norm_eq_lem (k * κ) β f y, ne.card_pos, t1, (matrix_coeff_eq_of_mvpoly_poly_lem v w h3).2 ⟨⟨(congrArg (· ∈ CoreArithmeticNs3660 D)
    (Finset.prod_fn T _)).mp ((CoreArithmeticNs3660 D).prod_mem finrankDef_12), fun γ g y q => ?_⟩, fun y q => (div_le_one (pow_pos (polynomial_rings_exists_of_coeff_lem_6 y q) _)).1 ((l1 y q _ ne.choose_spec).trans
      (s0 _ (IsMatrixLinearLePred76 _ (t2 ne.choose_spec) y q)).2)⟩, fun y q => ⟨fun β b => ⟨s2 β b y q ▸ l1 y q _ (r1 β b).1, fun n o => ?_⟩, ?_⟩⟩
  · have h : ∀ β ∈ T, β * submoduleDef_162 γ ∈ CoreArithmeticNs1650 D j M u := fun β b => by
      simpa only [show submoduleDef_162 (1 : matrixLinearDef_768 D.n) = 1 from L.matrix_eq_lem_1670, one_mul] using has_sum_eq_lem_32 v.hp.1 (t2 b) (one_mem _) g
    have i : Set.InjOn (fun β => ρ (β * submoduleDef_162 γ)) T := fun β b β' b' z => by
      obtain ⟨-, δ, c, e⟩ := r1 _ (h β b)
      obtain ⟨-, δ', c', e'⟩ := r1 _ (h β' b')
      refine (r2 β (t2 b) β ⟨b, 1, one_mem _, by rw [show submoduleDef_162 1 = 1 from L.matrix_eq_lem_1670, one_mul]⟩).trans (r2 β (t2 b) β'
        ⟨b', δ * δ'⁻¹, mul_mem c (inv_mem c'), (IsUnit.of_mul_eq_one (M := CoreArithmeticNs1920 D.n ℚ) _ (L.matrix_linear_eq_lem_8980 γ).1).mul_right_cancel ?_⟩).symm
      refine e.trans (Eq.symm ((mul_assoc _ _ _).trans ((congrArg _ e').trans ?_)))
      rw [← mul_assoc, ← core_arithmetic_eq_lem_18252, inv_mul_cancel_right]
      exact congrArg _ z.symm
    simp only [← core_arithmetic_eq_lem_4192, polynomial_rings_mem_lem_626 cn (matrix_linear_mem_lem_924 g) q, Finset.prod_mul_distrib, Finset.prod_const, matrix_eq_lem_2290]
    rw [Finset.prod_nbij (f := fun β => cont_measurable_norm_eq_lem (k * κ) (β * submoduleDef_162 γ) f y) (g := fun β => cont_measurable_norm_eq_lem (k * κ) β f y) _ (fun β b => (r1 _ (h β b)).1) i (Finset.surjOn_of_injOn_of_card_le _ (fun β b => (r1 _ (h β b)).1) i le_rfl)
      fun β b => (s1 _ (h β b) y q).symm]
    ring
  · have matrix_linear_le_lem_368 := fun f h => ((ho D).2.1 f h).1 y q
    have c1 : ContinuousWithinAt (fun x => c (ρ β) ^ κ / D.detDef_26 (coeff_deg_sum_mem_lem β) x ^ (k * κ) *
        ∏ β ∈ T.erase (ρ β), c β ^ κ * cont_measurable_norm_eq_lem (k * κ) β f x) D.X y := (continuousWithinAt_const.div
      ((matrix_linear_le_lem_368 _ ((ho D).1 _)).pow _) (pow_ne_zero _ (polynomial_rings_ne_zero_lem_182 cn b.1 q).1)).mul (tendsto_finsetProd _ fun β b =>
        matrix_linear_le_lem_368 _ (finrankDef_12 β (Finset.mem_of_mem_erase b)).1)
    have c2 := (o.comp_tendsto (((continuous_const.matrix_mulVec continuous_id).continuousWithinAt (x := y)).tendsto_nhdsWithin
      (IsMatrixLinearLePred76 β b))).trans ((((LinearMap.toContinuousLinearMap (submoduleMatrixMatrixDef_2 β).mulVecLin).isBigO_sub _ y).congr_left
        fun x => mulVec_sub (submoduleMatrixMatrixDef_2 β) x y).norm_norm.pow n)
    refine ((c1.tendsto.isBigO_one ℝ).mul c2).congr' (eventually_nhdsWithin_of_forall fun x z => ?_)
      (.of_forall fun x => one_mul _)
    simp only [← Finset.mul_prod_erase T _ (r1 β b).1, s1 β b x z]
    rw [cont_measurable_norm_eq_lem, mul_right_comm, div_mul_eq_mul_div, mul_div_assoc]
    rfl
  obtain ⟨β, b, h⟩ := T.exists_min_image (fun β => matrix_linear_le_lem_4 C v κ f (mvpoly_poly_eq_lem_4 β y)) ne
  refine ⟨β, t2 b, ?_⟩
  rw [e y q, pow_mul _ _ T.card, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => (s0 _ (IsMatrixLinearLePred76 β (t2 b) y q)).1) fun β' b' => (h β' b').trans ?_
  rw [← mul_assoc, pow_mul, ← mul_pow]
  exact le_mul_of_one_le_left (s0 _ (IsMatrixLinearLePred76 β' (t2 b') y q)).1 (one_le_pow₀ (hc β' (t2 b') y q).2)

end PureShimura.CoreArithmeticNs1968.Q
