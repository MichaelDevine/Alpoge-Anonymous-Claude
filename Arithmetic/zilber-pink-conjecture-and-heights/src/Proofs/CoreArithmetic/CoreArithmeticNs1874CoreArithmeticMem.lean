import Proofs.CoreArithmetic.CoreArithmeticNs1874ArtinGaloisNs1334
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452.CoreArithmeticNs1874
open Matrix PureShimura.L MatrixLinearNs2 IsLocalRing
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open CoreArithmeticNs1734 (WittSubspaceNs282)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {Λ : ArtinGaloisFramesNs l} {p ε : ℕ} {K F : Type} [Field K] [Field F] {ϱ h_step_hyp_29182 t : CoreArithmeticNs1920 n F}
theorem core_arithmetic_mem_lem_840 {O : ValuationSubring F} (γ : CoreArithmeticNs1036 H O.toSubring) (h : ϱ ∈ N H Λ O.toSubring) (e : ϱ * h_step_hyp_29182 = 1)
    (a : t ∈ T H O.toSubring) : ϱ * t * h_step_hyp_29182 ∈ T H O.toSubring := by
  have δ := (γ.map O.toSubring.subtype).d
  obtain ⟨w, m⟩ := abs_exists_lem_422 γ h
  have k := mul_mem (mul_mem h.1 (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 a)) (inv_eq_right_inv e ▸ (core_arithmetic_mem_lem_852 δ.toArtinGaloisNs636 h.1).1)
  exact δ.tor (matrix_linear_mem_lem_466 δ.toArtinGaloisNs636 k) (core_arithmetic_mem_lem_852 δ.toArtinGaloisNs636 k).2.1 ((m.core_arithmetic_eq_lem_90 e).mvpolyPolyDef_12 (m.mul (core_arithmetic_eq_lem_3398 a))) fun i => MatrixLinearNs2.matrix_linear_mem_lem_2114 γ.d.two k i i
theorem core_arithmetic_mem_lem_490 (γ : CoreArithmeticNs1036 H F) (τ : F ≃+* F) (h : ϱ ∈ G H Λ ⊤) (a : ϱ⁻¹ * ϱ.map τ ∈ N H Λ ⊤) {c : ℕ} (d : n.factorial ∣ c) :
    ϱ⁻¹ * ϱ.map (τ ^ c : F ≃+* F) ∈ T H ⊤ := by
  obtain ⟨h1, h2, -⟩ := core_arithmetic_mem_lem_852 γ.d.toArtinGaloisNs636 h
  obtain ⟨a1, w, m, -⟩ := γ.d.combinatorics_graph_mem_lem_20 a
  have k := mul_mem h1 (combinatorics_graph_mem_lem_60 ((τ ^ c : F ≃+* F) : F →+* F) γ.d.two (fun _ _ => trivial) h)
  refine γ.d.tor (matrix_linear_mem_lem_466 γ.d.toArtinGaloisNs636 k) (core_arithmetic_mem_lem_852 γ.d.toArtinGaloisNs636 k).2.1 (fun i j f => computable_eq_lem_826 τ h2 m c i j fun z => f (sub_eq_zero.2 ?_))
    fun _ => trivial
  rw [z, Module.End.pow_apply]
  exact Function.IsPeriodicPt.trans_dvd (convex_measure_exists_lem_240 H.wt w.injective (fun a => (m.ex γ.d.toArtinGaloisNs636 a1 a).imp fun _ => And.left) j) d
variable (E : WittSubspaceNs282 p ε K F)
theorem submodule_le_lem_24 (j : ℕ) : (∀ a, E.ι ((E.σ ^ j : K ≃+* K) a) = (E.s ^ j : F ≃+* F) (E.ι a)) ∧ (E.s ^ j : F ≃+* F) E.v = E.v ∧
    (∀ a, E.σ a = a → (E.σ ^ j : K ≃+* K) a = a) ∧ ∀ a, (E.s ^ j : F ≃+* F) a = E.s^[j] a := by
  induction j with
  | zero => exact ⟨fun _ => rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩
  | succ j ih =>
    rw [pow_succ', pow_succ', Function.iterate_succ']
    exact ⟨fun a => (E.galois_mem_lem_4.1 _).symm.trans (congrArg E.s (ih.1 a)), (congrArg E.s ih.2.1).trans E.galois_mem_lem_4.2.1,
      fun a h => (congrArg E.σ (ih.2.2.1 a h)).trans h, fun a => congrArg E.s (ih.2.2.2 a)⟩
theorem convexMeasureDef_12 {u : Fˣ} (h : u ∈ E.O.toSubring.toSubmonoid.units) {j : ℕ} (e : (E.s ^ j : F ≃+* F) u = u) :
    E.v⁻¹.1 * (u.1 ^ (p ^ j - 1) - 1) ∈ E.O := by
  have k : ∀ j, ∀ x : E.O, ∃ y : E.O, y.1 = E.s^[j] x ∧ residue E.O y = residue E.O x ^ p ^ j := fun j x => by
    induction j with
    | zero => exact ⟨x, rfl, by simp⟩
    | succ j ih =>
      obtain ⟨y, a, b⟩ := ih
      refine ⟨⟨_, (E.iso _).1.2 y.2⟩, by rw [Function.iterate_succ_apply', ← a], ?_⟩
      rw [pow_succ, pow_mul, ← b, ← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, val_lt_of_mvpoly_poly_lem_10 E.val_exists_of_mvpoly_poly_lem.2.1]
      have := ((E.iso _).2.2 y.2).1
      rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val] at this
  obtain ⟨y, a, b⟩ := k j ⟨u.1, h.1⟩
  rw [eq_comm, ← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, val_lt_of_mvpoly_poly_lem_10 E.val_exists_of_mvpoly_poly_lem.2.1] at b
  refine (mvpoly_poly_tot_deg_iff_lem_10 (A := E.O.toSubring) h).1 ?_
  rw [mul_assoc, sub_mul, pow_sub_one_mul (pow_pos E.val_exists_of_mvpoly_poly_lem.2.2.2.2.1.pos j).ne', one_mul]
  nth_rw 2 [← e]
  rwa [(submodule_le_lem_24 E j).2.2.2, ← a]
theorem core_arithmetic_prop_lem_3218 (γ : CoreArithmeticNs1036 H E.W.toSubring) {g y b : CoreArithmeticNs1920 n K} {m : ℕ → Fin l → ℤ} (h : ϱ ∈ G H Λ ⊤) (matrixLinearDef_936 : g ∈ G H Λ ⊤)
    (a : ϱ⁻¹ * ϱ.map E.s ∈ N H Λ E.O.toSubring) (bs : b.map E.σ = b) (core_arithmetic_le_lem_1694 : g⁻¹ * (y * g).map E.σ ∈ G H Λ E.W.toSubring)
    (y2 : ϱ⁻¹ * y.map E.ι * ϱ ∈ T H E.O.toSubring) (h_val_hyp_172 : ϱ⁻¹ * y.map E.ι * ϱ * artin_galois_eq_lem_1714 H (coeff_abs_eq_zero_lem E m) = ϱ⁻¹ * b.map E.ι * ϱ)
    (pl : ∀ j ∈ G H Λ (⊤ : Subring K), ConvexMeasureNs1758 E.O.toSubring E.v (ϱ⁻¹ * j.map E.ι * ϱ) 1 → g⁻¹ * j * g ∈ G H Λ E.W.toSubring)
    {c : ℕ} (hc : c = n.factorial * ε.factorial) : g⁻¹ * g.map (E.σ ^ (c * (p ^ c - 1)) : K ≃+* K) ∈ G H Λ E.W.toSubring := by
  have h_zmod_eq_hyp_30 := (convexMeasureDef_680 E γ).d.toArtinGaloisNs636
  have h_matrix_hyp_46 := (diffOnDiffProdDef E γ).d.toArtinGaloisNs636
  obtain ⟨r1, r2, matrix_linear_le_lem_238⟩ := core_arithmetic_mem_lem_852 h_matrix_hyp_46 h
  obtain ⟨g1, g2, coreArithmeticDef_2204⟩ := core_arithmetic_mem_lem_852 h_zmod_eq_hyp_30 matrixLinearDef_936
  have cs : ∀ M : CoreArithmeticNs1920 n K, (M.map (E.σ ^ c : K ≃+* K)).map E.ι = (M.map E.ι).map (E.s ^ c : F ≃+* F) := fun M =>
    Matrix.ext fun _ _ => (submodule_le_lem_24 E c).1 _
  have fx : ∀ M : CoreArithmeticNs1920 n K, ϱ⁻¹ * M.map E.ι * ϱ ∈ T H ⊤ → (ϱ⁻¹ * M.map E.ι * ϱ).map (E.s ^ c : F ≃+* F) =
      ϱ⁻¹ * (M.map (E.σ ^ c : K ≃+* K)).map E.ι * ϱ := fun M d => by
    have := congrArg (· * (ϱ⁻¹.map (E.s ^ c : F ≃+* F) * ϱ)) (core_arithmetic_eq_lem_13956 (core_arithmetic_mem_lem_490 (diffOnDiffProdDef E γ) E.s h ⟨convex_measure_prop_lem_922 le_top a.1, a.2⟩ (c := c)
      (hc ▸ dvd_mul_right _ _)) (core_arithmetic_mem_lem_750 ((E.s ^ c : F ≃+* F) : F →+* F) (fun _ _ => trivial) d))
    simp only [RingHom.coe_coe, mul_assoc, matrix_linear_eq_of_ideal_lem (matrix_prime_eq_lem_4 (E.s ^ c : F ≃+* F) r2), matrix_linear_le_lem_238, mul_one] at this
    rw [mul_assoc ϱ⁻¹, ← this, cs]
    simp only [Matrix.map_mul, mul_assoc, matrix_linear_eq_of_ideal_lem (matrix_prime_eq_lem_4 (E.s ^ c : F ≃+* F) r2)]
  have z : (E.s ^ c : F ≃+* F) E.ζ = E.ζ := by
    have := NeZero.of_pos E.val_exists_of_mvpoly_poly_lem.2.2.2.2.2
    obtain ⟨i, hi⟩ : E.ζ.1 ∈ Set.range fun i : Fin ε => E.ζ.1 ^ i.1 :=
      ((deriv_val_exists_of_mvpoly_poly_lem E).eq_pow_of_pow_eq_one (deriv_val_exists_of_mvpoly_poly_lem E).1).elim fun i h => ⟨⟨i, h.1⟩, h.2⟩
    rw [(submodule_le_lem_24 E c).2.2.2, ← hi]
    exact Function.IsPeriodicPt.trans_dvd (convex_measure_exists_lem_240 (fun i : Fin ε => E.ζ.1 ^ i.1) E.s.injective (fun i =>
      ((deriv_val_exists_of_mvpoly_poly_lem E).eq_pow_of_pow_eq_one (by rw [← map_pow, pow_right_comm, (deriv_val_exists_of_mvpoly_poly_lem E).1, one_pow, map_one])).elim
        fun i h => ⟨⟨i, h.1⟩, h.2⟩) i) (hc ▸ dvd_mul_left _ _)
  have IsWittSubspaceLtPred50 : y.map (E.σ ^ c : K ≃+* K) = y := by
    have := congrArg (·.map (E.s ^ c : F ≃+* F)) h_val_hyp_172
    beta_reduce at this
    rw [Matrix.map_mul, fx y (core_arithmetic_mem_lem_592 y2), fx b (h_val_hyp_172 ▸ mul_mem (core_arithmetic_mem_lem_592 y2) (matrix_linear_mem_lem_2716 _)),
      show b.map (E.σ ^ c : K ≃+* K) = b from Matrix.ext fun i j => (submodule_le_lem_24 E c).2.2.1 _ (artinGaloisDef_934 bs i j), ← h_val_hyp_172,
      show (artin_galois_eq_lem_1714 H (coeff_abs_eq_zero_lem E m)).map (E.s ^ c : F ≃+* F) = artin_galois_eq_lem_1714 H (coeff_abs_eq_zero_lem E m) by
        rw [artin_galois_eq_lem_1714, diagonal_map (map_zero _)]
        simp only [prod_mem_lem_172, submoduleDef_176, Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀, Units.val_neg, map_neg,
          Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, z, (submodule_le_lem_24 E c).2.1]] at this
    exact map_injective E.ι.injective ((IsUnit.of_mul_eq_one _ matrix_linear_le_lem_238).mul_left_cancel ((IsUnit.of_mul_eq_one _ r2).mul_right_cancel
      ((IsUnit.of_mul_eq_one _ (matrix_linear_eq_lem_11394 _)).mul_right_cancel this)))
  have sg : ∀ {M}, M ∈ G H Λ E.W.toSubring → ∀ j : ℕ, M.map (E.σ ^ j : K ≃+* K) ∈ G H Λ E.W.toSubring := fun a j => by
    induction j with
    | zero => exact a
    | succ j ih => rw [pow_succ']; exact combinatorics_graph_mem_lem_60 (E.σ : K →+* K) h_zmod_eq_hyp_30.two (core_arithmetic_mem_lem_1062 E) ih
  have k : ∀ j : ℕ, ∃ u : CoreArithmeticNs1920 n K, g⁻¹ * u * g.map (E.σ ^ j : K ≃+* K) ∈ G H Λ E.W.toSubring ∧
      ϱ⁻¹ * u.map E.ι * ϱ ∈ T H E.O.toSubring ∧ u.map (E.σ ^ c : K ≃+* K) = u := fun j => by
    induction j with
    | zero => exact ⟨1, by rw [mul_one]; exact coreArithmeticDef_2204.symm ▸ one_mem _, by
        rw [Matrix.map_one _ E.ι.map_zero E.ι.map_one, mul_one, matrix_linear_le_lem_238]; exact one_mem _, Matrix.map_one _ (map_zero _) (map_one _)⟩
    | succ j ih =>
      obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := ih
      refine ⟨(y * u).map E.σ, ?_, ?_, ?_⟩
      · convert mul_mem core_arithmetic_le_lem_1694 (combinatorics_graph_mem_lem_60 (E.σ : K →+* K) h_zmod_eq_hyp_30.two (core_arithmetic_mem_lem_1062 E) u1) using 1
        simp only [Matrix.map_mul, mul_assoc, RingHom.coe_coe, matrix_linear_eq_of_ideal_lem (matrix_prime_eq_lem_4 E.σ g2), pow_succ']
        rfl
      · convert core_arithmetic_mem_lem_840 (core_arithmetic_eq_lem_11810 E γ) a (matrix_linear_exists_lem_1462 matrix_linear_le_lem_238 (matrix_prime_eq_lem_4 E.s r2)) (core_arithmetic_mem_lem_750 (E.s : F →+* F) (fun a => (E.iso a).1.2) (mul_mem y2 core_arithmetic_eq_lem_20322)) using 1
        simp only [Matrix.map_mul, mul_assoc, RingHom.coe_coe, matrix_linear_eq_of_ideal_lem (matrix_prime_eq_lem_4 E.s r2), LinearRecurrenceNs138]
      · rw [show ((y * u).map E.σ).map (E.σ ^ c : K ≃+* K) = ((y * u).map (E.σ ^ c : K ≃+* K)).map E.σ from
          Matrix.ext fun _ _ => DFunLike.congr_fun ((pow_succ E.σ c).symm.trans (pow_succ' E.σ c)) _,
          Matrix.map_mul (f := (E.σ ^ c : K ≃+* K)), IsWittSubspaceLtPred50, wittMvpolyPolyDef_84]
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := k c
  have linear_recurrence_eq_lem_500 : ∀ j : ℕ, g⁻¹ * u ^ j * g.map (E.σ ^ (c * j) : K ≃+* K) ∈ G H Λ E.W.toSubring ∧
      ϱ⁻¹ * (u ^ j).map E.ι * ϱ = (ϱ⁻¹ * u.map E.ι * ϱ) ^ j ∧ (u ^ j).map (E.σ ^ c : K ≃+* K) = u ^ j := fun j => by
    induction j with
    | zero => exact ⟨by rw [pow_zero, mul_one]; exact coreArithmeticDef_2204.symm ▸ one_mem _, by
        rw [pow_zero, Matrix.map_one _ E.ι.map_zero E.ι.map_one, mul_one, matrix_linear_le_lem_238, pow_zero], Matrix.map_one _ (map_zero _) (map_one _)⟩
    | succ j ih =>
      refine ⟨?_, by rw [pow_succ', pow_succ', ← ih.2.1]; simp only [Matrix.map_mul, mul_assoc, matrix_linear_eq_of_ideal_lem r2],
        by rw [pow_succ', Matrix.map_mul, wittMvpolyPolyDef_84, ih.2.2]⟩
      convert mul_mem u1 (sg ih.1 c) using 1
      rw [mul_add_one c, add_comm (c * j), pow_add E.σ]
      simp only [Matrix.map_mul, mul_assoc, matrix_linear_eq_of_ideal_lem (matrix_prime_eq_lem_4 (E.σ ^ c : K ≃+* K) g2), pow_succ', ih.2.2]
      rfl
  obtain ⟨witt_subspace_eq_lem_336, -, core_arithmetic_exists_lem_182⟩ := core_arithmetic_mem_lem_852 h_zmod_eq_hyp_30 (pl (u ^ (p ^ c - 1)) (pow_mem (sum_eq_zero_lem_152 (convexMeasureDef_680 E γ) E.ι (by
    have := mul_mem (mul_mem h (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 (core_arithmetic_mem_lem_592 core_arithmetic_eq_lem_20322))) r1
    rwa [mul_assoc ϱ⁻¹, matrix_linear_eq_of_ideal_lem r2, mul_assoc _ ϱ, r2, mul_one] at this)) _) (by
      have f := fx u (core_arithmetic_mem_lem_592 core_arithmetic_eq_lem_20322)
      obtain ⟨d, d1, d2⟩ := coeff_iff_lem_50.1 core_arithmetic_eq_lem_20322
      rw [wittMvpolyPolyDef_84, d2] at f
      rw [(linear_recurrence_eq_lem_500 _).2.1, d2, artin_galois_eq_lem_1714, diagonal_pow, ConvexMeasureNs1758, ← diagonal_one, diagonal_sub, ← diagonal_smul]
      refine core_arithmetic_iff_lem_516.2 fun i j => ?_
      rw [diagonal_apply]
      split_ifs
      · exact convexMeasureDef_12 E (matrix_linear_mem_lem_1000 d1 _) (by simpa [artin_galois_eq_lem_1714] using artinGaloisDef_934 f i i)
      · exact zero_mem _))
  have := mul_mem witt_subspace_eq_lem_336 (linear_recurrence_eq_lem_500 (p ^ c - 1)).1
  rwa [← matrix_linear_eq_of_ideal_lem g2 (g.map _), ← mul_assoc _ g, matrix_linear_eq_of_ideal_lem core_arithmetic_exists_lem_182] at this
theorem matrix_linear_prop_of_matrix_lem : CoreArithmeticNs1734.IsPolynomialRingsEqPred248 := fun la ta n l H σ => by
  obtain ⟨c0, p0, h0⟩ := σ.submoduleZmodDef_2
  obtain ⟨c1, -, h1⟩ := la n l H σ
  obtain ⟨c2, -, h2⟩ := ta n l H σ
  refine ⟨c0 + c1 + c2, by omega, fun Λ p ε K F _ _ E μ b ϱ hp c hb bs h d a => ?_⟩
  have pr := E.val_exists_of_mvpoly_poly_lem.2.2.2.2.1
  have u : ∀ c < p, IsUnit (c.factorial : E.W.toSubring) := fun c f => core_arithmetic_eq_of_prime_lem_4 E (pr.coprime_iff_not_dvd.2 fun z =>
    (pr.dvd_factorial.1 z).not_gt f).symm
  have γ : CoreArithmeticNs1036 H E.W.toSubring := ⟨(h0 c0 le_rfl _ (u _ (by omega))).1, (h0 c0 le_rfl _ (u _ (by omega))).2⟩
  have h_zmod_eq_hyp_30 := (convexMeasureDef_680 E γ).d.toArtinGaloisNs636
  have h_matrix_hyp_46 := (diffOnDiffProdDef E γ).d.toArtinGaloisNs636
  have h_eq_hyp_7368 := core_arithmetic_eq_lem_11810 E γ
  obtain ⟨r1, r2, matrix_linear_le_lem_238⟩ := core_arithmetic_mem_lem_852 h_matrix_hyp_46 h
  obtain ⟨w, m, hw, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, ⟨s, s1, w', s2, witt_subspace_eq_lem_2272⟩, g, matrixLinearDef_936, ν, hν, ⟨k, linear_recurrence_eq_lem_486, r⟩, y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := schemes_curves_exists_lem_216 E γ
    (core_arithmetic_eq_lem_23120 E γ (u c2 (by omega)) (core_arithmetic_eq_of_prime_lem_4 E (Nat.coprime_of_lt_prime E.val_exists_of_mvpoly_poly_lem.2.2.2.2.2.ne' (by omega) pr).symm) h2)
    (core_arithmetic_prop_of_ideal_lem E γ (u c1 (by omega)) h1) (by omega) c hb bs h r2 d (a _ (.inl rfl)) (a _ (.inr rfl))
  obtain ⟨g1, g2, coreArithmeticDef_2204⟩ := core_arithmetic_mem_lem_852 h_zmod_eq_hyp_30 matrixLinearDef_936
  obtain ⟨linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := core_arithmetic_mem_lem_852 h_matrix_hyp_46 linear_recurrence_eq_lem_486
  have h_step_hyp_20378 := matrix_linear_exists_lem_1462 (combinatorics_graph_eq_lem_540 (H := H) ν E.v) linear_recurrence_eq_lem_320
  have r' : ϱ⁻¹ = k⁻¹ * H.tensorPower (-ν) E.v * g⁻¹.map E.ι := inv_eq_right_inv (r ▸ matrix_linear_exists_lem_1462 (matrix_prime_eq_lem_4 E.ι g2) h_step_hyp_20378)
  obtain ⟨t, t1, t2, k₀, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := absDef E h_step_hyp_20378 (w := w) (by
    rwa [r', r, Matrix.map_mul, CoreArithmeticNs3552, mul_assoc, matrix_linear_eq_of_ideal_lem (matrix_prime_eq_lem_4 E.ι coreArithmeticDef_2204)] at hw) γ hν linear_recurrence_eq_lem_486 rfl m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 (fun i f => f.2) (by omega)
  replace matrix_linear_le_lem_2088 := matrix_linear_le_lem_906 inf_le_left matrix_linear_le_lem_2088
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := core_arithmetic_mem_lem_852 h_zmod_eq_hyp_30 (mul_mem matrix_linear_le_lem_2088 s1)
  have sg : ∀ {M}, M ∈ G H Λ E.W.toSubring → M.map E.σ ∈ G H Λ E.W.toSubring := combinatorics_graph_mem_lem_60 (E.σ : K →+* K) h_zmod_eq_hyp_30.two (core_arithmetic_mem_lem_1062 E)
  have pl : ∀ j ∈ G H Λ (⊤ : Subring K), ConvexMeasureNs1758 E.O.toSubring E.v (ϱ⁻¹ * j.map E.ι * ϱ) 1 →
      (g * (k₀ * s))⁻¹ * j * (g * (k₀ * s)) ∈ G H Λ E.W.toSubring := fun j a b => by
    have := mul_mem (mul_mem witt_subspace_eq_lem_336 (sum_eq_lem_52 E γ hν (mul_mem (mul_mem g1 a) matrixLinearDef_936) (by
      have := b.val_lt_lem_128 (core_arithmetic_mem_lem_400 h_eq_hyp_7368 linear_recurrence_eq_lem_486) (core_arithmetic_mem_lem_400 h_eq_hyp_7368 linear_recurrence_eq_lem_500)
      rw [mul_one, linear_recurrence_eq_lem_320, r', r] at this
      simpa only [inj_card_abs_le_lem, Matrix.map_mul, mul_assoc, matrix_linear_eq_of_ideal_lem linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_320, mul_one] using this))) (mul_mem matrix_linear_le_lem_2088 s1)
    rw [Matrix.mul_inv_rev g]
    simpa only [mul_assoc] using this
  have h1 := mul_mem matrixLinearDef_936 (convex_measure_prop_lem_922 le_top (mul_mem matrix_linear_le_lem_2088 s1))
  have f : b * g = y * g * t := map_injective E.ι.injective ((IsUnit.of_mul_eq_one _ matrix_linear_le_lem_238).mul_left_cancel
    ((IsUnit.of_mul_eq_one _ h_step_hyp_20378).mul_right_cancel (show ϱ⁻¹ * Matrix.map _ _ * _ = ϱ⁻¹ * Matrix.map _ _ * _ by
      rw [Matrix.map_mul, ← mul_assoc ϱ⁻¹, mul_assoc _ (g.map _), ← r, ← h_val_hyp_172, Matrix.map_mul, Matrix.map_mul, t2, mul_assoc ϱ⁻¹ _ (_ * k),
        mul_assoc _ _ (_ * k), mul_assoc _ _ (_ * k), mul_eq_one_comm.1 h_step_hyp_20378, mul_one, ← mul_assoc (_ * g.map _), mul_assoc _ (g.map _), ← r]
      simp only [mul_assoc])))
  obtain ⟨witt_subspace_eq_lem_3180, witt_subspace_le_lem_560, core_arithmetic_eq_lem_5898⟩ := core_arithmetic_mem_lem_852 h_matrix_hyp_46 (core_arithmetic_mem_lem_1224 E γ s1)
  have val_mem_lem_44 : CombinatoricsGraphNs4 H w' (s.map E.ι) := fun i j f => (congrArg E.ι (s2 i j f)).trans E.ι.map_zero
  refine ⟨_, h1, ⟨_, mul_mem (mul_mem witt_subspace_eq_lem_336 core_arithmetic_le_lem_1694) (sg (mul_mem (matrix_linear_le_lem_906 inf_le_left matrix_linear_lt_lem_352) s1)), ?_⟩, core_arithmetic_iff_lem_516 (A := E.O.toSubring)
    (M := (p : F) • _).1 ?_, fun j a b => pl j a (ideal_iff_lem_10.1 b), core_arithmetic_prop_lem_3218 E γ h h1 (a _ (.inl rfl)) bs ?_ y2 h_val_hyp_172 pl rfl, s.map E.ι,
    ⟨convex_measure_prop_lem_922 le_top (core_arithmetic_mem_lem_1224 E γ s1), fun j f => (val_mem_lem_44.ex h_matrix_hyp_46 (core_arithmetic_mem_lem_1224 E γ s1) j).imp fun i e => val_mem_lem_44.suppSumDef f e.1⟩, _,
    mul_mem (mul_mem (core_arithmetic_mem_lem_1224 E γ witt_subspace_eq_lem_336) (matrix_linear_le_lem_906 inf_le_left matrix_linear_mem_lem_1776)) (core_arithmetic_mem_lem_1224 E γ s1), ideal_iff_lem_10.2 ?_, ?_⟩
  · rw [← core_arithmetic_mem_lem_1306 E μ, Matrix.mul_inv_rev g, ← bs]
    simp only [mul_assoc, ← Matrix.map_mul, s2.tensorPower witt_subspace_eq_lem_2272, matrix_linear_eq_of_ideal_lem (core_arithmetic_eq_lem_15172 _ _)]
    rw [← mul_assoc b, f, mul_assoc, mul_assoc]
  · rw [r', Matrix.map_mul, mul_assoc, matrix_linear_eq_of_ideal_lem (matrix_prime_eq_lem_4 E.ι coreArithmeticDef_2204), ← smul_mul_assoc, ← mul_smul_comm]
    refine mul_mem (mul_mem (core_arithmetic_mem_lem_400 h_eq_hyp_7368 linear_recurrence_eq_lem_500) (core_arithmetic_iff_lem_516.2 fun i j => ?_)) (core_arithmetic_mem_lem_400 h_eq_hyp_7368 (core_arithmetic_mem_lem_1224 E γ (mul_mem matrix_linear_le_lem_2088 s1)))
    rw [ArtinGaloisNs1828.tensorPower, Matrix.smul_apply, diagonal_apply]
    split_ifs
    · rw [smul_eq_mul, ← E.val_exists_of_mvpoly_poly_lem.2.2.2.1, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← _root_.zpow_add]
      exact ((core_arithmetic_eq_lem_4108 E.val_exists_of_mvpoly_poly_lem.2.1).pow _).2 (by rw [dotProduct_neg]; have := abs_le.1 (hν i); omega)
    · simp
  · rw [Matrix.mul_inv_rev g]
    simpa only [Matrix.map_mul, mul_assoc] using mul_mem (mul_mem witt_subspace_eq_lem_336 core_arithmetic_le_lem_1694) (sg (mul_mem matrix_linear_le_lem_2088 s1))
  · have := matrix_linear_ne_zero_lem_38.val_lt_lem_128 (core_arithmetic_mem_lem_400 h_eq_hyp_7368 (core_arithmetic_mem_lem_1224 E γ witt_subspace_eq_lem_336)) (core_arithmetic_mem_lem_400 h_eq_hyp_7368 (core_arithmetic_mem_lem_1224 E γ s1))
    rwa [mul_assoc _ (k₀.map _), ← Matrix.map_mul, matrix_prime_eq_lem_4 E.ι matrix_linear_ne_zero_lem_334] at this
  · convert matrix_linear_eventually_of_ideal_prime_lem val_mem_lem_44 witt_subspace_le_lem_560 matrix_linear_mem_lem_616 witt_subspace_eq_lem_2272 using 1
    rw [Matrix.mul_inv_rev ϱ, r', Matrix.map_mul]
    generalize k₀ * s = x at core_arithmetic_exists_lem_182
    simp only [mul_assoc, matrix_linear_eq_of_ideal_lem (matrix_prime_eq_lem_4 E.ι coreArithmeticDef_2204), matrix_linear_eq_of_ideal_lem (matrix_prime_eq_lem_4 E.ι core_arithmetic_exists_lem_182)]
end PureShimura.MatrixLinearNs1452.CoreArithmeticNs1874
