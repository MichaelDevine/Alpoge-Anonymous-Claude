import Proofs.PolynomialRings.CoreArithmeticNs1874Shift
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452.CoreArithmeticNs1874
open Matrix PureShimura.L MatrixLinearNs2 IsLocalRing Polynomial
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open CoreArithmeticNs1734 (WittSubspaceNs282)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {Λ : ArtinGaloisFramesNs l} {ν : Fin l → ℤ} {p ε : ℕ} {K F : Type} [Field K] [Field F] (E : WittSubspaceNs282 p ε K F)
variable (H) in
def mvpoly_poly_det_exists_lem_2 (m : ℕ → Fin l → ℤ) (a : Fin n) : F[X] := ∏ i ∈ Finset.range ε, (X - C (submoduleDef_176 E i).1) ^ (1 + H.wt a ⬝ᵥ m i).toNat
theorem matrix_linear_mem_of_coeff_lem (P : E.W[X]) : P.eval₂ (IsPolynomialRingsLtPred158 E) E.v ∈ E.O.toSubring := by
  rw [eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem ((E.int _).2 (P.coeff i).2) (pow_mem (core_arithmetic_eq_lem_4108 E.val_exists_of_mvpoly_poly_lem.2.1).mem i)
variable {k ϱ h_step_hyp_29182 : CoreArithmeticNs1920 n F} {w : coreArithmeticDef_664 l} {m : ℕ → Fin l → ℤ} (e : ϱ * h_step_hyp_29182 = 1) (hw : CombinatoricsGraphNs4 H w (h_step_hyp_29182 * ϱ.map E.τ))
  (γ : CoreArithmeticNs1036 H E.W.toSubring) (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) (hk : k ∈ G H Λ E.O.toSubring) (h_lt_hyp_82 : ϱ = H.tensorPower ν E.v * k)
  (m1 : ∀ i v, w v ⬝ᵥ m (i + 1) = v ⬝ᵥ m i) (log_sum_prod_exists_lem : m ε = m 0) (abelian_heights_eq_lem_2914 : ∀ i a, |H.wt a ⬝ᵥ m i| ≤ 1)
  (val_fld_1812 : ∀ a, H.wt a ∈ Λ → H.wt a ⬝ᵥ ∑ i ∈ Finset.range ε, m i = 0) (hp : 2 * ε < p)
include e hw γ hν hk h_lt_hyp_82 m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_1812 hp
theorem artin_galois_mem_lem_908 : ϱ.map C * diagonal (mvpoly_poly_det_exists_lem_2 H E m) * h_step_hyp_29182.map C ∈ matrixLinearDef_1312 (mapRingHom (IsPolynomialRingsLtPred158 E)).range := by
  have det_eq_lem_342 : ∀ i a, H.wt a ⬝ᵥ m i = -1 ∨ H.wt a ⬝ᵥ m i = 0 ∨ H.wt a ⬝ᵥ m i = 1 := fun i a => by
    have := abs_le.1 (abelian_heights_eq_lem_2914 i a)
    omega
  have cs : ∀ c ∈ (IsPolynomialRingsLtPred158 E).range, ∀ y, val_lt_lem_128 e y ∈ matrixLinearDef_1312 (IsPolynomialRingsLtPred158 E).range → val_lt_lem_128 e (c • y) ∈ matrixLinearDef_1312 (IsPolynomialRingsLtPred158 E).range := fun c a y b => by
    convert convex_measure_eq_lem_158 a b using 1
    show ϱ * _ * h_step_hyp_29182 = c • (ϱ * _ * h_step_hyp_29182)
    rw [diagonal_smul, mul_smul_comm, smul_mul_assoc]
  have N := sum_exists_of_matrix_lem_2 ((matrixLinearDef_1312 (IsPolynomialRingsLtPred158 E).range).comap (val_lt_lem_128 e))
    (fun (s : Fin ε × Fin 2) a => if s.2.1 < (1 + H.wt a ⬝ᵥ m s.1).toNat then (submoduleDef_176 E s.1).1 else 0) (fun j => by
      convert (add_mem (cs _ (polynomial_rings_mem_lem_202 E (a := ∑ i ∈ Finset.range ε, (submoduleDef_176 E i).1 ^ (j + 1)) (r := 0) (by
        simp only [map_sum, map_pow, polynomial_rings_mem_lem_484]
        exact add_shift (fun i => (submoduleDef_176 E i).1 ^ (j + 1)) (by rw [polynomial_rings_eq_lem_1586])) (by
          rw [zpow_zero, Units.val_one, mul_one]
          exact sum_mem fun i _ => pow_mem (mul_mem (pow_mem (zmod_mem_lem_8 E) i).1 (core_arithmetic_eq_lem_4108 E.val_exists_of_mvpoly_poly_lem.2.1).mem) _) (absDef_32 E)) 1
        (map_one (val_lt_lem_128 e) ▸ one_mem _)) (matrix_linear_mem_lem_394 E e hw γ hν hk h_lt_hyp_82 m1 log_sum_prod_exists_lem j) : _ + _ ∈ (matrixLinearDef_1312 (IsPolynomialRingsLtPred158 E).range).comap (val_lt_lem_128 e)) using 1
      funext a
      simp only [Finset.sum_apply, Pi.pow_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_range, Pi.add_apply,
        Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rcases det_eq_lem_342 i a with h | h | h <;> simp [h]) fun N MatrixLinearNs996 WittSubspaceWeightNs10 y h => by
    obtain ⟨c, hc⟩ := (core_arithmetic_eq_of_prime_lem_4 E (N := N) (Nat.coprime_of_lt_prime MatrixLinearNs996.ne' (by
      simp only [Fintype.card_prod, Fintype.card_fin] at WittSubspaceWeightNs10; omega) E.val_exists_of_mvpoly_poly_lem.2.2.2.2.1).symm).exists_left_inv
    have := cs _ ⟨c, rfl⟩ _ h
    rwa [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul F, smul_smul, ← map_natCast (IsPolynomialRingsLtPred158 E), ← map_mul,
      show (c * N : E.W) = 1 from hc, map_one, one_smul] at this
  obtain ⟨δ, d1, d2⟩ : ∃ δ : Fin n → ℕ, (∀ a, (δ a : ℤ) = ε - H.wt a ⬝ᵥ ∑ i ∈ Finset.range ε, m i) ∧ ∀ a j,
      (∏ s : Fin ε × Fin 2, (X - C fun a => if s.2.1 < (1 + H.wt a ⬝ᵥ m s.1).toNat then (submoduleDef_176 E s.1).1 else 0)).coeff (j + δ a) a =
        (mvpoly_poly_det_exists_lem_2 H E m a).coeff j := by
    refine ⟨fun a => ∑ i ∈ Finset.range ε, (1 - H.wt a ⬝ᵥ m i).toNat, fun a => ?_, fun a j => ?_⟩
    · rw [Nat.cast_sum, dotProduct_sum, Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (sub_nonneg.2 (abs_le.1 (abelian_heights_eq_lem_2914 i a)).2)]
      simp
    refine (coeff_map (Pi.evalRingHom (fun _ => F) a) _).symm.trans (Eq.trans (congrArg (coeff · _) ?_) (coeff_X_pow_mul _ _ _))
    rw [mvpoly_poly_det_exists_lem_2, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, Polynomial.map_prod, Fintype.prod_prod_type,
      Finset.prod_range]
    exact Finset.prod_congr rfl fun i _ => by rcases det_eq_lem_342 i a with h | h | h <;> simp [h, sq, mul_comm]
  refine core_arithmetic_iff_lem_516.2 fun a b => (lifts_iff_coeff_lifts _).2 fun j => ?_
  convert core_arithmetic_iff_lem_516.1 (N (j + δ a)) a b using 1
  show _ ↔ (ϱ * _ * h_step_hyp_29182) a b ∈ Set.range (IsPolynomialRingsLtPred158 E)
  rw [Matrix.mul_apply, Matrix.mul_apply, finset_sum_coeff]
  refine iff_of_eq (congrArg (· ∈ _) (Finset.sum_congr rfl fun c _ => ?_))
  rw [mul_diagonal, mul_diagonal, map_apply, map_apply, coeff_mul_C, coeff_C_mul]
  obtain z | z := eq_or_ne (ϱ a c) 0
  · simp only [z, zero_mul]
  rw [← d2, show δ a = δ c from Int.natCast_inj.1 (by
    rw [d1, d1, sub_right_inj, ← sub_eq_zero, ← sub_dotProduct]
    exact (core_arithmetic_iff_lem_902.1 (by_contra fun f => z (matrix_linear_mem_lem_1222 (h_lt_hyp_82 ▸ mul_mem (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 (core_arithmetic_mem_lem_1110 _ _))
      (convex_measure_prop_lem_922 le_top (core_arithmetic_le_lem_2802 hk fun i a => core_arithmetic_iff_lem_902.2 ⟨a, val_fld_1812 i a⟩))) a c f))).2)]
theorem absDef : ∃ t ∈ G H Λ (⊤ : Subring K), t.map E.ι = ϱ * artin_galois_eq_lem_1714 H (coeff_abs_eq_zero_lem E m) * h_step_hyp_29182 ∧ ∃ k₀ ∈ G H Λ E.W.toSubring,
    t * k₀ * H.tensorPower (-m 0) E.ϖ ∈ G H Λ E.W.toSubring ∧ ∃ y ∈ G H Λ E.O.toSubring, ConvexMeasureNs1758 E.O.toSubring E.v y (k₀.map E.ι) ∧
      h_step_hyp_29182 * y ∈ PolynomialRingsNs1658 H F (ArtinGaloisNs2926 (m 0)) := by
  have h_matrix_hyp_46 := (diffOnDiffProdDef E γ).d.toArtinGaloisNs636
  have h_eq_hyp_1798 : CoreArithmeticNs1036 H E.W := γ
  have two := (h_eq_hyp_1798.map C).d.two
  have r1 : ϱ ∈ G H Λ ⊤ := h_lt_hyp_82 ▸ mul_mem (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 (core_arithmetic_mem_lem_1110 _ _)) (convex_measure_prop_lem_922 le_top hk)
  have r2 : h_step_hyp_29182 ∈ G H Λ ⊤ := (matrix_linear_exists_lem_162 h_matrix_hyp_46 r1).elim fun _ h => left_inv_eq_right_inv (mul_eq_one_comm.1 h.2) e ▸ h.1
  obtain ⟨t, ht⟩ := deriv_norm_integral_le_lem_2 E (polynomial_rings_eq_lem_4172 E e hw (f := fun v => (complex_analytic_eq_lem_4 (coeff_abs_eq_zero_lem E m) v).1) fun v => by
    rw [prod_mem_lem_172, prod_mem_lem_172, ← shift (fun i => (-submoduleDef_176 E i) ^ (w v ⬝ᵥ m i)) (by rw [log_sum_prod_exists_lem, polynomial_rings_eq_lem_1586])]
    simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀, Units.val_neg, map_neg, polynomial_rings_mem_lem_484, m1])
  replace ht : t.map E.ι = ϱ * artin_galois_eq_lem_1714 H (coeff_abs_eq_zero_lem E m) * h_step_hyp_29182 := ht
  have t1 := sum_eq_zero_lem_152 (convexMeasureDef_680 E γ) E.ι (ht ▸ mul_mem (mul_mem r1 (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 (matrix_linear_mem_lem_2716 _))) r2)
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ : ∃ y ∈ U H E.O.toSubring Λ, h_step_hyp_29182 * y ∈ PolynomialRingsNs1658 H F (ArtinGaloisNs2926 (m 0)) := by
    obtain ⟨ρ, a, b, -⟩ := γ.d.submodule_eq_lem_354.refine (m 0)
    obtain ⟨u, u1, s, s1, k, linear_recurrence_eq_lem_486, rfl⟩ := (core_arithmetic_eq_lem_11810 E γ).d.matrix_exists_lem_156 (fun i c _ => a i c) r2
    obtain ⟨k', linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := matrix_linear_exists_lem_162 h_matrix_hyp_46 linear_recurrence_eq_lem_486
    obtain ⟨y, core_arithmetic_le_lem_1694, s', s2, rfl⟩ := polynomial_rings_exists_lem_256 linear_recurrence_eq_lem_500
    obtain ⟨s'', witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := MatrixLinearNs2.matrix_linear_exists_lem_478 s2
    refine ⟨y, core_arithmetic_le_lem_1694, ?_⟩
    rw [← mul_one y, ← witt_subspace_eq_lem_3180, ← mul_assoc y, mul_assoc, ← mul_assoc k, linear_recurrence_eq_lem_320, one_mul]
    exact (mul_mem (mul_mem (h_matrix_hyp_46.matrix_linear_le_lem_968 (fun i _ c => b i c.2) u1) (matrix_linear_ne_zero_lem_396 _ s1)) (matrix_linear_ne_zero_lem_396 _ witt_subspace_eq_lem_2272)).2
  obtain ⟨κ, linear_recurrence_eq_lem_486, rfl⟩ := core_arithmetic_le_lem_1444 (M := (U H ⊤ Λ).map ((eval₂RingHom (IsPolynomialRingsLtPred158 E) E.v.1).mapMatrix : CoreArithmeticNs1920 n E.W[X] →+* CoreArithmeticNs1920 n F))
    (fun i a b c d => by
      obtain ⟨P, rfl⟩ := ((E.iso c).2.2 d).2.2
      exact ⟨_, MatrixLinearNs2.matrix_linear_ne_zero_lem_592 a b trivial, matrix_eq_lem_446 _ two i P⟩) core_arithmetic_le_lem_1694
  have linear_recurrence_eq_lem_476 := combinatorics_graph_mem_lem_60 (E.W.subtype.comp (evalRingHom 0)) two (A' := E.W.toSubring) (fun a _ => (eval 0 a).2) (matrix_linear_le_lem_1520 linear_recurrence_eq_lem_486)
  refine ⟨t, t1, ht, _, linear_recurrence_eq_lem_476, γ.d.int (mul_mem (mul_mem t1 (convex_measure_prop_lem_922 le_top linear_recurrence_eq_lem_476)) (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 (core_arithmetic_mem_lem_1110 _ _))) fun a b => ?_, _, matrix_linear_le_lem_1520 core_arithmetic_le_lem_1694,
    core_arithmetic_iff_lem_516.2 fun a b => ?_, y2⟩
  swap
  · convert matrix_linear_mem_of_coeff_lem E (κ a b).divX using 1
    have := congrArg (eval₂ (IsPolynomialRingsLtPred158 E) E.v.1) (X_mul_divX_add (κ a b))
    rw [eval₂_add, eval₂_mul, eval₂_X, eval₂_C, coeff_zero_eq_eval_zero] at this
    exact (Units.inv_mul_eq_iff_eq_mul _).2 (eq_sub_of_add_eq this).symm
  have ev : ∀ (c : F) (M : CoreArithmeticNs1920 n F), (M.map C).map (evalRingHom c) = M := fun c M => Matrix.ext fun _ _ => eval_C
  have val_iff_lem_160 := polynomial_rings_lt_lem_158 ((diffOnDiffProdDef E γ).map C).d.toArtinGaloisNs636 (mul_mem (combinatorics_graph_mem_lem_60 C h_matrix_hyp_46.two (fun _ _ => trivial) r2)
    (matrix_linear_le_lem_1520 (combinatorics_graph_mem_lem_258 (mapRingHom (IsPolynomialRingsLtPred158 E)) two linear_recurrence_eq_lem_486))) (abelian_heights_eq_lem_2914 0) (v := E.v.1) fun i j f => dvd_iff_isRoot.2 (by
      refine Eq.trans ?_ (y2 i j fun z => f.not_ge (by rw [← sub_nonneg, ← sub_dotProduct]; exact z))
      refine (artinGaloisDef_934 (Matrix.map_mul (f := evalRingHom E.v.1)) i j).trans (artinGaloisDef_934 (congrArg₂ _ (ev _ _) ?_) i j)
      exact Matrix.ext fun _ _ => eval_map _ _)
  obtain ⟨P, hP⟩ := core_arithmetic_iff_lem_516.1 (mul_mem (artin_galois_mem_lem_908 E e hw γ hν hk h_lt_hyp_82 m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_1812 hp)
    (core_arithmetic_iff_lem_516 (M := κ.map (mapRingHom (IsPolynomialRingsLtPred158 E))).2 fun i j => ⟨_, rfl⟩)) a b
  obtain ⟨c, hc⟩ := polynomial_rings_dvd_lem_48 E (P := P) (j := (1 + H.wt b ⬝ᵥ m 0).toNat) (by
    rw [show P.map _ = _ from hP, mul_assoc, Matrix.mul_apply]
    refine Finset.dvd_sum fun c _ => ?_
    rw [mul_diagonal, mul_assoc]
    refine Dvd.dvd.mul_left (dvd_trans ?_ (mul_dvd_mul (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 E.val_exists_of_mvpoly_poly_lem.2.2.2.2.2)) (val_iff_lem_160 c b))) _
    rw [polynomial_rings_eq_lem_530, ← pow_add]
    exact pow_dvd_pow _ (by omega))
  have p0 : ∏ i ∈ Finset.range ε, -(submoduleDef_176 E i).1 = -p := by
    simpa [eval_prod, E.val_exists_of_mvpoly_poly_lem.2.2.2.2.2.ne'] using congrArg (eval 0) (norm_exists_lem_70 E).symm
  have f : E.ι (P.eval 0).1 = -p * E.ι ((t * κ.map (E.W.subtype.comp (evalRingHom 0))) a b) := by
    refine (eval_zero_map (IsPolynomialRingsLtPred158 E) P).symm.trans ((congrArg (eval 0) hP).trans (artinGaloisDef_934 (g := Matrix.map _ (evalRingHom 0))
      (g' := -(p : F) • Matrix.map _ E.ι) ?_ a b))
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, ev, ev, ht, diagonal_map (map_zero _), artin_galois_eq_lem_1714,
      ← smul_mul_assoc, ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
    refine congrArg₂ (fun d M => ϱ * diagonal d * h_step_hyp_29182 * M) (funext fun i => ?_) (Matrix.ext fun _ _ => eval_zero_map _ _)
    rw [Pi.smul_apply, ← p0, prod_mem_lem_172, mvpoly_poly_det_exists_lem_2, map_prod, Units.coe_prod, smul_eq_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, coe_evalRingHom, eval_sub, eval_X, eval_C, zero_sub, ← zpow_natCast,
      Int.toNat_of_nonneg (by have := abs_le.1 (abelian_heights_eq_lem_2914 j i); omega), Units.val_zpow_eq_zpow_val, Units.val_neg,
      zpow_one_add₀ (neg_ne_zero.2 (submoduleDef_176 E j).ne_zero)]
  rw [← map_natCast E.ι, ← map_neg, ← map_mul, E.ι.injective.eq_iff, hc] at f
  replace f : (p : K) ^ (1 + H.wt b ⬝ᵥ m 0).toNat * c.1 = -(p : K) * _ := f
  rw [← E.val_exists_of_mvpoly_poly_lem.2.2.1, ← zpow_natCast, Int.toNat_of_nonneg (by have := abs_le.1 (abelian_heights_eq_lem_2914 0 b); omega), zpow_one_add₀ E.ϖ.ne_zero, mul_assoc,
    neg_mul_comm, mul_right_inj' E.ϖ.ne_zero, ← neg_eq_iff_eq_neg] at f
  rw [ArtinGaloisNs1828.tensorPower, mul_diagonal, ← f, dotProduct_neg, Units.val_zpow_eq_zpow_val, _root_.zpow_neg, neg_mul, mul_right_comm,
    mul_inv_cancel₀ (zpow_ne_zero _ E.ϖ.ne_zero), one_mul]
  exact neg_mem c.2
end PureShimura.MatrixLinearNs1452.CoreArithmeticNs1874
