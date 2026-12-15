import Proofs.MatrixLinear.AFinrankLeNat

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.CombinatoricsGraphNs948.A
open MvPolynomial IntermediateField
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {σ R : Type} [CommRing R] [Algebra ℂ R] {V : ℕ → Submodule ℂ R} {x : σ → R} {δ : σ → Derivation ℂ R R}
  {𝔇 : MvPolynomial σ ℂ} {d k m : ℕ} {r : R} {φ : Fin m → R} {κ : Fin m → ℕ}
theorem mvpoly_poly_coeff_le_lem_2 {c : ℂ} (h : c ∈ PolynomialRingsNs2) : ∃ H : ℝ, 0 ≤ H ∧ ∀ τ : ℂ ≃+* ℂ, ‖τ c‖ ≤ H := by
  obtain ⟨p, p0, e⟩ := matrix_linear_iff_lem_862.1 h
  obtain ⟨H, b⟩ := ((p.rootSet_finite ℂ).image norm).bddAbove
  have k : ∀ τ : ℂ ≃+* ℂ, ‖τ c‖ ≤ H := fun τ => b ⟨_, Polynomial.mem_rootSet.2 ⟨p0,
    (Polynomial.aeval_algHom_apply τ.toRingHom.toRatAlgHom c p).trans (by rw [e, map_zero])⟩, rfl⟩
  exact ⟨H, (norm_nonneg _).trans (k 1), k⟩
theorem norm_le_lem_646 (h : CoreArithmeticNs3620 x φ κ PolynomialRingsNs2 k r) : ∃ H : ℝ, 0 ≤ H ∧ ∀ (τ : ℂ ≃+* ℂ) (χ : R →+* ℂ), (∀ c, χ (algebraMap ℂ R c) = τ c) →
    ∀ b, (∀ g ∈ complex_analytic_eq_lem_98 x φ κ k, ‖χ g‖ ≤ b) → ‖χ r‖ ≤ H * b := by
  induction h using AddSubmonoid.closure_induction with
  | mem u hu =>
    obtain ⟨c, hc, g, hg, rfl⟩ := hu
    obtain ⟨H, H0, e⟩ := mvpoly_poly_coeff_le_lem_2 hc
    exact ⟨H, H0, fun τ χ a b t => by
      rw [Algebra.smul_def, map_mul, a, norm_mul]; exact mul_le_mul (e τ) (t g hg) (norm_nonneg _) H0⟩
  | zero => exact ⟨0, le_rfl, fun _ _ _ _ _ => by simp⟩
  | add u v _ _ hu core_arithmetic_eq_lem_15176 =>
    obtain ⟨⟨H, H0, e⟩, H', H1, e'⟩ := And.intro hu core_arithmetic_eq_lem_15176
    exact ⟨H + H', add_nonneg H0 H1, fun τ χ a b t => by
      rw [map_add, add_mul]; exact norm_add_le_of_le (e τ χ a b t) (e' τ χ a b t)⟩
theorem card_supp_le_of_tot_deg_lem_4 [Fintype σ] (χ : R →+* ℂ) (μ : σ →₀ ℕ) : ‖χ (aeval x (monomial μ (1 : ℂ)))‖ ≤ ‖χ ∘ x‖ ^ μ.degree := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, ← one_mul (1 : ℂ), ← monomial_mul, map_mul, map_mul, norm_mul, pow_add]
    exact mul_le_mul ha hb (norm_nonneg _) (by positivity)
  | single i n =>
    rw [← X_pow_eq_monomial, map_pow, aeval_X, Finsupp.degree_single, map_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (χ ∘ x) i) n
theorem polynomial_rings_le_lem_1484 {K K' : Subring ℂ} (le : K ≤ K') (h : MatrixLinearNs2282 x K r) : MatrixLinearNs2282 x K' r := h.elim fun p e =>
  ⟨p.map (MvPolynomial.map (Subring.inclusion le)), e.1.map _, by
    rw [Polynomial.eval₂_map, ← e.2]; congr 1; exact ringHom_ext (fun a => by simp [matrixDetDef_42]) fun i => by simp [matrixDetDef_42]⟩
variable (h : PolynomialRingsNs748 V x δ 𝔇 d)
include h
theorem poly_tot_deg_mem_of_mvpoly_lem (G : ℕ → AddSubmonoid R) (le : ∀ n, ∀ u ∈ G n, u ∈ V n) (a : r ∈ ⨆ n, G n) (b : r ∈ V k) : r ∈ G k := by
  obtain ⟨v, v1, v2⟩ : ∃ v : ℕ →₀ R, (∀ n, v n ∈ G n) ∧ v.sum (fun _ u => u) = r := by
    clear b
    induction a using AddSubmonoid.iSup_induction' with
    | mem n u hu => exact ⟨.single n u, fun j => by
        rw [Finsupp.single_apply]; split_ifs with e; exacts [e ▸ hu, zero_mem _], by simp⟩
    | zero => exact ⟨0, fun _ => zero_mem _, rfl⟩
    | add u w _ _ hu hw =>
      obtain ⟨⟨v, v1, rfl⟩, v', v2, rfl⟩ := And.intro hu hw
      exact ⟨v + v', fun n => add_mem (v1 n) (v2 n), Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl⟩
  have := h.ind (insert k v.support) (fun n => v n - if n = k then r else 0)
    (fun n => sub_mem (le _ _ (v1 n)) (by split_ifs with e; exacts [e ▸ b, zero_mem _])) (by
      rw [Finset.sum_sub_distrib, ← v.sum_of_support_subset (Finset.subset_insert k _) (fun _ u => u) fun _ _ => rfl, v2]
      simp) k (Finset.mem_insert_self _ _)
  rw [if_pos rfl, sub_eq_zero] at this
  exact this ▸ v1 k
theorem abs_mem_lem_98 (p : ∀ a, φ a ∈ V (κ a)) {g : R} (e : g ∈ complex_analytic_eq_lem_98 x φ κ k) : g ∈ V k := by
  obtain ⟨a, μ, rfl, rfl⟩ := e
  exact h.matrixLinearDef_1292.2.2 _ _ _ (matrix_linear_mem_lem_1684 h μ) _ (p a)
theorem combinatorics_graph_eq_lem_1126 (K : Subring ℂ) (p : ∀ a, φ a ∈ V (κ a)) (b : r ∈ V k) (P : Fin m → MvPolynomial σ K)
    (e : ∑ a, matrixDetDef_42 x K (P a) * φ a = r) : CoreArithmeticNs3620 x φ κ K k r := by
  refine poly_tot_deg_mem_of_mvpoly_lem h (fun n => AddSubmonoid.closure {u | ∃ c ∈ (K : Set ℂ), ∃ g ∈ complex_analytic_eq_lem_98 x φ κ n, u = c • g}) (fun n u hu =>
    (AddSubmonoid.closure_le (S := (V n).toAddSubmonoid)).2 ?_ hu) (e ▸ sum_mem fun a _ => ?_) b
  · rintro _ ⟨c, -, g, hg, rfl⟩
    exact (V n).smul_mem c (abs_mem_lem_98 h p hg)
  rw [(P a).as_sum, map_sum, Finset.sum_mul]
  refine sum_mem fun μ _ => AddSubmonoid.mem_iSup_of_mem (μ.degree + κ a) (AddSubmonoid.subset_closure
    ⟨_, ((P a).coeff μ).2, _, ⟨a, μ, rfl, rfl⟩, ?_⟩)
  rw [mvpoly_poly_eq_lem_1352, map_monomial, ← smul_mul_assoc, ← map_smul, smul_monomial, smul_eq_mul, mul_one]; rfl
theorem abs_exists_lem_200 (b : r ∈ V k) (n : ℕ) : r ^ n ∈ V (n * k) := by
  induction n with
  | zero => simpa using h.matrixLinearDef_1292.1
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact h.matrixLinearDef_1292.2.2 _ _ _ ih _ b
theorem polynomial_rings_exists_lem_242 [Fintype σ] (b : r ∈ V k) (i : MatrixLinearNs2282 x PolynomialRingsNs2 r) : ∃ C, ArtinGaloisNs1916 x C k r := by
  obtain ⟨P, p1, p2⟩ := i
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.coeff_natDegree, map_one, one_mul, Finset.sum_range] at p2
  obtain ⟨H, H0, e⟩ := norm_le_lem_646 (combinatorics_graph_eq_lem_1126 h PolynomialRingsNs2 (φ := fun i : Fin P.natDegree => r ^ i.1) (fun i => abs_exists_lem_200 h b i) (abs_exists_lem_200 h b _)
    (fun i => -P.coeff i) (by simp only [map_neg, neg_mul, Finset.sum_neg_distrib]; exact neg_eq_of_add_eq_zero_right p2))
  refine ⟨H, fun τ χ a => le_of_not_gt fun c => ?_⟩
  have IsCoreArithmeticExistsPred468 : 0 ≤ ‖χ ∘ x‖ ^ k := by positivity
  replace c := (mul_le_mul_of_nonneg_right (Real.add_one_le_exp H) IsCoreArithmeticExistsPred468).trans_lt c
  have t0 : 0 < ‖χ r‖ := (by positivity : 0 ≤ (H + 1) * ‖χ ∘ x‖ ^ k).trans_lt c
  have := e τ χ a (‖χ ∘ x‖ ^ k * ‖χ r‖ ^ P.natDegree / ‖χ r‖) (by
    rintro _ ⟨i, μ, e, rfl⟩
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt i.2
    rw [map_mul, norm_mul, map_pow, norm_pow, le_div_iff₀ t0]
    replace e : μ.degree + i * k = (i + j + 1) * k := e.trans (congrArg (· * k) hj)
    generalize i.1 = l at e hj ⊢
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (card_supp_le_of_tot_deg_lem_4 χ μ) (by positivity)) t0.le).trans ?_
    rw [show μ.degree = k * (j + 1) by linarith, hj, pow_mul]
    have := pow_le_pow_left₀ IsCoreArithmeticExistsPred468 (show ‖χ ∘ x‖ ^ k ≤ ‖χ r‖ by nlinarith) j
    calc _ = ‖χ ∘ x‖ ^ k * ‖χ r‖ ^ (l + 1) * (‖χ ∘ x‖ ^ k) ^ j := by ring
      _ ≤ ‖χ ∘ x‖ ^ k * ‖χ r‖ ^ (l + 1) * ‖χ r‖ ^ j := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring)
  rw [map_pow, norm_pow, ← mul_div_assoc, le_div_iff₀ t0, ← mul_assoc, mul_comm] at this
  nlinarith [le_of_mul_le_mul_right this (pow_pos t0 _)]
theorem mvpoly_poly_coeff_exists_lem_6 (K : Subring ℂ) (le : MvpolyPolyStruct30 ≤ K) : ∃ p, MvPolynomial.map K.subtype p = 𝔇 := mem_range_map_iff_coeffs_subset.2 fun c hc => by
  obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 hc
  exact ⟨⟨_, le (h.mvpoly_poly_det_exists_lem_2.2.2 α)⟩, rfl⟩
theorem polynomial_rings_eq_lem_6304 [Finite σ] (i : σ) (a : MatrixLinearNs2282 x PolynomialRingsNs2 r) : MatrixLinearNs2282 x PolynomialRingsNs2 (δ i r) := prime_val_lt_lem_2 h PolynomialRingsNs2 fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e e₀ => by
  rw [MatrixLinearNs2282, ← e₀] at a ⊢
  obtain ⟨p, hp⟩ := mvpoly_poly_coeff_exists_lem_6 h PolynomialRingsNs2 mvpoly_poly_le_lem_218
  obtain ⟨Q, q0, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := witt_subspace_eq_lem_6 (mvpoly_poly_mem_lem_44 PolynomialRingsNs2 matrix_linear_le_lem_1766) a
  have ad : ∀ u ∈ Algebra.adjoin (MvPolynomial σ PolynomialRingsNs2) {r}, IsAlgebraic (MvPolynomial σ PolynomialRingsNs2) u := fun u hu =>
    (IsIntegral.of_mem_of_fg _ (IsIntegral.fg_adjoin_singleton a) u hu).isAlgebraic
  have ch : ∀ P : Polynomial (MvPolynomial σ PolynomialRingsNs2), δ i (Polynomial.aeval r P) - Polynomial.aeval r P.derivative * δ i r ∈
      Algebra.adjoin (MvPolynomial σ PolynomialRingsNs2) {r} := fun P => by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => convert add_mem hp hq using 1; simp only [map_add]; ring
    | monomial n c =>
      convert Polynomial.aeval_mem_adjoin_singleton _ r (p := Polynomial.monomial n (p * pderiv i c)) using 1
      simp only [Polynomial.derivative_monomial, Polynomial.aeval_monomial, e₀, mvpoly_poly_eq_lem_1352, Derivation.leibniz, Derivation.leibniz_pow,
        deriv_eq_lem_508 h, map_mul, map_natCast, hp, pderiv_map, smul_eq_mul, nsmul_eq_mul]
      ring
  have n0 : Q.natDegree ≠ 0 := witt_subspace_eq_lem_336.trans_ne (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral r)).ne'
  have n : Polynomial.aeval r Q.derivative ≠ 0 := fun z => (Polynomial.natDegree_derivative_lt n0).not_ge (witt_subspace_eq_lem_336.trans_le
    ((Polynomial.natDegree_le_natDegree (minpoly.IsIntegrallyClosed.degree_le_of_ne_zero ((Polynomial.map_ne_zero_iff
      (FaithfulSMul.algebraMap_injective _ (MvPolynomial σ ℂ))).2 (mt Polynomial.natDegree_eq_zero_of_derivative_eq_zero n0))
      ((Polynomial.aeval_map_algebraMap _ r _).trans z))).trans Polynomial.natDegree_map_le))
  refine matrix_linear_prop_lem_1096 (mvpoly_poly_mem_lem_44 PolynomialRingsNs2 matrix_linear_le_lem_1766) (fun _ _ => finrank_exists_of_card_abs_lem (κ := MatrixLinearNs2372.F.AlgebraicNumbers)) (Algebra.IsIntegral.isIntegral _) (IsAlgebraic.of_mul
    (mem_nonZeroDivisors_of_ne_zero n) (ad _ (Polynomial.aeval_mem_adjoin_singleton _ r)) (ad _ ?_))
  simpa [matrix_linear_ne_zero_lem_334] using ch Q
omit h in
theorem mvpoly_poly_exists_lem_210 (a : MatrixLinearNs2282 x PolynomialRingsNs2 r) : ∃ n : ℕ, 0 < n ∧ MatrixLinearNs2282 x MvpolyPolyStruct30 ((n : ℂ) • r) := by
  have j : ∀ p : MvPolynomial σ PolynomialRingsNs2, ∃ n : ℕ, 0 < n ∧ (n : R) * matrixDetDef_42 x PolynomialRingsNs2 p ∈ (matrixDetDef_42 x MvpolyPolyStruct30).range := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c =>
      obtain ⟨y, sumDef_200, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (matrix_linear_iff_lem_862.1 c.2)).exists_integral_multiple
      exact ⟨y.natAbs ^ 2, pow_pos (Int.natAbs_pos.2 sumDef_200) 2, C ⟨_, i.smul y⟩, by
        rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq, matrixDetDef_42, matrixDetDef_42, eval₂Hom_C, eval₂Hom_C]
        change algebraMap ℂ R (y • y • c.1) = _ * algebraMap ℂ R c.1
        simp [pow_two, mul_assoc]⟩
    | add p q hp hq =>
      obtain ⟨⟨n, n0, a⟩, n', n1, b⟩ := And.intro hp hq
      refine ⟨n * n', mul_pos n0 n1, ?_⟩
      convert add_mem (mul_mem (_root_.natCast_mem _ n') a) (mul_mem (_root_.natCast_mem _ n) b) using 1
      rw [map_add, Nat.cast_mul]; ring
    | mul_X p i hp => exact hp.imp fun n a => ⟨a.1, by rw [map_mul, ← mul_assoc]; exact mul_mem a.2 ⟨X i, by simp [matrixDetDef_42]⟩⟩
  choose n n0 q hq using j
  obtain ⟨P, p1, p2⟩ := a
  obtain ⟨N, MatrixLinearNs996, val_iff_lem_160⟩ : ∃ N, 0 < N ∧ ∀ i < P.natDegree, n (P.coeff i) ∣ N :=
    ⟨_, Finset.prod_pos fun _ _ => n0 _, fun i hi => Finset.dvd_prod_of_mem (fun i => n (P.coeff i)) (Finset.mem_range.2 hi)⟩
  obtain ⟨Q, witt_subspace_eq_lem_336, -, core_arithmetic_exists_lem_182⟩ := Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts (f := matrixDetDef_42 x MvpolyPolyStruct30) _).2
    fun i => by
      rw [Polynomial.coeff_map, Polynomial.coeff_scaleRoots]
      obtain l | rfl | l := lt_trichotomy i P.natDegree
      · obtain ⟨c, hc⟩ := dvd_pow (val_iff_lem_160 i l) (Nat.sub_ne_zero_of_lt l)
        exact ⟨q (P.coeff i) * c, by rw [← Nat.cast_pow, hc]; simp only [map_mul, map_natCast, hq, Nat.cast_mul]; ring⟩
      · exact ⟨1, by simp [p1.coeff_natDegree]⟩
      · exact ⟨0, by simp [Polynomial.coeff_eq_zero_of_natDegree_lt l]⟩)
    (((Polynomial.monic_scaleRoots_iff (N : MvPolynomial σ PolynomialRingsNs2)).2 p1).map (matrixDetDef_42 x PolynomialRingsNs2))
  refine ⟨N, MatrixLinearNs996, Q, core_arithmetic_exists_lem_182, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, witt_subspace_eq_lem_336, Polynomial.eval_map, Algebra.smul_def, map_natCast, ← map_natCast (matrixDetDef_42 x PolynomialRingsNs2)]
  exact Polynomial.scaleRoots_eval₂_eq_zero _ p2

omit h in
theorem fin : IsMvpolyPolyMatrixEventuallyPred := fun e => ⟨0, fun R _ _ V x δ 𝔇 d h ν rk => ⟨fun i _ => polynomial_rings_eq_lem_6304 h i,
  prime_val_lt_lem_2 h PolynomialRingsNs2 fun Ω F F₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e₁ e₀ => by
  haveI : IsNoetherianRing PolynomialRingsNs2 := inferInstanceAs (IsNoetherianRing MatrixLinearNs2372.F.AlgebraicNumbers)
  haveI : UniqueFactorizationMonoid PolynomialRingsNs2 := inferInstanceAs (UniqueFactorizationMonoid MatrixLinearNs2372.F.AlgebraicNumbers)
  have := polynomial_rings_prop_lem_686 (mvpoly_poly_mem_lem_44 (σ := Fin (e + 1)) PolynomialRingsNs2 matrix_linear_le_lem_1766) R Ω F F₀ fun b => by
    simpa only [Polynomial.aeval_def, e₁] using finrank_submodule_eq_lem_8 (T := ⊤) rk (b := b) trivial
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset {r | (∃ k, r ∈ V k) ∧ MatrixLinearNs2282 x MvpolyPolyStruct30 r}).1
    (isNoetherian_submodule.1 this _ (Submodule.span_le.2 fun r a => show RingHom.IsIntegralElem _ r from e₀ ▸ polynomial_rings_le_lem_1484 mvpoly_poly_le_lem_218 a.2))
  choose κ hκ using fun a : Fin s.card => (s1 (s.equivFin.symm a).2).1
  refine ⟨_, _, κ, fun a => ⟨hκ a, (s1 (s.equivFin.symm a).2).2⟩, fun k r b i => ?_⟩
  obtain ⟨n, n0, z⟩ := mvpoly_poly_exists_lem_210 i
  have u := Submodule.smul_mem _ (MvPolynomial.C ⟨(n : ℂ)⁻¹, MatrixLinearNs2372.F.AlgebraicNumbers.inv_mem (_root_.natCast_mem _ n)⟩)
    (s2.le (Submodule.subset_span ⟨⟨k, (V k).smul_mem _ b⟩, z⟩))
  rw [Algebra.smul_def, e₀, mvpoly_poly_eq_lem_1352, map_C, aeval_C, ← Algebra.smul_def, show (s : Set R) = Set.range fun a : Fin s.card =>
    (s.equivFin.symm a).1 from ((s.equivFin.symm.surjective.range_comp _).trans Subtype.range_coe).symm] at u
  obtain ⟨P, p⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 u
  exact combinatorics_graph_eq_lem_1126 h PolynomialRingsNs2 hκ b P ((by simp only [Algebra.smul_def, e₀] : _ = _).trans
    (p.trans (inv_smul_smul₀ (Nat.cast_ne_zero.2 n0.ne') r)))⟩⟩

end PureShimura.CombinatoricsGraphNs948.A
