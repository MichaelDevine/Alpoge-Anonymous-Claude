module
public import Proofs.PolynomialRings.PolynomialRingsNs858PolynomialRings126
public import Proofs.PolynomialRings.PolynomialRingsNs858PolynomialRings134

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs858
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768.HeightTransfer

private theorem artin_galois_le_lem_1256 {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (Nat.lt_of_lt_of_le (by omega : b < b + 2) (Nat.le_self_pow (by omega) _)) (h.2 b)

private theorem witt_subspace_le_lem_294 {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  h.1.monotone_iterate_of_le_map (artin_galois_le_lem_1256 h b).le hij

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hx⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right two_pos h)⟩, hx⟩

private theorem matrix_linear_le_lem_1434 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize g y (0 : K) := by
  classical
  refine ⟨X none, X_ne_zero _, ⟨by rw [totalDegree_X]; exact hg, ?_⟩, by simp⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem matrix_linear_prop_lem_1936 {K : Type} [Field K] [CharZero K] {R R' : Subalgebra ℚ K}
    (h : R ≤ R') {x : K} (hx : IsIntegral R x) : IsIntegral R' x :=
  hx.map_of_comp_eq (Subalgebra.inclusion h).toRingHom (RingHom.id K) (by ext; rfl)

private theorem polynomial_rings_prop_lem_1866 {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} {x : K}
    (hx : x ∈ R) : IsIntegral R x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : R))

section Deriv
variable {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)

private theorem polynomial_rings_eq_lem_98 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

private theorem witt_subspace_eq_lem_2 {x : K} (hx : x ≠ 0) (n : ℤ) : D (x ^ n) / x ^ n = n * (D x / x) := by
  rw [Derivation.leibniz_zpow, zsmul_eq_mul, smul_eq_mul, zpow_sub_one₀ hx]
  field_simp

private theorem polynomial_rings_ne_zero_lem (x : K) : D (-x) / -x = D x / x := by
  rw [map_neg, neg_div_neg_eq]

private theorem val_abs_ne_zero_lem {x y : K} (hy : y ≠ 0) : D (x / y) = x / y * (D x / x - D y / y) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

private theorem polynomial_rings_eq_lem_100 {x : K} (hx : x ≠ 0) : D x⁻¹ = -x⁻¹ * (D x / x) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

end Deriv

theorem polynomial_rings_eq_lem_3230 : IsPolynomialRingsEqPred462 := by
  classical
  intro G G' hL witt_subspace_eq_of_mvpoly_poly_lem_350 combinatorics_graph_eq_lem_5172 factor E _ O g γ ι _ c ξ R hQ sumDef_588 matrix_linear_mem_lem_1702 hR
  obtain ⟨core_arithmetic_eq_lem_13166, -⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350
  have h_step_hyp_58940 := hL.1
  have hG : ∀ i ≤ 99, G^[i] g ≤ G' g := fun i hi => (witt_subspace_le_lem_294 h_step_hyp_58940 hi g).trans (hL.2 g)
  have hsub : ∀ {a b : E.K} {k : ℕ}, AlgOfSize k E.y a → AlgOfSize k E.y b →
      AlgOfSize (G (G k)) E.y (a - b) := fun {a b k} ha hb => by
    rw [sub_eq_add_neg]
    exact (core_arithmetic_eq_lem_13166 E (G k) a (-b) (artin_galois_prop_lem_3028 (artin_galois_le_lem_1256 h_step_hyp_58940 k).le ha)
      (core_arithmetic_eq_lem_13166 E k b b hb hb).2.2.1).1
  set B : Set E.K := {b | AlgOfSize (G g) E.y b ∧ IsAlgebraic (gen (c ∘ some)) b}
  have h_supp_finite_hyp_4 : B.Finite :=
    (combinatorics_graph_eq_lem_5172 E (G g) (sumDef_588.1.trans (artin_galois_le_lem_1256 h_step_hyp_58940 g).le)).1.subset fun b hb => hb.1
  have h_mem_hyp_1260 : (0 : E.K) ∈ B :=
    ⟨matrix_linear_le_lem_1434 _ (Nat.one_le_of_lt (artin_galois_le_lem_1256 h_step_hyp_58940 g)), isAlgebraic_zero⟩
  obtain ⟨α, h_step_hyp_61214, h_step_hyp_922⟩ :=
    Set.exists_min_image B (fun b => O.valuation (c none - b)) h_supp_finite_hyp_4 ⟨0, h_mem_hyp_1260⟩
  have coeff_ne_zero_of_val_lem : ∀ b, IsAlgebraic (gen (c ∘ some)) b → c none - b ≠ 0 := fun b hb h =>
    matrix_linear_mem_lem_1702 (by rw [sub_eq_zero.mp h]; exact hb)
  have hz : c none - α ≠ 0 := coeff_ne_zero_of_val_lem α h_step_hyp_61214.2
  set r : E.K → E.K := fun b =>
    if (b - α) / (c none - α) ∈ O then (b - α) / (c none - α) else (c none - α) / (b - α) with h_step_hyp_22344
  have h_mem_hyp_3644 : ∀ b, r b ∈ O := fun b => by
    simp only [h_step_hyp_22344]
    split_ifs with h
    · exact h
    · simpa [inv_div] using (O.mem_or_inv_mem ((b - α) / (c none - α))).resolve_left h
  have hunit : ∀ b ∈ B, 1 - r b ≠ 0 ∧ (1 - r b)⁻¹ ∈ O ∧ (c none - b = (c none - α) * (1 - r b) ∨
      (b - α ≠ 0 ∧ c none - b = -(b - α) * (1 - r b))) := by
    intro b hb
    have polynomial_rings_eq_lem_496 := coeff_ne_zero_of_val_lem b hb.2
    simp only [h_step_hyp_22344]
    split_ifs with h
    · have e : 1 - (b - α) / (c none - α) = (c none - b) / (c none - α) := by
        field_simp
        ring
      rw [e]
      refine ⟨div_ne_zero polynomial_rings_eq_lem_496 hz, ?_, Or.inl (mul_div_cancel₀ _ hz).symm⟩
      rw [inv_div, ← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (h_step_hyp_922 b hb) zero_le
    · have hde : b - α ≠ 0 := fun h0 => h (by rw [h0, zero_div]; exact O.zero_mem)
      have hw : (c none - α) / (b - α) ∈ O := by
        simpa [inv_div] using (O.mem_or_inv_mem ((b - α) / (c none - α))).resolve_left h
      have hlt : O.valuation ((c none - α) / (b - α)) < 1 := by
        refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hw) fun h1 => h ?_
        rw [← O.valuation_le_one_iff, ← inv_div, map_inv₀, h1, inv_one]
      have core_arithmetic_eq_lem_15176 := Valuation.map_one_sub_of_lt _ hlt
      refine ⟨fun h0 => by rw [h0, map_zero] at core_arithmetic_eq_lem_15176; exact zero_ne_one core_arithmetic_eq_lem_15176, ?_, Or.inr ⟨hde, ?_⟩⟩
      · rw [← O.valuation_le_one_iff, map_inv₀, core_arithmetic_eq_lem_15176, inv_one]
      · field_simp
        ring
  set S : Set E.K :=
    ({s | s ∈ gen c ∧ AlgOfSize g E.y s ∧ s ∈ O} ∪ r '' B) ∪ (fun b => (1 - r b)⁻¹) '' B
  have h_finite_hyp_166 : S.Finite :=
    (((combinatorics_graph_eq_lem_5172 E g sumDef_588.1).1.subset fun s hs => hs.2.1).union (h_supp_finite_hyp_4.image _)).union (h_supp_finite_hyp_4.image _)
  have h_mem_hyp_3486 : ∀ s ∈ S, s ∈ O := by
    rintro s ((⟨-, -, hs⟩ | ⟨b, -, rfl⟩) | ⟨b, hb, rfl⟩)
    · exact hs
    · exact h_mem_hyp_3644 b
    · exact (hunit b hb).2.1
  obtain ⟨h_step_hyp_45850, h_step_hyp_18912, -, h_step_hyp_34740⟩ := hR
  refine ⟨α, R ⊔ Algebra.adjoin ℚ S, h_step_hyp_61214.2,
    artin_galois_prop_lem_3028 (hG 3 (by norm_num))
      (hsub (artin_galois_prop_lem_3028 (artin_galois_le_lem_1256 h_step_hyp_58940 g).le (sumDef_588.2.2 none)) h_step_hyp_61214.1),
    h_step_hyp_45850.sup (Subalgebra.fg_def.2 ⟨S, h_finite_hyp_166, rfl⟩), ?_, ?_, ?_⟩
  · let O' : Subalgebra ℚ E.K :=
      { O.toSubring with algebraMap_mem' := fun q => by simpa using hQ q }
    have hle : R ⊔ Algebra.adjoin ℚ S ≤ O' := sup_le (fun x hx => h_step_hyp_18912 x hx) (Algebra.adjoin_le h_mem_hyp_3486)
    exact fun x hx => hle hx
  · exact fun s hs log_height_finrank_log_le_lem_8 h_eq_hyp_2826 => (le_sup_right : Algebra.adjoin ℚ S ≤ R ⊔ Algebra.adjoin ℚ S)
      (Algebra.subset_adjoin (Or.inl (Or.inl ⟨hs, log_height_finrank_log_le_lem_8, h_eq_hyp_2826⟩)))
  intro D hD
  set R' := R ⊔ Algebra.adjoin ℚ S
  obtain ⟨matrixLinearDef_906, hqz⟩ := hD none
  obtain ⟨h_mem_hyp_3478, h_step_hyp_46352⟩ := h_step_hyp_34740 D fun j => hD (some j)
  have hle : R ≤ R' := le_sup_left
  have hSR : ∀ s ∈ S, s ∈ R' := fun s hs =>
    (le_sup_right : Algebra.adjoin ℚ S ≤ R') (Algebra.subset_adjoin hs)
  have h_val_hyp_54 : ∀ q : ℚ, IsIntegral R' (q : E.K) := fun q =>
    polynomial_rings_prop_lem_1866 (by rw [← eq_ratCast (algebraMap ℚ E.K) q]; exact R'.algebraMap_mem q)
  have CoreArithmeticNs2170 : IsIntegral R' (D (c none - α) / (c none - α)) := by
    simp only [Option.elim] at hqz
    rw [hqz, Rat.smul_def, mul_div_cancel_right₀ _ hz]
    exact h_val_hyp_54 matrixLinearDef_906
  have IsMvpolyPolyPropPred196 : ∀ b ∈ B, IsIntegral R' (D (b - α) / (b - α)) := fun b hb =>
    matrix_linear_prop_lem_1936 hle (h_step_hyp_46352 (b - α) (hb.2.isIntegral.sub h_step_hyp_61214.2.isIntegral).isAlgebraic
      (artin_galois_prop_lem_3028 (hG 3 (by norm_num)) (hsub hb.1 h_step_hyp_61214.1)))
  have h_le_hyp_5952 : ∀ b ∈ B, IsIntegral R' (D (r b)) := by
    intro b hb
    have hrR : r b ∈ R' := hSR _ (Or.inl (Or.inr ⟨b, hb, rfl⟩))
    have e : D (r b) = r b * (D (b - α) / (b - α) - D (c none - α) / (c none - α)) ∨
        D (r b) = r b * (D (c none - α) / (c none - α) - D (b - α) / (b - α)) := by
      simp only [h_step_hyp_22344]
      split_ifs with h
      · exact Or.inl (val_abs_ne_zero_lem D hz)
      · exact Or.inr (val_abs_ne_zero_lem D fun h0 => h (by rw [h0, zero_div]; exact O.zero_mem))
    rcases e with e | e <;> rw [e]
    · exact (polynomial_rings_prop_lem_1866 hrR).mul ((IsMvpolyPolyPropPred196 b hb).sub CoreArithmeticNs2170)
    · exact (polynomial_rings_prop_lem_1866 hrR).mul (CoreArithmeticNs2170.sub (IsMvpolyPolyPropPred196 b hb))
  have MatrixLinearNs746 : ∀ b ∈ B, IsIntegral R' (D (1 - r b) / (1 - r b)) := by
    intro b hb
    rw [map_sub, Derivation.map_one_eq_zero, zero_sub, div_eq_mul_inv]
    exact (h_le_hyp_5952 b hb).neg.mul (polynomial_rings_prop_lem_1866 (hSR _ (Or.inr ⟨b, hb, rfl⟩)))
  have ArtinGaloisNs1088 : ∀ b ∈ B, IsIntegral R' (D (c none - b) / (c none - b)) := by
    intro b hb
    obtain ⟨hu0, -, hfac | ⟨hde, hfac⟩⟩ := hunit b hb
    · rw [hfac, polynomial_rings_eq_lem_98 D hz hu0]
      exact CoreArithmeticNs2170.add (MatrixLinearNs746 b hb)
    · rw [hfac, polynomial_rings_eq_lem_98 D (neg_ne_zero.mpr hde) hu0, polynomial_rings_ne_zero_lem]
      exact (IsMvpolyPolyPropPred196 b hb).add (MatrixLinearNs746 b hb)
  have key : ∀ f ∈ gen c, AlgOfSize g E.y f → IsIntegral R' (D f / f) := by
    intro f hf matrix_eq_lem_1888
    by_cases core_arithmetic_eq_zero_lem_46 : f = 0
    · rw [core_arithmetic_eq_zero_lem_46, div_zero]
      exact isIntegral_zero
    obtain ⟨a, PolynomialRingsNs1156, n, hfeq, h_lt_hyp_1852, convex_measure_prop_lem_1812, h_step_hyp_20054, hroots⟩ := factor E g γ c f sumDef_588 hf core_arithmetic_eq_zero_lem_46 matrix_eq_lem_1888
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact core_arithmetic_eq_zero_lem_46 (by rw [hfeq, zero_mul])
    have mvpoly_poly_tot_deg_le_lem_206 : ∀ s ⊆ PolynomialRingsNs1156, (∏ b ∈ s, (c none - b) ^ n b) ≠ 0 ∧
        IsIntegral R' (D (∏ b ∈ s, (c none - b) ^ n b) / ∏ b ∈ s, (c none - b) ^ n b) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.prod_empty, Derivation.map_one_eq_zero, div_one]
        exact ⟨one_ne_zero, isIntegral_zero⟩
      | @insert b s hbs ih =>
        intro hs
        have h_le_hyp_3448 : b ∈ B := ⟨h_lt_hyp_1852.2 b (hs (Finset.mem_insert_self b s)),
          (hroots b (hs (Finset.mem_insert_self b s))).1⟩
        obtain ⟨hP0, hP⟩ := ih ((Finset.subset_insert b s).trans hs)
        have hx0 : (c none - b) ^ n b ≠ 0 := zpow_ne_zero _ (coeff_ne_zero_of_val_lem b h_le_hyp_3448.2)
        rw [Finset.prod_insert hbs, polynomial_rings_eq_lem_98 D hx0 hP0, witt_subspace_eq_lem_2 D (coeff_ne_zero_of_val_lem b h_le_hyp_3448.2)]
        refine ⟨mul_ne_zero hx0 hP0, IsIntegral.add (IsIntegral.mul ?_ (ArtinGaloisNs1088 b h_le_hyp_3448)) hP⟩
        simpa using h_val_hyp_54 (n b)
    obtain ⟨hP0, hP⟩ := mvpoly_poly_tot_deg_le_lem_206 PolynomialRingsNs1156 subset_rfl
    rw [hfeq, polynomial_rings_eq_lem_98 D ha0 hP0]
    exact (matrix_linear_prop_lem_1936 hle (h_step_hyp_46352 a h_step_hyp_20054 (artin_galois_prop_lem_3028 (hG 1 (by norm_num)) convex_measure_prop_lem_1812))).add hP
  refine ⟨fun x hx => ?_, key⟩
  have hx' : x ∈ Algebra.adjoin ℚ ((R : Set E.K) ∪ S) := by
    rwa [Algebra.adjoin_union, Algebra.adjoin_eq]
  refine (polynomial_rings_mem_lem_240 R' D _ ?_ x hx').2
  rintro s (hs | hs)
  · exact ⟨polynomial_rings_prop_lem_1866 (hle hs), matrix_linear_prop_lem_1936 hle (h_mem_hyp_3478 s hs)⟩
  refine ⟨polynomial_rings_prop_lem_1866 (hSR s hs), ?_⟩
  rcases hs with (⟨mvpoly_poly_supp_mem_lem_114, log_height_finrank_log_le_lem_8, h_eq_hyp_2826⟩ | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩
  · by_cases hs0 : s = 0
    · rw [hs0, map_zero]
      exact isIntegral_zero
    have e : D s = s * (D s / s) := by field_simp
    rw [e]
    exact (polynomial_rings_prop_lem_1866 (hSR s (Or.inl (Or.inl ⟨mvpoly_poly_supp_mem_lem_114, log_height_finrank_log_le_lem_8, h_eq_hyp_2826⟩)))).mul (key s mvpoly_poly_supp_mem_lem_114 log_height_finrank_log_le_lem_8)
  · exact h_le_hyp_5952 b hb
  · rw [polynomial_rings_eq_lem_100 D (hunit b hb).1]
    exact (polynomial_rings_prop_lem_1866 (hSR _ (Or.inr ⟨b, hb, rfl⟩))).neg.mul (MatrixLinearNs746 b hb)

end Arithmetic2.PolynomialRingsNs858
