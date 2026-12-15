import Proofs.MatrixLinear.MMatrixLinear154

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.M
open Matrix Filter Topology PureShimura.L PureShimura.E PureShimura.E.MatrixLinearNs1720

theorem det_card_eq_lem_14 {D : PolynomialRingsNs280} {r M : ℕ} {τ : CoreArithmeticNs1920 D.n ℚ} (h : τ ∈ CoreArithmeticNs1252 D r M) : D.MatrixLinearNs62 D τ := h.2.1.elim fun _ d =>
  ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 d.2.1.isUnit)).trans (Fintype.card_fin _), rfl, h.1⟩
def MatrixLinearNs100 {V : Type} [AddCommGroup V] (b : V → V → V) (Z : Fin 3 → Fin 3 → V) : Prop := ∀ i j, i ≠ j →
  b (Z i j) (b (Z i j) (Z j i)) = -(Z i j + Z i j) ∧ ∀ k, k ≠ i → k ≠ j → b (Z i j) (Z j k) = Z i k ∧ b (Z i j) (Z i k) = 0 ∧ b (Z i j) (Z k j) = 0
structure PolynomialRingsNs1402 (D : PolynomialRingsNs280) {K : Type} [Field K] (Z : Fin 3 → Fin 3 → IsPolynomialRingsEqPred490 D.n K) : Prop where
  rel : MatrixLinearNs100 (ad D.L K · *ᵥ ·) Z
  all : ∀ W : Submodule K (IsPolynomialRingsEqPred490 D.n K), Z 0 1 ∈ W → (∀ b, ∀ w ∈ W, ad D.L K b *ᵥ w ∈ W) → W = ⊤
theorem PolynomialRingsNs1402.witt_subspace_exists_lem_2 {D : PolynomialRingsNs280} {K : Type} [Field K] [CharZero K] {Z : Fin 3 → Fin 3 → IsPolynomialRingsEqPred490 D.n K} (h : PolynomialRingsNs1402 D Z) {i j} (d : i ≠ j) :
    IsNilpotent (ad D.L K (Z i j)) := matrix_linear_prop_lem_214 (h := ad D.L K (Z i j) *ᵥ Z j i) two_ne_zero (coeff_iff_lem_68.2 (by
  rw [matrix_eq_lem_1910, show ad D.L K (Z i j) *ᵥ _ = _ from (h.rel i j d).1, neg_neg, Int.cast_ofNat, two_smul]))
theorem convex_measure_eq_lem_2338 (tau : IsPrimeCoprimeExistsPred2) (schemes_curves_eq_lem_1218 : AnalyticSubmoduleStruct) (D : PolynomialRingsNs280) (r : ℕ) [hr : Fact r.Prime] {Z} (S : Subgroup (GL (Fin D.n) ℚ_[r])) (sp : W.IsPolynomialRingsNeZeroPred D)
    (matrix_linear_le_lem_238 : 3 < r) (witt_subspace_eq_lem_2272 : PolynomialRingsNs1402 D Z) (cl : IsClosed (S : Set (GL (Fin D.n) ℚ_[r]))) (h1 : ∀ i j (d : i ≠ j) t, contDef_48 (witt_subspace_eq_lem_2272.witt_subspace_exists_lem_2 d) t ∈ S)
    (h2 : ∀ s ∈ S, ∀ Y (n : IsNilpotent (ad D.L _ Y)), Tendsto (fun m : ℕ => s ^ m * contDef_48 n 1 * (s ^ m)⁻¹) atTop (𝓝 1) → contDef_48 n 1 ∈ S) :
    (∃ j, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (3 * r ^ j), ∃ g ∈ S, g.1 = core_arithmetic_eq_lem_218 (matrixMatrixDef_106 γ)) ∧ W.CoreArithmeticNs4008 D ⊆ closure (W.artin_galois_iff_lem_86 '' {α ∈ CoreArithmeticNs1252 D r 3 | ∃ g ∈ S, g.1 = core_arithmetic_eq_lem_218 α}) := by
  have e2 := (witt_subspace_eq_lem_2272.rel 0 1 (by decide)).1
  have f2 := (witt_subspace_eq_lem_2272.rel 1 0 (by decide)).1
  simp only [← two_smul ℚ_[r]] at e2 f2
  have hh := (matrix_linear_eq_lem_4996 (L := D.L) (Z 0 1) (Z 1 0)).symm
  rw [matrix_eq_lem_1910 (Z 1 0) (Z 0 1), mulVec_neg, ← matrix_eq_lem_1910] at f2
  generalize ad D.L ℚ_[r] (Z 0 1) *ᵥ Z 1 0 = h at e2 f2 hh
  rw [matrix_eq_lem_1910, neg_inj] at e2
  obtain ⟨t, hA⟩ := (matrix_linear_eq_lem_10412 ℚ_[r] D.n _ _ _ (witt_subspace_eq_lem_2272.witt_subspace_exists_lem_2 (by decide)) (witt_subspace_eq_lem_2272.witt_subspace_exists_lem_2 (by decide)) hh).2 (by rw [← matrix_linear_eq_lem_4996, e2, matrix_linear_eq_zero_lem_1314]) (by rw [← matrix_linear_eq_lem_4996, f2, matrix_linear_eq_lem_11984, matrix_linear_eq_zero_lem_1314])
  have IsClosedAbsExistsPred2 : Z 0 1 ∈ ConvexMeasureNs1494 (ad D.L _ h) 2 := coeff_iff_lem_68.2 (by simpa using e2)
  have ex : ∀ u : ℚ_[r], u ≠ 0 → ∃ s ∈ S, MatrixLinearNs2814 D.L s.1 ∧ ∀ k, ∀ w ∈ ConvexMeasureNs1494 (ad D.L _ h) k, s.1 *ᵥ w = u ^ k • w := fun u u0 => by
    have a := h1 0 1 (by decide)
    have b := h1 1 0 (by decide)
    obtain ⟨s, s1, s2⟩ := matrix_linear_mem_lem_92 t u0
    have key : ∀ g : CoreArithmeticNs1920 D.n ℚ_[r], (∀ k, ∀ w ∈ ConvexMeasureNs1494 (ad D.L _ h) k, g *ᵥ w = u ^ k • w) →
        MatrixLinearNs2814 D.L g ∧ ∀ k, ∀ w ∈ ConvexMeasureNs1494 (ad D.L _ h) k, g *ᵥ w = u ^ k • w := fun g e =>
      ⟨(matrix_linear_eq_lem_8432 t fun k w m => (s2 k w m).trans (e k w m).symm : s = g) ▸ s1, e⟩
    exact ⟨_, mul_mem (mul_mem (mul_mem (a u) (b (-u⁻¹))) (a u)) (mul_mem (mul_mem (a (-1)) (b 1)) (a (-1))), key _ fun k w m => by
      simpa only [Units.val_mul, contDef_48, tot_deg_exists_of_mvpoly_poly_lem_8, matrix_linear_eq_zero_lem_1314, neg_one_smul, one_smul, matrix_linear_eq_lem_11984] using hA u k w u0 (coeff_iff_lem_68.1 m)⟩
  have tensorPower : ∀ {s : CoreArithmeticNs1920 D.n ℚ_[r]} {u : ℚ_[r]} {w}, s *ᵥ w = u • w → ∀ i : ℕ, s ^ i *ᵥ w = u ^ i • w := fun {s u w} e i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ s, ← mulVec_mulVec, e, mulVec_smul, ih, smul_smul, pow_succ']
  have hN : ∀ Y ∈ {Y | ∃ m ≠ 0, Y ∈ ConvexMeasureNs1494 (ad D.L _ h) m}, IsNilpotent (ad D.L _ Y) ∧
      ∀ c : ℚ_[r], tot_deg_exists_of_mvpoly_poly_lem_8 D (c • Y) ∈ S.toSubmonoid.map (Units.coeHom _) := fun Y ⟨m, m0, w⟩ => ⟨matrix_linear_prop_lem_214 m0 w, fun c => by
    have n := matrix_linear_eq_lem_8324 (matrix_linear_prop_lem_214 m0 w) c
    obtain ⟨s, s0, s1, s2⟩ := ex (r ^ m) (zpow_ne_zero _ convexMeasureDef_642)
    refine ⟨contDef_48 n 1, h2 s s0 _ n ((cont_eq_lem_292 n).2 ▸ (((cont_eq_lem_292 n).1.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := ((r : ℚ_[r]) ^ m) ^ m) (by
        rw [← _root_.zpow_mul, norm_zpow]; exact zpow_lt_one₀ abelianHeightsDef_526 matrixDef_4 (mul_self_pos.2 m0)))).congr fun i =>
          eq_mul_inv_of_mul_eq (Units.ext (mvpoly_poly_eq_lem_416 ?_ (matrix_linear_eq_lem_8324 n 1) (matrix_linear_eq_lem_8324 n _)).symm)), congrArg (tot_deg_exists_of_mvpoly_poly_lem_8 D) (one_smul _ _)⟩
    rw [one_smul, ← tensorPower (s2 m _ (Submodule.smul_mem _ c w)), Units.val_pow_eq_pow_val]
    exact abs_eq_lem_54 s1 i _⟩
  obtain ⟨ε, e0, h_step_hyp_51630⟩ := val_lt_lem_294 D r _ _ hN (matrix_linear_eq_of_submodule_abs_lem t IsClosedAbsExistsPred2 witt_subspace_eq_lem_2272.all)
  have norm_sum_eq_lem_28 : ∀ g, Lie.MatrixLinearNs34 D.L g → ArtinGaloisNs2082 ε g 1 → ∃ u ∈ S, u.1 = g := fun g complex_analytic_eq_lem_432 d => ⟨complex_analytic_eq_lem_432.1.unit, cl.closure_subset
    ((Units.isOpenEmbedding_val.isInducing.closure_eq_preimage_closure_image _).ge (h_step_hyp_51630 g complex_analytic_eq_lem_432 d)), rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (3 * r ^ j), ∃ g ∈ S, g.1 = core_arithmetic_eq_lem_218 (matrixMatrixDef_106 γ) := (matrixLinearDef_60 (l := r) 1 e0).exists.imp fun j d γ m => by
    obtain ⟨b, c⟩ := ((card_abs_eq_lem_4 D _).1 γ).1 m
    rw [show core_arithmetic_eq_lem_218 (matrixMatrixDef_106 γ) = artinGaloisDef_1108 ℚ_[r] γ from MatrixLinearNs1604.matrix_eventually_lem_2 γ]
    refine norm_sum_eq_lem_28 _ ⟨IsUnit.of_mul_eq_one _ (matrix_linear_eq_lem_8980 γ).1, matrix_linear_eq_lem_11240 b⟩ fun p q => lt_of_le_of_lt ?_ d
    obtain ⟨k, e⟩ := c p q
    rw [show (artinGaloisDef_1108 ℚ_[r] γ - 1) p q = (r : ℚ_[r]) ^ j * (3 * k : ℤ) from
      (congrFun₂ ((map_sub (Int.castRingHom ℚ_[r]).mapMatrix γ.1 1).trans (by rw [map_one]; rfl)) p q).symm.trans
        ((congrArg Int.cast e).trans (by push_cast; ring)), norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (Padic.norm_int_le_one _) (by positivity)
  refine ⟨⟨j, hj⟩, ?_⟩
  obtain ⟨s, s0, s1, s2⟩ := ex r convexMeasureDef_642
  obtain ⟨a, c1, matrix_linear_eq_lem_12938⟩ := matrixDef_8 (K := ℚ_[r]) D.mem h
  obtain ⟨τ, h_mem_hyp_4218, i, v, v', i0, fx, IsIntegralExistsPred, h_step_hyp_39596, val_iff_lem_160, matrix_linear_prop_lem_322, e1, cm⟩ := tau D r 3 s.1 a three_pos ((Nat.coprime_primes Nat.prime_three hr.1).2 matrix_linear_le_lem_238.ne)
    ⟨s.isUnit, s1⟩ c1 (fun b m => ⟨(matrix_linear_eq_lem_12938 b m).1.elim fun k e => by simpa using s2 0 b (matrix_linear_mem_lem_1260 t k e), (matrix_linear_eq_lem_12938 b m).2⟩) _ (lt_min e0 one_pos)
  obtain ⟨v, mv, rfl⟩ := norm_sum_eq_lem_28 v IsIntegralExistsPred fun p q => (val_iff_lem_160 p q).trans_le (min_le_left _ _)
  obtain ⟨-, -, matrixDef_726, -⟩ := core_arithmetic_prop_lem_1014 ((matrix_norm_iff_lem one_pos).2 fun p q => (matrix_linear_prop_lem_322 p q).trans_le (min_le_right _ _))
  obtain ⟨v', h_step_hyp_63414, rfl⟩ := norm_sum_eq_lem_28 v' h_step_hyp_39596 fun p q => (matrix_linear_prop_lem_322 p q).trans_le (min_le_left _ _)
  replace e1 : (v * (s ^ i * v') * v⁻¹).1 = core_arithmetic_eq_lem_218 τ := by
    rw [Units.val_mul, Units.mul_inv_eq_iff_eq_mul, e1, mul_assoc]; rfl
  refine (schemes_curves_eq_lem_1218 D (3 * r ^ j) τ sp (mul_pos three_pos (pow_pos hr.1.pos j)) (det_card_eq_lem_14 h_mem_hyp_4218) fx fun fin => ?_).trans
    (closure_mono (Set.image_mono fun α m => ?_))
  · obtain ⟨N, MatrixLinearNs996, e⟩ := isOfFinOrder_iff_pow_eq_one.1 fin
    have : (v * (s ^ i * v') * v⁻¹) ^ N = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, e1]
      exact (map_pow (Rat.castHom ℚ_[r]).mapMatrix τ N).symm.trans (by rw [e, map_one]; rfl))
    have c : Commute (s ^ i) v' := Commute.pow_left (Units.ext cm) i
    rw [conj_pow, conj_eq_one_iff, c.eq, c.symm.mul_pow, ← pow_mul] at this
    have k : v'.1 ^ N * s.1 ^ (i * N) = 1 := congrArg Units.val this
    have z : ‖(of fun p _ => Z 0 1 p : CoreArithmeticNs1920 D.n ℚ_[r])‖ ≤ ‖((r : ℚ_[r]) ^ (2 : ℤ)) ^ (i * N)‖ * ‖(of fun p _ => Z 0 1 p : CoreArithmeticNs1920 D.n ℚ_[r])‖ := by
      rw [← norm_smul, ← show s.1 ^ (i * N) * of (fun p _ => Z 0 1 p) = ((r : ℚ_[r]) ^ (2 : ℤ)) ^ (i * N) • of fun p _ => Z 0 1 p from
        Matrix.ext fun p _ => congrFun (tensorPower (s2 2 _ IsClosedAbsExistsPred2) (i * N)) p]
      refine (congrArg norm (by rw [← mul_assoc, k, one_mul])).trans_le (matrixLinearDef_216 (g := v'.1 ^ N) ?_ _)
      exact (norm_pow_le' _ MatrixLinearNs996).trans (pow_le_one₀ (norm_nonneg _) matrixDef_726)
    have l1 : ‖((r : ℚ_[r]) ^ (2 : ℤ)) ^ (i * N)‖ < 1 := by
      rw [norm_pow, norm_zpow]; exact pow_lt_one₀ (by positivity) (zpow_lt_one₀ abelianHeightsDef_526 matrixDef_4 two_pos) (mul_pos i0 MatrixLinearNs996).ne'
    have z0 : (of fun p _ => Z 0 1 p : CoreArithmeticNs1920 D.n ℚ_[r]) = 0 := norm_le_zero_iff.1 (by_contra fun n => by nlinarith)
    have := witt_subspace_eq_lem_2272.all ⊥ (_root_.funext fun p => congrFun₂ z0 p p) fun b w m => by rw [show w = 0 from m, mulVec_zero]; rfl
    exact sp.1 (_root_.funext fun p => absurd (congrFun (this.ge (x := 1) trivial) p) one_ne_zero)
  obtain ⟨⟨β, b, e⟩, g, c, d⟩ := (Submonoid.closure_le (S := (subsetEqualIndicator r D 3 ⊓ S.toSubmonoid.map (Units.coeHom _)).comap (coeff_deg_sum_mem_lem ℚ_[r]))).2 (by
    rintro _ (rfl | ⟨γ, g, rfl⟩)
    · exact ⟨⟨_, h_mem_hyp_4218, rfl⟩, _, S.mul_mem (S.mul_mem mv (S.mul_mem (S.pow_mem s0 i) h_step_hyp_63414)) (S.inv_mem mv), e1⟩
    · exact ⟨⟨_, matrix_linear_mem_lem_1630 hr.1.pos (core_arithmetic_le_lem_6248 (dvd_mul_right 3 _) g), rfl⟩, hj γ g⟩) m
  exact ⟨Matrix.map_injective (Rat.cast_injective (α := ℚ_[r])) e ▸ b, g, c, d⟩

end PureShimura.CoreArithmeticNs3740.M
