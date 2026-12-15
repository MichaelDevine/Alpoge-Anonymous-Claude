import Proofs.CoreArithmetic.MatrixLinearNs1282CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.MatrixLinearNs1282
open Matrix Polynomial
open L (MatrixLinearNs2814)
open E (AlgClosureLoc10)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)

theorem artin_galois_eq_lem_5126 {D D' : PolynomialRingsNs280} {i : ArtinGaloisNs846 D D'} {c q : ℕ} {s : CoreArithmeticNs1540 i c q} (τ : CoreArithmeticNs1994 s) :
    ∀ l ∈ τ.𝓛, ∀ ρ, (τ.v l).ArtinGaloisNs78 ρ → CoreArithmeticNs3388 (s.L ⊓ i.F) ρ (.refl ℂ) → CoreArithmeticNs3388 s.L ρ (.refl ℂ) := by
  intro l m ρ supp_coeff_eq_lem_16 complex_analytic_eq_lem_432 z hz
  obtain ⟨a, a1, a0, -, a2, a3⟩ := (τ.pl l m).2.2.2.2.2.2.2.1
  have k := a3 ρ ((τ.v l).iso ρ supp_coeff_eq_lem_16) (matrix_eq_lem_1710 s.fl.2.2.1 complex_analytic_eq_lem_432) (matrix_eq_lem_1710 s.fl.2.2.2.2.1 complex_analytic_eq_lem_432)
    fun x => ⟨fun h => by simpa [Function.comp_def] using artin_galois_iff_lem_156 ρ.symm h, artin_galois_iff_lem_156 ρ⟩
  obtain ⟨j, core_arithmetic_exists_lem_50⟩ := Function.ne_iff.1 a0
  obtain ⟨st, mem⟩ := s.IsMvpolyPolyCoeffNeZeroPred.1.matrixLinearDef_1292 c a a1 a2
  replace st : star (a j) = -a j := congrFun st j
  replace k : ρ (a j) = a j := congrFun k j
  have surjDef_24 : star z ∈ s.L := (s.IsMvpolyPolyCoeffNeZeroPred.1.pt.2.2.2.2 starRingAut z hz).1
  have re (y) (m : y ∈ s.L) (e : star y = y) : ρ y = y := complex_analytic_eq_lem_432 y ⟨m, s.fl.2.1 y m e⟩
  have h1 := re _ (add_mem hz surjDef_24) (by rw [star_add, star_star, add_comm])
  have h2 := re _ (mul_mem (sub_mem hz surjDef_24) (mem j)) (by rw [star_mul', st, star_sub, star_star]; ring)
  rw [map_mul, k, mul_left_inj' core_arithmetic_exists_lem_50, map_sub] at h2
  rw [map_add] at h1
  show ρ z = z
  linear_combination (h1 + h2) / 2

theorem artin_galois_eq_lem_6736 (hE : IsMatrixExistsPred210) : PolynomialRingsStruct412 := by
  refine fun c₁ => ⟨3, fun D D' D₁ i c q q₁ s τ b δ w δ₀ val_iff_lem_160 hc zmodZmodDef_172 h_eq_hyp_8010 co l m β hβ => ?_⟩
  have sp := artin_galois_eq_lem_5126 τ l m
  refine ⟨fun ρ d g => sp ρ d fun z m => g z m.2, ?_⟩
  obtain ⟨nd, a0, -⟩ := τ.pl l m
  generalize τ.v l = v at sp
  have T := τ.submoduleDef_184.ty
  have M := τ.submoduleDef_184.mem
  have K := s.det_le_lem_16.1
  have hε := K.fa.2.2.1
  have q0 := b.complexAnalyticDef_134.2.1
  have pd := s.pd v.toVal (by
    rw [← Nat.cast_mul, ← map_natCast v.κ, v.nm]; exact Padic.norm_natCast_eq_one_iff.2 (l.2.coprime_iff_not_dvd.2 nd))
  have ev {y} (h : i.e *ᵥ y = y) : s.ε *ᵥ y = y := by rw [← h, mulVec_mulVec, K.fa.2.1]
  have ex : s.ε *ᵥ τ.x = τ.x := M.2.2.2.2.elim (fun h => by
    rw [eq_add_of_sub_eq h]; simp only [mulVec_add, mulVec_sub, mulVec_mulVec, K.fa.2.1, K.mu.2.1]) ev
  obtain ⟨e₁, t⟩ : ∃ e₁, CoreArithmeticNs3552 b v e₁ := matrix_eq_zero_lem b b.combinatoricsGraphDef_306.2.2.1 b.rat.2.1
  obtain ⟨e, r, he⟩ := matrix_eq_zero_lem b (v := v) (A₀ := i.e * b.J') (by rw [← Matrix.mul_assoc, K.fa.2.1])
    (matrix_eq_lem_1686 (fun x y => (s.fl.2.2.1 x y).2) b.rat.2.1)
  replace he := t.matrix_abs_iff_lem_6.2 he
  replace r : PolynomialRingsNs756 b v e i.e := r
  have mvpoly_poly_le_of_submodule_lem {y₀} (p : s.ε *ᵥ y₀ = y₀) (g : ∀ j, y₀ j ∈ s.L) : ∃ y, mvpolyPolyDef_720 b v y = y₀ ∧ e₁ *ᵥ y = y :=
    (matrixZmodZmodDef_14 b p fun ρ d a => funext fun j => sp ρ d (fun z m => a z m.2) _ (g j)).imp fun y h => ⟨h.1, t.matrix_abs_iff_lem_4.2 h.2⟩
  have separable_eq_lem_16 {y} (h : y ∈ Set.range s.R.z) (j) : y j ∈ s.L := by obtain ⟨k, rfl⟩ := h; exact (s.IsMvpolyPolyCoeffNeZeroPred.1.pr k).2.2.2.1 j
  obtain ⟨st, hL⟩ := s.IsMvpolyPolyCoeffNeZeroPred.1.matrixLinearDef_1292 c _ M.1 T.sum_prop_of_coeff_lem.1
  obtain ⟨h, h1, h2⟩ := mvpoly_poly_le_of_submodule_lem (ev T.mem.1) hL
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := mvpoly_poly_le_of_submodule_lem ex (s.IsMvpolyPolyCoeffNeZeroPred.1.matrixLinearDef_1292 2 _ M.2.1 T.sum_prop_of_coeff_lem.2.1).2
  obtain ⟨E, CoreArithmeticNs3744, E2⟩ := mvpoly_poly_le_of_submodule_lem (ev T.mem.2.1) (separable_eq_lem_16 M.2.2.1)
  obtain ⟨E', PolynomialRingsNs1186, MatrixLinearNs1124⟩ := mvpoly_poly_le_of_submodule_lem (ev T.mem.2.2.1) (separable_eq_lem_16 M.2.2.2.1)
  obtain ⟨h', H⟩ := lift b (v := v) (s.L ⊓ i.F) (fun σ => ¬ ArtinGaloisNs2186 v i.F σ ∧ ArtinGaloisNs2186 v (s.L ⊓ i.F) σ) inf_le_right s.fl.2.2.2.1
    (fun _ _ g => and_congr (matrix_linear_iff_lem_28 g).not (matrix_linear_iff_lem_28 fun z m => g z m.2)) (fun _ _ d => and_congr (matrix_linear_iff_lem_1072 d).not (matrix_linear_iff_lem_1072 d))
    (fun _ => And.right) (ev T.mem.1) fun ρ d a => funext fun j => sp ρ d a _ (hL j)
  have j' : CoreArithmeticNs3204 b v h' τ.h (s.L ⊓ i.F) := fun σ => (em _).symm.imp (H σ).2 fun a =>
    a.2.imp fun ρ p => ⟨p.1, p.2, (H σ).1 a ρ p.1 p.2⟩
  have j : CoreArithmeticNs3204 b v h τ.h (s.L ⊓ i.F) := h1 ▸ t.val_lt_lem_128 h2 inf_le_right
  have Y := t.polynomial_rings_eq_lem_72 hε (c' := c₁) (h := h) (x := x) (E := E) (E' := E') (by rwa [h1, x1, CoreArithmeticNs3744, PolynomialRingsNs1186]) (by omega) r K.fa.2.1 he h2 core_arithmetic_le_lem_5742 E2 MatrixLinearNs1124
  obtain ⟨t₀, t1, t2, matrix_linear_le_lem_2088⟩ := tor Y.sum_prop_of_coeff_lem.2.1 (pow_ne_zero (τ.a l) (Nat.cast_ne_zero.2 l.2.ne_zero : ((l.1 : ℕ) : ℚ_[l]) ≠ 0))
  have l1 : (1 : ℝ) ≤ l.1 := Nat.one_le_cast.2 l.2.pos
  have mvpoly_poly_eq_lem_1986 : (1 : ℝ) ≤ l.1 ^ q₁.factorization l := one_le_pow₀ l1
  have polynomial_rings_eq_lem_3516 {z : ℝ} (h : z ≤ l.1 ^ q₁.factorization l * (l.1 ^ q₁.factorization l * l.1 ^ q₁.factorization l)) : z ≤ l.1 ^ β := by
    rw [← pow_add, ← pow_add] at h; exact h.trans (pow_le_pow_right₀ l1 (by omega))
  have sumProdDef_16 : (v.ν q)⁻¹ ≤ l.1 ^ q₁.factorization l := by
    rw [← map_natCast v.κ, v.nm, ← euclid_norm_eq_lem_8 q0, ← Int.cast_natCast q]
    exact (norm_le_lem_1184 (Int.natCast_dvd_natCast.2 ((mul_assoc q _ _ ▸ dvd_mul_right q _).trans val_iff_lem_160)) q0).2
  have matrixLinearDef_164 {a c'} (p : a ∈ core_arithmetic_le_lem i.𝔱) (z : MatrixLinearNs2588 D.L c' a) : ConvexMeasureSitesNs v.toVal (l.1 ^ q₁.factorization l * l.1 ^ q₁.factorization l) a := fun k =>
    (abelian_heights_eq_lem_142 s.R pd.ok.1 pd.IsMvpolyPolyCardExistsPred10.2.2.1 p z k).trans (mul_self_le_mul_self (inv_nonneg.2 (v.ν.nonneg _)) sumProdDef_16)
  have complexAnalyticDef_86 : MatrixLinearNs2280 v.toVal (l.1 ^ q₁.factorization l) b.J' := matrix_linear_prop_of_matrix_lem_172 v q0 b.rat.2.2.2.1 (.refl ℂ)
  have h_eq_hyp_3380 := t.matrix_abs_iff_lem_6.2 t.2
  have val_fld_3610 : convexMeasureDef_662 l δ ∈ G D₁.L ℚ_[l] := matrix_linear_mem_lem_1398 _ h_eq_hyp_8010.1
  have convexMeasureDef_860 : convexMeasureDef_662 l w ∈ G D₁.L ℚ_[l] := matrix_linear_mem_lem_1398 _ zmodZmodDef_172.1
  have u0 : s.u ≠ 0 := left_ne_zero_of_mul_eq_one s.un.2.1
  obtain ⟨P, hP⟩ := artin_galois_eq_lem_492 T.sum_prop_of_coeff_lem.1 co (core_arithmetic_lt_lem_20 u0 s.un.2.2.2) Int.cast
  obtain ⟨Q, hQ⟩ := artin_galois_eq_lem_492 T.sum_prop_of_coeff_lem.1 (fun _ _ => matrix_linear_iff_lem_1094.1) Int.cast_injective.injOn (s.u ^ ·)
  have fx' {y} (p : CoreArithmeticNs3204 b v y τ.h (s.L ⊓ i.F)) {k} (g : k ∈ G D₁.L ℚ_[l]) (c : k ∈ sum_iff_lem {(convexMeasureDef_662 l δ).1}) : k ∈ abs_exists_lem y :=
    artin_galois_iff_lem_228.2 (p.polynomial_rings_exists_lem T.mem.2.2.2.2.1 (fun x y => ⟨mul_mem (hL x) (hL y), s.fl.2.1 _ (mul_mem (hL x) (hL y)) (by
      rw [star_mul', show star (τ.h x) = -τ.h x from congrFun st x, show star (τ.h y) = -τ.h y from congrFun st y, neg_mul_neg])⟩) h_eq_hyp_8010
      (matrix_linear_exists_lem_22 T.sum_prop_of_coeff_lem.1 fun i _ y m => (hP i y m).trans (matrix_linear_iff_lem_1094.1 m).symm) g (matrix_linear_iff_lem_714.1 c))
  refine ⟨t₀, ⟨e₁, e, h, h', x, E, E', t₀, ⟨⟨by have := pd.ok.1.1; omega, ?_⟩, a0⟩, ⟨Y, j'.sum_prop_of_coeff_lem hε (matrix_linear_eq_lem_10942 T.sum_prop_of_coeff_lem.1 (by omega))⟩,
    ⟨fun y p k => polynomial_rings_eq_lem_3516 ?_, fun x y => polynomial_rings_eq_lem_3516 (t.artinGaloisDef_58 he (by positivity) ?_ x y), fun x y => polynomial_rings_eq_lem_3516 (t.artinGaloisDef_58 h_eq_hyp_3380 (by positivity) ?_ x y), ?_⟩,
    ⟨t.combinatoricsGraphDef_36 hε, h_eq_hyp_3380, he, core_arithmetic_le_lem_5742, (t.matrix_linear_eq_lem_4294 (y := 0) (((H (.refl ℂ)).2 fun a => a.1 ⟨_, matrix_linear_eq_lem_4502, matrix_linear_eq_lem_5766⟩).trans core_arithmetic_eq_zero_lem_948.symm)).trans (mulVec_zero _)⟩,
    ⟨⟨t1, combinatorics_graph_iff_lem_98.2 ?_⟩, fun _ => rfl, fun i y p => by rw [t2 i y p, _root_.zpow_mul, zpow_natCast]⟩,
    convexMeasureDef_860, t.core_arithmetic_le_lem_2538 (by rw [← mul_assoc, (submodule_iff_lem_66.1 convexMeasureDef_860).2 _ (t.combinatoricsGraphDef_36 hε), mul_assoc, he]) he ((core_arithmetic_eq_zero_lem_656 zmodZmodDef_172).mul r) r K.ww.2.1, fun k g =>
      ⟨fun o f => matrix_linear_iff_lem_714.2 (t.core_arithmetic_eq_lem_276 hε h_eq_hyp_8010 (P := Q) (h1 ▸ matrix_linear_exists_lem_22 T.sum_prop_of_coeff_lem.1 fun i _ y m => (hQ i y m).trans (co i y m).symm) g o (artin_galois_iff_lem_228.1 f)),
        fun c => ⟨fx' j g c, fx' j' g c⟩, fun _ c => ?_⟩⟩, rfl, ⟨t.1, r, h1, x1⟩, fun σ n =>
    ⟨t.2 σ n, fun a => (H σ).1 ⟨n, _, matrix_linear_eq_lem_4502, fun z m => a z m.1⟩ _ matrix_linear_eq_lem_4502 fun z m => a z m.1, j' σ⟩⟩
  · obtain ⟨p, p'⟩ := norm_le_lem_1184 (l := l) (a := (2 * c₁).factorial * (matrix_linear_mem_lem_2370 D₁.L ℤ).det) (Int.natAbs_dvd_natAbs.1 (by
      rw [Int.natAbs_mul]; exact (mul_assoc q _ _ ▸ dvd_mul_left _ q).trans val_iff_lem_160)) q0
    rw [euclid_norm_eq_lem_8 q0] at p'
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_det] at p p'
    exact (inv_le_iff_one_le_mul₀ p).1 (p'.trans (pow_le_pow_right₀ l1 (by omega)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at p
    rcases p with rfl | rfl | rfl
    exacts [j.convex_measure_le_lem_54 (by positivity) (matrixLinearDef_164 M.1 T.sum_prop_of_coeff_lem.1) k, j'.convex_measure_le_lem_54 (by positivity) (matrixLinearDef_164 M.1 T.sum_prop_of_coeff_lem.1) k,
      (t.val_lt_lem_128 core_arithmetic_le_lem_5742 le_rfl).convex_measure_le_lem_54 (by positivity) (x1 ▸ matrixLinearDef_164 M.2.1 T.sum_prop_of_coeff_lem.2.1) k]
  · rw [r]; exact MatrixLinearNs2280.mul (fun x y => (pd.IsMvpolyPolyCardExistsPred10.1 x y).trans sumProdDef_16) complexAnalyticDef_86 (by positivity) (by positivity)
  · rw [t.1]; exact fun x y => (complexAnalyticDef_86 x y).trans (le_mul_of_one_le_left (by positivity) mvpoly_poly_eq_lem_1986)
  · rw [inv_mul_cancel]
    exact ⟨fun x y => (mvpoly_poly_matrix_le_lem_16 x y).trans (one_le_pow₀ l1), fun x y => (mvpoly_poly_matrix_le_lem_16 x y).trans (one_le_pow₀ l1)⟩
  · rintro _ (rfl | rfl) <;> apply matrix_linear_le_lem_2088
    · rw [(submodule_iff_lem_66.1 val_fld_3610).1, t.polynomial_rings_exists_lem hε val_fld_3610 (core_arithmetic_eq_zero_lem_656 h_eq_hyp_8010) core_arithmetic_le_lem_5742 (by rw [x1, co 0 _ T.sum_prop_of_coeff_lem.2.2.1, zpow_zero, one_smul])]
    · rw [(submodule_iff_lem_66.1 convexMeasureDef_860).1, t.polynomial_rings_exists_lem hε convexMeasureDef_860 (core_arithmetic_eq_zero_lem_656 zmodZmodDef_172) core_arithmetic_le_lem_5742 (by rw [x1, artin_galois_iff_lem_228.1 (K.ww.2.2.1 _ M.2.1)])]
  · obtain ⟨k₀, g₀, a1, a2⟩ := (hE _ _ _ _ _ b hε).2.2 (.refl ℂ) _ (matrix_linear_mem_lem_1398 v.κ g)
    replace a1 : PolynomialRingsNs756 b v k.1 k₀.1 := a1
    have := (K.ww.2.2.2.2.2.2.2 k₀ g₀).2 _ T.mem.2.2.2.2.1 T.mem.1 ⟨matrix_linear_iff_lem_714.2 (core_arithmetic_eq_lem_9924 ((submodule_iff_lem_66.1 g₀).2 _ hε)
      ((submodule_iff_lem_66.1 K.ww.1).2 _ hε) a2 (.inr (((core_arithmetic_eq_zero_lem_656 zmodZmodDef_172).mul a1).threeSiteGhzOrWittVar (matrix_linear_iff_lem_714.1 c.1 ▸ a1.mul (core_arithmetic_eq_zero_lem_656 zmodZmodDef_172))))),
      artin_galois_iff_lem_228.2 (by rw [← h1, ← a1.suppCoeffDef, artin_galois_iff_lem_228.1 c.2])⟩
    exact matrix_linear_iff_lem_714.2 (t.core_arithmetic_le_lem_2538 (by rw [← mul_assoc, he]) (by rw [← mul_assoc, (submodule_iff_lem_66.1 g).2 _ (t.combinatoricsGraphDef_36 hε), mul_assoc, he]) (r.mul a1)
      (a1.mul r) (matrix_linear_iff_lem_714.1 this))
end PureShimura.CoreArithmeticNs2568.MatrixLinearNs1282
