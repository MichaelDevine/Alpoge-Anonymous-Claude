import Proofs.CoreArithmetic.CoreArithmeticNs2522PrimeNormPrime
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearIffPart2
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesEqPart5

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 Matrix SchemesCurvesGaloisNs4

variable {g k m n : ℕ} {K : AlgClosureLoc10}

def ArtinGaloisNs2698.ConvexMeasureFixedNs (c : ArtinGaloisNs2698 g k m) (γ : RingAut AlgebraicNumbers) : Prop :=
  ∀ l, ∀ a ∈ c.classes, ∀ t, up l = (4 * artinGaloisDef_112 g k) • (up a + k • t) →
    ∀ i j, γ (c.value i l / c.value j l) = c.value i l / c.value j l

theorem ArtinGaloisNs2698.CoreArithmeticModelNs.core_arithmetic_exists_of_discr_finrank_lem [NumberField K] {c : ArtinGaloisNs2698 g k m} (v : c.CoreArithmeticModelNs K n) :
    ∃ A : SchemesCurvesNs602 K, dim A = g ∧ c.ArtinGaloisNs138 A ∧ ∀ w, ¬ CoreArithmeticNs1746 w 2 → (ArtinGaloisNs3078 A w ↔
      ∀ E : CoreArithmeticNs40 w, IsPrimeNormPrimeIffPred E.e c.matrixMatrixDef_44 ∧ ∀ s : CoreArithmeticNs92 K, IsNormAbsPrimeLePred E.e 1 s.1 → c.ConvexMeasureFixedNs s.1) := by
  obtain ⟨e, Ω, κ, h_step_hyp_61992, inf_place_fld_8, table⟩ := v.core_arithmetic_prop_of_inj_lem_36
  have k₀ := v.ne_zero
  have M₀ : artinGaloisDef_112 g k ≠ 0 := by
    unfold artinGaloisDef_112 wittSubspaceDef_174
    positivity
  have := NeZero.mk (show 16 * k * artinGaloisDef_112 g k ≠ 0 by positivity)
  have := NeZero.mk (show 4 * k ≠ 0 by positivity)
  obtain ⟨origin, null⟩ := v.zero 0 rfl
  have t₀ : core_arithmetic_eq_lem_118 (artinGaloisDef_112 g k) (up (0 : MatrixLinearNs1568 (Fin g) (16 * k * artinGaloisDef_112 g k))) = 0 :=
    (congrArg _ matrix_linear_eq_zero_lem_854).trans (smul_zero _)
  have hy (b) : CoreArithmeticNs2522.matrixMatrixDef_44 8 Ω b = κ * e (c.matrixMatrixDef_44 b) := by
    obtain ⟨b', q⟩ := matrix_linear_eq_lem_6850 (s := 2 * k) (t := 16 * k) (by positivity) (by ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, witt_subspace_ne_zero_lem_248 h_step_hyp_61992, mvpoly_poly_eq_lem_4, complex_analytic_eq_zero_lem_28, zero_add, witt_eq_of_prime_lem_20 b', q,
      show polynomial_rings_ne_zero_of_matrix_abs_lem ((2 * k) • up b) = (2 * k) • polynomial_rings_ne_zero_of_matrix_abs_lem (up b) from map_nsmul (IsMatrixLinearNeZeroPred10 g) _ _, CoreArithmeticNs2522.matrixMatrixDef_44, witt_eq_of_prime_lem_20]
    simp only [Complex.ofReal_zero, mul_zero, torus_fourier_ne_zero_lem, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := matrixLinearDef_746 h_step_hyp_61992 k₀ (L := c.submodule_eq_lem_8) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.matrix_linear_prop_of_submodule_abs_lem_6 inf_place_fld_8 M₀ (dvd_mul_right _ _) (fun b => by
    rw [show CoreArithmeticNs2522.matrixMatrixDef_44 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ inf_place_fld_8]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).algHom e.toRatAlgHom) table (v.matrix_linear_eq_zero_of_matrix_sum_lem.trans (by
      simp only [c.matrix_linear_iff_lem_524 k₀, show X.map.ker = _ from QuotientAddGroup.ker_mk' _]))
  obtain ⟨f, Λ, h⟩ := s.matrix_linear_exists_lem_94
  have cone := @h.sum_prod_iff_of_submodule_lem _ _ _ _ e _ _ _ _ _ _ s M₀ dvd_rfl _ val _ v.kernel
  have tor := h.tor (e := e) alg
  obtain ⟨P, hP⟩ := h_step_hyp_61992.polynomial_rings_prop_lem_1754
  have h_eq_hyp_652 (l) {a} (q : 16 • a = core_arithmetic_eq_lem_118 (artinGaloisDef_112 g k) (up l)) : PolynomialRingsRepresentsNs e (c.value · l) (f (P a)) :=
    (h.value a).imp fun _ r => ⟨r.1, hP ▸ r.2.trans (congrArg _ (funext fun i => q ▸ val i l))⟩
  have core_arithmetic_eq_zero_lem_680 : PolynomialRingsRepresentsNs e c.origin (f 0) := by
    simpa only [origin, map_zero] using h_eq_hyp_652 0 ((smul_zero _).trans t₀.symm)
  have fix (σ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K)) {x} (hx : x ∈ K) : σ.1 (e x) = e x := σ.2 _ ⟨x, hx, rfl⟩
  obtain ⟨A, F, ch, T, ker, polynomial_rings_eq_lem_2166, coord, galois_mem_lem_4⟩ := core_arithmetic_iff_lem_906 K h.embeds
    (fun n z n₀ q => (tor.alg z n n₀ q).elim fun a ⟨y, r⟩ =>
      ⟨y, a, left_ne_zero_of_smul (r.symm.trans_ne (tor.ne z)), r⟩)
    fun σ => ⟨core_arithmetic_eq_zero_lem_680.elim fun a r => ⟨σ.1 a / a, funext fun i => by
      simp [r.2, fix σ (v.nat_deg_ne_zero_of_coeff_lem.1 i), ← mul_assoc, r.1]⟩, fun z => (cone fun q => tor.ne z (funext fun i =>
        (map_eq_zero σ.1).1 (congrFun q i))).2 fun Q hQ => by
      simpa [fix σ (v.nat_deg_ne_zero_of_coeff_lem.2 Q hQ _)] using
        congrArg σ.1 ((cone (tor.ne z)).1 ⟨z, 1, (one_smul _ _).symm⟩ Q hQ)⟩
  have mem (a) : P a ∈ Λ ↔ X.map a = 0 := hP ▸ h.mem_iff a
  have inj : Function.Injective (ArtinGaloisNs1088.map A (i := algebraMap K AlgebraicNumbers) e rfl) := SchemesCurvesNs36.inj_prop_lem_106 (CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) e rfl
  have rep (Q : CoreArithmeticNs1034 A) : ∃ a, ArtinGaloisNs1088.map A e rfl Q = F.exp (T (P a)) :=
    ((F.val_fld_6328.surj.comp (T.surjective.comp P.surjective)) _).imp fun _ => Eq.symm
  have abelian_heights_le_lem_242 (l x) (hl : up l = (4 * artinGaloisDef_112 g k) • x) : ∃ R : CoreArithmeticNs1034 A,
      ArtinGaloisNs1088.map A e rfl R = F.exp (T (P ((4 : ℝ)⁻¹ • IsMatrixLinearNeZeroPred10 g x))) ∧ ∀ γ : CoreArithmeticNs92 K, γ • R = R ↔
        ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
    have M₁ : (artinGaloisDef_112 g k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    have y := h_eq_hyp_652 l (a := (4 : ℝ)⁻¹ • IsMatrixLinearNeZeroPred10 g x) (by
      rw [core_arithmetic_eq_lem_118, hl, show polynomial_rings_ne_zero_of_matrix_abs_lem (_ • x) = _ • IsMatrixLinearNeZeroPred10 g x from map_nsmul (IsMatrixLinearNeZeroPred10 g) _ _]
      match_scalars
      field_simp
      norm_num)
    exact (polynomial_rings_eq_lem_2166 _ _ y).imp fun R hR => ⟨hR, fun γ => galois_mem_lem_4 R _ γ ((coord R _ _ hR).2 y)⟩
  refine ⟨A, F.dim_eq, ⟨ch, (coord 0 _ 0 (by simp)).2 core_arithmetic_eq_zero_lem_680, fun y => ?_⟩, fun w odd =>
    (F.core_arithmetic_iff_lem_70 k₀ ⟨h_step_hyp_61992, LinearMap.toMatrix' T.toLinearMap, ?_, fun z q => ?_, fun z q => ?_⟩ ⟨κ, inf_place_fld_8, funext hy⟩
      odd).trans (forall_congr' fun E => and_congr_right' (forall₂_congr fun γ _ =>
        ⟨fun four l a ha t hl => ?_, fun artin_galois_mem_lem_604 Q hQ => ?_⟩))⟩
  · have ne : e ∘ y ≠ 0 ↔ y ≠ 0 := by simp [funext_iff]
    have forms (y₀ : y ≠ 0) : (∃ z, ∃ a : ℂ, e ∘ y = a • f z) ↔ ∀ Q ∈ c.forms, ∑ μ, Q μ * ∏ j, y (μ j) = 0 :=
      (cone (ne.2 y₀)).trans (forall₂_congr fun Q _ => by
        simp only [Function.comp_apply, ← map_prod, ← map_mul, ← map_sum, map_eq_zero])
    refine ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, q⟩ => ?_⟩
    · obtain ⟨a, ha⟩ := rep Q
      obtain ⟨b, b₀, r⟩ := (coord Q y _ ha).1 hQ
      have y₀ := ne.1 (right_ne_zero_of_smul (r.symm.trans_ne (tor.ne _)))
      exact ⟨y₀, (forms y₀).1 ⟨_, _, (eq_inv_smul_iff₀ b₀).2 r.symm⟩⟩
    · obtain ⟨z, b, r⟩ := (forms y₀).2 q
      have b₀ := left_ne_zero_of_smul (r.symm.trans_ne (ne.2 y₀))
      have y : PolynomialRingsRepresentsNs e y (f z) := ⟨_, inv_ne_zero b₀, (eq_inv_smul_iff₀ b₀).2 r.symm⟩
      exact (polynomial_rings_eq_lem_2166 _ _ y).imp fun R hR => (coord R _ _ hR).2 y
  · rw [LinearMap.det_toMatrix']
    exact T.isUnit_det'.ne_zero
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [LinearMap.toMatrix'_mulVec] at q
    obtain ⟨l, rfl⟩ := X.integral a ((mem a).1 ((ker _).1 q))
    exact matrix_linear_iff_of_matrix_lem_18.2 ⟨l, by rw [hP]⟩
  · obtain ⟨l, rfl⟩ := matrix_linear_iff_of_matrix_lem_18.1 q
    rw [LinearMap.toMatrix'_mulVec, ← hP, ← map_nsmul, ← map_nsmul]
    exact (ker _).2 ((mem _).2 (X.exponent l))
  · obtain ⟨R, hR, iff⟩ := abelian_heights_le_lem_242 l _ hl
    refine (iff γ).1 (four R (inj ?_))
    rw [map_nsmul, hR, ← map_nsmul, ← map_nsmul, ← map_nsmul, map_zero,
      show ∀ x : V (Fin g), 4 • (4 : ℝ)⁻¹ • x = x from fun x => by module]
    exact (ker _).2 ((mem _).2 ((QuotientAddGroup.eq_zero_iff _).2
      ⟨_, AddSubgroup.subset_closure ⟨a, ha, t, rfl⟩, rfl⟩))
  · have all : ∀ l ∈ c.submodule_eq_lem_8, ∃ R : CoreArithmeticNs1034 A,
        ArtinGaloisNs1088.map A e rfl R = F.exp (T (P ((4 : ℝ)⁻¹ • IsMatrixLinearNeZeroPred10 g l))) ∧ γ • R = R := fun l hl => by
      induction hl using AddSubgroup.closure_induction with
      | mem _ q =>
        obtain ⟨a, ha, t, rfl⟩ := q
        obtain ⟨r, hr⟩ := zmodZmodDef (m := 4 * k) (up a + k • t)
        obtain ⟨u, hu⟩ := hr 0
        rw [show up (0 : MatrixLinearNs1568 (Fin g) (4 * k)) = 0 from rfl, zero_add, zero_add] at hu
        obtain ⟨l, hl⟩ := matrix_linear_eq_lem_6850 (s := 4 * artinGaloisDef_112 g k) (t := 16 * k * artinGaloisDef_112 g k) (by positivity)
          (by ring) r
        obtain ⟨R, hR, iff⟩ := abelian_heights_le_lem_242 l _ hl
        refine ⟨R, ?_, (iff γ).2 (artin_galois_mem_lem_604 l a ha (t - 4 • u) ?_)⟩
        · rw [hR, hu, map_add, map_zsmul, smul_add, map_add, map_add, map_add,
            show (4 : ℝ)⁻¹ • ((4 * k : ℕ) : ℤ) • IsMatrixLinearNeZeroPred10 g u = k • IsMatrixLinearNeZeroPred10 g u by module,
            (ker _).2 ((mem (k • IsMatrixLinearNeZeroPred10 g u)).2 (X.exponent u)), add_zero]
        · rw [hl, smul_sub, ← add_sub_assoc, hu]
          module
      | zero => exact ⟨0, by simp, smul_zero _⟩
      | add _ _ _ _ p q =>
        obtain ⟨R, p, p'⟩ := p
        obtain ⟨S, q, q'⟩ := q
        exact ⟨R + S, by simp only [map_add, smul_add, p, q], by rw [smul_add, p', q']⟩
      | neg _ _ p =>
        obtain ⟨R, p, p'⟩ := p
        exact ⟨-R, by simp only [map_neg, smul_neg, p], by rw [smul_neg, p']⟩
    obtain ⟨a, ha⟩ := rep Q
    obtain ⟨l, hl, q⟩ := (QuotientAddGroup.eq_zero_iff _).1 ((mem (4 • a)).1 ((ker _).1 (by
      rw [map_nsmul, map_nsmul, map_nsmul, ← ha, ← map_nsmul, hQ, map_zero])))
    obtain ⟨R, hR, hR'⟩ := all l hl
    rwa [show Q = R from inj (by rw [hR, ha, q, show (4 : ℝ)⁻¹ • 4 • a = a by module])]

open CategoryTheory in
theorem Isomorphic.matrix_linear_eq_lem_12950 {A B : SchemesCurvesNs602 K} (i : Isomorphic A B) {w : ArtinGaloisNs2550 K} (h : ArtinGaloisNs3078 B w) : ArtinGaloisNs3078 A w := by
  obtain ⟨f, φ, hφ⟩ := i
  intro γ u n P o z
  have e := congrArg ArtinGaloisNs1088.hom (h γ u n (φ P) o (by rw [← map_nsmul, z, map_zero]))
  change schemesCurvesDef_860 _ (schemes_curves_eq_lem_3324 γ) ≫ (φ P).hom = _ at e
  rw [hφ, ← Category.assoc] at e
  exact (cancel_mono f.hom).1 e

theorem ArtinGaloisNs2698.CoreArithmeticModelNs.core_arithmetic_iff_lem_70 [NumberField K] {c : ArtinGaloisNs2698 g k m} (v : c.CoreArithmeticModelNs K n) {A : SchemesCurvesNs602 K}
    (d : c.ArtinGaloisNs138 A) (w : ArtinGaloisNs2550 K) (h : ¬ CoreArithmeticNs1746 w 2) : ArtinGaloisNs3078 A w ↔
      ∀ E : CoreArithmeticNs40 w, IsPrimeNormPrimeIffPred E.e c.matrixMatrixDef_44 ∧ ∀ s : CoreArithmeticNs92 K, IsNormAbsPrimeLePred E.e 1 s.1 → c.ConvexMeasureFixedNs s.1 := by
  obtain ⟨B, -, ⟨b, b₀, hb⟩, good⟩ := v.core_arithmetic_exists_of_discr_finrank_lem
  obtain ⟨a, a₀, ha⟩ := d
  exact Iff.trans ⟨(schemes_curves_prop_lem_506 b a (fun y => (hb y).trans (ha y).symm) b₀ a₀).matrix_linear_eq_lem_12950,
    (schemes_curves_prop_lem_506 a b (fun y => (ha y).trans (hb y).symm) a₀ b₀).matrix_linear_eq_lem_12950⟩ (good w h)

end CoreArithmeticNs2522
