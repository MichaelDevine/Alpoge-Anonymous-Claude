import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearNe
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticIff

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 Matrix SchemesCurvesGaloisNs4

variable {g k m n : ℕ} {K : AlgClosureLoc10}

theorem matrix_linear_iff_of_matrix_lem_18 {Ω : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ} :
    z ∈ matrixMatrixDef_12 Ω ↔ ∃ l, convex_measure_exists_lem_240 Ω (polynomial_rings_ne_zero_of_matrix_abs_lem l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i => (v i : ℂ)) =
      convex_measure_exists_lem_240 Ω (polynomial_rings_ne_zero_of_matrix_abs_lem (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [convex_measure_exists_lem_240, polynomial_rings_ne_zero_of_matrix_abs_lem, artinGaloisDef_132, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, core_arithmetic_eq_lem_15176⟩ => ⟨_, (e v).symm.trans core_arithmetic_eq_lem_15176⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

theorem matrix_linear_eq_lem_6850 {r s t : ℕ} (s₀ : s ≠ 0) (h : s * r = t) (b : MatrixLinearNs1568 (Fin g) r) :
    ∃ b' : MatrixLinearNs1568 (Fin g) t, up b' = s • up b := by
  let f (x : Fin r) : Fin t := ⟨s * x, h ▸ Nat.mul_lt_mul_of_pos_left x.2 s₀.bot_lt⟩
  exact ⟨(f ∘ b.1, f ∘ b.2), by ext <;> simp [up, f]⟩

namespace ArtinGaloisNs2698
variable (c : ArtinGaloisNs2698 g k m)

def submodule_eq_lem_8 : AddSubgroup ((Fin g → ℤ) × (Fin g → ℤ)) := .closure {x | ∃ a ∈ c.classes, ∃ t, x = up a + k • t}

theorem matrix_linear_iff_lem_524 (k₀ : k ≠ 0) (b : MatrixLinearNs1568 (Fin g) (16 * k)) :
    c.IsArtinGaloisMemPred54 b ↔ TorusFourierNs6 (c.submodule_eq_lem_8.map (IsMatrixLinearNeZeroPred10 g)) ((16 : ℝ) • IsConvexMeasureExistsPred2 b) := by
  have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have e (l) : (∃ z : ℤ, sym ((16 : ℝ) • IsConvexMeasureExistsPred2 b) (IsMatrixLinearNeZeroPred10 g l) = z) ↔ (k : ℤ) ∣ (up b).1 ⬝ᵥ l.2 - (up b).2 ⬝ᵥ l.1 := by
    rw [witt_eq_of_prime_lem_20, smul_smul, matrix_linear_eq_lem_5380, show IsMatrixLinearNeZeroPred10 g l = polynomial_rings_ne_zero_of_matrix_abs_lem l from rfl, matrix_linear_eq_lem_4696,
      show (16 : ℝ) * ((16 * k : ℕ) : ℝ)⁻¹ = (k : ℝ)⁻¹ by push_cast; field_simp]
    exact exists_congr fun z => by rw [inv_mul_eq_iff_eq_mul₀ k₁]; norm_cast
  refine ⟨?_, fun h a ha => (e _).1 (h _ ⟨_, AddSubgroup.subset_closure ⟨a, ha, 0, by simp⟩, rfl⟩)⟩
  rintro h _ ⟨l, hl, rfl⟩
  rw [e]
  induction hl using AddSubgroup.closure_induction with
  | mem _ q =>
    obtain ⟨a, ha, t, rfl⟩ := q
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, dotProduct_add, dotProduct_smul]
    rw [add_sub_add_comm, ← smul_sub, nsmul_eq_mul]
    exact (h a ha).add (dvd_mul_right _ _)
  | zero => simp
  | add _ _ _ _ p q => simpa only [Prod.fst_add, Prod.snd_add, dotProduct_add, add_sub_add_comm] using p.add q
  | neg _ _ p => simpa only [Prod.fst_neg, Prod.snd_neg, dotProduct_neg, neg_sub_neg, dvd_sub_comm] using p

end ArtinGaloisNs2698

theorem matrix_linear_eq_lem_11752 (good : IsArtinGaloisIffPred42) : IsArtinGaloisExistsPred480 := by
  intro g k m c K _ n hn v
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
  have hy (b) : matrixMatrixDef_44 8 Ω b = κ * e (c.matrixMatrixDef_44 b) := by
    obtain ⟨b', q⟩ := matrix_linear_eq_lem_6850 (s := 2 * k) (t := 16 * k) (by positivity) (by ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, witt_subspace_ne_zero_lem_248 h_step_hyp_61992, mvpoly_poly_eq_lem_4, complex_analytic_eq_zero_lem_28, zero_add, witt_eq_of_prime_lem_20 b', q,
      show polynomial_rings_ne_zero_of_matrix_abs_lem ((2 * k) • up b) = (2 * k) • polynomial_rings_ne_zero_of_matrix_abs_lem (up b) from map_nsmul (IsMatrixLinearNeZeroPred10 g) _ _, matrixMatrixDef_44, witt_eq_of_prime_lem_20]
    simp only [Complex.ofReal_zero, mul_zero, torus_fourier_ne_zero_lem, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := matrixLinearDef_746 h_step_hyp_61992 k₀ (L := c.submodule_eq_lem_8) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.matrix_linear_prop_of_submodule_abs_lem_6 inf_place_fld_8 M₀ (dvd_mul_right _ _) (fun b => by
    rw [show matrixMatrixDef_44 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ inf_place_fld_8]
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
  refine ⟨A, (good K A e g F Ω k n c.matrixMatrixDef_44 hn k₀ ⟨h_step_hyp_61992, LinearMap.toMatrix' T.toLinearMap, ?_, fun z q => ?_,
    fun z q => ?_⟩ ⟨κ, inf_place_fld_8, funext hy⟩).2 ⟨v.core_arithmetic_eq_of_log_prime_lem, fun w E γ Q hp hγ hQ => ?_⟩, ch,
    (coord 0 _ 0 (by simp)).2 core_arithmetic_eq_zero_lem_680, fun y => ?_⟩
  · rw [LinearMap.det_toMatrix']
    exact T.isUnit_det'.ne_zero
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [LinearMap.toMatrix'_mulVec] at q
    obtain ⟨l, rfl⟩ := X.integral a ((mem a).1 ((ker _).1 q))
    exact matrix_linear_iff_of_matrix_lem_18.2 ⟨l, by rw [hP]⟩
  · obtain ⟨l, rfl⟩ := matrix_linear_iff_of_matrix_lem_18.1 q
    rw [LinearMap.toMatrix'_mulVec, ← hP, ← map_nsmul, ← map_nsmul]
    exact (ker _).2 ((mem _).2 (X.exponent l))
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
        have M₁ : (artinGaloisDef_112 g k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
        have y := h_eq_hyp_652 l (a := (4 : ℝ)⁻¹ • IsMatrixLinearNeZeroPred10 g (up r)) (by
          rw [core_arithmetic_eq_lem_118, hl, show polynomial_rings_ne_zero_of_matrix_abs_lem (_ • up r) = _ • IsMatrixLinearNeZeroPred10 g (up r) from map_nsmul (IsMatrixLinearNeZeroPred10 g) _ _]
          match_scalars
          field_simp
          norm_num)
        obtain ⟨R, hR⟩ := polynomial_rings_eq_lem_2166 _ _ y
        refine ⟨R, ?_, (galois_mem_lem_4 R _ γ ((coord R _ _ hR).2 y)).2 fun i j => v.discr_log_prime_le_lem l a ha (t - 4 • u) ?_ i j
          E.p E.e γ.1 hp hγ⟩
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

end CoreArithmeticNs2522
