import Proofs.MatrixLinear.CoreArithmeticNs2522ModelMatrixLinearExists

section

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.LinearRecurrenceNatNs ExplicitBounds.PolynomialRingsNs24
namespace CoreArithmeticNs2522

open NumberField IntermediateField

section
variable {K : schemesCurvesDef_174} [NumberField K] {g k m n : ℕ} {c : ArtinGaloisNs2698 g k m} {β : ℕ → ℕ}

omit [NumberField K] in
theorem norm_iff_lem_38 {A : SchemesCurvesStruct128 K} (x : 𝓞 K) :
    (∀ (w : primeSpectrumDef_50 K) (E : IsWittSubspaceExistsPred246 w), ‖E.e (x : K)‖ = 1 → IsSchemesCurvesPropPred20 A w) ↔
    (∀ (w : primeSpectrumDef_50 K) (E : IsWittSubspaceExistsPred246 w), ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1 →
      IsSchemesCurvesPropPred20 A w) ∧
      ∀ (w : primeSpectrumDef_50 K) (E : IsWittSubspaceExistsPred246 w), ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1 →
        IsSchemesCurvesPropPred20 A w := by
  simp only [ideal_norm_iff_lem]
  refine ⟨fun h => ⟨fun w E o => h w E (mt (w.asIdeal.mul_mem_left 2) o),
    fun w E o => h w E (mt (w.asIdeal.mul_mem_left 3) o)⟩, fun h w E o => ?_⟩
  by_cases p : 2 * x ∈ w.asIdeal
  · exact h.2 w E fun q => o (by
      simpa only [show 3 * x - 2 * x = x by ring] using w.asIdeal.sub_mem q p)
  · exact h.1 w E p

end

end CoreArithmeticNs2522

end

section

open ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix NumberField

variable {g k m n : ℕ} {K : schemesCurvesDef_174}

private theorem inj_prop_lem_240 :
    Function.Injective (coreArithmeticDef_2590 : CoreArithmeticStruct10 (Fin g) m → _) :=
  fun _ _ e =>
  Prod.ext (funext fun i => Fin.ext (Int.natCast_inj.1 (congrFun (congrArg Prod.fst e) i)))
    (funext fun i => Fin.ext (Int.natCast_inj.1 (congrFun (congrArg Prod.snd e) i)))

private theorem artin_galois_eq_lem_7460 {r s t : ℕ} (s₀ : s ≠ 0) (h : s * r = t)
    {a : CoreArithmeticStruct10 (Fin g) t}
    {x} (e : coreArithmeticDef_2590 a = s • x) :
    ∃ b : CoreArithmeticStruct10 (Fin g) r, coreArithmeticDef_2590 b = x := by
  subst h
  have one (u : Fin (s * r)) (z : ℤ) (e : ((u : ℕ) : ℤ) = s • z) :
    ∃ v : Fin r, ((v : ℕ) : ℤ) = z := by
    have p : (0 : ℤ) < s := Nat.cast_pos.2 s₀.bot_lt
    have q : ((u : ℕ) : ℤ) < s * r := by exact_mod_cast u.2
    rw [nsmul_eq_mul] at e
    lift z to ℕ using nonneg_of_mul_nonneg_right (e ▸ Nat.cast_nonneg _) p
    exact ⟨⟨z, Int.ofNat_lt.1 (lt_of_mul_lt_mul_left (e ▸ q) p.le)⟩, rfl⟩
  choose u hu using fun i => one _ _ (congrFun (congrArg Prod.fst e) i)
  choose v core_arithmetic_eq_lem_15176 using fun i => one _ _ (congrFun (congrArg Prod.snd e) i)
  exact ⟨(u, v), Prod.ext (funext hu) (funext core_arithmetic_eq_lem_15176)⟩

theorem ArtinGaloisNs2698.CoreArithmeticModelNs.zmod_eq_of_lin_indep_lem_2 [NumberField K] {c : ArtinGaloisNs2698 g k m} (v : c.CoreArithmeticModelNs K n) :
    ∃ (A : SchemesCurvesStruct128 K) (e : ArtinGaloisStruct462 →+* ℂ) (F : SchemesCurvesNs684 A e g) (Ω : _) (κ : ℂ),
      c.ArtinGaloisNs138 A ∧
      CombinatoricsGraphNs90 F.exp.ker Ω k ∧ κ ≠ 0 ∧ (∀ l, coreArithmeticDef_2590 l = 0 → ∀ b,
        matrixDef_518 Ω (matrixDef_680 b) = κ * e (c.table l b)) ∧
      ∀ r s : ℕ, r ≠ 0 → s * r = 16 * artinGaloisDef_112 g k → ∀ γ : primeDef_36 K,
        (∀ P : SchemesCurvesStruct194 A, r • P = 0 → γ • P = P) ↔
        ∀ l, ∀ a ∈ c.classes, ∀ t, coreArithmeticDef_2590 l = s • (coreArithmeticDef_2590 a + k • t) →
          ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
  obtain ⟨e, Ω, κ, h_step_hyp_61992, inf_place_fld_8, table⟩ := v.core_arithmetic_prop_of_inj_lem_36
  have k₀ := v.ne_zero
  have M₀ : artinGaloisDef_112 g k ≠ 0 := by
    unfold artinGaloisDef_112 wittSubspaceDef_174
    positivity
  have := NeZero.mk (show 16 * k * artinGaloisDef_112 g k ≠ 0 by positivity)
  obtain ⟨origin, null⟩ := v.zero 0 rfl
  have t₀ : core_arithmetic_eq_lem_118 (artinGaloisDef_112 g k)
    (coreArithmeticDef_2590 (0 : CoreArithmeticStruct10 (Fin g) (16 * k * artinGaloisDef_112 g k))) = 0 :=
    (congrArg _ core_arithmetic_eq_zero_lem_726).trans (smul_zero _)
  have hy (b) : CoreArithmeticNs2522.matrixMatrixDef_44 8 Ω b = κ * e (c.matrixMatrixDef_44 b) := by
    obtain ⟨b', q⟩ := abelian_heights_eq_lem_2820 (s := 2 * k) (t := 16 * k) (by positivity) (by
      ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, witt_subspace_eq_lem_3402 h_step_hyp_61992, complex_analytic_prop_lem_48, complex_analytic_eq_zero_lem_40,
      zero_add, core_arithmetic_eq_lem_22874 b', q,
      show wittSubspaceDef_170 ((2 * k) • coreArithmeticDef_2590 b) = (2 * k) • wittSubspaceDef_170
        (coreArithmeticDef_2590 b) from map_nsmul (IsMatrixLinearNeZeroPred10 g) _ _, CoreArithmeticNs2522.matrixMatrixDef_44,
        core_arithmetic_eq_lem_22874]
    simp only [Complex.ofReal_zero, mul_zero, matrix_linear_ne_zero_lem_794, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  have h_eq_hyp_6336 (b) : matrixDef_518 Ω (matrixDef_680 b) = κ * e (c.table 0 b) := by
    rw [← table, t₀, witt_subspace_eq_lem_3402 h_step_hyp_61992, complex_analytic_prop_lem_48, complex_analytic_eq_zero_lem_40, zero_add]
    simp only [Complex.ofReal_zero, mul_zero, matrix_linear_ne_zero_lem_794, one_mul]
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := matrixLinearDef_746 h_step_hyp_61992 k₀ (L := c.submodule_eq_lem_8) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by
    rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.matrix_linear_prop_of_submodule_abs_lem_6 inf_place_fld_8 M₀ (dvd_mul_right _ _) (fun b => by
    rw [show CoreArithmeticNs2522.matrixMatrixDef_44 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ inf_place_fld_8]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).algHom e.toRatAlgHom) table
      (v.matrix_linear_eq_zero_of_matrix_sum_lem.trans (by
      simp only [c.matrix_linear_iff_lem_524 k₀, show X.map.ker = _ from QuotientAddGroup.ker_mk' _]))
  obtain ⟨f, Λ, h⟩ := s.matrix_linear_exists_lem_94
  have cone := @h.sum_prod_iff_of_submodule_lem _ _ _ _ e _ _ _ _ _ _ s M₀ dvd_rfl _ val _ v.kernel
  have tor := h.tor (e := e) alg
  obtain ⟨P, hP⟩ := h_step_hyp_61992.complex_analytic_eq_lem_676
  have h_eq_hyp_652 (l) {a} (q : 16 • a = core_arithmetic_eq_lem_118 (artinGaloisDef_112 g k) (coreArithmeticDef_2590 l)) :
    PolynomialRingsRepresentsNs e (c.value · l) (f (P a)) :=
    (h.value a).imp fun _ r => ⟨r.1, hP ▸ r.2.trans (congrArg _ (funext fun i => q ▸ val i l))⟩
  have core_arithmetic_eq_zero_lem_680 : PolynomialRingsRepresentsNs e c.origin (f 0) := by
    simpa only [origin, map_zero] using h_eq_hyp_652 0 ((smul_zero _).trans t₀.symm)
  have fix (σ : schemesCurvesDef_498 (e '' K)) {x} (hx : x ∈ K) : σ.1 (e x) = e x := σ.2 _ ⟨x, hx, rfl⟩
  obtain ⟨A, F, ch, T, ker, polynomial_rings_eq_lem_2166, coord, galois_mem_lem_4⟩ := core_arithmetic_iff_lem_906 K h.embeds
    (fun n z n₀ q => (tor.alg z n n₀ q).elim fun a ⟨y, r⟩ =>
      ⟨y, a, left_ne_zero_of_smul (r.symm.trans_ne (tor.ne z)), r⟩)
    fun σ => ⟨core_arithmetic_eq_zero_lem_680.elim fun a r => ⟨σ.1 a / a, funext fun i => by
      simp [r.2, fix σ (v.nat_deg_ne_zero_of_coeff_lem.1 i), ← mul_assoc, r.1]⟩, fun z =>
        (cone fun q => tor.ne z (funext fun i =>
        (map_eq_zero σ.1).1 (congrFun q i))).2 fun Q hQ => by
      simpa [fix σ (v.nat_deg_ne_zero_of_coeff_lem.2 Q hQ _)] using
        congrArg σ.1 ((cone (tor.ne z)).1 ⟨z, 1, (one_smul _ _).symm⟩ Q hQ)⟩
  have mem (a) : P a ∈ Λ ↔ X.map a = 0 := hP ▸ h.mem_iff a
  have inj : Function.Injective (SchemesCurvesGaloisNs2.schemesCurvesDef_528 A (i := algebraMap K ArtinGaloisStruct462) e rfl) :=
    inj_prop_lem_244 (AbelianHeightsNs338.matrixDef_248 A) e rfl
  have rep (Q : SchemesCurvesStruct194 A) : ∃ a, SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl Q = F.exp (T (P a)) :=
    ((F.val_fld_6328.surj.comp (T.surjective.comp P.surjective)) _).imp fun _ => Eq.symm
  have abelian_heights_le_lem_242 {r s : ℕ} (r₀ : r ≠ 0) (sr : s * r = 16 * artinGaloisDef_112 g k) (l x)
    (hl : coreArithmeticDef_2590 l = s • x) : ∃ R : SchemesCurvesStruct194 A,
      SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl R = F.exp (T (P ((r : ℝ)⁻¹ • IsMatrixLinearNeZeroPred10 g x))) ∧
        ∀ γ : primeDef_36 K, γ • R = R ↔
        ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
    have M₁ : (artinGaloisDef_112 g k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
    have y := h_eq_hyp_652 l (a := (r : ℝ)⁻¹ • IsMatrixLinearNeZeroPred10 g x) (by
      rw [core_arithmetic_eq_lem_118, hl, show wittSubspaceDef_170 (_ • x) = _ • IsMatrixLinearNeZeroPred10 g x from map_nsmul (IsMatrixLinearNeZeroPred10 g) _ _]
      match_scalars
      field_simp
      exact_mod_cast sr.symm.trans (mul_comm s r))
    exact (polynomial_rings_eq_lem_2166 _ _ y).imp fun R hR => ⟨hR, fun γ => galois_mem_lem_4 R _ γ ((coord R _ _ hR).2 y)⟩
  have cancel {r : ℕ} (r₀ : r ≠ 0) (x : MatrixStruct42 (Fin g)) :
    r • (r : ℝ)⁻¹ • x = x ∧ (r : ℝ)⁻¹ • r • x = x := by
    simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0),
      inv_smul_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0), and_self]
  refine ⟨A, e, F, Ω, κ, ⟨ch, (coord 0 _ 0 (by simp)).2 core_arithmetic_eq_zero_lem_680, fun y => ?_⟩,
    ⟨h_step_hyp_61992, LinearMap.toMatrix' T.toLinearMap, ?_, fun z q => ?_, fun z q => ?_⟩, inf_place_fld_8,
    fun l hl => inj_prop_lem_240 (hl.trans rfl : coreArithmeticDef_2590 l = coreArithmeticDef_2590 0) ▸ h_eq_hyp_6336,
    fun r s r₀ sr γ => ⟨fun four l a ha t hl => ?_, fun artin_galois_mem_lem_604 Q hQ => ?_⟩⟩
  · have ne : e ∘ y ≠ 0 ↔ y ≠ 0 := by simp [funext_iff]
    have forms (y₀ : y ≠ 0) : (∃ z, ∃ a : ℂ, e ∘ y = a • f z) ↔ ∀ Q ∈ c.forms, ∑ μ, Q μ * ∏ j,
      y (μ j) = 0 :=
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
    exact abelian_heights_iff_of_matrix_lem.2 ⟨l, by rw [hP]⟩
  · obtain ⟨l, rfl⟩ := abelian_heights_iff_of_matrix_lem.1 q
    rw [LinearMap.toMatrix'_mulVec, ← hP, ← map_nsmul, ← map_nsmul]
    exact (ker _).2 ((mem _).2 (X.exponent l))
  · obtain ⟨R, hR, iff⟩ := abelian_heights_le_lem_242 r₀ sr l _ hl
    refine (iff γ).1 (four R (inj ?_))
    rw [map_nsmul, hR, ← map_nsmul, ← map_nsmul, ← map_nsmul, map_zero, (cancel r₀ _).1]
    exact (ker _).2 ((mem _).2 ((QuotientAddGroup.eq_zero_iff _).2
      ⟨_, AddSubgroup.subset_closure ⟨a, ha, t, rfl⟩, rfl⟩))
  · have := NeZero.mk (mul_ne_zero r₀ k₀)
    have all : ∀ l ∈ c.submodule_eq_lem_8, ∃ R : SchemesCurvesStruct194 A,
        SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl R = F.exp (T (P ((r : ℝ)⁻¹ • IsMatrixLinearNeZeroPred10 g l))) ∧ γ • R = R :=
          fun l hl => by
      induction hl using AddSubgroup.closure_induction with
      | mem _ q =>
        obtain ⟨a, ha, t, rfl⟩ := q
        obtain ⟨x, hr⟩ :=
          core_arithmetic_exists_lem_252 (m := r * k) (coreArithmeticDef_2590 a + k • t)
        obtain ⟨u, hu⟩ := hr 0
        rw [show coreArithmeticDef_2590 (0 : CoreArithmeticStruct10 (Fin g) (r * k)) = 0 from rfl, zero_add,
          zero_add] at hu
        obtain ⟨l, hl⟩ := abelian_heights_eq_lem_2820 (s := s) (t := 16 * k * artinGaloisDef_112 g k)
          (left_ne_zero_of_mul (sr.trans_ne (by positivity))) (by rw [← mul_assoc, sr]; ring) x
        obtain ⟨R, hR, iff⟩ := abelian_heights_le_lem_242 r₀ sr l _ hl
        refine ⟨R, ?_, (iff γ).2 (artin_galois_mem_lem_604 l a ha (t - r • u) ?_)⟩
        · rw [hR, hu, map_add, map_zsmul, smul_add, map_add, map_add, map_add,
            natCast_zsmul, mul_smul, (cancel r₀ _).2,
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
    obtain ⟨l, hl, q⟩ := (QuotientAddGroup.eq_zero_iff _).1 ((mem (r • a)).1 ((ker _).1 (by
      rw [map_nsmul, map_nsmul, map_nsmul, ← ha, ← map_nsmul, hQ, map_zero])))
    obtain ⟨R, hR, hR'⟩ := all l hl
    rwa [show Q = R from inj (by rw [hR, ha, q, (cancel r₀ _).2])]

theorem ArtinGaloisNs2698.CoreArithmeticModelNs.norm_iff_lem_74 {K : schemesCurvesDef_174} [NumberField K] {g k m n : ℕ}
    {c : ArtinGaloisNs2698 g k m} (v : c.CoreArithmeticModelNs K n)
    (nine : 9 ∣ k) (nat_deg_ne_zero_of_coeff_lem : ∀ B : SchemesCurvesStruct128 K, schemesCurvesDef_674 B = g → c.ArtinGaloisNs138 B →
      IsArtinGaloisExistsPred398 B) {A : SchemesCurvesStruct128 K} (d : c.ArtinGaloisNs138 A)
    (x : 𝓞 K) : c.AbsStruct46 K ((3 * x : 𝓞 K) : K) ↔
      ∀ (w : primeSpectrumDef_50 K) (E : IsWittSubspaceExistsPred246 w), ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1 →
        IsSchemesCurvesPropPred20 A w := by
  obtain ⟨B, e, F, Ω, κ, d', cover, inf_place_fld_8, table, artin_galois_mem_lem_604⟩ := v.zmod_eq_of_lin_indep_lem_2
  have k₀ := v.ne_zero
  obtain ⟨k, rfl⟩ := nine
  have s₀ : 16 * k ≠ 0 := by omega
  have h_eq_hyp_4348 : 16 * (9 * k) / 9 = 16 * k := by omega
  have e₃ : 16 * (9 * k) / 3 = 3 * (16 * k) := by omega
  have : NeZero (16 * (9 * k) * artinGaloisDef_112 g (9 * k)) := ⟨by simp [artinGaloisDef_112, wittSubspaceDef_174, k₀]⟩
  choose u hu using abelian_heights_eq_lem_2820 (g := g) (r := 9) (t := 16 * (9 * k)) s₀ (by ring)
  have rep : PolynomialRingsRepresentsNs e (fun b => c.table 0 (u b)) (CoreArithmeticNs2522.matrixMatrixDef_44 9 Ω) :=
    ⟨κ, inf_place_fld_8, funext fun b => by
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    refine .trans (congrArg (matrixDef_518 Ω) ?_) (table 0 rfl (u b))
    rw [core_arithmetic_eq_lem_22874 (u b), hu,
      show wittSubspaceDef_170 ((16 * k) • coreArithmeticDef_2590 b) = (16 * k) • wittSubspaceDef_170
      (coreArithmeticDef_2590 b) from map_nsmul (IsMatrixLinearNeZeroPred10 g) _ _, core_arithmetic_eq_lem_22874]
    push_cast
    match_scalars
    field_simp⟩
  have iso (w) : IsSchemesCurvesPropPred20 A w ↔ IsSchemesCurvesPropPred20 B w := by
    obtain ⟨a, a₀, ha⟩ := d
    obtain ⟨b, b₀, hb⟩ := d'
    exact ⟨(schemes_curves_prop_lem_506 b a (fun y => (hb y).trans (ha y).symm) b₀ a₀).matrix_linear_eq_lem_12950,
      (schemes_curves_prop_lem_506 a b (fun y => (ha y).trans (hb y).symm) a₀ b₀).matrix_linear_eq_lem_12950⟩
  have good {w : primeSpectrumDef_50 K} (E : IsWittSubspaceExistsPred246 w) (h : ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1) :=
    (iso w).trans
    (F.core_arithmetic_eq_zero_lem_538 k₀ cover rep (nat_deg_ne_zero_of_coeff_lem B F.dim_eq d') fun o =>
      (ideal_norm_iff_lem E _).1 h (w.asIdeal.mul_mem_right x (by simpa [IsIdealMemPred10] using o)))
  have three := artin_galois_mem_lem_604 3 (16 * artinGaloisDef_112 g (9 * k) / 3) three_ne_zero
    (Nat.div_mul_cancel ⟨16 * (16 * (3 * k) * wittSubspaceDef_174 g (16 * (9 * k))), by
      rw [artinGaloisDef_112]; ring⟩)
  have lift {a : CoreArithmeticStruct10 (Fin g) (16 * (9 * k))} {t} (h : coreArithmeticDef_2590 a = (16 * k) • t) :
    ∃ b, u b = a ∧ coreArithmeticDef_2590 b = t :=
    (artin_galois_eq_lem_7460 (r := 9) s₀ (by ring) h).imp fun b q => ⟨inj_prop_lem_240 (by
      rw [hu, q, h]), q⟩
  refine ⟨fun h w E o => (good E o).2 fun E' => ?_, fun h => ?_⟩
  · replace o := (ideal_norm_iff_lem E' _).2 ((ideal_norm_iff_lem E _).1 o)
    refine ⟨fun a b => ?_, fun s f => (three s).2 fun l a ha t q i j =>
      h.fixed l a ha t q i j E'.p E'.e s o f⟩
    obtain ⟨_, ⟨b', ⟨t, q⟩, rfl⟩, z⟩ :=
      h.core_arithmetic_eq_of_log_prime_lem 0 rfl (u a) (u b) ⟨_, h_eq_hyp_4348 ▸ hu a⟩ ⟨_, h_eq_hyp_4348 ▸ hu b⟩ E'.p E'.e o
    obtain ⟨b', rfl, q'⟩ :=
      lift (t := coreArithmeticDef_2590 b + 3 • t) (by
        rw [q, hu, e₃, smul_add, mul_comm 3, mul_smul (16 * k)])
    exact ⟨b', t, q', z⟩
  have key (p : ℕ) [Fact p.Prime] (ι : ArtinGaloisStruct462 →+* PadicAlgCl p) (o : ‖ι ((3 * x : 𝓞 K) : K)‖ = 1) :=
    let E : IsWittSubspaceExistsPred246 (Place.primeSpectrumIdealDef_10 (ι.comp (algebraMap K ArtinGaloisStruct462))) :=
      ⟨p, ι, fun _ => Iff.rfl⟩
    (good E o).1 (h _ E o) E
  refine ⟨?_, fun l a ha t q i j p _ ι s o f => (three s).1 ((key p ι o).2 s f) l a ha t q i j⟩
  rintro l hl a b ⟨s, hs⟩ ⟨t, ht⟩ p _ ι o
  obtain rfl : l = 0 := inj_prop_lem_240 hl
  obtain ⟨a, rfl, -⟩ := lift (h_eq_hyp_4348 ▸ hs)
  obtain ⟨b, rfl, -⟩ := lift (h_eq_hyp_4348 ▸ ht)
  obtain ⟨b', t', q, z⟩ := (key p ι o).1 a b
  exact ⟨_, ⟨u b', ⟨t', by rw [hu, hu, q, e₃, smul_add, mul_comm 3, mul_smul (16 * k)]⟩, rfl⟩, z⟩

end CoreArithmeticNs2522

end
