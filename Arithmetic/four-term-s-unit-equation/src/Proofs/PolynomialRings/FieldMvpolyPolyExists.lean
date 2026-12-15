import Proofs.AbelianHeights.FieldFinPlaceLog

noncomputable section

namespace Arithmetic2.LevelSeven.Field

open Classical MvPolynomial Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven.ExplicitInequalities IntermediateField NumberField Height Module
open IsDedekindDomain ArtinGaloisNs780

namespace PolynomialRingsNs1232

def IsMvpolyPolyExistsPred78 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) : Prop :=
  Place ℂ v ∧ ∃ t, IsPolynomialRingsIffPred48 (v t) = 1

def IsMvpolyPolyPropPred38 (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L]
    [Algebra ℂ L] (x y : L) (T : Finset (Valuation L Γ)) : Prop :=
  ∃ cl : Valuation L Γ → Fin 4 × Fin 7,
    (∀ v ∈ T, (cl v).2 = 0 ∨ IsPolynomialRingsIffPred48 (v (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y (cl v).1)) = (cl v).2) ∧
    ∑ v ∈ T, 84 / sumDef_10 (cl v).2 + 168 * Φ.totalDegree < ∑ v ∈ T, 84 * (IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f))).toNat

theorem poly_eventually_lem_4 {k L G : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    [LinearOrderedCommGroupWithZero G] (v : Valuation L G) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1)
    {y : L} (hy : ∀ c : k, v (y - algebraMap k L c) = 1) (n : ℕ) :
    ∀ P : Polynomial k, P ≠ 0 → P.natDegree = n → v (Polynomial.aeval y P) = 1 := by
  induction n with
  | zero =>
    intro P h0 h
    rw [Polynomial.eq_C_of_natDegree_eq_zero h] at h0 ⊢
    rw [Polynomial.aeval_C]; exact hk _ (Polynomial.C_ne_zero.1 h0)
  | succ n ih =>
    intro P h0 h
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root P (Polynomial.natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨Q, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hc
    have q0 := right_ne_zero_of_mul h0
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) q0, Polynomial.natDegree_X_sub_C] at h
    rw [map_mul, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hy, ih Q q0 (by omega), one_mul]

theorem polynomial_rings_lt_lem_272 {k L G : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    [LinearOrderedCommGroupWithZero G] (v : Valuation L G) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1)
    {t : L} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ L] (h1 : v t < 1) {y : L} (hy : v y ≤ 1) :
    ∃ c : k, v (y - algebraMap k L c) < 1 := by
  by_contra h
  have h2 : ∀ c : k, v (y - algebraMap k L c) = 1 := fun c => le_antisymm (v.map_sub_le hy (by
    rcases eq_or_ne c 0 with rfl | e
    · simp
    · exact (hk c e).le)) (le_of_not_gt fun b => h ⟨c, b⟩)
  have h3 := fun P h0 => poly_eventually_lem_4 v hk h2 _ P h0 rfl
  have h4 : Transcendental k y := fun ⟨P, h0, e⟩ => by simpa [e] using h3 P h0
  have h5 : ∀ g : Algebra.adjoin k {y}, g ≠ 0 → v (algebraMap _ L g) = 1 := by
    rintro ⟨g, hg⟩ matrixLinearDef_936
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
    obtain ⟨P, rfl⟩ := hg
    exact h3 P fun e => matrixLinearDef_936 (Subtype.ext (by simp [e]))
  have core_arithmetic_eq_lem_23628 : IsAlgebraic (Algebra.adjoin k {y}) t :=
    .adjoin_singleton ht h4 (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic y))
  obtain ⟨P, h0, e⟩ := core_arithmetic_eq_lem_23628
  obtain ⟨Q, hQ, hd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P h0 0
  have t0 : t ≠ 0 := fun z => ht (z ▸ isAlgebraic_zero)
  rw [Polynomial.C_0, sub_zero] at hQ hd
  rw [hQ, map_mul, map_pow, Polynomial.aeval_X] at e
  replace e := (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ t0)
  rw [← Q.X_mul_divX_add, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at e
  have h7 : v (Polynomial.aeval t Q.divX) ≤ 1 := by
    rw [Polynomial.aeval_eq_sum_range]
    refine v.map_sum_le fun i _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    refine mul_le_one' ?_ (pow_le_one' h1.le i)
    rcases eq_or_ne (Q.divX.coeff i) 0 with z | z
    · simp [z]
    · exact (h5 _ z).le
  have h_dvd_hyp_98 := h5 (Q.coeff 0) fun z => hd (Polynomial.X_dvd_iff.2 z)
  rw [eq_neg_of_add_eq_zero_right e, Valuation.map_neg, map_mul] at h_dvd_hyp_98
  exact (mul_lt_one_of_lt_of_le h1 h7).ne h_dvd_hyp_98

theorem polynomial_rings_nonempty_lem_12 {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (h : MatrixLinearNs232 k L) :
    (points_2 k L).Nonempty := by
  obtain ⟨⟨t, ht, _⟩, -⟩ := h
  let s : (Polynomial.aeval t : Polynomial k →ₐ[k] L).range.toSubring := ⟨t, Polynomial.X, Polynomial.aeval_X t⟩
  obtain ⟨B, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {s}) (fun e => by
    obtain ⟨⟨_, P, rfl⟩, hP⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
    have e1 : t * Polynomial.aeval t P = 1 := congrArg Subtype.val hP
    exact ht ⟨Polynomial.X * P - 1, fun z => by simpa using congrArg (Polynomial.eval 0) z, by simp [e1]⟩)
  have h3 : ∀ c : k, algebraMap k L c ∈ B := fun c => h1 ⟨Polynomial.C c, Polynomial.aeval_C t c⟩
  refine ⟨B, h3, fun y hy => polynomial_rings_lt_lem_272 B.valuation (fun c hc => le_antisymm ((B.valuation_le_one_iff _).2 (h3 c)) ?_) ht
    (B.mem_nonunits_iff.1 (h2 ⟨s, Ideal.mem_span_singleton_self s, rfl⟩)) ((B.valuation_le_one_iff _).2 hy)⟩
  have := (B.valuation_le_one_iff _).2 (h3 c⁻¹)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (B.valuation.ne_zero_iff.2 ((_root_.map_ne_zero _).2 hc)))] at this

theorem polynomial_rings_finite_lem_8 {F L : Type} [Field F] [Field L] [Algebra F L] (t₀ t : L)
    (h₀ : Transcendental F t₀) (hfd : FiniteDimensional F⟮t₀⟯ L)
    (ht : Transcendental F t) :
    FiniteDimensional F⟮t⟯ L := by
  have h1 : IsAlgebraic F⟮t₀⟯ t := Algebra.IsAlgebraic.isAlgebraic t
  have halg : IsAlgebraic F⟮t⟯ t₀ :=
    isAlgebraic_adjoin_iff.mpr (IsAlgebraic.adjoin_singleton (R := F) (A := L) (B := L) h₀ ht
      (isAlgebraic_adjoin_iff.mp h1))
  let h_eq_hyp_8752 := IntermediateField.restrictScalars F F⟮t⟯⟮t₀⟯
  let h_eq_hyp_2944 := IntermediateField.restrictScalars F F⟮t₀⟯⟮t⟯
  let : Algebra F⟮t⟯ h_eq_hyp_8752 := F⟮t⟯⟮t₀⟯.algebra
  let : Module F⟮t⟯ h_eq_hyp_8752 := Algebra.toModule
  let : SMul F⟮t⟯ h_eq_hyp_8752 := Algebra.toSMul
  let : Algebra F⟮t₀⟯ h_eq_hyp_2944 := F⟮t₀⟯⟮t⟯.algebra
  let : Module F⟮t₀⟯ h_eq_hyp_2944 := Algebra.toModule
  let : SMul F⟮t₀⟯ h_eq_hyp_2944 := Algebra.toSMul
  have : FiniteDimensional F⟮t⟯ h_eq_hyp_8752 :=
    adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp halg)
  have : FiniteDimensional h_eq_hyp_8752 L := by
    unfold h_eq_hyp_8752
    rw [adjoin_simple_comm]
    have : IsScalarTower F⟮t₀⟯ h_eq_hyp_2944 L := isScalarTower_mid' F⟮t₀⟯⟮t⟯
    exact .right F⟮t₀⟯ h_eq_hyp_2944 L
  have : IsScalarTower F⟮t⟯ h_eq_hyp_8752 L := isScalarTower_mid' F⟮t⟯⟮t₀⟯
  exact .trans F⟮t⟯ h_eq_hyp_8752 L

theorem poly_eq_lem_40 {L : Type} [Field L] [Algebra ℂ L] (t : L) (q : Polynomial ℂ) :
    ∃ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q := by
  refine ⟨⟨algebraMap (Algebra.adjoin ℂ {t}) L
    ⟨Polynomial.aeval t q, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩,
    (mem_integralClosure_iff _ _).2 isIntegral_algebraMap⟩, ?_⟩
  rfl

theorem polynomial_rings_eq_lem_7178 {γ : Γ} (h0 : γ ≠ 0) (hl : matrixLinearDef_900 γ = 0) (ho : IsPolynomialRingsIffPred48 γ = 0) : γ = 1 := by
  unfold matrixLinearDef_900 at hl
  unfold IsPolynomialRingsIffPred48 at ho
  rw [dif_neg h0] at hl ho
  rw [← WithZero.coe_unzero h0]
  have : WithZero.unzero h0 = 1 := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext
    · simpa using hl
    · simpa using ho
  rw [this]
  rfl

theorem polynomial_rings_eq_lem_6226 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {c : ℂ} (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 :=
  polynomial_rings_eq_lem_7178 (v.ne_zero_iff.2 ((map_ne_zero (algebraMap ℂ L)).2 hc)) (core_arithmetic_eq_lem_15176.1 _) (core_arithmetic_eq_lem_15176.2 c)

theorem polynomial_rings_le_lem_1146 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    (c : ℂ) (x : L) : v (c • x) ≤ v x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [Algebra.smul_def, v.map_mul, polynomial_rings_eq_lem_6226 core_arithmetic_eq_lem_15176 hc, one_mul]

theorem poly_le_lem_40 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {x : L} (hx : v x ≤ 1) (p : Polynomial ℂ) : v (Polynomial.aeval x p) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine v.map_sum_le (fun i _ => ?_)
  exact (polynomial_rings_le_lem_1146 core_arithmetic_eq_lem_15176 _ _).trans (by rw [v.map_pow]; exact pow_le_one' hx _)

theorem polynomial_rings_le_of_poly_nat_deg_lem {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    (t : L) (q : Polynomial ℂ) (hq : 0 < q.natDegree) (h_le_hyp_120 : v (Polynomial.aeval t q) < 1) :
    v t ≤ 1 := by
  by_contra h
  rw [not_le] at h
  have matrix_linear_exists_lem_1318 : v t ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : v (∑ i ∈ Finset.range q.natDegree, q.coeff i • t ^ i) < v t ^ q.natDegree := by
    refine v.map_sum_lt (pow_ne_zero _ matrix_linear_exists_lem_1318) (fun i hi => ?_)
    refine (polynomial_rings_le_lem_1146 core_arithmetic_eq_lem_15176 _ _).trans_lt ?_
    rw [v.map_pow]
    exact pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have htop : v (q.coeff q.natDegree • t ^ q.natDegree) = v t ^ q.natDegree := by
    rw [Algebra.smul_def, v.map_mul, v.map_pow, polynomial_rings_eq_lem_6226 core_arithmetic_eq_lem_15176]
    · rw [one_mul]
    · exact Polynomial.leadingCoeff_ne_zero.2 (Polynomial.ne_zero_of_natDegree_gt hq)
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, v.map_add_eq_of_lt_right (htop ▸ polynomial_rings_le_of_mvpoly_poly_lem_152),
    htop] at h_le_hyp_120
  exact absurd h_le_hyp_120 (not_lt.2 (one_lt_pow' h hq.ne').le)

theorem polynomial_rings_le_lem_1296 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {t : L} (core_arithmetic_eq_lem_1284 : v t ≤ 1) (b : integralClosure (Algebra.adjoin ℂ {t}) L) : v b ≤ 1 := by
  have hA : ∀ a : Algebra.adjoin ℂ {t}, v (a : L) ≤ 1 := by
    rintro ⟨a, ha⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
    obtain ⟨p, rfl⟩ := ha
    exact poly_le_lem_40 core_arithmetic_eq_lem_15176 core_arithmetic_eq_lem_1284 p
  obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := (b.2 : IsIntegral _ (b : L))
  by_contra h
  rw [not_le] at h
  have polynomial_rings_eq_lem_496 : v b ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
  have hn : p.natDegree ≠ 0 := by
    intro hn
    rw [Polynomial.Monic.natDegree_eq_zero matrix_linear_eq_lem_7668] at hn
    simp [hn] at hp
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : v (∑ i ∈ Finset.range p.natDegree,
      algebraMap (Algebra.adjoin ℂ {t}) L (p.coeff i) * (b : L) ^ i) < v b ^ p.natDegree := by
    refine v.map_sum_lt (pow_ne_zero _ polynomial_rings_eq_lem_496) (fun i hi => ?_)
    rw [v.map_mul, v.map_pow]
    refine (mul_le_of_le_one_left' (hA _)).trans_lt ?_
    exact pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have htop : v (algebraMap (Algebra.adjoin ℂ {t}) L (p.coeff p.natDegree) *
      (b : L) ^ p.natDegree) = v b ^ p.natDegree := by
    rw [matrix_linear_eq_lem_7668.coeff_natDegree, map_one, one_mul, v.map_pow]
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at hp
  have := v.map_add_eq_of_lt_right (htop ▸ polynomial_rings_le_of_mvpoly_poly_lem_152)
  rw [hp, htop, v.map_zero] at this
  exact pow_ne_zero _ polynomial_rings_eq_lem_496 this.symm

theorem polynomial_rings_prop_of_poly_ideal_lem {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (q : Polynomial ℂ) (hq : Irreducible q) (v : Valuation L Γ)
    (core_arithmetic_eq_lem_15176 : IsMvpolyPolyExistsPred78 v) (h_le_hyp_120 : v (Polynomial.aeval t q) < 1) :
    (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1) ∧
    ∃ P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L), P.IsPrime ∧ P ≠ ⊥ ∧
      (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q → b ∈ P) ∧
      ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b < 1 ↔ b ∈ P := by
  have polynomial_rings_eq_lem_1442 : 0 < q.natDegree := Irreducible.natDegree_pos hq
  have core_arithmetic_eq_lem_1284 := polynomial_rings_le_of_poly_nat_deg_lem core_arithmetic_eq_lem_15176.1 t q polynomial_rings_eq_lem_1442 h_le_hyp_120
  have hB := polynomial_rings_le_lem_1296 core_arithmetic_eq_lem_15176.1 core_arithmetic_eq_lem_1284
  refine ⟨hB, ?_⟩
  obtain ⟨sumProdDef_16, hbq⟩ := poly_eq_lem_40 t q
  let P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L) :=
    { carrier := {b | v (b : L) < 1}
      add_mem' := fun {a b} ha hb => by
        show v ((a + b : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        push_cast
        exact (v.map_add _ _).trans_lt (max_lt ha hb)
      zero_mem' := by
        show v ((0 : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        simp
      smul_mem' := fun c {x} hx => by
        show v ((c * x : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        push_cast
        rw [v.map_mul]
        exact (mul_le_of_le_one_left' (hB c)).trans_lt hx }
  refine ⟨P, ⟨?_, ?_⟩, ?_, ?_, fun b => Iff.rfl⟩
  · rw [Ideal.ne_top_iff_one]
    show ¬ v ((1 : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
    simp
  · intro a b hab
    change v ((a * b : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1 at hab
    push_cast at hab
    by_contra coeff_ne_zero_of_val_lem
    rw [not_or] at coeff_ne_zero_of_val_lem
    have ha : v (a : L) = 1 := le_antisymm (hB a) (not_lt.1 coeff_ne_zero_of_val_lem.1)
    have hb : v (b : L) = 1 := le_antisymm (hB b) (not_lt.1 coeff_ne_zero_of_val_lem.2)
    rw [v.map_mul, ha, hb, one_mul] at hab
    exact lt_irrefl _ hab
  · intro h
    have hm : sumProdDef_16 ∈ P := by
      show v (sumProdDef_16 : L) < 1
      rw [hbq]
      exact h_le_hyp_120
    rw [h, Ideal.mem_bot] at hm
    apply ht
    refine ⟨q, hq.ne_zero, ?_⟩
    rw [← hbq, hm]
    rfl
  · intro b hb
    show v (b : L) < 1
    rw [hb]
    exact h_le_hyp_120


theorem polynomial_rings_finite_lem_12 {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) :
    IsDedekindDomain (Algebra.adjoin ℂ {t}) ∧
    IsDedekindDomain (integralClosure (Algebra.adjoin ℂ {t}) L) ∧
    IsFractionRing (integralClosure (Algebra.adjoin ℂ {t}) L) L ∧
    Module.Finite (Algebra.adjoin ℂ {t}) (integralClosure (Algebra.adjoin ℂ {t}) L) := by
  have hle := IntermediateField.algebra_adjoin_le_adjoin ℂ ({t} : Set L)
  let f : Algebra.adjoin ℂ {t} →+* ℂ⟮t⟯ :=
    { toFun := fun a => ⟨(a : L), hle a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ := f.toAlgebra
  have : IsScalarTower (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (fun a b h => Subtype.ext (show (a : L) = b from congrArg (fun z : ℂ⟮t⟯ => (z : L)) h))
  have : IsFractionRing (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ := by
    refine IsFractionRing.of_field _ _ (fun z => ?_)
    obtain ⟨r, s, hz⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ (z : L)).1 z.2
    refine ⟨⟨Polynomial.aeval t r, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩,
      ⟨Polynomial.aeval t s, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩, ?_⟩
    apply Subtype.ext
    rw [hz]
    rfl
  have : IsPrincipalIdealRing (Algebra.adjoin ℂ {t}) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact IsPrincipalIdealRing.of_surjective (Polynomial.aeval t).rangeRestrict
      (AlgHom.rangeRestrict_surjective _)
  have hA : IsDedekindDomain (Algebra.adjoin ℂ {t}) := IsPrincipalIdealRing.isDedekindDomain _
  have : Algebra.IsSeparable ℂ⟮t⟯ L := inferInstance
  exact ⟨hA, IsIntegralClosure.isDedekindDomain (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L _,
    IsIntegralClosure.isFractionRing_of_finite_extension (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L _,
    IsIntegralClosure.finite (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L _⟩

theorem polynomial_rings_eq_of_ideal_prime_lem_14 {B : Type} [CommRing B] [IsDedekindDomain B] (P : Ideal B)
    [P.IsPrime] (hP0 : P ≠ ⊥) :
    ∃ p₀ ∈ P, p₀ ≠ 0 ∧ ∀ a : B, a ≠ 0 → ∃ n : ℕ, ∃ c d : B, c ∉ P ∧ d ∉ P ∧ a * d = c * p₀ ^ n := by
  have hinj := IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
  have : IsDiscreteValuationRing (Localization.AtPrime P) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hP0 _
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime P)
  obtain ⟨⟨p₀, s₀⟩, hs⟩ := IsLocalization.mk'_surjective P.primeCompl ϖ
  have hirr : Irreducible (algebraMap B (Localization.AtPrime P) p₀) := by
    have h1 : algebraMap B (Localization.AtPrime P) p₀ =
        ϖ * algebraMap B (Localization.AtPrime P) s₀ := by
      simp only at hs
      rw [← hs, IsLocalization.mk'_spec]
    rw [h1]
    exact (irreducible_mul_isUnit (IsLocalization.map_units _ s₀)).2 hϖ
  refine ⟨p₀, ?_, fun h => hirr.ne_zero (by rw [h, map_zero]), ?_⟩
  · by_contra h
    exact hirr.not_isUnit (IsLocalization.map_units _ (⟨p₀, h⟩ : P.primeCompl))
  · intro a ha
    have ha' : algebraMap B (Localization.AtPrime P) a ≠ 0 :=
      (map_ne_zero_iff _ hinj).2 ha
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha' hirr
    obtain ⟨⟨c, d⟩, hcd⟩ := IsLocalization.mk'_surjective P.primeCompl (u : Localization.AtPrime P)
    simp only at hcd
    refine ⟨n, c, d, ?_, d.2, ?_⟩
    · intro hc
      have hu' : IsUnit (IsLocalization.mk' (Localization.AtPrime P) c d) := hcd ▸ u.isUnit
      exact ((IsLocalization.AtPrime.isUnit_mk'_iff (Localization.AtPrime P) P c d).1 hu') hc
    · apply hinj
      rw [map_mul, map_mul, map_pow, hu, ← hcd, mul_right_comm, IsLocalization.mk'_spec]

theorem polynomial_rings_eq_lem_6080 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hl : matrixLinearDef_900 γ = matrixLinearDef_900 δ)
    (ho : IsPolynomialRingsIffPred48 γ = IsPolynomialRingsIffPred48 δ) : γ = δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  unfold matrixLinearDef_900 at hl
  unfold IsPolynomialRingsIffPred48 at ho
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe,
    WithZero.unzero_coe] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · exact hl
  · exact neg_inj.1 ho

theorem polynomial_rings_eq_lem_804 {γ : Γ} (hγ : γ ≠ 0) (k : ℤ) : IsPolynomialRingsIffPred48 (γ ^ k) = k * IsPolynomialRingsIffPred48 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  rw [← WithZero.coe_zpow]
  unfold IsPolynomialRingsIffPred48
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe,
    WithZero.unzero_coe, toAdd_zpow]
  show -(k • (ofLex (Multiplicative.toAdd a))).2 = k * -(ofLex (Multiplicative.toAdd a)).2
  rw [Prod.smul_snd, smul_eq_mul, mul_neg]

theorem polynomial_rings_lt_lem_188 {γ : Γ} (hγ : γ ≠ 0) (h1 : γ < 1) (hl : matrixLinearDef_900 γ = 0) : 0 < IsPolynomialRingsIffPred48 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  unfold matrixLinearDef_900 at hl
  unfold IsPolynomialRingsIffPred48
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe] at hl ⊢
  have h2 : Multiplicative.toAdd a < 0 := by
    rw [← WithZero.coe_one, WithZero.coe_lt_coe] at h1
    exact h1
  have h3 := Prod.Lex.lt_iff.1 h2
  simp only [hl, ofLex_zero, Prod.fst_zero, Prod.snd_zero] at h3
  rcases h3 with h3 | ⟨-, h3⟩
  · exact absurd h3 (lt_irrefl _)
  · exact neg_pos.2 h3

theorem ideal_prime_iff_lem_6 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  unfold IsPolynomialRingsIffPred48
  rw [dif_neg one_ne_zero]
  rfl

theorem polynomial_rings_iff_of_ideal_prime_lem_10 {L : Type} [Field L] [Algebra ℂ L] {t : L} {v : Valuation L Γ}
    (hB : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1) :
    ∃ P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L), P.IsPrime ∧
      ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ∈ P ↔ v b < 1 := by
  let P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L) :=
    { carrier := {b | v (b : L) < 1}
      add_mem' := fun {a b} ha hb => by
        show v ((a + b : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        push_cast
        exact (v.map_add _ _).trans_lt (max_lt ha hb)
      zero_mem' := by
        show v ((0 : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        simp
      smul_mem' := fun c {x} hx => by
        show v ((c * x : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        push_cast
        rw [v.map_mul]
        exact (mul_le_of_le_one_left' (hB c)).trans_lt hx }
  refine ⟨P, ⟨?_, ?_⟩, fun b => Iff.rfl⟩
  · rw [Ideal.ne_top_iff_one]
    show ¬ v ((1 : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
    simp
  · intro a b hab
    change v ((a * b : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1 at hab
    push_cast at hab
    by_contra coeff_ne_zero_of_val_lem
    rw [not_or] at coeff_ne_zero_of_val_lem
    have ha : v (a : L) = 1 := le_antisymm (hB a) (not_lt.1 coeff_ne_zero_of_val_lem.1)
    have hb : v (b : L) = 1 := le_antisymm (hB b) (not_lt.1 coeff_ne_zero_of_val_lem.2)
    rw [v.map_mul, ha, hb, one_mul] at hab
    exact lt_irrefl _ hab

theorem polynomial_rings_eq_lem_5258 {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (v w : Valuation L Γ) (core_arithmetic_eq_lem_15176 : IsMvpolyPolyExistsPred78 v) (hw : IsMvpolyPolyExistsPred78 w)
    (h_step_hyp_54058 : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1)
    (hwB : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, w b ≤ 1)
    (hc : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b < 1 ↔ w b < 1) : v = w := by
  obtain ⟨-, h_step_hyp_40508, h_step_hyp_39358, -⟩ := polynomial_rings_finite_lem_12 t ht hfd
  obtain ⟨P, hPp, h_step_hyp_25710⟩ := polynomial_rings_iff_of_ideal_prime_lem_10 h_step_hyp_54058
  have h_eq_hyp_998 : ∀ b, b ∈ P ↔ w b < 1 := fun b => (h_step_hyp_25710 b).trans (hc b)
  have hu : ∀ b, b ∉ P → v b = 1 ∧ w b = 1 := fun b hb =>
    ⟨le_antisymm (h_step_hyp_54058 b) (not_lt.1 (fun h => hb ((h_step_hyp_25710 b).2 h))),
      le_antisymm (hwB b) (not_lt.1 (fun h => hb ((h_eq_hyp_998 b).2 h)))⟩
  have hP0 : P ≠ ⊥ := by
    intro hP
    obtain ⟨t₁, ht₁⟩ := core_arithmetic_eq_lem_15176.2
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective
      (A := integralClosure (Algebra.adjoin ℂ {t}) L) t₁
    have polynomial_rings_eq_lem_496 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    rcases eq_or_ne a 0 with rfl | ha0
    · simp [IsPolynomialRingsIffPred48] at ht₁
    · have hva := (hu a (by rw [hP, Ideal.mem_bot]; exact ha0)).1
      have hvb := (hu b (by rw [hP, Ideal.mem_bot]; exact polynomial_rings_eq_lem_496)).1
      have : v (algebraMap _ L a / algebraMap _ L b) = 1 := by
        rw [map_div₀]
        exact (div_eq_one_iff_eq
          (by rw [show v (algebraMap _ L b) = v b from rfl, hvb]; exact one_ne_zero)).2
          (by rw [show v (algebraMap _ L b) = v b from rfl, hvb]; exact hva)
      rw [this, ideal_prime_iff_lem_6] at ht₁
      exact zero_ne_one ht₁
  have : P.IsPrime := hPp
  obtain ⟨p₀, hp₀, h_lt_hyp_396, hrep⟩ := polynomial_rings_eq_of_ideal_prime_lem_14 P hP0
  have deriv_coeff_nat_deg_le_lem_6 : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 →
      ∃ n : ℕ, v b = v p₀ ^ n ∧ w b = w p₀ ^ n := by
    intro b hb
    obtain ⟨n, c, d, hc', hd', h⟩ := hrep b hb
    have h' : (b : L) * d = c * (p₀ : L) ^ n := by
      have := congrArg (fun z : integralClosure (Algebra.adjoin ℂ {t}) L => (z : L)) h
      push_cast at this
      exact this
    refine ⟨n, ?_, ?_⟩
    · have := congrArg v h'
      rw [v.map_mul, v.map_mul, v.map_pow, (hu d hd').1, (hu c hc').1, mul_one, one_mul] at this
      exact this
    · have := congrArg w h'
      rw [w.map_mul, w.map_mul, w.map_pow, (hu d hd').2, (hu c hc').2, mul_one, one_mul] at this
      exact this
  have h_norm_lt_hyp_2 : ∀ x : L, x ≠ 0 → ∃ k : ℤ, v x = v p₀ ^ k ∧ w x = w p₀ ^ k := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective
      (A := integralClosure (Algebra.adjoin ℂ {t}) L) x
    have polynomial_rings_eq_lem_496 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at hx
    obtain ⟨n, hn1, hn2⟩ := deriv_coeff_nat_deg_le_lem_6 a ha0
    obtain ⟨m, hm1, matrix_linear_eq_zero_lem_508⟩ := deriv_coeff_nat_deg_le_lem_6 b polynomial_rings_eq_lem_496
    have abs_sum_le_lem_246 : v (p₀ : L) ≠ 0 := v.ne_zero_iff.2 (by exact_mod_cast h_lt_hyp_396)
    have hw0 : w (p₀ : L) ≠ 0 := w.ne_zero_iff.2 (by exact_mod_cast h_lt_hyp_396)
    refine ⟨(n : ℤ) - m, ?_, ?_⟩
    · rw [map_div₀, zpow_sub₀ abs_sum_le_lem_246, zpow_natCast, zpow_natCast]
      exact congrArg₂ (· / ·) hn1 hm1
    · rw [map_div₀, zpow_sub₀ hw0, zpow_natCast, zpow_natCast]
      exact congrArg₂ (· / ·) hn2 matrix_linear_eq_zero_lem_508
  have abs_sum_le_lem_246 : v (p₀ : L) ≠ 0 := v.ne_zero_iff.2 (by exact_mod_cast h_lt_hyp_396)
  have hw0 : w (p₀ : L) ≠ 0 := w.ne_zero_iff.2 (by exact_mod_cast h_lt_hyp_396)
  have matrix_linear_eq_lem_1488 : ∀ u : Valuation L Γ, IsMvpolyPolyExistsPred78 u → u (p₀ : L) ≠ 0 → u (p₀ : L) < 1 →
      (∀ x : L, x ≠ 0 → ∃ k : ℤ, u x = u p₀ ^ k) → IsPolynomialRingsIffPred48 (u p₀) = 1 := by
    intro u hu' h0 h1 hz
    obtain ⟨t₁, ht₁⟩ := hu'.2
    have matrix_linear_exists_lem_1318 : t₁ ≠ 0 := by
      rintro rfl
      simp [IsPolynomialRingsIffPred48] at ht₁
    obtain ⟨k, hk⟩ := hz t₁ matrix_linear_exists_lem_1318
    rw [hk, polynomial_rings_eq_lem_804 h0] at ht₁
    have hpos := polynomial_rings_lt_lem_188 h0 h1 (hu'.1.1 _)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' ht₁ with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · omega
  have hg : v (p₀ : L) = w (p₀ : L) := by
    refine polynomial_rings_eq_lem_6080 abs_sum_le_lem_246 hw0 (by rw [core_arithmetic_eq_lem_15176.1.1, hw.1.1]) ?_
    rw [matrix_linear_eq_lem_1488 v core_arithmetic_eq_lem_15176 abs_sum_le_lem_246 ((h_step_hyp_25710 p₀).1 hp₀) (fun x hx => (h_norm_lt_hyp_2 x hx).imp fun _ h => h.1),
      matrix_linear_eq_lem_1488 w hw hw0 ((h_eq_hyp_998 p₀).1 hp₀) (fun x hx => (h_norm_lt_hyp_2 x hx).imp fun _ h => h.2)]
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · obtain ⟨k, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩ := h_norm_lt_hyp_2 x hx
    rw [schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694, hg]

def polynomialRingsDef_490 : Multiplicative ℤ →* Multiplicative (ℝ ×ₗ ℤ) where
  toFun n := Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd n))
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext <;> simp
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext <;> simp

theorem mono_eq_zero_lem_4 : Monotone polynomialRingsDef_490 := by
  intro a b h
  show toLex ((0 : ℝ), Multiplicative.toAdd a) ≤ toLex ((0 : ℝ), Multiplicative.toAdd b)
  exact Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨rfl, h⟩)

theorem polynomial_rings_eq_zero_lem_432 (y : WithZero (Multiplicative ℤ)) :
    matrixLinearDef_900 (WithZero.map' polynomialRingsDef_490 y) = 0 := by
  induction y using WithZero.recZeroCoe with
  | zero => simp [matrixLinearDef_900]
  | coe a =>
    rw [WithZero.map'_coe]
    unfold matrixLinearDef_900
    rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
    rfl

theorem polynomial_rings_eq_lem_1374 (a : Multiplicative ℤ) :
    IsPolynomialRingsIffPred48 (WithZero.map' polynomialRingsDef_490 (a : WithZero (Multiplicative ℤ))) =
      -Multiplicative.toAdd a := by
  rw [WithZero.map'_coe]
  unfold IsPolynomialRingsIffPred48
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem polynomial_rings_iff_lem_62 {γ : Γ} (hγ : γ ≠ 0) (hl : matrixLinearDef_900 γ = 0) : γ ≤ 1 ↔ 0 ≤ IsPolynomialRingsIffPred48 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  unfold matrixLinearDef_900 at hl
  unfold IsPolynomialRingsIffPred48
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe] at hl ⊢
  rw [← WithZero.coe_one, WithZero.coe_le_coe]
  show Multiplicative.toAdd a ≤ 0 ↔ _
  rw [Prod.Lex.le_iff]
  simp only [hl, ofLex_zero, Prod.fst_zero, Prod.snd_zero, lt_irrefl, false_or, true_and]
  omega

theorem polynomial_rings_iff_lem_44 {γ : Γ} (hγ : γ ≠ 0) (hl : matrixLinearDef_900 γ = 0) : γ < 1 ↔ 0 < IsPolynomialRingsIffPred48 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  unfold matrixLinearDef_900 at hl
  unfold IsPolynomialRingsIffPred48
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe] at hl ⊢
  rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  show Multiplicative.toAdd a < 0 ↔ _
  rw [Prod.Lex.lt_iff]
  simp only [hl, ofLex_zero, Prod.fst_zero, Prod.snd_zero, lt_irrefl, false_or, true_and]
  omega

theorem polynomial_rings_iff_of_ideal_prime_lem_16 {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L))
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    ∃ v : Valuation L Γ, IsMvpolyPolyExistsPred78 v ∧
      (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1 ∧ (v b < 1 ↔ b ∈ P)) ∧
      (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 → ∀ n : ℕ,
        b ∈ P ^ n ↔ (n : ℤ) ≤ IsPolynomialRingsIffPred48 (v b)) := by
  obtain ⟨-, h_step_hyp_40508, h_step_hyp_39358, -⟩ := polynomial_rings_finite_lem_12 t ht hfd
  let P' : IsDedekindDomain.HeightOneSpectrum (integralClosure (Algebra.adjoin ℂ {t}) L) :=
    ⟨P, hP, hP0⟩
  let v : Valuation L Γ := (IsDedekindDomain.HeightOneSpectrum.valuation L P').map
    (WithZero.map' polynomialRingsDef_490) (WithZero.map'_mono mono_eq_zero_lem_4)
  have hlg : ∀ x, matrixLinearDef_900 (v x) = 0 := fun x => polynomial_rings_eq_zero_lem_432 _
  have h_step_hyp_54058 : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L,
      v b = WithZero.map' polynomialRingsDef_490 (P'.intValuation b) := fun b => by
    show WithZero.map' polynomialRingsDef_490 (IsDedekindDomain.HeightOneSpectrum.valuation L P'
      (algebraMap _ L b)) = _
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  have deriv_coeff_nat_deg_le_lem_6 : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 → ∀ n : ℕ,
      b ∈ P ^ n ↔ (n : ℤ) ≤ IsPolynomialRingsIffPred48 (v b) := by
    intro b hb n
    have h0 : P'.intValuation b ≠ 0 :=
      IsDedekindDomain.HeightOneSpectrum.intValuation_ne_zero P' b hb
    obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.1 h0
    rw [← IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem P' b n, h_step_hyp_54058, ← ha,
      polynomial_rings_eq_lem_1374, WithZero.exp, WithZero.coe_le_coe, ← Multiplicative.toAdd_le]
    simp only [toAdd_ofAdd]
    omega
  have h_val_hyp_290 : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 → v b ≠ 0 := fun b hb =>
    v.ne_zero_iff.2 (by exact_mod_cast hb)
  have hle : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1 := by
    intro b
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · rw [polynomial_rings_iff_lem_62 (h_val_hyp_290 b hb) (hlg _)]
      have := (deriv_coeff_nat_deg_le_lem_6 b hb 0).1 (by simp)
      exact_mod_cast this
  refine ⟨v, ⟨⟨hlg, fun c => ?_⟩, ?_⟩, fun b => ⟨hle b, ?_⟩, deriv_coeff_nat_deg_le_lem_6⟩
  · rcases eq_or_ne c 0 with rfl | hc
    · simp [IsPolynomialRingsIffPred48]
    · obtain ⟨b₁, hb₁⟩ := poly_eq_lem_40 t (Polynomial.C c)
      obtain ⟨b₂, hb₂⟩ := poly_eq_lem_40 t (Polynomial.C c⁻¹)
      rw [Polynomial.aeval_C] at hb₁ hb₂
      have h1 : v (algebraMap ℂ L c) ≤ 1 := hb₁ ▸ hle b₁
      have h2 : v (algebraMap ℂ L c⁻¹) ≤ 1 := hb₂ ▸ hle b₂
      have h3 : v (algebraMap ℂ L c) * v (algebraMap ℂ L c⁻¹) = 1 := by
        rw [← v.map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, v.map_one]
      have h4 : v (algebraMap ℂ L c) = 1 :=
        le_antisymm h1 (h3 ▸ mul_le_of_le_one_right' h2)
      rw [h4, ideal_prime_iff_lem_6]
  · obtain ⟨π, hπ⟩ := IsDedekindDomain.HeightOneSpectrum.valuation_exists_uniformizer L P'
    refine ⟨π, ?_⟩
    show IsPolynomialRingsIffPred48 (WithZero.map' polynomialRingsDef_490 _) = 1
    rw [hπ, WithZero.exp, polynomial_rings_eq_lem_1374]
    simp
  · rcases eq_or_ne b 0 with rfl | hb
    · simp
    · rw [polynomial_rings_iff_lem_44 (h_val_hyp_290 b hb) (hlg _), ← pow_one P, deriv_coeff_nat_deg_le_lem_6 b hb 1]
      simp only [Nat.cast_one]
      omega


def idealDef_260 {L : Type} [Field L] [Algebra ℂ L] {t : L}
    (P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L)) : ℕ :=
  letI : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
  finrank ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P)

theorem polynomial_rings_prop_of_ideal_prime_lem {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L))
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    letI : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
    FiniteDimensional ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := by
  let : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
  let : Module ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Algebra.toModule
  obtain ⟨-, h_step_hyp_40508, -, hfin⟩ := polynomial_rings_finite_lem_12 t ht hfd
  have : P.IsMaximal := hP.isMaximal hP0
  let : Field (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.field P
  have hA : Algebra.FiniteType ℂ (Algebra.adjoin ℂ {t}) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact Algebra.FiniteType.of_surjective (Polynomial.aeval t).rangeRestrict
      (AlgHom.rangeRestrict_surjective _)
  have hB : Algebra.FiniteType ℂ (integralClosure (Algebra.adjoin ℂ {t}) L) :=
    Algebra.FiniteType.trans hA (Module.Finite.finiteType _)
  have hQ : Algebra.FiniteType ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ P) (Ideal.Quotient.mkₐ_surjective ℂ P)
  exact finite_of_finite_type_of_isJacobsonRing ℂ _

set_option maxHeartbeats 800000 in
theorem poly_ideal_prime_iff_lem {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (q : Polynomial ℂ) (hq : Irreducible q) :
    ∃ Ps : Finset (Ideal (integralClosure (Algebra.adjoin ℂ {t}) L)),
      ∃ e : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L) → ℕ,
      (∀ P, P ∈ Ps ↔ P.IsPrime ∧ P ≠ ⊥ ∧
        ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q → b ∈ P) ∧
      (∀ P ∈ Ps, ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q →
        b ∈ P ^ e P ∧ b ∉ P ^ (e P + 1)) ∧
      ∑ P ∈ Ps, e P * idealDef_260 P =
        finrank ℂ⟮t⟯ L * q.natDegree := by
  obtain ⟨hDA, h_step_hyp_40508, h_step_hyp_39358, hfin⟩ := polynomial_rings_finite_lem_12 t ht hfd
  have hle := IntermediateField.algebra_adjoin_le_adjoin ℂ ({t} : Set L)
  let f : Algebra.adjoin ℂ {t} →+* ℂ⟮t⟯ :=
    { toFun := fun a => ⟨(a : L), hle a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ := f.toAlgebra
  have : IsScalarTower (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (fun a b h => Subtype.ext (show (a : L) = b from congrArg (fun z : ℂ⟮t⟯ => (z : L)) h))
  have : IsFractionRing (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ := by
    refine IsFractionRing.of_field _ _ (fun z => ?_)
    obtain ⟨r, s, hz⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ (z : L)).1 z.2
    refine ⟨⟨Polynomial.aeval t r, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩,
      ⟨Polynomial.aeval t s, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩, ?_⟩
    apply Subtype.ext
    rw [hz]
    rfl
  have hAB : Function.Injective
      (algebraMap (Algebra.adjoin ℂ {t}) (integralClosure (Algebra.adjoin ℂ {t}) L)) :=
    fun x y h => Subtype.ext
      (congrArg (fun z : integralClosure (Algebra.adjoin ℂ {t}) L => (z : L)) h)
  let sumDef_204 : Algebra.adjoin ℂ {t} := ⟨Polynomial.aeval t q, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩
  have hinj : Function.Injective (Polynomial.aeval (R := ℂ) t) := transcendental_iff_injective.1 ht
  let φ : Polynomial ℂ ≃ₐ[ℂ] Algebra.adjoin ℂ {t} :=
    (AlgEquiv.ofInjective (Polynomial.aeval t) hinj).trans
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval ℂ t).symm)
  have h_mem_hyp_576 : φ q = sumDef_204 := rfl
  let polynomial_rings_eq_lem_1446 : Ideal (Algebra.adjoin ℂ {t}) := Ideal.span {sumDef_204}
  have h_step_hyp_53576 : polynomial_rings_eq_lem_1446 = Ideal.map φ (Ideal.span {q}) := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have : (Ideal.span {q}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hq
  have hmax : polynomial_rings_eq_lem_1446.IsMaximal := h_step_hyp_53576 ▸ Ideal.map_isMaximal_of_equiv φ
  have polynomial_rings_eq_lem_1442 : sumDef_204 ≠ 0 := fun h => ht ⟨q, hq.ne_zero, congrArg Subtype.val h⟩
  have hp0 : polynomial_rings_eq_lem_1446 ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact polynomial_rings_eq_lem_1442
  have hsum := Ideal.sum_ramification_inertia (integralClosure (Algebra.adjoin ℂ {t}) L)
    ℂ⟮t⟯ L hp0
  have h_nat_deg_hyp_10 : finrank ℂ (Algebra.adjoin ℂ {t} ⧸ polynomial_rings_eq_lem_1446) = q.natDegree := by
    rw [← (Ideal.quotientEquivAlg (Ideal.span {q}) polynomial_rings_eq_lem_1446 φ h_step_hyp_53576).toLinearEquiv.finrank_eq]
    exact (AdjoinRoot.powerBasis hq.ne_zero).finrank.trans (AdjoinRoot.powerBasis_dim hq.ne_zero)
  have h_step_hyp_45578 : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q →
      b = algebraMap _ _ sumDef_204 := fun b hb => Subtype.ext hb
  have h_ideal_hyp : Ideal.map
      (algebraMap (Algebra.adjoin ℂ {t}) (integralClosure (Algebra.adjoin ℂ {t}) L)) polynomial_rings_eq_lem_1446 =
        Ideal.span {algebraMap _ _ sumDef_204} := by
    rw [Ideal.map_span, Set.image_singleton]
  have hcomap : ∀ P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L), P.IsPrime →
      (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q → b ∈ P) →
      polynomial_rings_eq_lem_1446 = Ideal.comap (algebraMap _ _) P := by
    intro P hP hq'
    refine hmax.eq_of_le (Ideal.IsPrime.comap _).ne_top ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hq' _ rfl
  have hmem : ∀ P,
      P ∈ IsDedekindDomain.primesOverFinset polynomial_rings_eq_lem_1446 (integralClosure (Algebra.adjoin ℂ {t}) L) ↔
        P.IsPrime ∧ P ≠ ⊥ ∧ ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L,
        (b : L) = Polynomial.aeval t q → b ∈ P := by
    intro P
    rw [IsDedekindDomain.mem_primesOverFinset_iff hp0]
    show P.IsPrime ∧ P.LiesOver polynomial_rings_eq_lem_1446 ↔ _
    rw [Ideal.liesOver_iff]
    constructor
    · rintro ⟨hP, hlo⟩
      refine ⟨hP, ?_, ?_⟩
      · rintro rfl
        apply hp0
        rw [hlo]
        exact Ideal.comap_bot_of_injective _ hAB
      · intro b hb
        rw [h_step_hyp_45578 b hb]
        have : sumDef_204 ∈ Ideal.under (Algebra.adjoin ℂ {t}) P := hlo ▸ Ideal.mem_span_singleton_self sumDef_204
        exact this
    · rintro ⟨hP, -, hq'⟩
      exact ⟨hP, hcomap P hP hq'⟩
  have he : ∀ P ∈ IsDedekindDomain.primesOverFinset polynomial_rings_eq_lem_1446 (integralClosure (Algebra.adjoin ℂ {t}) L),
      ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q →
        b ∈ P ^ polynomial_rings_eq_lem_1446.ramificationIdx' P ∧ b ∉ P ^ (polynomial_rings_eq_lem_1446.ramificationIdx' P + 1) := by
    intro P hP b hb
    obtain ⟨hPp, hP0, -⟩ := (hmem P).1 hP
    rw [h_step_hyp_45578 b hb]
    have mvpoly_poly_submodule_exists_lem_6 : ∀ n, Ideal.map (algebraMap (Algebra.adjoin ℂ {t})
        (integralClosure (Algebra.adjoin ℂ {t}) L)) polynomial_rings_eq_lem_1446 ≤ P ^ n ↔ algebraMap _ _ sumDef_204 ∈ P ^ n :=
      fun n => by rw [h_ideal_hyp, Ideal.span_singleton_le_iff_mem]
    obtain ⟨v, -, -, h_eq_hyp_8526⟩ := polynomial_rings_iff_of_ideal_prime_lem_16 t ht hfd P hPp hP0
    have polynomial_rings_eq_lem_496 :
        algebraMap (Algebra.adjoin ℂ {t}) (integralClosure (Algebra.adjoin ℂ {t}) L) sumDef_204 ≠ 0 :=
      fun h => polynomial_rings_eq_lem_1442 (hAB (h.trans (map_zero _).symm))
    have supp_coeff_le_of_mvpoly_poly_lem_80 : ∃ n, ∀ k, Ideal.map (algebraMap (Algebra.adjoin ℂ {t})
        (integralClosure (Algebra.adjoin ℂ {t}) L)) polynomial_rings_eq_lem_1446 ≤ P ^ k → k ≤ n :=
      ⟨(IsPolynomialRingsIffPred48 (v (algebraMap _ (integralClosure (Algebra.adjoin ℂ {t}) L) sumDef_204))).toNat, fun k hk => by
        have := (h_eq_hyp_8526 _ polynomial_rings_eq_lem_496 k).1 ((mvpoly_poly_submodule_exists_lem_6 k).1 hk)
        omega⟩
    refine ⟨(mvpoly_poly_submodule_exists_lem_6 _).1 Ideal.le_pow_ramificationIdx', fun h => ?_⟩
    have h2 := Nat.find_spec supp_coeff_le_of_mvpoly_poly_lem_80 _ ((mvpoly_poly_submodule_exists_lem_6 _).2 h)
    rw [← Ideal.ramificationIdx'_eq_find supp_coeff_le_of_mvpoly_poly_lem_80] at h2
    omega
  have hf : ∀ P ∈ IsDedekindDomain.primesOverFinset polynomial_rings_eq_lem_1446 (integralClosure (Algebra.adjoin ℂ {t}) L),
      idealDef_260 P = polynomial_rings_eq_lem_1446.inertiaDeg' P * q.natDegree := by
    intro P hP
    let : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
    let : Module ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Algebra.toModule
    show finrank ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) = _
    obtain ⟨hPp, hP0, hq'⟩ := (hmem P).1 hP
    have hc := (hcomap P hPp hq').symm
    have : P.IsMaximal := hPp.isMaximal hP0
    let : Field (Algebra.adjoin ℂ {t} ⧸ polynomial_rings_eq_lem_1446) := Ideal.Quotient.field polynomial_rings_eq_lem_1446
    unfold Ideal.inertiaDeg'
    rw [dif_pos hc]
    let : Algebra (Algebra.adjoin ℂ {t} ⧸ polynomial_rings_eq_lem_1446) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Ideal.Quotient.algebraQuotientOfLEComap hc.ge
    let : SMul (Algebra.adjoin ℂ {t} ⧸ polynomial_rings_eq_lem_1446) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Algebra.toSMul
    let : Module (Algebra.adjoin ℂ {t} ⧸ polynomial_rings_eq_lem_1446) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Algebra.toModule
    let : Algebra ℂ (Algebra.adjoin ℂ {t} ⧸ polynomial_rings_eq_lem_1446) := Ideal.Quotient.algebra ℂ
    let : Module ℂ (Algebra.adjoin ℂ {t} ⧸ polynomial_rings_eq_lem_1446) := Algebra.toModule
    have : Module.Free ℂ (Algebra.adjoin ℂ {t} ⧸ polynomial_rings_eq_lem_1446) := Module.Free.of_divisionRing ℂ _
    have : Module.Free (Algebra.adjoin ℂ {t} ⧸ polynomial_rings_eq_lem_1446) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Module.Free.of_divisionRing _ _
    have : IsScalarTower ℂ (Algebra.adjoin ℂ {t} ⧸ polynomial_rings_eq_lem_1446)
        (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    rw [← Module.finrank_mul_finrank ℂ (Algebra.adjoin ℂ {t} ⧸ polynomial_rings_eq_lem_1446), h_nat_deg_hyp_10, mul_comm]
  refine ⟨IsDedekindDomain.primesOverFinset polynomial_rings_eq_lem_1446 (integralClosure (Algebra.adjoin ℂ {t}) L),
    fun P => polynomial_rings_eq_lem_1446.ramificationIdx' P, hmem, he, ?_⟩
  rw [← hsum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun P hP => ?_)
  rw [hf P hP, mul_assoc]

theorem polynomial_rings_eq_of_ideal_prime_lem {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L))
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) : idealDef_260 P = 1 := by
  let : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
  let : Module ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Algebra.toModule
  have hfin := polynomial_rings_prop_of_ideal_prime_lem t ht hfd P hP hP0
  obtain ⟨-, h_step_hyp_40508, -, -⟩ := polynomial_rings_finite_lem_12 t ht hfd
  have : P.IsMaximal := hP.isMaximal hP0
  let : Field (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.field P
  have : Module.Free ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
    Module.Free.of_divisionRing ℂ _
  have : Algebra.IsIntegral ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
    Algebra.IsIntegral.of_finite ℂ _
  show finrank ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) = 1
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.2
    IsAlgClosed.algebraMap_bijective_of_isIntegral

theorem finrank_sum_iff_lem_4 {L : Type} [Field L] [Algebra ℂ L] (hL : MatrixLinearNs232 ℂ L) (t : L)
    (ht : Transcendental ℂ t) (a : ℂ) :
    FiniteDimensional ℂ⟮t⟯ L ∧ ∃ T : Finset (Valuation L Γ),
      (∀ v, v ∈ T ↔ IsMvpolyPolyExistsPred78 v ∧ v (t - algebraMap ℂ L a) < 1) ∧
      ∑ v ∈ T, (IsPolynomialRingsIffPred48 (v (t - algebraMap ℂ L a))).toNat = finrank ℂ⟮t⟯ L := by
  have hq : Irreducible (Polynomial.X - Polynomial.C a) := Polynomial.irreducible_X_sub_C a
  have h_step_hyp_14030 : Polynomial.aeval t (Polynomial.X - Polynomial.C a) = t - algebraMap ℂ L a := by
    simp
  rw [← h_step_hyp_14030]
  obtain ⟨⟨t₀, h₀, h_step_hyp_52558⟩, -⟩ := hL
  have hfd : FiniteDimensional ℂ⟮t⟯ L := polynomial_rings_finite_lem_8 t₀ t h₀ h_step_hyp_52558 ht
  refine ⟨hfd, ?_⟩
  obtain ⟨Ps, e, hPs, he, hsum⟩ := poly_ideal_prime_iff_lem t ht hfd _ hq
  obtain ⟨sumProdDef_16, hbq⟩ := poly_eq_lem_40 t (Polynomial.X - Polynomial.C a)
  have polynomial_rings_eq_lem_496 : sumProdDef_16 ≠ 0 := by
    intro h
    apply ht
    refine ⟨_, hq.ne_zero, ?_⟩
    rw [← hbq, h]
    rfl
  have hex := fun P (hP : P ∈ Ps) =>
    polynomial_rings_iff_of_ideal_prime_lem_16 t ht hfd P ((hPs P).1 hP).1 ((hPs P).1 hP).2.1
  choose! V hV using hex
  refine ⟨Ps.image V, ?_, ?_⟩
  · intro v
    constructor
    · intro core_arithmetic_eq_lem_15176
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 core_arithmetic_eq_lem_15176
      refine ⟨(hV P hP).1, ?_⟩
      rw [← hbq]
      exact ((hV P hP).2.1 sumProdDef_16).2.2 (((hPs P).1 hP).2.2 sumProdDef_16 hbq)
    · rintro ⟨core_arithmetic_eq_lem_15176, h_le_hyp_120⟩
      obtain ⟨h_step_hyp_54058, P, hPp, hP0, h_eq_hyp_1520, hc⟩ := polynomial_rings_prop_of_poly_ideal_lem t ht hfd _ hq v core_arithmetic_eq_lem_15176 h_le_hyp_120
      have hP : P ∈ Ps := (hPs P).2 ⟨hPp, hP0, h_eq_hyp_1520⟩
      refine Finset.mem_image.2 ⟨P, hP, ?_⟩
      refine polynomial_rings_eq_lem_5258 t ht hfd (V P) v (hV P hP).1 core_arithmetic_eq_lem_15176
        (fun b => ((hV P hP).2.1 b).1) h_step_hyp_54058 ?_
      intro b
      rw [((hV P hP).2.1 b).2, hc b]
  · rw [Finset.sum_image]
    · rw [Polynomial.natDegree_X_sub_C, mul_one] at hsum
      rw [← hsum]
      refine Finset.sum_congr rfl (fun P hP => ?_)
      rw [polynomial_rings_eq_of_ideal_prime_lem t ht hfd P ((hPs P).1 hP).1 ((hPs P).1 hP).2.1, mul_one]
      obtain ⟨h1, h2⟩ := he P hP sumProdDef_16 hbq
      have linear_recurrence_eq_lem_486 := ((hV P hP).2.2 sumProdDef_16 polynomial_rings_eq_lem_496 (e P)).1 h1
      have linear_recurrence_eq_lem_500 : ¬ ((e P + 1 : ℕ) : ℤ) ≤ IsPolynomialRingsIffPred48 (V P sumProdDef_16) := fun h =>
        h2 (((hV P hP).2.2 sumProdDef_16 polynomial_rings_eq_lem_496 (e P + 1)).2 h)
      rw [← hbq]
      omega
    · intro P hP P' hP' h_exp_le_hyp_62
      ext b
      rw [← ((hV P hP).2.1 b).2, ← ((hV P' hP').2.1 b).2, h_exp_le_hyp_62]

theorem polynomial_rings_eq_lem_5352 (γ : Γ) (h0 : γ ≠ 0) (hl : matrixLinearDef_900 γ = 0) (ho : IsPolynomialRingsIffPred48 γ = 0) : γ = 1 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl ho
  have : Multiplicative.toAdd a = toLex (0, 0) := by
    apply_fun ofLex
    ext <;> simp [hl, ho]
  rw [← WithZero.coe_one]; congr 1

theorem polynomial_rings_iff_lem_128 (γ : Γ) (h0 : γ ≠ 0) (hl : matrixLinearDef_900 γ = 0) : γ < 1 ↔ 0 < IsPolynomialRingsIffPred48 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  rw [show (0 : ℝ ×ₗ ℤ) = toLex (0, 0) from rfl, ← toLex_ofLex (Multiplicative.toAdd a),
      Prod.Lex.toLex_lt_toLex]
  simp [hl]

theorem polynomial_rings_eq_lem_1194 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (core_arithmetic_eq_lem_15176 : Place ℂ v)
    (c : ℂ) (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 :=
  polynomial_rings_eq_lem_5352 _ (by rw [Ne, Valuation.zero_iff]; exact (map_ne_zero _).mpr hc) (core_arithmetic_eq_lem_15176.1 _) (core_arithmetic_eq_lem_15176.2 c)

theorem poly_deg_le_of_mvpoly_lem (Φ : MvPolynomial (Fin 2) ℂ) :
    (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree ≤ degreeOf 1 Φ := by
  rw [(homogeneousComponent Φ.totalDegree Φ).as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
    Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  apply monomial_le_degreeOf
  rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
  rw [MvPolynomial.mem_support_iff]
  split_ifs at hm
  · exact hm
  · exact absurd rfl hm

def mvpolyPolyDef_1254 : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] Polynomial (Polynomial ℂ) :=
  (renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)).trans ((finSuccEquiv ℂ 1).trans
    (Polynomial.mapAlgEquiv (uniqueAlgEquiv ℂ (Fin 1))))

theorem poly_eq_lem_148 : mvpolyPolyDef_1254 (X 0) = Polynomial.C Polynomial.X := by
  have h : (1 : Fin 2) = Fin.succ 0 := rfl
  simp only [mvpolyPolyDef_1254, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv, renameEquiv_apply,
    rename_X, Equiv.swap_apply_left]
  rw [h, finSuccEquiv_X_succ]
  simp [uniqueAlgEquiv_apply]

theorem mvpoly_poly_deg_eq_lem : mvpolyPolyDef_1254 (X 1) = Polynomial.X := by
  simp only [mvpolyPolyDef_1254, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv, renameEquiv_apply,
    rename_X, Equiv.swap_apply_right, finSuccEquiv_X_zero, Polynomial.map_X]

theorem deg_nat_deg_eq_of_mvpoly_poly_lem (P : MvPolynomial (Fin 2) ℂ) :
    (mvpolyPolyDef_1254 P).natDegree = degreeOf 1 P := by
  simp only [mvpolyPolyDef_1254, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv]
  rw [Polynomial.natDegree_map_eq_of_injective (AlgEquiv.injective _), natDegree_finSuccEquiv]
  have := degreeOf_rename_of_injective (p := P) (Equiv.swap (0 : Fin 2) 1).injective 1
  simpa using this

theorem poly_coeff_eq_of_mvpoly_lem_36 (P : MvPolynomial (Fin 2) ℂ) (h : P.totalDegree ≤ degreeOf 1 P) :
    ∃ c : ℂ, (mvpolyPolyDef_1254 P).coeff (degreeOf 1 P) = Polynomial.C c := by
  simp only [mvpolyPolyDef_1254, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv,
    Polynomial.coeff_map]
  set Q := finSuccEquiv ℂ 1 (renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1) P)
  by_cases h0 : Q.coeff (degreeOf 1 P) = 0
  · exact ⟨0, by simp [h0]⟩
  have h1 : (Q.coeff (degreeOf 1 P)).totalDegree + degreeOf 1 P ≤
      (renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1) P).totalDegree :=
    totalDegree_coeff_finSuccEquiv_add_le _ _ h0
  have h2 : (renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1) P).totalDegree ≤ P.totalDegree :=
    totalDegree_rename_le _ _
  have h3 : (Q.coeff (degreeOf 1 P)).totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h3
  refine ⟨(Q.coeff (degreeOf 1 P)).coeff 0, ?_⟩
  rw [h3]
  simp [uniqueAlgEquiv_apply]

theorem poly_eq_of_mvpoly_lem_104 {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (Q : MvPolynomial (Fin 2) ℂ) :
    Polynomial.eval₂ (Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] L).toRingHom y (mvpolyPolyDef_1254 Q) =
      aeval ![x, y] Q := by
  have : (Polynomial.eval₂RingHom (Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] L).toRingHom y).comp
      (mvpolyPolyDef_1254 : MvPolynomial (Fin 2) ℂ →+* Polynomial (Polynomial ℂ)) =
      (aeval ![x, y]).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have h := mvpolyPolyDef_1254.commutes r
      simp only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply] at h
      simp [h]
    · intro i
      fin_cases i
      · simp [poly_eq_lem_148]
      · simp [mvpoly_poly_deg_eq_lem]
  exact RingHom.congr_fun this Q

theorem finrank_tot_deg_eq_of_mvpoly_poly_lem {L : Type} [Field L] [Algebra ℂ L] (Φ : MvPolynomial (Fin 2) ℂ)
    (hirr : Irreducible Φ)
    (hinf : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree = Φ.totalDegree)
    (x y : L) (hx : Transcendental ℂ x) (hxy : ℂ⟮x, y⟯ = ⊤) (h0 : aeval ![x, y] Φ = 0) :
    finrank ℂ⟮x⟯ L = Φ.totalDegree := by
  have h_nat_deg_hyp_56 : degreeOf 1 Φ = Φ.totalDegree :=
    le_antisymm (degreeOf_le_totalDegree _ _) (hinf ▸ poly_deg_le_of_mvpoly_lem Φ)
  set Ψ := mvpolyPolyDef_1254 Φ with hΨ
  have h_step_hyp_34838 : Ψ.natDegree = Φ.totalDegree := by rw [hΨ, deg_nat_deg_eq_of_mvpoly_poly_lem, h_nat_deg_hyp_56]
  obtain ⟨c, hc⟩ := poly_coeff_eq_of_mvpoly_lem_36 Φ h_nat_deg_hyp_56.ge
  have hlc : Ψ.leadingCoeff = Polynomial.C c := by
    rw [Polynomial.leadingCoeff, h_step_hyp_34838, ← h_nat_deg_hyp_56]; exact hc
  have h_irred_hyp_72 : Irreducible Ψ := (MulEquiv.irreducible_iff mvpolyPolyDef_1254).2 hirr
  have hc0 : c ≠ 0 := by
    intro h
    apply h_irred_hyp_72.ne_zero
    rw [← Polynomial.leadingCoeff_eq_zero, hlc, h, Polynomial.C_0]
  set h_poly_eq_hyp_8 := Polynomial.C (Polynomial.C c⁻¹) * Ψ with h_mono_hyp_14
  have h_step_hyp_18768 : h_poly_eq_hyp_8.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    (by rw [hlc, ← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1])
  have h_irred_hyp_66 : Irreducible h_poly_eq_hyp_8 := (irreducible_isUnit_mul
    (Polynomial.isUnit_C.2 (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2
        (inv_ne_zero hc0))))).2 h_irred_hyp_72
  have hG : Irreducible (h_poly_eq_hyp_8.map (algebraMap (Polynomial ℂ) (RatFunc ℂ))) :=
    (h_step_hyp_18768.irreducible_iff_irreducible_map_fraction_map).1 h_irred_hyp_66
  set φ := RatFunc.algEquivOfTranscendental x hx
  set P := (h_poly_eq_hyp_8.map (algebraMap (Polynomial ℂ) (RatFunc ℂ))).map φ.toRingEquiv.toRingHom with hP
  have hPirr : Irreducible P :=
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv φ.toRingEquiv)).2 hG
  have h_step_hyp_51942 : P.Monic := (h_step_hyp_18768.map _).map _
  have hPdeg : P.natDegree = Φ.totalDegree := by
    rw [(h_step_hyp_18768.map _).natDegree_map, h_step_hyp_18768.natDegree_map, h_mono_hyp_14,
      Polynomial.natDegree_C_mul (Polynomial.C_ne_zero.2 (inv_ne_zero hc0)), h_step_hyp_34838]
  have h_step_hyp_38010 : Polynomial.aeval y P = 0 := by
    have hg : (algebraMap ℂ⟮x⟯ L).comp ((φ.toRingEquiv.toRingHom).comp
        (algebraMap (Polynomial ℂ) (RatFunc ℂ))) =
        (Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] L).toRingHom := by
      refine RingHom.ext fun r => ?_
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, AlgEquiv.coe_ringEquiv, φ, RatFunc.algEquivOfTranscendental_algebraMap]
      simp
    rw [hP, Polynomial.map_map, Polynomial.aeval_def, Polynomial.eval₂_map, hg, h_mono_hyp_14,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, hΨ, poly_eq_of_mvpoly_lem_104, h0, mul_zero]
  have artin_galois_exists_of_submodule_matrix_lem : P = minpoly ℂ⟮x⟯ y := minpoly.eq_of_irreducible_of_monic hPirr h_step_hyp_38010 h_step_hyp_51942
  have hint : IsIntegral ℂ⟮x⟯ y := ⟨P, h_step_hyp_51942, h_step_hyp_38010⟩
  have htop : IntermediateField.adjoin ℂ⟮x⟯ {y} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ ℂ⟮x, y⟯ := by rw [hxy]; trivial
    have hle := IntermediateField.adjoin_le_subfield ℂ {x, y}
      (K := (IntermediateField.adjoin ℂ⟮x⟯ {y}).toSubfield) ?_ ?_
    · exact hle hz
    · rintro _ ⟨c, rfl⟩
      exact (IntermediateField.adjoin ℂ⟮x⟯ {y}).algebraMap_mem ⟨algebraMap ℂ L c,
        ℂ⟮x⟯.algebraMap_mem c⟩
    · intro w hw
      rcases hw with h | h
      · rw [h]; exact (IntermediateField.adjoin ℂ⟮x⟯ {y}).algebraMap_mem (AdjoinSimple.gen ℂ x)
      · rw [Set.mem_singleton_iff.mp h]; exact IntermediateField.subset_adjoin _ _ rfl
  rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hint, ← artin_galois_exists_of_submodule_matrix_lem,
    hPdeg]

theorem poly_nat_deg_iff_of_mvpoly_lem (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : CoreArithmeticNs230 n c f Φ L x y) :
    ∃ T : Finset (Valuation L Γ), (∀ v, v ∈ T ↔ IsMvpolyPolyExistsPred78 v ∧ v (Polynomial.aeval x f) < 1) ∧
      (∀ v ∈ T, 1 ≤ IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f))) ∧
      ∑ v ∈ T, (IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f))).toNat = Φ.totalDegree * f.natDegree := by
  obtain ⟨hL, hx, hxy, h_step_hyp_7622, -⟩ := hP.field
  have hrank : finrank ℂ⟮x⟯ L = Φ.totalDegree :=
    finrank_tot_deg_eq_of_mvpoly_poly_lem Φ hP.complex_analytic_eq_zero_of_mvpoly_poly_lem_12.1 (hP.inf _ rfl).1 x y hx hxy h_step_hyp_7622
  set polynomial_rings_eq_lem_3538 := f.map (Int.castRingHom ℂ) with hfC
  have hfx : Polynomial.aeval x f = Polynomial.aeval x polynomial_rings_eq_lem_3538 := by
    rw [hfC, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
  have hsep : polynomial_rings_eq_lem_3538.Separable := by
    have h := hP.cover.1.1.map (f := algebraMap ℚ ℂ)
    rwa [Polynomial.map_map, show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ
      from RingHom.ext_int _ _] at h
  have core_arithmetic_eq_zero_lem_46 : polynomial_rings_eq_lem_3538 ≠ 0 := fun h => Polynomial.not_separable_zero (h ▸ hsep)
  have hnd : polynomial_rings_eq_lem_3538.roots.Nodup := Polynomial.nodup_roots hsep
  set S := polynomial_rings_eq_lem_3538.roots.toFinset with hS
  have hcard : S.card = f.natDegree := by
    rw [hS, Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree, hfC,
      Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective]
  have mvpoly_poly_tot_deg_le_lem_206 : polynomial_rings_eq_lem_3538 = Polynomial.C polynomial_rings_eq_lem_3538.leadingCoeff * ∏ a ∈ S, (Polynomial.X - Polynomial.C a) := by
    conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (p := polynomial_rings_eq_lem_3538) IsAlgClosed.card_roots_eq_natDegree]
    rw [Finset.prod_eq_multiset_prod, hS, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]
  have hfv : ∀ v : Valuation L Γ, Place ℂ v →
      v (Polynomial.aeval x f) = ∏ a ∈ S, v (x - algebraMap ℂ L a) := by
    intro v core_arithmetic_eq_lem_15176
    rw [hfx, mvpoly_poly_tot_deg_le_lem_206, map_mul, Polynomial.aeval_C, map_mul,
      polynomial_rings_eq_lem_1194 v core_arithmetic_eq_lem_15176 _ (Polynomial.leadingCoeff_ne_zero.2 core_arithmetic_eq_zero_lem_46), one_mul, map_prod, map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  have hA : ∀ a : ℂ, ∃ T : Finset (Valuation L Γ),
      (∀ v, v ∈ T ↔ IsMvpolyPolyExistsPred78 v ∧ v (x - algebraMap ℂ L a) < 1) ∧
      ∑ v ∈ T, (IsPolynomialRingsIffPred48 (v (x - algebraMap ℂ L a))).toNat = finrank ℂ⟮x⟯ L :=
    fun a => (finrank_sum_iff_lem_4 hL x hx a).2
  choose IdealIdealStruct h_step_hyp_6192 using hA
  have matrix_linear_le_lem_796 : ∀ a b : ℂ, a ≠ b → ∀ v : Valuation L Γ, Place ℂ v →
      v (x - algebraMap ℂ L a) < 1 → v (x - algebraMap ℂ L b) = 1 := by
    intro a b hab v core_arithmetic_eq_lem_15176 h
    have hc := polynomial_rings_eq_lem_1194 v core_arithmetic_eq_lem_15176 (a - b) (sub_ne_zero.2 hab)
    have e : x - algebraMap ℂ L b = algebraMap ℂ L (a - b) + (x - algebraMap ℂ L a) := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hc]; exact h), hc]
  have h_mem_hyp_3022 : ∀ a ∈ S, ∀ v ∈ IdealIdealStruct a, v (Polynomial.aeval x f) = v (x - algebraMap ℂ L a) := by
    intro a ha v core_arithmetic_eq_lem_15176
    obtain ⟨h_card_hyp_180, hva⟩ := ((h_step_hyp_6192 a).1 v).1 core_arithmetic_eq_lem_15176
    rw [hfv v h_card_hyp_180.1, ← Finset.mul_prod_erase S _ ha, Finset.prod_eq_one, mul_one]
    intro b hb
    exact matrix_linear_le_lem_796 a b (Finset.ne_of_mem_erase hb).symm v h_card_hyp_180.1 hva
  have hmem : ∀ v, v ∈ S.biUnion IdealIdealStruct ↔ IsMvpolyPolyExistsPred78 v ∧ v (Polynomial.aeval x f) < 1 := by
    intro v
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, core_arithmetic_eq_lem_15176⟩
      refine ⟨(((h_step_hyp_6192 a).1 v).1 core_arithmetic_eq_lem_15176).1, ?_⟩
      rw [h_mem_hyp_3022 a ha v core_arithmetic_eq_lem_15176]
      exact (((h_step_hyp_6192 a).1 v).1 core_arithmetic_eq_lem_15176).2
    · rintro ⟨h_card_hyp_180, hlt⟩
      rw [hfv v h_card_hyp_180.1] at hlt
      by_contra hno
      simp only [not_exists, not_and] at hno
      have h1 : 1 ≤ ∏ a ∈ S, v (x - algebraMap ℂ L a) := Finset.one_le_prod fun a ha =>
        not_lt.1 fun h => hno a ha (((h_step_hyp_6192 a).1 v).2 ⟨h_card_hyp_180, h⟩)
      exact absurd hlt (not_lt.2 h1)
  have hdisj : (S : Set ℂ).PairwiseDisjoint IdealIdealStruct := by
    intro a _ b _ coeff_ne_zero_of_val_lem
    refine Finset.disjoint_left.2 fun v core_arithmetic_eq_lem_15176 hv' => ?_
    obtain ⟨h_card_hyp_180, hva⟩ := ((h_step_hyp_6192 a).1 v).1 core_arithmetic_eq_lem_15176
    exact (((h_step_hyp_6192 b).1 v).1 hv').2.ne (matrix_linear_le_lem_796 a b coeff_ne_zero_of_val_lem v h_card_hyp_180.1 hva)
  refine ⟨S.biUnion IdealIdealStruct, hmem, fun v core_arithmetic_eq_lem_15176 => ?_, ?_⟩
  · obtain ⟨h_card_hyp_180, hlt⟩ := (hmem v).1 core_arithmetic_eq_lem_15176
    have coeff_ne_zero_of_val_lem : v (Polynomial.aeval x f) ≠ 0 := by
      rw [Ne, Valuation.zero_iff, hfx]
      exact fun h => hx ⟨polynomial_rings_eq_lem_3538, core_arithmetic_eq_zero_lem_46, h⟩
    have := (polynomial_rings_iff_lem_128 _ coeff_ne_zero_of_val_lem (h_card_hyp_180.1.1 _)).1 hlt
    omega
  · rw [Finset.sum_biUnion hdisj]
    have hq : ∀ a ∈ S, ∑ v ∈ IdealIdealStruct a, (IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f))).toNat =
        finrank ℂ⟮x⟯ L := by
      intro a ha
      rw [← (h_step_hyp_6192 a).2]
      exact Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => by rw [h_mem_hyp_3022 a ha v core_arithmetic_eq_lem_15176]
    rw [Finset.sum_congr rfl hq, Finset.sum_const, smul_eq_mul, hcard, hrank, mul_comm]

def polynomialRingsDef_248 (n : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem polynomial_rings_eq_lem_6818 (γ : Γ) (h0 : γ ≠ 0) (hl : matrixLinearDef_900 γ = 0) : γ = polynomialRingsDef_248 (IsPolynomialRingsIffPred48 γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  unfold matrixLinearDef_900 at hl
  unfold IsPolynomialRingsIffPred48 polynomialRingsDef_248
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg] at hl ⊢
  congr 1
  rw [← hl]
  rfl

theorem polynomial_rings_iff_lem_304 (a b : ℤ) : polynomialRingsDef_248 a ≤ polynomialRingsDef_248 b ↔ b ≤ a := by
  unfold polynomialRingsDef_248
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem polynomial_rings_eq_lem_5918 (a b : ℤ) :
    polynomialRingsDef_248 a * polynomialRingsDef_248 b = polynomialRingsDef_248 (a + b) := by
  unfold polynomialRingsDef_248
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  apply ofLex.injective
  simp
  try ring

theorem polynomial_rings_eq_lem_1562 : polynomialRingsDef_248 0 = 1 := by
  unfold polynomialRingsDef_248
  simp
  rfl

theorem abs_ne_zero_lem_320 (k : ℕ) : polynomialRingsDef_248 1 ^ k = polynomialRingsDef_248 k := by
  induction k with
  | zero => simp [polynomial_rings_eq_lem_1562]
  | succ k ih => rw [pow_succ, ih, polynomial_rings_eq_lem_5918]; push_cast; rfl

theorem polynomial_rings_eq_lem_2118 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (core_arithmetic_eq_lem_15176 : Place ℂ v)
    (x : L) (hx : x ≠ 0) : v x = polynomialRingsDef_248 (IsPolynomialRingsIffPred48 (v x)) :=
  polynomial_rings_eq_lem_6818 _ ((Valuation.ne_zero_iff v).mpr hx) (core_arithmetic_eq_lem_15176.1 x)

theorem polynomial_rings_eq_lem_4256 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (core_arithmetic_eq_lem_15176 : Place ℂ v)
    (c : ℂ) (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 := by
  rw [polynomial_rings_eq_lem_2118 v core_arithmetic_eq_lem_15176 _ ((map_ne_zero (algebraMap ℂ L)).mpr hc), core_arithmetic_eq_lem_15176.2 c, polynomial_rings_eq_lem_1562]

theorem polynomial_rings_le_lem_794 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (core_arithmetic_eq_lem_15176 : Place ℂ v) (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [polynomial_rings_eq_lem_4256 v core_arithmetic_eq_lem_15176 c hc]

theorem polynomial_rings_ne_zero_lem_178 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (core_arithmetic_eq_lem_15176 : Place ℂ v)
    (π : L) (hπ : IsPolynomialRingsIffPred48 (v π) = 1) : π ≠ 0 ∧ v π = polynomialRingsDef_248 1 := by
  have h0 : π ≠ 0 := by
    rintro rfl
    simp [IsPolynomialRingsIffPred48] at hπ
  exact ⟨h0, by rw [polynomial_rings_eq_lem_2118 v core_arithmetic_eq_lem_15176 π h0, hπ]⟩

theorem polynomial_rings_le_lem_1482 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (core_arithmetic_eq_lem_15176 : Place ℂ v)
    (π : L) (hπ : IsPolynomialRingsIffPred48 (v π) = 1) (x : L) (hx : v x < 1) : v x ≤ v π := by
  by_cases h0 : x = 0
  · simp [h0]
  obtain ⟨n, hn⟩ : ∃ n, v x = polynomialRingsDef_248 n := ⟨_, polynomial_rings_eq_lem_2118 v core_arithmetic_eq_lem_15176 x h0⟩
  rw [(polynomial_rings_ne_zero_lem_178 v core_arithmetic_eq_lem_15176 π hπ).2, hn, polynomial_rings_iff_lem_304]
  rw [hn, ← polynomial_rings_eq_lem_1562] at hx
  have : ¬ n ≤ 0 := fun h => (not_le.mpr hx) ((polynomial_rings_iff_lem_304 _ _).mpr h)
  omega

theorem polynomial_rings_le_lem_400 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (core_arithmetic_eq_lem_15176 : Place ℂ v)
    (π : L) (hπ : IsPolynomialRingsIffPred48 (v π) = 1) (x : L) (hx : x ≠ 0) : ∃ c : ℕ, v π ^ c ≤ v x := by
  obtain ⟨n, hn⟩ : ∃ n, v x = polynomialRingsDef_248 n := ⟨_, polynomial_rings_eq_lem_2118 v core_arithmetic_eq_lem_15176 x hx⟩
  refine ⟨n.toNat, ?_⟩
  rw [(polynomial_rings_ne_zero_lem_178 v core_arithmetic_eq_lem_15176 π hπ).2, abs_ne_zero_lem_320, hn, polynomial_rings_iff_lem_304]
  omega

theorem polynomial_rings_le_lem_1002 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (core_arithmetic_eq_lem_15176 : Place ℂ v) (π : L) (hπ : IsPolynomialRingsIffPred48 (v π) = 1) (a b : ℕ) (hab : a ≤ b) :
    v π ^ b ≤ v π ^ a := by
  rw [(polynomial_rings_ne_zero_lem_178 v core_arithmetic_eq_lem_15176 π hπ).2, abs_ne_zero_lem_320, abs_ne_zero_lem_320, polynomial_rings_iff_lem_304]
  exact_mod_cast hab

theorem polynomial_rings_lt_lem_54 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (core_arithmetic_eq_lem_15176 : Place ℂ v) (π : L) (hπ : IsPolynomialRingsIffPred48 (v π) = 1) : v π < 1 := by
  rw [(polynomial_rings_ne_zero_lem_178 v core_arithmetic_eq_lem_15176 π hπ).2, ← polynomial_rings_eq_lem_1562]
  refine lt_of_le_of_ne ((polynomial_rings_iff_lem_304 _ _).mpr (by norm_num)) (fun e => ?_)
  have := (polynomial_rings_iff_lem_304 0 1).mp e.ge
  omega

def polynomialRingsDef_748 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (core_arithmetic_eq_lem_15176 : Place ℂ v) :
    Subalgebra ℂ L where
  carrier := {x | v x ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    exact mul_le_one' ha hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (v.map_add a b).trans (max_le ha hb)
  zero_mem' := by simp
  algebraMap_mem' c := polynomial_rings_le_lem_794 v core_arithmetic_eq_lem_15176 c

theorem poly_le_lem_60 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (core_arithmetic_eq_lem_15176 : Place ℂ v) (x : L) (hx : v x ≤ 1) (g : Polynomial ℂ) :
    v (Polynomial.aeval x g) ≤ 1 := by
  have h := (Polynomial.aeval (⟨x, hx⟩ : polynomialRingsDef_748 v core_arithmetic_eq_lem_15176) g).2
  have e : ((Polynomial.aeval (⟨x, hx⟩ : polynomialRingsDef_748 v core_arithmetic_eq_lem_15176) g : polynomialRingsDef_748 v core_arithmetic_eq_lem_15176) : L) =
      Polynomial.aeval x g :=
    (Polynomial.aeval_algHom_apply (polynomialRingsDef_748 v core_arithmetic_eq_lem_15176).val _ g).symm
  rw [← e]
  exact h

def polyDef_82 {A : Type} [CommRing A] [Algebra ℂ A] (p0 y : A) :
    Polynomial (Polynomial ℂ) →+* A :=
  Polynomial.eval₂RingHom (Polynomial.aeval p0).toRingHom y

theorem poly_eq_lem_176 {A : Type} [CommRing A] [Algebra ℂ A] (p0 y : A) (g : Polynomial ℂ) :
    polyDef_82 p0 y (Polynomial.C g) = Polynomial.aeval p0 g := by
  simp [polyDef_82]

theorem polynomial_rings_eq_of_poly_lem_6 {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) (p0 y : A) (P : Polynomial (Polynomial ℂ)) :
    φ (polyDef_82 p0 y P) = polyDef_82 (φ p0) (φ y) P := by
  show φ.toRingHom (Polynomial.eval₂ (Polynomial.aeval p0).toRingHom y P) =
    Polynomial.eval₂ (Polynomial.aeval (φ p0)).toRingHom (φ y) P
  rw [Polynomial.hom_eval₂]
  congr 1
  apply Polynomial.ringHom_ext
  · intro q
    simp
  · simp

theorem polynomial_rings_le_of_poly_lem_2 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (core_arithmetic_eq_lem_15176 : Place ℂ v) (x y : L) (hx : v x ≤ 1) (hy : v y ≤ 1) (P : Polynomial (Polynomial ℂ)) :
    v (polyDef_82 x y P) ≤ 1 := by
  have h := (polyDef_82 (⟨x, hx⟩ : polynomialRingsDef_748 v core_arithmetic_eq_lem_15176) ⟨y, hy⟩ P).2
  have e := polynomial_rings_eq_of_poly_lem_6 (polynomialRingsDef_748 v core_arithmetic_eq_lem_15176).val ⟨x, hx⟩ ⟨y, hy⟩ P
  have e2 : polyDef_82 x y P =
      ((polyDef_82 (⟨x, hx⟩ : polynomialRingsDef_748 v core_arithmetic_eq_lem_15176) ⟨y, hy⟩ P : polynomialRingsDef_748 v core_arithmetic_eq_lem_15176) : L) :=
    e.symm
  rw [e2]
  exact h

theorem polynomial_rings_le_of_poly_lem_6 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (core_arithmetic_eq_lem_15176 : Place ℂ v) (p0 x y : L) (hp : v p0 ≤ 1) (hx : v x ≤ 1) (hy : v y ≤ 1)
    (P : Polynomial (Polynomial ℂ)) :
    v (polyDef_82 p0 x P - polyDef_82 p0 y P) ≤ v (x - y) := by
  set O := polynomialRingsDef_748 v core_arithmetic_eq_lem_15176
  let f : Polynomial ℂ →+* O := (Polynomial.aeval (⟨p0, hp⟩ : O)).toRingHom
  obtain ⟨k, hk⟩ := Polynomial.sub_dvd_eval_sub (⟨x, hx⟩ : O) ⟨y, hy⟩ (P.map f)
  have e : ∀ z : O, polyDef_82 p0 (z : L) P = (((P.map f).eval z : O) : L) := by
    intro z
    have := polynomial_rings_eq_of_poly_lem_6 O.val ⟨p0, hp⟩ z P
    rw [← Polynomial.eval₂_eq_eval_map]
    exact this.symm
  have e1 := e ⟨x, hx⟩
  have e2 := e ⟨y, hy⟩
  simp only at e1 e2
  rw [e1, e2, ← Subalgebra.coe_sub, hk, Subalgebra.coe_mul, map_mul]
  exact mul_le_of_le_one_right' k.2

theorem poly_le_lem_48 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (core_arithmetic_eq_lem_15176 : Place ℂ v) (π : L) (hπ : IsPolynomialRingsIffPred48 (v π) = 1)
    (hres : ∀ w, v w ≤ 1 → ∃ c : ℂ, v (w - algebraMap ℂ L c) < 1) (N : ℕ) :
    ∀ w, v w ≤ 1 → ∃ U : Polynomial ℂ, v (w - Polynomial.aeval π U) ≤ v π ^ N := by
  obtain ⟨nat_deg_lt_fld_2, -⟩ := polynomial_rings_ne_zero_lem_178 v core_arithmetic_eq_lem_15176 π hπ
  have hpos : 0 < v π := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr nat_deg_lt_fld_2)
  induction N with
  | zero =>
    intro w hw
    exact ⟨0, by simpa using hw⟩
  | succ N ih =>
    intro w hw
    obtain ⟨g, hg⟩ := hres w hw
    have hle := polynomial_rings_le_lem_1482 v core_arithmetic_eq_lem_15176 π hπ _ hg
    have h_mem_hyp_3690 : π * ((w - algebraMap ℂ L g) / π) = w - algebraMap ℂ L g := by
      field_simp
    have hw' : v ((w - algebraMap ℂ L g) / π) ≤ 1 := by
      rw [← mul_le_mul_iff_right₀ hpos, ← map_mul, h_mem_hyp_3690, mul_one]
      exact hle
    obtain ⟨U, hU⟩ := ih _ hw'
    refine ⟨Polynomial.C g + Polynomial.X * U, ?_⟩
    have e : w - Polynomial.aeval π (Polynomial.C g + Polynomial.X * U) =
        π * ((w - algebraMap ℂ L g) / π - Polynomial.aeval π U) := by
      rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_sub, h_mem_hyp_3690]
      ring
    rw [e, map_mul, pow_succ']
    exact mul_le_mul' le_rfl hU

theorem poly_deriv_le_lem_2 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (core_arithmetic_eq_lem_15176 : Place ℂ v) (π : L) (hπ : IsPolynomialRingsIffPred48 (v π) = 1) :
    ∀ N : ℕ, ∀ G : Polynomial ℂ, v (Polynomial.aeval π G) ≤ v π ^ (N + 1) →
      v (Polynomial.aeval π (Polynomial.derivative G)) ≤ v π ^ N := by
  obtain ⟨nat_deg_lt_fld_2, -⟩ := polynomial_rings_ne_zero_lem_178 v core_arithmetic_eq_lem_15176 π hπ
  have hpos : 0 < v π := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr nat_deg_lt_fld_2)
  have hϖ := polynomial_rings_lt_lem_54 v core_arithmetic_eq_lem_15176 π hπ
  have hint : ∀ G : Polynomial ℂ, v (Polynomial.aeval π G) ≤ 1 :=
    fun G => poly_le_lem_60 v core_arithmetic_eq_lem_15176 π (le_of_lt hϖ) G
  intro N
  induction N with
  | zero =>
    intro G _
    simpa using hint _
  | succ n ih =>
    intro G hG
    have h_exists_hyp_268 := Polynomial.X_mul_divX_add G
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : Polynomial.aeval π G =
        π * Polynomial.aeval π G.divX + algebraMap ℂ L (G.coeff 0) := by
      conv_lhs => rw [← h_exists_hyp_268]
      rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    have diff_deriv_eq_lem_12 : Polynomial.derivative G =
        G.divX + Polynomial.X * Polynomial.derivative G.divX := by
      conv_lhs => rw [← h_exists_hyp_268]
      simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X,
        Polynomial.derivative_C, one_mul, add_zero]
    have h_ne_zero_hyp_852 : v π ^ (n + 1 + 1) ≤ v π := by
      simpa using polynomial_rings_le_lem_1002 v core_arithmetic_eq_lem_15176 π hπ 1 (n + 1 + 1) (by omega)
    have h0 : G.coeff 0 = 0 := by
      by_contra hc
      have e : algebraMap ℂ L (G.coeff 0) =
          Polynomial.aeval π G - π * Polynomial.aeval π G.divX := by
        rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
        ring
      have h1 : v (algebraMap ℂ L (G.coeff 0)) < 1 := by
        rw [e]
        refine lt_of_le_of_lt (v.map_sub _ _) (max_lt (lt_of_le_of_lt (hG.trans h_ne_zero_hyp_852) hϖ) ?_)
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hint _)) hϖ
      rw [polynomial_rings_eq_lem_4256 v core_arithmetic_eq_lem_15176 _ hc] at h1
      exact lt_irrefl _ h1
    have h1 : v (Polynomial.aeval π G.divX) ≤ v π ^ (n + 1) := by
      rw [← mul_le_mul_iff_right₀ hpos, ← map_mul, ← pow_succ']
      have e : π * Polynomial.aeval π G.divX = Polynomial.aeval π G := by
        rw [matrix_linear_eq_of_mvpoly_poly_lem_12, h0, map_zero, add_zero]
      rw [e]
      exact hG
    have h2 := ih G.divX h1
    rw [diff_deriv_eq_lem_12, map_add, map_mul, Polynomial.aeval_X]
    refine (v.map_add _ _).trans (max_le h1 ?_)
    rw [map_mul, pow_succ']
    exact mul_le_mul' le_rfl h2

theorem poly_deriv_eq_lem_88 (P : Polynomial (Polynomial ℂ)) :
    ∃ P' : Polynomial (Polynomial ℂ), ∀ (A : Type) [CommRing A] [Algebra ℂ A]
      (δ : Derivation ℂ A A) (p0 y : A),
      δ (polyDef_82 p0 y P) = polyDef_82 p0 y P' * δ p0 +
        polyDef_82 p0 y (Polynomial.derivative P) * δ y := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    refine ⟨p' + q', ?_⟩
    intro A _ _ δ p0 y
    rw [map_add, map_add, Polynomial.derivative_add, map_add, map_add, hp' A δ p0 y,
      hq' A δ p0 y]
    ring
  | monomial n a =>
    refine ⟨Polynomial.monomial n (Polynomial.derivative a), ?_⟩
    intro A _ _ δ p0 y
    simp only [polyDef_82, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Polynomial.derivative_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

theorem poly_exists_lem_12 {L : Type} [Field L] [Algebra ℂ L] (π : L)
    (p : Polynomial ℂ⟮π⟯) : ∃ (P : Polynomial (Polynomial ℂ)) (s : Polynomial ℂ),
      Polynomial.aeval π s ≠ 0 ∧ P.map (Polynomial.aeval π).toRingHom =
        Polynomial.C (Polynomial.aeval π s) * p.map (algebraMap ℂ⟮π⟯ L) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨PolynomialRingsNs244, s1, hs1, e1⟩ := hp
    obtain ⟨BinaryPolynomial, s2, det_eq_lem_132, e2⟩ := hq
    refine ⟨Polynomial.C s2 * PolynomialRingsNs244 + Polynomial.C s1 * BinaryPolynomial, s1 * s2, by simp [hs1, det_eq_lem_132], ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, e1, e2, map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring
  | monomial n c =>
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ (c : L)).mp c.2
    by_cases hs : Polynomial.aeval π s = 0
    · have hc : c = 0 := by
        apply Subtype.ext
        simp [hrs, hs]
      refine ⟨0, 1, by simp, ?_⟩
      simp [hc]
    · refine ⟨Polynomial.monomial n r, s, hs, ?_⟩
      simp only [Polynomial.map_monomial, Polynomial.C_mul_monomial]
      congr 1
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IntermediateField.algebraMap_apply, hrs]
      field_simp

theorem poly_deriv_ne_zero_lem_6 {L : Type} [Field L] [Algebra ℂ L] (π : L) (hπ : Transcendental ℂ π)
    (hfin : FiniteDimensional ℂ⟮π⟯ L) (u : L) :
    ∃ P : Polynomial (Polynomial ℂ), polyDef_82 π u P = 0 ∧
      polyDef_82 π u (Polynomial.derivative P) ≠ 0 := by
  have hex : ∃ n, ∃ P : Polynomial (Polynomial ℂ),
      P ≠ 0 ∧ polyDef_82 π u P = 0 ∧ P.natDegree = n := by
    obtain ⟨p, hp0, hpu⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℂ⟮π⟯) u
    obtain ⟨P, s, hs, hP⟩ := poly_exists_lem_12 π p
    refine ⟨P.natDegree, P, ?_, ?_, rfl⟩
    · rintro rfl
      rw [Polynomial.map_zero] at hP
      rcases mul_eq_zero.mp hP.symm with h | h
      · exact hs (Polynomial.C_eq_zero.mp h)
      · exact hp0 (Polynomial.map_injective _ (algebraMap ℂ⟮π⟯ L).injective (by simpa using h))
    · have e : polyDef_82 π u P = (P.map (Polynomial.aeval π).toRingHom).eval u := by
        simp only [polyDef_82, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_eval_map]
      rw [e, hP, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_algebraMap, hpu,
        mul_zero]
  classical
  obtain ⟨P, hP0, h_val_hyp_196, h_mem_hyp_3346⟩ := Nat.find_spec hex
  refine ⟨P, h_val_hyp_196, fun hd => ?_⟩
  have core_arithmetic_le_lem_1142 : P.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, poly_eq_lem_176] at h_val_hyp_196
    apply hπ
    refine ⟨P.coeff 0, ?_, h_val_hyp_196⟩
    intro hc
    apply hP0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
  have core_arithmetic_exists_lem_828 : Polynomial.derivative P ≠ 0 :=
    fun h => core_arithmetic_le_lem_1142 (Polynomial.derivative_eq_zero.mp h)
  have hlt : (Polynomial.derivative P).natDegree < Nat.find hex := by
    rw [← h_mem_hyp_3346]
    exact Polynomial.natDegree_derivative_lt core_arithmetic_le_lem_1142
  exact Nat.find_min hex hlt ⟨_, core_arithmetic_exists_lem_828, hd, rfl⟩

theorem polynomial_rings_le_lem_1732 {L : Type} [Field L] [Algebra ℂ L] (hL : MatrixLinearNs232 ℂ L) (v : Valuation L Γ)
    (core_arithmetic_eq_lem_15176 : IsMvpolyPolyExistsPred78 v) (π : L) (hπ : IsPolynomialRingsIffPred48 (v π) = 1) (D : Derivation ℂ L L) (u : L) (hu : v u ≤ 1) :
    v (D u) ≤ v (D π) := by
  have matrix_linear_eq_lem_8968 : Place ℂ v := core_arithmetic_eq_lem_15176.1
  have hϖ := polynomial_rings_lt_lem_54 v matrix_linear_eq_lem_8968 π hπ
  have h_step_hyp_15080 : v π ≤ 1 := le_of_lt hϖ
  have h_ne_zero_hyp_1270 : Transcendental ℂ π := by
    intro halg
    obtain ⟨c, hc⟩ := hL.2 π halg
    have := matrix_linear_eq_lem_8968.2 c
    rw [hc, hπ] at this
    exact one_ne_zero this
  have hfin : FiniteDimensional ℂ⟮π⟯ L := (finrank_sum_iff_lem_4 hL π h_ne_zero_hyp_1270 0).1
  have hres : ∀ w, v w ≤ 1 → ∃ c : ℂ, v (w - algebraMap ℂ L c) < 1 := fun w hw =>
    polynomial_rings_lt_lem_272 v (fun c hc => polynomial_rings_eq_lem_4256 v matrix_linear_eq_lem_8968 c hc) h_ne_zero_hyp_1270 hϖ hw
  obtain ⟨P, hP0, h_eq_hyp_4996⟩ := poly_deriv_ne_zero_lem_6 π h_ne_zero_hyp_1270 hfin u
  obtain ⟨c, hc⟩ := polynomial_rings_le_lem_400 v matrix_linear_eq_lem_8968 π hπ _ h_eq_hyp_4996
  obtain ⟨U, hU⟩ := poly_le_lem_48 v matrix_linear_eq_lem_8968 π hπ hres (c + 1) u hu
  obtain ⟨P', hP'⟩ := poly_deriv_eq_lem_88 P
  have hLc := hP' L D π u
  rw [hP0, map_zero] at hLc
  have hBc := hP' (Polynomial ℂ) Polynomial.derivative' Polynomial.X U
  simp only [Polynomial.derivative'_apply, Polynomial.derivative_X, mul_one] at hBc
  have h_mem_hyp_2146 : v (Polynomial.aeval π U) ≤ 1 := poly_le_lem_60 v matrix_linear_eq_lem_8968 π h_step_hyp_15080 U
  have h_poly_hyp_64 : ∀ R, Polynomial.aeval π (polyDef_82 Polynomial.X U R) =
      polyDef_82 π (Polynomial.aeval π U) R := by
    intro R
    have := polynomial_rings_eq_of_poly_lem_6 (Polynomial.aeval π : Polynomial ℂ →ₐ[ℂ] L) Polynomial.X U R
    rwa [Polynomial.aeval_X] at this
  have hQ : v (Polynomial.aeval π (polyDef_82 Polynomial.X U P)) ≤ v π ^ (c + 1) := by
    rw [h_poly_hyp_64, ← sub_zero (polyDef_82 π (Polynomial.aeval π U) P), ← hP0]
    refine (polynomial_rings_le_of_poly_lem_6 v matrix_linear_eq_lem_8968 π _ u h_step_hyp_15080 h_mem_hyp_2146 hu P).trans ?_
    rw [Valuation.map_sub_swap]
    exact hU
  have h_step_hyp_3190 := poly_deriv_le_lem_2 v matrix_linear_eq_lem_8968 π hπ c _ hQ
  rw [hBc, map_add, map_mul, h_poly_hyp_64, h_poly_hyp_64] at h_step_hyp_3190
  have hs : v (Polynomial.aeval π (Polynomial.derivative U)) ≤ 1 :=
    poly_le_lem_60 v matrix_linear_eq_lem_8968 π h_step_hyp_15080 _
  have ha := polynomial_rings_le_of_poly_lem_6 v matrix_linear_eq_lem_8968 π u _ h_step_hyp_15080 hu h_mem_hyp_2146 P'
  have hb := polynomial_rings_le_of_poly_lem_6 v matrix_linear_eq_lem_8968 π u _ h_step_hyp_15080 hu h_mem_hyp_2146 (Polynomial.derivative P)
  have deriv_coeff_nat_deg_le_lem_6 : v π ^ (c + 1) ≤ v π ^ c := polynomial_rings_le_lem_1002 v matrix_linear_eq_lem_8968 π hπ _ _ (by omega)
  set s := Polynomial.aeval π (Polynomial.derivative U)
  set a := polyDef_82 π u P'
  set b := polyDef_82 π u (Polynomial.derivative P)
  set a' := polyDef_82 π (Polynomial.aeval π U) P'
  set b' := polyDef_82 π (Polynomial.aeval π U) (Polynomial.derivative P)
  have hr : v (a + b * s) ≤ v π ^ c := by
    have e : a + b * s = (a - a') + (b - b') * s + (a' + b' * s) := by ring
    rw [e]
    refine (v.map_add _ _).trans (max_le ((v.map_add _ _).trans (max_le ?_ ?_)) h_step_hyp_3190)
    · exact (ha.trans hU).trans deriv_coeff_nat_deg_le_lem_6
    · rw [map_mul]
      exact (mul_le_of_le_one_right' hs).trans ((hb.trans hU).trans deriv_coeff_nat_deg_le_lem_6)
  have polynomial_rings_eq_lem_496 : b ≠ 0 := h_eq_hyp_4996
  have e1 : b * ((a + b * s) / b) = a + b * s := by field_simp
  have h_eq_hyp_322 : D u = (s - (a + b * s) / b) * D π := by
    apply mul_left_cancel₀ polynomial_rings_eq_lem_496
    linear_combination (-1 : L) * hLc + D π * e1
  rw [h_eq_hyp_322, map_mul]
  refine mul_le_of_le_one_left' ?_
  refine (v.map_sub _ _).trans (max_le hs ?_)
  have hvb : 0 < v b := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr polynomial_rings_eq_lem_496)
  rw [← mul_le_mul_iff_right₀ hvb, ← map_mul, e1, mul_one]
  exact hr.trans hc

theorem polynomial_rings_eq_lem_6524 (γ : Γ) (h0 : γ ≠ 0) (hl : matrixLinearDef_900 γ = 0) (ho : IsPolynomialRingsIffPred48 γ = 0) : γ = 1 := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl' : (ofLex (Multiplicative.toAdd g)).1 = 0 := by simpa [matrixLinearDef_900] using hl
  have ho' : (ofLex (Multiplicative.toAdd g)).2 = 0 := by simpa [IsPolynomialRingsIffPred48] using ho
  have hg : g = 1 := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext
    · simpa using hl'
    · simpa using ho'
  rw [hg]
  rfl

theorem polynomial_rings_le_lem_1008 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (core_arithmetic_eq_lem_15176 : IsMvpolyPolyExistsPred78 v)
    (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · have h0 : v (algebraMap ℂ L c) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact (map_ne_zero _).mpr hc
    rw [polynomial_rings_eq_lem_6524 _ h0 (core_arithmetic_eq_lem_15176.1.1 _) (core_arithmetic_eq_lem_15176.1.2 c)]

theorem polynomial_rings_eq_lem_1462 (K : Type) [Field K] :
    ∃ d : Derivation K (RatFunc K) (RatFunc K), d RatFunc.X = 1 := by
  have : Algebra.FormallyEtale (Polynomial K) (RatFunc K) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial K))
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale K (Polynomial K) (RatFunc K)
  let g : Ω[Polynomial K⁄K] →ₗ[Polynomial K] RatFunc K :=
    (Algebra.linearMap (Polynomial K) (RatFunc K)).comp
      (KaehlerDifferential.polynomialEquiv K).toLinearMap
  refine ⟨(hb.lift g).compDer (KaehlerDifferential.D K (RatFunc K)), ?_⟩
  change hb.lift g (KaehlerDifferential.D K (RatFunc K) RatFunc.X) = 1
  rw [← RatFunc.algebraMap_X,
    ← KaehlerDifferential.map_D K K (Polynomial K) (RatFunc K), hb.lift_eq]
  simp [g, KaehlerDifferential.polynomialEquiv_D]

theorem polynomial_rings_eq_lem_4336 {L : Type} [Field L] [Algebra ℂ L] (x : L) (hx : Transcendental ℂ x)
    [FiniteDimensional ℂ⟮x⟯ L] : ∃ E : Derivation ℂ L L, E x = 1 := by
  obtain ⟨d, hd⟩ := polynomial_rings_eq_lem_1462 ℂ
  let e := RatFunc.algEquivOfTranscendental x hx
  let d' : Derivation ℂ ℂ⟮x⟯ ℂ⟮x⟯ := Derivation.mk'
    ((e.toLinearEquiv.toLinearMap.comp d.toLinearMap).comp e.symm.toLinearEquiv.toLinearMap)
    (fun a b => by simp [Derivation.leibniz, smul_eq_mul])
  have h_step_hyp_20542 : ∀ c : ℂ, d' (algebraMap ℂ ℂ⟮x⟯ c) = 0 := fun c => d'.map_algebraMap c
  have h_step_hyp_5762 : d' (IntermediateField.AdjoinSimple.gen ℂ x) = 1 := by
    change e (d (e.symm _)) = 1
    rw [RatFunc.algEquivOfTranscendental_symm_gen, hd, map_one]
  let : Differential ℂ⟮x⟯ :=
    ⟨Derivation.mk' d'.toLinearMap.toAddMonoidHom.toIntLinearMap (fun a b => d'.leibniz a b)⟩
  let := Differential.differentialFiniteDimensional ℂ⟮x⟯ L
  have := Differential.differentialAlgebraFiniteDimensional (F := ℂ⟮x⟯) (K := L)
  have hE : ∀ u : ℂ⟮x⟯, (Differential.deriv : Derivation ℤ L L) (algebraMap ℂ⟮x⟯ L u) =
      algebraMap ℂ⟮x⟯ L (d' u) := fun u => by
    rw [DifferentialAlgebra.deriv_algebraMap]
    rfl
  have hc : ∀ c : ℂ, (Differential.deriv : Derivation ℤ L L) (algebraMap ℂ L c) = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ ℂ⟮x⟯ L, hE, h_step_hyp_20542, map_zero]
  refine ⟨Derivation.mk'
    { toFun := (Differential.deriv : Derivation ℤ L L)
      map_add' := fun a b => map_add _ a b
      map_smul' := fun c u => by
        rw [Algebra.smul_def, Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul,
          RingHom.id_apply, Algebra.smul_def] }
    (fun a b => Derivation.leibniz _ a b), ?_⟩
  change (Differential.deriv : Derivation ℤ L L) x = 1
  rw [← IntermediateField.AdjoinSimple.algebraMap_gen ℂ x, hE, h_step_hyp_5762, map_one]

theorem polynomial_rings_eq_zero_lem_474 {L : Type} [Field L] [Algebra ℂ L] (x : L) (F : Derivation ℂ L L)
    (hF : F x = 0) : ∀ c ∈ ℂ⟮x⟯, F c = 0 := by
  let K0 : IntermediateField ℂ L :=
    { carrier := {u | F u = 0}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [F.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [F.map_add, ha, hb, add_zero]
      zero_mem' := by simp
      algebraMap_mem' := fun c => F.map_algebraMap c
      inv_mem' := fun a ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [F.leibniz_inv, ha, smul_zero] }
  have hle : ℂ⟮x⟯ ≤ K0 := IntermediateField.adjoin_simple_le_iff.mpr hF
  exact fun c hc => hle hc

theorem polynomial_rings_eq_zero_lem_108 {L : Type} [Field L] [Algebra ℂ L] (x : L) [FiniteDimensional ℂ⟮x⟯ L]
    (F : Derivation ℂ L L) (hF : F x = 0) (u : L) : F u = 0 := by
  have hk := polynomial_rings_eq_zero_lem_474 x F hF
  let F' : Derivation ℂ⟮x⟯ L L := Derivation.mk'
    { toFun := F
      map_add' := F.map_add
      map_smul' := fun c u => by
        rw [Algebra.smul_def, F.leibniz, show F (algebraMap ℂ⟮x⟯ L c) = 0 from hk _ c.2]
        simp [Algebra.smul_def] }
    (fun a b => F.leibniz a b)
  have hu : IsIntegral ℂ⟮x⟯ u := Algebra.IsIntegral.isIntegral u
  have hsep : (minpoly ℂ⟮x⟯ u).Separable := (minpoly.irreducible hu).separable
  have hd := hsep.aeval_derivative_ne_zero (minpoly.aeval ℂ⟮x⟯ u)
  have h := F'.map_aeval (minpoly ℂ⟮x⟯ u) u
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  have h2 : F' u = F u := rfl
  rw [h2] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hd

theorem polynomial_rings_le_lem_348 {L : Type} [Field L] [Algebra ℂ L] (hL : MatrixLinearNs232 ℂ L) (x : L)
    (hx : Transcendental ℂ x) :
    (∃ E : Derivation ℂ L L, E x = 1) ∧ ∀ E : Derivation ℂ L L, E x = 1 →
      (∀ ω : Ω[L⁄ℂ], ω = E.liftKaehlerDifferential ω • KaehlerDifferential.D ℂ L x) ∧
      ∀ ω ∈ core_arithmetic_eq_lem_2900 ℂ L, ∀ v : Valuation L Γ, IsMvpolyPolyExistsPred78 v → ∀ π : L, IsPolynomialRingsIffPred48 (v π) = 1 →
        v (E.liftKaehlerDifferential ω) ≤ v (E π) := by
  have hfin : FiniteDimensional ℂ⟮x⟯ L := (finrank_sum_iff_lem_4 hL x hx 0).1
  refine ⟨polynomial_rings_eq_lem_4336 x hx, fun E hE => ?_⟩
  have h_step_hyp_36800 : ∀ u : L, KaehlerDifferential.D ℂ L u = E u • KaehlerDifferential.D ℂ L x := by
    intro u
    let G : Derivation ℂ L Ω[L⁄ℂ] := KaehlerDifferential.D ℂ L -
      (LinearMap.toSpanSingleton L Ω[L⁄ℂ] (KaehlerDifferential.D ℂ L x)).compDer E
    have hG : ∀ φ : Module.Dual L Ω[L⁄ℂ], φ (G u) = 0 := by
      intro φ
      have := polynomial_rings_eq_zero_lem_108 x (φ.compDer G) (by simp [G, hE]) u
      simpa using this
    have := (Module.forall_dual_apply_eq_zero_iff L (G u)).mp hG
    simpa [G, sub_eq_zero] using this
  have coreArithmeticDef_2274 : (LinearMap.id : Ω[L⁄ℂ] →ₗ[L] Ω[L⁄ℂ]) =
      (LinearMap.toSpanSingleton L Ω[L⁄ℂ] (KaehlerDifferential.D ℂ L x)) ∘ₗ
        E.liftKaehlerDifferential := by
    apply Derivation.liftKaehlerDifferential_unique
    ext u
    simp [h_step_hyp_36800 u, hE]
  refine ⟨fun ω => ?_, ?_⟩
  · have := congrArg (fun f => f ω) coreArithmeticDef_2274
    simpa using this
  intro ω hω v core_arithmetic_eq_lem_15176 π hπ
  have hO : ∀ c : ℂ, algebraMap ℂ L c ∈ v.valuationSubring := fun c =>
    (Valuation.mem_valuationSubring_iff _ _).mpr (polynomial_rings_le_lem_1008 v core_arithmetic_eq_lem_15176 c)
  have h1 := (Submodule.mem_iInf _).mp hω v.valuationSubring
  have h2 := (Submodule.mem_iInf _).mp h1 hO
  clear h1 hω
  induction h2 using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hs
    rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, map_mul]
    have hc' : v c ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp hc
    have hu' : v u ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp hu
    exact (mul_le_of_le_one_left' hc').trans (polynomial_rings_le_lem_1732 hL v core_arithmetic_eq_lem_15176 π hπ E u hu')
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add]
    exact (v.map_add _ _).trans (max_le ha hb)
  | smul a b _ hb =>
    rw [LinearMap.map_smul_of_tower, Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (polynomial_rings_le_lem_1008 v core_arithmetic_eq_lem_15176 a)).trans hb

theorem polynomial_rings_eq_lem_5178 {γ : Γ} (h0 : γ ≠ 0) (hl : matrixLinearDef_900 γ = 0) (ho : IsPolynomialRingsIffPred48 γ = 0) : γ = 1 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
  have h1 : ofLex (Multiplicative.toAdd a) = ((0 : ℝ), (0 : ℤ)) := Prod.ext hl (by omega)
  have h3 : a = 1 := by
    change Multiplicative.ofAdd (toLex (ofLex (Multiplicative.toAdd a))) = 1
    rw [h1]
    rfl
  rw [h3]
  rfl

theorem polynomial_rings_eq_zero_lem_282 {γ : Γ} (hl : matrixLinearDef_900 γ = 0) (ho : IsPolynomialRingsIffPred48 γ = 1) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  change toLex (ofLex (Multiplicative.toAdd a)) < toLex ((0 : ℝ), (0 : ℤ))
  rw [Prod.Lex.toLex_lt_toLex]
  right
  exact ⟨hl, by omega⟩

theorem polynomial_rings_eq_lem_744 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : IsMvpolyPolyExistsPred78 v)
    (c : ℂ) (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 := by
  refine polynomial_rings_eq_lem_5178 ?_ (core_arithmetic_eq_lem_15176.1.1 _) (core_arithmetic_eq_lem_15176.1.2 c)
  rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap ℂ L).injective]
  exact hc

theorem polynomial_rings_le_lem_1478 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : IsMvpolyPolyExistsPred78 v) (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (polynomial_rings_eq_lem_744 core_arithmetic_eq_lem_15176 c hc).le

theorem polynomial_rings_lt_lem_266 {L : Type} [Field L] [Algebra ℂ L] (hL : MatrixLinearNs232 ℂ L)
    {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : IsMvpolyPolyExistsPred78 v) (z : L) (hz : v z ≤ 1) :
    ∃ c : ℂ, v (z - algebraMap ℂ L c) < 1 := by
  obtain ⟨π, hπ⟩ := core_arithmetic_eq_lem_15176.2
  have h_step_hyp_15080 : v π < 1 := polynomial_rings_eq_zero_lem_282 (core_arithmetic_eq_lem_15176.1.1 π) hπ
  have matrix_linear_mem_lem_1702 : Transcendental ℂ π := by
    intro ha
    obtain ⟨c, hc⟩ := hL.2 π ha
    have h0 := core_arithmetic_eq_lem_15176.1.2 c
    rw [hc, hπ] at h0
    exact one_ne_zero h0
  have := (finrank_sum_iff_lem_4 hL π matrix_linear_mem_lem_1702 0).1
  exact polynomial_rings_lt_lem_272 v (fun c hc => polynomial_rings_eq_lem_744 core_arithmetic_eq_lem_15176 c hc) matrix_linear_mem_lem_1702 h_step_hyp_15080 hz

theorem mvpoly_poly_iff_lem_124 {L : Type} [Field L] [Algebra ℂ L] (hL : MatrixLinearNs232 ℂ L) (v : Valuation L Γ)
    (core_arithmetic_eq_lem_15176 : IsMvpolyPolyExistsPred78 v) (x y : L) (hx : v x ≤ 1) (hy : v y ≤ 1) :
    ∃ x0 sumDef_200 : ℂ, ∀ P : MvPolynomial (Fin 2) ℂ,
      v (MvPolynomial.aeval ![x, y] P) < 1 ↔ MvPolynomial.eval ![x0, sumDef_200] P = 0 := by
  obtain ⟨x0, hx0⟩ := polynomial_rings_lt_lem_266 hL core_arithmetic_eq_lem_15176 x hx
  obtain ⟨sumDef_200, hy0⟩ := polynomial_rings_lt_lem_266 hL core_arithmetic_eq_lem_15176 y hy
  have hz : ∀ i : Fin 2, v (![x, y] i) ≤ 1 := fun i => by
    fin_cases i
    · simpa using hx
    · simpa using hy
  have h_eq_hyp_7932 : ∀ i : Fin 2, v (![x, y] i - algebraMap ℂ L (![x0, sumDef_200] i)) < 1 := fun i => by
    fin_cases i
    · simpa using hx0
    · simpa using hy0
  have key : ∀ P : MvPolynomial (Fin 2) ℂ,
      v (MvPolynomial.aeval ![x, y] P - algebraMap ℂ L (MvPolynomial.eval ![x0, sumDef_200] P)) < 1 := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      have e : MvPolynomial.aeval ![x, y] (p + q) -
          algebraMap ℂ L (MvPolynomial.eval ![x0, sumDef_200] (p + q))
          = (MvPolynomial.aeval ![x, y] p - algebraMap ℂ L (MvPolynomial.eval ![x0, sumDef_200] p)) +
            (MvPolynomial.aeval ![x, y] q - algebraMap ℂ L (MvPolynomial.eval ![x0, sumDef_200] q)) := by
        simp only [map_add]; ring
      rw [e]
      exact lt_of_le_of_lt (v.map_add _ _) (max_lt hp hq)
    | mul_X p i hp =>
      have e : MvPolynomial.aeval ![x, y] (p * MvPolynomial.X i) -
          algebraMap ℂ L (MvPolynomial.eval ![x0, sumDef_200] (p * MvPolynomial.X i))
          = (MvPolynomial.aeval ![x, y] p - algebraMap ℂ L (MvPolynomial.eval ![x0, sumDef_200] p)) *
              ![x, y] i +
            algebraMap ℂ L (MvPolynomial.eval ![x0, sumDef_200] p) *
              (![x, y] i - algebraMap ℂ L (![x0, sumDef_200] i)) := by
        simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X]; ring
      rw [e]
      refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc _ ≤ v (MvPolynomial.aeval ![x, y] p -
              algebraMap ℂ L (MvPolynomial.eval ![x0, sumDef_200] p)) * 1 :=
              mul_le_mul' le_rfl (hz i)
          _ < 1 := by rwa [mul_one]
      · rw [map_mul]
        calc _ ≤ 1 * v (![x, y] i - algebraMap ℂ L (![x0, sumDef_200] i)) :=
              mul_le_mul' (polynomial_rings_le_lem_1478 core_arithmetic_eq_lem_15176 _) le_rfl
          _ < 1 := by rw [one_mul]; exact h_eq_hyp_7932 i
  refine ⟨x0, sumDef_200, fun P => ?_⟩
  have hk := key P
  constructor
  · intro h
    by_contra coeff_ne_zero_of_val_lem
    have e1 := polynomial_rings_eq_lem_744 core_arithmetic_eq_lem_15176 _ coeff_ne_zero_of_val_lem
    have e2 : algebraMap ℂ L (MvPolynomial.eval ![x0, sumDef_200] P) = MvPolynomial.aeval ![x, y] P -
        (MvPolynomial.aeval ![x, y] P - algebraMap ℂ L (MvPolynomial.eval ![x0, sumDef_200] P)) := by ring
    have := lt_of_le_of_lt (v.map_sub _ _) (max_lt h hk)
    rw [← e2, e1] at this
    exact lt_irrefl _ this
  · intro h
    rw [h, map_zero, sub_zero] at hk
    exact hk

def polynomialRingsDef_750 (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem polynomial_rings_iff_lem_306 (k : ℤ) : IsPolynomialRingsIffPred48 (polynomialRingsDef_750 k) = k := by
  unfold IsPolynomialRingsIffPred48 polynomialRingsDef_750
  simp

theorem polynomial_rings_iff_lem_356 (k l : ℤ) : polynomialRingsDef_750 k < polynomialRingsDef_750 l ↔ l < k := by
  unfold polynomialRingsDef_750
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  simp

theorem polynomial_rings_eq_lem_6660 (k l : ℤ) :
    polynomialRingsDef_750 (k + l) = polynomialRingsDef_750 k * polynomialRingsDef_750 l := by
  unfold polynomialRingsDef_750
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  rw [neg_add]
  rw [← toLex_add, Prod.mk_add_mk, add_zero]

theorem polynomial_rings_eq_lem_2560 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {a : L} (ha : a ≠ 0) : v a = polynomialRingsDef_750 (IsPolynomialRingsIffPred48 (v a)) := by
  have h0 : v a ≠ 0 := (Valuation.ne_zero_iff v).mpr ha
  obtain ⟨z, hz⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hlg := core_arithmetic_eq_lem_15176.1 a
  rw [← hz] at hlg ⊢
  unfold matrixLinearDef_900 at hlg
  unfold IsPolynomialRingsIffPred48 polynomialRingsDef_750
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hlg ⊢
  rw [neg_neg, ← hlg]
  rfl

theorem polynomial_rings_eq_lem_1502 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : IsPolynomialRingsIffPred48 (v (a * b)) = IsPolynomialRingsIffPred48 (v a) + IsPolynomialRingsIffPred48 (v b) := by
  rw [map_mul, polynomial_rings_eq_lem_2560 core_arithmetic_eq_lem_15176 ha, polynomial_rings_eq_lem_2560 core_arithmetic_eq_lem_15176 hb, ← polynomial_rings_eq_lem_6660]
  simp only [polynomial_rings_iff_lem_306]

theorem polynomial_rings_iff_lem_104 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : v a < v b ↔ IsPolynomialRingsIffPred48 (v b) < IsPolynomialRingsIffPred48 (v a) := by
  rw [polynomial_rings_eq_lem_2560 core_arithmetic_eq_lem_15176 ha, polynomial_rings_eq_lem_2560 core_arithmetic_eq_lem_15176 hb, polynomial_rings_iff_lem_356, polynomial_rings_iff_lem_306,
    polynomial_rings_iff_lem_306]

theorem polynomial_rings_iff_lem_230 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : v a ≤ v b ↔ IsPolynomialRingsIffPred48 (v b) ≤ IsPolynomialRingsIffPred48 (v a) := by
  rw [← not_lt, ← not_lt, polynomial_rings_iff_lem_104 core_arithmetic_eq_lem_15176 hb ha]

theorem polynomial_rings_iff_lem_534 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : v a = v b ↔ IsPolynomialRingsIffPred48 (v a) = IsPolynomialRingsIffPred48 (v b) := by
  constructor
  · intro h; rw [h]
  · intro h; rw [polynomial_rings_eq_lem_2560 core_arithmetic_eq_lem_15176 ha, polynomial_rings_eq_lem_2560 core_arithmetic_eq_lem_15176 hb, h]

theorem polynomial_rings_eq_zero_lem_266 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  have : (1 : Γ) = polynomialRingsDef_750 0 := by
    unfold polynomialRingsDef_750
    simp
    rfl
  rw [this, polynomial_rings_iff_lem_306]

theorem polynomial_rings_iff_lem_18 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {a : L} (ha : a ≠ 0) : v a < 1 ↔ 0 < IsPolynomialRingsIffPred48 (v a) := by
  have h := polynomial_rings_iff_lem_104 core_arithmetic_eq_lem_15176 ha one_ne_zero
  rwa [map_one, polynomial_rings_eq_zero_lem_266] at h

theorem polynomial_rings_iff_lem_346 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {a : L} (ha : a ≠ 0) : v a ≤ 1 ↔ 0 ≤ IsPolynomialRingsIffPred48 (v a) := by
  have h := polynomial_rings_iff_lem_230 core_arithmetic_eq_lem_15176 ha one_ne_zero
  rwa [map_one, polynomial_rings_eq_zero_lem_266] at h

theorem polynomial_rings_iff_lem_132 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {a : L} (ha : a ≠ 0) : v a = 1 ↔ IsPolynomialRingsIffPred48 (v a) = 0 := by
  have h := polynomial_rings_iff_lem_534 core_arithmetic_eq_lem_15176 ha one_ne_zero
  rwa [map_one, polynomial_rings_eq_zero_lem_266] at h

theorem polynomial_rings_eq_lem_3880 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {a : L} (ha : a ≠ 0) (n : ℕ) : IsPolynomialRingsIffPred48 (v (a ^ n)) = n * IsPolynomialRingsIffPred48 (v a) := by
  induction n with
  | zero => simp [polynomial_rings_eq_zero_lem_266]
  | succ n ih =>
    rw [pow_succ, polynomial_rings_eq_lem_1502 core_arithmetic_eq_lem_15176 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem polynomial_rings_eq_lem_6422 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {a : L} (ha : a ≠ 0) : IsPolynomialRingsIffPred48 (v a⁻¹) = - IsPolynomialRingsIffPred48 (v a) := by
  have h := polynomial_rings_eq_lem_1502 core_arithmetic_eq_lem_15176 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, map_one, polynomial_rings_eq_zero_lem_266] at h
  omega

theorem polynomial_rings_eq_lem_6366 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {c : ℂ} (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 := by
  rw [polynomial_rings_iff_lem_132 core_arithmetic_eq_lem_15176 ((map_ne_zero _).mpr hc)]
  exact core_arithmetic_eq_lem_15176.2 c

theorem polynomial_rings_le_lem_1074 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place ℂ v) (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (polynomial_rings_eq_lem_6366 core_arithmetic_eq_lem_15176 hc).le

theorem polynomial_rings_ne_zero_lem_30 {L : Type} [Field L] [Algebra ℂ L] (hL : MatrixLinearNs232 ℂ L)
    {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : IsMvpolyPolyExistsPred78 v) {π : L} (hπ : IsPolynomialRingsIffPred48 (v π) = 1) (D : Derivation ℂ L L)
    {g : L} (hg : g ≠ 0) (hm : 1 ≤ IsPolynomialRingsIffPred48 (v g)) :
    (D π = 0 → D g = 0) ∧
      (D π ≠ 0 → D g ≠ 0 ∧ IsPolynomialRingsIffPred48 (v (D g)) = IsPolynomialRingsIffPred48 (v g) - 1 + IsPolynomialRingsIffPred48 (v (D π))) := by
  have hp := core_arithmetic_eq_lem_15176.1
  have nat_deg_lt_fld_2 : π ≠ 0 := by
    rintro rfl
    simp [IsPolynomialRingsIffPred48] at hπ
  obtain ⟨m, hm'⟩ : ∃ m : ℕ, IsPolynomialRingsIffPred48 (v g) = (m : ℤ) + 1 := ⟨(IsPolynomialRingsIffPred48 (v g) - 1).toNat, by omega⟩
  have h_mem_hyp_1878 : π ^ m ≠ 0 := pow_ne_zero _ nat_deg_lt_fld_2
  have h_step_hyp_28486 : π ^ (m + 1) ≠ 0 := pow_ne_zero _ nat_deg_lt_fld_2
  set w := g / π ^ (m + 1) with hw
  have hw0 : w ≠ 0 := div_ne_zero hg h_step_hyp_28486
  have h_step_hyp_46626 : g = π ^ (m + 1) * w := by rw [hw]; field_simp
  have h_step_hyp_12158 : IsPolynomialRingsIffPred48 (v w) = 0 := by
    have := polynomial_rings_eq_lem_1502 hp h_step_hyp_28486 hw0
    rw [← h_step_hyp_46626, polynomial_rings_eq_lem_3880 hp nat_deg_lt_fld_2, hπ] at this
    push_cast at this
    omega
  have h_val_hyp_170 : v w ≤ 1 := (polynomial_rings_iff_lem_346 hp hw0).mpr h_step_hyp_12158.ge
  have hC := polynomial_rings_le_lem_1732 hL v core_arithmetic_eq_lem_15176 π hπ D w h_val_hyp_170
  have h_eq_hyp_986 : D g = ((m + 1 : ℕ) : L) * π ^ m * w * D π + π ^ (m + 1) * D w := by
    rw [h_step_hyp_46626, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    ring
  constructor
  · intro h0
    rw [h0, map_zero] at hC
    have : D w = 0 := (Valuation.zero_iff v).mp (le_antisymm hC zero_le')
    rw [h_eq_hyp_986, h0, this]
    ring
  · intro h0
    have hn1 : ((m + 1 : ℕ) : L) ≠ 0 := by
      have := (map_ne_zero (algebraMap ℂ L)).mpr
        (show ((m + 1 : ℕ) : ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero m)
      rwa [map_natCast] at this
    have val_fld_5822 : ((m + 1 : ℕ) : L) * π ^ m * w * D π ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hn1 h_mem_hyp_1878) hw0) h0
    have h_step_hyp_10836 : IsPolynomialRingsIffPred48 (v (((m + 1 : ℕ) : L))) = 0 := by
      have h1 := polynomial_rings_eq_lem_6366 hp (c := ((m + 1 : ℕ) : ℂ)) (by exact_mod_cast Nat.succ_ne_zero m)
      rw [map_natCast] at h1
      rw [h1, polynomial_rings_eq_zero_lem_266]
    have h_step_hyp_38810 : IsPolynomialRingsIffPred48 (v (((m + 1 : ℕ) : L) * π ^ m * w * D π)) = m + IsPolynomialRingsIffPred48 (v (D π)) := by
      rw [polynomial_rings_eq_lem_1502 hp (mul_ne_zero (mul_ne_zero hn1 h_mem_hyp_1878) hw0) h0,
        polynomial_rings_eq_lem_1502 hp (mul_ne_zero hn1 h_mem_hyp_1878) hw0, polynomial_rings_eq_lem_1502 hp hn1 h_mem_hyp_1878,
        polynomial_rings_eq_lem_3880 hp nat_deg_lt_fld_2, hπ, h_step_hyp_12158, h_step_hyp_10836]
      ring
    have hlt : v (π ^ (m + 1) * D w) < v (((m + 1 : ℕ) : L) * π ^ m * w * D π) := by
      by_cases h_le_hyp_2874 : D w = 0
      · rw [h_le_hyp_2874, mul_zero, map_zero]
        exact (Valuation.pos_iff v).mpr val_fld_5822
      · rw [polynomial_rings_iff_lem_104 hp (mul_ne_zero h_step_hyp_28486 h_le_hyp_2874) val_fld_5822, h_step_hyp_38810,
          polynomial_rings_eq_lem_1502 hp h_step_hyp_28486 h_le_hyp_2874, polynomial_rings_eq_lem_3880 hp nat_deg_lt_fld_2, hπ]
        have := (polynomial_rings_iff_lem_230 hp h_le_hyp_2874 h0).mp hC
        push_cast
        linarith
    have zmodDef_48 : v (D g) = v (((m + 1 : ℕ) : L) * π ^ m * w * D π) := by
      rw [h_eq_hyp_986]
      exact Valuation.map_add_eq_of_lt_left v hlt
    have h_step_hyp_32362 : D g ≠ 0 := by
      intro h
      rw [h, map_zero] at zmodDef_48
      exact val_fld_5822 ((Valuation.zero_iff v).mp zmodDef_48.symm)
    refine ⟨h_step_hyp_32362, ?_⟩
    rw [(polynomial_rings_iff_lem_534 hp h_step_hyp_32362 val_fld_5822).mp zmodDef_48, h_step_hyp_38810, hm']
    ring

def polynomialRingsDef_580 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v) :
    Subalgebra ℂ L where
  carrier := {a | v a ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_mul] at *
    exact mul_le_one' ha hb
  add_mem' {a b} ha hb := (Valuation.map_add v a b).trans (max_le ha hb)
  algebraMap_mem' c := polynomial_rings_le_lem_1074 core_arithmetic_eq_lem_15176 c

theorem poly_le_lem_62 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place ℂ v) (p : Polynomial ℂ) {t : L} (ht : v t ≤ 1) :
    v (Polynomial.aeval t p) ≤ 1 := by
  have h : Polynomial.aeval t p ∈ polynomialRingsDef_580 core_arithmetic_eq_lem_15176 :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ht)
      (Polynomial.aeval_mem_adjoin_singleton ℂ t)
  exact h

theorem poly_deriv_eq_of_separable_lem {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place ℂ v) {p : Polynomial ℂ} (hp : p.Separable) {t : L} (ht : v t ≤ 1)
    (matrix_linear_exists_lem_288 : v (Polynomial.aeval t p) < 1) :
    v (Polynomial.aeval t (Polynomial.derivative p)) = 1 := by
  obtain ⟨a, b, hab⟩ := hp
  have h := congrArg (Polynomial.aeval t) hab
  simp only [map_add, map_mul, map_one] at h
  have h1 : v (Polynomial.aeval t a * Polynomial.aeval t p) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (poly_le_lem_62 core_arithmetic_eq_lem_15176 a ht)) matrix_linear_exists_lem_288
  have hb := poly_le_lem_62 core_arithmetic_eq_lem_15176 b ht
  have hd := poly_le_lem_62 core_arithmetic_eq_lem_15176 (Polynomial.derivative p) ht
  have h2 : v (Polynomial.aeval t b * Polynomial.aeval t (Polynomial.derivative p)) = 1 := by
    by_contra coeff_ne_zero_of_val_lem
    have hlt := lt_of_le_of_ne (by rw [map_mul]; exact mul_le_one' hb hd) coeff_ne_zero_of_val_lem
    have := Valuation.map_add_lt v h1 hlt
    rw [h, map_one] at this
    exact lt_irrefl _ this
  rw [map_mul] at h2
  apply le_antisymm hd
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  have := lt_of_le_of_lt (mul_le_of_le_one_left' hb) hlt
  rw [h2] at this
  exact lt_irrefl _ this

theorem deriv_eq_of_mvpoly_poly_lem_116 {L : Type} [Field L] [Algebra ℂ L] (D : Derivation ℂ L L) (a b : L)
    (P : MvPolynomial (Fin 2) ℂ) :
    D (aeval ![a, b] P) = aeval ![a, b] (pderiv 0 P) * D a + aeval ![a, b] (pderiv 1 P) * D b := by
  induction P using MvPolynomial.induction_on
  next c =>
    rw [MvPolynomial.aeval_C, Derivation.map_algebraMap]
    simp
  next p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  next p i hp =>
    rw [map_mul, Derivation.leibniz, hp]
    fin_cases i <;> simp [pderiv_X] <;> ring

theorem polynomial_rings_mem_of_mvpoly_poly_lem_154 {L : Type} [Field L] [Algebra ℂ L] (a b : L)
    (P : MvPolynomial (Fin 2) ℂ) : aeval ![a, b] P ∈ Algebra.adjoin ℂ ({a, b} : Set L) := by
  induction P using MvPolynomial.induction_on
  next c =>
    simpa using Subalgebra.algebraMap_mem (Algebra.adjoin ℂ ({a, b} : Set L)) c
  next p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  next p i hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    fin_cases i
    · simpa using Algebra.subset_adjoin (R := ℂ) (Set.mem_insert a {b})
    · simpa using Algebra.subset_adjoin (R := ℂ) (Set.mem_insert_of_mem a (Set.mem_singleton b))

theorem polynomial_rings_prop_of_mvpoly_poly_lem_358 {L : Type} [Field L] [Algebra ℂ L] (hL : MatrixLinearNs232 ℂ L)
    {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : IsMvpolyPolyExistsPred78 v) {π : L} (hπ : IsPolynomialRingsIffPred48 (v π) = 1) {a b : L}
    (hab : ℂ⟮a, b⟯ = ⊤) (ha : v a ≤ 1) (hb : v b ≤ 1) (G : MvPolynomial (Fin 2) ℂ)
    (hG : aeval ![a, b] G = 0) (h_tendsto_hyp_40 : v (aeval ![a, b] (pderiv 1 G)) = 1)
    (PolynomialRingsNs1206 : Derivation ℂ L L) (h_step_hyp_4904 : PolynomialRingsNs1206 a = 1) {q : Polynomial ℂ} (hq : q.Separable)
    (polynomial_rings_eq_lem_1442 : Polynomial.aeval a q ≠ 0) (hqa : v (Polynomial.aeval a q) < 1) :
    IsPolynomialRingsIffPred48 (v (Polynomial.aeval a q)) = 1 ∧ PolynomialRingsNs1206 π ≠ 0 ∧ IsPolynomialRingsIffPred48 (v (PolynomialRingsNs1206 π)) = 0 := by
  have hp := core_arithmetic_eq_lem_15176.1
  have nat_deg_lt_fld_2 : π ≠ 0 := by
    rintro rfl
    simp [IsPolynomialRingsIffPred48] at hπ
  set φ := aeval ![a, b] (pderiv 1 G) with hφ
  have h_ne_zero_hyp_34 : φ ≠ 0 := by
    intro h
    rw [h, map_zero] at h_tendsto_hyp_40
    exact zero_ne_one h_tendsto_hyp_40
  set R := Algebra.adjoin ℂ ({a, b} : Set L) with hR
  have h_supp_mem_hyp_58 : ∀ r ∈ R, v r ≤ 1 := by
    intro r hr
    have hle : R ≤ polynomialRingsDef_580 hp := Algebra.adjoin_le (by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ha
      · exact hb)
    exact hle hr
  set D : Derivation ℂ L L := φ • PolynomialRingsNs1206 with hD
  have h_step_hyp_36860 : ∀ g, D g = φ * PolynomialRingsNs1206 g := fun g => rfl
  have h_mem_hyp_680 : φ * PolynomialRingsNs1206 b = - aeval ![a, b] (pderiv 0 G) := by
    have h := deriv_eq_of_mvpoly_poly_lem_116 PolynomialRingsNs1206 a b G
    rw [hG, map_zero, h_step_hyp_4904] at h
    linear_combination -h
  have h_le_hyp_866 : ∀ r ∈ R, D r ∈ R := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · rw [h_step_hyp_36860, h_step_hyp_4904, mul_one]
        exact polynomial_rings_mem_of_mvpoly_poly_lem_154 _ _ _
      · rw [h_step_hyp_36860, h_mem_hyp_680]
        exact neg_mem (polynomial_rings_mem_of_mvpoly_poly_lem_154 _ _ _)
    | algebraMap c =>
      rw [Derivation.map_algebraMap]
      exact zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | mul x y hx' hy' hx hy =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)
  set t := Polynomial.aeval a q with ht
  have h_norm_le_hyp_128 : t ∈ R := Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert a {b}))
    (Polynomial.aeval_mem_adjoin_singleton ℂ a)
  have h_step_hyp_24056 : D t = φ * Polynomial.aeval a (Polynomial.derivative q) := by
    rw [h_step_hyp_36860, ht, Derivation.map_aeval, h_step_hyp_4904, smul_eq_mul, mul_one]
  have hq' := poly_deriv_eq_of_separable_lem hp hq ha hqa
  have h_step_hyp_5128 : v (D t) = 1 := by rw [h_step_hyp_24056, map_mul, h_tendsto_hyp_40, hq', one_mul]
  have h_step_hyp_19442 : D t ≠ 0 := by
    intro h
    rw [h, map_zero] at h_step_hyp_5128
    exact zero_ne_one h_step_hyp_5128
  have h_step_hyp_48758 : IsPolynomialRingsIffPred48 (v (D t)) = 0 := (polynomial_rings_iff_lem_132 hp h_step_hyp_19442).mp h_step_hyp_5128
  have he : 1 ≤ IsPolynomialRingsIffPred48 (v t) := (polynomial_rings_iff_lem_18 hp polynomial_rings_eq_lem_1442).mp hqa
  obtain ⟨hz, hnz⟩ := polynomial_rings_ne_zero_lem_30 hL core_arithmetic_eq_lem_15176 hπ D polynomial_rings_eq_lem_1442 he
  have h_eq_hyp_3704 : D π ≠ 0 := fun h => h_step_hyp_19442 (hz h)
  have h_step_hyp_31002 : IsPolynomialRingsIffPred48 (v (D π)) = 1 - IsPolynomialRingsIffPred48 (v t) := by
    have := (hnz h_eq_hyp_3704).2
    omega
  have log_height_le_lem_26 : ∀ n : ℕ, ∀ A ∈ R, A ≠ 0 → IsPolynomialRingsIffPred48 (v A) = n → IsPolynomialRingsIffPred48 (v t) ∣ (n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro A hA h_ne_zero_hyp_1368 hAn
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · obtain ⟨_, h2⟩ := polynomial_rings_ne_zero_lem_30 hL core_arithmetic_eq_lem_15176 hπ D h_ne_zero_hyp_1368 (by omega)
        obtain ⟨h_ne_zero_hyp_800, h_step_hyp_43164⟩ := h2 h_eq_hyp_3704
        have h_eq_hyp_8078 := h_le_hyp_866 A hA
        have IsSumExistsPred28 : 0 ≤ IsPolynomialRingsIffPred48 (v (D A)) := (polynomial_rings_iff_lem_346 hp h_ne_zero_hyp_800).mp (h_supp_mem_hyp_58 _ h_eq_hyp_8078)
        rw [h_step_hyp_43164, hAn, h_step_hyp_31002] at IsSumExistsPred28
        obtain ⟨k, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩ : ∃ k : ℕ, (k : ℤ) = n - IsPolynomialRingsIffPred48 (v t) ∧ k < n :=
          ⟨(n - IsPolynomialRingsIffPred48 (v t)).toNat, by omega, by omega⟩
        have h3 := ih k core_arithmetic_eq_lem_1694 (D A) h_eq_hyp_8078 h_ne_zero_hyp_800 (by rw [h_step_hyp_43164, hAn, h_step_hyp_31002, schemes_curves_mem_lem_272]; ring)
        have h4 := dvd_add h3 (dvd_refl (IsPolynomialRingsIffPred48 (v t)))
        rwa [schemes_curves_mem_lem_272, sub_add_cancel] at h4
  have h_mem_hyp_518 : π ∈ ℂ⟮a, b⟯ := by
    rw [hab]
    exact IntermediateField.mem_top
  obtain ⟨A, hA, B, hB, hAB⟩ := IntermediateField.mem_adjoin_iff_div.mp h_mem_hyp_518
  have hB0 : B ≠ 0 := by
    intro h
    rw [h, div_zero] at hAB
    exact nat_deg_lt_fld_2 hAB
  have h_ne_zero_hyp_1368 : A ≠ 0 := by
    intro h
    rw [h, zero_div] at hAB
    exact nat_deg_lt_fld_2 hAB
  have h_step_hyp_60996 : IsPolynomialRingsIffPred48 (v π) = IsPolynomialRingsIffPred48 (v A) - IsPolynomialRingsIffPred48 (v B) := by
    rw [hAB, div_eq_mul_inv, polynomial_rings_eq_lem_1502 hp h_ne_zero_hyp_1368 (inv_ne_zero hB0),
      polynomial_rings_eq_lem_6422 hp hB0]
    ring
  have hA1 := (polynomial_rings_iff_lem_346 hp h_ne_zero_hyp_1368).mp (h_supp_mem_hyp_58 A hA)
  have hB1 := (polynomial_rings_iff_lem_346 hp hB0).mp (h_supp_mem_hyp_58 B hB)
  have combinatoricsGraphDef_90 := log_height_le_lem_26 (IsPolynomialRingsIffPred48 (v A)).toNat A hA h_ne_zero_hyp_1368 (Int.toNat_of_nonneg hA1).symm
  have h_step_hyp_16512 := log_height_le_lem_26 (IsPolynomialRingsIffPred48 (v B)).toNat B hB hB0 (Int.toNat_of_nonneg hB1).symm
  rw [Int.toNat_of_nonneg hA1] at combinatoricsGraphDef_90
  rw [Int.toNat_of_nonneg hB1] at h_step_hyp_16512
  have he1 : IsPolynomialRingsIffPred48 (v t) ∣ 1 := by
    rw [← hπ, h_step_hyp_60996]
    exact dvd_sub combinatoricsGraphDef_90 h_step_hyp_16512
  have hte : IsPolynomialRingsIffPred48 (v t) = 1 := Int.eq_one_of_dvd_one (by omega) he1
  have h_ne_zero_hyp_932 : PolynomialRingsNs1206 π ≠ 0 := by
    intro h
    apply h_eq_hyp_3704
    rw [h_step_hyp_36860, h, mul_zero]
  refine ⟨hte, h_ne_zero_hyp_932, ?_⟩
  have h5 := polynomial_rings_eq_lem_1502 hp h_ne_zero_hyp_34 h_ne_zero_hyp_932
  rw [← h_step_hyp_36860, h_step_hyp_31002, hte, (polynomial_rings_iff_lem_132 hp h_ne_zero_hyp_34).mp h_tendsto_hyp_40] at h5
  omega

theorem polynomial_rings_le_of_mvpoly_poly_lem_174 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place ℂ v) (P : MvPolynomial (Fin 2) ℂ) {a b : L} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (aeval ![a, b] P) ≤ 1 := by
  have hle : Algebra.adjoin ℂ ({a, b} : Set L) ≤ polynomialRingsDef_580 core_arithmetic_eq_lem_15176 := Algebra.adjoin_le (by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ha
    · exact hb)
  exact hle (polynomial_rings_mem_of_mvpoly_poly_lem_154 a b P)

theorem mvpoly_poly_eq_lem_1084 {B : Type} [CommRing B] [Algebra ℂ B] (a b : B) (p : Polynomial ℂ) :
    aeval ![a, b] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p) = Polynomial.aeval a p := by
  rw [← Polynomial.aeval_algHom_apply]
  simp

theorem mvpoly_poly_eq_lem_178 {B : Type} [CommRing B] [Algebra ℂ B] (a b : B) (p : Polynomial ℂ) :
    aeval ![a, b] (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ) p) = Polynomial.aeval b p := by
  rw [← Polynomial.aeval_algHom_apply]
  simp

theorem poly_le_lem_26 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place ℂ v) {p : Polynomial ℂ} (hp : p ≠ 0) {t : L} (ht : 1 < v t) :
    1 ≤ v (Polynomial.aeval t p) := by
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by
    rintro rfl
    simp at ht
  have hY : IsPolynomialRingsIffPred48 (v t) < 0 := by
    have h3 := (polynomial_rings_iff_lem_104 core_arithmetic_eq_lem_15176 one_ne_zero matrix_linear_exists_lem_1318).mp (by rwa [map_one])
    rwa [map_one, polynomial_rings_eq_zero_lem_266] at h3
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ]
  have core_arithmetic_mem_lem_832 : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hT : t ^ p.natDegree ≠ 0 := pow_ne_zero _ matrix_linear_exists_lem_1318
  have hlead : v (p.coeff p.natDegree • t ^ p.natDegree) = v (t ^ p.natDegree) := by
    rw [Algebra.smul_def, map_mul, polynomial_rings_eq_lem_6366 core_arithmetic_eq_lem_15176 core_arithmetic_mem_lem_832, one_mul]
  have hlt : v (∑ i ∈ Finset.range p.natDegree, p.coeff i • t ^ i) <
      v (p.coeff p.natDegree • t ^ p.natDegree) := by
    rw [hlead]
    apply Valuation.map_sum_lt v ((Valuation.ne_zero_iff v).mpr hT)
    intro i hi
    refine lt_of_le_of_lt (b := v (t ^ i)) ?_ ?_
    · rw [Algebra.smul_def, map_mul]
      exact mul_le_of_le_one_left' (polynomial_rings_le_lem_1074 core_arithmetic_eq_lem_15176 _)
    · rw [polynomial_rings_iff_lem_104 core_arithmetic_eq_lem_15176 (pow_ne_zero _ matrix_linear_exists_lem_1318) hT, polynomial_rings_eq_lem_3880 core_arithmetic_eq_lem_15176 matrix_linear_exists_lem_1318,
        polynomial_rings_eq_lem_3880 core_arithmetic_eq_lem_15176 matrix_linear_exists_lem_1318]
      have hi' := Finset.mem_range.mp hi
      have h5 : (0 : ℤ) < (p.natDegree : ℤ) - (i : ℤ) := by omega
      nlinarith [mul_neg_of_pos_of_neg h5 hY]
  rw [Valuation.map_add_eq_of_lt_right v hlt, hlead, ← map_one v,
    polynomial_rings_iff_lem_230 core_arithmetic_eq_lem_15176 one_ne_zero hT, map_one, polynomial_rings_eq_zero_lem_266, polynomial_rings_eq_lem_3880 core_arithmetic_eq_lem_15176 matrix_linear_exists_lem_1318]
  nlinarith


theorem mvpoly_poly_eq_lem_1268 (a b : ℂ) (p : Polynomial ℂ) :
    MvPolynomial.eval ![a, b] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p) =
      Polynomial.aeval a p := by
  rw [← mvpoly_poly_eq_lem_1084 a b p]
  rfl

theorem supp_coeff_mem_of_mvpoly_poly_lem_138 {L : Type} [Field L] [Algebra ℂ L] (Φ : MvPolynomial (Fin 2) ℂ) (a b : L) :
    aeval ![a, b] Φ = ∑ m ∈ Φ.support, algebraMap ℂ L (Φ.coeff m) * (a ^ m 0 * b ^ m 1) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp [Fin.prod_univ_two]

theorem tot_deg_le_of_mvpoly_poly_lem_238 (Φ : MvPolynomial (Fin 2) ℂ) {m : Fin 2 →₀ ℕ} (hm : m ∈ Φ.support) :
    m 0 + m 1 ≤ Φ.totalDegree := by
  have h := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h

def mvpolyPolySuppDef_4 (Φ : MvPolynomial (Fin 2) ℂ) : Polynomial ℂ :=
  aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ)

theorem poly_supp_mem_of_mvpoly_lem_8 (Φ : MvPolynomial (Fin 2) ℂ) :
    mvpolyPolySuppDef_4 Φ = ∑ m ∈ Φ.support with m 0 + m 1 = Φ.totalDegree,
      Polynomial.C (Φ.coeff m) * Polynomial.X ^ m 1 := by
  unfold mvpolyPolySuppDef_4
  rw [homogeneousComponent_apply, map_sum]
  apply Finset.sum_congr
  · ext m
    simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  · intro m _
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [Polynomial.algebraMap_eq]

theorem coeff_tot_deg_ne_zero_of_mvpoly_poly_lem_10 (Φ : MvPolynomial (Fin 2) ℂ) (hirr : Irreducible Φ)
    (IsPolyCoeffNatDegLePred6 : (mvpolyPolySuppDef_4 Φ).natDegree = Φ.totalDegree) :
    Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  have hc : (mvpolyPolySuppDef_4 Φ).coeff Φ.totalDegree = 0 := by
    rw [poly_supp_mem_of_mvpoly_lem_8, Polynomial.finset_sum_coeff]
    apply Finset.sum_eq_zero
    intro m hm
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · simp only [Finset.mem_filter] at hm
      have hm0 : m 0 = 0 := by omega
      have hms : m = Finsupp.single 1 Φ.totalDegree := by
        ext i
        fin_cases i <;> simp [hm0, h]
      rw [hms, h0]
    · rfl
  have htop : mvpolyPolySuppDef_4 Φ = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    have h1 := Polynomial.leadingCoeff_ne_zero.mpr coeff_ne_zero_of_val_lem
    rw [Polynomial.leadingCoeff, IsPolyCoeffNatDegLePred6, hc] at h1
    exact h1 rfl
  have hD : Φ.totalDegree = 0 := by rw [← IsPolyCoeffNatDegLePred6, htop, Polynomial.natDegree_zero]
  have hΦ : Φ = 0 := by
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hD]
    rw [hD, Finsupp.single_zero] at h0
    rw [h0, map_zero]
  rw [hΦ] at hirr
  exact not_irreducible_zero hirr

theorem polynomial_rings_lt_of_mvpoly_poly_lem_2 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place ℂ v) (Φ : MvPolynomial (Fin 2) ℂ)
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) {x y : L} (h : aeval ![x, y] Φ = 0)
    (hx : x ≠ 0) : ¬ (1 < v y ∧ v x < v y) := by
  rintro ⟨h1, h2⟩
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h1
  set D := Φ.totalDegree with hD
  set ms := Finsupp.single (1 : Fin 2) D with h_step_hyp_53646
  have hms : ms ∈ Φ.support := MvPolynomial.mem_support_iff.mpr hc
  rw [supp_coeff_mem_of_mvpoly_poly_lem_138, ← Finset.add_sum_erase _ _ hms] at h
  have prop_fld_2202 : algebraMap ℂ L (Φ.coeff ms) ≠ 0 := (map_ne_zero _).mpr hc
  have h_step_hyp_6118 : IsPolynomialRingsIffPred48 (v (algebraMap ℂ L (Φ.coeff ms))) = 0 := by
    rw [polynomial_rings_eq_lem_6366 core_arithmetic_eq_lem_15176 hc, polynomial_rings_eq_zero_lem_266]
  have h_abs_hyp_36 : algebraMap ℂ L (Φ.coeff ms) * (x ^ ms 0 * y ^ ms 1) =
      algebraMap ℂ L (Φ.coeff ms) * y ^ D := by
    simp [ms]
  have hY : IsPolynomialRingsIffPred48 (v y) < 0 := by
    have h3 := (polynomial_rings_iff_lem_104 core_arithmetic_eq_lem_15176 one_ne_zero hy).mp (by rwa [map_one])
    rwa [map_one, polynomial_rings_eq_zero_lem_266] at h3
  have hXY : IsPolynomialRingsIffPred48 (v y) < IsPolynomialRingsIffPred48 (v x) := (polynomial_rings_iff_lem_104 core_arithmetic_eq_lem_15176 hx hy).mp h2
  have val_fld_2864 : algebraMap ℂ L (Φ.coeff ms) * y ^ D ≠ 0 := mul_ne_zero prop_fld_2202 (pow_ne_zero _ hy)
  have hlt : v (∑ m ∈ Φ.support.erase ms, algebraMap ℂ L (Φ.coeff m) * (x ^ m 0 * y ^ m 1)) <
      v (algebraMap ℂ L (Φ.coeff ms) * y ^ D) := by
    apply Valuation.map_sum_lt v ((Valuation.ne_zero_iff v).mpr val_fld_2864)
    intro m hm
    have hm' := Finset.mem_of_mem_erase hm
    have coeff_ne_zero_of_val_lem := Finset.ne_of_mem_erase hm
    have IsPolyCoeffNatDegLePred6 := tot_deg_le_of_mvpoly_poly_lem_238 Φ hm'
    have hxy0 : x ^ m 0 * y ^ m 1 ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)
    refine lt_of_le_of_lt (b := v (x ^ m 0 * y ^ m 1)) ?_ ?_
    · rw [map_mul]
      exact mul_le_of_le_one_left' (polynomial_rings_le_lem_1074 core_arithmetic_eq_lem_15176 _)
    · rw [polynomial_rings_iff_lem_104 core_arithmetic_eq_lem_15176 hxy0 val_fld_2864, polynomial_rings_eq_lem_1502 core_arithmetic_eq_lem_15176 prop_fld_2202 (pow_ne_zero _ hy),
        polynomial_rings_eq_lem_1502 core_arithmetic_eq_lem_15176 (pow_ne_zero _ hx) (pow_ne_zero _ hy), polynomial_rings_eq_lem_3880 core_arithmetic_eq_lem_15176 hx,
        polynomial_rings_eq_lem_3880 core_arithmetic_eq_lem_15176 hy, polynomial_rings_eq_lem_3880 core_arithmetic_eq_lem_15176 hy, h_step_hyp_6118]
      rcases Nat.eq_zero_or_pos (m 0) with h0 | h0
      · have hm1 : m 1 < D := by
          rcases Nat.lt_or_ge (m 1) D with h4 | h4
          · exact h4
          · exfalso
            apply coeff_ne_zero_of_val_lem
            ext i
            fin_cases i <;> simp [ms, h0]; omega
        have h5 : (0 : ℤ) < (D : ℤ) - (m 1 : ℤ) := by omega
        rw [h0]
        push_cast
        nlinarith [mul_neg_of_pos_of_neg h5 hY]
      · have h5 : (0 : ℤ) < (m 0 : ℤ) := by omega
        have core_arithmetic_eq_lem_23628 : (0 : ℤ) ≤ (D : ℤ) - (m 0 : ℤ) - (m 1 : ℤ) := by omega
        nlinarith [mul_pos h5 (sub_pos.mpr hXY), mul_nonpos_of_nonneg_of_nonpos core_arithmetic_eq_lem_23628 hY.le]
  rw [h_abs_hyp_36] at h
  have h3 := Valuation.map_add_eq_of_lt_left v hlt
  rw [h, map_zero] at h3
  exact val_fld_2864 ((Valuation.zero_iff v).mp h3.symm)

theorem mvpoly_poly_eq_zero_lem_178 {L : Type} [Field L] [Algebra ℂ L] (Φ : MvPolynomial (Fin 2) ℂ) {x y : L}
    (hx : x ≠ 0) (h : aeval ![x, y] Φ = 0) : ∃ H : MvPolynomial (Fin 2) ℂ,
      Polynomial.aeval (y * x⁻¹) (mvpolyPolySuppDef_4 Φ) + x⁻¹ * aeval ![x⁻¹, y * x⁻¹] H = 0 := by
  set D := Φ.totalDegree with hD
  refine ⟨∑ m ∈ Φ.support with ¬ (m 0 + m 1 = D),
    MvPolynomial.C (Φ.coeff m) * X 0 ^ (D - (m 0 + m 1) - 1) * X 1 ^ (m 1), ?_⟩
  have h_le_hyp_7034 : ∑ m ∈ Φ.support,
      (x⁻¹) ^ D * (algebraMap ℂ L (Φ.coeff m) * (x ^ m 0 * y ^ m 1)) = 0 := by
    rw [← Finset.mul_sum, ← supp_coeff_mem_of_mvpoly_poly_lem_138, h, mul_zero]
  rw [← h_le_hyp_7034, ← Finset.sum_filter_add_sum_filter_not Φ.support (fun m => m 0 + m 1 = D)
    (fun m => (x⁻¹) ^ D * (algebraMap ℂ L (Φ.coeff m) * (x ^ m 0 * y ^ m 1))), poly_supp_mem_of_mvpoly_lem_8,
    map_sum, map_sum, Finset.mul_sum]
  have hxx : ∀ k : ℕ, x⁻¹ ^ k * x ^ k = 1 := fun k => by
    rw [← mul_pow, inv_mul_cancel₀ hx, one_pow]
  congr 1
  · apply Finset.sum_congr rfl
    intro m hm
    simp only [Finset.mem_filter] at hm
    simp only [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [hD, ← hm.2]
    linear_combination (-(algebraMap ℂ L (Φ.coeff m)) * y ^ m 1 * x⁻¹ ^ m 1) * hxx (m 0)
  · apply Finset.sum_congr rfl
    intro m hm
    simp only [Finset.mem_filter] at hm
    have IsPolyCoeffNatDegLePred6 := tot_deg_le_of_mvpoly_poly_lem_238 Φ hm.1
    obtain ⟨k, hk⟩ : ∃ k, D = m 0 + m 1 + k + 1 := ⟨D - (m 0 + m 1) - 1, by omega⟩
    have hk' : D - (m 0 + m 1) - 1 = k := by omega
    simp only [map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [hk', hk]
    linear_combination
      (-(algebraMap ℂ L (Φ.coeff m)) * y ^ m 1 * x⁻¹ ^ m 1 * x⁻¹ ^ k * x⁻¹) * hxx (m 0)

theorem poly_eq_of_separable_lem {L : Type} [Field L] [Algebra ℂ L] (f : Polynomial ℤ)
    (hf : (f.map (Int.castRingHom ℚ)).Separable) :
    (f.map (Int.castRingHom ℂ)).Separable ∧
      ∀ z : L, Polynomial.aeval z (f.map (Int.castRingHom ℂ)) = Polynomial.aeval z f := by
  refine ⟨?_, fun z => ?_⟩
  · have h : f.map (Int.castRingHom ℂ) = (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
      rw [Polynomial.map_map]
      congr 1
    rw [h]
    exact hf.map
  · rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]


theorem poly_eq_zero_of_mvpoly_lem_2 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : CoreArithmeticNs230 n c f Φ L x y) (E : Derivation ℂ L L)
    (hE : E x = 1) (v : Valuation L Γ) (core_arithmetic_eq_lem_15176 : IsMvpolyPolyExistsPred78 v) (π : L) (hπ : IsPolynomialRingsIffPred48 (v π) = 1) :
    (v (Polynomial.aeval x f) < 1 → IsPolynomialRingsIffPred48 (v (E π)) = 1 - IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f))) ∧
    (v x ≤ 1 → v (Polynomial.aeval x f) = 1 → IsPolynomialRingsIffPred48 (v (E π)) = 0) ∧
    (1 < v x → IsPolynomialRingsIffPred48 (v x) = -1 ∧ IsPolynomialRingsIffPred48 (v (E π)) = 2) := by
  obtain ⟨hL, h_step_hyp_16180, hxy, hΦ, -⟩ := hP.field
  have hp := core_arithmetic_eq_lem_15176.1
  have nat_deg_lt_fld_2 : π ≠ 0 := by
    rintro rfl
    simp [IsPolynomialRingsIffPred48] at hπ
  obtain ⟨IsPolyCoeffNatDegLePred6, hsep, -⟩ := hP.inf (mvpolyPolySuppDef_4 Φ) rfl
  have h_step_hyp_40776 := coeff_tot_deg_ne_zero_of_mvpoly_poly_lem_10 Φ hP.complex_analytic_eq_zero_of_mvpoly_poly_lem_12.1 IsPolyCoeffNatDegLePred6
  obtain ⟨h_separable_hyp_12, hfx⟩ := poly_eq_of_separable_lem (L := L) f hP.cover.1.1
  set matrixMatrixDef_222 := f.map (Int.castRingHom ℂ) with hfq
  have h_ne_zero_hyp_1300 : matrixMatrixDef_222 ≠ 0 := h_separable_hyp_12.ne_zero
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h_step_hyp_16180 isAlgebraic_zero
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have h_le_hyp_15230 : v x ≤ 1 := by
      by_contra hgt
      have h1 := poly_le_lem_26 hp h_ne_zero_hyp_1300 (lt_of_not_ge hgt)
      rw [hfx] at h1
      exact absurd hlt (not_lt.mpr h1)
    rw [← hfx] at hlt ⊢
    have hu := poly_deriv_eq_of_separable_lem hp h_separable_hyp_12 h_le_hyp_15230 hlt
    have h_poly_ne_zero_hyp : Polynomial.aeval x matrixMatrixDef_222 ≠ 0 := fun h => h_step_hyp_16180 ⟨matrixMatrixDef_222, h_ne_zero_hyp_1300, h⟩
    have he := (polynomial_rings_iff_lem_18 hp h_poly_ne_zero_hyp).mp hlt
    obtain ⟨hz, hnz⟩ := polynomial_rings_ne_zero_lem_30 hL core_arithmetic_eq_lem_15176 hπ E h_poly_ne_zero_hyp he
    have h_step_hyp_48128 : E (Polynomial.aeval x matrixMatrixDef_222) = Polynomial.aeval x (Polynomial.derivative matrixMatrixDef_222) := by
      rw [Derivation.map_aeval, hE, smul_eq_mul, mul_one]
    have h_step_hyp_1502 : E (Polynomial.aeval x matrixMatrixDef_222) ≠ 0 := by
      rw [h_step_hyp_48128]
      intro h
      rw [h, map_zero] at hu
      exact zero_ne_one hu
    have h_ne_zero_hyp_2026 : E π ≠ 0 := fun h => h_step_hyp_1502 (hz h)
    have h1 := (hnz h_ne_zero_hyp_2026).2
    rw [(polynomial_rings_iff_lem_132 hp h_step_hyp_1502).mp (by rw [h_step_hyp_48128]; exact hu)] at h1
    omega
  · intro h_le_hyp_15230 hf1
    have h_step_hyp_37882 : v y ≤ 1 := by
      by_contra hgt
      replace hgt := lt_of_not_ge hgt
      exact polynomial_rings_lt_of_mvpoly_poly_lem_2 hp Φ h_step_hyp_40776 hΦ hx0 ⟨hgt, lt_of_le_of_lt h_le_hyp_15230 hgt⟩
    obtain ⟨x0, sumDef_200, h_exp_le_hyp_114⟩ := mvpoly_poly_iff_lem_124 hL v core_arithmetic_eq_lem_15176 x y h_le_hyp_15230 h_step_hyp_37882
    have h_step_hyp_7622 : MvPolynomial.eval ![x0, sumDef_200] Φ = 0 :=
      (h_exp_le_hyp_114 Φ).mp (by rw [hΦ, map_zero]; exact zero_lt_one)
    have core_arithmetic_eq_zero_lem_46 : Polynomial.aeval x0 f ≠ 0 := by
      intro h0
      have h1 := (h_exp_le_hyp_114 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) matrixMatrixDef_222)).mpr (by
        rw [mvpoly_poly_eq_lem_1268, (poly_eq_of_separable_lem (L := ℂ) f hP.cover.1.1).2 x0, h0])
      rw [mvpoly_poly_eq_lem_1084, hfx, hf1] at h1
      exact lt_irrefl _ h1
    have hpy : MvPolynomial.eval ![x0, sumDef_200] (pderiv 1 Φ) ≠ 0 := by
      intro h0
      exact core_arithmetic_eq_zero_lem_46 (hP.cover.2 x0 sumDef_200 h_step_hyp_7622 (Or.inl h0))
    have h_tendsto_hyp_40 : v (aeval ![x, y] (pderiv 1 Φ)) = 1 := by
      apply le_antisymm (polynomial_rings_le_of_mvpoly_poly_lem_174 hp _ h_le_hyp_15230 h_step_hyp_37882)
      by_contra hlt
      exact hpy ((h_exp_le_hyp_114 (pderiv 1 Φ)).mp (lt_of_not_ge hlt))
    have h_ideal_hyp_46 : Polynomial.aeval x (Polynomial.X - Polynomial.C x0) ≠ 0 := fun h =>
      h_step_hyp_16180 ⟨_, Polynomial.X_sub_C_ne_zero x0, h⟩
    have hqa : v (Polynomial.aeval x (Polynomial.X - Polynomial.C x0)) < 1 := by
      have h1 := (h_exp_le_hyp_114 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ)
        (Polynomial.X - Polynomial.C x0))).mpr (by rw [mvpoly_poly_eq_lem_1268]; simp)
      rwa [mvpoly_poly_eq_lem_1084] at h1
    exact (polynomial_rings_prop_of_mvpoly_poly_lem_358 hL core_arithmetic_eq_lem_15176 hπ hxy h_le_hyp_15230 h_step_hyp_37882 _ hΦ h_tendsto_hyp_40 E hE
      (Polynomial.separable_X_sub_C) h_ideal_hyp_46 hqa).2.2
  · intro hgt
    have hs0 : x⁻¹ ≠ 0 := inv_ne_zero hx0
    have complex_analytic_eq_lem_848 : IsPolynomialRingsIffPred48 (v x) < 0 := by
      have h3 := (polynomial_rings_iff_lem_104 hp one_ne_zero hx0).mp (by rwa [map_one])
      rwa [map_one, polynomial_rings_eq_zero_lem_266] at h3
    have hsle : v x⁻¹ < 1 := by
      rw [polynomial_rings_iff_lem_18 hp hs0, polynomial_rings_eq_lem_6422 hp hx0]
      omega
    have h_val_hyp_170 : v (y * x⁻¹) ≤ 1 := by
      by_cases hy0 : y = 0
      · simp [hy0]
      have hyx : v y ≤ v x := by
        by_contra h
        replace h := lt_of_not_ge h
        exact polynomial_rings_lt_of_mvpoly_poly_lem_2 hp Φ h_step_hyp_40776 hΦ hx0 ⟨lt_trans hgt h, h⟩
      rw [polynomial_rings_iff_lem_346 hp (mul_ne_zero hy0 hs0), polynomial_rings_eq_lem_1502 hp hy0 hs0,
        polynomial_rings_eq_lem_6422 hp hx0]
      have := (polynomial_rings_iff_lem_230 hp hy0 hx0).mp hyx
      omega
    obtain ⟨H, hH⟩ := mvpoly_poly_eq_zero_lem_178 Φ hx0 hΦ
    set G : MvPolynomial (Fin 2) ℂ :=
      Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ) (mvpolyPolySuppDef_4 Φ) + X 0 * H with h_step_hyp_17858
    have hG : aeval ![x⁻¹, y * x⁻¹] G = 0 := by
      rw [h_step_hyp_17858, map_add, mvpoly_poly_eq_lem_178, map_mul, MvPolynomial.aeval_X]
      simpa using hH
    have h_step_hyp_50010 : pderiv 1 G = Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ)
        (Polynomial.derivative (mvpolyPolySuppDef_4 Φ)) + X 0 * pderiv 1 H := by
      rw [h_step_hyp_17858, map_add, Derivation.map_aeval, Derivation.leibniz, pderiv_X, pderiv_X]
      simp
    have h_step_hyp_42588 : v (Polynomial.aeval (y * x⁻¹) (mvpolyPolySuppDef_4 Φ)) < 1 := by
      have h1 : Polynomial.aeval (y * x⁻¹) (mvpolyPolySuppDef_4 Φ) =
          -(x⁻¹ * aeval ![x⁻¹, y * x⁻¹] H) := by
        linear_combination hH
      rw [h1, Valuation.map_neg, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (polynomial_rings_le_of_mvpoly_poly_lem_174 hp H hsle.le h_val_hyp_170)) hsle
    have h_mem_hyp_2526 := poly_deriv_eq_of_separable_lem hp hsep h_val_hyp_170 h_step_hyp_42588
    have h_tendsto_hyp_40 : v (aeval ![x⁻¹, y * x⁻¹] (pderiv 1 G)) = 1 := by
      rw [h_step_hyp_50010, map_add, mvpoly_poly_eq_lem_178, map_mul, MvPolynomial.aeval_X]
      have h1 : v (![x⁻¹, y * x⁻¹] 0 * aeval ![x⁻¹, y * x⁻¹] (pderiv 1 H)) <
          v (Polynomial.aeval (y * x⁻¹) (Polynomial.derivative (mvpolyPolySuppDef_4 Φ))) := by
        rw [h_mem_hyp_2526, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (polynomial_rings_le_of_mvpoly_poly_lem_174 hp _ hsle.le h_val_hyp_170)) hsle
      rw [Valuation.map_add_eq_of_lt_left v h1, h_mem_hyp_2526]
    have hab : ℂ⟮x⁻¹, y * x⁻¹⟯ = ⊤ := by
      rw [eq_top_iff, ← hxy]
      apply IntermediateField.adjoin_le_iff.mpr
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      have hs : x⁻¹ ∈ ℂ⟮x⁻¹, y * x⁻¹⟯ := IntermediateField.subset_adjoin ℂ _ (Set.mem_insert _ _)
      have hw : y * x⁻¹ ∈ ℂ⟮x⁻¹, y * x⁻¹⟯ :=
        IntermediateField.subset_adjoin ℂ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rcases hz with rfl | rfl
      · simpa using inv_mem hs
      · have h1 := mul_mem hw (inv_mem hs)
        rwa [inv_inv, mul_assoc, inv_mul_cancel₀ hx0, mul_one] at h1
    set PolynomialRingsNs1206 : Derivation ℂ L L := (-(x ^ 2)) • E with h_step_hyp_52820
    have h_step_hyp_4904 : PolynomialRingsNs1206 x⁻¹ = 1 := by
      show -(x ^ 2) * E x⁻¹ = 1
      rw [Derivation.leibniz_inv, hE, smul_eq_mul, mul_one]
      field_simp
    obtain ⟨h1, h2, h3⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_358 hL core_arithmetic_eq_lem_15176 hπ hab hsle.le h_val_hyp_170 G hG h_tendsto_hyp_40 PolynomialRingsNs1206 h_step_hyp_4904
      Polynomial.separable_X (by simpa using hs0) (by simpa using hsle)
    simp only [Polynomial.aeval_X] at h1
    rw [polynomial_rings_eq_lem_6422 hp hx0] at h1
    refine ⟨by omega, ?_⟩
    have h_ne_zero_hyp_2026 : E π ≠ 0 := by
      intro h
      apply h2
      show -(x ^ 2) * E π = 0
      rw [h, mul_zero]
    have hx2 : -(x ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hx0)
    have h4 := polynomial_rings_eq_lem_1502 hp hx2 h_ne_zero_hyp_2026
    rw [show -(x ^ 2) * E π = PolynomialRingsNs1206 π from rfl, h3, Valuation.map_neg, polynomial_rings_eq_lem_3880 hp hx0] at h4
    omega

theorem polynomial_rings_eq_lem_2136 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) : IsPolynomialRingsIffPred48 (a * b) = IsPolynomialRingsIffPred48 a + IsPolynomialRingsIffPred48 b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp [IsPolynomialRingsIffPred48, ← WithZero.coe_mul]
  ring

theorem polynomial_rings_eq_lem_4396 (a : Γ) (ha : a ≠ 0) (k : ℤ) : IsPolynomialRingsIffPred48 (a ^ k) = k * IsPolynomialRingsIffPred48 a := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  simp [IsPolynomialRingsIffPred48, ← WithZero.coe_zpow]

theorem polynomial_rings_iff_lem_538 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (h : matrixLinearDef_900 a = matrixLinearDef_900 b) :
    a ≤ b ↔ IsPolynomialRingsIffPred48 b ≤ IsPolynomialRingsIffPred48 a := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp [IsPolynomialRingsIffPred48, matrixLinearDef_900] at h ⊢
  rw [← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  simp [h]

theorem polynomial_rings_iff_lem_352 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  simp [IsPolynomialRingsIffPred48]
  rfl

theorem polynomial_rings_iff_lem_126 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : v a ≤ v b ↔ IsPolynomialRingsIffPred48 (v b) ≤ IsPolynomialRingsIffPred48 (v a) :=
  polynomial_rings_iff_lem_538 _ _ ((v.ne_zero_iff).mpr ha) ((v.ne_zero_iff).mpr hb) (by rw [core_arithmetic_eq_lem_15176.1, core_arithmetic_eq_lem_15176.1])

theorem polynomial_rings_iff_lem_284 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {a : L} (ha : a ≠ 0) : v a < 1 ↔ 0 < IsPolynomialRingsIffPred48 (v a) := by
  have h := polynomial_rings_iff_lem_126 core_arithmetic_eq_lem_15176 one_ne_zero ha
  rw [v.map_one, polynomial_rings_iff_lem_352] at h
  rw [← not_le, h, not_le]

theorem polynomial_rings_iff_lem_492 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {a : L} (ha : a ≠ 0) : 1 < v a ↔ IsPolynomialRingsIffPred48 (v a) < 0 := by
  have h2 := polynomial_rings_iff_lem_126 core_arithmetic_eq_lem_15176 ha one_ne_zero
  rw [v.map_one, polynomial_rings_iff_lem_352] at h2
  rw [← not_le, h2, not_le]

theorem polynomial_rings_eq_lem_1880 {L : Type} [Field L] (v : Valuation L Γ) {a b : L}
    (ha : a ≠ 0) (hb : b ≠ 0) : IsPolynomialRingsIffPred48 (v (a * b)) = IsPolynomialRingsIffPred48 (v a) + IsPolynomialRingsIffPred48 (v b) := by
  rw [v.map_mul]
  exact polynomial_rings_eq_lem_2136 _ _ ((v.ne_zero_iff).mpr ha) ((v.ne_zero_iff).mpr hb)

theorem polynomial_rings_eq_lem_1632 {L : Type} [Field L] (v : Valuation L Γ) {a : L}
    (ha : a ≠ 0) (k : ℤ) : IsPolynomialRingsIffPred48 (v (a ^ k)) = k * IsPolynomialRingsIffPred48 (v a) := by
  rw [map_zpow₀]
  exact polynomial_rings_eq_lem_4396 _ ((v.ne_zero_iff).mpr ha) k

theorem polynomial_rings_eq_lem_4338 {L : Type} [Field L] (v : Valuation L Γ) {a : L}
    (ha : a ≠ 0) : IsPolynomialRingsIffPred48 (v a⁻¹) = -IsPolynomialRingsIffPred48 (v a) := by
  have h := polynomial_rings_eq_lem_1632 v ha (-1)
  rw [zpow_neg_one] at h
  rw [h]; ring

theorem sum_eq_zero_lem_22 {L : Type} [Field L] [Algebra ℂ L] (hL : MatrixLinearNs232 ℂ L) (g : L) (hg : g ≠ 0) :
    ∃ Z : Finset (Valuation L Γ), (∀ v ∈ Z, IsMvpolyPolyExistsPred78 v) ∧ (∀ v, IsMvpolyPolyExistsPred78 v → v ∉ Z → IsPolynomialRingsIffPred48 (v g) = 0) ∧
      ∑ v ∈ Z, IsPolynomialRingsIffPred48 (v g) = 0 := by
  by_cases ht : Transcendental ℂ g
  · have hti : Transcendental ℂ g⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
    obtain ⟨-, T1, h1, s1⟩ := finrank_sum_iff_lem_4 hL g ht 0
    obtain ⟨-, MatrixLinearNs352, h2, s2⟩ := finrank_sum_iff_lem_4 hL g⁻¹ hti 0
    simp only [map_zero, sub_zero] at h1 h2 s1 s2
    have hadj : ℂ⟮g⁻¹⟯ = ℂ⟮g⟯ := by
      apply le_antisymm
      · rw [adjoin_simple_le_iff]; exact inv_mem (mem_adjoin_simple_self ℂ g)
      · rw [adjoin_simple_le_iff]; simpa using inv_mem (mem_adjoin_simple_self ℂ g⁻¹)
    rw [hadj] at s2
    have hdis : Disjoint T1 MatrixLinearNs352 := by
      rw [Finset.disjoint_left]
      intro v hv1 matrix_linear_eq_lem_4296
      have a1 := (h1 v).1 hv1
      have a2 := (h2 v).1 matrix_linear_eq_lem_4296
      have mvpoly_poly_eq_lem_1986 := (polynomial_rings_iff_lem_284 a1.1.1 hg).1 a1.2
      have polynomial_rings_eq_lem_4406 := (polynomial_rings_iff_lem_284 a2.1.1 (inv_ne_zero hg)).1 a2.2
      rw [polynomial_rings_eq_lem_4338 v hg] at polynomial_rings_eq_lem_4406
      omega
    refine ⟨T1 ∪ MatrixLinearNs352, ?_, ?_, ?_⟩
    · intro v core_arithmetic_eq_lem_15176
      rcases Finset.mem_union.mp core_arithmetic_eq_lem_15176 with h | h
      · exact ((h1 v).1 h).1
      · exact ((h2 v).1 h).1
    · intro v core_arithmetic_eq_lem_15176 hn
      have n1 : ¬ v g < 1 := fun h => hn (Finset.mem_union_left _ ((h1 v).2 ⟨core_arithmetic_eq_lem_15176, h⟩))
      have polynomial_rings_not_lem_24 : ¬ v g⁻¹ < 1 := fun h => hn (Finset.mem_union_right _ ((h2 v).2 ⟨core_arithmetic_eq_lem_15176, h⟩))
      rw [polynomial_rings_iff_lem_284 core_arithmetic_eq_lem_15176.1 hg] at n1
      rw [polynomial_rings_iff_lem_284 core_arithmetic_eq_lem_15176.1 (inv_ne_zero hg), polynomial_rings_eq_lem_4338 v hg] at polynomial_rings_not_lem_24
      omega
    · rw [Finset.sum_union hdis]
      have e1 : ∑ v ∈ T1, IsPolynomialRingsIffPred48 (v g) = (finrank ℂ⟮g⟯ L : ℤ) := by
        rw [← s1]
        push_cast
        refine Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_
        have := (polynomial_rings_iff_lem_284 ((h1 v).1 core_arithmetic_eq_lem_15176).1.1 hg).1 ((h1 v).1 core_arithmetic_eq_lem_15176).2
        rw [Int.toNat_of_nonneg this.le]
      have e2 : ∑ v ∈ MatrixLinearNs352, IsPolynomialRingsIffPred48 (v g) = -(finrank ℂ⟮g⟯ L : ℤ) := by
        rw [← s2]
        push_cast
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_
        have := (polynomial_rings_iff_lem_284 ((h2 v).1 core_arithmetic_eq_lem_15176).1.1 (inv_ne_zero hg)).1 ((h2 v).1 core_arithmetic_eq_lem_15176).2
        rw [Int.toNat_of_nonneg this.le, polynomial_rings_eq_lem_4338 v hg]
        ring
      rw [e1, e2]
      ring
  · obtain ⟨c, hc⟩ := hL.2 g (not_not.mp ht)
    refine ⟨∅, by simp, fun v core_arithmetic_eq_lem_15176 _ => ?_, by simp⟩
    rw [← hc]
    exact core_arithmetic_eq_lem_15176.1.2 c

theorem sum_eq_zero_lem_162 {L : Type} [Field L] [Algebra ℂ L] (hL : MatrixLinearNs232 ℂ L) (g : L)
    (hg : g ≠ 0) (U : Finset (Valuation L Γ)) (hU : ∀ v ∈ U, IsMvpolyPolyExistsPred78 v)
    (hout : ∀ v, IsMvpolyPolyExistsPred78 v → v ∉ U → IsPolynomialRingsIffPred48 (v g) = 0) : ∑ v ∈ U, IsPolynomialRingsIffPred48 (v g) = 0 := by
  obtain ⟨Z, IsConvexMeasureExistsPred82, h_mem_hyp_336, h_le_hyp_12500⟩ := sum_eq_zero_lem_22 hL g hg
  have e1 : ∑ v ∈ U, IsPolynomialRingsIffPred48 (v g) = ∑ v ∈ U ∪ Z, IsPolynomialRingsIffPred48 (v g) := by
    apply Finset.sum_subset Finset.subset_union_left
    intro v core_arithmetic_eq_lem_15176 hn
    have hz : v ∈ Z := by
      rcases Finset.mem_union.mp core_arithmetic_eq_lem_15176 with h | h
      · exact absurd h hn
      · exact h
    rw [hout v (IsConvexMeasureExistsPred82 v hz) hn]
  have e2 : ∑ v ∈ Z, IsPolynomialRingsIffPred48 (v g) = ∑ v ∈ U ∪ Z, IsPolynomialRingsIffPred48 (v g) := by
    apply Finset.sum_subset Finset.subset_union_right
    intro v core_arithmetic_eq_lem_15176 hn
    have hu : v ∈ U := by
      rcases Finset.mem_union.mp core_arithmetic_eq_lem_15176 with h | h
      · exact h
      · exact absurd h hn
    rw [h_mem_hyp_336 v (hU v hu) hn]
  rw [e1, ← e2, h_le_hyp_12500]

theorem polynomial_rings_eq_lem_2516 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    (n : ℤ) (hn : n ≠ 0) : v (n : L) = 1 := by
  have e : algebraMap ℂ L (n : ℂ) = (n : L) := map_intCast _ n
  have h0 : (n : L) ≠ 0 := by
    rw [← e]
    exact (map_ne_zero _).2 (Int.cast_ne_zero.mpr hn)
  have matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 (v (n : L)) = 0 := by
    rw [← e]
    exact core_arithmetic_eq_lem_15176.2 (n : ℂ)
  apply le_antisymm
  · rw [← v.map_one, polynomial_rings_iff_lem_126 core_arithmetic_eq_lem_15176 h0 one_ne_zero, v.map_one, polynomial_rings_iff_lem_352, matrix_linear_eq_lem_1488]
  · rw [← v.map_one, polynomial_rings_iff_lem_126 core_arithmetic_eq_lem_15176 one_ne_zero h0, v.map_one, polynomial_rings_iff_lem_352, matrix_linear_eq_lem_1488]

theorem polynomial_rings_le_lem_192 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    (n : ℤ) : v (n : L) ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · exact (polynomial_rings_eq_lem_2516 core_arithmetic_eq_lem_15176 n hn).le

theorem poly_le_lem_32 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    (f : Polynomial ℤ) (x : L) (hx : v x ≤ 1) : v (Polynomial.aeval x f) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i _
  rw [zsmul_eq_mul, v.map_mul, v.map_pow]
  exact mul_le_one' (polynomial_rings_le_lem_192 core_arithmetic_eq_lem_15176 _) (pow_le_one' hx i)

theorem poly_nat_deg_eq_lem_16 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place ℂ v) (f : Polynomial ℤ) (hf : f ≠ 0) (x : L) (hx : 1 < v x) :
    IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f)) = f.natDegree * IsPolynomialRingsIffPred48 (v x) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have h_step_hyp_14278 : IsPolynomialRingsIffPred48 (v x) < 0 := (polynomial_rings_iff_lem_492 core_arithmetic_eq_lem_15176 hx0).1 hx
  set n := f.natDegree with hn
  have hlc : f.coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have h_ne_zero_hyp_1492 : (f.coeff n : L) * x ^ n ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hlc) (pow_ne_zero _ hx0)
  have deriv_coeff_nat_deg_le_lem_6 : ∀ i : ℕ, IsPolynomialRingsIffPred48 (v (x ^ i)) = i * IsPolynomialRingsIffPred48 (v x) := by
    intro i
    have := polynomial_rings_eq_lem_1632 v hx0 (i : ℤ)
    rwa [zpow_natCast] at this
  have h_step_hyp_20802 : IsPolynomialRingsIffPred48 (v ((f.coeff n : L) * x ^ n)) = n * IsPolynomialRingsIffPred48 (v x) := by
    rw [polynomial_rings_eq_lem_1880 v (Int.cast_ne_zero.mpr hlc) (pow_ne_zero _ hx0),
      polynomial_rings_eq_lem_2516 core_arithmetic_eq_lem_15176 _ hlc, polynomial_rings_iff_lem_352, deriv_coeff_nat_deg_le_lem_6]
    ring
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ]
  have hlt : v (∑ i ∈ Finset.range n, f.coeff i • x ^ i) < v (f.coeff n • x ^ n) := by
    rw [zsmul_eq_mul]
    apply v.map_sum_lt ((v.ne_zero_iff).mpr h_ne_zero_hyp_1492)
    intro i hi
    rw [zsmul_eq_mul]
    have hi' := Finset.mem_range.mp hi
    by_cases hc : f.coeff i = 0
    · rw [hc]
      simp only [Int.cast_zero, zero_mul, v.map_zero]
      exact zero_lt_iff.mpr ((v.ne_zero_iff).mpr h_ne_zero_hyp_1492)
    · have h0 : (f.coeff i : L) * x ^ i ≠ 0 :=
        mul_ne_zero (Int.cast_ne_zero.mpr hc) (pow_ne_zero _ hx0)
      rw [← not_le, polynomial_rings_iff_lem_126 core_arithmetic_eq_lem_15176 h_ne_zero_hyp_1492 h0, h_step_hyp_20802,
        polynomial_rings_eq_lem_1880 v (Int.cast_ne_zero.mpr hc) (pow_ne_zero _ hx0), polynomial_rings_eq_lem_2516 core_arithmetic_eq_lem_15176 _ hc,
        polynomial_rings_iff_lem_352, deriv_coeff_nat_deg_le_lem_6]
      have : (i : ℤ) < n := by exact_mod_cast hi'
      rw [not_le]
      nlinarith
  rw [v.map_add_eq_of_lt_right hlt, zsmul_eq_mul, h_step_hyp_20802]

theorem poly_coeff_nat_deg_le_lem_16 {K : Type} [Field K] (p0 p1 q0 witt_subspace_eq_lem_336 r : K) (a b : ℕ) :
    (Polynomial.C r * ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ a *
      (Polynomial.C q0 + Polynomial.C witt_subspace_eq_lem_336 * Polynomial.X) ^ b)).natDegree ≤ a + b ∧
    (Polynomial.C r * ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ a *
      (Polynomial.C q0 + Polynomial.C witt_subspace_eq_lem_336 * Polynomial.X) ^ b)).coeff (a + b) =
      r * (p1 ^ a * witt_subspace_eq_lem_336 ^ b) := by
  have hA : (Polynomial.C p0 + Polynomial.C p1 * Polynomial.X).natDegree ≤ 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_linear_le
  have hB : (Polynomial.C q0 + Polynomial.C witt_subspace_eq_lem_336 * Polynomial.X).natDegree ≤ 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_linear_le
  have coreArithmeticDef_2748 : (Polynomial.C p0 + Polynomial.C p1 * Polynomial.X).coeff 1 = p1 := by simp
  have artinGaloisDef_92 : (Polynomial.C q0 + Polynomial.C witt_subspace_eq_lem_336 * Polynomial.X).coeff 1 = witt_subspace_eq_lem_336 := by simp
  have hAa : ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ a).natDegree ≤ a := by
    simpa using Polynomial.natDegree_pow_le_of_le a hA
  have h_step_hyp_18248 : ((Polynomial.C q0 + Polynomial.C witt_subspace_eq_lem_336 * Polynomial.X) ^ b).natDegree ≤ b := by
    simpa using Polynomial.natDegree_pow_le_of_le b hB
  have h_poly_coeff_eq_hyp : ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ a).coeff a = p1 ^ a := by
    simpa [coreArithmeticDef_2748] using Polynomial.coeff_pow_of_natDegree_le (m := a) hA
  have h_poly_coeff_eq_hyp_2 : ((Polynomial.C q0 + Polynomial.C witt_subspace_eq_lem_336 * Polynomial.X) ^ b).coeff b = witt_subspace_eq_lem_336 ^ b := by
    simpa [artinGaloisDef_92] using Polynomial.coeff_pow_of_natDegree_le (m := b) hB
  refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans
    (Polynomial.natDegree_mul_le.trans (add_le_add hAa h_step_hyp_18248)), ?_⟩
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_mul_add_eq_of_natDegree_le hAa h_step_hyp_18248, h_poly_coeff_eq_hyp, h_poly_coeff_eq_hyp_2]

theorem mvpoly_poly_coeff_le_lem_166 {K : Type} [Field K] (Φ : MvPolynomial (Fin 2) K) (D : ℕ)
    (hD : Φ.totalDegree ≤ D) (p0 p1 q0 witt_subspace_eq_lem_336 : K) :
    (MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
      Polynomial.C q0 + Polynomial.C witt_subspace_eq_lem_336 * Polynomial.X] Φ).natDegree ≤ D ∧
    (MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
      Polynomial.C q0 + Polynomial.C witt_subspace_eq_lem_336 * Polynomial.X] Φ).coeff D =
      MvPolynomial.eval ![p1, witt_subspace_eq_lem_336] (homogeneousComponent D Φ) := by
  have hsum : ∀ d : Fin 2 →₀ ℕ, (d.sum fun _ e => e) = d 0 + d 1 := by
    intro d
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  have matrix_linear_eq_lem_5150 : MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
      Polynomial.C q0 + Polynomial.C witt_subspace_eq_lem_336 * Polynomial.X] Φ = ∑ d ∈ Φ.support,
      Polynomial.C (Φ.coeff d) *
        ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ d 0 *
          (Polynomial.C q0 + Polynomial.C witt_subspace_eq_lem_336 * Polynomial.X) ^ d 1) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Fin.prod_univ_two, Polynomial.algebraMap_eq]
  rw [matrix_linear_eq_lem_5150]
  constructor
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro d hd
    have := MvPolynomial.le_totalDegree hd
    rw [hsum] at this
    exact (poly_coeff_nat_deg_le_lem_16 p0 p1 q0 witt_subspace_eq_lem_336 _ (d 0) (d 1)).1.trans (by omega)
  · rw [Polynomial.finsetSum_coeff, MvPolynomial.homogeneousComponent_apply, map_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    have h1 := MvPolynomial.le_totalDegree hd
    rw [hsum] at h1
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
    split_ifs with h
    · rw [← h, (poly_coeff_nat_deg_le_lem_16 p0 p1 q0 witt_subspace_eq_lem_336 _ (d 0) (d 1)).2, MvPolynomial.eval_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      exact lt_of_le_of_lt (poly_coeff_nat_deg_le_lem_16 p0 p1 q0 witt_subspace_eq_lem_336 _ (d 0) (d 1)).1 (by omega)

theorem mvpoly_poly_eq_lem_2552 (H : MvPolynomial (Fin 2) ℂ) (r : ℂ) :
    Polynomial.eval r (MvPolynomial.aeval ![1, Polynomial.X] H) = MvPolynomial.eval ![1, r] H := by
  rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  have e : (fun i => Polynomial.aeval r (![(1 : Polynomial ℂ), Polynomial.X] i)) = ![1, r] := by
    funext i
    fin_cases i <;> simp
  rw [e]
  rfl

theorem mvpoly_poly_eq_zero_lem_296 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : CoreArithmeticNs230 n c f Φ L x y) :
    ∃ MatrixLinearNs766 IsPolynomialRingsExistsPred146 : ℂ, MvPolynomial.eval ![MatrixLinearNs766, IsPolynomialRingsExistsPred146] Φ = 0 ∧ matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 MatrixLinearNs766 IsPolynomialRingsExistsPred146 0 = 0 := by
  have hD : 1 ≤ Φ.totalDegree := by
    by_contra h0
    have h_deriv_hyp_28 : Φ.totalDegree = 0 := by omega
    have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h_deriv_hyp_28
    have hirr := hP.complex_analytic_eq_zero_of_mvpoly_poly_lem_12.1
    rw [hc] at hirr
    by_cases hz : Φ.coeff 0 = 0
    · rw [hz, map_zero] at hirr
      exact hirr.ne_zero rfl
    · exact hirr.not_isUnit ((isUnit_iff_ne_zero.mpr hz).map MvPolynomial.C)
  set H := homogeneousComponent Φ.totalDegree Φ with hH
  obtain ⟨h_step_hyp_8400, -, hcop⟩ := hP.inf (MvPolynomial.aeval ![1, Polynomial.X] H) rfl
  set t := MvPolynomial.aeval ![(1 : Polynomial ℂ), Polynomial.X] H with ht
  have h_step_hyp_592 : t ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at h_step_hyp_8400
    omega
  have key : ∃ p0 p1 q0 witt_subspace_eq_lem_336 : ℂ,
      (MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
        Polynomial.C q0 + Polynomial.C witt_subspace_eq_lem_336 * Polynomial.X] Φ).coeff Φ.totalDegree ≠ 0 ∧
      ∀ s : ℂ, matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 (p0 + p1 * s) (q0 + witt_subspace_eq_lem_336 * s) 0 = 0 := by
    by_cases h2 : c 0 2 = 0
    · have h1 : c 0 1 ≠ 0 := by
        intro h1
        have hl : matrix_linear_prop_of_mvpoly_poly_lem_16 c 0 1 (Polynomial.X : Polynomial ℂ) 0 = 0 := by simp [matrix_linear_prop_of_mvpoly_poly_lem_16, h1, h2]
        have hu := hcop 0
        rw [hl, isCoprime_zero_right] at hu
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      refine ⟨-(c 0 0 : ℂ) / (c 0 1 : ℂ), 0, 0, 1, ?_, ?_⟩
      · rw [(mvpoly_poly_coeff_le_lem_166 Φ _ le_rfl _ _ _ _).2]
        have h_log_height_le_hyp_16 := homogeneousComponent_isHomogeneous Φ.totalDegree Φ
        have h_step_hyp_52890 : H.totalDegree ≤ Φ.totalDegree := by
          by_cases h_ne_zero_hyp_280 : H = 0
          · rw [h_ne_zero_hyp_280, MvPolynomial.totalDegree_zero]
            exact Nat.zero_le _
          · exact (h_log_height_le_hyp_16.totalDegree h_ne_zero_hyp_280).le
        have := (mvpoly_poly_coeff_le_lem_166 (K := ℂ) H _ h_step_hyp_52890 1 0 0 1).2
        rw [MvPolynomial.homogeneousComponent_eq_self h_log_height_le_hyp_16] at this
        rw [← this]
        have e : MvPolynomial.aeval ![Polynomial.C (1 : ℂ) + Polynomial.C 0 * Polynomial.X,
            Polynomial.C 0 + Polynomial.C 1 * Polynomial.X] H = t := by
          rw [ht]
          congr 1
          ext i
          fin_cases i <;> simp
        rw [e]
        have hlc := Polynomial.leadingCoeff_ne_zero.mpr h_step_hyp_592
        rwa [Polynomial.leadingCoeff, h_step_hyp_8400] at hlc
      · intro s
        have : ((c 0 1 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h1
        simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, h2]
        field_simp
        push_cast
        ring
    · refine ⟨0, 1, -(c 0 0 : ℂ) / (c 0 2 : ℂ), -(c 0 1 : ℂ) / (c 0 2 : ℂ), ?_, ?_⟩
      · rw [(mvpoly_poly_coeff_le_lem_166 Φ _ le_rfl _ _ _ _).2]
        obtain ⟨u, w, huw⟩ := hcop 0
        intro h0
        have := congrArg (Polynomial.eval (-(c 0 1 : ℂ) / (c 0 2 : ℂ))) huw
        have h2' : ((c 0 2 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h2
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, ht, mvpoly_poly_eq_lem_2552,
          hH, h0] at this
        simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_intCast,
          Polynomial.eval_X, Polynomial.eval_one, mul_zero, zero_add,
          mul_one] at this
        field_simp at this
        ring_nf at this
        simp at this
      · intro s
        have : ((c 0 2 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h2
        simp only [matrix_linear_prop_of_mvpoly_poly_lem_16]
        field_simp
        ring
  obtain ⟨p0, p1, q0, witt_subspace_eq_lem_336, matrix_linear_eq_lem_10524, matrixLinearDef_1242⟩ := key
  set g := MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
    Polynomial.C q0 + Polynomial.C witt_subspace_eq_lem_336 * Polynomial.X] Φ with hg
  have hgd : g.natDegree = Φ.totalDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (mvpoly_poly_coeff_le_lem_166 Φ _ le_rfl _ _ _ _).1 matrix_linear_eq_lem_10524
  have hg0 : g ≠ 0 := by
    rintro h
    rw [h, Polynomial.natDegree_zero] at hgd
    omega
  obtain ⟨t0, matrix_linear_exists_lem_1318⟩ := IsAlgClosed.exists_root g (by
    rw [Polynomial.degree_eq_natDegree hg0, hgd]
    exact_mod_cast (by omega : Φ.totalDegree ≠ 0))
  refine ⟨p0 + p1 * t0, q0 + witt_subspace_eq_lem_336 * t0, ?_, matrixLinearDef_1242 t0⟩
  rw [Polynomial.IsRoot, hg, ← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply] at matrix_linear_exists_lem_1318
  have e : (fun i => Polynomial.aeval t0 (![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
      Polynomial.C q0 + Polynomial.C witt_subspace_eq_lem_336 * Polynomial.X] i)) = ![p0 + p1 * t0, q0 + witt_subspace_eq_lem_336 * t0] := by
    funext i
    fin_cases i <;> simp
  rw [e] at matrix_linear_exists_lem_1318
  exact matrix_linear_exists_lem_1318

theorem nat_deg_lt_of_mvpoly_poly_lem_8 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : CoreArithmeticNs230 n c f Φ L x y) : 0 < f.natDegree := by
  obtain ⟨MatrixLinearNs766, IsPolynomialRingsExistsPred146, h1, h2⟩ := mvpoly_poly_eq_zero_lem_296 n c f Φ x y hP
  have hx := hP.cover.2 MatrixLinearNs766 IsPolynomialRingsExistsPred146 h1 (Or.inr ⟨0, h2⟩)
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    exact hP.cover.1.1.ne_zero (by simp)
  by_contra h0
  have hc := Polynomial.eq_C_of_natDegree_eq_zero (by omega : f.natDegree = 0)
  rw [hc, Polynomial.aeval_C, eq_intCast, Int.cast_eq_zero] at hx
  rw [hx, map_zero] at hc
  exact core_arithmetic_eq_zero_lem_46 hc

theorem polynomial_rings_prop_of_mvpoly_poly_lem_604 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : CoreArithmeticNs230 n c f Φ L x y) (E : Derivation ℂ L L)
    (hE : E x = 1) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ IsMvpolyPolyExistsPred78 v ∧ v (Polynomial.aeval x f) < 1)
    (φ : L) (hφ : φ ≠ 0) (S : Finset (Valuation L Γ)) (m : Valuation L Γ → ℤ)
    (hS : ∀ v ∈ S, IsMvpolyPolyExistsPred78 v) (hm : ∀ v, v ∉ S → m v = 0)
    (hreg : ∀ v, IsMvpolyPolyExistsPred78 v → ∀ π : L, IsPolynomialRingsIffPred48 (v π) = 1 → v φ ≤ v (π ^ m v * E π)) :
    2 * (Φ.totalDegree : ℤ) + ∑ v ∈ S, m v ≤ ∑ v ∈ T, (IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f)) - 1) := by
  have hL := hP.field.1
  have hxt : Transcendental ℂ x := hP.field.2.1
  have hx0 : x ≠ 0 := hxt.ne_zero
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    exact hP.cover.1.1.ne_zero (by simp)
  have mvpoly_poly_coeff_eq_lem_106 : f.map (algebraMap ℤ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int (algebraMap ℤ ℂ))).2 core_arithmetic_eq_zero_lem_46
  have hfx : Polynomial.aeval x f ≠ 0 := by
    intro h
    apply hxt
    refine ⟨f.map (algebraMap ℤ ℂ), mvpoly_poly_coeff_eq_lem_106, ?_⟩
    rw [Polynomial.aeval_map_algebraMap]
    exact h
  have IsPolyCoeffNatDegLePred6 := nat_deg_lt_of_mvpoly_poly_lem_8 n c f Φ x y hP
  have nat_deg_lt_fld_2 : ∀ (v : Valuation L Γ) (π : L), IsPolynomialRingsIffPred48 (v π) = 1 → π ≠ 0 := by
    rintro v π h rfl
    simp [IsPolynomialRingsIffPred48] at h
  obtain ⟨IsArtinGaloisExistsPred224, h_step_hyp_59316, h_step_hyp_63214, -⟩ := sum_eq_zero_lem_22 hL x hx0
  set P := IsArtinGaloisExistsPred224.filter (fun v => 1 < v x) with h_step_hyp_50862
  have hP' : ∀ v, v ∈ P ↔ IsMvpolyPolyExistsPred78 v ∧ 1 < v x := by
    intro v
    rw [h_step_hyp_50862, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h_step_hyp_59316 v h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_contra hn
      have h3 := h_step_hyp_63214 v h1 hn
      have h4 := (polynomial_rings_iff_lem_492 h1.1 hx0).1 h2
      omega
  have h_mem_hyp_2470 : ∀ v ∈ P, IsPolynomialRingsIffPred48 (v x) = -1 := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨hv1, matrix_linear_eq_lem_4296⟩ := (hP' v).1 core_arithmetic_eq_lem_15176
    obtain ⟨π, hπ⟩ := hv1.2
    exact ((poly_eq_zero_of_mvpoly_lem_2 n c f Φ x y hP E hE v hv1 π hπ).2.2 matrix_linear_eq_lem_4296).1
  have hPf : ∀ v ∈ P, IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f)) = -(f.natDegree : ℤ) := by
    intro v core_arithmetic_eq_lem_15176
    rw [poly_nat_deg_eq_lem_16 ((hP' v).1 core_arithmetic_eq_lem_15176).1.1 f core_arithmetic_eq_zero_lem_46 x ((hP' v).1 core_arithmetic_eq_lem_15176).2, h_mem_hyp_2470 v core_arithmetic_eq_lem_15176]
    ring
  have h_lt_hyp_770 : ∀ v ∈ T, 0 < IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f)) := fun v core_arithmetic_eq_lem_15176 =>
    (polynomial_rings_iff_lem_284 ((hT v).1 core_arithmetic_eq_lem_15176).1.1 hfx).1 ((hT v).1 core_arithmetic_eq_lem_15176).2
  have hdis : Disjoint T P := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    have := h_lt_hyp_770 v h1
    rw [hPf v h2] at this
    omega
  have hunit : ∀ v, IsMvpolyPolyExistsPred78 v → v ∉ T → v ∉ P → v x ≤ 1 ∧ v (Polynomial.aeval x f) = 1 := by
    intro v core_arithmetic_eq_lem_15176 h1 h2
    have hx1 : v x ≤ 1 := not_lt.mp fun h => h2 ((hP' v).2 ⟨core_arithmetic_eq_lem_15176, h⟩)
    refine ⟨hx1, le_antisymm (poly_le_lem_32 core_arithmetic_eq_lem_15176.1 f x hx1) ?_⟩
    exact not_lt.mp fun h => h1 ((hT v).2 ⟨core_arithmetic_eq_lem_15176, h⟩)
  have h_ideal_norm_ideal_hyp_2 : ∀ v ∈ T ∪ P, IsMvpolyPolyExistsPred78 v := by
    intro v core_arithmetic_eq_lem_15176
    rcases Finset.mem_union.mp core_arithmetic_eq_lem_15176 with h | h
    · exact ((hT v).1 h).1
    · exact ((hP' v).1 h).1
  have h_step_hyp_41832 := sum_eq_zero_lem_162 hL _ hfx (T ∪ P) h_ideal_norm_ideal_hyp_2 (by
    intro v core_arithmetic_eq_lem_15176 hn
    rw [Finset.mem_union, not_or] at hn
    rw [(hunit v core_arithmetic_eq_lem_15176 hn.1 hn.2).2, polynomial_rings_iff_lem_352])
  have h_sum_mem_hyp_60 : ∑ v ∈ P, IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f)) = ∑ v ∈ P, -(f.natDegree : ℤ) :=
    Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => by rw [hPf v core_arithmetic_eq_lem_15176]
  rw [Finset.sum_union hdis, h_sum_mem_hyp_60] at h_step_hyp_41832
  obtain ⟨T', hT', -, hsum'⟩ := poly_nat_deg_iff_of_mvpoly_lem n c f Φ x y hP
  have h_step_hyp_26376 : T' = T := Finset.ext fun v => by rw [hT', hT]
  subst h_step_hyp_26376
  have h_sum_mem_hyp_162 : ∑ v ∈ T', IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f)) = (Φ.totalDegree : ℤ) * f.natDegree := by
    have := congrArg (fun k : ℕ => (k : ℤ)) hsum'
    simp only [Nat.cast_sum, Nat.cast_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_
    rw [Int.toNat_of_nonneg (h_lt_hyp_770 v core_arithmetic_eq_lem_15176).le]
  have h_sum_hyp_22 : (P.card : ℤ) = Φ.totalDegree := by
    have e : ∑ v ∈ P, -(f.natDegree : ℤ) = -(f.natDegree : ℤ) * P.card := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [h_sum_mem_hyp_162, e] at h_step_hyp_41832
    have hd : (0 : ℤ) < f.natDegree := by exact_mod_cast IsPolyCoeffNatDegLePred6
    have : (f.natDegree : ℤ) * ((Φ.totalDegree : ℤ) - P.card) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · omega
    · linarith
  obtain ⟨h_step_hyp_37238, h_step_hyp_42610, h_step_hyp_61694, -⟩ := sum_eq_zero_lem_22 hL φ hφ
  set U := S ∪ (T' ∪ P) ∪ h_step_hyp_37238 with h_step_hyp_7584
  have hU : ∀ v ∈ U, IsMvpolyPolyExistsPred78 v := by
    intro v core_arithmetic_eq_lem_15176
    rcases Finset.mem_union.mp core_arithmetic_eq_lem_15176 with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact hS v h
      · exact h_ideal_norm_ideal_hyp_2 v h
    · exact h_step_hyp_42610 v h
  have h_step_hyp_46744 := sum_eq_zero_lem_162 hL φ hφ U hU (fun v core_arithmetic_eq_lem_15176 hn => h_step_hyp_61694 v core_arithmetic_eq_lem_15176 fun h =>
    hn (Finset.mem_union_right _ h))
  let w : Valuation L Γ → ℤ := fun v =>
    (if v ∈ T' then 1 - IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f)) else 0) + (if v ∈ P then 2 else 0)
  have h_abs_hyp_36 : ∀ v ∈ U, m v + w v ≤ IsPolynomialRingsIffPred48 (v φ) := by
    intro v core_arithmetic_eq_lem_15176
    have hv1 := hU v core_arithmetic_eq_lem_15176
    obtain ⟨π, hπ⟩ := hv1.2
    have hπ' := nat_deg_lt_fld_2 v π hπ
    have h := hreg v hv1 π hπ
    have h_step_hyp_4904 : E π ≠ 0 := by
      intro h0
      rw [h0, mul_zero, v.map_zero, le_zero_iff, v.zero_iff] at h
      exact hφ h
    have coeff_ne_zero_of_val_lem : π ^ m v * E π ≠ 0 := mul_ne_zero (zpow_ne_zero _ hπ') h_step_hyp_4904
    rw [polynomial_rings_iff_lem_126 hv1.1 hφ coeff_ne_zero_of_val_lem, polynomial_rings_eq_lem_1880 v (zpow_ne_zero _ hπ') h_step_hyp_4904,
      polynomial_rings_eq_lem_1632 v hπ', hπ] at h
    obtain ⟨PolynomialRingsNs1186, MatrixLinearNs1124, PolynomialRingsNs2176⟩ := poly_eq_zero_of_mvpoly_lem_2 n c f Φ x y hP E hE v hv1 π hπ
    have hw : w v = IsPolynomialRingsIffPred48 (v (E π)) := by
      by_cases h1 : v ∈ T'
      · have h2 : v ∉ P := Finset.disjoint_left.mp hdis h1
        simp only [w, h1, h2, ite_true, ite_false, add_zero]
        rw [PolynomialRingsNs1186 ((hT v).1 h1).2]
      · by_cases h2 : v ∈ P
        · simp only [w, h1, h2, ite_true, ite_false, zero_add]
          rw [(PolynomialRingsNs2176 ((hP' v).1 h2).2).2]
        · simp only [w, h1, h2, ite_false, add_zero]
          obtain ⟨hx1, hf1⟩ := hunit v hv1 h1 h2
          rw [MatrixLinearNs1124 hx1 hf1]
    rw [hw]
    linarith
  have hsub : ∀ {A : Finset (Valuation L Γ)}, A ⊆ U → ∀ g : Valuation L Γ → ℤ,
      ∑ v ∈ U, (if v ∈ A then g v else 0) = ∑ v ∈ A, g v := by
    intro A hA g
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hA]
  have hSU : S ⊆ U := fun v h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have hTU : T' ⊆ U := fun v h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have h_eq_hyp_6392 : P ⊆ U := fun v h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  have h_le_hyp_5492 : ∑ v ∈ U, m v = ∑ v ∈ S, m v := by
    symm
    apply Finset.sum_subset hSU
    intro v _ hn
    rw [hm v hn]
  have h_mem_hyp_2694 : ∑ v ∈ U, w v = ∑ v ∈ T', (1 - IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f))) +
      ∑ v ∈ P, (2 : ℤ) := by
    simp only [w, Finset.sum_add_distrib]
    rw [hsub hTU, hsub h_eq_hyp_6392]
  have h_le_hyp_7034 : ∑ v ∈ U, (m v + w v) ≤ ∑ v ∈ U, IsPolynomialRingsIffPred48 (v φ) := Finset.sum_le_sum h_abs_hyp_36
  rw [Finset.sum_add_distrib, h_le_hyp_5492, h_mem_hyp_2694, h_step_hyp_46744, Finset.sum_const, nsmul_eq_mul] at h_le_hyp_7034
  have linear_recurrence_eq_lem_486 : ∑ v ∈ T', (IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f)) - 1) =
      -∑ v ∈ T', (1 - IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [linear_recurrence_eq_lem_486]
  linarith

def polynomialRingsDef_798 (n : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem polynomial_rings_eq_lem_5316 (n : ℤ) : IsPolynomialRingsIffPred48 (polynomialRingsDef_798 n) = n := by
  unfold IsPolynomialRingsIffPred48 polynomialRingsDef_798
  rw [dif_neg WithZero.coe_ne_zero]
  simp

theorem polynomial_rings_eq_lem_1116 (m n : ℤ) :
    polynomialRingsDef_798 m * polynomialRingsDef_798 n = polynomialRingsDef_798 (m + n) := by
  unfold polynomialRingsDef_798
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  show toLex (((0 : ℝ), -m) + ((0 : ℝ), -n)) = _
  simp only [Prod.mk_add_mk, add_zero]
  ring_nf

theorem polynomial_rings_iff_lem_138 : polynomialRingsDef_798 0 = 1 := by
  unfold polynomialRingsDef_798
  simp
  rfl

theorem polynomial_rings_iff_lem_244 (m n : ℤ) : polynomialRingsDef_798 m ≤ polynomialRingsDef_798 n ↔ n ≤ m := by
  unfold polynomialRingsDef_798
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem polynomial_rings_iff_lem_236 (m n : ℤ) : polynomialRingsDef_798 m < polynomialRingsDef_798 n ↔ n < m := by
  rw [lt_iff_not_ge, polynomial_rings_iff_lem_244]
  omega

theorem polynomial_rings_eq_zero_lem_394 (γ : Γ) (h0 : γ ≠ 0) (hl : matrixLinearDef_900 γ = 0) : γ = polynomialRingsDef_798 (IsPolynomialRingsIffPred48 γ) := by
  unfold matrixLinearDef_900 at hl
  unfold IsPolynomialRingsIffPred48 polynomialRingsDef_798
  rw [dif_neg h0] at hl ⊢
  rw [neg_neg]
  conv_lhs => rw [← WithZero.coe_unzero h0]
  congr 1
  have hx : ∀ q : ℝ ×ₗ ℤ, (ofLex q).1 = 0 → q = toLex ((0 : ℝ), (ofLex q).2) := by
    intro q hq
    rw [← hq]
    rfl
  exact congrArg Multiplicative.ofAdd (hx _ hl)

theorem polynomial_rings_eq_zero_lem_28 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  rw [← polynomial_rings_iff_lem_138, polynomial_rings_eq_lem_5316]

theorem polynomial_rings_ne_zero_lem_202 : IsPolynomialRingsIffPred48 (0 : Γ) = 0 := by
  unfold IsPolynomialRingsIffPred48
  simp

theorem polynomial_rings_eq_lem_3008 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place K v) {g : L} (hg : g ≠ 0) : v g = polynomialRingsDef_798 (IsPolynomialRingsIffPred48 (v g)) :=
  polynomial_rings_eq_zero_lem_394 _ ((Valuation.ne_zero_iff v).2 hg) (core_arithmetic_eq_lem_15176.1 g)

theorem polynomial_rings_eq_lem_2968 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place K v) {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) :
    IsPolynomialRingsIffPred48 (v (g * h)) = IsPolynomialRingsIffPred48 (v g) + IsPolynomialRingsIffPred48 (v h) := by
  rw [map_mul, polynomial_rings_eq_lem_3008 core_arithmetic_eq_lem_15176 hg, polynomial_rings_eq_lem_3008 core_arithmetic_eq_lem_15176 hh, polynomial_rings_eq_lem_1116, polynomial_rings_eq_lem_5316,
    polynomial_rings_eq_lem_5316, polynomial_rings_eq_lem_5316]

theorem polynomial_rings_eq_lem_1954 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place K v) {g : L} (hg : g ≠ 0) (n : ℕ) : IsPolynomialRingsIffPred48 (v (g ^ n)) = n * IsPolynomialRingsIffPred48 (v g) := by
  induction n with
  | zero => simp [polynomial_rings_eq_zero_lem_28]
  | succ k ih =>
    rw [pow_succ, polynomial_rings_eq_lem_2968 core_arithmetic_eq_lem_15176 (pow_ne_zero _ hg) hg, ih]
    push_cast
    ring

theorem polynomial_rings_eq_lem_110 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place K v) {g : L} (hg : g ≠ 0) : IsPolynomialRingsIffPred48 (v g⁻¹) = - IsPolynomialRingsIffPred48 (v g) := by
  have h := polynomial_rings_eq_lem_2968 core_arithmetic_eq_lem_15176 hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg, map_one] at h
  have h1 := polynomial_rings_eq_zero_lem_28
  omega

theorem polynomial_rings_iff_lem_264 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place K v) {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) : v g ≤ v h ↔ IsPolynomialRingsIffPred48 (v h) ≤ IsPolynomialRingsIffPred48 (v g) := by
  rw [polynomial_rings_eq_lem_3008 core_arithmetic_eq_lem_15176 hg, polynomial_rings_eq_lem_3008 core_arithmetic_eq_lem_15176 hh, polynomial_rings_iff_lem_244, polynomial_rings_eq_lem_5316,
    polynomial_rings_eq_lem_5316]

theorem polynomial_rings_iff_lem_92 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place K v) {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) : v g < v h ↔ IsPolynomialRingsIffPred48 (v h) < IsPolynomialRingsIffPred48 (v g) := by
  rw [polynomial_rings_eq_lem_3008 core_arithmetic_eq_lem_15176 hg, polynomial_rings_eq_lem_3008 core_arithmetic_eq_lem_15176 hh, polynomial_rings_iff_lem_236, polynomial_rings_eq_lem_5316,
    polynomial_rings_eq_lem_5316]

theorem polynomial_rings_iff_lem_434 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place K v) {g : L} (hg : g ≠ 0) : v g ≤ 1 ↔ 0 ≤ IsPolynomialRingsIffPred48 (v g) := by
  rw [polynomial_rings_eq_lem_3008 core_arithmetic_eq_lem_15176 hg, ← polynomial_rings_iff_lem_138, polynomial_rings_iff_lem_244, polynomial_rings_eq_lem_5316]

theorem polynomial_rings_iff_lem_544 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place K v) {g : L} (hg : g ≠ 0) : v g < 1 ↔ 0 < IsPolynomialRingsIffPred48 (v g) := by
  rw [polynomial_rings_eq_lem_3008 core_arithmetic_eq_lem_15176 hg, ← polynomial_rings_iff_lem_138, polynomial_rings_iff_lem_236, polynomial_rings_eq_lem_5316]

theorem polynomial_rings_eq_lem_4460 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place K v) {q : K} (hq : q ≠ 0) : v (algebraMap K L q) = 1 := by
  rw [polynomial_rings_eq_lem_3008 core_arithmetic_eq_lem_15176 ((map_ne_zero _).2 hq), core_arithmetic_eq_lem_15176.2 q, polynomial_rings_iff_lem_138]

theorem polynomial_rings_le_lem_1580 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place K v) (q : K) : v (algebraMap K L q) ≤ 1 := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [polynomial_rings_eq_lem_4460 core_arithmetic_eq_lem_15176 hq]

theorem polynomial_rings_le_lem_1238 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place K v) (c : ℤ) : v (c : L) ≤ 1 := by
  have h := polynomial_rings_le_lem_1580 core_arithmetic_eq_lem_15176 (c : K)
  rwa [map_intCast] at h

theorem polynomial_rings_eq_lem_3364 {K L : Type} [Field K] [Field L] [Algebra K L]
    {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place K v) {g : L} (hg : g ≠ 0) (h : IsPolynomialRingsIffPred48 (v g) = 0) : v g = 1 := by
  rw [polynomial_rings_eq_lem_3008 core_arithmetic_eq_lem_15176 hg, h, polynomial_rings_iff_lem_138]

theorem poly_le_lem_2 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place ℂ v) (P : Polynomial ℂ) {r : L} (hr : v r ≤ 1) :
    v (Polynomial.aeval r P) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply Valuation.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (polynomial_rings_le_lem_1580 core_arithmetic_eq_lem_15176 _) (pow_le_one' hr i)

theorem matrix_det_ne_zero_of_sum_lem_8 (c : Fin 4 → Fin 3 → ℤ)
    (hon : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = matrix_linear_prop_of_mvpoly_poly_lem_16 c z x y) :
    Matrix.det (fun i j : Fin 3 => c (Fin.castSucc i) j) ≠ 0 := by
  obtain ⟨matrix_linear_mem_lem_1776, x1, core_arithmetic_le_lem_1694, h1⟩ := hon ![1, -1, 0, 0] (by simp [Fin.sum_univ_four])
  obtain ⟨matrix_linear_ne_zero_lem_38, core_arithmetic_le_lem_5742, y2, h2⟩ := hon ![0, 1, -1, 0] (by simp [Fin.sum_univ_four])
  obtain ⟨matrix_linear_mem_lem_616, core_arithmetic_le_lem_5916, h_val_hyp_172, h3⟩ := hon ![0, 0, 1, -1] (by simp [Fin.sum_univ_four])
  let B : Matrix (Fin 3) (Fin 3) ℤ := fun i j => c (Fin.castSucc i) j
  let P : Matrix (Fin 3) (Fin 3) ℤ := fun j k => ![![matrix_linear_mem_lem_1776, x1, core_arithmetic_le_lem_1694], ![matrix_linear_ne_zero_lem_38, core_arithmetic_le_lem_5742, y2], ![matrix_linear_mem_lem_616, core_arithmetic_le_lem_5916, h_val_hyp_172]] k j
  have h_step_hyp_40716 : B * P = !![1, 0, 0; -1, 1, 0; 0, -1, 1] := by
    ext i k
    have e1 := congrFun h1 (Fin.castSucc i)
    have e2 := congrFun h2 (Fin.castSucc i)
    have matrix_linear_eq_lem_9940 := congrFun h3 (Fin.castSucc i)
    simp only [matrix_linear_prop_of_mvpoly_poly_lem_16] at e1 e2 matrix_linear_eq_lem_9940
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases k <;>
      simp [B, P] at e1 e2 matrix_linear_eq_lem_9940 ⊢ <;> linarith
  have diff_det_eq_of_matrix_lem_6 : B.det * P.det = 1 := by
    rw [← Matrix.det_mul, h_step_hyp_40716, Matrix.det_fin_three]
    simp
  intro h
  change B.det = 0 at h
  rw [h, zero_mul] at diff_det_eq_of_matrix_lem_6
  exact zero_ne_one diff_det_eq_of_matrix_lem_6

theorem polynomial_rings_exists_of_sum_lem (c : Fin 4 → Fin 3 → ℤ)
    (hon : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = matrix_linear_prop_of_mvpoly_poly_lem_16 c z x y)
    (K : Type) [Field K] [CharZero K] (x0 sumDef_200 : K) : ∃ i, matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x0 sumDef_200 i ≠ 0 := by
  let B : Matrix (Fin 3) (Fin 3) ℤ := fun i j => c (Fin.castSucc i) j
  have hB : B.det ≠ 0 := matrix_det_ne_zero_of_sum_lem_8 c hon
  by_contra core_arithmetic_eq_lem_7230
  simp only [not_exists, ne_eq, not_not] at core_arithmetic_eq_lem_7230
  let matrixDef_876 : Matrix (Fin 3) (Fin 3) K := fun i j => (c (Fin.castSucc i) j : K)
  have hBK : (Int.castRingHom K).mapMatrix B = matrixDef_876 := by
    ext i j
    rfl
  have hK : matrixDef_876.det ≠ 0 := by
    rw [← hBK, ← RingHom.map_det]
    simpa using hB
  have core_arithmetic_eq_lem_15176 : Matrix.mulVec matrixDef_876 ![1, x0, sumDef_200] = 0 := by
    ext i
    have := core_arithmetic_eq_lem_7230 (Fin.castSucc i)
    simp only [matrix_linear_prop_of_mvpoly_poly_lem_16] at this
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, matrixDef_876]
    fin_cases i <;> simpa using this
  have h0 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hK core_arithmetic_eq_lem_15176) 0
  simp at h0

theorem polynomial_rings_eq_of_sum_lem_12 (c : Fin 4 → Fin 3 → ℤ)
    (hon : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = matrix_linear_prop_of_mvpoly_poly_lem_16 c z x y)
    {L : Type} [Field L] [Algebra ℂ L] (x y g : L) (hg : g ≠ 0) (a : Fin 4 → ℂ)
    (ha : ∀ i, matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i = algebraMap ℂ L (a i) * g) : ∃ q : ℂ, x = algebraMap ℂ L q := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  let B : Matrix (Fin 3) (Fin 3) ℤ := fun i j => c (Fin.castSucc i) j
  have hB : B.det ≠ 0 := matrix_det_ne_zero_of_sum_lem_8 c hon
  let A := B.adjugate
  have hAB : A * B = B.det • (1 : Matrix (Fin 3) (Fin 3) ℤ) := Matrix.adjugate_mul B
  let u : Fin 3 → L := ![1, x, y]
  have hl : ∀ k, matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y (Fin.castSucc k) = ∑ j, (B k j : L) * u j := by
    intro k
    simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_three, B, u]
  have h_step_hyp_56512 : ∀ r j, ∑ k, (A r k : L) * (B k j : L) = if r = j then (B.det : L) else 0 := by
    intro r j
    have e := congrFun (congrFun hAB r) j
    rw [Matrix.mul_apply] at e
    have e' := congrArg (fun z : ℤ => (z : L)) e
    simp only [Int.cast_sum, Int.cast_mul] at e'
    rw [e']
    simp [Matrix.one_apply]
  have key : ∀ r, ∑ k, (A r k : L) * matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y (Fin.castSucc k) = (B.det : L) * u r := by
    intro r
    simp_rw [hl, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, h_step_hyp_56512]
    simp
  let α : Fin 3 → ℂ := fun r => ∑ k, (A r k : ℂ) * a (Fin.castSucc k)
  have hα : ∀ r, algebraMap ℂ L (α r) * g = (B.det : L) * u r := by
    intro r
    rw [← key r]
    simp only [α, map_sum, map_mul, map_intCast, Finset.sum_mul, ha, mul_assoc]
  have h0 := hα 0
  have h1 := hα 1
  simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h0 h1
  have hd : (B.det : L) ≠ 0 := by exact_mod_cast hB
  have ha0 : algebraMap ℂ L (α 0) ≠ 0 := by
    intro h
    rw [h, zero_mul] at h0
    exact hd h0.symm
  refine ⟨α 1 / α 0, ?_⟩
  rw [map_div₀, eq_div_iff ha0]
  apply mul_right_cancel₀ hg
  linear_combination x * h0 - h1

theorem tot_deg_le_of_mvpoly_poly_lem_182 (Φ : MvPolynomial (Fin 2) ℂ) (hirr : Irreducible Φ) :
    1 ≤ Φ.totalDegree := by
  by_contra h
  have h0 : Φ.totalDegree = 0 := by omega
  have hC := totalDegree_eq_zero_iff_eq_C.1 h0
  rw [hC] at hirr
  by_cases hq : Φ.coeff 0 = 0
  · rw [hq, map_zero] at hirr
    exact not_irreducible_zero hirr
  · exact hirr.not_isUnit ((isUnit_iff_ne_zero.2 hq).map C)

theorem mvpoly_poly_coeff_ne_zero_lem_10 (m : Fin 2 →₀ ℕ) : m.degree = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

theorem coeff_tot_deg_ne_zero_of_mvpoly_poly_lem_8 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (hP : CoreArithmeticNs230 n c f Φ L x y) : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  have hpos := tot_deg_le_of_mvpoly_poly_lem_182 Φ hP.complex_analytic_eq_zero_of_mvpoly_poly_lem_12.1
  have IsPolyCoeffNatDegLePred6 := (hP.inf _ rfl).1
  have hle : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree ≤ Φ.totalDegree - 1 := by
    rw [homogeneousComponent_apply, map_sum]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    rw [Finset.mem_filter, MvPolynomial.mem_support_iff] at hm
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
    have hm1 : m 1 < Φ.totalDegree := by
      rw [mvpoly_poly_coeff_ne_zero_lem_10] at hm
      by_contra hc
      have hm0 : m 0 = 0 := by omega
      apply hm.1
      have : m = Finsupp.single 1 Φ.totalDegree := by
        ext i
        fin_cases i <;> simp <;> omega
      rw [this, h0]
    calc (algebraMap ℂ (Polynomial ℂ) (Φ.coeff m) * Polynomial.X ^ m 1).natDegree
        ≤ m 1 := by
          rw [Polynomial.algebraMap_apply]
          exact Polynomial.natDegree_C_mul_X_pow_le _ _
      _ ≤ Φ.totalDegree - 1 := by omega
  omega

theorem polynomial_rings_not_of_mvpoly_poly_lem_2 (Φ : MvPolynomial (Fin 2) ℂ)
    (hlead : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) {L : Type} [Field L] [Algebra ℂ L]
    {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v) (x y : L) (hx : x ≠ 0) (hΦ : aeval ![x, y] Φ = 0)
    (h1 : 1 < v y) (h2 : v x < v y) : False := by
  set de := Φ.totalDegree with hde
  set ms : Fin 2 →₀ ℕ := Finsupp.single 1 de with hms
  have hy : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at h1
    exact not_lt_of_ge zero_le h1
  have h_step_hyp_62362 : IsPolynomialRingsIffPred48 (v y) < 0 := by
    have := (polynomial_rings_iff_lem_92 core_arithmetic_eq_lem_15176 one_ne_zero hy).1 (by rwa [map_one])
    rwa [map_one, polynomial_rings_eq_zero_lem_28] at this
  have h_step_hyp_51336 : IsPolynomialRingsIffPred48 (v y) < IsPolynomialRingsIffPred48 (v x) := (polynomial_rings_iff_lem_92 core_arithmetic_eq_lem_15176 hx hy).1 h2
  let t : (Fin 2 →₀ ℕ) → L := fun m => algebraMap ℂ L (Φ.coeff m) * (x ^ m 0 * y ^ m 1)
  have hsum : aeval ![x, y] Φ = ∑ m ∈ Φ.support, t m := by
    rw [aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [t, Fin.prod_univ_two]
  have h_supp_mem_hyp_12 : ms ∈ Φ.support := MvPolynomial.mem_support_iff.2 hlead
  have matrix_linear_eq_lem_1488 : ∀ m, Φ.coeff m ≠ 0 →
      t m ≠ 0 ∧ IsPolynomialRingsIffPred48 (v (t m)) = m 0 * IsPolynomialRingsIffPred48 (v x) + m 1 * IsPolynomialRingsIffPred48 (v y) := by
    intro m hm
    have coeff_ne_zero_of_val_lem : algebraMap ℂ L (Φ.coeff m) ≠ 0 := (map_ne_zero _).2 hm
    have h0 : IsPolynomialRingsIffPred48 (v (algebraMap ℂ L (Φ.coeff m))) = 0 := core_arithmetic_eq_lem_15176.2 (Φ.coeff m)
    have hxy : x ^ m 0 * y ^ m 1 ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)
    refine ⟨mul_ne_zero coeff_ne_zero_of_val_lem hxy, ?_⟩
    rw [polynomial_rings_eq_lem_2968 core_arithmetic_eq_lem_15176 coeff_ne_zero_of_val_lem hxy, polynomial_rings_eq_lem_2968 core_arithmetic_eq_lem_15176 (pow_ne_zero _ hx) (pow_ne_zero _ hy),
      polynomial_rings_eq_lem_1954 core_arithmetic_eq_lem_15176 hx, polynomial_rings_eq_lem_1954 core_arithmetic_eq_lem_15176 hy, h0, zero_add]
  obtain ⟨core_arithmetic_eq_lem_4152, hto⟩ := matrix_linear_eq_lem_1488 ms (MvPolynomial.mem_support_iff.1 h_supp_mem_hyp_12)
  have hlt : v (∑ m ∈ Φ.support.erase ms, t m) < v (t ms) := by
    apply Valuation.map_sum_lt _ ((Valuation.ne_zero_iff v).2 core_arithmetic_eq_lem_4152)
    intro m hm
    rw [Finset.mem_erase, MvPolynomial.mem_support_iff] at hm
    obtain ⟨hmn, hmo⟩ := matrix_linear_eq_lem_1488 m hm.2
    rw [polynomial_rings_iff_lem_92 core_arithmetic_eq_lem_15176 hmn core_arithmetic_eq_lem_4152, hto, hmo]
    have matrix_linear_eq_lem_5466 : m 0 + m 1 ≤ de := by
      have := le_totalDegree (MvPolynomial.mem_support_iff.2 hm.2)
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
    have h_le_hyp_3794 : ((m 0 : ℕ) : ℤ) + (m 1 : ℕ) ≤ (de : ℤ) := by exact_mod_cast matrix_linear_eq_lem_5466
    have e1 : ((ms 0 : ℕ) : ℤ) = 0 := by simp [ms]
    have e2 : ((ms 1 : ℕ) : ℤ) = de := by simp [ms]
    rw [e1, e2]
    by_cases h0 : m 0 = 0
    · have h_eq_hyp_8490 : m 1 < de := by
        by_contra hc
        apply hm.1
        ext i
        fin_cases i <;> simp [ms] <;> omega
      have h_step_hyp_18510 : ((m 1 : ℕ) : ℤ) < de := by exact_mod_cast h_eq_hyp_8490
      rw [h0]
      push_cast
      nlinarith
    · have h_deriv_hyp_28 : (1 : ℤ) ≤ ((m 0 : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
      nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_51336.le (by omega : (0 : ℤ) ≤ ((m 0 : ℕ) : ℤ)),
        mul_nonneg (by omega : (0 : ℤ) ≤ (de : ℤ)     - (m 0 : ℕ) - (m 1 : ℕ))
          (by omega : (0 : ℤ) ≤ - IsPolynomialRingsIffPred48 (v y))]
  have abs_sum_le_lem_246 : v (aeval ![x, y] Φ) = v (t ms) := by
    rw [hsum, ← Finset.add_sum_erase _ _ h_supp_mem_hyp_12, Valuation.map_add_eq_of_lt_left _ hlt]
  rw [hΦ, map_zero] at abs_sum_le_lem_246
  exact (Valuation.ne_zero_iff v).2 core_arithmetic_eq_lem_4152 abs_sum_le_lem_246.symm

theorem poly_tot_deg_lt_of_mvpoly_lem (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L]
    {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v) (x y : L) (hΦ : aeval ![x, y] Φ = 0) (hx : x ≠ 0)
    (hs : v x⁻¹ < 1) (hr : v (y / x) ≤ 1) :
    v (Polynomial.aeval (y / x)
      (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ)) < 1 := by
  set de := Φ.totalDegree with hde
  set r := y / x with h_step_hyp_22344
  have hy : y = r * x := by rw [h_step_hyp_22344]; field_simp
  set T : (Fin 2 →₀ ℕ) → L :=
    fun m => algebraMap ℂ L (Φ.coeff m) * r ^ (m 1) * x⁻¹ ^ (de - (m 0 + m 1)) with hT
  have IsPolyCoeffNatDegLePred6 : ∀ m ∈ Φ.support, m 0 + m 1 ≤ de := by
    intro m hm
    have := le_totalDegree hm
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using this
  have hsum : x ^ de * ∑ m ∈ Φ.support, T m = 0 := by
    rw [← hΦ]
    conv_rhs => rw [Φ.as_sum]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [hT, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h := IsPolyCoeffNatDegLePred6 m hm
    obtain ⟨k, hk⟩ : ∃ k, de = m 0 + m 1 + k := ⟨de - (m 0 + m 1), by omega⟩
    rw [hk, show m 0 + m 1 + k - (m 0 + m 1) = k by omega, hy, mul_pow, inv_pow]
    field_simp
    ring
  have h_step_hyp_1454 : ∑ m ∈ Φ.support, T m = 0 :=
    (mul_eq_zero.1 hsum).resolve_left (pow_ne_zero _ hx)
  have htop : Polynomial.aeval r
      (aeval ![1, Polynomial.X] (homogeneousComponent de Φ) : Polynomial ℂ) =
      ∑ m ∈ Φ.support with m.degree = de, T m := by
    rw [homogeneousComponent_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have matrix_linear_eq_zero_lem_508 : m 0 + m 1 = de := by
      have := (Finset.mem_filter.1 hm).2
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using this
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [hT, matrix_linear_eq_zero_lem_508, Nat.sub_self, pow_zero, mul_one]
    simp
  have h_prod_mem_hyp_4 : v (∑ m ∈ Φ.support with ¬ m.degree = de, T m) < 1 := by
    apply Valuation.map_sum_lt v one_ne_zero
    intro m hm
    obtain ⟨hm1, matrix_linear_eq_zero_lem_508⟩ := Finset.mem_filter.1 hm
    have hlt : m 0 + m 1 < de := by
      have h := IsPolyCoeffNatDegLePred6 m hm1
      have : m.degree = m 0 + m 1 := by simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
      omega
    simp only [hT, map_mul, map_pow]
    have h1 : v (algebraMap ℂ L (Φ.coeff m)) * v r ^ (m 1) ≤ 1 :=
      mul_le_one' (polynomial_rings_le_lem_1580 core_arithmetic_eq_lem_15176 _) (pow_le_one' hr _)
    have h2 : v x⁻¹ ^ (de - (m 0 + m 1)) < 1 := pow_lt_one' hs (by omega)
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) h2
  have hsplit := Finset.sum_filter_add_sum_filter_not Φ.support (fun m => m.degree = de) T
  rw [h_step_hyp_1454, ← htop] at hsplit
  rw [eq_neg_of_add_eq_zero_left hsplit, Valuation.map_neg]
  exact h_prod_mem_hyp_4

theorem polynomial_rings_eq_of_mvpoly_poly_lem_878 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (hP : CoreArithmeticNs230 n c f Φ L x y) {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v) (hx : 1 < v x) :
    ∀ j, v (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y j) = v x := by
  have hΦ := hP.field.2.2.2.1
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hxo : IsPolynomialRingsIffPred48 (v x) < 0 :=
    lt_of_not_ge fun h => (not_le.2 hx) ((polynomial_rings_iff_lem_434 core_arithmetic_eq_lem_15176 hx0).2 h)
  have hs : v x⁻¹ < 1 := (polynomial_rings_iff_lem_544 core_arithmetic_eq_lem_15176 (inv_ne_zero hx0)).2 (by
    rw [polynomial_rings_eq_lem_110 core_arithmetic_eq_lem_15176 hx0]
    omega)
  have hyx : v y ≤ v x := by
    by_contra h
    push Not at h
    exact polynomial_rings_not_of_mvpoly_poly_lem_2 Φ (coeff_tot_deg_ne_zero_of_mvpoly_poly_lem_8 n c f Φ x y hP) core_arithmetic_eq_lem_15176 x y hx0 hΦ (lt_trans hx h) h
  have hr : v (y / x) ≤ 1 := by
    by_cases hy0 : y = 0
    · simp [hy0]
    rw [div_eq_mul_inv, polynomial_rings_iff_lem_434 core_arithmetic_eq_lem_15176 (mul_ne_zero hy0 (inv_ne_zero hx0)),
      polynomial_rings_eq_lem_2968 core_arithmetic_eq_lem_15176 hy0 (inv_ne_zero hx0), polynomial_rings_eq_lem_110 core_arithmetic_eq_lem_15176 hx0]
    have := (polynomial_rings_iff_lem_264 core_arithmetic_eq_lem_15176 hy0 hx0).1 hyx
    omega
  intro j
  have htop := poly_tot_deg_lt_of_mvpoly_lem Φ core_arithmetic_eq_lem_15176 x y hΦ hx0 hs hr
  obtain ⟨A, B, hAB⟩ := (hP.inf _ rfl).2.2 j
  have he := congrArg (Polynomial.aeval (y / x)) hAB
  simp only [map_add, map_mul, map_one] at he
  have hl : Polynomial.aeval (y / x) (matrix_linear_prop_of_mvpoly_poly_lem_16 c (0 : Polynomial ℂ) 1 Polynomial.X j) =
      (c j 1 : L) + (c j 2 : L) * (y / x) := by
    simp [matrix_linear_prop_of_mvpoly_poly_lem_16]
  rw [hl] at he
  set l := (c j 1 : L) + (c j 2 : L) * (y / x) with h_step_hyp_316
  have hA := poly_le_lem_2 core_arithmetic_eq_lem_15176 A hr
  have hB := poly_le_lem_2 core_arithmetic_eq_lem_15176 B hr
  have h1 : v (Polynomial.aeval (y / x) A * Polynomial.aeval (y / x)
      (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hA) htop
  have h2 : v (Polynomial.aeval (y / x) B * l) = 1 := by
    have : Polynomial.aeval (y / x) B * l = 1 + -(Polynomial.aeval (y / x) A *
        Polynomial.aeval (y / x)
          (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ)) := by
      rw [← he]
      ring
    rw [this, Valuation.map_add_eq_of_lt_left, map_one]
    rw [Valuation.map_neg, map_one]
    exact h1
  have val_fld_1682 : v l ≤ 1 := by
    rw [h_step_hyp_316]
    apply Valuation.map_add_le v (polynomial_rings_le_lem_1238 core_arithmetic_eq_lem_15176 _)
    rw [map_mul]
    exact mul_le_one' (polynomial_rings_le_lem_1238 core_arithmetic_eq_lem_15176 _) hr
  have hlv : v l = 1 := by
    refine le_antisymm val_fld_1682 ?_
    rw [map_mul] at h2
    calc (1 : Γ) = v (Polynomial.aeval (y / x) B) * v l := h2.symm
      _ ≤ v l := mul_le_of_le_one_left' hB
  have matrixLinearDef_1242 : matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y j = x * (l + (c j 0 : L) * x⁻¹) := by
    simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, h_step_hyp_316]
    field_simp
    ring
  rw [matrixLinearDef_1242, map_mul, Valuation.map_add_eq_of_lt_left, hlv, mul_one]
  rw [hlv, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (polynomial_rings_le_lem_1238 core_arithmetic_eq_lem_15176 _)) hs

theorem mvpoly_poly_eq_lem_2308 {A : Type} [CommRing A] (φ : MvPolynomial (Fin 2) ℂ →+* A)
    (f : Polynomial ℤ) :
    φ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) = Polynomial.aeval (φ (X 0)) f :=
  (Polynomial.aeval_algHom_apply φ.toIntAlgHom (X 0) f).symm

theorem poly_exists_of_mvpoly_lem_4 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (hP : CoreArithmeticNs230 n c f Φ L x y) (v : Valuation L Γ) (core_arithmetic_eq_lem_15176 : IsMvpolyPolyExistsPred78 v) (hx : v x ≤ 1) :
    (∀ i, v (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i) ≤ 1) ∧ (∃ j, v (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y j) = 1) ∧
      (∀ i, v (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i) < 1 → v (Polynomial.aeval x f) < 1) := by
  have matrix_linear_eq_lem_8968 : Place ℂ v := core_arithmetic_eq_lem_15176.1
  have hx0 : x ≠ 0 := fun h => hP.field.2.1 (h ▸ isAlgebraic_zero)
  have hy : v y ≤ 1 := by
    by_contra hy
    replace hy := not_le.1 hy
    exact polynomial_rings_not_of_mvpoly_poly_lem_2 Φ (coeff_tot_deg_ne_zero_of_mvpoly_poly_lem_8 n c f Φ x y hP) matrix_linear_eq_lem_8968 x y hx0 hP.field.2.2.2.1 hy
      (lt_of_le_of_lt hx hy)
  have hle : ∀ i, v (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i) ≤ 1 := by
    intro i
    unfold matrix_linear_prop_of_mvpoly_poly_lem_16
    refine v.map_add_le (v.map_add_le ?_ ?_) ?_
    · rw [mul_one]; exact polynomial_rings_le_lem_1238 matrix_linear_eq_lem_8968 _
    · rw [map_mul]; exact mul_le_one' (polynomial_rings_le_lem_1238 matrix_linear_eq_lem_8968 _) hx
    · rw [map_mul]; exact mul_le_one' (polynomial_rings_le_lem_1238 matrix_linear_eq_lem_8968 _) hy
  obtain ⟨x0, sumDef_200, hE⟩ := mvpoly_poly_iff_lem_124 hP.field.1 v core_arithmetic_eq_lem_15176 x y hx hy
  have matrixLinearDef_1242 : ∀ i, v (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i) < 1 ↔ matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x0 sumDef_200 i = 0 := by
    intro i
    have h := hE (C (c i 0 : ℂ) + C (c i 1 : ℂ) * X 0 + C (c i 2 : ℂ) * X 1)
    simpa [matrix_linear_prop_of_mvpoly_poly_lem_16] using h
  have h_step_hyp_7622 : eval ![x0, sumDef_200] Φ = 0 := by
    have h := (hE Φ).1
    rw [hP.field.2.2.2.1, map_zero] at h
    exact h zero_lt_one
  have h_le_hyp_8228 : aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) =
      Polynomial.aeval x f := by
    have h := mvpoly_poly_eq_lem_2308 (aeval ![x, y] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom f
    simpa using h
  have hfC : eval ![x0, sumDef_200] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) =
      Polynomial.aeval x0 f := by
    have h := mvpoly_poly_eq_lem_2308 (eval ![x0, sumDef_200]) f
    simpa using h
  refine ⟨hle, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := polynomial_rings_exists_of_sum_lem c hP.combinatorics_graph_eq_lem_462 ℂ x0 sumDef_200
    exact ⟨j, le_antisymm (hle j) (not_lt.1 fun h => hj ((matrixLinearDef_1242 j).1 h))⟩
  · intro i hi
    have h0 : Polynomial.aeval x0 f = 0 := hP.cover.2 x0 sumDef_200 h_step_hyp_7622 (Or.inr ⟨i, (matrixLinearDef_1242 i).1 hi⟩)
    have h := (hE (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f)).2
    rw [hfC, h_le_hyp_8228] at h
    exact h h0

theorem polynomial_rings_exists_of_mvpoly_poly_lem_6 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : CoreArithmeticNs230 n c f Φ L x y) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ IsMvpolyPolyExistsPred78 v ∧ v (Polynomial.aeval x f) < 1) :
    (∀ v, IsMvpolyPolyExistsPred78 v → ∀ i, 1 ≤ nat_deg_exists_lem v (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y) i →
      v ∈ T ∧ nat_deg_exists_lem v (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y) i = IsPolynomialRingsIffPred48 (v (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i))) ∧
    (¬ IsWittSubspaceExistsPred316 ℂ (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y) (fun _ e => e = 0 ∨ 7 ≤ e) →
      ∃ v ∈ T, ∃ i, 1 ≤ IsPolynomialRingsIffPred48 (v (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i)) ∧ IsPolynomialRingsIffPred48 (v (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i)) ≤ 6) ∧
    ∃ i j, Transcendental ℂ (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i / matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y j) := by
  have h_step_hyp_18522 := hP.field
  have hx0 : x ≠ 0 := fun h => h_step_hyp_18522.2.1 (h ▸ isAlgebraic_zero)
  have coeff_ne_zero_of_val_lem : ∀ i, matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i ≠ 0 := h_step_hyp_18522.2.2.2.2.2.1
  have hnA : ∀ v : Valuation L Γ, ∃ j, norm_le_lem v (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y) = v (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y j) := by
    intro v
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i))
    exact ⟨j, hj⟩
  have h_step_hyp_59630 : ∀ v : Valuation L Γ, Place ℂ v → ∀ i, 1 < v x → nat_deg_exists_lem v (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y) i = 0 := by
    intro v core_arithmetic_eq_lem_15176 i hx
    have h := polynomial_rings_eq_of_mvpoly_poly_lem_878 n c f Φ x y hP core_arithmetic_eq_lem_15176 hx
    obtain ⟨j, hj⟩ := hnA v
    unfold nat_deg_exists_lem
    rw [hj, h i, h j, sub_self]
  have matrix_linear_le_lem_796 : ∀ v : Valuation L Γ, (∀ i, v (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i) ≤ 1) →
      (∃ j, v (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y j) = 1) → norm_le_lem v (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y) = 1 := by
    intro v hle ⟨j, hj⟩
    refine le_antisymm (Finset.sup_le fun i _ => hle i) ?_
    rw [← hj]
    exact Finset.le_sup (f := fun i => v (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i)) (Finset.mem_univ j)
  have hfo : ∀ v, IsMvpolyPolyExistsPred78 v → v x ≤ 1 → ∀ i,
      nat_deg_exists_lem v (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y) i = IsPolynomialRingsIffPred48 (v (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i)) ∧ 0 ≤ IsPolynomialRingsIffPred48 (v (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i)) ∧
        (1 ≤ IsPolynomialRingsIffPred48 (v (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i)) → v ∈ T) := by
    intro v core_arithmetic_eq_lem_15176 hx i
    obtain ⟨hle, hj, hf⟩ := poly_exists_of_mvpoly_lem_4 n c f Φ x y hP v core_arithmetic_eq_lem_15176 hx
    refine ⟨?_, (polynomial_rings_iff_lem_434 core_arithmetic_eq_lem_15176.1 (coeff_ne_zero_of_val_lem i)).1 (hle i), fun h1 =>
      (hT v).2 ⟨core_arithmetic_eq_lem_15176, hf i ((polynomial_rings_iff_lem_544 core_arithmetic_eq_lem_15176.1 (coeff_ne_zero_of_val_lem i)).2 (by omega))⟩⟩
    unfold nat_deg_exists_lem
    rw [matrix_linear_le_lem_796 v hle hj, polynomial_rings_eq_zero_lem_28, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro v core_arithmetic_eq_lem_15176 i hi
    by_cases hx : v x ≤ 1
    · obtain ⟨h1, -, h3⟩ := hfo v core_arithmetic_eq_lem_15176 hx i
      exact ⟨h3 (by omega), h1⟩
    · have := h_step_hyp_59630 v core_arithmetic_eq_lem_15176.1 i (not_le.1 hx)
      omega
  · intro hW
    simp only [IsWittSubspaceExistsPred316, not_forall, not_or, not_le] at hW
    obtain ⟨v, core_arithmetic_eq_lem_15176, ht, i, matrix_linear_eq_zero_lem_1390, h_step_hyp_55048⟩ := hW
    have hnp : IsMvpolyPolyExistsPred78 v := ⟨core_arithmetic_eq_lem_15176, ht⟩
    by_cases hx : v x ≤ 1
    · obtain ⟨h1, h2, h3⟩ := hfo v hnp hx i
      rw [h1] at matrix_linear_eq_zero_lem_1390 h_step_hyp_55048
      exact ⟨v, h3 (by omega), i, by omega, by omega⟩
    · have := h_step_hyp_59630 v core_arithmetic_eq_lem_15176 i (not_le.1 hx)
      omega
  · by_contra hno
    simp only [not_exists] at hno
    have ha : ∀ i, ∃ a : ℂ, matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i = algebraMap ℂ L a * matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y 0 := by
      intro i
      have matrix_linear_ne_zero_lem_686 : IsAlgebraic ℂ (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i / matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y 0) := by
        have h := hno i 0
        unfold Transcendental at h
        exact not_not.1 h
      obtain ⟨a, ha⟩ := h_step_hyp_18522.1.2 _ matrix_linear_ne_zero_lem_686
      exact ⟨a, by rw [ha, div_mul_cancel₀ _ (coeff_ne_zero_of_val_lem 0)]⟩
    choose a ha using ha
    obtain ⟨q, hq⟩ := polynomial_rings_eq_of_sum_lem_12 c hP.combinatorics_graph_eq_lem_462 x y _ (coeff_ne_zero_of_val_lem 0) a ha
    exact h_step_hyp_18522.2.1 (hq ▸ isAlgebraic_algebraMap q)

theorem poly_mem_lem_38 {L : Type} [Field L] [Algebra ℂ L] (O : ValuationSubring L)
    (hO : ∀ c : ℂ, algebraMap ℂ L c ∈ O) (q : Polynomial ℂ) {x : L} (hx : x ∈ O) :
    Polynomial.aeval x q ∈ O := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    exact mul_mem (hO c) (pow_mem hx n)

theorem polynomial_rings_mem_lem_504 {L : Type} [Field L] (O : ValuationSubring L) {x : L}
    (hx : x ^ 2 ∈ O) : x ∈ O := by
  rcases O.mem_or_inv_mem x with h | h
  · exact h
  · by_cases h0 : x = 0
    · rw [h0]; exact zero_mem O
    · have : x = x ^ 2 * x⁻¹ := by field_simp
      rw [this]; exact mul_mem hx h

theorem val_lt_lem_268 {L : Type} [Field L] (O : ValuationSubring L) {x : L} (hx : x ∈ O)
    (hx' : x⁻¹ ∉ O) : O.valuation x < 1 := by
  rw [← O.valuation_le_one_iff] at hx hx'
  rw [map_inv₀] at hx'
  refine lt_of_le_of_ne hx fun h => hx' ?_
  rw [h, inv_one]

theorem val_eq_lem_388 {L : Type} [Field L] (O : ValuationSubring L) {x : L} (hx0 : x ≠ 0)
    (hx : x ∈ O) (hx' : x⁻¹ ∈ O) : O.valuation x = 1 := by
  rw [← O.valuation_le_one_iff] at hx hx'
  have h1 : (1 : O.ValueGroup) = O.valuation x⁻¹ * O.valuation x := by
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  refine le_antisymm hx ?_
  calc (1 : O.ValueGroup) = O.valuation x⁻¹ * O.valuation x := h1
    _ ≤ 1 * O.valuation x := mul_le_mul_left hx' _
    _ = O.valuation x := one_mul _

theorem poly_deriv_eq_of_nat_deg_lem {L : Type} [Field L] [Algebra ℂ L] (p : Polynomial ℂ)
    (IsPolyCoeffNatDegLePred6 : p.natDegree = 3) (x : L) :
    Polynomial.aeval x p = algebraMap ℂ L (p.coeff 0) + algebraMap ℂ L (p.coeff 1) * x +
      algebraMap ℂ L (p.coeff 2) * x ^ 2 + algebraMap ℂ L (p.coeff 3) * x ^ 3 ∧
    Polynomial.aeval x (Polynomial.derivative p) = algebraMap ℂ L (p.coeff 1) +
      2 * algebraMap ℂ L (p.coeff 2) * x + 3 * algebraMap ℂ L (p.coeff 3) * x ^ 2 := by
  have hp : p = ∑ i ∈ Finset.range 4, Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow, IsPolyCoeffNatDegLePred6]
  constructor
  · conv_lhs => rw [hp]
    simp [Finset.sum_range_succ]
  · conv_lhs => rw [hp]
    have h2 : (algebraMap ℂ L) 2 = 2 := map_ofNat _ 2
    simp [Finset.sum_range_succ]
    linear_combination (x ^ 2 * algebraMap ℂ L (p.coeff 3)) * h2

theorem polynomial_rings_exists_of_poly_deriv_lem {L : Type} [Field L] [Algebra ℂ L] (p : Polynomial ℂ) (t z : L)
    (hp : Squarefree p) (IsPolyCoeffNatDegLePred6 : p.natDegree = 3) (hz : z ≠ 0)
    (h_norm_lt_hyp_2 : z ^ 2 = Polynomial.aeval t p)
    (hK : (2 * z) • KaehlerDifferential.D ℂ L z =
      Polynomial.aeval t (Polynomial.derivative p) • KaehlerDifferential.D ℂ L t)
    (O : ValuationSubring L) (hO : ∀ c : ℂ, algebraMap ℂ L c ∈ O) :
    ∃ c ∈ O, ∃ u ∈ O, z⁻¹ • KaehlerDifferential.D ℂ L t = c • KaehlerDifferential.D ℂ L u := by
  have hmem : ∀ x, x ∈ O ↔ O.valuation x ≤ 1 := fun x => (O.valuation_le_one_iff x).symm
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have h2 : (2 : L) ∈ O := by have h := hO 2; rwa [map_ofNat] at h
  have h_le_hyp_11598 : (2 : L) ≠ 0 := two_ne_zero
  set P' := Polynomial.aeval t (Polynomial.derivative p) with hP'
  by_cases ht : t ∈ O
  · have h_mem_hyp_2126 : z ∈ O := polynomial_rings_mem_lem_504 O (h_norm_lt_hyp_2 ▸ poly_mem_lem_38 O hO p ht)
    by_cases hzi : z⁻¹ ∈ O
    · exact ⟨z⁻¹, hzi, t, ht, rfl⟩
    have h_step_hyp_30824 := val_lt_lem_268 O h_mem_hyp_2126 hzi
    obtain ⟨a, b, hab⟩ : IsCoprime p (Polynomial.derivative p) :=
      PerfectField.separable_iff_squarefree.mpr hp
    have matrix_linear_eq_of_mvpoly_poly_lem_12 := congrArg (Polynomial.aeval t) hab
    simp only [map_add, map_mul, map_one] at matrix_linear_eq_of_mvpoly_poly_lem_12
    rw [← h_norm_lt_hyp_2, ← hP'] at matrix_linear_eq_of_mvpoly_poly_lem_12
    have ha := (hmem _).1 (poly_mem_lem_38 O hO a ht)
    have hb := (hmem _).1 (poly_mem_lem_38 O hO b ht)
    have h_poly_hyp_36 := (hmem _).1 (poly_mem_lem_38 O hO (Polynomial.derivative p) ht)
    have hv1 : O.valuation P' = 1 := by
      by_contra coeff_ne_zero_of_val_lem
      have hlt : O.valuation P' < 1 := lt_of_le_of_ne h_poly_hyp_36 coeff_ne_zero_of_val_lem
      have h1 : O.valuation (Polynomial.aeval t a * z ^ 2) < 1 := by
        rw [map_mul, map_pow]
        calc _ ≤ 1 * O.valuation z ^ 2 := mul_le_mul_left ha _
          _ < 1 := by rw [one_mul]; exact pow_lt_one' h_step_hyp_30824 two_ne_zero
      have h2 : O.valuation (Polynomial.aeval t b * P') < 1 := by
        rw [map_mul]
        calc _ ≤ 1 * O.valuation P' := mul_le_mul_left hb _
          _ < 1 := by rw [one_mul]; exact hlt
      have := O.valuation.map_add_lt h1 h2
      rw [matrix_linear_eq_of_mvpoly_poly_lem_12, map_one] at this
      exact lt_irrefl _ this
    have h_poly_hyp_96 : P' ≠ 0 := by intro h; rw [h, map_zero] at hv1; exact zero_ne_one hv1
    refine ⟨2 * P'⁻¹, mul_mem h2 ?_, z, h_mem_hyp_2126, ?_⟩
    · rw [hmem, map_inv₀, hv1, inv_one]
    · have e : (2 * P'⁻¹) • KaehlerDifferential.D ℂ L z =
          (z⁻¹ * P'⁻¹) • ((2 * z) • KaehlerDifferential.D ℂ L z) := by
        rw [smul_smul]; congr 1; field_simp
      rw [e, hK, smul_smul]; congr 1; field_simp
  ·
    have hti : t⁻¹ ∈ O := (O.mem_or_inv_mem t).resolve_left ht
    have matrix_linear_exists_lem_1318 : t ≠ 0 := by rintro rfl; exact ht (zero_mem O)
    have hvs : O.valuation t⁻¹ < 1 := val_lt_lem_268 O hti (by rwa [inv_inv])
    have hp0 : p ≠ 0 := by rintro rfl; simp at IsPolyCoeffNatDegLePred6
    have hc3 : p.coeff 3 ≠ 0 := by
      rw [← IsPolyCoeffNatDegLePred6]; exact Polynomial.leadingCoeff_ne_zero.mpr hp0
    obtain ⟨matrix_linear_eq_lem_5150, h_le_hyp_1510⟩ := poly_deriv_eq_of_nat_deg_lem (L := L) p IsPolyCoeffNatDegLePred6 t
    set a0 := algebraMap ℂ L (p.coeff 0)
    set a1 := algebraMap ℂ L (p.coeff 1)
    set a2 := algebraMap ℂ L (p.coeff 2)
    set a3 := algebraMap ℂ L (p.coeff 3) with polynomial_rings_eq_lem_5864
    set s := t⁻¹ with hs
    have h_log_le_hyp_782 : O.valuation a3 = 1 := by
      refine val_eq_lem_388 O ?_ (hO _) ?_
      · rw [polynomial_rings_eq_lem_5864]; exact (map_ne_zero _).mpr hc3
      · rw [polynomial_rings_eq_lem_5864, ← map_inv₀]; exact hO _
    have h_step_hyp_47216 : ∀ w ∈ O, O.valuation (s * w) < 1 := by
      intro w hw
      rw [map_mul, mul_comm]
      calc _ ≤ 1 * O.valuation s := mul_le_mul_left ((hmem _).1 hw) _
        _ < 1 := by rw [one_mul]; exact hvs
    have hi : ∀ i, algebraMap ℂ L (p.coeff i) ∈ O := fun i => hO _
    set A := a3 + s * (a2 + s * (a1 + s * a0)) with hA
    set B := -a3 + s * (s * (a1 + s * (2 * a0))) with hB
    have h_det_lt_hyp_2 : O.valuation A = 1 := by
      rw [hA, O.valuation.map_add_eq_of_lt_left, h_log_le_hyp_782]
      rw [h_log_le_hyp_782]; refine h_step_hyp_47216 _ (add_mem (hi 2) (mul_mem hti (add_mem (hi 1)
        (mul_mem hti (hi 0)))))
    have h_step_hyp_54058 : O.valuation B = 1 := by
      rw [hB, O.valuation.map_add_eq_of_lt_left, O.valuation.map_neg, h_log_le_hyp_782]
      rw [O.valuation.map_neg, h_log_le_hyp_782]; refine h_step_hyp_47216 _ (mul_mem hti (add_mem (hi 1)
        (mul_mem hti (mul_mem h2 (hi 0)))))
    have h_ne_zero_hyp_1368 : A ≠ 0 := by intro h; rw [h, map_zero] at h_det_lt_hyp_2; exact zero_ne_one h_det_lt_hyp_2
    have hB0 : B ≠ 0 := by intro h; rw [h, map_zero] at h_step_hyp_54058; exact zero_ne_one h_step_hyp_54058
    have h_submodule_hyp_62 : A⁻¹ ∈ O := by rw [hmem, map_inv₀, h_det_lt_hyp_2, inv_one]
    have hBi : B⁻¹ ∈ O := by rw [hmem, map_inv₀, h_step_hyp_54058, inv_one]
    have h_mem_hyp_1534 : z ^ 2 = t ^ 3 * A := by
      rw [h_norm_lt_hyp_2, matrix_linear_eq_lem_5150, hA, hs]; field_simp; ring
    have hQ : 2 * z ^ 2 - t * P' = t ^ 3 * B := by
      rw [h_norm_lt_hyp_2, matrix_linear_eq_lem_5150, hP', h_le_hyp_1510, hB, hs]; field_simp; ring
    have hu : t * z⁻¹ ∈ O := by
      apply polynomial_rings_mem_lem_504
      have : (t * z⁻¹) ^ 2 = s * A⁻¹ := by
        rw [hs, mul_pow, inv_pow, h_mem_hyp_1534]; field_simp
      rw [this]; exact mul_mem hti h_submodule_hyp_62
    refine ⟨2 * A * B⁻¹, mul_mem (mul_mem h2 (add_mem (hi 3) (mul_mem hti
      (add_mem (hi 2) (mul_mem hti (add_mem (hi 1) (mul_mem hti (hi 0)))))))) hBi,
      t * z⁻¹, hu, ?_⟩
    have hDz : KaehlerDifferential.D ℂ L z = ((2 * z)⁻¹ * P') • KaehlerDifferential.D ℂ L t := by
      rw [← smul_smul, ← hK, smul_smul, inv_mul_cancel₀ (mul_ne_zero h_le_hyp_11598 hz), one_smul]
    rw [Derivation.leibniz, Derivation.leibniz_inv, hDz, smul_smul, smul_smul, ← add_smul,
      smul_smul]
    congr 1
    have htP : t * P' = 2 * (t ^ 3 * A) - t ^ 3 * B := by rw [← hQ, h_mem_hyp_1534]; ring
    have hw : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    have h_nat_deg_eq_hyp_30 : B * B⁻¹ = 1 := mul_inv_cancel₀ hB0
    have key : 2 * A * B⁻¹ * (z⁻¹ - t * P' * z⁻¹ ^ 3 / 2) = z⁻¹ := by
      linear_combination (-A * B⁻¹ * z⁻¹ ^ 3) * htP + (2 * A * B⁻¹ * z⁻¹ ^ 3 - z⁻¹ ^ 3) * h_mem_hyp_1534 +
        (t ^ 3 * A * z⁻¹ ^ 3) * h_nat_deg_eq_hyp_30 + (1 - 2 * A * B⁻¹) * z⁻¹ * (z * z⁻¹ + 1) * hw
    linear_combination -key

theorem polynomial_rings_prop_of_poly_lem_18 {L : Type} [Field L] [Algebra ℂ L] {p : Polynomial ℂ} {t z : L}
    (hD : ConvexMeasureNs64 p t z) : MatrixLinearNs232 ℂ L := by
  refine ⟨⟨t, hD.1, FiniteDimensional.of_finrank_pos (by rw [hD.2.2.2]; norm_num)⟩, fun x hx => ?_⟩
  have : FiniteDimensional ℂ ℂ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := ℂ⟮x⟯)).2
    (IntermediateField.AdjoinSimple.gen ℂ x)
  refine ⟨c, ?_⟩
  rw [IsScalarTower.algebraMap_apply ℂ ℂ⟮x⟯ L, hc, IntermediateField.AdjoinSimple.algebraMap_gen]

theorem polynomial_rings_ne_zero_of_poly_nat_deg_lem {L : Type} [Field L] [Algebra ℂ L] (p : Polynomial ℂ) (t z : L)
    (hp : Squarefree p) (IsPolyCoeffNatDegLePred6 : p.natDegree = 3) (hD : ConvexMeasureNs64 p t z) :
    z⁻¹ • KaehlerDifferential.D ℂ L t ∈ core_arithmetic_eq_lem_2900 ℂ L ∧ z⁻¹ • KaehlerDifferential.D ℂ L t ≠ 0 := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at IsPolyCoeffNatDegLePred6
  have hz : z ≠ 0 := by
    rintro rfl
    apply hD.1
    exact ⟨p, hp0, by rw [← hD.2.2.1]; ring⟩
  have hK : (2 * z) • KaehlerDifferential.D ℂ L z =
      Polynomial.aeval t (Polynomial.derivative p) • KaehlerDifferential.D ℂ L t := by
    rw [← Derivation.map_aeval, ← hD.2.2.1, Derivation.leibniz_pow, mul_smul, two_smul,
      two_smul]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [core_arithmetic_eq_lem_2900, Submodule.mem_iInf]
    intro O
    rw [Submodule.mem_iInf]
    intro hO
    apply Submodule.subset_span
    obtain ⟨c, hc, u, hu, h⟩ := polynomial_rings_exists_of_poly_deriv_lem p t z hp IsPolyCoeffNatDegLePred6 hz hD.2.2.1 hK O hO
    exact ⟨c, hc, u, hu, h⟩
  · obtain ⟨E, hE⟩ := (polynomial_rings_le_lem_348 (polynomial_rings_prop_of_poly_lem_18 hD) t hD.1).1
    intro h0
    have := congrArg E.liftKaehlerDifferential h0
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, hE, map_zero, smul_eq_mul,
      mul_one] at this
    exact hz (inv_eq_zero.mp this)

def polynomialRingsDef_648 (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem polynomial_rings_eq_lem_2150 (γ : Γ) (h0 : γ ≠ 0) (hl : matrixLinearDef_900 γ = 0) :
    γ = polynomialRingsDef_648 (-IsPolynomialRingsIffPred48 γ) := by
  unfold matrixLinearDef_900 at hl
  unfold IsPolynomialRingsIffPred48 polynomialRingsDef_648
  rw [dif_neg h0] at hl ⊢
  conv_lhs => rw [← WithZero.coe_unzero h0]
  congr 1
  rw [neg_neg, ← hl]
  simp

theorem polynomial_rings_iff_lem_324 (k l : ℤ) : polynomialRingsDef_648 k ≤ polynomialRingsDef_648 l ↔ k ≤ l := by
  unfold polynomialRingsDef_648
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem polynomial_rings_eq_lem_5962 (k l : ℤ) :
    polynomialRingsDef_648 k * polynomialRingsDef_648 l = polynomialRingsDef_648 (k + l) := by
  unfold polynomialRingsDef_648
  rw [← WithZero.coe_mul, ← ofAdd_add]
  show ((Multiplicative.ofAdd (toLex ((0 : ℝ) + 0, k + l)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
    _
  rw [zero_add]

theorem polynomial_rings_eq_lem_1140 : polynomialRingsDef_648 0 = 1 := rfl

theorem mvpoly_poly_tot_deg_iff_lem_12 (k l : ℤ) (h : polynomialRingsDef_648 k = polynomialRingsDef_648 l) : k = l :=
  le_antisymm ((polynomial_rings_iff_lem_324 k l).1 h.le) ((polynomial_rings_iff_lem_324 l k).1 h.ge)

theorem poly_tot_deg_lt_of_mvpoly_lem_2 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : CoreArithmeticNs230 n c f Φ L x y) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ IsMvpolyPolyExistsPred78 v ∧ v (Polynomial.aeval x f) < 1) (hg : 2 ≤ genus ℂ L) :
    2 * (Φ.totalDegree : ℤ) < ∑ v ∈ T, (IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f)) - 1) := by
  have hL := hP.field.1
  have hx := hP.field.2.1
  have hD0 := polynomial_rings_le_lem_348 hL x hx
  obtain ⟨E, hE⟩ := hD0.1
  have hD := hD0.2 E hE
  have hg' : 2 ≤ finrank ℂ (core_arithmetic_eq_lem_2900 ℂ L) := hg
  obtain ⟨abs_eq_zero_lem_310, h1⟩ : ∃ abs_eq_zero_lem_310 : core_arithmetic_eq_lem_2900 ℂ L, abs_eq_zero_lem_310 ≠ 0 := by
    by_contra h
    push Not at h
    have := finrank_le_one (R := ℂ) (0 : core_arithmetic_eq_lem_2900 ℂ L) (fun w => ⟨0, by simp [h w]⟩)
    omega
  obtain ⟨core_arithmetic_eq_lem_11754, h2⟩ : ∃ core_arithmetic_eq_lem_11754 : core_arithmetic_eq_lem_2900 ℂ L, ∀ c : ℂ, c • abs_eq_zero_lem_310 ≠ core_arithmetic_eq_lem_11754 := by
    by_contra h
    push Not at h
    have := finrank_le_one abs_eq_zero_lem_310 h
    omega
  set h_mvpoly_poly_hyp_26 := E.liftKaehlerDifferential (abs_eq_zero_lem_310 : Ω[L⁄ℂ]) with hφ1
  set h_mem_hyp_3796 := E.liftKaehlerDifferential (core_arithmetic_eq_lem_11754 : Ω[L⁄ℂ]) with hφ2
  have e1 : (abs_eq_zero_lem_310 : Ω[L⁄ℂ]) = h_mvpoly_poly_hyp_26 • KaehlerDifferential.D ℂ L x := hD.1 abs_eq_zero_lem_310
  have e2 : (core_arithmetic_eq_lem_11754 : Ω[L⁄ℂ]) = h_mem_hyp_3796 • KaehlerDifferential.D ℂ L x := hD.1 core_arithmetic_eq_lem_11754
  have h_ne_zero_hyp_1906 : h_mvpoly_poly_hyp_26 ≠ 0 := by
    intro h
    apply h1
    ext1
    rw [e1, h, zero_smul]
    simp
  have h_ne_zero_hyp_1662 : h_mem_hyp_3796 ≠ 0 := by
    intro h
    apply h2 0
    ext1
    rw [e2, h, zero_smul]
    simp
  set ψ := h_mem_hyp_3796 / h_mvpoly_poly_hyp_26 with hψ
  have h_lt_hyp_204 : ψ ≠ 0 := div_ne_zero h_ne_zero_hyp_1662 h_ne_zero_hyp_1906
  have h_measurable_hyp_84 : h_mvpoly_poly_hyp_26 * ψ = h_mem_hyp_3796 := by
    rw [hψ]
    field_simp
  have h_step_hyp_23174 : ∀ c : ℂ, algebraMap ℂ L c ≠ ψ := by
    intro c hc
    apply h2 c
    ext1
    rw [Submodule.coe_smul, e1, e2, ← h_measurable_hyp_84, ← hc, mul_comm, mul_smul, algebraMap_smul]
  have ht : Transcendental ℂ ψ⁻¹ := by
    intro halg
    obtain ⟨c, hc⟩ := hL.2 ψ (by simpa using halg.inv)
    exact h_step_hyp_23174 c hc
  have hA := finrank_sum_iff_lem_4 hL ψ⁻¹ ht 0
  have := hA.1
  obtain ⟨T', hT', hsum⟩ := hA.2
  have hpos : 0 < finrank ℂ⟮ψ⁻¹⟯ L := Module.finrank_pos
  have coeff_ne_zero_of_val_lem : ∑ v ∈ T', (IsPolynomialRingsIffPred48 (v (ψ⁻¹ - algebraMap ℂ L 0))).toNat ≠ 0 := by
    rw [hsum]
    omega
  obtain ⟨v0, h_step_hyp_62144, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero coeff_ne_zero_of_val_lem
  obtain ⟨hN, hlt⟩ := (hT' v0).1 h_step_hyp_62144
  rw [map_zero, sub_zero] at hlt
  have hG := polynomial_rings_prop_of_mvpoly_poly_lem_604 n c f Φ x y hP E hE T hT h_mvpoly_poly_hyp_26 h_ne_zero_hyp_1906 {v0}
    (fun v => if v = v0 then 1 else 0) (by simpa using hN) (fun v core_arithmetic_eq_lem_15176 => by simp at core_arithmetic_eq_lem_15176; simp [core_arithmetic_eq_lem_15176]) ?_
  · simp only [Finset.sum_singleton, ite_true] at hG
    omega
  intro v core_arithmetic_eq_lem_15176 π hπ
  by_cases h_eq_hyp_9068 : v = v0
  · subst h_eq_hyp_9068
    simp only [ite_true, zpow_one, map_mul]
    have val_fld_1674 : v h_mem_hyp_3796 ≤ v (E π) := hD.2 _ core_arithmetic_eq_lem_11754.2 v core_arithmetic_eq_lem_15176 π hπ
    have h_ne_zero_hyp_2026 : E π ≠ 0 := by
      intro h
      rw [h, map_zero] at val_fld_1674
      exact h_ne_zero_hyp_1662 ((Valuation.zero_iff v).1 (le_antisymm val_fld_1674 zero_le))
    have h_eq_hyp_4440 : π ≠ 0 := by
      intro h
      rw [h, map_zero] at hπ
      simp [IsPolynomialRingsIffPred48] at hπ
    have r : ∀ g : L, g ≠ 0 → v g = polynomialRingsDef_648 (-IsPolynomialRingsIffPred48 (v g)) := fun g hg =>
      polynomial_rings_eq_lem_2150 _ ((Valuation.ne_zero_iff v).2 hg) (hN.1.1 g)
    have m1 : v h_mvpoly_poly_hyp_26 * v ψ = v h_mem_hyp_3796 := by rw [← map_mul, h_measurable_hyp_84]
    have abelian_heights_eq_lem_2914 : v ψ⁻¹ * v ψ = 1 := by rw [← map_mul, inv_mul_cancel₀ h_lt_hyp_204, map_one]
    rw [r h_mvpoly_poly_hyp_26 h_ne_zero_hyp_1906, r ψ h_lt_hyp_204, r h_mem_hyp_3796 h_ne_zero_hyp_1662, polynomial_rings_eq_lem_5962] at m1
    rw [r ψ⁻¹ (inv_ne_zero h_lt_hyp_204), r ψ h_lt_hyp_204, polynomial_rings_eq_lem_5962, ← polynomial_rings_eq_lem_1140] at abelian_heights_eq_lem_2914
    rw [r ψ⁻¹ (inv_ne_zero h_lt_hyp_204), ← polynomial_rings_eq_lem_1140, lt_iff_not_ge, polynomial_rings_iff_lem_324] at hlt
    rw [r h_mem_hyp_3796 h_ne_zero_hyp_1662, r (E π) h_ne_zero_hyp_2026, polynomial_rings_iff_lem_324] at val_fld_1674
    rw [r h_mvpoly_poly_hyp_26 h_ne_zero_hyp_1906, r π h_eq_hyp_4440, r (E π) h_ne_zero_hyp_2026, hπ, polynomial_rings_eq_lem_5962, polynomial_rings_iff_lem_324]
    have witt_subspace_eq_lem_336 := mvpoly_poly_tot_deg_iff_lem_12 _ _ m1
    have matrix_linear_ne_zero_lem_334 := mvpoly_poly_tot_deg_iff_lem_12 _ _ abelian_heights_eq_lem_2914
    omega
  · simp only [h_eq_hyp_9068, ite_false, zpow_zero, one_mul]
    exact hD.2 _ abs_eq_zero_lem_310.2 v core_arithmetic_eq_lem_15176 π hπ

theorem mvpoly_poly_nat_deg_iff_lem_2 (a : Fin 7) (ha : a ≠ 0) : 84 / sumDef_10 a < 84 := by
  revert ha; revert a; decide

theorem polynomial_rings_prop_of_mvpoly_poly_lem_376 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : CoreArithmeticNs230 n c f Φ L x y) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ IsMvpolyPolyExistsPred78 v ∧ v (Polynomial.aeval x f) < 1) (p : Polynomial ℂ) (t z : L)
    (hp : Squarefree p) (IsPolyCoeffNatDegLePred6 : p.natDegree = 3) (hD : ConvexMeasureNs64 p t z)
    (hW : ¬ IsWittSubspaceExistsPred316 ℂ (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y) fun _ e => e = 0 ∨ 7 ≤ e) :
    IsMvpolyPolyPropPred38 c f Φ x y T := by
  obtain ⟨hL, hx, -⟩ := hP.field
  obtain ⟨⟨E, hE⟩, h_step_hyp_54848⟩ := polynomial_rings_le_lem_348 hL x hx
  obtain ⟨h_coeff_ne_zero_hyp_14, h_le_hyp_5952⟩ := h_step_hyp_54848 E hE
  obtain ⟨hω, h_step_hyp_2520⟩ := polynomial_rings_ne_zero_of_poly_nat_deg_lem p t z hp IsPolyCoeffNatDegLePred6 hD
  set ω := z⁻¹ • KaehlerDifferential.D ℂ L t with h_step_hyp_9616
  have hφ : E.liftKaehlerDifferential ω ≠ 0 := by
    intro h0
    apply h_step_hyp_2520
    rw [h_coeff_ne_zero_hyp_14 ω, h0, zero_smul]
  have hG := polynomial_rings_prop_of_mvpoly_poly_lem_604 n c f Φ x y hP E hE T hT (E.liftKaehlerDifferential ω) hφ ∅
    (fun _ => 0) (fun v core_arithmetic_eq_lem_15176 => by simp at core_arithmetic_eq_lem_15176) (fun _ _ => rfl)
    (fun v core_arithmetic_eq_lem_15176 π hπ => by simpa using h_le_hyp_5952 ω hω v core_arithmetic_eq_lem_15176 π hπ)
  simp only [Finset.sum_empty, add_zero] at hG
  obtain ⟨T', hT', h_step_hyp_26526, -⟩ := poly_nat_deg_iff_of_mvpoly_lem n c f Φ x y hP
  have h_step_hyp_26376 : T' = T := by
    ext v; rw [hT', hT]
  subst h_step_hyp_26376
  obtain ⟨v0, abs_sum_le_lem_246, i, h1, core_arithmetic_eq_lem_23628⟩ := (polynomial_rings_exists_of_mvpoly_poly_lem_6 n c f Φ x y hP T' hT).2.1 hW
  let a0 : Fin 7 := ⟨(IsPolynomialRingsIffPred48 (v0 (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i))).toNat, by omega⟩
  have ha0 : a0 ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp [a0] at this; omega
  refine ⟨fun v => if v = v0 then (i, a0) else (0, 0), ?_, ?_⟩
  · intro v _
    by_cases core_arithmetic_eq_lem_15176 : v = v0
    · right; subst core_arithmetic_eq_lem_15176; simp [a0]; omega
    · left; simp [core_arithmetic_eq_lem_15176]
  · have hle : ∀ v ∈ T', 84 / sumDef_10 (if v = v0 then (i, a0) else (0, 0)).2 ≤ 84 :=
      fun v _ => Nat.div_le_self 84 _
    have hlt : ∃ v ∈ T', 84 / sumDef_10 (if v = v0 then (i, a0) else (0, 0)).2 < 84 := by
      refine ⟨v0, abs_sum_le_lem_246, ?_⟩
      have e : (if v0 = v0 then (i, a0) else ((0 : Fin 4), (0 : Fin 7))) = (i, a0) := by simp
      rw [e]
      exact mvpoly_poly_nat_deg_iff_lem_2 a0 ha0
    have hs := Finset.sum_lt_sum hle hlt
    have key : ∀ v ∈ T', ((84 * (IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) =
        84 + 84 * (IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f)) - 1) := by
      intro v core_arithmetic_eq_lem_15176
      have h1 := h_step_hyp_26526 v core_arithmetic_eq_lem_15176
      push_cast
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have hz : ((∑ v ∈ T', 84 * (IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) =
        ((∑ v ∈ T', 84 : ℕ) : ℤ) + 84 * ∑ v ∈ T', (IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f)) - 1) := by
      rw [Nat.cast_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.mul_sum]
      push_cast; rfl
    have hs' : ((∑ v ∈ T', 84 / sumDef_10 (if v = v0 then (i, a0) else (0, 0)).2 : ℕ) : ℤ) <
        ((∑ v ∈ T', 84 : ℕ) : ℤ) := by exact_mod_cast hs
    have goal : ((∑ v ∈ T', 84 / sumDef_10 (if v = v0 then (i, a0) else (0, 0)).2 +
        168 * Φ.totalDegree : ℕ) : ℤ) <
        ((∑ v ∈ T', 84 * (IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) := by
      rw [hz]; push_cast at hs' ⊢; linarith
    exact_mod_cast goal

def polynomialRingsDef_252 (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem polynomial_rings_ne_zero_lem_514 (k : ℤ) : IsPolynomialRingsIffPred48 (polynomialRingsDef_252 k) = k := by
  simp [polynomialRingsDef_252, IsPolynomialRingsIffPred48]

theorem polynomial_rings_ne_zero_lem_444 (k : ℤ) : polynomialRingsDef_252 k ≠ 0 := by
  simp [polynomialRingsDef_252]

theorem polynomial_rings_eq_lem_4300 (a b : ℤ) :
    polynomialRingsDef_252 (a + b) = polynomialRingsDef_252 a * polynomialRingsDef_252 b := by
  simp only [polynomialRingsDef_252, ← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  rw [← toLex_add]
  simp only [Prod.mk_add_mk, add_zero, neg_add_rev, add_comm]

theorem polynomial_rings_iff_lem_174 : polynomialRingsDef_252 0 = 1 := by
  simp [polynomialRingsDef_252]; rfl

theorem abs_iff_lem_102 (a b : ℤ) : polynomialRingsDef_252 a ≤ polynomialRingsDef_252 b ↔ b ≤ a := by
  simp only [polynomialRingsDef_252, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h; right; exact ⟨by trivial, by omega⟩

theorem polynomial_rings_eq_lem_7048 (γ : Γ) (h0 : γ ≠ 0) (hl : matrixLinearDef_900 γ = 0) : γ = polynomialRingsDef_252 (IsPolynomialRingsIffPred48 γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe] at hl ⊢
  simp only [polynomialRingsDef_252, neg_neg]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_ofAdd]
  apply ofLex.injective
  ext
  · simpa using hl
  · simp

theorem polynomial_rings_eq_lem_5876 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {g : L} (hg : g ≠ 0) : v g = polynomialRingsDef_252 (IsPolynomialRingsIffPred48 (v g)) :=
  polynomial_rings_eq_lem_7048 _ ((Valuation.ne_zero_iff v).mpr hg) (core_arithmetic_eq_lem_15176.1 g)

theorem polynomial_rings_eq_lem_200 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place ℂ v) {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) :
    IsPolynomialRingsIffPred48 (v (g * h)) = IsPolynomialRingsIffPred48 (v g) + IsPolynomialRingsIffPred48 (v h) := by
  have h1 := polynomial_rings_eq_lem_5876 core_arithmetic_eq_lem_15176 hg
  have h2 := polynomial_rings_eq_lem_5876 core_arithmetic_eq_lem_15176 hh
  rw [map_mul]
  generalize IsPolynomialRingsIffPred48 (v g) = A at h1 ⊢
  generalize IsPolynomialRingsIffPred48 (v h) = B at h2 ⊢
  rw [h1, h2, ← polynomial_rings_eq_lem_4300, polynomial_rings_ne_zero_lem_514]

theorem polynomial_rings_iff_lem_466 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) : v g ≤ v h ↔ IsPolynomialRingsIffPred48 (v h) ≤ IsPolynomialRingsIffPred48 (v g) := by
  have h1 := polynomial_rings_eq_lem_5876 core_arithmetic_eq_lem_15176 hg
  have h2 := polynomial_rings_eq_lem_5876 core_arithmetic_eq_lem_15176 hh
  generalize IsPolynomialRingsIffPred48 (v g) = A at h1 ⊢
  generalize IsPolynomialRingsIffPred48 (v h) = B at h2 ⊢
  rw [h1, h2, abs_iff_lem_102]

theorem polynomial_rings_iff_lem_416 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  rw [← polynomial_rings_iff_lem_174, polynomial_rings_ne_zero_lem_514]

theorem polynomial_rings_iff_lem_326 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {g : L} (hg : g ≠ 0) : v g ≤ 1 ↔ 0 ≤ IsPolynomialRingsIffPred48 (v g) := by
  have := polynomial_rings_iff_lem_466 core_arithmetic_eq_lem_15176 hg one_ne_zero
  rwa [map_one, polynomial_rings_iff_lem_416] at this

theorem polynomial_rings_iff_lem_32 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {g : L} (hg : g ≠ 0) : v g = 1 ↔ IsPolynomialRingsIffPred48 (v g) = 0 := by
  constructor
  · intro h; rw [h, polynomial_rings_iff_lem_416]
  · intro h; rw [polynomial_rings_eq_lem_5876 core_arithmetic_eq_lem_15176 hg, h, polynomial_rings_iff_lem_174]

theorem polynomial_rings_eq_lem_1570 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place ℂ v) {q : ℂ} (hq : q ≠ 0) : v (algebraMap ℂ L q) = 1 := by
  rw [polynomial_rings_iff_lem_32 core_arithmetic_eq_lem_15176 (by
    intro h; apply hq; exact (algebraMap ℂ L).injective (by rw [h, map_zero]))]
  exact core_arithmetic_eq_lem_15176.2 q

theorem poly_ne_zero_lem_40 {L : Type} [Field L] [Algebra ℂ L] {t : L} (ht : Transcendental ℂ t)
    {g : Polynomial ℂ} (hg : g ≠ 0) : Polynomial.aeval t g ≠ 0 :=
  fun h => ht ⟨g, hg, h⟩

theorem polynomial_rings_le_lem_988 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place ℂ v) (q : ℂ) (u : L) : v (q • u) ≤ v u := by
  rw [Algebra.smul_def, map_mul]
  by_cases hq : q = 0
  · simp [hq]
  · rw [polynomial_rings_eq_lem_1570 core_arithmetic_eq_lem_15176 hq, one_mul]

theorem poly_le_lem_36 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {t : L} (core_arithmetic_eq_lem_1284 : v t ≤ 1) (g : Polynomial ℂ) : v (Polynomial.aeval t g) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i _
  refine (polynomial_rings_le_lem_988 core_arithmetic_eq_lem_15176 _ _).trans ?_
  rw [map_pow]
  exact pow_le_one' core_arithmetic_eq_lem_1284 i

theorem poly_nat_deg_le_lem_20 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place ℂ v) {t : L} (core_arithmetic_eq_lem_1284 : 1 ≤ v t) (g : Polynomial ℂ) :
    v (Polynomial.aeval t g) ≤ v t ^ g.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i hi
  refine (polynomial_rings_le_lem_988 core_arithmetic_eq_lem_15176 _ _).trans ?_
  rw [map_pow]
  exact pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

theorem poly_nat_deg_eq_lem_2 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {t : L} (core_arithmetic_eq_lem_1284 : 1 < v t) {g : Polynomial ℂ} (hg : g ≠ 0) :
    v (Polynomial.aeval t g) = v t ^ g.natDegree := by
  have hlead : v (Polynomial.aeval t (Polynomial.C g.leadingCoeff * Polynomial.X ^ g.natDegree))
      = v t ^ g.natDegree := by
    rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, map_mul, map_pow,
      polynomial_rings_eq_lem_1570 core_arithmetic_eq_lem_15176 (Polynomial.leadingCoeff_ne_zero.mpr hg), one_mul]
  have hlt : v (Polynomial.aeval t g.eraseLead) < v t ^ g.natDegree := by
    rcases g.eraseLead_natDegree_lt_or_eraseLead_eq_zero with h | h
    · exact (poly_nat_deg_le_lem_20 core_arithmetic_eq_lem_15176 core_arithmetic_eq_lem_1284.le _).trans_lt (pow_lt_pow_right₀ core_arithmetic_eq_lem_1284 h)
    · rw [h, map_zero, map_zero]
      exact pow_pos (zero_lt_one.trans core_arithmetic_eq_lem_1284) _
  conv_lhs => rw [← g.eraseLead_add_C_mul_X_pow]
  rw [map_add, v.map_add_eq_of_lt_right (hlead ▸ hlt), hlead]

theorem poly_eq_of_irred_lem {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {t : L} (core_arithmetic_eq_lem_1284 : v t ≤ 1) {π g : Polynomial ℂ} (hπ : Irreducible π)
    (prop_fld_54 : v (Polynomial.aeval t π) < 1) (hg : ¬ π ∣ g) : v (Polynomial.aeval t g) = 1 := by
  obtain ⟨u, w, huw⟩ := (Irreducible.coprime_iff_not_dvd hπ).mpr hg
  have h1 := congrArg (Polynomial.aeval t) huw
  simp only [map_add, map_mul, map_one] at h1
  refine le_antisymm (poly_le_lem_36 core_arithmetic_eq_lem_15176 core_arithmetic_eq_lem_1284 g) (not_lt.mp fun hlt => ?_)
  have hA : v (Polynomial.aeval t u * Polynomial.aeval t π) < 1 := by
    rw [map_mul]
    calc v (Polynomial.aeval t u) * v (Polynomial.aeval t π)
        ≤ 1 * v (Polynomial.aeval t π) :=
          mul_le_mul_of_nonneg_right (poly_le_lem_36 core_arithmetic_eq_lem_15176 core_arithmetic_eq_lem_1284 u) zero_le'
      _ = v (Polynomial.aeval t π) := one_mul _
      _ < 1 := prop_fld_54
  have hB : v (Polynomial.aeval t w * Polynomial.aeval t g) < 1 := by
    rw [map_mul]
    calc v (Polynomial.aeval t w) * v (Polynomial.aeval t g)
        ≤ 1 * v (Polynomial.aeval t g) :=
          mul_le_mul_of_nonneg_right (poly_le_lem_36 core_arithmetic_eq_lem_15176 core_arithmetic_eq_lem_1284 w) zero_le'
      _ = v (Polynomial.aeval t g) := one_mul _
      _ < 1 := hlt
  have := v.map_add (Polynomial.aeval t u * Polynomial.aeval t π)
    (Polynomial.aeval t w * Polynomial.aeval t g)
  rw [h1, map_one] at this
  exact absurd (this.trans_lt (max_lt hA hB)) (lt_irrefl 1)

theorem poly_iff_of_irred_lem {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place ℂ v) {t : L} (matrix_linear_mem_lem_1702 : Transcendental ℂ t) (core_arithmetic_eq_lem_1284 : v t ≤ 1) {π : Polynomial ℂ}
    (hπ : Irreducible π) (h_step_hyp_15080 : IsPolynomialRingsIffPred48 (v (Polynomial.aeval t π)) = 1) {g : Polynomial ℂ}
    (hg : g ≠ 0) (k : ℕ) : π ^ k ∣ g ↔ (k : ℤ) ≤ IsPolynomialRingsIffPred48 (v (Polynomial.aeval t g)) := by
  have nat_deg_lt_fld_2 : Polynomial.aeval t π ≠ 0 := poly_ne_zero_lem_40 matrix_linear_mem_lem_1702 hπ.ne_zero
  have prop_fld_54 : v (Polynomial.aeval t π) < 1 := by
    refine lt_of_le_of_ne (poly_le_lem_36 core_arithmetic_eq_lem_15176 core_arithmetic_eq_lem_1284 π) fun h => ?_
    rw [polynomial_rings_iff_lem_32 core_arithmetic_eq_lem_15176 nat_deg_lt_fld_2] at h
    omega
  induction k generalizing g with
  | zero =>
    simp only [pow_zero, one_dvd, Nat.cast_zero, true_iff]
    exact (polynomial_rings_iff_lem_326 core_arithmetic_eq_lem_15176 (poly_ne_zero_lem_40 matrix_linear_mem_lem_1702 hg)).mp (poly_le_lem_36 core_arithmetic_eq_lem_15176 core_arithmetic_eq_lem_1284 g)
  | succ k ih =>
    constructor
    · rintro ⟨q, rfl⟩
      have hq : π ^ k * q ≠ 0 := by
        intro h0; apply hg; rw [pow_succ, mul_assoc, mul_comm π, ← mul_assoc, h0, zero_mul]
      have e1 : π ^ (k + 1) * q = π * (π ^ k * q) := by ring
      rw [e1, map_mul, polynomial_rings_eq_lem_200 core_arithmetic_eq_lem_15176 nat_deg_lt_fld_2 (poly_ne_zero_lem_40 matrix_linear_mem_lem_1702 hq), h_step_hyp_15080]
      have := (ih hq).mp (dvd_mul_right _ _)
      push_cast; omega
    · intro hk
      have h_step_hyp_42908 : π ∣ g := by
        by_contra hn
        have := (polynomial_rings_iff_lem_32 core_arithmetic_eq_lem_15176 (poly_ne_zero_lem_40 matrix_linear_mem_lem_1702 hg)).mp (poly_eq_of_irred_lem core_arithmetic_eq_lem_15176 core_arithmetic_eq_lem_1284 hπ prop_fld_54 hn)
        omega
      obtain ⟨g1, rfl⟩ := h_step_hyp_42908
      have hg1 : g1 ≠ 0 := fun h0 => hg (by rw [h0, mul_zero])
      rw [map_mul, polynomial_rings_eq_lem_200 core_arithmetic_eq_lem_15176 nat_deg_lt_fld_2 (poly_ne_zero_lem_40 matrix_linear_mem_lem_1702 hg1), h_step_hyp_15080] at hk
      have := (ih hg1).mpr (by push_cast at hk ⊢; omega)
      rw [pow_succ, mul_comm (π ^ k) π]
      exact mul_dvd_mul_left π this


theorem poly_nat_deg_abs_ne_zero_lem (k : ℤ) (n : ℕ) : polynomialRingsDef_252 k ^ n = polynomialRingsDef_252 (n * k) := by
  induction n with
  | zero => simp [polynomial_rings_iff_lem_174]
  | succ n ih => rw [pow_succ, ih, ← polynomial_rings_eq_lem_4300]; push_cast; ring_nf

theorem poly_nat_deg_eq_lem_10 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place ℂ v) {t : L} (core_arithmetic_eq_lem_1284 : 1 < v t) (matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 (v t) = -1) {g : Polynomial ℂ}
    (hg : g ≠ 0) : IsPolynomialRingsIffPred48 (v (Polynomial.aeval t g)) = -(g.natDegree : ℤ) := by
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by
    rintro rfl
    rw [map_zero] at core_arithmetic_eq_lem_1284
    exact not_lt.mpr zero_le' core_arithmetic_eq_lem_1284
  rw [poly_nat_deg_eq_lem_2 core_arithmetic_eq_lem_15176 core_arithmetic_eq_lem_1284 hg, polynomial_rings_eq_lem_5876 core_arithmetic_eq_lem_15176 matrix_linear_exists_lem_1318, matrix_linear_eq_lem_1488, poly_nat_deg_abs_ne_zero_lem, polynomial_rings_ne_zero_lem_514]
  ring

theorem polynomial_rings_prop_lem_646 {L : Type} [Field L] [Algebra ℂ L] {t x : L} (hx : Transcendental ℂ x)
    (ht : ℂ⟮t⟯ = ⊤) : Transcendental ℂ t := by
  intro halg
  have h1 := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
  have hxm : x ∈ ℂ⟮t⟯ := by rw [ht]; exact IntermediateField.mem_top
  exact hx (IntermediateField.isAlgebraic_iff.mp (h1.isAlgebraic ⟨x, hxm⟩))

theorem polynomial_rings_iff_lem_364 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {g : L} (hg : g ≠ 0) : v g < 1 ↔ 1 ≤ IsPolynomialRingsIffPred48 (v g) := by
  have h := polynomial_rings_iff_lem_466 core_arithmetic_eq_lem_15176 one_ne_zero hg
  rw [map_one, polynomial_rings_iff_lem_416] at h
  constructor
  · intro hlt
    have := mt h.mpr (not_le.mpr hlt)
    omega
  · intro h1
    exact not_le.mp fun hle => by have := h.mp hle; omega


theorem polynomial_rings_ne_zero_lem_330 {L : Type} [Field L] [Algebra ℂ L] {t x : L} (ht : ℂ⟮t⟯ = ⊤)
    (E : Derivation ℂ L L) (hE : E x = 1) : E t ≠ 0 := by
  intro h0
  have hx : x ∈ ℂ⟮t⟯ := by rw [ht]; exact IntermediateField.mem_top
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ x).mp hx
  have hz : ∀ p : Polynomial ℂ, E (Polynomial.aeval t p) = 0 := by
    intro p; rw [Derivation.map_aeval, h0, smul_zero]
  have h1 : E x = 0 := by rw [hrs, Derivation.leibniz_div, hz, hz]; simp
  rw [hE] at h1
  exact one_ne_zero h1


theorem poly_irred_exists_lem {L : Type} [Field L] [Algebra ℂ L] {t : L} (matrix_linear_mem_lem_1702 : Transcendental ℂ t)
    (ht : ℂ⟮t⟯ = ⊤) (ℓ : Fin 4 → L) (hℓ : ∀ i, ℓ i ≠ 0) :
    ∃ (U : Fin 4 → Polynomial ℂ) (h : L), h ≠ 0 ∧ (∀ i, ℓ i = h * Polynomial.aeval t (U i)) ∧
      ∀ π : Polynomial ℂ, Irreducible π → ∃ i, ¬ π ∣ U i := by
  classical
  have hmem : ∀ i, ∃ r s : Polynomial ℂ,
      ℓ i = Polynomial.aeval t r / Polynomial.aeval t s := by
    intro i
    have : ℓ i ∈ ℂ⟮t⟯ := by rw [ht]; exact IntermediateField.mem_top
    exact (IntermediateField.mem_adjoin_simple_iff ℂ (ℓ i)).mp this
  choose P Q hPQ using hmem
  have hQ : ∀ i, Polynomial.aeval t (Q i) ≠ 0 := by
    intro i h0
    apply hℓ i
    rw [hPQ i, h0, div_zero]
  set D : Polynomial ℂ := ∏ j, Q j with hD
  have h_step_hyp_24056 : Polynomial.aeval t D ≠ 0 := by
    rw [hD, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hQ j
  set U' : Fin 4 → Polynomial ℂ := fun i => P i * ∏ j ∈ Finset.univ.erase i, Q j with hU'
  have h_poly_hyp_38 : ∀ i, ℓ i * Polynomial.aeval t D = Polynomial.aeval t (U' i) := by
    intro i
    rw [hD, hU', map_mul, map_prod, map_prod, ← Finset.mul_prod_erase Finset.univ
      (fun j => Polynomial.aeval t (Q j)) (Finset.mem_univ i), hPQ i]
    field_simp [hQ i]
  obtain ⟨U, hUg, val_fld_4958⟩ := Finset.extract_gcd U' Finset.univ_nonempty
  set g := Finset.univ.gcd U' with hg
  have hg0 : g ≠ 0 := by
    intro h0
    have := (Finset.gcd_eq_zero_iff.mp h0) 0 (Finset.mem_univ 0)
    have h2 := h_poly_hyp_38 0
    rw [this, map_zero] at h2
    exact mul_ne_zero (hℓ 0) h_step_hyp_24056 h2
  have hgt : Polynomial.aeval t g ≠ 0 := poly_ne_zero_lem_40 matrix_linear_mem_lem_1702 hg0
  refine ⟨U, Polynomial.aeval t g / Polynomial.aeval t D, div_ne_zero hgt h_step_hyp_24056, ?_, ?_⟩
  · intro i
    have h2 := h_poly_hyp_38 i
    rw [hUg i (Finset.mem_univ i), map_mul] at h2
    field_simp
    rw [h2]
  · intro π hπ
    by_contra core_arithmetic_eq_lem_7230
    push_neg at core_arithmetic_eq_lem_7230
    have : π ∣ Finset.univ.gcd U := Finset.dvd_gcd fun i _ => core_arithmetic_eq_lem_7230 i
    rw [val_fld_4958] at this
    exact hπ.not_isUnit (isUnit_of_dvd_one this)


theorem polynomial_rings_eq_lem_2104 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    (ℓ : Fin 4 → L) (hℓ : ∀ i, ℓ i ≠ 0) (μ : ℤ) (hμ : ∃ j, IsPolynomialRingsIffPred48 (v (ℓ j)) = μ)
    (hle : ∀ j, μ ≤ IsPolynomialRingsIffPred48 (v (ℓ j))) (i : Fin 4) : nat_deg_exists_lem v ℓ i = IsPolynomialRingsIffPred48 (v (ℓ i)) - μ := by
  obtain ⟨j, hj⟩ := hμ
  have hsup : norm_le_lem v ℓ = v (ℓ j) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro k _
      rw [polynomial_rings_iff_lem_466 core_arithmetic_eq_lem_15176 (hℓ k) (hℓ j), hj]
      exact hle k
    · exact Finset.le_sup (f := fun k => v (ℓ k)) (Finset.mem_univ j)
  show IsPolynomialRingsIffPred48 (v (ℓ i)) - IsPolynomialRingsIffPred48 (norm_le_lem v ℓ) = IsPolynomialRingsIffPred48 (v (ℓ i)) - μ
  rw [hsup, hj]

theorem polynomial_rings_exists_lem_160 (o : Fin 4 → ℤ) : ∃ a : ℕ, 1 ≤ a ∧ a ≤ 7 ∧ (a ≤ 6 → ∃ i, o i = a) ∧
    ∀ i, 1 ≤ o i → o i ≤ 6 → (a : ℤ) ≤ o i := by
  by_cases h : ∃ i, 1 ≤ o i ∧ o i ≤ 6
  · obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj, artin_galois_exists_of_submodule_matrix_lem⟩ := Finset.exists_min_image
      (Finset.univ.filter fun i => 1 ≤ o i ∧ o i ≤ 6) o ⟨i, by simp [hi]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj artin_galois_exists_of_submodule_matrix_lem
    refine ⟨(o j).toNat, by omega, by omega, fun _ => ⟨j, by omega⟩, fun k schemes_curves_mem_lem_272 h_le_hyp_8408 => ?_⟩
    have := artin_galois_exists_of_submodule_matrix_lem k ⟨schemes_curves_mem_lem_272, h_le_hyp_8408⟩
    omega
  · push_neg at h
    refine ⟨7, by omega, le_refl _, fun h7 => by omega, fun i hi1 h_le_hyp_6638 => ?_⟩
    have := h i hi1
    omega

theorem polynomial_rings_ne_zero_lem_308 (o : Fin 4 → ℤ) : ∃ p : Fin 4 × Fin 7, (p.2 = 0 ∨ o p.1 = p.2) ∧
    ∀ i, 1 ≤ o i → o i ≤ 6 → p.2 ≠ 0 ∧ (p.2 : ℤ) ≤ o i := by
  obtain ⟨a, polynomial_rings_lt_lem_106, h_le_hyp_9924, hex, hle⟩ := polynomial_rings_exists_lem_160 o
  by_cases core_arithmetic_eq_lem_23628 : a ≤ 6
  · obtain ⟨i, hi⟩ := hex core_arithmetic_eq_lem_23628
    refine ⟨(i, ⟨a, by omega⟩), Or.inr (by simpa using hi), fun k schemes_curves_mem_lem_272 h_le_hyp_8408 => ⟨?_, ?_⟩⟩
    · intro h0
      have := congrArg Fin.val h0
      simp at this
      omega
    · simpa using hle k schemes_curves_mem_lem_272 h_le_hyp_8408
  · refine ⟨(0, 0), Or.inl rfl, fun k schemes_curves_mem_lem_272 h_le_hyp_8408 => ?_⟩
    have := hle k schemes_curves_mem_lem_272 h_le_hyp_8408
    omega

theorem polynomial_rings_le_lem_740 (a b : Fin 7) (ha : a ≠ 0) (hab : a ≤ b) :
    10 * (7 - ((b : ℕ) : ℤ)) + 12 ≤ 84 - ((84 / sumDef_10 a : ℕ) : ℤ) := by
  revert a b; decide


theorem poly_deg_exists_of_irred_lem {π : Polynomial ℂ} (hπ : Irreducible π) : π.natDegree = 1 :=
  Polynomial.natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible ℂ hπ)

theorem polynomial_rings_le_lem_1430 {L : Type} [Field L] [Algebra ℂ L] (hL : MatrixLinearNs232 ℂ L) {t : L}
    (matrix_linear_mem_lem_1702 : Transcendental ℂ t) (ht : ℂ⟮t⟯ = ⊤) (a : ℂ) :
    ∃ v : Valuation L Γ, IsMvpolyPolyExistsPred78 v ∧ v t ≤ 1 ∧ v (t - algebraMap ℂ L a) < 1 ∧
      IsPolynomialRingsIffPred48 (v (t - algebraMap ℂ L a)) = 1 := by
  obtain ⟨-, T, hT, hsum⟩ := finrank_sum_iff_lem_4 hL t matrix_linear_mem_lem_1702 a
  have hfr : Module.finrank ℂ⟮t⟯ L = 1 := IntermediateField.finrank_eq_one_iff_eq_top.mpr ht
  rw [hfr] at hsum
  have ha0 : t - algebraMap ℂ L a ≠ 0 := fun h0 =>
    matrix_linear_mem_lem_1702 ⟨Polynomial.X - Polynomial.C a, Polynomial.X_sub_C_ne_zero a, by simp [h0]⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hsum
  obtain ⟨h_card_hyp_180, h_step_hyp_58714⟩ := (hT v).mp core_arithmetic_eq_lem_15176
  have h_step_hyp_4370 : 1 ≤ IsPolynomialRingsIffPred48 (v (t - algebraMap ℂ L a)) := (polynomial_rings_iff_lem_364 h_card_hyp_180.1 ha0).mp h_step_hyp_58714
  have hle : (IsPolynomialRingsIffPred48 (v (t - algebraMap ℂ L a))).toNat ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun v => (IsPolynomialRingsIffPred48 (v (t - algebraMap ℂ L a))).toNat)
      (fun _ _ => Nat.zero_le _) core_arithmetic_eq_lem_15176
  have core_arithmetic_eq_lem_1284 : v t ≤ 1 := by
    have e : t = (t - algebraMap ℂ L a) + algebraMap ℂ L a := by ring
    rw [e]
    refine v.map_add_le h_step_hyp_58714.le ?_
    by_cases ha : a = 0
    · simp [ha]
    · rw [polynomial_rings_eq_lem_1570 h_card_hyp_180.1 ha]
  exact ⟨v, h_card_hyp_180, core_arithmetic_eq_lem_1284, h_step_hyp_58714, by omega⟩

theorem poly_le_of_irred_lem {L : Type} [Field L] [Algebra ℂ L] (hL : MatrixLinearNs232 ℂ L) {t : L}
    (matrix_linear_mem_lem_1702 : Transcendental ℂ t) (ht : ℂ⟮t⟯ = ⊤) {π : Polynomial ℂ} (hπ : Irreducible π) :
    ∃ v : Valuation L Γ, IsMvpolyPolyExistsPred78 v ∧ v t ≤ 1 ∧ v (Polynomial.aeval t π) < 1 ∧
      IsPolynomialRingsIffPred48 (v (Polynomial.aeval t π)) = 1 := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root π (Polynomial.degree_pos_of_irreducible hπ).ne'
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  have h_eq_hyp_3954 : IsUnit q := (hπ.isUnit_or_isUnit hq).resolve_left (Polynomial.not_isUnit_X_sub_C a)
  obtain ⟨u, hu, h_sqrt_le_hyp_30⟩ := Polynomial.isUnit_iff.mp h_eq_hyp_3954
  obtain ⟨v, h_card_hyp_180, core_arithmetic_eq_lem_1284, hlt, matrix_linear_eq_lem_1488⟩ := polynomial_rings_le_lem_1430 hL matrix_linear_mem_lem_1702 ht a
  have hu0 : u ≠ 0 := hu.ne_zero
  have zmodDef_48 : v (Polynomial.aeval t π) = v (t - algebraMap ℂ L a) := by
    rw [hq, ← h_sqrt_le_hyp_30, map_mul, Polynomial.aeval_C, map_mul, polynomial_rings_eq_lem_1570 h_card_hyp_180.1 hu0, mul_one]
    simp
  exact ⟨v, h_card_hyp_180, core_arithmetic_eq_lem_1284, zmodDef_48 ▸ hlt, zmodDef_48 ▸ matrix_linear_eq_lem_1488⟩

theorem polynomial_rings_lt_lem_164 {L : Type} [Field L] [Algebra ℂ L] (hL : MatrixLinearNs232 ℂ L) {t : L}
    (matrix_linear_mem_lem_1702 : Transcendental ℂ t) (ht : ℂ⟮t⟯ = ⊤) :
    ∃ w : Valuation L Γ, IsMvpolyPolyExistsPred78 w ∧ 1 < w t ∧ IsPolynomialRingsIffPred48 (w t) = -1 ∧
      ∀ v : Valuation L Γ, IsMvpolyPolyExistsPred78 v → 1 < v t → v = w := by
  have h_step_hyp_2966 : Transcendental ℂ t⁻¹ := fun h => matrix_linear_mem_lem_1702 (IsAlgebraic.inv_iff.mp h)
  obtain ⟨-, T, hT, hsum⟩ := finrank_sum_iff_lem_4 hL t⁻¹ h_step_hyp_2966 0
  have ht' : ℂ⟮t⁻¹⟯ = ⊤ := by
    rw [eq_top_iff, ← ht, IntermediateField.adjoin_simple_le_iff]
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self ℂ t⁻¹)
  have hfr : Module.finrank ℂ⟮t⁻¹⟯ L = 1 := IntermediateField.finrank_eq_one_iff_eq_top.mpr ht'
  rw [hfr] at hsum
  simp only [map_zero, sub_zero] at hT hsum
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by
    rintro rfl
    exact matrix_linear_mem_lem_1702 (isAlgebraic_zero)
  have hti : t⁻¹ ≠ 0 := inv_ne_zero matrix_linear_exists_lem_1318
  have h_abs_hyp_36 : ∀ v ∈ T, 1 ≤ (IsPolynomialRingsIffPred48 (v t⁻¹)).toNat := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨h_card_hyp_180, h_step_hyp_58714⟩ := (hT v).mp core_arithmetic_eq_lem_15176
    have h1 := (polynomial_rings_iff_lem_364 h_card_hyp_180.1 hti).mp h_step_hyp_58714
    omega
  obtain ⟨w, hw⟩ : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hsum
  have huniq : ∀ v ∈ T, v = w := by
    intro v core_arithmetic_eq_lem_15176
    by_contra coeff_ne_zero_of_val_lem
    have hsub : ({v, w} : Finset (Valuation L Γ)) ⊆ T := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact core_arithmetic_eq_lem_15176
      · exact hw
    have := Finset.sum_le_sum_of_subset (f := fun v => (IsPolynomialRingsIffPred48 (v t⁻¹)).toNat) hsub
    rw [Finset.sum_pair coeff_ne_zero_of_val_lem, hsum] at this
    have := h_abs_hyp_36 v core_arithmetic_eq_lem_15176
    have := h_abs_hyp_36 w hw
    omega
  have h_val_hyp_170 : (IsPolynomialRingsIffPred48 (w t⁻¹)).toNat ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun v => (IsPolynomialRingsIffPred48 (v t⁻¹)).toNat) (fun _ _ => Nat.zero_le _) hw
  obtain ⟨h_le_hyp_9900, h_exp_lt_hyp_8⟩ := (hT w).mp hw
  have h_step_hyp_27848 : IsPolynomialRingsIffPred48 (w t⁻¹) = 1 := by
    have := (polynomial_rings_iff_lem_364 h_le_hyp_9900.1 hti).mp h_exp_lt_hyp_8
    omega
  have h_step_hyp_40806 : ∀ v : Valuation L Γ, Place ℂ v → IsPolynomialRingsIffPred48 (v t) = -IsPolynomialRingsIffPred48 (v t⁻¹) := by
    intro v core_arithmetic_eq_lem_15176
    have := polynomial_rings_eq_lem_200 core_arithmetic_eq_lem_15176 matrix_linear_exists_lem_1318 hti
    rw [mul_inv_cancel₀ matrix_linear_exists_lem_1318, map_one, polynomial_rings_iff_lem_416] at this
    omega
  have hwt : IsPolynomialRingsIffPred48 (w t) = -1 := by rw [h_step_hyp_40806 w h_le_hyp_9900.1, h_step_hyp_27848]
  refine ⟨w, h_le_hyp_9900, ?_, hwt, ?_⟩
  · have := (polynomial_rings_iff_lem_326 h_le_hyp_9900.1 matrix_linear_exists_lem_1318).not.mpr (by omega)
    exact not_le.mp this
  · intro v h_card_hyp_180 hvt
    apply huniq v
    rw [hT v]
    refine ⟨h_card_hyp_180, ?_⟩
    rw [polynomial_rings_iff_lem_364 h_card_hyp_180.1 hti]
    have : ¬ 0 ≤ IsPolynomialRingsIffPred48 (v t) := fun h => absurd ((polynomial_rings_iff_lem_326 h_card_hyp_180.1 matrix_linear_exists_lem_1318).mpr h) (not_le.mpr hvt)
    have := h_step_hyp_40806 v h_card_hyp_180.1
    omega

theorem polynomial_rings_prop_of_mvpoly_poly_lem_850 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : CoreArithmeticNs230 n c f Φ L x y) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ IsMvpolyPolyExistsPred78 v ∧ v (Polynomial.aeval x f) < 1) (t : L) (ht : ℂ⟮t⟯ = ⊤)
    (h_step_hyp_6276 : IsIrredNatDegSumExistsPred ℂ) :
    IsMvpolyPolyPropPred38 c f Φ x y T := by
  classical
  have hL : MatrixLinearNs232 ℂ L := hP.field.1
  have matrix_linear_mem_lem_1702 : Transcendental ℂ t := polynomial_rings_prop_lem_646 hP.field.2.1 ht
  obtain ⟨w, h_le_hyp_9900, hw1, h_step_hyp_3772, hwu⟩ := polynomial_rings_lt_lem_164 hL matrix_linear_mem_lem_1702 ht
  obtain ⟨E, h_step_hyp_10822⟩ := (polynomial_rings_le_lem_348 hL x hP.field.2.1).1
  obtain ⟨h_step_hyp_25886, h_step_hyp_7750, h_le_hyp_12394⟩ := hP.field.2.2.2.2
  obtain ⟨U, h, infPlaceFinPlaceDiscrDef, hU, hcop⟩ := poly_irred_exists_lem matrix_linear_mem_lem_1702 ht (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y) h_step_hyp_7750
  have h_le_hyp_6554 : ∀ i, U i ≠ 0 := fun i h0 => h_step_hyp_7750 i (by rw [hU i, h0, map_zero, mul_zero])
  have h_sum_hyp_20 : ∑ i, U i = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    apply poly_ne_zero_lem_40 matrix_linear_mem_lem_1702 coeff_ne_zero_of_val_lem
    have h2 : h * Polynomial.aeval t (∑ i, U i) = 0 := by
      rw [map_sum, Finset.mul_sum, ← h_step_hyp_25886]
      exact Finset.sum_congr rfl fun i _ => (hU i).symm
    exact (mul_eq_zero.mp h2).resolve_left infPlaceFinPlaceDiscrDef
  have h_step_hyp_31472 : ∀ i j, i ≠ j → U i + U j ≠ 0 := by
    intro i j hij h0
    apply h_le_hyp_12394 i j hij
    rw [hU i, hU j, ← mul_add, ← map_add, h0, map_zero, mul_zero]
  obtain ⟨i0, -, matrix_linear_eq_zero_lem_1390⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => (U i).natDegree)
  set mvpoly_poly_det_exists_lem_2 := Finset.univ.sup (fun i => (U i).natDegree) with h_diff_on_diff_hyp_6
  have h_le_hyp_7622 : ∀ i, (U i).natDegree ≤ mvpoly_poly_det_exists_lem_2 := fun i =>
    Finset.le_sup (f := fun i => (U i).natDegree) (Finset.mem_univ i)
  have h_lt_hyp_842 : 0 < mvpoly_poly_det_exists_lem_2 := by
    rcases Nat.eq_zero_or_pos mvpoly_poly_det_exists_lem_2 with h0 | h0
    · exfalso
      obtain ⟨-, -, i, j, hij⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_6 n c f Φ x y hP T hT
      have hc : ∀ k, matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y k = h * algebraMap ℂ L ((U k).coeff 0) := by
        intro k
        have hc := Polynomial.eq_C_of_natDegree_eq_zero
          (show (U k).natDegree = 0 by have := h_le_hyp_7622 k; omega)
        rw [hU k, hc, Polynomial.aeval_C, Polynomial.coeff_C_zero]
      apply hij
      rw [hc i, hc j, mul_div_mul_left _ _ infPlaceFinPlaceDiscrDef, ← map_div₀]
      exact isAlgebraic_algebraMap _
    · exact h0
  have hfin := fun (π : Polynomial ℂ) (hπ : Irreducible π) => poly_le_of_irred_lem hL matrix_linear_mem_lem_1702 ht hπ
  choose! vp h_step_hyp_5116 h_step_hyp_48760 h_step_hyp_11038 h_step_hyp_40988 using hfin
  have hA := fun π : Polynomial ℂ =>
    polynomial_rings_exists_lem_160 (fun i => IsPolynomialRingsIffPred48 (vp π (Polynomial.aeval t (U i))))
  choose absAbsDef_14 h_step_hyp_34310 h_step_hyp_5448 h_step_hyp_46784 h_step_hyp_23716 using hA
  obtain ⟨aI, h_step_hyp_5330, h_step_hyp_38886, h_step_hyp_18302, h_step_hyp_10742⟩ :=
    polynomial_rings_exists_lem_160 (fun i => (mvpoly_poly_det_exists_lem_2 : ℤ) - (U i).natDegree)
  set Fs := (UniqueFactorizationMonoid.normalizedFactors (∏ i, U i)).toFinset with hFs
  have h_prod_ne_zero_hyp : ∏ i, U i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => h_le_hyp_6554 i
  have h_irred_hyp_84 : ∀ π ∈ Fs, Irreducible π := fun π hπ =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor π (Multiset.mem_toFinset.mp hπ)
  have h_mem_hyp_1462 : ∀ π ∈ Fs, π.Monic := by
    intro π hπ
    have := UniqueFactorizationMonoid.normalize_normalized_factor π (Multiset.mem_toFinset.mp hπ)
    rw [← this]; exact Polynomial.monic_normalize (h_irred_hyp_84 π hπ).ne_zero
  set m := ∏ π ∈ Fs, π ^ (7 - absAbsDef_14 π) with hm
  set r := 7 - aI with hr
  have IsPolyCoeffNatDegLePred6 : ∀ i, (U i).natDegree = mvpoly_poly_det_exists_lem_2 ∨
      ((U i).natDegree < mvpoly_poly_det_exists_lem_2 ∧ (U i).natDegree + 7 ≤ mvpoly_poly_det_exists_lem_2 + r) := by
    intro i
    rcases (h_le_hyp_7622 i).eq_or_lt with h1 | h1
    · exact Or.inl h1
    · refine Or.inr ⟨h1, ?_⟩
      by_cases core_arithmetic_eq_lem_23628 : mvpoly_poly_det_exists_lem_2 - (U i).natDegree ≤ 6
      · have := h_step_hyp_10742 i (by omega) (by omega)
        omega
      · omega
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun π hπ => pow_ne_zero _ (h_irred_hyp_84 π hπ).ne_zero
  have log_height_le_lem_26 : ∀ i π', Irreducible π' → π' ∣ U i → π' ^ 7 ∣ U i * m := by
    intro i π' hπ' h_step_hyp_42908
    obtain ⟨π, h_mem_hyp_518, h_step_hyp_62192⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
      h_prod_ne_zero_hyp hπ' (h_step_hyp_42908.trans (Finset.dvd_prod_of_mem U (Finset.mem_univ i)))
    have h_mem_hyp_1174 : π ∈ Fs := Multiset.mem_toFinset.mpr h_mem_hyp_518
    have hirr := h_irred_hyp_84 π h_mem_hyp_1174
    refine (pow_dvd_pow_of_dvd h_step_hyp_62192.dvd 7).trans ?_
    have hmul := poly_iff_of_irred_lem (h_step_hyp_5116 π hirr).1 matrix_linear_mem_lem_1702 (h_step_hyp_48760 π hirr) hirr (h_step_hyp_40988 π hirr) (h_le_hyp_6554 i)
    have schemes_curves_mem_lem_272 : (1 : ℤ) ≤ IsPolynomialRingsIffPred48 (vp π (Polynomial.aeval t (U i))) := by
      have := (hmul 1).mp (by rw [pow_one]; exact h_step_hyp_62192.symm.dvd.trans h_step_hyp_42908)
      exact_mod_cast this
    by_cases h7 : (7 : ℤ) ≤ IsPolynomialRingsIffPred48 (vp π (Polynomial.aeval t (U i)))
    · exact Dvd.dvd.mul_right ((hmul 7).mpr (by exact_mod_cast h7)) _
    · have hale := h_step_hyp_23716 π i schemes_curves_mem_lem_272 (by omega)
      obtain ⟨k, hk⟩ : ∃ k : ℕ, IsPolynomialRingsIffPred48 (vp π (Polynomial.aeval t (U i))) = k :=
        ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
      have h1 : π ^ k ∣ U i := (hmul k).mpr (by omega)
      have h2 : π ^ (7 - absAbsDef_14 π) ∣ m := Finset.dvd_prod_of_mem (fun π => π ^ (7 - absAbsDef_14 π)) h_mem_hyp_1174
      calc π ^ 7 ∣ π ^ (k + (7 - absAbsDef_14 π)) := pow_dvd_pow _ (by omega)
        _ = π ^ k * π ^ (7 - absAbsDef_14 π) := pow_add _ _ _
        _ ∣ U i * m := mul_dvd_mul h1 h2
  have h_step_hyp_27294 := h_step_hyp_6276 U m mvpoly_poly_det_exists_lem_2 r h_sum_hyp_20 h_le_hyp_6554 h_step_hyp_31472 hcop h_lt_hyp_842 ⟨i0, matrix_linear_eq_zero_lem_1390.symm⟩ IsPolyCoeffNatDegLePred6 hm0 log_height_le_lem_26
  have hdm : m.natDegree = ∑ π ∈ Fs, (7 - absAbsDef_14 π) * π.natDegree := by
    rw [hm, Polynomial.natDegree_prod_of_monic _ _ (fun π hπ => (h_mem_hyp_1462 π hπ).pow _)]
    exact Finset.sum_congr rfl fun π _ => Polynomial.natDegree_pow _ _
  have h_step_hyp_35400 := polynomial_rings_ne_zero_lem_330 ht E h_step_hyp_10822
  have matrix_linear_exists_lem_1318 : t ≠ 0 := fun h0 => matrix_linear_mem_lem_1702 (h0 ▸ isAlgebraic_zero)
  have hG := polynomial_rings_prop_of_mvpoly_poly_lem_604 n c f Φ x y hP E h_step_hyp_10822 T hT (E t) h_step_hyp_35400 {w}
    (fun v => if v = w then -2 else 0)
    (by intro v core_arithmetic_eq_lem_15176; rw [Finset.mem_singleton] at core_arithmetic_eq_lem_15176; rw [core_arithmetic_eq_lem_15176]; exact h_le_hyp_9900)
    (by intro v core_arithmetic_eq_lem_15176; rw [Finset.mem_singleton] at core_arithmetic_eq_lem_15176; simp [core_arithmetic_eq_lem_15176]) (by
      intro v core_arithmetic_eq_lem_15176 π hπ
      by_cases hvw : v = w
      · rw [if_pos hvw]
        subst hvw
        have hinv : v t⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hw1
        have hC' := polynomial_rings_le_lem_1732 hL v core_arithmetic_eq_lem_15176 π hπ E t⁻¹ hinv.le
        have h_step_hyp_28798 : IsPolynomialRingsIffPred48 (v t⁻¹) = 1 := by
          have := polynomial_rings_eq_lem_200 core_arithmetic_eq_lem_15176.1 matrix_linear_exists_lem_1318 (inv_ne_zero matrix_linear_exists_lem_1318)
          rw [mul_inv_cancel₀ matrix_linear_exists_lem_1318, map_one, polynomial_rings_iff_lem_416] at this
          omega
        have nat_deg_lt_fld_2 : π ≠ 0 := by
          rintro rfl
          rw [map_zero] at hπ
          simp [IsPolynomialRingsIffPred48] at hπ
        have h_ne_zero_hyp_1270 : v π = v t⁻¹ := by
          rw [polynomial_rings_eq_lem_5876 core_arithmetic_eq_lem_15176.1 nat_deg_lt_fld_2, polynomial_rings_eq_lem_5876 core_arithmetic_eq_lem_15176.1 (inv_ne_zero matrix_linear_exists_lem_1318), hπ, h_step_hyp_28798]
        have h_step_hyp_13280 : t ^ 2 * t⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ matrix_linear_exists_lem_1318, one_pow]
        have key : E t = -(t ^ 2) * E t⁻¹ := by
          rw [Derivation.leibniz_inv, smul_eq_mul]
          linear_combination (-(E t)) * h_step_hyp_13280
        have hz : (v t)⁻¹ ^ (-2 : ℤ) = v t ^ 2 := by
          rw [inv_zpow', neg_neg]; exact zpow_ofNat _ 2
        rw [key, map_mul, Valuation.map_neg, map_pow, map_mul, map_zpow₀, h_ne_zero_hyp_1270, map_inv₀ v t, hz]
        exact mul_le_mul_right hC' _
      · simp only [if_neg hvw, zpow_zero, one_mul]
        exact polynomial_rings_le_lem_1732 hL v core_arithmetic_eq_lem_15176 π hπ E t (by
          by_contra h1; push_neg at h1; exact hvw (hwu v core_arithmetic_eq_lem_15176 h1)))
  rw [Finset.sum_singleton, if_pos rfl] at hG
  obtain ⟨T', hT', h_step_hyp_19632, -⟩ := poly_nat_deg_iff_of_mvpoly_lem n c f Φ x y hP
  have h_step_hyp_44922 : ∀ v ∈ T, 1 ≤ IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f)) := fun v core_arithmetic_eq_lem_15176 =>
    h_step_hyp_19632 v ((hT' v).mpr ((hT v).mp core_arithmetic_eq_lem_15176))
  have hH := (polynomial_rings_exists_of_mvpoly_poly_lem_6 n c f Φ x y hP T hT).1
  have polynomial_rings_eq_lem_148 := fun v : Valuation L Γ => polynomial_rings_ne_zero_lem_308 (fun i => IsPolynomialRingsIffPred48 (v (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i)))
  choose cl h_closed_hyp_62 h_closed_hyp_28 using polynomial_rings_eq_lem_148
  have hspec : ∀ π ∈ Fs, absAbsDef_14 π ≤ 6 →
      vp π ∈ T ∧ (cl (vp π)).2 ≠ 0 ∧ ((cl (vp π)).2 : ℕ) ≤ absAbsDef_14 π := by
    intro π hπ core_arithmetic_eq_lem_23628
    have hirr := h_irred_hyp_84 π hπ
    have core_arithmetic_eq_lem_15176 := (h_step_hyp_5116 π hirr).1
    obtain ⟨i, hi⟩ := h_step_hyp_46784 π core_arithmetic_eq_lem_23628
    have h_sum_hyp_354 : ∀ j, IsPolynomialRingsIffPred48 (vp π (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y j)) =
        IsPolynomialRingsIffPred48 (vp π h) + IsPolynomialRingsIffPred48 (vp π (Polynomial.aeval t (U j))) := by
      intro j; rw [hU j, polynomial_rings_eq_lem_200 core_arithmetic_eq_lem_15176 infPlaceFinPlaceDiscrDef (poly_ne_zero_lem_40 matrix_linear_mem_lem_1702 (h_le_hyp_6554 j))]
    have hnn : ∀ j, 0 ≤ IsPolynomialRingsIffPred48 (vp π (Polynomial.aeval t (U j))) := fun j =>
      (polynomial_rings_iff_lem_326 core_arithmetic_eq_lem_15176 (poly_ne_zero_lem_40 matrix_linear_mem_lem_1702 (h_le_hyp_6554 j))).mp (poly_le_lem_36 core_arithmetic_eq_lem_15176 (h_step_hyp_48760 π hirr) _)
    obtain ⟨ideal_zmod_eventually_lem, hj0⟩ := hcop π hirr
    have hz : IsPolynomialRingsIffPred48 (vp π (Polynomial.aeval t (U ideal_zmod_eventually_lem))) = 0 :=
      (polynomial_rings_iff_lem_32 core_arithmetic_eq_lem_15176 (poly_ne_zero_lem_40 matrix_linear_mem_lem_1702 (h_le_hyp_6554 ideal_zmod_eventually_lem))).mp
        (poly_eq_of_irred_lem core_arithmetic_eq_lem_15176 (h_step_hyp_48760 π hirr) hirr (h_step_hyp_11038 π hirr) hj0)
    have h_step_hyp_30152 := polynomial_rings_eq_lem_2104 core_arithmetic_eq_lem_15176 (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y) h_step_hyp_7750 (IsPolynomialRingsIffPred48 (vp π h))
      ⟨ideal_zmod_eventually_lem, by rw [h_sum_hyp_354, hz, add_zero]⟩ (fun j => by rw [h_sum_hyp_354]; linarith [hnn j]) i
    have hrel : nat_deg_exists_lem (vp π) (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y) i = absAbsDef_14 π := by rw [h_step_hyp_30152, h_sum_hyp_354, hi]; ring
    obtain ⟨h_step_hyp_43026, hab⟩ := hH (vp π) (h_step_hyp_5116 π hirr) i (by rw [hrel]; exact_mod_cast h_step_hyp_34310 π)
    have habs : IsPolynomialRingsIffPred48 (vp π (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i)) = absAbsDef_14 π := by rw [← hab, hrel]
    obtain ⟨hc0, hcle⟩ := h_closed_hyp_28 (vp π) i (by rw [habs]; exact_mod_cast h_step_hyp_34310 π)
      (by rw [habs]; exact_mod_cast core_arithmetic_eq_lem_23628)
    exact ⟨h_step_hyp_43026, hc0, by rw [habs] at hcle; exact_mod_cast hcle⟩
  have h_le_hyp_9624 : aI ≤ 6 → w ∈ T ∧ (cl w).2 ≠ 0 ∧ ((cl w).2 : ℕ) ≤ aI := by
    intro core_arithmetic_eq_lem_23628
    obtain ⟨i, hi⟩ := h_step_hyp_18302 core_arithmetic_eq_lem_23628
    have h_sum_hyp_354 : ∀ j, IsPolynomialRingsIffPred48 (w (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y j)) = IsPolynomialRingsIffPred48 (w h) - (U j).natDegree := by
      intro j
      rw [hU j, polynomial_rings_eq_lem_200 h_le_hyp_9900.1 infPlaceFinPlaceDiscrDef (poly_ne_zero_lem_40 matrix_linear_mem_lem_1702 (h_le_hyp_6554 j)),
        poly_nat_deg_eq_lem_10 h_le_hyp_9900.1 hw1 h_step_hyp_3772 (h_le_hyp_6554 j)]
      ring
    have h_step_hyp_30152 := polynomial_rings_eq_lem_2104 h_le_hyp_9900.1 (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y) h_step_hyp_7750 (IsPolynomialRingsIffPred48 (w h) - mvpoly_poly_det_exists_lem_2)
      ⟨i0, by rw [h_sum_hyp_354, matrix_linear_eq_zero_lem_1390]⟩ (fun j => by rw [h_sum_hyp_354]; have := h_le_hyp_7622 j; omega) i
    have hrel : nat_deg_exists_lem w (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y) i = aI := by rw [h_step_hyp_30152, h_sum_hyp_354]; omega
    obtain ⟨h_step_hyp_43026, hab⟩ := hH w h_le_hyp_9900 i (by rw [hrel]; exact_mod_cast h_step_hyp_5330)
    have habs : IsPolynomialRingsIffPred48 (w (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i)) = aI := by rw [← hab, hrel]
    obtain ⟨hc0, hcle⟩ := h_closed_hyp_28 w i (by rw [habs]; exact_mod_cast h_step_hyp_5330)
      (by rw [habs]; exact_mod_cast core_arithmetic_eq_lem_23628)
    exact ⟨h_step_hyp_43026, hc0, by rw [habs] at hcle; exact_mod_cast hcle⟩
  have hinj : ∀ π ∈ Fs, ∀ π' ∈ Fs, vp π = vp π' → π = π' := by
    intro π hπ π' hπ' heq
    by_contra coeff_ne_zero_of_val_lem
    have hirr := h_irred_hyp_84 π hπ
    have h_irred_hyp_82 := h_irred_hyp_84 π' hπ'
    have h_dvd_hyp_104 : ¬ π' ∣ π := fun hd => coeff_ne_zero_of_val_lem (Polynomial.eq_of_monic_of_associated (h_mem_hyp_1462 π hπ)
      (h_mem_hyp_1462 π' hπ') (h_irred_hyp_82.associated_of_dvd hirr hd).symm)
    have h1 := poly_eq_of_irred_lem (h_step_hyp_5116 π' h_irred_hyp_82).1 (h_step_hyp_48760 π' h_irred_hyp_82) h_irred_hyp_82 (h_step_hyp_11038 π' h_irred_hyp_82) h_dvd_hyp_104
    rw [← heq] at h1
    have h2 := h_step_hyp_11038 π hirr
    rw [h1] at h2
    exact lt_irrefl _ h2
  have h_step_hyp_41738 : ∀ π ∈ Fs, vp π ≠ w := by
    intro π hπ heq
    have := h_step_hyp_48760 π (h_irred_hyp_84 π hπ)
    rw [heq] at this
    exact absurd hw1 (not_lt.mpr this)
  have h_le_hyp_4812 : ∀ v, (0 : ℤ) ≤ 84 - ((84 / sumDef_10 (cl v).2 : ℕ) : ℤ) := fun v => by
    have := Nat.div_le_self 84 (sumDef_10 (cl v).2); omega
  set PolynomialRingsNs1186 := Fs.filter (fun π => absAbsDef_14 π ≤ 6) with val_fld_1424
  have h_le_hyp_10230 : ∀ π ∈ PolynomialRingsNs1186, π ∈ Fs ∧ absAbsDef_14 π ≤ 6 := fun π hπ => Finset.mem_filter.mp hπ
  have hK1 : ∑ π ∈ PolynomialRingsNs1186, (π.natDegree : ℤ) * (10 * (7 - (absAbsDef_14 π : ℤ)) + 12) ≤
      ∑ v ∈ PolynomialRingsNs1186.image vp, (84 - ((84 / sumDef_10 (cl v).2 : ℕ) : ℤ)) := by
    rw [Finset.sum_image (fun π hπ π' hπ' => hinj π (h_le_hyp_10230 π hπ).1 π' (h_le_hyp_10230 π' hπ').1)]
    apply Finset.sum_le_sum
    intro π hπ
    obtain ⟨h_mem_hyp_1174, core_arithmetic_eq_lem_23628⟩ := h_le_hyp_10230 π hπ
    obtain ⟨-, hc0, hcle⟩ := hspec π h_mem_hyp_1174 core_arithmetic_eq_lem_23628
    rw [poly_deg_exists_of_irred_lem (h_irred_hyp_84 π h_mem_hyp_1174), Nat.cast_one, one_mul]
    have := polynomial_rings_le_lem_740 (cl (vp π)).2 ⟨absAbsDef_14 π, by omega⟩ hc0 (Fin.le_iff_val_le_val.mpr hcle)
    simpa using this
  have hsub : PolynomialRingsNs1186.image vp ⊆ T := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp core_arithmetic_eq_lem_15176
    exact (hspec π (h_le_hyp_10230 π hπ).1 (h_le_hyp_10230 π hπ).2).1
  have hK : ∑ π ∈ PolynomialRingsNs1186, (π.natDegree : ℤ) * (10 * (7 - (absAbsDef_14 π : ℤ)) + 12) +
      (if aI ≤ 6 then 10 * (7 - (aI : ℤ)) + 12 else 0) ≤
      ∑ v ∈ T, (84 - ((84 / sumDef_10 (cl v).2 : ℕ) : ℤ)) := by
    split_ifs with core_arithmetic_eq_lem_23628
    · obtain ⟨h_mem_hyp_3222, hc0, hcle⟩ := h_le_hyp_9624 core_arithmetic_eq_lem_23628
      have hwn : w ∉ PolynomialRingsNs1186.image vp := by
        intro hm'
        obtain ⟨π, hπ, he⟩ := Finset.mem_image.mp hm'
        exact h_step_hyp_41738 π (h_le_hyp_10230 π hπ).1 he
      have hw' := polynomial_rings_le_lem_740 (cl w).2 ⟨aI, by omega⟩ hc0 (Fin.le_iff_val_le_val.mpr hcle)
      calc _ ≤ ∑ v ∈ insert w (PolynomialRingsNs1186.image vp), (84 - ((84 / sumDef_10 (cl v).2 : ℕ) : ℤ)) := by
            rw [Finset.sum_insert hwn]
            linarith
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset h_mem_hyp_3222 hsub)
            (fun v _ _ => h_le_hyp_4812 v)
    · rw [add_zero]
      exact hK1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => h_le_hyp_4812 v))
  have h_supp_eq_hyp_8 : m.natDegree = ∑ π ∈ PolynomialRingsNs1186, (7 - absAbsDef_14 π) * π.natDegree := by
    rw [hdm, val_fld_1424, Finset.sum_filter_of_ne]
    intro π _ coeff_ne_zero_of_val_lem
    by_contra h
    exact coeff_ne_zero_of_val_lem (by rw [show 7 - absAbsDef_14 π = 0 by have := h_step_hyp_5448 π; omega, zero_mul])
  have hcast : ∀ π, ((7 - absAbsDef_14 π : ℕ) : ℤ) = 7 - absAbsDef_14 π := fun π => by have := h_step_hyp_5448 π; omega
  have matrixLinearDef_1242 : ∑ π ∈ PolynomialRingsNs1186, (π.natDegree : ℤ) * (10 * (7 - (absAbsDef_14 π : ℤ)) + 12) =
      10 * (m.natDegree : ℤ) + 12 * ∑ π ∈ PolynomialRingsNs1186, (π.natDegree : ℤ) := by
    rw [h_supp_eq_hyp_8]
    simp only [Nat.cast_sum, Nat.cast_mul, hcast, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun π _ => by ring
  have hS : (m.natDegree : ℤ) ≤ 6 * ∑ π ∈ PolynomialRingsNs1186, (π.natDegree : ℤ) := by
    rw [h_supp_eq_hyp_8, Finset.mul_sum, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro π _
    have h1 := h_step_hyp_34310 π
    rw [Nat.cast_mul, hcast]
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have e1 : ((∑ v ∈ T, 84 * (IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) =
      84 * ∑ v ∈ T, (IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f)) - 1) + 84 * ∑ v ∈ T, (1 : ℤ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro v core_arithmetic_eq_lem_15176
    rw [Nat.cast_mul, Int.toNat_of_nonneg (by linarith [h_step_hyp_44922 v core_arithmetic_eq_lem_15176])]
    push_cast
    ring
  have e2 : ((∑ v ∈ T, 84 / sumDef_10 (cl v).2 : ℕ) : ℤ) =
      84 * ∑ v ∈ T, (1 : ℤ) - ∑ v ∈ T, (84 - ((84 / sumDef_10 (cl v).2 : ℕ) : ℤ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  refine ⟨cl, fun v _ => h_closed_hyp_62 v, ?_⟩
  have h_prod_hyp_16 : ((∑ v ∈ T, 84 / sumDef_10 (cl v).2 + 168 * Φ.totalDegree : ℕ) : ℤ) <
      ((∑ v ∈ T, 84 * (IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) := by
    rw [Nat.cast_add, e1, e2]
    rw [matrixLinearDef_1242] at hK
    have h_nat_deg_le_hyp_16 : (14 : ℤ) ≤ m.natDegree + r := by exact_mod_cast h_step_hyp_27294
    split_ifs at hK with core_arithmetic_eq_lem_23628
    · have hr' : (r : ℤ) = 7 - aI := by omega
      omega
    · have hr' : (r : ℤ) = 0 := by omega
      omega
  exact_mod_cast h_prod_hyp_16

end PolynomialRingsNs1232

theorem PolynomialRingsNs1232 : IsArtinGaloisEqPred1396 := by
  intro h_step_hyp_6276 h_le_hyp_4390 h_step_hyp_48764 n c f Φ L _ _ x y hP
  obtain ⟨T, hT, h_step_hyp_26526, hsum⟩ := PolynomialRingsNs1232.poly_nat_deg_iff_of_mvpoly_lem n c f Φ x y hP
  have h_step_hyp_39190 : PolynomialRingsNs1232.IsMvpolyPolyPropPred38 c f Φ x y T → FewOptimal c f Φ x y := by
    rintro ⟨cl, polynomial_rings_eq_lem_148, hlt⟩
    refine ⟨T, cl, fun v => (hT v).trans (by simp only [PolynomialRingsNs1232.IsMvpolyPolyExistsPred78, and_assoc]), polynomial_rings_eq_lem_148, ?_⟩
    have h_sum_mem_hyp_106 : ∑ v ∈ T, 84 * (IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f))).toNat = 84 * Φ.totalDegree * f.natDegree := by
      rw [mul_assoc, ← hsum, Finset.mul_sum]
    exact lt_of_lt_of_eq hlt h_sum_mem_hyp_106
  by_cases hg : 2 ≤ genus ℂ L
  · left
    apply h_step_hyp_39190
    have h2 := PolynomialRingsNs1232.poly_tot_deg_lt_of_mvpoly_lem_2 n c f Φ x y hP T hT hg
    refine ⟨fun _ => (0, 0), fun v _ => Or.inl rfl, ?_⟩
    have hm : sumDef_10 0 = 1 := rfl
    simp only [hm, Nat.div_one]
    have key : ∀ v ∈ T, ((84 * (IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) =
        84 + 84 * (IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f)) - 1) := by
      intro v core_arithmetic_eq_lem_15176
      have h1 := h_step_hyp_26526 v core_arithmetic_eq_lem_15176
      push_cast
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have hz : ((∑ v ∈ T, 84 + 168 * Φ.totalDegree : ℕ) : ℤ) <
        ((∑ v ∈ T, 84 * (IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) := by
      rw [Nat.cast_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.mul_sum]
      push_cast
      simp only [Finset.sum_const, nsmul_eq_mul]
      linarith
    exact_mod_cast hz
  · have hg1 : genus ℂ L ≤ 1 := by omega
    by_cases hW : IsWittSubspaceExistsPred316 ℂ (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y) fun _ e => e = 0 ∨ 7 ≤ e
    · right
      obtain ⟨hs0, coeff_ne_zero_of_val_lem, h_step_hyp_18170⟩ := hP.field.2.2.2.2
      obtain ⟨-, -, matrix_linear_mem_lem_1702⟩ := PolynomialRingsNs1232.polynomial_rings_exists_of_mvpoly_poly_lem_6 n c f Φ x y hP T hT
      exact h_step_hyp_48764 L (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y) hP.field.1 hg1 hs0 coeff_ne_zero_of_val_lem h_step_hyp_18170 matrix_linear_mem_lem_1702 hW
    · left
      apply h_step_hyp_39190
      rcases h_le_hyp_4390 ℂ L hP.field.1 hg1 (PolynomialRingsNs1232.polynomial_rings_nonempty_lem_12 hP.field.1) with ⟨t, ht⟩ | ⟨p, t, z, hp, IsPolyCoeffNatDegLePred6, hD⟩
      · exact PolynomialRingsNs1232.polynomial_rings_prop_of_mvpoly_poly_lem_850         n c f Φ x y hP T hT t ht (h_step_hyp_6276 ℂ)
      · exact PolynomialRingsNs1232.polynomial_rings_prop_of_mvpoly_poly_lem_376         n c f Φ x y hP T hT p t z hp IsPolyCoeffNatDegLePred6 hD hW

end Arithmetic2.LevelSeven.Field
