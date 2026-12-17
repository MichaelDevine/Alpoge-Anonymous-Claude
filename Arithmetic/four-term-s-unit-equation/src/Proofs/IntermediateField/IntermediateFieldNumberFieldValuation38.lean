import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace100

noncomputable section

namespace aux_sym_5167.aux_sym_6426.Field

open Classical MvPolynomial aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426.AuxNs3439 IntermediateField NumberField Height Module
open IsDedekindDomain AuxNs1900

namespace aux_sym_5611

def valuationComplexDef {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) : Prop :=
  aux_sym_9762 ℂ v ∧ ∃ t, aux_sym_9748 (v t) = 1

def valuationMvpolyPolyDef (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L]
    [Algebra ℂ L] (x y : L) (T : Finset (Valuation L Γ)) : Prop :=
  ∃ cl : Valuation L Γ → Fin 4 × Fin 7,
    (∀ v ∈ T, (cl v).2 = 0 ∨ aux_sym_9748 (v (aux_sym_378 c 1 x y (cl v).1)) = (cl v).2) ∧
    ∑ v ∈ T, 84 / aux_sym_199 (cl v).2 + 168 * Φ.totalDegree < ∑ v ∈ T, 84 * (aux_sym_9748 (v (Polynomial.aeval x f))).toNat

theorem aeval_lem_71 {k L G : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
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

theorem alg_hom_lt_of_valuation_lem_19 {k L G : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    [LinearOrderedCommGroupWithZero G] (v : Valuation L G) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1)
    {t : L} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ L] (h1 : v t < 1) {y : L} (hy : v y ≤ 1) :
    ∃ c : k, v (y - algebraMap k L c) < 1 := by
  by_contra h
  have h2 : ∀ c : k, v (y - algebraMap k L c) = 1 := fun c => le_antisymm (v.map_sub_le hy (by
    rcases eq_or_ne c 0 with rfl | e
    · simp
    · exact (hk c e).le)) (le_of_not_gt fun b => h ⟨c, b⟩)
  have h3 := fun P h0 => aeval_lem_71 v hk h2 _ P h0 rfl
  have h4 : Transcendental k y := fun ⟨P, h0, e⟩ => by simpa [e] using h3 P h0
  have h5 : ∀ g : Algebra.adjoin k {y}, g ≠ 0 → v (algebraMap _ L g) = 1 := by
    rintro ⟨g, hg⟩ aux_sym_6713
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
    obtain ⟨P, rfl⟩ := hg
    exact h3 P fun e => aux_sym_6713 (Subtype.ext (by simp [e]))
  have aux_sym_10106 : IsAlgebraic (Algebra.adjoin k {y}) t :=
    .adjoin_singleton ht h4 (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic y))
  obtain ⟨P, h0, e⟩ := aux_sym_10106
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
  have h_step_21241 := h5 (Q.coeff 0) fun z => hd (Polynomial.X_dvd_iff.2 z)
  rw [eq_neg_of_add_eq_zero_right e, Valuation.map_neg, map_mul] at h_step_21241
  exact (mul_lt_one_of_lt_of_le h1 h7).ne h_step_21241

theorem aux_sym_9495 {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (h : AuxNs699 k L) :
    (aux_decl_252 k L).Nonempty := by
  obtain ⟨⟨t, ht, _⟩, -⟩ := h
  let s : (Polynomial.aeval t : Polynomial k →ₐ[k] L).range.toSubring := ⟨t, Polynomial.X, Polynomial.aeval_X t⟩
  obtain ⟨B, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {s}) (fun e => by
    obtain ⟨⟨_, P, rfl⟩, hP⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
    have e1 : t * Polynomial.aeval t P = 1 := congrArg Subtype.val hP
    exact ht ⟨Polynomial.X * P - 1, fun z => by simpa using congrArg (Polynomial.eval 0) z, by simp [e1]⟩)
  have h3 : ∀ c : k, algebraMap k L c ∈ B := fun c => h1 ⟨Polynomial.C c, Polynomial.aeval_C t c⟩
  refine ⟨B, h3, fun y hy => alg_hom_lt_of_valuation_lem_19 B.valuation (fun c hc => le_antisymm ((B.valuation_le_one_iff _).2 (h3 c)) ?_) ht
    (B.mem_nonunits_iff.1 (h2 ⟨s, Ideal.mem_span_singleton_self s, rfl⟩)) ((B.valuation_le_one_iff _).2 hy)⟩
  have := (B.valuation_le_one_iff _).2 (h3 c⁻¹)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (B.valuation.ne_zero_iff.2 ((_root_.map_ne_zero _).2 hc)))] at this

theorem aux_lem_17474 {F L : Type} [Field F] [Field L] [Algebra F L] (t₀ t : L)
    (h₀ : Transcendental F t₀) (hfd : FiniteDimensional F⟮t₀⟯ L)
    (ht : Transcendental F t) :
    FiniteDimensional F⟮t⟯ L := by
  have h1 : IsAlgebraic F⟮t₀⟯ t := Algebra.IsAlgebraic.isAlgebraic t
  have halg : IsAlgebraic F⟮t⟯ t₀ :=
    isAlgebraic_adjoin_iff.mpr (IsAlgebraic.adjoin_singleton (R := F) (A := L) (B := L) h₀ ht
      (isAlgebraic_adjoin_iff.mp h1))
  let h_step_49977 := IntermediateField.restrictScalars F F⟮t⟯⟮t₀⟯
  let h_step_16938 := IntermediateField.restrictScalars F F⟮t₀⟯⟮t⟯
  let : Algebra F⟮t⟯ h_step_49977 := F⟮t⟯⟮t₀⟯.algebra
  let : Module F⟮t⟯ h_step_49977 := Algebra.toModule
  let : SMul F⟮t⟯ h_step_49977 := Algebra.toSMul
  let : Algebra F⟮t₀⟯ h_step_16938 := F⟮t₀⟯⟮t⟯.algebra
  let : Module F⟮t₀⟯ h_step_16938 := Algebra.toModule
  let : SMul F⟮t₀⟯ h_step_16938 := Algebra.toSMul
  have : FiniteDimensional F⟮t⟯ h_step_49977 :=
    adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp halg)
  have : FiniteDimensional h_step_49977 L := by
    unfold h_step_49977
    rw [adjoin_simple_comm]
    have : IsScalarTower F⟮t₀⟯ h_step_16938 L := isScalarTower_mid' F⟮t₀⟯⟮t⟯
    exact .right F⟮t₀⟯ h_step_16938 L
  have : IsScalarTower F⟮t⟯ h_step_49977 L := isScalarTower_mid' F⟮t⟯⟮t₀⟯
  exact .trans F⟮t⟯ h_step_49977 L

theorem poly_complex_eq_lem_5 {L : Type} [Field L] [Algebra ℂ L] (t : L) (q : Polynomial ℂ) :
    ∃ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q := by
  refine ⟨⟨algebraMap (Algebra.adjoin ℂ {t}) L
    ⟨Polynomial.aeval t q, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩,
    (mem_integralClosure_iff _ _).2 isIntegral_algebraMap⟩, ?_⟩
  rfl

theorem aux_eq_lem_15982 {γ : Γ} (h0 : γ ≠ 0) (hl : aux_sym_6360 γ = 0) (ho : aux_sym_9748 γ = 0) : γ = 1 := by
  unfold aux_sym_6360 at hl
  unfold aux_sym_9748 at ho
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

theorem alg_hom_complex_eq_of_valuation_lem_8 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {c : ℂ} (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 :=
  aux_eq_lem_15982 (v.ne_zero_iff.2 ((map_ne_zero (algebraMap ℂ L)).2 hc)) (aux_sym_6589.1 _) (aux_sym_6589.2 c)

theorem le_of_valuation_complex_lem_7 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    (c : ℂ) (x : L) : v (c • x) ≤ v x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [Algebra.smul_def, v.map_mul, alg_hom_complex_eq_of_valuation_lem_8 aux_sym_6589 hc, one_mul]

theorem poly_aeval_le_of_valuation_lem_9 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {x : L} (hx : v x ≤ 1) (p : Polynomial ℂ) : v (Polynomial.aeval x p) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine v.map_sum_le (fun i _ => ?_)
  exact (le_of_valuation_complex_lem_7 aux_sym_6589 _ _).trans (by rw [v.map_pow]; exact pow_le_one' hx _)

theorem le_of_valuation_poly_lem_15 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    (t : L) (q : Polynomial ℂ) (hq : 0 < q.natDegree) (h_step_508 : v (Polynomial.aeval t q) < 1) :
    v t ≤ 1 := by
  by_contra h
  rw [not_le] at h
  have aux_sym_9449 : v t ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
  have aux_sym_8976 : v (∑ i ∈ Finset.range q.natDegree, q.coeff i • t ^ i) < v t ^ q.natDegree := by
    refine v.map_sum_lt (pow_ne_zero _ aux_sym_9449) (fun i hi => ?_)
    refine (le_of_valuation_complex_lem_7 aux_sym_6589 _ _).trans_lt ?_
    rw [v.map_pow]
    exact pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have htop : v (q.coeff q.natDegree • t ^ q.natDegree) = v t ^ q.natDegree := by
    rw [Algebra.smul_def, v.map_mul, v.map_pow, alg_hom_complex_eq_of_valuation_lem_8 aux_sym_6589]
    · rw [one_mul]
    · exact Polynomial.leadingCoeff_ne_zero.2 (Polynomial.ne_zero_of_natDegree_gt hq)
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, v.map_add_eq_of_lt_right (htop ▸ aux_sym_8976),
    htop] at h_step_508
  exact absurd h_step_508 (not_lt.2 (one_lt_pow' h hq.ne').le)

theorem le_of_valuation_complex_lem_8 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {t : L} (aux_sym_799 : v t ≤ 1) (b : integralClosure (Algebra.adjoin ℂ {t}) L) : v b ≤ 1 := by
  have hA : ∀ a : Algebra.adjoin ℂ {t}, v (a : L) ≤ 1 := by
    rintro ⟨a, ha⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
    obtain ⟨p, rfl⟩ := ha
    exact poly_aeval_le_of_valuation_lem_9 aux_sym_6589 aux_sym_799 p
  obtain ⟨p, aux_sym_6094, hp⟩ := (b.2 : IsIntegral _ (b : L))
  by_contra h
  rw [not_le] at h
  have aux_sym_989 : v b ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
  have hn : p.natDegree ≠ 0 := by
    intro hn
    rw [Polynomial.Monic.natDegree_eq_zero aux_sym_6094] at hn
    simp [hn] at hp
  have aux_sym_8976 : v (∑ i ∈ Finset.range p.natDegree,
      algebraMap (Algebra.adjoin ℂ {t}) L (p.coeff i) * (b : L) ^ i) < v b ^ p.natDegree := by
    refine v.map_sum_lt (pow_ne_zero _ aux_sym_989) (fun i hi => ?_)
    rw [v.map_mul, v.map_pow]
    refine (mul_le_of_le_one_left' (hA _)).trans_lt ?_
    exact pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have htop : v (algebraMap (Algebra.adjoin ℂ {t}) L (p.coeff p.natDegree) *
      (b : L) ^ p.natDegree) = v b ^ p.natDegree := by
    rw [aux_sym_6094.coeff_natDegree, map_one, one_mul, v.map_pow]
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at hp
  have := v.map_add_eq_of_lt_right (htop ▸ aux_sym_8976)
  rw [hp, htop, v.map_zero] at this
  exact pow_ne_zero _ aux_sym_989 this.symm

theorem poly_ideal_iff_of_valuation_lem {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (q : Polynomial ℂ) (hq : Irreducible q) (v : Valuation L Γ)
    (aux_sym_6589 : valuationComplexDef v) (h_step_508 : v (Polynomial.aeval t q) < 1) :
    (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1) ∧
    ∃ P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L), P.IsPrime ∧ P ≠ ⊥ ∧
      (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q → b ∈ P) ∧
      ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b < 1 ↔ b ∈ P := by
  have aux_sym_2439 : 0 < q.natDegree := Irreducible.natDegree_pos hq
  have aux_sym_799 := le_of_valuation_poly_lem_15 aux_sym_6589.1 t q aux_sym_2439 h_step_508
  have hB := le_of_valuation_complex_lem_8 aux_sym_6589.1 aux_sym_799
  refine ⟨hB, ?_⟩
  obtain ⟨aux_sym_9084, hbq⟩ := poly_complex_eq_lem_5 t q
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
    by_contra aux_sym_8036
    rw [not_or] at aux_sym_8036
    have ha : v (a : L) = 1 := le_antisymm (hB a) (not_lt.1 aux_sym_8036.1)
    have hb : v (b : L) = 1 := le_antisymm (hB b) (not_lt.1 aux_sym_8036.2)
    rw [v.map_mul, ha, hb, one_mul] at hab
    exact lt_irrefl _ hab
  · intro h
    have hm : aux_sym_9084 ∈ P := by
      show v (aux_sym_9084 : L) < 1
      rw [hbq]
      exact h_step_508
    rw [h, Ideal.mem_bot] at hm
    apply ht
    refine ⟨q, hq.ne_zero, ?_⟩
    rw [← hbq, hm]
    rfl
  · intro b hb
    show v (b : L) < 1
    rw [hb]
    exact h_step_508


theorem complex_lem_208 {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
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

theorem ne_zero_of_ideal_lem_5 {B : Type} [CommRing B] [IsDedekindDomain B] (P : Ideal B)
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

theorem aux_eq_lem_13537 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hl : aux_sym_6360 γ = aux_sym_6360 δ)
    (ho : aux_sym_9748 γ = aux_sym_9748 δ) : γ = δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  unfold aux_sym_6360 at hl
  unfold aux_sym_9748 at ho
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe,
    WithZero.unzero_coe] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · exact hl
  · exact neg_inj.1 ho

theorem aux_eq_lem_2016 {γ : Γ} (hγ : γ ≠ 0) (k : ℤ) : aux_sym_9748 (γ ^ k) = k * aux_sym_9748 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  rw [← WithZero.coe_zpow]
  unfold aux_sym_9748
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe,
    WithZero.unzero_coe, toAdd_zpow]
  show -(k • (ofLex (Multiplicative.toAdd a))).2 = k * -(ofLex (Multiplicative.toAdd a)).2
  rw [Prod.smul_snd, smul_eq_mul, mul_neg]

theorem aux_lt_lem_925 {γ : Γ} (hγ : γ ≠ 0) (h1 : γ < 1) (hl : aux_sym_6360 γ = 0) : 0 < aux_sym_9748 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  unfold aux_sym_6360 at hl
  unfold aux_sym_9748
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe] at hl ⊢
  have h2 : Multiplicative.toAdd a < 0 := by
    rw [← WithZero.coe_one, WithZero.coe_lt_coe] at h1
    exact h1
  have h3 := Prod.Lex.lt_iff.1 h2
  simp only [hl, ofLex_zero, Prod.fst_zero, Prod.snd_zero] at h3
  rcases h3 with h3 | ⟨-, h3⟩
  · exact absurd h3 (lt_irrefl _)
  · exact neg_pos.2 h3

theorem aux_eq_zero_lem_555 : aux_sym_9748 (1 : Γ) = 0 := by
  unfold aux_sym_9748
  rw [dif_neg one_ne_zero]
  rfl

theorem ideal_complex_iff_of_valuation_lem {L : Type} [Field L] [Algebra ℂ L] {t : L} {v : Valuation L Γ}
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
    by_contra aux_sym_8036
    rw [not_or] at aux_sym_8036
    have ha : v (a : L) = 1 := le_antisymm (hB a) (not_lt.1 aux_sym_8036.1)
    have hb : v (b : L) = 1 := le_antisymm (hB b) (not_lt.1 aux_sym_8036.2)
    rw [v.map_mul, ha, hb, one_mul] at hab
    exact lt_irrefl _ hab

theorem eq_of_valuation_complex_lem_8 {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (v w : Valuation L Γ) (aux_sym_6589 : valuationComplexDef v) (hw : valuationComplexDef w)
    (h_step_47838 : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1)
    (hwB : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, w b ≤ 1)
    (hc : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b < 1 ↔ w b < 1) : v = w := by
  obtain ⟨-, h_step_35767, h_step_34781, -⟩ := complex_lem_208 t ht hfd
  obtain ⟨P, hPp, h_step_22719⟩ := ideal_complex_iff_of_valuation_lem h_step_47838
  have h_step_5868 : ∀ b, b ∈ P ↔ w b < 1 := fun b => (h_step_22719 b).trans (hc b)
  have hu : ∀ b, b ∉ P → v b = 1 ∧ w b = 1 := fun b hb =>
    ⟨le_antisymm (h_step_47838 b) (not_lt.1 (fun h => hb ((h_step_22719 b).2 h))),
      le_antisymm (hwB b) (not_lt.1 (fun h => hb ((h_step_5868 b).2 h)))⟩
  have hP0 : P ≠ ⊥ := by
    intro hP
    obtain ⟨t₁, ht₁⟩ := aux_sym_6589.2
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective
      (A := integralClosure (Algebra.adjoin ℂ {t}) L) t₁
    have aux_sym_989 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    rcases eq_or_ne a 0 with rfl | ha0
    · simp [aux_sym_9748] at ht₁
    · have hva := (hu a (by rw [hP, Ideal.mem_bot]; exact ha0)).1
      have hvb := (hu b (by rw [hP, Ideal.mem_bot]; exact aux_sym_989)).1
      have : v (algebraMap _ L a / algebraMap _ L b) = 1 := by
        rw [map_div₀]
        exact (div_eq_one_iff_eq
          (by rw [show v (algebraMap _ L b) = v b from rfl, hvb]; exact one_ne_zero)).2
          (by rw [show v (algebraMap _ L b) = v b from rfl, hvb]; exact hva)
      rw [this, aux_eq_zero_lem_555] at ht₁
      exact zero_ne_one ht₁
  have : P.IsPrime := hPp
  obtain ⟨p₀, hp₀, h_step_10392, hrep⟩ := ne_zero_of_ideal_lem_5 P hP0
  have aux_sym_5406 : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 →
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
  have h_step_2415 : ∀ x : L, x ≠ 0 → ∃ k : ℤ, v x = v p₀ ^ k ∧ w x = w p₀ ^ k := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective
      (A := integralClosure (Algebra.adjoin ℂ {t}) L) x
    have aux_sym_989 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at hx
    obtain ⟨n, hn1, hn2⟩ := aux_sym_5406 a ha0
    obtain ⟨m, hm1, aux_sym_3668⟩ := aux_sym_5406 b aux_sym_989
    have aux_sym_10642 : v (p₀ : L) ≠ 0 := v.ne_zero_iff.2 (by exact_mod_cast h_step_10392)
    have hw0 : w (p₀ : L) ≠ 0 := w.ne_zero_iff.2 (by exact_mod_cast h_step_10392)
    refine ⟨(n : ℤ) - m, ?_, ?_⟩
    · rw [map_div₀, zpow_sub₀ aux_sym_10642, zpow_natCast, zpow_natCast]
      exact congrArg₂ (· / ·) hn1 hm1
    · rw [map_div₀, zpow_sub₀ hw0, zpow_natCast, zpow_natCast]
      exact congrArg₂ (· / ·) hn2 aux_sym_3668
  have aux_sym_10642 : v (p₀ : L) ≠ 0 := v.ne_zero_iff.2 (by exact_mod_cast h_step_10392)
  have hw0 : w (p₀ : L) ≠ 0 := w.ne_zero_iff.2 (by exact_mod_cast h_step_10392)
  have aux_sym_1338 : ∀ u : Valuation L Γ, valuationComplexDef u → u (p₀ : L) ≠ 0 → u (p₀ : L) < 1 →
      (∀ x : L, x ≠ 0 → ∃ k : ℤ, u x = u p₀ ^ k) → aux_sym_9748 (u p₀) = 1 := by
    intro u hu' h0 h1 hz
    obtain ⟨t₁, ht₁⟩ := hu'.2
    have aux_sym_9449 : t₁ ≠ 0 := by
      rintro rfl
      simp [aux_sym_9748] at ht₁
    obtain ⟨k, hk⟩ := hz t₁ aux_sym_9449
    rw [hk, aux_eq_lem_2016 h0] at ht₁
    have hpos := aux_lt_lem_925 h0 h1 (hu'.1.1 _)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' ht₁ with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · omega
  have hg : v (p₀ : L) = w (p₀ : L) := by
    refine aux_eq_lem_13537 aux_sym_10642 hw0 (by rw [aux_sym_6589.1.1, hw.1.1]) ?_
    rw [aux_sym_1338 v aux_sym_6589 aux_sym_10642 ((h_step_22719 p₀).1 hp₀) (fun x hx => (h_step_2415 x hx).imp fun _ h => h.1),
      aux_sym_1338 w hw hw0 ((h_step_5868 p₀).1 hp₀) (fun x hx => (h_step_2415 x hx).imp fun _ h => h.2)]
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · obtain ⟨k, aux_sym_6640, aux_sym_969⟩ := h_step_2415 x hx
    rw [aux_sym_6640, aux_sym_969, hg]

def auxDef_5454 : Multiplicative ℤ →* Multiplicative (ℝ ×ₗ ℤ) where
  toFun n := Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd n))
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext <;> simp
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext <;> simp

theorem aux_mono_lem_125 : Monotone auxDef_5454 := by
  intro a b h
  show toLex ((0 : ℝ), Multiplicative.toAdd a) ≤ toLex ((0 : ℝ), Multiplicative.toAdd b)
  exact Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨rfl, h⟩)

theorem aux_eq_zero_lem_1821 (y : WithZero (Multiplicative ℤ)) :
    aux_sym_6360 (WithZero.map' auxDef_5454 y) = 0 := by
  induction y using WithZero.recZeroCoe with
  | zero => simp [aux_sym_6360]
  | coe a =>
    rw [WithZero.map'_coe]
    unfold aux_sym_6360
    rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
    rfl

theorem aux_lem_6413 (a : Multiplicative ℤ) :
    aux_sym_9748 (WithZero.map' auxDef_5454 (a : WithZero (Multiplicative ℤ))) =
      -Multiplicative.toAdd a := by
  rw [WithZero.map'_coe]
  unfold aux_sym_9748
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem aux_iff_lem_306 {γ : Γ} (hγ : γ ≠ 0) (hl : aux_sym_6360 γ = 0) : γ ≤ 1 ↔ 0 ≤ aux_sym_9748 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  unfold aux_sym_6360 at hl
  unfold aux_sym_9748
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe] at hl ⊢
  rw [← WithZero.coe_one, WithZero.coe_le_coe]
  show Multiplicative.toAdd a ≤ 0 ↔ _
  rw [Prod.Lex.le_iff]
  simp only [hl, ofLex_zero, Prod.fst_zero, Prod.snd_zero, lt_irrefl, false_or, true_and]
  omega

theorem aux_iff_lem_165 {γ : Γ} (hγ : γ ≠ 0) (hl : aux_sym_6360 γ = 0) : γ < 1 ↔ 0 < aux_sym_9748 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  unfold aux_sym_6360 at hl
  unfold aux_sym_9748
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe] at hl ⊢
  rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  show Multiplicative.toAdd a < 0 ↔ _
  rw [Prod.Lex.lt_iff]
  simp only [hl, ofLex_zero, Prod.fst_zero, Prod.snd_zero, lt_irrefl, false_or, true_and]
  omega

theorem valuation_complex_iff_of_ideal_lem {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L))
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    ∃ v : Valuation L Γ, valuationComplexDef v ∧
      (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1 ∧ (v b < 1 ↔ b ∈ P)) ∧
      (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 → ∀ n : ℕ,
        b ∈ P ^ n ↔ (n : ℤ) ≤ aux_sym_9748 (v b)) := by
  obtain ⟨-, h_step_35767, h_step_34781, -⟩ := complex_lem_208 t ht hfd
  let P' : IsDedekindDomain.HeightOneSpectrum (integralClosure (Algebra.adjoin ℂ {t}) L) :=
    ⟨P, hP, hP0⟩
  let v : Valuation L Γ := (IsDedekindDomain.HeightOneSpectrum.valuation L P').map
    (WithZero.map' auxDef_5454) (WithZero.map'_mono aux_mono_lem_125)
  have hlg : ∀ x, aux_sym_6360 (v x) = 0 := fun x => aux_eq_zero_lem_1821 _
  have h_step_47838 : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L,
      v b = WithZero.map' auxDef_5454 (P'.intValuation b) := fun b => by
    show WithZero.map' auxDef_5454 (IsDedekindDomain.HeightOneSpectrum.valuation L P'
      (algebraMap _ L b)) = _
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  have aux_sym_5406 : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 → ∀ n : ℕ,
      b ∈ P ^ n ↔ (n : ℤ) ≤ aux_sym_9748 (v b) := by
    intro b hb n
    have h0 : P'.intValuation b ≠ 0 :=
      IsDedekindDomain.HeightOneSpectrum.intValuation_ne_zero P' b hb
    obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.1 h0
    rw [← IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem P' b n, h_step_47838, ← ha,
      aux_lem_6413, WithZero.exp, WithZero.coe_le_coe, ← Multiplicative.toAdd_le]
    simp only [toAdd_ofAdd]
    omega
  have h_step_47557 : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 → v b ≠ 0 := fun b hb =>
    v.ne_zero_iff.2 (by exact_mod_cast hb)
  have hle : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1 := by
    intro b
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · rw [aux_iff_lem_306 (h_step_47557 b hb) (hlg _)]
      have := (aux_sym_5406 b hb 0).1 (by simp)
      exact_mod_cast this
  refine ⟨v, ⟨⟨hlg, fun c => ?_⟩, ?_⟩, fun b => ⟨hle b, ?_⟩, aux_sym_5406⟩
  · rcases eq_or_ne c 0 with rfl | hc
    · simp [aux_sym_9748]
    · obtain ⟨b₁, hb₁⟩ := poly_complex_eq_lem_5 t (Polynomial.C c)
      obtain ⟨b₂, hb₂⟩ := poly_complex_eq_lem_5 t (Polynomial.C c⁻¹)
      rw [Polynomial.aeval_C] at hb₁ hb₂
      have h1 : v (algebraMap ℂ L c) ≤ 1 := hb₁ ▸ hle b₁
      have h2 : v (algebraMap ℂ L c⁻¹) ≤ 1 := hb₂ ▸ hle b₂
      have h3 : v (algebraMap ℂ L c) * v (algebraMap ℂ L c⁻¹) = 1 := by
        rw [← v.map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, v.map_one]
      have h4 : v (algebraMap ℂ L c) = 1 :=
        le_antisymm h1 (h3 ▸ mul_le_of_le_one_right' h2)
      rw [h4, aux_eq_zero_lem_555]
  · obtain ⟨π, hπ⟩ := IsDedekindDomain.HeightOneSpectrum.valuation_exists_uniformizer L P'
    refine ⟨π, ?_⟩
    show aux_sym_9748 (WithZero.map' auxDef_5454 _) = 1
    rw [hπ, WithZero.exp, aux_lem_6413]
    simp
  · rcases eq_or_ne b 0 with rfl | hb
    · simp
    · rw [aux_iff_lem_165 (h_step_47557 b hb) (hlg _), ← pow_one P, aux_sym_5406 b hb 1]
      simp only [Nat.cast_one]
      omega


def finrankIdealComplexDef {L : Type} [Field L] [Algebra ℂ L] {t : L}
    (P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L)) : ℕ :=
  letI : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
  finrank ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P)

theorem complex_of_ideal_lem {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L))
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    letI : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
    FiniteDimensional ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := by
  let : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
  let : Module ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Algebra.toModule
  obtain ⟨-, h_step_35767, -, hfin⟩ := complex_lem_208 t ht hfd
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
theorem poly_finrank_iff_lem {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (q : Polynomial ℂ) (hq : Irreducible q) :
    ∃ Ps : Finset (Ideal (integralClosure (Algebra.adjoin ℂ {t}) L)),
      ∃ e : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L) → ℕ,
      (∀ P, P ∈ Ps ↔ P.IsPrime ∧ P ≠ ⊥ ∧
        ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q → b ∈ P) ∧
      (∀ P ∈ Ps, ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q →
        b ∈ P ^ e P ∧ b ∉ P ^ (e P + 1)) ∧
      ∑ P ∈ Ps, e P * finrankIdealComplexDef P =
        finrank ℂ⟮t⟯ L * q.natDegree := by
  obtain ⟨hDA, h_step_35767, h_step_34781, hfin⟩ := complex_lem_208 t ht hfd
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
  let aux_sym_3147 : Algebra.adjoin ℂ {t} := ⟨Polynomial.aeval t q, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩
  have hinj : Function.Injective (Polynomial.aeval (R := ℂ) t) := transcendental_iff_injective.1 ht
  let φ : Polynomial ℂ ≃ₐ[ℂ] Algebra.adjoin ℂ {t} :=
    (AlgEquiv.ofInjective (Polynomial.aeval t) hinj).trans
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval ℂ t).symm)
  have h_step_7002 : φ q = aux_sym_3147 := rfl
  let aux_sym_2443 : Ideal (Algebra.adjoin ℂ {t}) := Ideal.span {aux_sym_3147}
  have h_step_47421 : aux_sym_2443 = Ideal.map φ (Ideal.span {q}) := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have : (Ideal.span {q}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hq
  have hmax : aux_sym_2443.IsMaximal := h_step_47421 ▸ Ideal.map_isMaximal_of_equiv φ
  have aux_sym_2439 : aux_sym_3147 ≠ 0 := fun h => ht ⟨q, hq.ne_zero, congrArg Subtype.val h⟩
  have hp0 : aux_sym_2443 ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact aux_sym_2439
  have hsum := Ideal.sum_ramification_inertia (integralClosure (Algebra.adjoin ℂ {t}) L)
    ℂ⟮t⟯ L hp0
  have h_step_11213 : finrank ℂ (Algebra.adjoin ℂ {t} ⧸ aux_sym_2443) = q.natDegree := by
    rw [← (Ideal.quotientEquivAlg (Ideal.span {q}) aux_sym_2443 φ h_step_47421).toLinearEquiv.finrank_eq]
    exact (AdjoinRoot.powerBasis hq.ne_zero).finrank.trans (AdjoinRoot.powerBasis_dim hq.ne_zero)
  have h_step_40234 : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q →
      b = algebraMap _ _ aux_sym_3147 := fun b hb => Subtype.ext hb
  have h_step_583 : Ideal.map
      (algebraMap (Algebra.adjoin ℂ {t}) (integralClosure (Algebra.adjoin ℂ {t}) L)) aux_sym_2443 =
        Ideal.span {algebraMap _ _ aux_sym_3147} := by
    rw [Ideal.map_span, Set.image_singleton]
  have hcomap : ∀ P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L), P.IsPrime →
      (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q → b ∈ P) →
      aux_sym_2443 = Ideal.comap (algebraMap _ _) P := by
    intro P hP hq'
    refine hmax.eq_of_le (Ideal.IsPrime.comap _).ne_top ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hq' _ rfl
  have hmem : ∀ P,
      P ∈ IsDedekindDomain.primesOverFinset aux_sym_2443 (integralClosure (Algebra.adjoin ℂ {t}) L) ↔
        P.IsPrime ∧ P ≠ ⊥ ∧ ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L,
        (b : L) = Polynomial.aeval t q → b ∈ P := by
    intro P
    rw [IsDedekindDomain.mem_primesOverFinset_iff hp0]
    show P.IsPrime ∧ P.LiesOver aux_sym_2443 ↔ _
    rw [Ideal.liesOver_iff]
    constructor
    · rintro ⟨hP, hlo⟩
      refine ⟨hP, ?_, ?_⟩
      · rintro rfl
        apply hp0
        rw [hlo]
        exact Ideal.comap_bot_of_injective _ hAB
      · intro b hb
        rw [h_step_40234 b hb]
        have : aux_sym_3147 ∈ Ideal.under (Algebra.adjoin ℂ {t}) P := hlo ▸ Ideal.mem_span_singleton_self aux_sym_3147
        exact this
    · rintro ⟨hP, -, hq'⟩
      exact ⟨hP, hcomap P hP hq'⟩
  have he : ∀ P ∈ IsDedekindDomain.primesOverFinset aux_sym_2443 (integralClosure (Algebra.adjoin ℂ {t}) L),
      ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q →
        b ∈ P ^ aux_sym_2443.ramificationIdx' P ∧ b ∉ P ^ (aux_sym_2443.ramificationIdx' P + 1) := by
    intro P hP b hb
    obtain ⟨hPp, hP0, -⟩ := (hmem P).1 hP
    rw [h_step_40234 b hb]
    have aux_sym_2720 : ∀ n, Ideal.map (algebraMap (Algebra.adjoin ℂ {t})
        (integralClosure (Algebra.adjoin ℂ {t}) L)) aux_sym_2443 ≤ P ^ n ↔ algebraMap _ _ aux_sym_3147 ∈ P ^ n :=
      fun n => by rw [h_step_583, Ideal.span_singleton_le_iff_mem]
    obtain ⟨v, -, -, h_step_48820⟩ := valuation_complex_iff_of_ideal_lem t ht hfd P hPp hP0
    have aux_sym_989 :
        algebraMap (Algebra.adjoin ℂ {t}) (integralClosure (Algebra.adjoin ℂ {t}) L) aux_sym_3147 ≠ 0 :=
      fun h => aux_sym_2439 (hAB (h.trans (map_zero _).symm))
    have aux_sym_7917 : ∃ n, ∀ k, Ideal.map (algebraMap (Algebra.adjoin ℂ {t})
        (integralClosure (Algebra.adjoin ℂ {t}) L)) aux_sym_2443 ≤ P ^ k → k ≤ n :=
      ⟨(aux_sym_9748 (v (algebraMap _ (integralClosure (Algebra.adjoin ℂ {t}) L) aux_sym_3147))).toNat, fun k hk => by
        have := (h_step_48820 _ aux_sym_989 k).1 ((aux_sym_2720 k).1 hk)
        omega⟩
    refine ⟨(aux_sym_2720 _).1 Ideal.le_pow_ramificationIdx', fun h => ?_⟩
    have h2 := Nat.find_spec aux_sym_7917 _ ((aux_sym_2720 _).2 h)
    rw [← Ideal.ramificationIdx'_eq_find aux_sym_7917] at h2
    omega
  have hf : ∀ P ∈ IsDedekindDomain.primesOverFinset aux_sym_2443 (integralClosure (Algebra.adjoin ℂ {t}) L),
      finrankIdealComplexDef P = aux_sym_2443.inertiaDeg' P * q.natDegree := by
    intro P hP
    let : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
    let : Module ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Algebra.toModule
    show finrank ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) = _
    obtain ⟨hPp, hP0, hq'⟩ := (hmem P).1 hP
    have hc := (hcomap P hPp hq').symm
    have : P.IsMaximal := hPp.isMaximal hP0
    let : Field (Algebra.adjoin ℂ {t} ⧸ aux_sym_2443) := Ideal.Quotient.field aux_sym_2443
    unfold Ideal.inertiaDeg'
    rw [dif_pos hc]
    let : Algebra (Algebra.adjoin ℂ {t} ⧸ aux_sym_2443) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Ideal.Quotient.algebraQuotientOfLEComap hc.ge
    let : SMul (Algebra.adjoin ℂ {t} ⧸ aux_sym_2443) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Algebra.toSMul
    let : Module (Algebra.adjoin ℂ {t} ⧸ aux_sym_2443) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Algebra.toModule
    let : Algebra ℂ (Algebra.adjoin ℂ {t} ⧸ aux_sym_2443) := Ideal.Quotient.algebra ℂ
    let : Module ℂ (Algebra.adjoin ℂ {t} ⧸ aux_sym_2443) := Algebra.toModule
    have : Module.Free ℂ (Algebra.adjoin ℂ {t} ⧸ aux_sym_2443) := Module.Free.of_divisionRing ℂ _
    have : Module.Free (Algebra.adjoin ℂ {t} ⧸ aux_sym_2443) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Module.Free.of_divisionRing _ _
    have : IsScalarTower ℂ (Algebra.adjoin ℂ {t} ⧸ aux_sym_2443)
        (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    rw [← Module.finrank_mul_finrank ℂ (Algebra.adjoin ℂ {t} ⧸ aux_sym_2443), h_step_11213, mul_comm]
  refine ⟨IsDedekindDomain.primesOverFinset aux_sym_2443 (integralClosure (Algebra.adjoin ℂ {t}) L),
    fun P => aux_sym_2443.ramificationIdx' P, hmem, he, ?_⟩
  rw [← hsum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun P hP => ?_)
  rw [hf P hP, mul_assoc]

theorem eq_of_ideal_complex_lem {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L))
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) : finrankIdealComplexDef P = 1 := by
  let : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
  let : Module ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Algebra.toModule
  have hfin := complex_of_ideal_lem t ht hfd P hP hP0
  obtain ⟨-, h_step_35767, -, -⟩ := complex_lem_208 t ht hfd
  have : P.IsMaximal := hP.isMaximal hP0
  let : Field (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.field P
  have : Module.Free ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
    Module.Free.of_divisionRing ℂ _
  have : Algebra.IsIntegral ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
    Algebra.IsIntegral.of_finite ℂ _
  show finrank ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) = 1
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.2
    IsAlgClosed.algebraMap_bijective_of_isIntegral

theorem valuation_finrank_iff_lem {L : Type} [Field L] [Algebra ℂ L] (hL : AuxNs699 ℂ L) (t : L)
    (ht : Transcendental ℂ t) (a : ℂ) :
    FiniteDimensional ℂ⟮t⟯ L ∧ ∃ T : Finset (Valuation L Γ),
      (∀ v, v ∈ T ↔ valuationComplexDef v ∧ v (t - algebraMap ℂ L a) < 1) ∧
      ∑ v ∈ T, (aux_sym_9748 (v (t - algebraMap ℂ L a))).toNat = finrank ℂ⟮t⟯ L := by
  have hq : Irreducible (Polynomial.X - Polynomial.C a) := Polynomial.irreducible_X_sub_C a
  have h_step_12378 : Polynomial.aeval t (Polynomial.X - Polynomial.C a) = t - algebraMap ℂ L a := by
    simp
  rw [← h_step_12378]
  obtain ⟨⟨t₀, h₀, h_step_46520⟩, -⟩ := hL
  have hfd : FiniteDimensional ℂ⟮t⟯ L := aux_lem_17474 t₀ t h₀ h_step_46520 ht
  refine ⟨hfd, ?_⟩
  obtain ⟨Ps, e, hPs, he, hsum⟩ := poly_finrank_iff_lem t ht hfd _ hq
  obtain ⟨aux_sym_9084, hbq⟩ := poly_complex_eq_lem_5 t (Polynomial.X - Polynomial.C a)
  have aux_sym_989 : aux_sym_9084 ≠ 0 := by
    intro h
    apply ht
    refine ⟨_, hq.ne_zero, ?_⟩
    rw [← hbq, h]
    rfl
  have hex := fun P (hP : P ∈ Ps) =>
    valuation_complex_iff_of_ideal_lem t ht hfd P ((hPs P).1 hP).1 ((hPs P).1 hP).2.1
  choose! V hV using hex
  refine ⟨Ps.image V, ?_, ?_⟩
  · intro v
    constructor
    · intro aux_sym_6589
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 aux_sym_6589
      refine ⟨(hV P hP).1, ?_⟩
      rw [← hbq]
      exact ((hV P hP).2.1 aux_sym_9084).2.2 (((hPs P).1 hP).2.2 aux_sym_9084 hbq)
    · rintro ⟨aux_sym_6589, h_step_508⟩
      obtain ⟨h_step_47838, P, hPp, hP0, h_step_8840, hc⟩ := poly_ideal_iff_of_valuation_lem t ht hfd _ hq v aux_sym_6589 h_step_508
      have hP : P ∈ Ps := (hPs P).2 ⟨hPp, hP0, h_step_8840⟩
      refine Finset.mem_image.2 ⟨P, hP, ?_⟩
      refine eq_of_valuation_complex_lem_8 t ht hfd (V P) v (hV P hP).1 aux_sym_6589
        (fun b => ((hV P hP).2.1 b).1) h_step_47838 ?_
      intro b
      rw [((hV P hP).2.1 b).2, hc b]
  · rw [Finset.sum_image]
    · rw [Polynomial.natDegree_X_sub_C, mul_one] at hsum
      rw [← hsum]
      refine Finset.sum_congr rfl (fun P hP => ?_)
      rw [eq_of_ideal_complex_lem t ht hfd P ((hPs P).1 hP).1 ((hPs P).1 hP).2.1, mul_one]
      obtain ⟨h1, h2⟩ := he P hP aux_sym_9084 hbq
      have aux_sym_5336 := ((hV P hP).2.2 aux_sym_9084 aux_sym_989 (e P)).1 h1
      have aux_sym_5555 : ¬ ((e P + 1 : ℕ) : ℤ) ≤ aux_sym_9748 (V P aux_sym_9084) := fun h =>
        h2 (((hV P hP).2.2 aux_sym_9084 aux_sym_989 (e P + 1)).2 h)
      rw [← hbq]
      omega
    · intro P hP P' hP' h_step_29830
      ext b
      rw [← ((hV P hP).2.1 b).2, ← ((hV P' hP').2.1 b).2, h_step_29830]

theorem aux_eq_lem_11938 (γ : Γ) (h0 : γ ≠ 0) (hl : aux_sym_6360 γ = 0) (ho : aux_sym_9748 γ = 0) : γ = 1 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl ho
  have : Multiplicative.toAdd a = toLex (0, 0) := by
    apply_fun ofLex
    ext <;> simp [hl, ho]
  rw [← WithZero.coe_one]; congr 1

theorem aux_iff_lem_526 (γ : Γ) (h0 : γ ≠ 0) (hl : aux_sym_6360 γ = 0) : γ < 1 ↔ 0 < aux_sym_9748 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  rw [show (0 : ℝ ×ₗ ℤ) = toLex (0, 0) from rfl, ← toLex_ofLex (Multiplicative.toAdd a),
      Prod.Lex.toLex_lt_toLex]
  simp [hl]

theorem alg_hom_complex_eq_of_valuation_lem_3 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (aux_sym_6589 : aux_sym_9762 ℂ v)
    (c : ℂ) (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 :=
  aux_eq_lem_11938 _ (by rw [Ne, Valuation.zero_iff]; exact (map_ne_zero _).mpr hc) (aux_sym_6589.1 _) (aux_sym_6589.2 c)

theorem mvpoly_poly_le_lem_56 (Φ : MvPolynomial (Fin 2) ℂ) :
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

def mvpolyPolyAlgHomDef_31 : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] Polynomial (Polynomial ℂ) :=
  (renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)).trans ((finSuccEquiv ℂ 1).trans
    (Polynomial.mapAlgEquiv (uniqueAlgEquiv ℂ (Fin 1))))

theorem poly_eq_lem_96 : mvpolyPolyAlgHomDef_31 (X 0) = Polynomial.C Polynomial.X := by
  have h : (1 : Fin 2) = Fin.succ 0 := rfl
  simp only [mvpolyPolyAlgHomDef_31, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv, renameEquiv_apply,
    rename_X, Equiv.swap_apply_left]
  rw [h, finSuccEquiv_X_succ]
  simp [uniqueAlgEquiv_apply]

theorem poly_eq_lem_97 : mvpolyPolyAlgHomDef_31 (X 1) = Polynomial.X := by
  simp only [mvpolyPolyAlgHomDef_31, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv, renameEquiv_apply,
    rename_X, Equiv.swap_apply_right, finSuccEquiv_X_zero, Polynomial.map_X]

theorem poly_eq_of_mvpoly_complex_lem_2 (P : MvPolynomial (Fin 2) ℂ) :
    (mvpolyPolyAlgHomDef_31 P).natDegree = degreeOf 1 P := by
  simp only [mvpolyPolyAlgHomDef_31, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv]
  rw [Polynomial.natDegree_map_eq_of_injective (AlgEquiv.injective _), natDegree_finSuccEquiv]
  have := degreeOf_rename_of_injective (p := P) (Equiv.swap (0 : Fin 2) 1).injective 1
  simpa using this

theorem poly_complex_eq_of_mvpoly_lem_2 (P : MvPolynomial (Fin 2) ℂ) (h : P.totalDegree ≤ degreeOf 1 P) :
    ∃ c : ℂ, (mvpolyPolyAlgHomDef_31 P).coeff (degreeOf 1 P) = Polynomial.C c := by
  simp only [mvpolyPolyAlgHomDef_31, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv,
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

theorem poly_alg_hom_of_mvpoly_lem_5 {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (Q : MvPolynomial (Fin 2) ℂ) :
    Polynomial.eval₂ (Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] L).toRingHom y (mvpolyPolyAlgHomDef_31 Q) =
      aeval ![x, y] Q := by
  have : (Polynomial.eval₂RingHom (Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] L).toRingHom y).comp
      (mvpolyPolyAlgHomDef_31 : MvPolynomial (Fin 2) ℂ →+* Polynomial (Polynomial ℂ)) =
      (aeval ![x, y]).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have h := mvpolyPolyAlgHomDef_31.commutes r
      simp only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply] at h
      simp [h]
    · intro i
      fin_cases i
      · simp [poly_eq_lem_96]
      · simp [poly_eq_lem_97]
  exact RingHom.congr_fun this Q

theorem mvpoly_finrank_eq_of_poly_lem {L : Type} [Field L] [Algebra ℂ L] (Φ : MvPolynomial (Fin 2) ℂ)
    (hirr : Irreducible Φ)
    (hinf : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree = Φ.totalDegree)
    (x y : L) (hx : Transcendental ℂ x) (hxy : ℂ⟮x, y⟯ = ⊤) (h0 : aeval ![x, y] Φ = 0) :
    finrank ℂ⟮x⟯ L = Φ.totalDegree := by
  have h_step_40436 : degreeOf 1 Φ = Φ.totalDegree :=
    le_antisymm (degreeOf_le_totalDegree _ _) (hinf ▸ mvpoly_poly_le_lem_56 Φ)
  set Ψ := mvpolyPolyAlgHomDef_31 Φ with hΨ
  have h_step_30704 : Ψ.natDegree = Φ.totalDegree := by rw [hΨ, poly_eq_of_mvpoly_complex_lem_2, h_step_40436]
  obtain ⟨c, hc⟩ := poly_complex_eq_of_mvpoly_lem_2 Φ h_step_40436.ge
  have hlc : Ψ.leadingCoeff = Polynomial.C c := by
    rw [Polynomial.leadingCoeff, h_step_30704, ← h_step_40436]; exact hc
  have h_step_42850 : Irreducible Ψ := (MulEquiv.irreducible_iff mvpolyPolyAlgHomDef_31).2 hirr
  have hc0 : c ≠ 0 := by
    intro h
    apply h_step_42850.ne_zero
    rw [← Polynomial.leadingCoeff_eq_zero, hlc, h, Polynomial.C_0]
  set h_step_53576 := Polynomial.C (Polynomial.C c⁻¹) * Ψ with h_step_24514
  have h_step_16576 : h_step_53576.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    (by rw [hlc, ← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1])
  have h_step_36420 : Irreducible h_step_53576 := (irreducible_isUnit_mul
    (Polynomial.isUnit_C.2 (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2
        (inv_ne_zero hc0))))).2 h_step_42850
  have hG : Irreducible (h_step_53576.map (algebraMap (Polynomial ℂ) (RatFunc ℂ))) :=
    (h_step_16576.irreducible_iff_irreducible_map_fraction_map).1 h_step_36420
  set φ := RatFunc.algEquivOfTranscendental x hx
  set P := (h_step_53576.map (algebraMap (Polynomial ℂ) (RatFunc ℂ))).map φ.toRingEquiv.toRingHom with hP
  have hPirr : Irreducible P :=
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv φ.toRingEquiv)).2 hG
  have h_step_45998 : P.Monic := (h_step_16576.map _).map _
  have hPdeg : P.natDegree = Φ.totalDegree := by
    rw [(h_step_16576.map _).natDegree_map, h_step_16576.natDegree_map, h_step_24514,
      Polynomial.natDegree_C_mul (Polynomial.C_ne_zero.2 (inv_ne_zero hc0)), h_step_30704]
  have h_step_33559 : Polynomial.aeval y P = 0 := by
    have hg : (algebraMap ℂ⟮x⟯ L).comp ((φ.toRingEquiv.toRingHom).comp
        (algebraMap (Polynomial ℂ) (RatFunc ℂ))) =
        (Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] L).toRingHom := by
      refine RingHom.ext fun r => ?_
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, AlgEquiv.coe_ringEquiv, φ, RatFunc.algEquivOfTranscendental_algebraMap]
      simp
    rw [hP, Polynomial.map_map, Polynomial.aeval_def, Polynomial.eval₂_map, hg, h_step_24514,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, hΨ, poly_alg_hom_of_mvpoly_lem_5, h0, mul_zero]
  have aux_sym_2099 : P = minpoly ℂ⟮x⟯ y := minpoly.eq_of_irreducible_of_monic hPirr h_step_33559 h_step_45998
  have hint : IsIntegral ℂ⟮x⟯ y := ⟨P, h_step_45998, h_step_33559⟩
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
  rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hint, ← aux_sym_2099,
    hPdeg]

theorem valuation_mvpoly_iff_of_complex_lem (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : AuxNs445 n c f Φ L x y) :
    ∃ T : Finset (Valuation L Γ), (∀ v, v ∈ T ↔ valuationComplexDef v ∧ v (Polynomial.aeval x f) < 1) ∧
      (∀ v ∈ T, 1 ≤ aux_sym_9748 (v (Polynomial.aeval x f))) ∧
      ∑ v ∈ T, (aux_sym_9748 (v (Polynomial.aeval x f))).toNat = Φ.totalDegree * f.natDegree := by
  obtain ⟨hL, hx, hxy, h_step_6692, -⟩ := hP.field
  have hrank : finrank ℂ⟮x⟯ L = Φ.totalDegree :=
    mvpoly_finrank_eq_of_poly_lem Φ hP.aux_sym_4779.1 (hP.inf _ rfl).1 x y hx hxy h_step_6692
  set aux_sym_5426 := f.map (Int.castRingHom ℂ) with hfC
  have hfx : Polynomial.aeval x f = Polynomial.aeval x aux_sym_5426 := by
    rw [hfC, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
  have hsep : aux_sym_5426.Separable := by
    have h := hP.cover.1.1.map (f := algebraMap ℚ ℂ)
    rwa [Polynomial.map_map, show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ
      from RingHom.ext_int _ _] at h
  have aux_sym_706 : aux_sym_5426 ≠ 0 := fun h => Polynomial.not_separable_zero (h ▸ hsep)
  have hnd : aux_sym_5426.roots.Nodup := Polynomial.nodup_roots hsep
  set S := aux_sym_5426.roots.toFinset with hS
  have hcard : S.card = f.natDegree := by
    rw [hS, Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree, hfC,
      Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective]
  have aux_sym_8200 : aux_sym_5426 = Polynomial.C aux_sym_5426.leadingCoeff * ∏ a ∈ S, (Polynomial.X - Polynomial.C a) := by
    conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (p := aux_sym_5426) IsAlgClosed.card_roots_eq_natDegree]
    rw [Finset.prod_eq_multiset_prod, hS, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]
  have hfv : ∀ v : Valuation L Γ, aux_sym_9762 ℂ v →
      v (Polynomial.aeval x f) = ∏ a ∈ S, v (x - algebraMap ℂ L a) := by
    intro v aux_sym_6589
    rw [hfx, aux_sym_8200, map_mul, Polynomial.aeval_C, map_mul,
      alg_hom_complex_eq_of_valuation_lem_3 v aux_sym_6589 _ (Polynomial.leadingCoeff_ne_zero.2 aux_sym_706), one_mul, map_prod, map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  have hA : ∀ a : ℂ, ∃ T : Finset (Valuation L Γ),
      (∀ v, v ∈ T ↔ valuationComplexDef v ∧ v (x - algebraMap ℂ L a) < 1) ∧
      ∑ v ∈ T, (aux_sym_9748 (v (x - algebraMap ℂ L a))).toNat = finrank ℂ⟮x⟯ L :=
    fun a => (valuation_finrank_iff_lem hL x hx a).2
  choose aux_sym_1097 h_step_5398 using hA
  have aux_sym_3753 : ∀ a b : ℂ, a ≠ b → ∀ v : Valuation L Γ, aux_sym_9762 ℂ v →
      v (x - algebraMap ℂ L a) < 1 → v (x - algebraMap ℂ L b) = 1 := by
    intro a b hab v aux_sym_6589 h
    have hc := alg_hom_complex_eq_of_valuation_lem_3 v aux_sym_6589 (a - b) (sub_ne_zero.2 hab)
    have e : x - algebraMap ℂ L b = algebraMap ℂ L (a - b) + (x - algebraMap ℂ L a) := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hc]; exact h), hc]
  have h_step_38971 : ∀ a ∈ S, ∀ v ∈ aux_sym_1097 a, v (Polynomial.aeval x f) = v (x - algebraMap ℂ L a) := by
    intro a ha v aux_sym_6589
    obtain ⟨h_step_54789, hva⟩ := ((h_step_5398 a).1 v).1 aux_sym_6589
    rw [hfv v h_step_54789.1, ← Finset.mul_prod_erase S _ ha, Finset.prod_eq_one, mul_one]
    intro b hb
    exact aux_sym_3753 a b (Finset.ne_of_mem_erase hb).symm v h_step_54789.1 hva
  have hmem : ∀ v, v ∈ S.biUnion aux_sym_1097 ↔ valuationComplexDef v ∧ v (Polynomial.aeval x f) < 1 := by
    intro v
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, aux_sym_6589⟩
      refine ⟨(((h_step_5398 a).1 v).1 aux_sym_6589).1, ?_⟩
      rw [h_step_38971 a ha v aux_sym_6589]
      exact (((h_step_5398 a).1 v).1 aux_sym_6589).2
    · rintro ⟨h_step_54789, hlt⟩
      rw [hfv v h_step_54789.1] at hlt
      by_contra hno
      simp only [not_exists, not_and] at hno
      have h1 : 1 ≤ ∏ a ∈ S, v (x - algebraMap ℂ L a) := Finset.one_le_prod fun a ha =>
        not_lt.1 fun h => hno a ha (((h_step_5398 a).1 v).2 ⟨h_step_54789, h⟩)
      exact absurd hlt (not_lt.2 h1)
  have hdisj : (S : Set ℂ).PairwiseDisjoint aux_sym_1097 := by
    intro a _ b _ aux_sym_8036
    refine Finset.disjoint_left.2 fun v aux_sym_6589 hv' => ?_
    obtain ⟨h_step_54789, hva⟩ := ((h_step_5398 a).1 v).1 aux_sym_6589
    exact (((h_step_5398 b).1 v).1 hv').2.ne (aux_sym_3753 a b aux_sym_8036 v h_step_54789.1 hva)
  refine ⟨S.biUnion aux_sym_1097, hmem, fun v aux_sym_6589 => ?_, ?_⟩
  · obtain ⟨h_step_54789, hlt⟩ := (hmem v).1 aux_sym_6589
    have aux_sym_8036 : v (Polynomial.aeval x f) ≠ 0 := by
      rw [Ne, Valuation.zero_iff, hfx]
      exact fun h => hx ⟨aux_sym_5426, aux_sym_706, h⟩
    have := (aux_iff_lem_526 _ aux_sym_8036 (h_step_54789.1.1 _)).1 hlt
    omega
  · rw [Finset.sum_biUnion hdisj]
    have hq : ∀ a ∈ S, ∑ v ∈ aux_sym_1097 a, (aux_sym_9748 (v (Polynomial.aeval x f))).toNat =
        finrank ℂ⟮x⟯ L := by
      intro a ha
      rw [← (h_step_5398 a).2]
      exact Finset.sum_congr rfl fun v aux_sym_6589 => by rw [h_step_38971 a ha v aux_sym_6589]
    rw [Finset.sum_congr rfl hq, Finset.sum_const, smul_eq_mul, hcard, hrank, mul_comm]

def auxDef_2658 (n : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem aux_eq_lem_15314 (γ : Γ) (h0 : γ ≠ 0) (hl : aux_sym_6360 γ = 0) : γ = auxDef_2658 (aux_sym_9748 γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  unfold aux_sym_6360 at hl
  unfold aux_sym_9748 auxDef_2658
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg] at hl ⊢
  congr 1
  rw [← hl]
  rfl

theorem aux_iff_lem_1191 (a b : ℤ) : auxDef_2658 a ≤ auxDef_2658 b ↔ b ≤ a := by
  unfold auxDef_2658
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem aux_eq_lem_13138 (a b : ℤ) :
    auxDef_2658 a * auxDef_2658 b = auxDef_2658 (a + b) := by
  unfold auxDef_2658
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  apply ofLex.injective
  simp
  try ring

theorem aux_eq_lem_3763 : auxDef_2658 0 = 1 := by
  unfold auxDef_2658
  simp
  rfl

theorem aux_eq_lem_16391 (k : ℕ) : auxDef_2658 1 ^ k = auxDef_2658 k := by
  induction k with
  | zero => simp [aux_eq_lem_3763]
  | succ k ih => rw [pow_succ, ih, aux_eq_lem_13138]; push_cast; rfl

theorem eq_of_valuation_complex_lem_3 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (aux_sym_6589 : aux_sym_9762 ℂ v)
    (x : L) (hx : x ≠ 0) : v x = auxDef_2658 (aux_sym_9748 (v x)) :=
  aux_eq_lem_15314 _ ((Valuation.ne_zero_iff v).mpr hx) (aux_sym_6589.1 x)

theorem alg_hom_complex_eq_of_valuation_lem_7 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (aux_sym_6589 : aux_sym_9762 ℂ v)
    (c : ℂ) (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 := by
  rw [eq_of_valuation_complex_lem_3 v aux_sym_6589 _ ((map_ne_zero (algebraMap ℂ L)).mpr hc), aux_sym_6589.2 c, aux_eq_lem_3763]

theorem alg_hom_complex_le_of_valuation_lem_2 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (aux_sym_6589 : aux_sym_9762 ℂ v) (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [alg_hom_complex_eq_of_valuation_lem_7 v aux_sym_6589 c hc]

theorem ne_zero_of_valuation_complex_lem {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (aux_sym_6589 : aux_sym_9762 ℂ v)
    (π : L) (hπ : aux_sym_9748 (v π) = 1) : π ≠ 0 ∧ v π = auxDef_2658 1 := by
  have h0 : π ≠ 0 := by
    rintro rfl
    simp [aux_sym_9748] at hπ
  exact ⟨h0, by rw [eq_of_valuation_complex_lem_3 v aux_sym_6589 π h0, hπ]⟩

theorem le_of_valuation_complex_lem_10 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (aux_sym_6589 : aux_sym_9762 ℂ v)
    (π : L) (hπ : aux_sym_9748 (v π) = 1) (x : L) (hx : v x < 1) : v x ≤ v π := by
  by_cases h0 : x = 0
  · simp [h0]
  obtain ⟨n, hn⟩ : ∃ n, v x = auxDef_2658 n := ⟨_, eq_of_valuation_complex_lem_3 v aux_sym_6589 x h0⟩
  rw [(ne_zero_of_valuation_complex_lem v aux_sym_6589 π hπ).2, hn, aux_iff_lem_1191]
  rw [hn, ← aux_eq_lem_3763] at hx
  have : ¬ n ≤ 0 := fun h => (not_le.mpr hx) ((aux_iff_lem_1191 _ _).mpr h)
  omega

theorem le_of_valuation_complex_lem_3 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (aux_sym_6589 : aux_sym_9762 ℂ v)
    (π : L) (hπ : aux_sym_9748 (v π) = 1) (x : L) (hx : x ≠ 0) : ∃ c : ℕ, v π ^ c ≤ v x := by
  obtain ⟨n, hn⟩ : ∃ n, v x = auxDef_2658 n := ⟨_, eq_of_valuation_complex_lem_3 v aux_sym_6589 x hx⟩
  refine ⟨n.toNat, ?_⟩
  rw [(ne_zero_of_valuation_complex_lem v aux_sym_6589 π hπ).2, aux_eq_lem_16391, hn, aux_iff_lem_1191]
  omega

theorem le_of_valuation_complex_lem_6 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (aux_sym_6589 : aux_sym_9762 ℂ v) (π : L) (hπ : aux_sym_9748 (v π) = 1) (a b : ℕ) (hab : a ≤ b) :
    v π ^ b ≤ v π ^ a := by
  rw [(ne_zero_of_valuation_complex_lem v aux_sym_6589 π hπ).2, aux_eq_lem_16391, aux_eq_lem_16391, aux_iff_lem_1191]
  exact_mod_cast hab

theorem lt_of_valuation_complex_lem {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (aux_sym_6589 : aux_sym_9762 ℂ v) (π : L) (hπ : aux_sym_9748 (v π) = 1) : v π < 1 := by
  rw [(ne_zero_of_valuation_complex_lem v aux_sym_6589 π hπ).2, ← aux_eq_lem_3763]
  refine lt_of_le_of_ne ((aux_iff_lem_1191 _ _).mpr (by norm_num)) (fun e => ?_)
  have := (aux_iff_lem_1191 0 1).mp e.ge
  omega

def valuationSubalgebraComplexDef_2 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (aux_sym_6589 : aux_sym_9762 ℂ v) :
    Subalgebra ℂ L where
  carrier := {x | v x ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    exact mul_le_one' ha hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (v.map_add a b).trans (max_le ha hb)
  zero_mem' := by simp
  algebraMap_mem' c := alg_hom_complex_le_of_valuation_lem_2 v aux_sym_6589 c

theorem poly_aeval_le_of_valuation_lem_14 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (aux_sym_6589 : aux_sym_9762 ℂ v) (x : L) (hx : v x ≤ 1) (g : Polynomial ℂ) :
    v (Polynomial.aeval x g) ≤ 1 := by
  have h := (Polynomial.aeval (⟨x, hx⟩ : valuationSubalgebraComplexDef_2 v aux_sym_6589) g).2
  have e : ((Polynomial.aeval (⟨x, hx⟩ : valuationSubalgebraComplexDef_2 v aux_sym_6589) g : valuationSubalgebraComplexDef_2 v aux_sym_6589) : L) =
      Polynomial.aeval x g :=
    (Polynomial.aeval_algHom_apply (valuationSubalgebraComplexDef_2 v aux_sym_6589).val _ g).symm
  rw [← e]
  exact h

def polyRingHomComplexDef_3 {A : Type} [CommRing A] [Algebra ℂ A] (p0 y : A) :
    Polynomial (Polynomial ℂ) →+* A :=
  Polynomial.eval₂RingHom (Polynomial.aeval p0).toRingHom y

theorem poly_aeval_eq_of_complex_lem_3 {A : Type} [CommRing A] [Algebra ℂ A] (p0 y : A) (g : Polynomial ℂ) :
    polyRingHomComplexDef_3 p0 y (Polynomial.C g) = Polynomial.aeval p0 g := by
  simp [polyRingHomComplexDef_3]

theorem eq_of_poly_alg_hom_lem_3 {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) (p0 y : A) (P : Polynomial (Polynomial ℂ)) :
    φ (polyRingHomComplexDef_3 p0 y P) = polyRingHomComplexDef_3 (φ p0) (φ y) P := by
  show φ.toRingHom (Polynomial.eval₂ (Polynomial.aeval p0).toRingHom y P) =
    Polynomial.eval₂ (Polynomial.aeval (φ p0)).toRingHom (φ y) P
  rw [Polynomial.hom_eval₂]
  congr 1
  apply Polynomial.ringHom_ext
  · intro q
    simp
  · simp

theorem le_of_valuation_poly_lem_2 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (aux_sym_6589 : aux_sym_9762 ℂ v) (x y : L) (hx : v x ≤ 1) (hy : v y ≤ 1) (P : Polynomial (Polynomial ℂ)) :
    v (polyRingHomComplexDef_3 x y P) ≤ 1 := by
  have h := (polyRingHomComplexDef_3 (⟨x, hx⟩ : valuationSubalgebraComplexDef_2 v aux_sym_6589) ⟨y, hy⟩ P).2
  have e := eq_of_poly_alg_hom_lem_3 (valuationSubalgebraComplexDef_2 v aux_sym_6589).val ⟨x, hx⟩ ⟨y, hy⟩ P
  have e2 : polyRingHomComplexDef_3 x y P =
      ((polyRingHomComplexDef_3 (⟨x, hx⟩ : valuationSubalgebraComplexDef_2 v aux_sym_6589) ⟨y, hy⟩ P : valuationSubalgebraComplexDef_2 v aux_sym_6589) : L) :=
    e.symm
  rw [e2]
  exact h

theorem le_of_valuation_poly_lem_14 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (aux_sym_6589 : aux_sym_9762 ℂ v) (p0 x y : L) (hp : v p0 ≤ 1) (hx : v x ≤ 1) (hy : v y ≤ 1)
    (P : Polynomial (Polynomial ℂ)) :
    v (polyRingHomComplexDef_3 p0 x P - polyRingHomComplexDef_3 p0 y P) ≤ v (x - y) := by
  set O := valuationSubalgebraComplexDef_2 v aux_sym_6589
  let f : Polynomial ℂ →+* O := (Polynomial.aeval (⟨p0, hp⟩ : O)).toRingHom
  obtain ⟨k, hk⟩ := Polynomial.sub_dvd_eval_sub (⟨x, hx⟩ : O) ⟨y, hy⟩ (P.map f)
  have e : ∀ z : O, polyRingHomComplexDef_3 p0 (z : L) P = (((P.map f).eval z : O) : L) := by
    intro z
    have := eq_of_poly_alg_hom_lem_3 O.val ⟨p0, hp⟩ z P
    rw [← Polynomial.eval₂_eq_eval_map]
    exact this.symm
  have e1 := e ⟨x, hx⟩
  have e2 := e ⟨y, hy⟩
  simp only at e1 e2
  rw [e1, e2, ← Subalgebra.coe_sub, hk, Subalgebra.coe_mul, map_mul]
  exact mul_le_of_le_one_right' k.2

theorem poly_complex_le_of_valuation_lem {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (aux_sym_6589 : aux_sym_9762 ℂ v) (π : L) (hπ : aux_sym_9748 (v π) = 1)
    (hres : ∀ w, v w ≤ 1 → ∃ c : ℂ, v (w - algebraMap ℂ L c) < 1) (N : ℕ) :
    ∀ w, v w ≤ 1 → ∃ U : Polynomial ℂ, v (w - Polynomial.aeval π U) ≤ v π ^ N := by
  obtain ⟨aux_sym_5293, -⟩ := ne_zero_of_valuation_complex_lem v aux_sym_6589 π hπ
  have hpos : 0 < v π := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr aux_sym_5293)
  induction N with
  | zero =>
    intro w hw
    exact ⟨0, by simpa using hw⟩
  | succ N ih =>
    intro w hw
    obtain ⟨g, hg⟩ := hres w hw
    have hle := le_of_valuation_complex_lem_10 v aux_sym_6589 π hπ _ hg
    have h_step_47400 : π * ((w - algebraMap ℂ L g) / π) = w - algebraMap ℂ L g := by
      field_simp
    have hw' : v ((w - algebraMap ℂ L g) / π) ≤ 1 := by
      rw [← mul_le_mul_iff_right₀ hpos, ← map_mul, h_step_47400, mul_one]
      exact hle
    obtain ⟨U, hU⟩ := ih _ hw'
    refine ⟨Polynomial.C g + Polynomial.X * U, ?_⟩
    have e : w - Polynomial.aeval π (Polynomial.C g + Polynomial.X * U) =
        π * ((w - algebraMap ℂ L g) / π - Polynomial.aeval π U) := by
      rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_sub, h_step_47400]
      ring
    rw [e, map_mul, pow_succ']
    exact mul_le_mul' le_rfl hU

theorem poly_complex_le_of_valuation_lem_2 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (aux_sym_6589 : aux_sym_9762 ℂ v) (π : L) (hπ : aux_sym_9748 (v π) = 1) :
    ∀ N : ℕ, ∀ G : Polynomial ℂ, v (Polynomial.aeval π G) ≤ v π ^ (N + 1) →
      v (Polynomial.aeval π (Polynomial.derivative G)) ≤ v π ^ N := by
  obtain ⟨aux_sym_5293, -⟩ := ne_zero_of_valuation_complex_lem v aux_sym_6589 π hπ
  have hpos : 0 < v π := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr aux_sym_5293)
  have hϖ := lt_of_valuation_complex_lem v aux_sym_6589 π hπ
  have hint : ∀ G : Polynomial ℂ, v (Polynomial.aeval π G) ≤ 1 :=
    fun G => poly_aeval_le_of_valuation_lem_14 v aux_sym_6589 π (le_of_lt hϖ) G
  intro N
  induction N with
  | zero =>
    intro G _
    simpa using hint _
  | succ n ih =>
    intro G hG
    have h_step_31253 := Polynomial.X_mul_divX_add G
    have aux_sym_398 : Polynomial.aeval π G =
        π * Polynomial.aeval π G.divX + algebraMap ℂ L (G.coeff 0) := by
      conv_lhs => rw [← h_step_31253]
      rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    have aux_sym_2511 : Polynomial.derivative G =
        G.divX + Polynomial.X * Polynomial.derivative G.divX := by
      conv_lhs => rw [← h_step_31253]
      simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X,
        Polynomial.derivative_C, one_mul, add_zero]
    have h_step_24119 : v π ^ (n + 1 + 1) ≤ v π := by
      simpa using le_of_valuation_complex_lem_6 v aux_sym_6589 π hπ 1 (n + 1 + 1) (by omega)
    have h0 : G.coeff 0 = 0 := by
      by_contra hc
      have e : algebraMap ℂ L (G.coeff 0) =
          Polynomial.aeval π G - π * Polynomial.aeval π G.divX := by
        rw [aux_sym_398]
        ring
      have h1 : v (algebraMap ℂ L (G.coeff 0)) < 1 := by
        rw [e]
        refine lt_of_le_of_lt (v.map_sub _ _) (max_lt (lt_of_le_of_lt (hG.trans h_step_24119) hϖ) ?_)
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hint _)) hϖ
      rw [alg_hom_complex_eq_of_valuation_lem_7 v aux_sym_6589 _ hc] at h1
      exact lt_irrefl _ h1
    have h1 : v (Polynomial.aeval π G.divX) ≤ v π ^ (n + 1) := by
      rw [← mul_le_mul_iff_right₀ hpos, ← map_mul, ← pow_succ']
      have e : π * Polynomial.aeval π G.divX = Polynomial.aeval π G := by
        rw [aux_sym_398, h0, map_zero, add_zero]
      rw [e]
      exact hG
    have h2 := ih G.divX h1
    rw [aux_sym_2511, map_add, map_mul, Polynomial.aeval_X]
    refine (v.map_add _ _).trans (max_le h1 ?_)
    rw [map_mul, pow_succ']
    exact mul_le_mul' le_rfl h2

theorem derivation_poly_eq_lem_2 (P : Polynomial (Polynomial ℂ)) :
    ∃ P' : Polynomial (Polynomial ℂ), ∀ (A : Type) [CommRing A] [Algebra ℂ A]
      (δ : Derivation ℂ A A) (p0 y : A),
      δ (polyRingHomComplexDef_3 p0 y P) = polyRingHomComplexDef_3 p0 y P' * δ p0 +
        polyRingHomComplexDef_3 p0 y (Polynomial.derivative P) * δ y := by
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
    simp only [polyRingHomComplexDef_3, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Polynomial.derivative_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

theorem poly_alg_hom_ne_zero_lem_11 {L : Type} [Field L] [Algebra ℂ L] (π : L)
    (p : Polynomial ℂ⟮π⟯) : ∃ (P : Polynomial (Polynomial ℂ)) (s : Polynomial ℂ),
      Polynomial.aeval π s ≠ 0 ∧ P.map (Polynomial.aeval π).toRingHom =
        Polynomial.C (Polynomial.aeval π s) * p.map (algebraMap ℂ⟮π⟯ L) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨aux_sym_918, s1, hs1, e1⟩ := hp
    obtain ⟨aux_sym_3199, s2, aux_sym_4074, e2⟩ := hq
    refine ⟨Polynomial.C s2 * aux_sym_918 + Polynomial.C s1 * aux_sym_3199, s1 * s2, by simp [hs1, aux_sym_4074], ?_⟩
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

theorem poly_complex_ne_zero_lem_4 {L : Type} [Field L] [Algebra ℂ L] (π : L) (hπ : Transcendental ℂ π)
    (hfin : FiniteDimensional ℂ⟮π⟯ L) (u : L) :
    ∃ P : Polynomial (Polynomial ℂ), polyRingHomComplexDef_3 π u P = 0 ∧
      polyRingHomComplexDef_3 π u (Polynomial.derivative P) ≠ 0 := by
  have hex : ∃ n, ∃ P : Polynomial (Polynomial ℂ),
      P ≠ 0 ∧ polyRingHomComplexDef_3 π u P = 0 ∧ P.natDegree = n := by
    obtain ⟨p, hp0, hpu⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℂ⟮π⟯) u
    obtain ⟨P, s, hs, hP⟩ := poly_alg_hom_ne_zero_lem_11 π p
    refine ⟨P.natDegree, P, ?_, ?_, rfl⟩
    · rintro rfl
      rw [Polynomial.map_zero] at hP
      rcases mul_eq_zero.mp hP.symm with h | h
      · exact hs (Polynomial.C_eq_zero.mp h)
      · exact hp0 (Polynomial.map_injective _ (algebraMap ℂ⟮π⟯ L).injective (by simpa using h))
    · have e : polyRingHomComplexDef_3 π u P = (P.map (Polynomial.aeval π).toRingHom).eval u := by
        simp only [polyRingHomComplexDef_3, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_eval_map]
      rw [e, hP, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_algebraMap, hpu,
        mul_zero]
  classical
  obtain ⟨P, hP0, h_step_32599, h_step_43576⟩ := Nat.find_spec hex
  refine ⟨P, h_step_32599, fun hd => ?_⟩
  have aux_sym_1930 : P.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, poly_aeval_eq_of_complex_lem_3] at h_step_32599
    apply hπ
    refine ⟨P.coeff 0, ?_, h_step_32599⟩
    intro hc
    apply hP0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
  have aux_sym_6653 : Polynomial.derivative P ≠ 0 :=
    fun h => aux_sym_1930 (Polynomial.derivative_eq_zero.mp h)
  have hlt : (Polynomial.derivative P).natDegree < Nat.find hex := by
    rw [← h_step_43576]
    exact Polynomial.natDegree_derivative_lt aux_sym_1930
  exact Nat.find_min hex hlt ⟨_, aux_sym_6653, hd, rfl⟩

theorem le_of_valuation_derivation_lem_371 {L : Type} [Field L] [Algebra ℂ L] (hL : AuxNs699 ℂ L) (v : Valuation L Γ)
    (aux_sym_6589 : valuationComplexDef v) (π : L) (hπ : aux_sym_9748 (v π) = 1) (D : Derivation ℂ L L) (u : L) (hu : v u ≤ 1) :
    v (D u) ≤ v (D π) := by
  have aux_sym_7039 : aux_sym_9762 ℂ v := aux_sym_6589.1
  have hϖ := lt_of_valuation_complex_lem v aux_sym_7039 π hπ
  have h_step_13317 : v π ≤ 1 := le_of_lt hϖ
  have h_step_35391 : Transcendental ℂ π := by
    intro halg
    obtain ⟨c, hc⟩ := hL.2 π halg
    have := aux_sym_7039.2 c
    rw [hc, hπ] at this
    exact one_ne_zero this
  have hfin : FiniteDimensional ℂ⟮π⟯ L := (valuation_finrank_iff_lem hL π h_step_35391 0).1
  have hres : ∀ w, v w ≤ 1 → ∃ c : ℂ, v (w - algebraMap ℂ L c) < 1 := fun w hw =>
    alg_hom_lt_of_valuation_lem_19 v (fun c hc => alg_hom_complex_eq_of_valuation_lem_7 v aux_sym_7039 c hc) h_step_35391 hϖ hw
  obtain ⟨P, hP0, h_step_28935⟩ := poly_complex_ne_zero_lem_4 π h_step_35391 hfin u
  obtain ⟨c, hc⟩ := le_of_valuation_complex_lem_3 v aux_sym_7039 π hπ _ h_step_28935
  obtain ⟨U, hU⟩ := poly_complex_le_of_valuation_lem v aux_sym_7039 π hπ hres (c + 1) u hu
  obtain ⟨P', hP'⟩ := derivation_poly_eq_lem_2 P
  have hLc := hP' L D π u
  rw [hP0, map_zero] at hLc
  have hBc := hP' (Polynomial ℂ) Polynomial.derivative' Polynomial.X U
  simp only [Polynomial.derivative'_apply, Polynomial.derivative_X, mul_one] at hBc
  have h_step_27866 : v (Polynomial.aeval π U) ≤ 1 := poly_aeval_le_of_valuation_lem_14 v aux_sym_7039 π h_step_13317 U
  have h_step_33005 : ∀ R, Polynomial.aeval π (polyRingHomComplexDef_3 Polynomial.X U R) =
      polyRingHomComplexDef_3 π (Polynomial.aeval π U) R := by
    intro R
    have := eq_of_poly_alg_hom_lem_3 (Polynomial.aeval π : Polynomial ℂ →ₐ[ℂ] L) Polynomial.X U R
    rwa [Polynomial.aeval_X] at this
  have hQ : v (Polynomial.aeval π (polyRingHomComplexDef_3 Polynomial.X U P)) ≤ v π ^ (c + 1) := by
    rw [h_step_33005, ← sub_zero (polyRingHomComplexDef_3 π (Polynomial.aeval π U) P), ← hP0]
    refine (le_of_valuation_poly_lem_14 v aux_sym_7039 π _ u h_step_13317 h_step_27866 hu P).trans ?_
    rw [Valuation.map_sub_swap]
    exact hU
  have h_step_2756 := poly_complex_le_of_valuation_lem_2 v aux_sym_7039 π hπ c _ hQ
  rw [hBc, map_add, map_mul, h_step_33005, h_step_33005] at h_step_2756
  have hs : v (Polynomial.aeval π (Polynomial.derivative U)) ≤ 1 :=
    poly_aeval_le_of_valuation_lem_14 v aux_sym_7039 π h_step_13317 _
  have ha := le_of_valuation_poly_lem_14 v aux_sym_7039 π u _ h_step_13317 hu h_step_27866 P'
  have hb := le_of_valuation_poly_lem_14 v aux_sym_7039 π u _ h_step_13317 hu h_step_27866 (Polynomial.derivative P)
  have aux_sym_5406 : v π ^ (c + 1) ≤ v π ^ c := le_of_valuation_complex_lem_6 v aux_sym_7039 π hπ _ _ (by omega)
  set s := Polynomial.aeval π (Polynomial.derivative U)
  set a := polyRingHomComplexDef_3 π u P'
  set b := polyRingHomComplexDef_3 π u (Polynomial.derivative P)
  set a' := polyRingHomComplexDef_3 π (Polynomial.aeval π U) P'
  set b' := polyRingHomComplexDef_3 π (Polynomial.aeval π U) (Polynomial.derivative P)
  have hr : v (a + b * s) ≤ v π ^ c := by
    have e : a + b * s = (a - a') + (b - b') * s + (a' + b' * s) := by ring
    rw [e]
    refine (v.map_add _ _).trans (max_le ((v.map_add _ _).trans (max_le ?_ ?_)) h_step_2756)
    · exact (ha.trans hU).trans aux_sym_5406
    · rw [map_mul]
      exact (mul_le_of_le_one_right' hs).trans ((hb.trans hU).trans aux_sym_5406)
  have aux_sym_989 : b ≠ 0 := h_step_28935
  have e1 : b * ((a + b * s) / b) = a + b * s := by field_simp
  have h_step_2030 : D u = (s - (a + b * s) / b) * D π := by
    apply mul_left_cancel₀ aux_sym_989
    linear_combination (-1 : L) * hLc + D π * e1
  rw [h_step_2030, map_mul]
  refine mul_le_of_le_one_left' ?_
  refine (v.map_sub _ _).trans (max_le hs ?_)
  have hvb : 0 < v b := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr aux_sym_989)
  rw [← mul_le_mul_iff_right₀ hvb, ← map_mul, e1, mul_one]
  exact hr.trans hc

theorem aux_eq_lem_14572 (γ : Γ) (h0 : γ ≠ 0) (hl : aux_sym_6360 γ = 0) (ho : aux_sym_9748 γ = 0) : γ = 1 := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl' : (ofLex (Multiplicative.toAdd g)).1 = 0 := by simpa [aux_sym_6360] using hl
  have ho' : (ofLex (Multiplicative.toAdd g)).2 = 0 := by simpa [aux_sym_9748] using ho
  have hg : g = 1 := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext
    · simpa using hl'
    · simpa using ho'
  rw [hg]
  rfl

theorem alg_hom_complex_le_of_valuation_lem_3 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (aux_sym_6589 : valuationComplexDef v)
    (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · have h0 : v (algebraMap ℂ L c) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact (map_ne_zero _).mpr hc
    rw [aux_eq_lem_14572 _ h0 (aux_sym_6589.1.1 _) (aux_sym_6589.1.2 c)]

theorem derivation_eq_lem_13 (K : Type) [Field K] :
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

theorem derivation_complex_eq_lem {L : Type} [Field L] [Algebra ℂ L] (x : L) (hx : Transcendental ℂ x)
    [FiniteDimensional ℂ⟮x⟯ L] : ∃ E : Derivation ℂ L L, E x = 1 := by
  obtain ⟨d, hd⟩ := derivation_eq_lem_13 ℂ
  let e := RatFunc.algEquivOfTranscendental x hx
  let d' : Derivation ℂ ℂ⟮x⟯ ℂ⟮x⟯ := Derivation.mk'
    ((e.toLinearEquiv.toLinearMap.comp d.toLinearMap).comp e.symm.toLinearEquiv.toLinearMap)
    (fun a b => by simp [Derivation.leibniz, smul_eq_mul])
  have h_step_18175 : ∀ c : ℂ, d' (algebraMap ℂ ℂ⟮x⟯ c) = 0 := fun c => d'.map_algebraMap c
  have h_step_5052 : d' (IntermediateField.AdjoinSimple.gen ℂ x) = 1 := by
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
    rw [IsScalarTower.algebraMap_apply ℂ ℂ⟮x⟯ L, hE, h_step_18175, map_zero]
  refine ⟨Derivation.mk'
    { toFun := (Differential.deriv : Derivation ℤ L L)
      map_add' := fun a b => map_add _ a b
      map_smul' := fun c u => by
        rw [Algebra.smul_def, Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul,
          RingHom.id_apply, Algebra.smul_def] }
    (fun a b => Derivation.leibniz _ a b), ?_⟩
  change (Differential.deriv : Derivation ℤ L L) x = 1
  rw [← IntermediateField.AdjoinSimple.algebraMap_gen ℂ x, hE, h_step_5052, map_one]

theorem complex_eq_zero_of_derivation_lem {L : Type} [Field L] [Algebra ℂ L] (x : L) (F : Derivation ℂ L L)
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

theorem eq_zero_of_derivation_complex_lem {L : Type} [Field L] [Algebra ℂ L] (x : L) [FiniteDimensional ℂ⟮x⟯ L]
    (F : Derivation ℂ L L) (hF : F x = 0) (u : L) : F u = 0 := by
  have hk := complex_eq_zero_of_derivation_lem x F hF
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

theorem valuation_derivation_le_lem {L : Type} [Field L] [Algebra ℂ L] (hL : AuxNs699 ℂ L) (x : L)
    (hx : Transcendental ℂ x) :
    (∃ E : Derivation ℂ L L, E x = 1) ∧ ∀ E : Derivation ℂ L L, E x = 1 →
      (∀ ω : Ω[L⁄ℂ], ω = E.liftKaehlerDifferential ω • KaehlerDifferential.D ℂ L x) ∧
      ∀ ω ∈ aux_decl_512 ℂ L, ∀ v : Valuation L Γ, valuationComplexDef v → ∀ π : L, aux_sym_9748 (v π) = 1 →
        v (E.liftKaehlerDifferential ω) ≤ v (E π) := by
  have hfin : FiniteDimensional ℂ⟮x⟯ L := (valuation_finrank_iff_lem hL x hx 0).1
  refine ⟨derivation_complex_eq_lem x hx, fun E hE => ?_⟩
  have h_step_32482 : ∀ u : L, KaehlerDifferential.D ℂ L u = E u • KaehlerDifferential.D ℂ L x := by
    intro u
    let G : Derivation ℂ L Ω[L⁄ℂ] := KaehlerDifferential.D ℂ L -
      (LinearMap.toSpanSingleton L Ω[L⁄ℂ] (KaehlerDifferential.D ℂ L x)).compDer E
    have hG : ∀ φ : Module.Dual L Ω[L⁄ℂ], φ (G u) = 0 := by
      intro φ
      have := eq_zero_of_derivation_complex_lem x (φ.compDer G) (by simp [G, hE]) u
      simpa using this
    have := (Module.forall_dual_apply_eq_zero_iff L (G u)).mp hG
    simpa [G, sub_eq_zero] using this
  have aux_sym_8526 : (LinearMap.id : Ω[L⁄ℂ] →ₗ[L] Ω[L⁄ℂ]) =
      (LinearMap.toSpanSingleton L Ω[L⁄ℂ] (KaehlerDifferential.D ℂ L x)) ∘ₗ
        E.liftKaehlerDifferential := by
    apply Derivation.liftKaehlerDifferential_unique
    ext u
    simp [h_step_32482 u, hE]
  refine ⟨fun ω => ?_, ?_⟩
  · have := congrArg (fun f => f ω) aux_sym_8526
    simpa using this
  intro ω hω v aux_sym_6589 π hπ
  have hO : ∀ c : ℂ, algebraMap ℂ L c ∈ v.valuationSubring := fun c =>
    (Valuation.mem_valuationSubring_iff _ _).mpr (alg_hom_complex_le_of_valuation_lem_3 v aux_sym_6589 c)
  have h1 := (Submodule.mem_iInf _).mp hω v.valuationSubring
  have h2 := (Submodule.mem_iInf _).mp h1 hO
  clear h1 hω
  induction h2 using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hs
    rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, map_mul]
    have hc' : v c ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp hc
    have hu' : v u ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp hu
    exact (mul_le_of_le_one_left' hc').trans (le_of_valuation_derivation_lem_371 hL v aux_sym_6589 π hπ E u hu')
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add]
    exact (v.map_add _ _).trans (max_le ha hb)
  | smul a b _ hb =>
    rw [LinearMap.map_smul_of_tower, Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (alg_hom_complex_le_of_valuation_lem_3 v aux_sym_6589 a)).trans hb

theorem aux_eq_lem_11521 {γ : Γ} (h0 : γ ≠ 0) (hl : aux_sym_6360 γ = 0) (ho : aux_sym_9748 γ = 0) : γ = 1 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
  have h1 : ofLex (Multiplicative.toAdd a) = ((0 : ℝ), (0 : ℤ)) := Prod.ext hl (by omega)
  have h3 : a = 1 := by
    change Multiplicative.ofAdd (toLex (ofLex (Multiplicative.toAdd a))) = 1
    rw [h1]
    rfl
  rw [h3]
  rfl

theorem aux_lt_lem_648 {γ : Γ} (hl : aux_sym_6360 γ = 0) (ho : aux_sym_9748 γ = 1) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  change toLex (ofLex (Multiplicative.toAdd a)) < toLex ((0 : ℝ), (0 : ℤ))
  rw [Prod.Lex.toLex_lt_toLex]
  right
  exact ⟨hl, by omega⟩

theorem alg_hom_complex_eq_of_valuation_lem_2 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : valuationComplexDef v)
    (c : ℂ) (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 := by
  refine aux_eq_lem_11521 ?_ (aux_sym_6589.1.1 _) (aux_sym_6589.1.2 c)
  rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap ℂ L).injective]
  exact hc

theorem alg_hom_complex_le_of_valuation_lem_6 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (aux_sym_6589 : valuationComplexDef v) (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (alg_hom_complex_eq_of_valuation_lem_2 aux_sym_6589 c hc).le

theorem alg_hom_complex_lt_of_valuation_lem_4 {L : Type} [Field L] [Algebra ℂ L] (hL : AuxNs699 ℂ L)
    {v : Valuation L Γ} (aux_sym_6589 : valuationComplexDef v) (z : L) (hz : v z ≤ 1) :
    ∃ c : ℂ, v (z - algebraMap ℂ L c) < 1 := by
  obtain ⟨π, hπ⟩ := aux_sym_6589.2
  have h_step_13317 : v π < 1 := aux_lt_lem_648 (aux_sym_6589.1.1 π) hπ
  have aux_sym_6778 : Transcendental ℂ π := by
    intro ha
    obtain ⟨c, hc⟩ := hL.2 π ha
    have h0 := aux_sym_6589.1.2 c
    rw [hc, hπ] at h0
    exact one_ne_zero h0
  have := (valuation_finrank_iff_lem hL π aux_sym_6778 0).1
  exact alg_hom_lt_of_valuation_lem_19 v (fun c hc => alg_hom_complex_eq_of_valuation_lem_2 aux_sym_6589 c hc) aux_sym_6778 h_step_13317 hz

theorem mvpoly_complex_iff_of_valuation_lem {L : Type} [Field L] [Algebra ℂ L] (hL : AuxNs699 ℂ L) (v : Valuation L Γ)
    (aux_sym_6589 : valuationComplexDef v) (x y : L) (hx : v x ≤ 1) (hy : v y ≤ 1) :
    ∃ x0 aux_sym_3129 : ℂ, ∀ P : MvPolynomial (Fin 2) ℂ,
      v (MvPolynomial.aeval ![x, y] P) < 1 ↔ MvPolynomial.eval ![x0, aux_sym_3129] P = 0 := by
  obtain ⟨x0, hx0⟩ := alg_hom_complex_lt_of_valuation_lem_4 hL aux_sym_6589 x hx
  obtain ⟨aux_sym_3129, hy0⟩ := alg_hom_complex_lt_of_valuation_lem_4 hL aux_sym_6589 y hy
  have hz : ∀ i : Fin 2, v (![x, y] i) ≤ 1 := fun i => by
    fin_cases i
    · simpa using hx
    · simpa using hy
  have h_step_45611 : ∀ i : Fin 2, v (![x, y] i - algebraMap ℂ L (![x0, aux_sym_3129] i)) < 1 := fun i => by
    fin_cases i
    · simpa using hx0
    · simpa using hy0
  have key : ∀ P : MvPolynomial (Fin 2) ℂ,
      v (MvPolynomial.aeval ![x, y] P - algebraMap ℂ L (MvPolynomial.eval ![x0, aux_sym_3129] P)) < 1 := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      have e : MvPolynomial.aeval ![x, y] (p + q) -
          algebraMap ℂ L (MvPolynomial.eval ![x0, aux_sym_3129] (p + q))
          = (MvPolynomial.aeval ![x, y] p - algebraMap ℂ L (MvPolynomial.eval ![x0, aux_sym_3129] p)) +
            (MvPolynomial.aeval ![x, y] q - algebraMap ℂ L (MvPolynomial.eval ![x0, aux_sym_3129] q)) := by
        simp only [map_add]; ring
      rw [e]
      exact lt_of_le_of_lt (v.map_add _ _) (max_lt hp hq)
    | mul_X p i hp =>
      have e : MvPolynomial.aeval ![x, y] (p * MvPolynomial.X i) -
          algebraMap ℂ L (MvPolynomial.eval ![x0, aux_sym_3129] (p * MvPolynomial.X i))
          = (MvPolynomial.aeval ![x, y] p - algebraMap ℂ L (MvPolynomial.eval ![x0, aux_sym_3129] p)) *
              ![x, y] i +
            algebraMap ℂ L (MvPolynomial.eval ![x0, aux_sym_3129] p) *
              (![x, y] i - algebraMap ℂ L (![x0, aux_sym_3129] i)) := by
        simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X]; ring
      rw [e]
      refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc _ ≤ v (MvPolynomial.aeval ![x, y] p -
              algebraMap ℂ L (MvPolynomial.eval ![x0, aux_sym_3129] p)) * 1 :=
              mul_le_mul' le_rfl (hz i)
          _ < 1 := by rwa [mul_one]
      · rw [map_mul]
        calc _ ≤ 1 * v (![x, y] i - algebraMap ℂ L (![x0, aux_sym_3129] i)) :=
              mul_le_mul' (alg_hom_complex_le_of_valuation_lem_6 aux_sym_6589 _) le_rfl
          _ < 1 := by rw [one_mul]; exact h_step_45611 i
  refine ⟨x0, aux_sym_3129, fun P => ?_⟩
  have hk := key P
  constructor
  · intro h
    by_contra aux_sym_8036
    have e1 := alg_hom_complex_eq_of_valuation_lem_2 aux_sym_6589 _ aux_sym_8036
    have e2 : algebraMap ℂ L (MvPolynomial.eval ![x0, aux_sym_3129] P) = MvPolynomial.aeval ![x, y] P -
        (MvPolynomial.aeval ![x, y] P - algebraMap ℂ L (MvPolynomial.eval ![x0, aux_sym_3129] P)) := by ring
    have := lt_of_le_of_lt (v.map_sub _ _) (max_lt h hk)
    rw [← e2, e1] at this
    exact lt_irrefl _ this
  · intro h
    rw [h, map_zero, sub_zero] at hk
    exact hk

def auxDef_8253 (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem aux_eq_lem_9083 (k : ℤ) : aux_sym_9748 (auxDef_8253 k) = k := by
  unfold aux_sym_9748 auxDef_8253
  simp

theorem aux_iff_lem_1397 (k l : ℤ) : auxDef_8253 k < auxDef_8253 l ↔ l < k := by
  unfold auxDef_8253
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  simp

theorem aux_eq_lem_14922 (k l : ℤ) :
    auxDef_8253 (k + l) = auxDef_8253 k * auxDef_8253 l := by
  unfold auxDef_8253
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  rw [neg_add]
  rw [← toLex_add, Prod.mk_add_mk, add_zero]

theorem aux_sym_3968 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {a : L} (ha : a ≠ 0) : v a = auxDef_8253 (aux_sym_9748 (v a)) := by
  have h0 : v a ≠ 0 := (Valuation.ne_zero_iff v).mpr ha
  obtain ⟨z, hz⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hlg := aux_sym_6589.1 a
  rw [← hz] at hlg ⊢
  unfold aux_sym_6360 at hlg
  unfold aux_sym_9748 auxDef_8253
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hlg ⊢
  rw [neg_neg, ← hlg]
  rfl

theorem eq_of_valuation_complex_lem {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_9748 (v (a * b)) = aux_sym_9748 (v a) + aux_sym_9748 (v b) := by
  rw [map_mul, aux_sym_3968 aux_sym_6589 ha, aux_sym_3968 aux_sym_6589 hb, ← aux_eq_lem_14922]
  simp only [aux_eq_lem_9083]

theorem iff_of_valuation_complex_lem_3 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : v a < v b ↔ aux_sym_9748 (v b) < aux_sym_9748 (v a) := by
  rw [aux_sym_3968 aux_sym_6589 ha, aux_sym_3968 aux_sym_6589 hb, aux_iff_lem_1397, aux_eq_lem_9083,
    aux_eq_lem_9083]

theorem iff_of_valuation_complex_lem_6 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : v a ≤ v b ↔ aux_sym_9748 (v b) ≤ aux_sym_9748 (v a) := by
  rw [← not_lt, ← not_lt, iff_of_valuation_complex_lem_3 aux_sym_6589 hb ha]

theorem iff_of_valuation_complex_lem_13 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : v a = v b ↔ aux_sym_9748 (v a) = aux_sym_9748 (v b) := by
  constructor
  · intro h; rw [h]
  · intro h; rw [aux_sym_3968 aux_sym_6589 ha, aux_sym_3968 aux_sym_6589 hb, h]

theorem aux_eq_zero_lem_1021 : aux_sym_9748 (1 : Γ) = 0 := by
  have : (1 : Γ) = auxDef_8253 0 := by
    unfold auxDef_8253
    simp
    rfl
  rw [this, aux_eq_lem_9083]

theorem iff_of_valuation_complex_lem {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {a : L} (ha : a ≠ 0) : v a < 1 ↔ 0 < aux_sym_9748 (v a) := by
  have h := iff_of_valuation_complex_lem_3 aux_sym_6589 ha one_ne_zero
  rwa [map_one, aux_eq_zero_lem_1021] at h

theorem iff_of_valuation_complex_lem_9 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {a : L} (ha : a ≠ 0) : v a ≤ 1 ↔ 0 ≤ aux_sym_9748 (v a) := by
  have h := iff_of_valuation_complex_lem_6 aux_sym_6589 ha one_ne_zero
  rwa [map_one, aux_eq_zero_lem_1021] at h

theorem iff_of_valuation_complex_lem_5 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {a : L} (ha : a ≠ 0) : v a = 1 ↔ aux_sym_9748 (v a) = 0 := by
  have h := iff_of_valuation_complex_lem_13 aux_sym_6589 ha one_ne_zero
  rwa [map_one, aux_eq_zero_lem_1021] at h

theorem eq_of_valuation_complex_lem_7 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {a : L} (ha : a ≠ 0) (n : ℕ) : aux_sym_9748 (v (a ^ n)) = n * aux_sym_9748 (v a) := by
  induction n with
  | zero => simp [aux_eq_zero_lem_1021]
  | succ n ih =>
    rw [pow_succ, eq_of_valuation_complex_lem aux_sym_6589 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem eq_of_valuation_complex_lem_9 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {a : L} (ha : a ≠ 0) : aux_sym_9748 (v a⁻¹) = - aux_sym_9748 (v a) := by
  have h := eq_of_valuation_complex_lem aux_sym_6589 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, map_one, aux_eq_zero_lem_1021] at h
  omega

theorem alg_hom_complex_eq_of_valuation_lem_9 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {c : ℂ} (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 := by
  rw [iff_of_valuation_complex_lem_5 aux_sym_6589 ((map_ne_zero _).mpr hc)]
  exact aux_sym_6589.2 c

theorem alg_hom_complex_le_of_valuation_lem_5 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 ℂ v) (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (alg_hom_complex_eq_of_valuation_lem_9 aux_sym_6589 hc).le

theorem ne_zero_of_valuation_derivation_lem_4 {L : Type} [Field L] [Algebra ℂ L] (hL : AuxNs699 ℂ L)
    {v : Valuation L Γ} (aux_sym_6589 : valuationComplexDef v) {π : L} (hπ : aux_sym_9748 (v π) = 1) (D : Derivation ℂ L L)
    {g : L} (hg : g ≠ 0) (hm : 1 ≤ aux_sym_9748 (v g)) :
    (D π = 0 → D g = 0) ∧
      (D π ≠ 0 → D g ≠ 0 ∧ aux_sym_9748 (v (D g)) = aux_sym_9748 (v g) - 1 + aux_sym_9748 (v (D π))) := by
  have hp := aux_sym_6589.1
  have aux_sym_5293 : π ≠ 0 := by
    rintro rfl
    simp [aux_sym_9748] at hπ
  obtain ⟨m, hm'⟩ : ∃ m : ℕ, aux_sym_9748 (v g) = (m : ℤ) + 1 := ⟨(aux_sym_9748 (v g) - 1).toNat, by omega⟩
  have h_step_23770 : π ^ m ≠ 0 := pow_ne_zero _ aux_sym_5293
  have h_step_25188 : π ^ (m + 1) ≠ 0 := pow_ne_zero _ aux_sym_5293
  set w := g / π ^ (m + 1) with hw
  have hw0 : w ≠ 0 := div_ne_zero hg h_step_25188
  have h_step_41195 : g = π ^ (m + 1) * w := by rw [hw]; field_simp
  have h_step_10720 : aux_sym_9748 (v w) = 0 := by
    have := eq_of_valuation_complex_lem hp h_step_25188 hw0
    rw [← h_step_41195, eq_of_valuation_complex_lem_7 hp aux_sym_5293, hπ] at this
    push_cast at this
    omega
  have h_step_28213 : v w ≤ 1 := (iff_of_valuation_complex_lem_9 hp hw0).mpr h_step_10720.ge
  have hC := le_of_valuation_derivation_lem_371 hL v aux_sym_6589 π hπ D w h_step_28213
  have h_step_5815 : D g = ((m + 1 : ℕ) : L) * π ^ m * w * D π + π ^ (m + 1) * D w := by
    rw [h_step_41195, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    ring
  constructor
  · intro h0
    rw [h0, map_zero] at hC
    have : D w = 0 := (Valuation.zero_iff v).mp (le_antisymm hC zero_le')
    rw [h_step_5815, h0, this]
    ring
  · intro h0
    have hn1 : ((m + 1 : ℕ) : L) ≠ 0 := by
      have := (map_ne_zero (algebraMap ℂ L)).mpr
        (show ((m + 1 : ℕ) : ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero m)
      rwa [map_natCast] at this
    have aux_sym_9572 : ((m + 1 : ℕ) : L) * π ^ m * w * D π ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hn1 h_step_23770) hw0) h0
    have h_step_9519 : aux_sym_9748 (v (((m + 1 : ℕ) : L))) = 0 := by
      have h1 := alg_hom_complex_eq_of_valuation_lem_9 hp (c := ((m + 1 : ℕ) : ℂ)) (by exact_mod_cast Nat.succ_ne_zero m)
      rw [map_natCast] at h1
      rw [h1, aux_eq_zero_lem_1021]
    have h_step_34289 : aux_sym_9748 (v (((m + 1 : ℕ) : L) * π ^ m * w * D π)) = m + aux_sym_9748 (v (D π)) := by
      rw [eq_of_valuation_complex_lem hp (mul_ne_zero (mul_ne_zero hn1 h_step_23770) hw0) h0,
        eq_of_valuation_complex_lem hp (mul_ne_zero hn1 h_step_23770) hw0, eq_of_valuation_complex_lem hp hn1 h_step_23770,
        eq_of_valuation_complex_lem_7 hp aux_sym_5293, hπ, h_step_10720, h_step_9519]
      ring
    have hlt : v (π ^ (m + 1) * D w) < v (((m + 1 : ℕ) : L) * π ^ m * w * D π) := by
      by_cases h_step_10580 : D w = 0
      · rw [h_step_10580, mul_zero, map_zero]
        exact (Valuation.pos_iff v).mpr aux_sym_9572
      · rw [iff_of_valuation_complex_lem_3 hp (mul_ne_zero h_step_25188 h_step_10580) aux_sym_9572, h_step_34289,
          eq_of_valuation_complex_lem hp h_step_25188 h_step_10580, eq_of_valuation_complex_lem_7 hp aux_sym_5293, hπ]
        have := (iff_of_valuation_complex_lem_6 hp h_step_10580 h0).mp hC
        push_cast
        linarith
    have aux_sym_1515 : v (D g) = v (((m + 1 : ℕ) : L) * π ^ m * w * D π) := by
      rw [h_step_5815]
      exact Valuation.map_add_eq_of_lt_left v hlt
    have h_step_28524 : D g ≠ 0 := by
      intro h
      rw [h, map_zero] at aux_sym_1515
      exact aux_sym_9572 ((Valuation.zero_iff v).mp aux_sym_1515.symm)
    refine ⟨h_step_28524, ?_⟩
    rw [(iff_of_valuation_complex_lem_13 hp h_step_28524 aux_sym_9572).mp aux_sym_1515, h_step_34289, hm']
    ring

def valuationSubalgebraComplexDef {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v) :
    Subalgebra ℂ L where
  carrier := {a | v a ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_mul] at *
    exact mul_le_one' ha hb
  add_mem' {a b} ha hb := (Valuation.map_add v a b).trans (max_le ha hb)
  algebraMap_mem' c := alg_hom_complex_le_of_valuation_lem_5 aux_sym_6589 c

theorem poly_aeval_le_of_valuation_lem_15 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 ℂ v) (p : Polynomial ℂ) {t : L} (ht : v t ≤ 1) :
    v (Polynomial.aeval t p) ≤ 1 := by
  have h : Polynomial.aeval t p ∈ valuationSubalgebraComplexDef aux_sym_6589 :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ht)
      (Polynomial.aeval_mem_adjoin_singleton ℂ t)
  exact h

theorem poly_aeval_eq_of_valuation_lem_7 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 ℂ v) {p : Polynomial ℂ} (hp : p.Separable) {t : L} (ht : v t ≤ 1)
    (aux_sym_2202 : v (Polynomial.aeval t p) < 1) :
    v (Polynomial.aeval t (Polynomial.derivative p)) = 1 := by
  obtain ⟨a, b, hab⟩ := hp
  have h := congrArg (Polynomial.aeval t) hab
  simp only [map_add, map_mul, map_one] at h
  have h1 : v (Polynomial.aeval t a * Polynomial.aeval t p) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (poly_aeval_le_of_valuation_lem_15 aux_sym_6589 a ht)) aux_sym_2202
  have hb := poly_aeval_le_of_valuation_lem_15 aux_sym_6589 b ht
  have hd := poly_aeval_le_of_valuation_lem_15 aux_sym_6589 (Polynomial.derivative p) ht
  have h2 : v (Polynomial.aeval t b * Polynomial.aeval t (Polynomial.derivative p)) = 1 := by
    by_contra aux_sym_8036
    have hlt := lt_of_le_of_ne (by rw [map_mul]; exact mul_le_one' hb hd) aux_sym_8036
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

theorem mvpoly_aeval_eq_of_derivation_lem_17 {L : Type} [Field L] [Algebra ℂ L] (D : Derivation ℂ L L) (a b : L)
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

theorem complex_aeval_mem_of_mvpoly_lem_2 {L : Type} [Field L] [Algebra ℂ L] (a b : L)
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

theorem poly_aeval_ne_zero_of_valuation_lem_3 {L : Type} [Field L] [Algebra ℂ L] (hL : AuxNs699 ℂ L)
    {v : Valuation L Γ} (aux_sym_6589 : valuationComplexDef v) {π : L} (hπ : aux_sym_9748 (v π) = 1) {a b : L}
    (hab : ℂ⟮a, b⟯ = ⊤) (ha : v a ≤ 1) (hb : v b ≤ 1) (G : MvPolynomial (Fin 2) ℂ)
    (hG : aeval ![a, b] G = 0) (h_step_17485 : v (aeval ![a, b] (pderiv 1 G)) = 1)
    (aux_sym_5432 : Derivation ℂ L L) (h_step_4308 : aux_sym_5432 a = 1) {q : Polynomial ℂ} (hq : q.Separable)
    (aux_sym_2439 : Polynomial.aeval a q ≠ 0) (hqa : v (Polynomial.aeval a q) < 1) :
    aux_sym_9748 (v (Polynomial.aeval a q)) = 1 ∧ aux_sym_5432 π ≠ 0 ∧ aux_sym_9748 (v (aux_sym_5432 π)) = 0 := by
  have hp := aux_sym_6589.1
  have aux_sym_5293 : π ≠ 0 := by
    rintro rfl
    simp [aux_sym_9748] at hπ
  set φ := aeval ![a, b] (pderiv 1 G) with hφ
  have h_step_1004 : φ ≠ 0 := by
    intro h
    rw [h, map_zero] at h_step_17485
    exact zero_ne_one h_step_17485
  set R := Algebra.adjoin ℂ ({a, b} : Set L) with hR
  have h_step_37551 : ∀ r ∈ R, v r ≤ 1 := by
    intro r hr
    have hle : R ≤ valuationSubalgebraComplexDef hp := Algebra.adjoin_le (by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ha
      · exact hb)
    exact hle hr
  set D : Derivation ℂ L L := φ • aux_sym_5432 with hD
  have h_step_32533 : ∀ g, D g = φ * aux_sym_5432 g := fun g => rfl
  have h_step_8288 : φ * aux_sym_5432 b = - aeval ![a, b] (pderiv 0 G) := by
    have h := mvpoly_aeval_eq_of_derivation_lem_17 aux_sym_5432 a b G
    rw [hG, map_zero, h_step_4308] at h
    linear_combination -h
  have h_step_3064 : ∀ r ∈ R, D r ∈ R := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · rw [h_step_32533, h_step_4308, mul_one]
        exact complex_aeval_mem_of_mvpoly_lem_2 _ _ _
      · rw [h_step_32533, h_step_8288]
        exact neg_mem (complex_aeval_mem_of_mvpoly_lem_2 _ _ _)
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
  have h_step_41314 : t ∈ R := Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert a {b}))
    (Polynomial.aeval_mem_adjoin_singleton ℂ a)
  have h_step_21322 : D t = φ * Polynomial.aeval a (Polynomial.derivative q) := by
    rw [h_step_32533, ht, Derivation.map_aeval, h_step_4308, smul_eq_mul, mul_one]
  have hq' := poly_aeval_eq_of_valuation_lem_7 hp hq ha hqa
  have h_step_4514 : v (D t) = 1 := by rw [h_step_21322, map_mul, h_step_17485, hq', one_mul]
  have h_step_17201 : D t ≠ 0 := by
    intro h
    rw [h, map_zero] at h_step_4514
    exact zero_ne_one h_step_4514
  have h_step_43153 : aux_sym_9748 (v (D t)) = 0 := (iff_of_valuation_complex_lem_5 hp h_step_17201).mp h_step_4514
  have he : 1 ≤ aux_sym_9748 (v t) := (iff_of_valuation_complex_lem hp aux_sym_2439).mp hqa
  obtain ⟨hz, hnz⟩ := ne_zero_of_valuation_derivation_lem_4 hL aux_sym_6589 hπ D aux_sym_2439 he
  have h_step_21017 : D π ≠ 0 := fun h => h_step_17201 (hz h)
  have h_step_27358 : aux_sym_9748 (v (D π)) = 1 - aux_sym_9748 (v t) := by
    have := (hnz h_step_21017).2
    omega
  have aux_sym_2075 : ∀ n : ℕ, ∀ A ∈ R, A ≠ 0 → aux_sym_9748 (v A) = n → aux_sym_9748 (v t) ∣ (n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro A hA h_step_37854 hAn
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · obtain ⟨_, h2⟩ := ne_zero_of_valuation_derivation_lem_4 hL aux_sym_6589 hπ D h_step_37854 (by omega)
        obtain ⟨h_step_22812, h_step_38109⟩ := h2 h_step_21017
        have h_step_46403 := h_step_3064 A hA
        have aux_sym_1561 : 0 ≤ aux_sym_9748 (v (D A)) := (iff_of_valuation_complex_lem_9 hp h_step_22812).mp (h_step_37551 _ h_step_46403)
        rw [h_step_38109, hAn, h_step_27358] at aux_sym_1561
        obtain ⟨k, aux_sym_6640, aux_sym_969⟩ : ∃ k : ℕ, (k : ℤ) = n - aux_sym_9748 (v t) ∧ k < n :=
          ⟨(n - aux_sym_9748 (v t)).toNat, by omega, by omega⟩
        have h3 := ih k aux_sym_969 (D A) h_step_46403 h_step_22812 (by rw [h_step_38109, hAn, h_step_27358, aux_sym_6640]; ring)
        have h4 := dvd_add h3 (dvd_refl (aux_sym_9748 (v t)))
        rwa [aux_sym_6640, sub_add_cancel] at h4
  have h_step_6277 : π ∈ ℂ⟮a, b⟯ := by
    rw [hab]
    exact IntermediateField.mem_top
  obtain ⟨A, hA, B, hB, hAB⟩ := IntermediateField.mem_adjoin_iff_div.mp h_step_6277
  have hB0 : B ≠ 0 := by
    intro h
    rw [h, div_zero] at hAB
    exact aux_sym_5293 hAB
  have h_step_37854 : A ≠ 0 := by
    intro h
    rw [h, zero_div] at hAB
    exact aux_sym_5293 hAB
  have h_step_53968 : aux_sym_9748 (v π) = aux_sym_9748 (v A) - aux_sym_9748 (v B) := by
    rw [hAB, div_eq_mul_inv, eq_of_valuation_complex_lem hp h_step_37854 (inv_ne_zero hB0),
      eq_of_valuation_complex_lem_9 hp hB0]
    ring
  have hA1 := (iff_of_valuation_complex_lem_9 hp h_step_37854).mp (h_step_37551 A hA)
  have hB1 := (iff_of_valuation_complex_lem_9 hp hB0).mp (h_step_37551 B hB)
  have aux_sym_1012 := aux_sym_2075 (aux_sym_9748 (v A)).toNat A hA h_step_37854 (Int.toNat_of_nonneg hA1).symm
  have h_step_14542 := aux_sym_2075 (aux_sym_9748 (v B)).toNat B hB hB0 (Int.toNat_of_nonneg hB1).symm
  rw [Int.toNat_of_nonneg hA1] at aux_sym_1012
  rw [Int.toNat_of_nonneg hB1] at h_step_14542
  have he1 : aux_sym_9748 (v t) ∣ 1 := by
    rw [← hπ, h_step_53968]
    exact dvd_sub aux_sym_1012 h_step_14542
  have hte : aux_sym_9748 (v t) = 1 := Int.eq_one_of_dvd_one (by omega) he1
  have h_step_26139 : aux_sym_5432 π ≠ 0 := by
    intro h
    apply h_step_21017
    rw [h_step_32533, h, mul_zero]
  refine ⟨hte, h_step_26139, ?_⟩
  have h5 := eq_of_valuation_complex_lem hp h_step_1004 h_step_26139
  rw [← h_step_32533, h_step_27358, hte, (iff_of_valuation_complex_lem_5 hp h_step_1004).mp h_step_17485] at h5
  omega

theorem aeval_le_of_valuation_mvpoly_lem_3 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 ℂ v) (P : MvPolynomial (Fin 2) ℂ) {a b : L} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (aeval ![a, b] P) ≤ 1 := by
  have hle : Algebra.adjoin ℂ ({a, b} : Set L) ≤ valuationSubalgebraComplexDef aux_sym_6589 := Algebra.adjoin_le (by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ha
    · exact hb)
  exact hle (complex_aeval_mem_of_mvpoly_lem_2 a b P)

theorem mvpoly_poly_eq_lem_41 {B : Type} [CommRing B] [Algebra ℂ B] (a b : B) (p : Polynomial ℂ) :
    aeval ![a, b] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p) = Polynomial.aeval a p := by
  rw [← Polynomial.aeval_algHom_apply]
  simp

theorem mvpoly_poly_eq_lem_7 {B : Type} [CommRing B] [Algebra ℂ B] (a b : B) (p : Polynomial ℂ) :
    aeval ![a, b] (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ) p) = Polynomial.aeval b p := by
  rw [← Polynomial.aeval_algHom_apply]
  simp

theorem poly_aeval_le_of_valuation_lem_5 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 ℂ v) {p : Polynomial ℂ} (hp : p ≠ 0) {t : L} (ht : 1 < v t) :
    1 ≤ v (Polynomial.aeval t p) := by
  have aux_sym_9449 : t ≠ 0 := by
    rintro rfl
    simp at ht
  have hY : aux_sym_9748 (v t) < 0 := by
    have h3 := (iff_of_valuation_complex_lem_3 aux_sym_6589 one_ne_zero aux_sym_9449).mp (by rwa [map_one])
    rwa [map_one, aux_eq_zero_lem_1021] at h3
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ]
  have aux_sym_7077 : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hT : t ^ p.natDegree ≠ 0 := pow_ne_zero _ aux_sym_9449
  have hlead : v (p.coeff p.natDegree • t ^ p.natDegree) = v (t ^ p.natDegree) := by
    rw [Algebra.smul_def, map_mul, alg_hom_complex_eq_of_valuation_lem_9 aux_sym_6589 aux_sym_7077, one_mul]
  have hlt : v (∑ i ∈ Finset.range p.natDegree, p.coeff i • t ^ i) <
      v (p.coeff p.natDegree • t ^ p.natDegree) := by
    rw [hlead]
    apply Valuation.map_sum_lt v ((Valuation.ne_zero_iff v).mpr hT)
    intro i hi
    refine lt_of_le_of_lt (b := v (t ^ i)) ?_ ?_
    · rw [Algebra.smul_def, map_mul]
      exact mul_le_of_le_one_left' (alg_hom_complex_le_of_valuation_lem_5 aux_sym_6589 _)
    · rw [iff_of_valuation_complex_lem_3 aux_sym_6589 (pow_ne_zero _ aux_sym_9449) hT, eq_of_valuation_complex_lem_7 aux_sym_6589 aux_sym_9449,
        eq_of_valuation_complex_lem_7 aux_sym_6589 aux_sym_9449]
      have hi' := Finset.mem_range.mp hi
      have h5 : (0 : ℤ) < (p.natDegree : ℤ) - (i : ℤ) := by omega
      nlinarith [mul_neg_of_pos_of_neg h5 hY]
  rw [Valuation.map_add_eq_of_lt_right v hlt, hlead, ← map_one v,
    iff_of_valuation_complex_lem_6 aux_sym_6589 one_ne_zero hT, map_one, aux_eq_zero_lem_1021, eq_of_valuation_complex_lem_7 aux_sym_6589 aux_sym_9449]
  nlinarith


theorem mvpoly_poly_lem_35 (a b : ℂ) (p : Polynomial ℂ) :
    MvPolynomial.eval ![a, b] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p) =
      Polynomial.aeval a p := by
  rw [← mvpoly_poly_eq_lem_41 a b p]
  rfl

theorem alg_hom_complex_eq_of_mvpoly_lem_12 {L : Type} [Field L] [Algebra ℂ L] (Φ : MvPolynomial (Fin 2) ℂ) (a b : L) :
    aeval ![a, b] Φ = ∑ m ∈ Φ.support, algebraMap ℂ L (Φ.coeff m) * (a ^ m 0 * b ^ m 1) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp [Fin.prod_univ_two]

theorem mvpoly_le_of_complex_lem_9 (Φ : MvPolynomial (Fin 2) ℂ) {m : Fin 2 →₀ ℕ} (hm : m ∈ Φ.support) :
    m 0 + m 1 ≤ Φ.totalDegree := by
  have h := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h

def mvpolyPolyComplexDef_5 (Φ : MvPolynomial (Fin 2) ℂ) : Polynomial ℂ :=
  aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ)

theorem mvpoly_poly_eq_of_complex_lem_3 (Φ : MvPolynomial (Fin 2) ℂ) :
    mvpolyPolyComplexDef_5 Φ = ∑ m ∈ Φ.support with m 0 + m 1 = Φ.totalDegree,
      Polynomial.C (Φ.coeff m) * Polynomial.X ^ m 1 := by
  unfold mvpolyPolyComplexDef_5
  rw [homogeneousComponent_apply, map_sum]
  apply Finset.sum_congr
  · ext m
    simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  · intro m _
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [Polynomial.algebraMap_eq]

theorem mvpoly_coeff_ne_zero_of_poly_lem_5 (Φ : MvPolynomial (Fin 2) ℂ) (hirr : Irreducible Φ)
    (aux_sym_8921 : (mvpolyPolyComplexDef_5 Φ).natDegree = Φ.totalDegree) :
    Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  have hc : (mvpolyPolyComplexDef_5 Φ).coeff Φ.totalDegree = 0 := by
    rw [mvpoly_poly_eq_of_complex_lem_3, Polynomial.finset_sum_coeff]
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
  have htop : mvpolyPolyComplexDef_5 Φ = 0 := by
    by_contra aux_sym_8036
    have h1 := Polynomial.leadingCoeff_ne_zero.mpr aux_sym_8036
    rw [Polynomial.leadingCoeff, aux_sym_8921, hc] at h1
    exact h1 rfl
  have hD : Φ.totalDegree = 0 := by rw [← aux_sym_8921, htop, Polynomial.natDegree_zero]
  have hΦ : Φ = 0 := by
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hD]
    rw [hD, Finsupp.single_zero] at h0
    rw [h0, map_zero]
  rw [hΦ] at hirr
  exact not_irreducible_zero hirr

theorem lt_of_valuation_mvpoly_lem {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 ℂ v) (Φ : MvPolynomial (Fin 2) ℂ)
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) {x y : L} (h : aeval ![x, y] Φ = 0)
    (hx : x ≠ 0) : ¬ (1 < v y ∧ v x < v y) := by
  rintro ⟨h1, h2⟩
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h1
  set D := Φ.totalDegree with hD
  set ms := Finsupp.single (1 : Fin 2) D with h_step_47482
  have hms : ms ∈ Φ.support := MvPolynomial.mem_support_iff.mpr hc
  rw [alg_hom_complex_eq_of_mvpoly_lem_12, ← Finset.add_sum_erase _ _ hms] at h
  have aux_sym_10160 : algebraMap ℂ L (Φ.coeff ms) ≠ 0 := (map_ne_zero _).mpr hc
  have h_step_5344 : aux_sym_9748 (v (algebraMap ℂ L (Φ.coeff ms))) = 0 := by
    rw [alg_hom_complex_eq_of_valuation_lem_9 aux_sym_6589 hc, aux_eq_zero_lem_1021]
  have h_step_12338 : algebraMap ℂ L (Φ.coeff ms) * (x ^ ms 0 * y ^ ms 1) =
      algebraMap ℂ L (Φ.coeff ms) * y ^ D := by
    simp [ms]
  have hY : aux_sym_9748 (v y) < 0 := by
    have h3 := (iff_of_valuation_complex_lem_3 aux_sym_6589 one_ne_zero hy).mp (by rwa [map_one])
    rwa [map_one, aux_eq_zero_lem_1021] at h3
  have hXY : aux_sym_9748 (v y) < aux_sym_9748 (v x) := (iff_of_valuation_complex_lem_3 aux_sym_6589 hx hy).mp h2
  have aux_sym_4786 : algebraMap ℂ L (Φ.coeff ms) * y ^ D ≠ 0 := mul_ne_zero aux_sym_10160 (pow_ne_zero _ hy)
  have hlt : v (∑ m ∈ Φ.support.erase ms, algebraMap ℂ L (Φ.coeff m) * (x ^ m 0 * y ^ m 1)) <
      v (algebraMap ℂ L (Φ.coeff ms) * y ^ D) := by
    apply Valuation.map_sum_lt v ((Valuation.ne_zero_iff v).mpr aux_sym_4786)
    intro m hm
    have hm' := Finset.mem_of_mem_erase hm
    have aux_sym_8036 := Finset.ne_of_mem_erase hm
    have aux_sym_8921 := mvpoly_le_of_complex_lem_9 Φ hm'
    have hxy0 : x ^ m 0 * y ^ m 1 ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)
    refine lt_of_le_of_lt (b := v (x ^ m 0 * y ^ m 1)) ?_ ?_
    · rw [map_mul]
      exact mul_le_of_le_one_left' (alg_hom_complex_le_of_valuation_lem_5 aux_sym_6589 _)
    · rw [iff_of_valuation_complex_lem_3 aux_sym_6589 hxy0 aux_sym_4786, eq_of_valuation_complex_lem aux_sym_6589 aux_sym_10160 (pow_ne_zero _ hy),
        eq_of_valuation_complex_lem aux_sym_6589 (pow_ne_zero _ hx) (pow_ne_zero _ hy), eq_of_valuation_complex_lem_7 aux_sym_6589 hx,
        eq_of_valuation_complex_lem_7 aux_sym_6589 hy, eq_of_valuation_complex_lem_7 aux_sym_6589 hy, h_step_5344]
      rcases Nat.eq_zero_or_pos (m 0) with h0 | h0
      · have hm1 : m 1 < D := by
          rcases Nat.lt_or_ge (m 1) D with h4 | h4
          · exact h4
          · exfalso
            apply aux_sym_8036
            ext i
            fin_cases i <;> simp [ms, h0]; omega
        have h5 : (0 : ℤ) < (D : ℤ) - (m 1 : ℤ) := by omega
        rw [h0]
        push_cast
        nlinarith [mul_neg_of_pos_of_neg h5 hY]
      · have h5 : (0 : ℤ) < (m 0 : ℤ) := by omega
        have aux_sym_10106 : (0 : ℤ) ≤ (D : ℤ) - (m 0 : ℤ) - (m 1 : ℤ) := by omega
        nlinarith [mul_pos h5 (sub_pos.mpr hXY), mul_nonpos_of_nonneg_of_nonpos aux_sym_10106 hY.le]
  rw [h_step_12338] at h
  have h3 := Valuation.map_add_eq_of_lt_left v hlt
  rw [h, map_zero] at h3
  exact aux_sym_4786 ((Valuation.zero_iff v).mp h3.symm)

theorem mvpoly_poly_eq_zero_lem_15 {L : Type} [Field L] [Algebra ℂ L] (Φ : MvPolynomial (Fin 2) ℂ) {x y : L}
    (hx : x ≠ 0) (h : aeval ![x, y] Φ = 0) : ∃ H : MvPolynomial (Fin 2) ℂ,
      Polynomial.aeval (y * x⁻¹) (mvpolyPolyComplexDef_5 Φ) + x⁻¹ * aeval ![x⁻¹, y * x⁻¹] H = 0 := by
  set D := Φ.totalDegree with hD
  refine ⟨∑ m ∈ Φ.support with ¬ (m 0 + m 1 = D),
    MvPolynomial.C (Φ.coeff m) * X 0 ^ (D - (m 0 + m 1) - 1) * X 1 ^ (m 1), ?_⟩
  have h_step_25190 : ∑ m ∈ Φ.support,
      (x⁻¹) ^ D * (algebraMap ℂ L (Φ.coeff m) * (x ^ m 0 * y ^ m 1)) = 0 := by
    rw [← Finset.mul_sum, ← alg_hom_complex_eq_of_mvpoly_lem_12, h, mul_zero]
  rw [← h_step_25190, ← Finset.sum_filter_add_sum_filter_not Φ.support (fun m => m 0 + m 1 = D)
    (fun m => (x⁻¹) ^ D * (algebraMap ℂ L (Φ.coeff m) * (x ^ m 0 * y ^ m 1))), mvpoly_poly_eq_of_complex_lem_3,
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
    have aux_sym_8921 := mvpoly_le_of_complex_lem_9 Φ hm.1
    obtain ⟨k, hk⟩ : ∃ k, D = m 0 + m 1 + k + 1 := ⟨D - (m 0 + m 1) - 1, by omega⟩
    have hk' : D - (m 0 + m 1) - 1 = k := by omega
    simp only [map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [hk', hk]
    linear_combination
      (-(algebraMap ℂ L (Φ.coeff m)) * y ^ m 1 * x⁻¹ ^ m 1 * x⁻¹ ^ k * x⁻¹) * hxx (m 0)

theorem poly_complex_eq_lem_12 {L : Type} [Field L] [Algebra ℂ L] (f : Polynomial ℤ)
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


theorem poly_aeval_eq_zero_of_valuation_lem (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : AuxNs445 n c f Φ L x y) (E : Derivation ℂ L L)
    (hE : E x = 1) (v : Valuation L Γ) (aux_sym_6589 : valuationComplexDef v) (π : L) (hπ : aux_sym_9748 (v π) = 1) :
    (v (Polynomial.aeval x f) < 1 → aux_sym_9748 (v (E π)) = 1 - aux_sym_9748 (v (Polynomial.aeval x f))) ∧
    (v x ≤ 1 → v (Polynomial.aeval x f) = 1 → aux_sym_9748 (v (E π)) = 0) ∧
    (1 < v x → aux_sym_9748 (v x) = -1 ∧ aux_sym_9748 (v (E π)) = 2) := by
  obtain ⟨hL, h_step_14262, hxy, hΦ, -⟩ := hP.field
  have hp := aux_sym_6589.1
  have aux_sym_5293 : π ≠ 0 := by
    rintro rfl
    simp [aux_sym_9748] at hπ
  obtain ⟨aux_sym_8921, hsep, -⟩ := hP.inf (mvpolyPolyComplexDef_5 Φ) rfl
  have h_step_36023 := mvpoly_coeff_ne_zero_of_poly_lem_5 Φ hP.aux_sym_4779.1 aux_sym_8921
  obtain ⟨h_step_25818, hfx⟩ := poly_complex_eq_lem_12 (L := L) f hP.cover.1.1
  set aux_sym_8277 := f.map (Int.castRingHom ℂ) with hfq
  have h_step_36188 : aux_sym_8277 ≠ 0 := h_step_25818.ne_zero
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h_step_14262 isAlgebraic_zero
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have h_step_55359 : v x ≤ 1 := by
      by_contra hgt
      have h1 := poly_aeval_le_of_valuation_lem_5 hp h_step_36188 (lt_of_not_ge hgt)
      rw [hfx] at h1
      exact absurd hlt (not_lt.mpr h1)
    rw [← hfx] at hlt ⊢
    have hu := poly_aeval_eq_of_valuation_lem_7 hp h_step_25818 h_step_55359 hlt
    have h_step_1390 : Polynomial.aeval x aux_sym_8277 ≠ 0 := fun h => h_step_14262 ⟨aux_sym_8277, h_step_36188, h⟩
    have he := (iff_of_valuation_complex_lem hp h_step_1390).mp hlt
    obtain ⟨hz, hnz⟩ := ne_zero_of_valuation_derivation_lem_4 hL aux_sym_6589 hπ E h_step_1390 he
    have h_step_42583 : E (Polynomial.aeval x aux_sym_8277) = Polynomial.aeval x (Polynomial.derivative aux_sym_8277) := by
      rw [Derivation.map_aeval, hE, smul_eq_mul, mul_one]
    have h_step_1275 : E (Polynomial.aeval x aux_sym_8277) ≠ 0 := by
      rw [h_step_42583]
      intro h
      rw [h, map_zero] at hu
      exact zero_ne_one hu
    have h_step_54432 : E π ≠ 0 := fun h => h_step_1275 (hz h)
    have h1 := (hnz h_step_54432).2
    rw [(iff_of_valuation_complex_lem_5 hp h_step_1275).mp (by rw [h_step_42583]; exact hu)] at h1
    omega
  · intro h_step_55359 hf1
    have h_step_33460 : v y ≤ 1 := by
      by_contra hgt
      replace hgt := lt_of_not_ge hgt
      exact lt_of_valuation_mvpoly_lem hp Φ h_step_36023 hΦ hx0 ⟨hgt, lt_of_le_of_lt h_step_55359 hgt⟩
    obtain ⟨x0, aux_sym_3129, h_step_42058⟩ := mvpoly_complex_iff_of_valuation_lem hL v aux_sym_6589 x y h_step_55359 h_step_33460
    have h_step_6692 : MvPolynomial.eval ![x0, aux_sym_3129] Φ = 0 :=
      (h_step_42058 Φ).mp (by rw [hΦ, map_zero]; exact zero_lt_one)
    have aux_sym_706 : Polynomial.aeval x0 f ≠ 0 := by
      intro h0
      have h1 := (h_step_42058 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) aux_sym_8277)).mpr (by
        rw [mvpoly_poly_lem_35, (poly_complex_eq_lem_12 (L := ℂ) f hP.cover.1.1).2 x0, h0])
      rw [mvpoly_poly_eq_lem_41, hfx, hf1] at h1
      exact lt_irrefl _ h1
    have hpy : MvPolynomial.eval ![x0, aux_sym_3129] (pderiv 1 Φ) ≠ 0 := by
      intro h0
      exact aux_sym_706 (hP.cover.2 x0 aux_sym_3129 h_step_6692 (Or.inl h0))
    have h_step_17485 : v (aeval ![x, y] (pderiv 1 Φ)) = 1 := by
      apply le_antisymm (aeval_le_of_valuation_mvpoly_lem_3 hp _ h_step_55359 h_step_33460)
      by_contra hlt
      exact hpy ((h_step_42058 (pderiv 1 Φ)).mp (lt_of_not_ge hlt))
    have h_step_14307 : Polynomial.aeval x (Polynomial.X - Polynomial.C x0) ≠ 0 := fun h =>
      h_step_14262 ⟨_, Polynomial.X_sub_C_ne_zero x0, h⟩
    have hqa : v (Polynomial.aeval x (Polynomial.X - Polynomial.C x0)) < 1 := by
      have h1 := (h_step_42058 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ)
        (Polynomial.X - Polynomial.C x0))).mpr (by rw [mvpoly_poly_lem_35]; simp)
      rwa [mvpoly_poly_eq_lem_41] at h1
    exact (poly_aeval_ne_zero_of_valuation_lem_3 hL aux_sym_6589 hπ hxy h_step_55359 h_step_33460 _ hΦ h_step_17485 E hE
      (Polynomial.separable_X_sub_C) h_step_14307 hqa).2.2
  · intro hgt
    have hs0 : x⁻¹ ≠ 0 := inv_ne_zero hx0
    have aux_sym_9124 : aux_sym_9748 (v x) < 0 := by
      have h3 := (iff_of_valuation_complex_lem_3 hp one_ne_zero hx0).mp (by rwa [map_one])
      rwa [map_one, aux_eq_zero_lem_1021] at h3
    have hsle : v x⁻¹ < 1 := by
      rw [iff_of_valuation_complex_lem hp hs0, eq_of_valuation_complex_lem_9 hp hx0]
      omega
    have h_step_28213 : v (y * x⁻¹) ≤ 1 := by
      by_cases hy0 : y = 0
      · simp [hy0]
      have hyx : v y ≤ v x := by
        by_contra h
        replace h := lt_of_not_ge h
        exact lt_of_valuation_mvpoly_lem hp Φ h_step_36023 hΦ hx0 ⟨lt_trans hgt h, h⟩
      rw [iff_of_valuation_complex_lem_9 hp (mul_ne_zero hy0 hs0), eq_of_valuation_complex_lem hp hy0 hs0,
        eq_of_valuation_complex_lem_9 hp hx0]
      have := (iff_of_valuation_complex_lem_6 hp hy0 hx0).mp hyx
      omega
    obtain ⟨H, hH⟩ := mvpoly_poly_eq_zero_lem_15 Φ hx0 hΦ
    set G : MvPolynomial (Fin 2) ℂ :=
      Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ) (mvpolyPolyComplexDef_5 Φ) + X 0 * H with h_step_15761
    have hG : aeval ![x⁻¹, y * x⁻¹] G = 0 := by
      rw [h_step_15761, map_add, mvpoly_poly_eq_lem_7, map_mul, MvPolynomial.aeval_X]
      simpa using hH
    have h_step_44246 : pderiv 1 G = Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ)
        (Polynomial.derivative (mvpolyPolyComplexDef_5 Φ)) + X 0 * pderiv 1 H := by
      rw [h_step_15761, map_add, Derivation.map_aeval, Derivation.leibniz, pderiv_X, pderiv_X]
      simp
    have h_step_37593 : v (Polynomial.aeval (y * x⁻¹) (mvpolyPolyComplexDef_5 Φ)) < 1 := by
      have h1 : Polynomial.aeval (y * x⁻¹) (mvpolyPolyComplexDef_5 Φ) =
          -(x⁻¹ * aeval ![x⁻¹, y * x⁻¹] H) := by
        linear_combination hH
      rw [h1, Valuation.map_neg, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (aeval_le_of_valuation_mvpoly_lem_3 hp H hsle.le h_step_28213)) hsle
    have h_step_32622 := poly_aeval_eq_of_valuation_lem_7 hp hsep h_step_28213 h_step_37593
    have h_step_17485 : v (aeval ![x⁻¹, y * x⁻¹] (pderiv 1 G)) = 1 := by
      rw [h_step_44246, map_add, mvpoly_poly_eq_lem_7, map_mul, MvPolynomial.aeval_X]
      have h1 : v (![x⁻¹, y * x⁻¹] 0 * aeval ![x⁻¹, y * x⁻¹] (pderiv 1 H)) <
          v (Polynomial.aeval (y * x⁻¹) (Polynomial.derivative (mvpolyPolyComplexDef_5 Φ))) := by
        rw [h_step_32622, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (aeval_le_of_valuation_mvpoly_lem_3 hp _ hsle.le h_step_28213)) hsle
      rw [Valuation.map_add_eq_of_lt_left v h1, h_step_32622]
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
    set aux_sym_5432 : Derivation ℂ L L := (-(x ^ 2)) • E with h_step_46760
    have h_step_4308 : aux_sym_5432 x⁻¹ = 1 := by
      show -(x ^ 2) * E x⁻¹ = 1
      rw [Derivation.leibniz_inv, hE, smul_eq_mul, mul_one]
      field_simp
    obtain ⟨h1, h2, h3⟩ := poly_aeval_ne_zero_of_valuation_lem_3 hL aux_sym_6589 hπ hab hsle.le h_step_28213 G hG h_step_17485 aux_sym_5432 h_step_4308
      Polynomial.separable_X (by simpa using hs0) (by simpa using hsle)
    simp only [Polynomial.aeval_X] at h1
    rw [eq_of_valuation_complex_lem_9 hp hx0] at h1
    refine ⟨by omega, ?_⟩
    have h_step_54432 : E π ≠ 0 := by
      intro h
      apply h2
      show -(x ^ 2) * E π = 0
      rw [h, mul_zero]
    have hx2 : -(x ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hx0)
    have h4 := eq_of_valuation_complex_lem hp hx2 h_step_54432
    rw [show -(x ^ 2) * E π = aux_sym_5432 π from rfl, h3, Valuation.map_neg, eq_of_valuation_complex_lem_7 hp hx0] at h4
    omega

theorem aux_eq_lem_4889 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_9748 (a * b) = aux_sym_9748 a + aux_sym_9748 b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp [aux_sym_9748, ← WithZero.coe_mul]
  ring

theorem aux_eq_lem_9923 (a : Γ) (ha : a ≠ 0) (k : ℤ) : aux_sym_9748 (a ^ k) = k * aux_sym_9748 a := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  simp [aux_sym_9748, ← WithZero.coe_zpow]

theorem aux_iff_lem_2006 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (h : aux_sym_6360 a = aux_sym_6360 b) :
    a ≤ b ↔ aux_sym_9748 b ≤ aux_sym_9748 a := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp [aux_sym_9748, aux_sym_6360] at h ⊢
  rw [← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  simp [h]

theorem aux_eq_zero_lem_1390 : aux_sym_9748 (1 : Γ) = 0 := by
  simp [aux_sym_9748]
  rfl

theorem iff_of_valuation_complex_lem_4 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : v a ≤ v b ↔ aux_sym_9748 (v b) ≤ aux_sym_9748 (v a) :=
  aux_iff_lem_2006 _ _ ((v.ne_zero_iff).mpr ha) ((v.ne_zero_iff).mpr hb) (by rw [aux_sym_6589.1, aux_sym_6589.1])

theorem iff_of_valuation_complex_lem_7 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {a : L} (ha : a ≠ 0) : v a < 1 ↔ 0 < aux_sym_9748 (v a) := by
  have h := iff_of_valuation_complex_lem_4 aux_sym_6589 one_ne_zero ha
  rw [v.map_one, aux_eq_zero_lem_1390] at h
  rw [← not_le, h, not_le]

theorem iff_of_valuation_complex_lem_12 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {a : L} (ha : a ≠ 0) : 1 < v a ↔ aux_sym_9748 (v a) < 0 := by
  have h2 := iff_of_valuation_complex_lem_4 aux_sym_6589 ha one_ne_zero
  rw [v.map_one, aux_eq_zero_lem_1390] at h2
  rw [← not_le, h2, not_le]

theorem eq_of_valuation_lem_102 {L : Type} [Field L] (v : Valuation L Γ) {a b : L}
    (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_9748 (v (a * b)) = aux_sym_9748 (v a) + aux_sym_9748 (v b) := by
  rw [v.map_mul]
  exact aux_eq_lem_4889 _ _ ((v.ne_zero_iff).mpr ha) ((v.ne_zero_iff).mpr hb)

theorem eq_of_valuation_lem_84 {L : Type} [Field L] (v : Valuation L Γ) {a : L}
    (ha : a ≠ 0) (k : ℤ) : aux_sym_9748 (v (a ^ k)) = k * aux_sym_9748 (v a) := by
  rw [map_zpow₀]
  exact aux_eq_lem_9923 _ ((v.ne_zero_iff).mpr ha) k

theorem eq_of_valuation_lem_274 {L : Type} [Field L] (v : Valuation L Γ) {a : L}
    (ha : a ≠ 0) : aux_sym_9748 (v a⁻¹) = -aux_sym_9748 (v a) := by
  have h := eq_of_valuation_lem_84 v ha (-1)
  rw [zpow_neg_one] at h
  rw [h]; ring

theorem valuation_finset_eq_zero_of_complex_lem {L : Type} [Field L] [Algebra ℂ L] (hL : AuxNs699 ℂ L) (g : L) (hg : g ≠ 0) :
    ∃ Z : Finset (Valuation L Γ), (∀ v ∈ Z, valuationComplexDef v) ∧ (∀ v, valuationComplexDef v → v ∉ Z → aux_sym_9748 (v g) = 0) ∧
      ∑ v ∈ Z, aux_sym_9748 (v g) = 0 := by
  by_cases ht : Transcendental ℂ g
  · have hti : Transcendental ℂ g⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
    obtain ⟨-, T1, h1, s1⟩ := valuation_finrank_iff_lem hL g ht 0
    obtain ⟨-, aux_sym_1183, h2, s2⟩ := valuation_finrank_iff_lem hL g⁻¹ hti 0
    simp only [map_zero, sub_zero] at h1 h2 s1 s2
    have hadj : ℂ⟮g⁻¹⟯ = ℂ⟮g⟯ := by
      apply le_antisymm
      · rw [adjoin_simple_le_iff]; exact inv_mem (mem_adjoin_simple_self ℂ g)
      · rw [adjoin_simple_le_iff]; simpa using inv_mem (mem_adjoin_simple_self ℂ g⁻¹)
    rw [hadj] at s2
    have hdis : Disjoint T1 aux_sym_1183 := by
      rw [Finset.disjoint_left]
      intro v hv1 aux_sym_3543
      have a1 := (h1 v).1 hv1
      have a2 := (h2 v).1 aux_sym_3543
      have aux_sym_8407 := (iff_of_valuation_complex_lem_7 a1.1.1 hg).1 a1.2
      have aux_sym_6691 := (iff_of_valuation_complex_lem_7 a2.1.1 (inv_ne_zero hg)).1 a2.2
      rw [eq_of_valuation_lem_274 v hg] at aux_sym_6691
      omega
    refine ⟨T1 ∪ aux_sym_1183, ?_, ?_, ?_⟩
    · intro v aux_sym_6589
      rcases Finset.mem_union.mp aux_sym_6589 with h | h
      · exact ((h1 v).1 h).1
      · exact ((h2 v).1 h).1
    · intro v aux_sym_6589 hn
      have n1 : ¬ v g < 1 := fun h => hn (Finset.mem_union_left _ ((h1 v).2 ⟨aux_sym_6589, h⟩))
      have aux_sym_6544 : ¬ v g⁻¹ < 1 := fun h => hn (Finset.mem_union_right _ ((h2 v).2 ⟨aux_sym_6589, h⟩))
      rw [iff_of_valuation_complex_lem_7 aux_sym_6589.1 hg] at n1
      rw [iff_of_valuation_complex_lem_7 aux_sym_6589.1 (inv_ne_zero hg), eq_of_valuation_lem_274 v hg] at aux_sym_6544
      omega
    · rw [Finset.sum_union hdis]
      have e1 : ∑ v ∈ T1, aux_sym_9748 (v g) = (finrank ℂ⟮g⟯ L : ℤ) := by
        rw [← s1]
        push_cast
        refine Finset.sum_congr rfl fun v aux_sym_6589 => ?_
        have := (iff_of_valuation_complex_lem_7 ((h1 v).1 aux_sym_6589).1.1 hg).1 ((h1 v).1 aux_sym_6589).2
        rw [Int.toNat_of_nonneg this.le]
      have e2 : ∑ v ∈ aux_sym_1183, aux_sym_9748 (v g) = -(finrank ℂ⟮g⟯ L : ℤ) := by
        rw [← s2]
        push_cast
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v aux_sym_6589 => ?_
        have := (iff_of_valuation_complex_lem_7 ((h2 v).1 aux_sym_6589).1.1 (inv_ne_zero hg)).1 ((h2 v).1 aux_sym_6589).2
        rw [Int.toNat_of_nonneg this.le, eq_of_valuation_lem_274 v hg]
        ring
      rw [e1, e2]
      ring
  · obtain ⟨c, hc⟩ := hL.2 g (not_not.mp ht)
    refine ⟨∅, by simp, fun v aux_sym_6589 _ => ?_, by simp⟩
    rw [← hc]
    exact aux_sym_6589.1.2 c

theorem sum_eq_zero_of_valuation_complex_lem {L : Type} [Field L] [Algebra ℂ L] (hL : AuxNs699 ℂ L) (g : L)
    (hg : g ≠ 0) (U : Finset (Valuation L Γ)) (hU : ∀ v ∈ U, valuationComplexDef v)
    (hout : ∀ v, valuationComplexDef v → v ∉ U → aux_sym_9748 (v g) = 0) : ∑ v ∈ U, aux_sym_9748 (v g) = 0 := by
  obtain ⟨Z, aux_sym_5944, h_step_3807, h_step_44884⟩ := valuation_finset_eq_zero_of_complex_lem hL g hg
  have e1 : ∑ v ∈ U, aux_sym_9748 (v g) = ∑ v ∈ U ∪ Z, aux_sym_9748 (v g) := by
    apply Finset.sum_subset Finset.subset_union_left
    intro v aux_sym_6589 hn
    have hz : v ∈ Z := by
      rcases Finset.mem_union.mp aux_sym_6589 with h | h
      · exact absurd h hn
      · exact h
    rw [hout v (aux_sym_5944 v hz) hn]
  have e2 : ∑ v ∈ Z, aux_sym_9748 (v g) = ∑ v ∈ U ∪ Z, aux_sym_9748 (v g) := by
    apply Finset.sum_subset Finset.subset_union_right
    intro v aux_sym_6589 hn
    have hu : v ∈ U := by
      rcases Finset.mem_union.mp aux_sym_6589 with h | h
      · exact h
      · exact absurd h hn
    rw [h_step_3807 v (hU v hu) hn]
  rw [e1, ← e2, h_step_44884]

theorem eq_of_valuation_complex_lem_4 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    (n : ℤ) (hn : n ≠ 0) : v (n : L) = 1 := by
  have e : algebraMap ℂ L (n : ℂ) = (n : L) := map_intCast _ n
  have h0 : (n : L) ≠ 0 := by
    rw [← e]
    exact (map_ne_zero _).2 (Int.cast_ne_zero.mpr hn)
  have aux_sym_1338 : aux_sym_9748 (v (n : L)) = 0 := by
    rw [← e]
    exact aux_sym_6589.2 (n : ℂ)
  apply le_antisymm
  · rw [← v.map_one, iff_of_valuation_complex_lem_4 aux_sym_6589 h0 one_ne_zero, v.map_one, aux_eq_zero_lem_1390, aux_sym_1338]
  · rw [← v.map_one, iff_of_valuation_complex_lem_4 aux_sym_6589 one_ne_zero h0, v.map_one, aux_eq_zero_lem_1390, aux_sym_1338]

theorem le_of_valuation_complex_lem_2 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    (n : ℤ) : v (n : L) ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · exact (eq_of_valuation_complex_lem_4 aux_sym_6589 n hn).le

theorem poly_aeval_le_of_valuation_lem_6 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    (f : Polynomial ℤ) (x : L) (hx : v x ≤ 1) : v (Polynomial.aeval x f) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i _
  rw [zsmul_eq_mul, v.map_mul, v.map_pow]
  exact mul_le_one' (le_of_valuation_complex_lem_2 aux_sym_6589 _) (pow_le_one' hx i)

theorem poly_aeval_eq_of_valuation_lem_5 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 ℂ v) (f : Polynomial ℤ) (hf : f ≠ 0) (x : L) (hx : 1 < v x) :
    aux_sym_9748 (v (Polynomial.aeval x f)) = f.natDegree * aux_sym_9748 (v x) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have h_step_12583 : aux_sym_9748 (v x) < 0 := (iff_of_valuation_complex_lem_12 aux_sym_6589 hx0).1 hx
  set n := f.natDegree with hn
  have hlc : f.coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have h_step_41003 : (f.coeff n : L) * x ^ n ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hlc) (pow_ne_zero _ hx0)
  have aux_sym_5406 : ∀ i : ℕ, aux_sym_9748 (v (x ^ i)) = i * aux_sym_9748 (v x) := by
    intro i
    have := eq_of_valuation_lem_84 v hx0 (i : ℤ)
    rwa [zpow_natCast] at this
  have h_step_18406 : aux_sym_9748 (v ((f.coeff n : L) * x ^ n)) = n * aux_sym_9748 (v x) := by
    rw [eq_of_valuation_lem_102 v (Int.cast_ne_zero.mpr hlc) (pow_ne_zero _ hx0),
      eq_of_valuation_complex_lem_4 aux_sym_6589 _ hlc, aux_eq_zero_lem_1390, aux_sym_5406]
    ring
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ]
  have hlt : v (∑ i ∈ Finset.range n, f.coeff i • x ^ i) < v (f.coeff n • x ^ n) := by
    rw [zsmul_eq_mul]
    apply v.map_sum_lt ((v.ne_zero_iff).mpr h_step_41003)
    intro i hi
    rw [zsmul_eq_mul]
    have hi' := Finset.mem_range.mp hi
    by_cases hc : f.coeff i = 0
    · rw [hc]
      simp only [Int.cast_zero, zero_mul, v.map_zero]
      exact zero_lt_iff.mpr ((v.ne_zero_iff).mpr h_step_41003)
    · have h0 : (f.coeff i : L) * x ^ i ≠ 0 :=
        mul_ne_zero (Int.cast_ne_zero.mpr hc) (pow_ne_zero _ hx0)
      rw [← not_le, iff_of_valuation_complex_lem_4 aux_sym_6589 h_step_41003 h0, h_step_18406,
        eq_of_valuation_lem_102 v (Int.cast_ne_zero.mpr hc) (pow_ne_zero _ hx0), eq_of_valuation_complex_lem_4 aux_sym_6589 _ hc,
        aux_eq_zero_lem_1390, aux_sym_5406]
      have : (i : ℤ) < n := by exact_mod_cast hi'
      rw [not_le]
      nlinarith
  rw [v.map_add_eq_of_lt_right hlt, zsmul_eq_mul, h_step_18406]

theorem poly_coeff_le_lem_25 {K : Type} [Field K] (p0 p1 q0 aux_sym_1323 r : K) (a b : ℕ) :
    (Polynomial.C r * ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ a *
      (Polynomial.C q0 + Polynomial.C aux_sym_1323 * Polynomial.X) ^ b)).natDegree ≤ a + b ∧
    (Polynomial.C r * ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ a *
      (Polynomial.C q0 + Polynomial.C aux_sym_1323 * Polynomial.X) ^ b)).coeff (a + b) =
      r * (p1 ^ a * aux_sym_1323 ^ b) := by
  have hA : (Polynomial.C p0 + Polynomial.C p1 * Polynomial.X).natDegree ≤ 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_linear_le
  have hB : (Polynomial.C q0 + Polynomial.C aux_sym_1323 * Polynomial.X).natDegree ≤ 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_linear_le
  have aux_sym_10311 : (Polynomial.C p0 + Polynomial.C p1 * Polynomial.X).coeff 1 = p1 := by simp
  have aux_sym_519 : (Polynomial.C q0 + Polynomial.C aux_sym_1323 * Polynomial.X).coeff 1 = aux_sym_1323 := by simp
  have hAa : ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ a).natDegree ≤ a := by
    simpa using Polynomial.natDegree_pow_le_of_le a hA
  have h_step_16121 : ((Polynomial.C q0 + Polynomial.C aux_sym_1323 * Polynomial.X) ^ b).natDegree ≤ b := by
    simpa using Polynomial.natDegree_pow_le_of_le b hB
  have h_step_23517 : ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ a).coeff a = p1 ^ a := by
    simpa [aux_sym_10311] using Polynomial.coeff_pow_of_natDegree_le (m := a) hA
  have h_step_35574 : ((Polynomial.C q0 + Polynomial.C aux_sym_1323 * Polynomial.X) ^ b).coeff b = aux_sym_1323 ^ b := by
    simpa [aux_sym_519] using Polynomial.coeff_pow_of_natDegree_le (m := b) hB
  refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans
    (Polynomial.natDegree_mul_le.trans (add_le_add hAa h_step_16121)), ?_⟩
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_mul_add_eq_of_natDegree_le hAa h_step_16121, h_step_23517, h_step_35574]

theorem mvpoly_poly_le_lem_71 {K : Type} [Field K] (Φ : MvPolynomial (Fin 2) K) (D : ℕ)
    (hD : Φ.totalDegree ≤ D) (p0 p1 q0 aux_sym_1323 : K) :
    (MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
      Polynomial.C q0 + Polynomial.C aux_sym_1323 * Polynomial.X] Φ).natDegree ≤ D ∧
    (MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
      Polynomial.C q0 + Polynomial.C aux_sym_1323 * Polynomial.X] Φ).coeff D =
      MvPolynomial.eval ![p1, aux_sym_1323] (homogeneousComponent D Φ) := by
  have hsum : ∀ d : Fin 2 →₀ ℕ, (d.sum fun _ e => e) = d 0 + d 1 := by
    intro d
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  have aux_sym_4200 : MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
      Polynomial.C q0 + Polynomial.C aux_sym_1323 * Polynomial.X] Φ = ∑ d ∈ Φ.support,
      Polynomial.C (Φ.coeff d) *
        ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ d 0 *
          (Polynomial.C q0 + Polynomial.C aux_sym_1323 * Polynomial.X) ^ d 1) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Fin.prod_univ_two, Polynomial.algebraMap_eq]
  rw [aux_sym_4200]
  constructor
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro d hd
    have := MvPolynomial.le_totalDegree hd
    rw [hsum] at this
    exact (poly_coeff_le_lem_25 p0 p1 q0 aux_sym_1323 _ (d 0) (d 1)).1.trans (by omega)
  · rw [Polynomial.finsetSum_coeff, MvPolynomial.homogeneousComponent_apply, map_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    have h1 := MvPolynomial.le_totalDegree hd
    rw [hsum] at h1
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
    split_ifs with h
    · rw [← h, (poly_coeff_le_lem_25 p0 p1 q0 aux_sym_1323 _ (d 0) (d 1)).2, MvPolynomial.eval_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      exact lt_of_le_of_lt (poly_coeff_le_lem_25 p0 p1 q0 aux_sym_1323 _ (d 0) (d 1)).1 (by omega)

theorem mvpoly_poly_eq_of_complex_lem_15 (H : MvPolynomial (Fin 2) ℂ) (r : ℂ) :
    Polynomial.eval r (MvPolynomial.aeval ![1, Polynomial.X] H) = MvPolynomial.eval ![1, r] H := by
  rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  have e : (fun i => Polynomial.aeval r (![(1 : Polynomial ℂ), Polynomial.X] i)) = ![1, r] := by
    funext i
    fin_cases i <;> simp
  rw [e]
  rfl

theorem mvpoly_complex_eq_zero_of_poly_lem_9 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : AuxNs445 n c f Φ L x y) :
    ∃ aux_sym_2679 aux_sym_3415 : ℂ, MvPolynomial.eval ![aux_sym_2679, aux_sym_3415] Φ = 0 ∧ aux_sym_378 c 1 aux_sym_2679 aux_sym_3415 0 = 0 := by
  have hD : 1 ≤ Φ.totalDegree := by
    by_contra h0
    have h_step_51736 : Φ.totalDegree = 0 := by omega
    have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h_step_51736
    have hirr := hP.aux_sym_4779.1
    rw [hc] at hirr
    by_cases hz : Φ.coeff 0 = 0
    · rw [hz, map_zero] at hirr
      exact hirr.ne_zero rfl
    · exact hirr.not_isUnit ((isUnit_iff_ne_zero.mpr hz).map MvPolynomial.C)
  set H := homogeneousComponent Φ.totalDegree Φ with hH
  obtain ⟨h_step_7390, -, hcop⟩ := hP.inf (MvPolynomial.aeval ![1, Polynomial.X] H) rfl
  set t := MvPolynomial.aeval ![(1 : Polynomial ℂ), Polynomial.X] H with ht
  have h_step_473 : t ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at h_step_7390
    omega
  have key : ∃ p0 p1 q0 aux_sym_1323 : ℂ,
      (MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
        Polynomial.C q0 + Polynomial.C aux_sym_1323 * Polynomial.X] Φ).coeff Φ.totalDegree ≠ 0 ∧
      ∀ s : ℂ, aux_sym_378 c 1 (p0 + p1 * s) (q0 + aux_sym_1323 * s) 0 = 0 := by
    by_cases h2 : c 0 2 = 0
    · have h1 : c 0 1 ≠ 0 := by
        intro h1
        have hl : aux_sym_378 c 0 1 (Polynomial.X : Polynomial ℂ) 0 = 0 := by simp [aux_sym_378, h1, h2]
        have hu := hcop 0
        rw [hl, isCoprime_zero_right] at hu
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      refine ⟨-(c 0 0 : ℂ) / (c 0 1 : ℂ), 0, 0, 1, ?_, ?_⟩
      · rw [(mvpoly_poly_le_lem_71 Φ _ le_rfl _ _ _ _).2]
        have h_step_34179 := homogeneousComponent_isHomogeneous Φ.totalDegree Φ
        have h_step_46829 : H.totalDegree ≤ Φ.totalDegree := by
          by_cases h_step_8519 : H = 0
          · rw [h_step_8519, MvPolynomial.totalDegree_zero]
            exact Nat.zero_le _
          · exact (h_step_34179.totalDegree h_step_8519).le
        have := (mvpoly_poly_le_lem_71 (K := ℂ) H _ h_step_46829 1 0 0 1).2
        rw [MvPolynomial.homogeneousComponent_eq_self h_step_34179] at this
        rw [← this]
        have e : MvPolynomial.aeval ![Polynomial.C (1 : ℂ) + Polynomial.C 0 * Polynomial.X,
            Polynomial.C 0 + Polynomial.C 1 * Polynomial.X] H = t := by
          rw [ht]
          congr 1
          ext i
          fin_cases i <;> simp
        rw [e]
        have hlc := Polynomial.leadingCoeff_ne_zero.mpr h_step_473
        rwa [Polynomial.leadingCoeff, h_step_7390] at hlc
      · intro s
        have : ((c 0 1 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h1
        simp only [aux_sym_378, h2]
        field_simp
        push_cast
        ring
    · refine ⟨0, 1, -(c 0 0 : ℂ) / (c 0 2 : ℂ), -(c 0 1 : ℂ) / (c 0 2 : ℂ), ?_, ?_⟩
      · rw [(mvpoly_poly_le_lem_71 Φ _ le_rfl _ _ _ _).2]
        obtain ⟨u, w, huw⟩ := hcop 0
        intro h0
        have := congrArg (Polynomial.eval (-(c 0 1 : ℂ) / (c 0 2 : ℂ))) huw
        have h2' : ((c 0 2 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h2
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, ht, mvpoly_poly_eq_of_complex_lem_15,
          hH, h0] at this
        simp only [aux_sym_378, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_intCast,
          Polynomial.eval_X, Polynomial.eval_one, mul_zero, zero_add,
          mul_one] at this
        field_simp at this
        ring_nf at this
        simp at this
      · intro s
        have : ((c 0 2 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h2
        simp only [aux_sym_378]
        field_simp
        ring
  obtain ⟨p0, p1, q0, aux_sym_1323, aux_sym_8282, aux_sym_8385⟩ := key
  set g := MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
    Polynomial.C q0 + Polynomial.C aux_sym_1323 * Polynomial.X] Φ with hg
  have hgd : g.natDegree = Φ.totalDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (mvpoly_poly_le_lem_71 Φ _ le_rfl _ _ _ _).1 aux_sym_8282
  have hg0 : g ≠ 0 := by
    rintro h
    rw [h, Polynomial.natDegree_zero] at hgd
    omega
  obtain ⟨t0, aux_sym_9449⟩ := IsAlgClosed.exists_root g (by
    rw [Polynomial.degree_eq_natDegree hg0, hgd]
    exact_mod_cast (by omega : Φ.totalDegree ≠ 0))
  refine ⟨p0 + p1 * t0, q0 + aux_sym_1323 * t0, ?_, aux_sym_8385 t0⟩
  rw [Polynomial.IsRoot, hg, ← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply] at aux_sym_9449
  have e : (fun i => Polynomial.aeval t0 (![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
      Polynomial.C q0 + Polynomial.C aux_sym_1323 * Polynomial.X] i)) = ![p0 + p1 * t0, q0 + aux_sym_1323 * t0] := by
    funext i
    fin_cases i <;> simp
  rw [e] at aux_sym_9449
  exact aux_sym_9449

theorem poly_lt_of_mvpoly_complex_lem (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : AuxNs445 n c f Φ L x y) : 0 < f.natDegree := by
  obtain ⟨aux_sym_2679, aux_sym_3415, h1, h2⟩ := mvpoly_complex_eq_zero_of_poly_lem_9 n c f Φ x y hP
  have hx := hP.cover.2 aux_sym_2679 aux_sym_3415 h1 (Or.inr ⟨0, h2⟩)
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    exact hP.cover.1.1.ne_zero (by simp)
  by_contra h0
  have hc := Polynomial.eq_C_of_natDegree_eq_zero (by omega : f.natDegree = 0)
  rw [hc, Polynomial.aeval_C, eq_intCast, Int.cast_eq_zero] at hx
  rw [hx, map_zero] at hc
  exact aux_sym_706 hc

theorem mvpoly_poly_le_of_valuation_lem_2 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : AuxNs445 n c f Φ L x y) (E : Derivation ℂ L L)
    (hE : E x = 1) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ valuationComplexDef v ∧ v (Polynomial.aeval x f) < 1)
    (φ : L) (hφ : φ ≠ 0) (S : Finset (Valuation L Γ)) (m : Valuation L Γ → ℤ)
    (hS : ∀ v ∈ S, valuationComplexDef v) (hm : ∀ v, v ∉ S → m v = 0)
    (hreg : ∀ v, valuationComplexDef v → ∀ π : L, aux_sym_9748 (v π) = 1 → v φ ≤ v (π ^ m v * E π)) :
    2 * (Φ.totalDegree : ℤ) + ∑ v ∈ S, m v ≤ ∑ v ∈ T, (aux_sym_9748 (v (Polynomial.aeval x f)) - 1) := by
  have hL := hP.field.1
  have hxt : Transcendental ℂ x := hP.field.2.1
  have hx0 : x ≠ 0 := hxt.ne_zero
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    exact hP.cover.1.1.ne_zero (by simp)
  have aux_sym_5060 : f.map (algebraMap ℤ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int (algebraMap ℤ ℂ))).2 aux_sym_706
  have hfx : Polynomial.aeval x f ≠ 0 := by
    intro h
    apply hxt
    refine ⟨f.map (algebraMap ℤ ℂ), aux_sym_5060, ?_⟩
    rw [Polynomial.aeval_map_algebraMap]
    exact h
  have aux_sym_8921 := poly_lt_of_mvpoly_complex_lem n c f Φ x y hP
  have aux_sym_5293 : ∀ (v : Valuation L Γ) (π : L), aux_sym_9748 (v π) = 1 → π ≠ 0 := by
    rintro v π h rfl
    simp [aux_sym_9748] at h
  obtain ⟨aux_sym_4833, h_step_52480, h_step_55989, -⟩ := valuation_finset_eq_zero_of_complex_lem hL x hx0
  set P := aux_sym_4833.filter (fun v => 1 < v x) with h_step_45036
  have hP' : ∀ v, v ∈ P ↔ valuationComplexDef v ∧ 1 < v x := by
    intro v
    rw [h_step_45036, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h_step_52480 v h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_contra hn
      have h3 := h_step_55989 v h1 hn
      have h4 := (iff_of_valuation_complex_lem_12 h1.1 hx0).1 h2
      omega
  have h_step_31832 : ∀ v ∈ P, aux_sym_9748 (v x) = -1 := by
    intro v aux_sym_6589
    obtain ⟨hv1, aux_sym_3543⟩ := (hP' v).1 aux_sym_6589
    obtain ⟨π, hπ⟩ := hv1.2
    exact ((poly_aeval_eq_zero_of_valuation_lem n c f Φ x y hP E hE v hv1 π hπ).2.2 aux_sym_3543).1
  have hPf : ∀ v ∈ P, aux_sym_9748 (v (Polynomial.aeval x f)) = -(f.natDegree : ℤ) := by
    intro v aux_sym_6589
    rw [poly_aeval_eq_of_valuation_lem_5 ((hP' v).1 aux_sym_6589).1.1 f aux_sym_706 x ((hP' v).1 aux_sym_6589).2, h_step_31832 v aux_sym_6589]
    ring
  have h_step_19412 : ∀ v ∈ T, 0 < aux_sym_9748 (v (Polynomial.aeval x f)) := fun v aux_sym_6589 =>
    (iff_of_valuation_complex_lem_7 ((hT v).1 aux_sym_6589).1.1 hfx).1 ((hT v).1 aux_sym_6589).2
  have hdis : Disjoint T P := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    have := h_step_19412 v h1
    rw [hPf v h2] at this
    omega
  have hunit : ∀ v, valuationComplexDef v → v ∉ T → v ∉ P → v x ≤ 1 ∧ v (Polynomial.aeval x f) = 1 := by
    intro v aux_sym_6589 h1 h2
    have hx1 : v x ≤ 1 := not_lt.mp fun h => h2 ((hP' v).2 ⟨aux_sym_6589, h⟩)
    refine ⟨hx1, le_antisymm (poly_aeval_le_of_valuation_lem_6 aux_sym_6589.1 f x hx1) ?_⟩
    exact not_lt.mp fun h => h1 ((hT v).2 ⟨aux_sym_6589, h⟩)
  have h_step_20974 : ∀ v ∈ T ∪ P, valuationComplexDef v := by
    intro v aux_sym_6589
    rcases Finset.mem_union.mp aux_sym_6589 with h | h
    · exact ((hT v).1 h).1
    · exact ((hP' v).1 h).1
  have h_step_36914 := sum_eq_zero_of_valuation_complex_lem hL _ hfx (T ∪ P) h_step_20974 (by
    intro v aux_sym_6589 hn
    rw [Finset.mem_union, not_or] at hn
    rw [(hunit v aux_sym_6589 hn.1 hn.2).2, aux_eq_zero_lem_1390])
  have h_step_20347 : ∑ v ∈ P, aux_sym_9748 (v (Polynomial.aeval x f)) = ∑ v ∈ P, -(f.natDegree : ℤ) :=
    Finset.sum_congr rfl fun v aux_sym_6589 => by rw [hPf v aux_sym_6589]
  rw [Finset.sum_union hdis, h_step_20347] at h_step_36914
  obtain ⟨T', hT', -, hsum'⟩ := valuation_mvpoly_iff_of_complex_lem n c f Φ x y hP
  have h_step_23329 : T' = T := Finset.ext fun v => by rw [hT', hT]
  subst h_step_23329
  have h_step_55444 : ∑ v ∈ T', aux_sym_9748 (v (Polynomial.aeval x f)) = (Φ.totalDegree : ℤ) * f.natDegree := by
    have := congrArg (fun k : ℕ => (k : ℤ)) hsum'
    simp only [Nat.cast_sum, Nat.cast_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun v aux_sym_6589 => ?_
    rw [Int.toNat_of_nonneg (h_step_19412 v aux_sym_6589).le]
  have h_step_4334 : (P.card : ℤ) = Φ.totalDegree := by
    have e : ∑ v ∈ P, -(f.natDegree : ℤ) = -(f.natDegree : ℤ) * P.card := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [h_step_55444, e] at h_step_36914
    have hd : (0 : ℤ) < f.natDegree := by exact_mod_cast aux_sym_8921
    have : (f.natDegree : ℤ) * ((Φ.totalDegree : ℤ) - P.card) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · omega
    · linarith
  obtain ⟨h_step_32880, h_step_37618, h_step_54594, -⟩ := valuation_finset_eq_zero_of_complex_lem hL φ hφ
  set U := S ∪ (T' ∪ P) ∪ h_step_32880 with h_step_6651
  have hU : ∀ v ∈ U, valuationComplexDef v := by
    intro v aux_sym_6589
    rcases Finset.mem_union.mp aux_sym_6589 with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact hS v h
      · exact h_step_20974 v h
    · exact h_step_37618 v h
  have h_step_41305 := sum_eq_zero_of_valuation_complex_lem hL φ hφ U hU (fun v aux_sym_6589 hn => h_step_54594 v aux_sym_6589 fun h =>
    hn (Finset.mem_union_right _ h))
  let w : Valuation L Γ → ℤ := fun v =>
    (if v ∈ T' then 1 - aux_sym_9748 (v (Polynomial.aeval x f)) else 0) + (if v ∈ P then 2 else 0)
  have h_step_12338 : ∀ v ∈ U, m v + w v ≤ aux_sym_9748 (v φ) := by
    intro v aux_sym_6589
    have hv1 := hU v aux_sym_6589
    obtain ⟨π, hπ⟩ := hv1.2
    have hπ' := aux_sym_5293 v π hπ
    have h := hreg v hv1 π hπ
    have h_step_4308 : E π ≠ 0 := by
      intro h0
      rw [h0, mul_zero, v.map_zero, le_zero_iff, v.zero_iff] at h
      exact hφ h
    have aux_sym_8036 : π ^ m v * E π ≠ 0 := mul_ne_zero (zpow_ne_zero _ hπ') h_step_4308
    rw [iff_of_valuation_complex_lem_4 hv1.1 hφ aux_sym_8036, eq_of_valuation_lem_102 v (zpow_ne_zero _ hπ') h_step_4308,
      eq_of_valuation_lem_84 v hπ', hπ] at h
    obtain ⟨aux_sym_5369, aux_sym_4354, aux_sym_10335⟩ := poly_aeval_eq_zero_of_valuation_lem n c f Φ x y hP E hE v hv1 π hπ
    have hw : w v = aux_sym_9748 (v (E π)) := by
      by_cases h1 : v ∈ T'
      · have h2 : v ∉ P := Finset.disjoint_left.mp hdis h1
        simp only [w, h1, h2, ite_true, ite_false, add_zero]
        rw [aux_sym_5369 ((hT v).1 h1).2]
      · by_cases h2 : v ∈ P
        · simp only [w, h1, h2, ite_true, ite_false, zero_add]
          rw [(aux_sym_10335 ((hP' v).1 h2).2).2]
        · simp only [w, h1, h2, ite_false, add_zero]
          obtain ⟨hx1, hf1⟩ := hunit v hv1 h1 h2
          rw [aux_sym_4354 hx1 hf1]
    rw [hw]
    linarith
  have hsub : ∀ {A : Finset (Valuation L Γ)}, A ⊆ U → ∀ g : Valuation L Γ → ℤ,
      ∑ v ∈ U, (if v ∈ A then g v else 0) = ∑ v ∈ A, g v := by
    intro A hA g
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hA]
  have hSU : S ⊆ U := fun v h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have hTU : T' ⊆ U := fun v h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have h_step_36880 : P ⊆ U := fun v h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  have h_step_19773 : ∑ v ∈ U, m v = ∑ v ∈ S, m v := by
    symm
    apply Finset.sum_subset hSU
    intro v _ hn
    rw [hm v hn]
  have h_step_34755 : ∑ v ∈ U, w v = ∑ v ∈ T', (1 - aux_sym_9748 (v (Polynomial.aeval x f))) +
      ∑ v ∈ P, (2 : ℤ) := by
    simp only [w, Finset.sum_add_distrib]
    rw [hsub hTU, hsub h_step_36880]
  have h_step_25190 : ∑ v ∈ U, (m v + w v) ≤ ∑ v ∈ U, aux_sym_9748 (v φ) := Finset.sum_le_sum h_step_12338
  rw [Finset.sum_add_distrib, h_step_19773, h_step_34755, h_step_41305, Finset.sum_const, nsmul_eq_mul] at h_step_25190
  have aux_sym_5336 : ∑ v ∈ T', (aux_sym_9748 (v (Polynomial.aeval x f)) - 1) =
      -∑ v ∈ T', (1 - aux_sym_9748 (v (Polynomial.aeval x f))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [aux_sym_5336]
  linarith

def auxDef_8672 (n : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem aux_eq_lem_11878 (n : ℤ) : aux_sym_9748 (auxDef_8672 n) = n := by
  unfold aux_sym_9748 auxDef_8672
  rw [dif_neg WithZero.coe_ne_zero]
  simp

theorem aux_eq_lem_2820 (m n : ℤ) :
    auxDef_8672 m * auxDef_8672 n = auxDef_8672 (m + n) := by
  unfold auxDef_8672
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  show toLex (((0 : ℝ), -m) + ((0 : ℝ), -n)) = _
  simp only [Prod.mk_add_mk, add_zero]
  ring_nf

theorem aux_eq_lem_4142 : auxDef_8672 0 = 1 := by
  unfold auxDef_8672
  simp
  rfl

theorem aux_iff_lem_972 (m n : ℤ) : auxDef_8672 m ≤ auxDef_8672 n ↔ n ≤ m := by
  unfold auxDef_8672
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem aux_iff_lem_927 (m n : ℤ) : auxDef_8672 m < auxDef_8672 n ↔ n < m := by
  rw [lt_iff_not_ge, aux_iff_lem_972]
  omega

theorem aux_eq_lem_12822 (γ : Γ) (h0 : γ ≠ 0) (hl : aux_sym_6360 γ = 0) : γ = auxDef_8672 (aux_sym_9748 γ) := by
  unfold aux_sym_6360 at hl
  unfold aux_sym_9748 auxDef_8672
  rw [dif_neg h0] at hl ⊢
  rw [neg_neg]
  conv_lhs => rw [← WithZero.coe_unzero h0]
  congr 1
  have hx : ∀ q : ℝ ×ₗ ℤ, (ofLex q).1 = 0 → q = toLex ((0 : ℝ), (ofLex q).2) := by
    intro q hq
    rw [← hq]
    rfl
  exact congrArg Multiplicative.ofAdd (hx _ hl)

theorem aux_eq_zero_lem_79 : aux_sym_9748 (1 : Γ) = 0 := by
  rw [← aux_eq_lem_4142, aux_eq_lem_11878]

theorem aux_eq_zero_lem_845 : aux_sym_9748 (0 : Γ) = 0 := by
  unfold aux_sym_9748
  simp

theorem eq_of_valuation_lem_184 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 K v) {g : L} (hg : g ≠ 0) : v g = auxDef_8672 (aux_sym_9748 (v g)) :=
  aux_eq_lem_12822 _ ((Valuation.ne_zero_iff v).2 hg) (aux_sym_6589.1 g)

theorem eq_of_valuation_lem_181 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 K v) {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) :
    aux_sym_9748 (v (g * h)) = aux_sym_9748 (v g) + aux_sym_9748 (v h) := by
  rw [map_mul, eq_of_valuation_lem_184 aux_sym_6589 hg, eq_of_valuation_lem_184 aux_sym_6589 hh, aux_eq_lem_2820, aux_eq_lem_11878,
    aux_eq_lem_11878, aux_eq_lem_11878]

theorem eq_of_valuation_lem_105 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 K v) {g : L} (hg : g ≠ 0) (n : ℕ) : aux_sym_9748 (v (g ^ n)) = n * aux_sym_9748 (v g) := by
  induction n with
  | zero => simp [aux_eq_zero_lem_79]
  | succ k ih =>
    rw [pow_succ, eq_of_valuation_lem_181 aux_sym_6589 (pow_ne_zero _ hg) hg, ih]
    push_cast
    ring

theorem eq_of_valuation_lem_2 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 K v) {g : L} (hg : g ≠ 0) : aux_sym_9748 (v g⁻¹) = - aux_sym_9748 (v g) := by
  have h := eq_of_valuation_lem_181 aux_sym_6589 hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg, map_one] at h
  have h1 := aux_eq_zero_lem_79
  omega

theorem iff_of_valuation_lem_19 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 K v) {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) : v g ≤ v h ↔ aux_sym_9748 (v h) ≤ aux_sym_9748 (v g) := by
  rw [eq_of_valuation_lem_184 aux_sym_6589 hg, eq_of_valuation_lem_184 aux_sym_6589 hh, aux_iff_lem_972, aux_eq_lem_11878,
    aux_eq_lem_11878]

theorem iff_of_valuation_lem_4 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 K v) {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) : v g < v h ↔ aux_sym_9748 (v h) < aux_sym_9748 (v g) := by
  rw [eq_of_valuation_lem_184 aux_sym_6589 hg, eq_of_valuation_lem_184 aux_sym_6589 hh, aux_iff_lem_927, aux_eq_lem_11878,
    aux_eq_lem_11878]

theorem iff_of_valuation_lem_36 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 K v) {g : L} (hg : g ≠ 0) : v g ≤ 1 ↔ 0 ≤ aux_sym_9748 (v g) := by
  rw [eq_of_valuation_lem_184 aux_sym_6589 hg, ← aux_eq_lem_4142, aux_iff_lem_972, aux_eq_lem_11878]

theorem iff_of_valuation_lem_46 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 K v) {g : L} (hg : g ≠ 0) : v g < 1 ↔ 0 < aux_sym_9748 (v g) := by
  rw [eq_of_valuation_lem_184 aux_sym_6589 hg, ← aux_eq_lem_4142, aux_iff_lem_927, aux_eq_lem_11878]

theorem alg_hom_eq_of_valuation_lem_16 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 K v) {q : K} (hq : q ≠ 0) : v (algebraMap K L q) = 1 := by
  rw [eq_of_valuation_lem_184 aux_sym_6589 ((map_ne_zero _).2 hq), aux_sym_6589.2 q, aux_eq_lem_4142]

theorem alg_hom_le_of_valuation_lem_13 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 K v) (q : K) : v (algebraMap K L q) ≤ 1 := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [alg_hom_eq_of_valuation_lem_16 aux_sym_6589 hq]

theorem le_of_valuation_lem_283 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 K v) (c : ℤ) : v (c : L) ≤ 1 := by
  have h := alg_hom_le_of_valuation_lem_13 aux_sym_6589 (c : K)
  rwa [map_intCast] at h

theorem eq_of_valuation_lem_210 {K L : Type} [Field K] [Field L] [Algebra K L]
    {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 K v) {g : L} (hg : g ≠ 0) (h : aux_sym_9748 (v g) = 0) : v g = 1 := by
  rw [eq_of_valuation_lem_184 aux_sym_6589 hg, h, aux_eq_lem_4142]

theorem poly_aeval_le_of_valuation_lem_2 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 ℂ v) (P : Polynomial ℂ) {r : L} (hr : v r ≤ 1) :
    v (Polynomial.aeval r P) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply Valuation.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (alg_hom_le_of_valuation_lem_13 aux_sym_6589 _) (pow_le_one' hr i)

theorem matrix_det_ne_zero_of_sum_lem_4 (c : Fin 4 → Fin 3 → ℤ)
    (hon : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = aux_sym_378 c z x y) :
    Matrix.det (fun i j : Fin 3 => c (Fin.castSucc i) j) ≠ 0 := by
  obtain ⟨aux_sym_7014, x1, aux_sym_2778, h1⟩ := hon ![1, -1, 0, 0] (by simp [Fin.sum_univ_four])
  obtain ⟨aux_sym_619, aux_sym_9368, y2, h2⟩ := hon ![0, 1, -1, 0] (by simp [Fin.sum_univ_four])
  obtain ⟨aux_sym_2634, aux_sym_9616, h_step_28263, h3⟩ := hon ![0, 0, 1, -1] (by simp [Fin.sum_univ_four])
  let B : Matrix (Fin 3) (Fin 3) ℤ := fun i j => c (Fin.castSucc i) j
  let P : Matrix (Fin 3) (Fin 3) ℤ := fun j k => ![![aux_sym_7014, x1, aux_sym_2778], ![aux_sym_619, aux_sym_9368, y2], ![aux_sym_2634, aux_sym_9616, h_step_28263]] k j
  have h_step_35973 : B * P = !![1, 0, 0; -1, 1, 0; 0, -1, 1] := by
    ext i k
    have e1 := congrFun h1 (Fin.castSucc i)
    have e2 := congrFun h2 (Fin.castSucc i)
    have aux_sym_7858 := congrFun h3 (Fin.castSucc i)
    simp only [aux_sym_378] at e1 e2 aux_sym_7858
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases k <;>
      simp [B, P] at e1 e2 aux_sym_7858 ⊢ <;> linarith
  have aux_sym_6395 : B.det * P.det = 1 := by
    rw [← Matrix.det_mul, h_step_35973, Matrix.det_fin_three]
    simp
  intro h
  change B.det = 0 at h
  rw [h, zero_mul] at aux_sym_6395
  exact zero_ne_one aux_sym_6395

theorem ne_zero_of_sum_lem (c : Fin 4 → Fin 3 → ℤ)
    (hon : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = aux_sym_378 c z x y)
    (K : Type) [Field K] [CharZero K] (x0 aux_sym_3129 : K) : ∃ i, aux_sym_378 c 1 x0 aux_sym_3129 i ≠ 0 := by
  let B : Matrix (Fin 3) (Fin 3) ℤ := fun i j => c (Fin.castSucc i) j
  have hB : B.det ≠ 0 := matrix_det_ne_zero_of_sum_lem_4 c hon
  by_contra aux_sym_3246
  simp only [not_exists, ne_eq, not_not] at aux_sym_3246
  let aux_sym_10372 : Matrix (Fin 3) (Fin 3) K := fun i j => (c (Fin.castSucc i) j : K)
  have hBK : (Int.castRingHom K).mapMatrix B = aux_sym_10372 := by
    ext i j
    rfl
  have hK : aux_sym_10372.det ≠ 0 := by
    rw [← hBK, ← RingHom.map_det]
    simpa using hB
  have aux_sym_6589 : Matrix.mulVec aux_sym_10372 ![1, x0, aux_sym_3129] = 0 := by
    ext i
    have := aux_sym_3246 (Fin.castSucc i)
    simp only [aux_sym_378] at this
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, aux_sym_10372]
    fin_cases i <;> simpa using this
  have h0 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hK aux_sym_6589) 0
  simp at h0

theorem alg_hom_complex_eq_of_sum_lem (c : Fin 4 → Fin 3 → ℤ)
    (hon : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = aux_sym_378 c z x y)
    {L : Type} [Field L] [Algebra ℂ L] (x y g : L) (hg : g ≠ 0) (a : Fin 4 → ℂ)
    (ha : ∀ i, aux_sym_378 c 1 x y i = algebraMap ℂ L (a i) * g) : ∃ q : ℂ, x = algebraMap ℂ L q := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  let B : Matrix (Fin 3) (Fin 3) ℤ := fun i j => c (Fin.castSucc i) j
  have hB : B.det ≠ 0 := matrix_det_ne_zero_of_sum_lem_4 c hon
  let A := B.adjugate
  have hAB : A * B = B.det • (1 : Matrix (Fin 3) (Fin 3) ℤ) := Matrix.adjugate_mul B
  let u : Fin 3 → L := ![1, x, y]
  have hl : ∀ k, aux_sym_378 c 1 x y (Fin.castSucc k) = ∑ j, (B k j : L) * u j := by
    intro k
    simp [aux_sym_378, Fin.sum_univ_three, B, u]
  have h_step_50011 : ∀ r j, ∑ k, (A r k : L) * (B k j : L) = if r = j then (B.det : L) else 0 := by
    intro r j
    have e := congrFun (congrFun hAB r) j
    rw [Matrix.mul_apply] at e
    have e' := congrArg (fun z : ℤ => (z : L)) e
    simp only [Int.cast_sum, Int.cast_mul] at e'
    rw [e']
    simp [Matrix.one_apply]
  have key : ∀ r, ∑ k, (A r k : L) * aux_sym_378 c 1 x y (Fin.castSucc k) = (B.det : L) * u r := by
    intro r
    simp_rw [hl, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, h_step_50011]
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

theorem mvpoly_le_of_complex_lem_6 (Φ : MvPolynomial (Fin 2) ℂ) (hirr : Irreducible Φ) :
    1 ≤ Φ.totalDegree := by
  by_contra h
  have h0 : Φ.totalDegree = 0 := by omega
  have hC := totalDegree_eq_zero_iff_eq_C.1 h0
  rw [hC] at hirr
  by_cases hq : Φ.coeff 0 = 0
  · rw [hq, map_zero] at hirr
    exact not_irreducible_zero hirr
  · exact hirr.not_isUnit ((isUnit_iff_ne_zero.2 hq).map C)

theorem aux_eq_lem_4446 (m : Fin 2 →₀ ℕ) : m.degree = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

theorem mvpoly_coeff_ne_zero_of_poly_lem_4 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (hP : AuxNs445 n c f Φ L x y) : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  have hpos := mvpoly_le_of_complex_lem_6 Φ hP.aux_sym_4779.1
  have aux_sym_8921 := (hP.inf _ rfl).1
  have hle : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree ≤ Φ.totalDegree - 1 := by
    rw [homogeneousComponent_apply, map_sum]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    rw [Finset.mem_filter, MvPolynomial.mem_support_iff] at hm
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
    have hm1 : m 1 < Φ.totalDegree := by
      rw [aux_eq_lem_4446] at hm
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

theorem of_valuation_mvpoly_lem_2 (Φ : MvPolynomial (Fin 2) ℂ)
    (hlead : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) {L : Type} [Field L] [Algebra ℂ L]
    {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v) (x y : L) (hx : x ≠ 0) (hΦ : aeval ![x, y] Φ = 0)
    (h1 : 1 < v y) (h2 : v x < v y) : False := by
  set de := Φ.totalDegree with hde
  set ms : Fin 2 →₀ ℕ := Finsupp.single 1 de with hms
  have hy : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at h1
    exact not_lt_of_ge zero_le h1
  have h_step_55211 : aux_sym_9748 (v y) < 0 := by
    have := (iff_of_valuation_lem_4 aux_sym_6589 one_ne_zero hy).1 (by rwa [map_one])
    rwa [map_one, aux_eq_zero_lem_79] at this
  have h_step_45459 : aux_sym_9748 (v y) < aux_sym_9748 (v x) := (iff_of_valuation_lem_4 aux_sym_6589 hx hy).1 h2
  let t : (Fin 2 →₀ ℕ) → L := fun m => algebraMap ℂ L (Φ.coeff m) * (x ^ m 0 * y ^ m 1)
  have hsum : aeval ![x, y] Φ = ∑ m ∈ Φ.support, t m := by
    rw [aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [t, Fin.prod_univ_two]
  have h_step_10976 : ms ∈ Φ.support := MvPolynomial.mem_support_iff.2 hlead
  have aux_sym_1338 : ∀ m, Φ.coeff m ≠ 0 →
      t m ≠ 0 ∧ aux_sym_9748 (v (t m)) = m 0 * aux_sym_9748 (v x) + m 1 * aux_sym_9748 (v y) := by
    intro m hm
    have aux_sym_8036 : algebraMap ℂ L (Φ.coeff m) ≠ 0 := (map_ne_zero _).2 hm
    have h0 : aux_sym_9748 (v (algebraMap ℂ L (Φ.coeff m))) = 0 := aux_sym_6589.2 (Φ.coeff m)
    have hxy : x ^ m 0 * y ^ m 1 ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)
    refine ⟨mul_ne_zero aux_sym_8036 hxy, ?_⟩
    rw [eq_of_valuation_lem_181 aux_sym_6589 aux_sym_8036 hxy, eq_of_valuation_lem_181 aux_sym_6589 (pow_ne_zero _ hx) (pow_ne_zero _ hy),
      eq_of_valuation_lem_105 aux_sym_6589 hx, eq_of_valuation_lem_105 aux_sym_6589 hy, h0, zero_add]
  obtain ⟨aux_sym_1982, hto⟩ := aux_sym_1338 ms (MvPolynomial.mem_support_iff.1 h_step_10976)
  have hlt : v (∑ m ∈ Φ.support.erase ms, t m) < v (t ms) := by
    apply Valuation.map_sum_lt _ ((Valuation.ne_zero_iff v).2 aux_sym_1982)
    intro m hm
    rw [Finset.mem_erase, MvPolynomial.mem_support_iff] at hm
    obtain ⟨hmn, hmo⟩ := aux_sym_1338 m hm.2
    rw [iff_of_valuation_lem_4 aux_sym_6589 hmn aux_sym_1982, hto, hmo]
    have aux_sym_4448 : m 0 + m 1 ≤ de := by
      have := le_totalDegree (MvPolynomial.mem_support_iff.2 hm.2)
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
    have h_step_13757 : ((m 0 : ℕ) : ℤ) + (m 1 : ℕ) ≤ (de : ℤ) := by exact_mod_cast aux_sym_4448
    have e1 : ((ms 0 : ℕ) : ℤ) = 0 := by simp [ms]
    have e2 : ((ms 1 : ℕ) : ℤ) = de := by simp [ms]
    rw [e1, e2]
    by_cases h0 : m 0 = 0
    · have h_step_48525 : m 1 < de := by
        by_contra hc
        apply hm.1
        ext i
        fin_cases i <;> simp [ms] <;> omega
      have h_step_16367 : ((m 1 : ℕ) : ℤ) < de := by exact_mod_cast h_step_48525
      rw [h0]
      push_cast
      nlinarith
    · have h_step_51736 : (1 : ℤ) ≤ ((m 0 : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
      nlinarith [mul_le_mul_of_nonneg_left h_step_45459.le (by omega : (0 : ℤ) ≤ ((m 0 : ℕ) : ℤ)),
        mul_nonneg (by omega : (0 : ℤ) ≤ (de : ℤ)     - (m 0 : ℕ) - (m 1 : ℕ))
          (by omega : (0 : ℤ) ≤ - aux_sym_9748 (v y))]
  have aux_sym_10642 : v (aeval ![x, y] Φ) = v (t ms) := by
    rw [hsum, ← Finset.add_sum_erase _ _ h_step_10976, Valuation.map_add_eq_of_lt_left _ hlt]
  rw [hΦ, map_zero] at aux_sym_10642
  exact (Valuation.ne_zero_iff v).2 aux_sym_1982 aux_sym_10642.symm

theorem mvpoly_poly_lt_of_valuation_lem (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L]
    {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v) (x y : L) (hΦ : aeval ![x, y] Φ = 0) (hx : x ≠ 0)
    (hs : v x⁻¹ < 1) (hr : v (y / x) ≤ 1) :
    v (Polynomial.aeval (y / x)
      (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ)) < 1 := by
  set de := Φ.totalDegree with hde
  set r := y / x with h_step_19755
  have hy : y = r * x := by rw [h_step_19755]; field_simp
  set T : (Fin 2 →₀ ℕ) → L :=
    fun m => algebraMap ℂ L (Φ.coeff m) * r ^ (m 1) * x⁻¹ ^ (de - (m 0 + m 1)) with hT
  have aux_sym_8921 : ∀ m ∈ Φ.support, m 0 + m 1 ≤ de := by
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
    have h := aux_sym_8921 m hm
    obtain ⟨k, hk⟩ : ∃ k, de = m 0 + m 1 + k := ⟨de - (m 0 + m 1), by omega⟩
    rw [hk, show m 0 + m 1 + k - (m 0 + m 1) = k by omega, hy, mul_pow, inv_pow]
    field_simp
    ring
  have h_step_1239 : ∑ m ∈ Φ.support, T m = 0 :=
    (mul_eq_zero.1 hsum).resolve_left (pow_ne_zero _ hx)
  have htop : Polynomial.aeval r
      (aeval ![1, Polynomial.X] (homogeneousComponent de Φ) : Polynomial ℂ) =
      ∑ m ∈ Φ.support with m.degree = de, T m := by
    rw [homogeneousComponent_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have aux_sym_3668 : m 0 + m 1 = de := by
      have := (Finset.mem_filter.1 hm).2
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using this
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [hT, aux_sym_3668, Nat.sub_self, pow_zero, mul_one]
    simp
  have h_step_12352 : v (∑ m ∈ Φ.support with ¬ m.degree = de, T m) < 1 := by
    apply Valuation.map_sum_lt v one_ne_zero
    intro m hm
    obtain ⟨hm1, aux_sym_3668⟩ := Finset.mem_filter.1 hm
    have hlt : m 0 + m 1 < de := by
      have h := aux_sym_8921 m hm1
      have : m.degree = m 0 + m 1 := by simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
      omega
    simp only [hT, map_mul, map_pow]
    have h1 : v (algebraMap ℂ L (Φ.coeff m)) * v r ^ (m 1) ≤ 1 :=
      mul_le_one' (alg_hom_le_of_valuation_lem_13 aux_sym_6589 _) (pow_le_one' hr _)
    have h2 : v x⁻¹ ^ (de - (m 0 + m 1)) < 1 := pow_lt_one' hs (by omega)
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) h2
  have hsplit := Finset.sum_filter_add_sum_filter_not Φ.support (fun m => m.degree = de) T
  rw [h_step_1239, ← htop] at hsplit
  rw [eq_neg_of_add_eq_zero_left hsplit, Valuation.map_neg]
  exact h_step_12352

theorem eq_of_valuation_mvpoly_lem_3 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (hP : AuxNs445 n c f Φ L x y) {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v) (hx : 1 < v x) :
    ∀ j, v (aux_sym_378 c 1 x y j) = v x := by
  have hΦ := hP.field.2.2.2.1
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hxo : aux_sym_9748 (v x) < 0 :=
    lt_of_not_ge fun h => (not_le.2 hx) ((iff_of_valuation_lem_36 aux_sym_6589 hx0).2 h)
  have hs : v x⁻¹ < 1 := (iff_of_valuation_lem_46 aux_sym_6589 (inv_ne_zero hx0)).2 (by
    rw [eq_of_valuation_lem_2 aux_sym_6589 hx0]
    omega)
  have hyx : v y ≤ v x := by
    by_contra h
    push Not at h
    exact of_valuation_mvpoly_lem_2 Φ (mvpoly_coeff_ne_zero_of_poly_lem_4 n c f Φ x y hP) aux_sym_6589 x y hx0 hΦ (lt_trans hx h) h
  have hr : v (y / x) ≤ 1 := by
    by_cases hy0 : y = 0
    · simp [hy0]
    rw [div_eq_mul_inv, iff_of_valuation_lem_36 aux_sym_6589 (mul_ne_zero hy0 (inv_ne_zero hx0)),
      eq_of_valuation_lem_181 aux_sym_6589 hy0 (inv_ne_zero hx0), eq_of_valuation_lem_2 aux_sym_6589 hx0]
    have := (iff_of_valuation_lem_19 aux_sym_6589 hy0 hx0).1 hyx
    omega
  intro j
  have htop := mvpoly_poly_lt_of_valuation_lem Φ aux_sym_6589 x y hΦ hx0 hs hr
  obtain ⟨A, B, hAB⟩ := (hP.inf _ rfl).2.2 j
  have he := congrArg (Polynomial.aeval (y / x)) hAB
  simp only [map_add, map_mul, map_one] at he
  have hl : Polynomial.aeval (y / x) (aux_sym_378 c (0 : Polynomial ℂ) 1 Polynomial.X j) =
      (c j 1 : L) + (c j 2 : L) * (y / x) := by
    simp [aux_sym_378]
  rw [hl] at he
  set l := (c j 1 : L) + (c j 2 : L) * (y / x) with h_step_249
  have hA := poly_aeval_le_of_valuation_lem_2 aux_sym_6589 A hr
  have hB := poly_aeval_le_of_valuation_lem_2 aux_sym_6589 B hr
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
  have aux_sym_2961 : v l ≤ 1 := by
    rw [h_step_249]
    apply Valuation.map_add_le v (le_of_valuation_lem_283 aux_sym_6589 _)
    rw [map_mul]
    exact mul_le_one' (le_of_valuation_lem_283 aux_sym_6589 _) hr
  have hlv : v l = 1 := by
    refine le_antisymm aux_sym_2961 ?_
    rw [map_mul] at h2
    calc (1 : Γ) = v (Polynomial.aeval (y / x) B) * v l := h2.symm
      _ ≤ v l := mul_le_of_le_one_left' hB
  have aux_sym_8385 : aux_sym_378 c 1 x y j = x * (l + (c j 0 : L) * x⁻¹) := by
    simp only [aux_sym_378, h_step_249]
    field_simp
    ring
  rw [aux_sym_8385, map_mul, Valuation.map_add_eq_of_lt_left, hlv, mul_one]
  rw [hlv, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (le_of_valuation_lem_283 aux_sym_6589 _)) hs

theorem mvpoly_poly_eq_of_ring_hom_lem_2 {A : Type} [CommRing A] (φ : MvPolynomial (Fin 2) ℂ →+* A)
    (f : Polynomial ℤ) :
    φ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) = Polynomial.aeval (φ (X 0)) f :=
  (Polynomial.aeval_algHom_apply φ.toIntAlgHom (X 0) f).symm

theorem poly_aeval_le_of_valuation_lem_11 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (hP : AuxNs445 n c f Φ L x y) (v : Valuation L Γ) (aux_sym_6589 : valuationComplexDef v) (hx : v x ≤ 1) :
    (∀ i, v (aux_sym_378 c 1 x y i) ≤ 1) ∧ (∃ j, v (aux_sym_378 c 1 x y j) = 1) ∧
      (∀ i, v (aux_sym_378 c 1 x y i) < 1 → v (Polynomial.aeval x f) < 1) := by
  have aux_sym_7039 : aux_sym_9762 ℂ v := aux_sym_6589.1
  have hx0 : x ≠ 0 := fun h => hP.field.2.1 (h ▸ isAlgebraic_zero)
  have hy : v y ≤ 1 := by
    by_contra hy
    replace hy := not_le.1 hy
    exact of_valuation_mvpoly_lem_2 Φ (mvpoly_coeff_ne_zero_of_poly_lem_4 n c f Φ x y hP) aux_sym_7039 x y hx0 hP.field.2.2.2.1 hy
      (lt_of_le_of_lt hx hy)
  have hle : ∀ i, v (aux_sym_378 c 1 x y i) ≤ 1 := by
    intro i
    unfold aux_sym_378
    refine v.map_add_le (v.map_add_le ?_ ?_) ?_
    · rw [mul_one]; exact le_of_valuation_lem_283 aux_sym_7039 _
    · rw [map_mul]; exact mul_le_one' (le_of_valuation_lem_283 aux_sym_7039 _) hx
    · rw [map_mul]; exact mul_le_one' (le_of_valuation_lem_283 aux_sym_7039 _) hy
  obtain ⟨x0, aux_sym_3129, hE⟩ := mvpoly_complex_iff_of_valuation_lem hP.field.1 v aux_sym_6589 x y hx hy
  have aux_sym_8385 : ∀ i, v (aux_sym_378 c 1 x y i) < 1 ↔ aux_sym_378 c 1 x0 aux_sym_3129 i = 0 := by
    intro i
    have h := hE (C (c i 0 : ℂ) + C (c i 1 : ℂ) * X 0 + C (c i 2 : ℂ) * X 1)
    simpa [aux_sym_378] using h
  have h_step_6692 : eval ![x0, aux_sym_3129] Φ = 0 := by
    have h := (hE Φ).1
    rw [hP.field.2.2.2.1, map_zero] at h
    exact h zero_lt_one
  have h_step_29554 : aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) =
      Polynomial.aeval x f := by
    have h := mvpoly_poly_eq_of_ring_hom_lem_2 (aeval ![x, y] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom f
    simpa using h
  have hfC : eval ![x0, aux_sym_3129] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) =
      Polynomial.aeval x0 f := by
    have h := mvpoly_poly_eq_of_ring_hom_lem_2 (eval ![x0, aux_sym_3129]) f
    simpa using h
  refine ⟨hle, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := ne_zero_of_sum_lem c hP.aux_sym_1139 ℂ x0 aux_sym_3129
    exact ⟨j, le_antisymm (hle j) (not_lt.1 fun h => hj ((aux_sym_8385 j).1 h))⟩
  · intro i hi
    have h0 : Polynomial.aeval x0 f = 0 := hP.cover.2 x0 aux_sym_3129 h_step_6692 (Or.inr ⟨i, (aux_sym_8385 i).1 hi⟩)
    have h := (hE (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f)).2
    rw [hfC, h_step_29554] at h
    exact h h0

theorem complex_eq_zero_of_valuation_mvpoly_lem (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : AuxNs445 n c f Φ L x y) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ valuationComplexDef v ∧ v (Polynomial.aeval x f) < 1) :
    (∀ v, valuationComplexDef v → ∀ i, 1 ≤ aux_sym_61 v (aux_sym_378 c 1 x y) i →
      v ∈ T ∧ aux_sym_61 v (aux_sym_378 c 1 x y) i = aux_sym_9748 (v (aux_sym_378 c 1 x y i))) ∧
    (¬ auxDef_14074 ℂ (aux_sym_378 c 1 x y) (fun _ e => e = 0 ∨ 7 ≤ e) →
      ∃ v ∈ T, ∃ i, 1 ≤ aux_sym_9748 (v (aux_sym_378 c 1 x y i)) ∧ aux_sym_9748 (v (aux_sym_378 c 1 x y i)) ≤ 6) ∧
    ∃ i j, Transcendental ℂ (aux_sym_378 c 1 x y i / aux_sym_378 c 1 x y j) := by
  have h_step_16375 := hP.field
  have hx0 : x ≠ 0 := fun h => h_step_16375.2.1 (h ▸ isAlgebraic_zero)
  have aux_sym_8036 : ∀ i, aux_sym_378 c 1 x y i ≠ 0 := h_step_16375.2.2.2.2.2.1
  have hnA : ∀ v : Valuation L Γ, ∃ j, aux_sym_4 v (aux_sym_378 c 1 x y) = v (aux_sym_378 c 1 x y j) := by
    intro v
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v (aux_sym_378 c 1 x y i))
    exact ⟨j, hj⟩
  have h_step_52772 : ∀ v : Valuation L Γ, aux_sym_9762 ℂ v → ∀ i, 1 < v x → aux_sym_61 v (aux_sym_378 c 1 x y) i = 0 := by
    intro v aux_sym_6589 i hx
    have h := eq_of_valuation_mvpoly_lem_3 n c f Φ x y hP aux_sym_6589 hx
    obtain ⟨j, hj⟩ := hnA v
    unfold aux_sym_61
    rw [hj, h i, h j, sub_self]
  have aux_sym_3753 : ∀ v : Valuation L Γ, (∀ i, v (aux_sym_378 c 1 x y i) ≤ 1) →
      (∃ j, v (aux_sym_378 c 1 x y j) = 1) → aux_sym_4 v (aux_sym_378 c 1 x y) = 1 := by
    intro v hle ⟨j, hj⟩
    refine le_antisymm (Finset.sup_le fun i _ => hle i) ?_
    rw [← hj]
    exact Finset.le_sup (f := fun i => v (aux_sym_378 c 1 x y i)) (Finset.mem_univ j)
  have hfo : ∀ v, valuationComplexDef v → v x ≤ 1 → ∀ i,
      aux_sym_61 v (aux_sym_378 c 1 x y) i = aux_sym_9748 (v (aux_sym_378 c 1 x y i)) ∧ 0 ≤ aux_sym_9748 (v (aux_sym_378 c 1 x y i)) ∧
        (1 ≤ aux_sym_9748 (v (aux_sym_378 c 1 x y i)) → v ∈ T) := by
    intro v aux_sym_6589 hx i
    obtain ⟨hle, hj, hf⟩ := poly_aeval_le_of_valuation_lem_11 n c f Φ x y hP v aux_sym_6589 hx
    refine ⟨?_, (iff_of_valuation_lem_36 aux_sym_6589.1 (aux_sym_8036 i)).1 (hle i), fun h1 =>
      (hT v).2 ⟨aux_sym_6589, hf i ((iff_of_valuation_lem_46 aux_sym_6589.1 (aux_sym_8036 i)).2 (by omega))⟩⟩
    unfold aux_sym_61
    rw [aux_sym_3753 v hle hj, aux_eq_zero_lem_79, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro v aux_sym_6589 i hi
    by_cases hx : v x ≤ 1
    · obtain ⟨h1, -, h3⟩ := hfo v aux_sym_6589 hx i
      exact ⟨h3 (by omega), h1⟩
    · have := h_step_52772 v aux_sym_6589.1 i (not_le.1 hx)
      omega
  · intro hW
    simp only [auxDef_14074, not_forall, not_or, not_le] at hW
    obtain ⟨v, aux_sym_6589, ht, i, aux_sym_8999, h_step_48736⟩ := hW
    have hnp : valuationComplexDef v := ⟨aux_sym_6589, ht⟩
    by_cases hx : v x ≤ 1
    · obtain ⟨h1, h2, h3⟩ := hfo v hnp hx i
      rw [h1] at aux_sym_8999 h_step_48736
      exact ⟨v, h3 (by omega), i, by omega, by omega⟩
    · have := h_step_52772 v aux_sym_6589 i (not_le.1 hx)
      omega
  · by_contra hno
    simp only [not_exists] at hno
    have ha : ∀ i, ∃ a : ℂ, aux_sym_378 c 1 x y i = algebraMap ℂ L a * aux_sym_378 c 1 x y 0 := by
      intro i
      have aux_sym_8854 : IsAlgebraic ℂ (aux_sym_378 c 1 x y i / aux_sym_378 c 1 x y 0) := by
        have h := hno i 0
        unfold Transcendental at h
        exact not_not.1 h
      obtain ⟨a, ha⟩ := h_step_16375.1.2 _ aux_sym_8854
      exact ⟨a, by rw [ha, div_mul_cancel₀ _ (aux_sym_8036 0)]⟩
    choose a ha using ha
    obtain ⟨q, hq⟩ := alg_hom_complex_eq_of_sum_lem c hP.aux_sym_1139 x y _ (aux_sym_8036 0) a ha
    exact h_step_16375.2.1 (hq ▸ isAlgebraic_algebraMap q)

theorem poly_aeval_mem_of_alg_hom_lem {L : Type} [Field L] [Algebra ℂ L] (O : ValuationSubring L)
    (hO : ∀ c : ℂ, algebraMap ℂ L c ∈ O) (q : Polynomial ℂ) {x : L} (hx : x ∈ O) :
    Polynomial.aeval x q ∈ O := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    exact mul_mem (hO c) (pow_mem hx n)

theorem aux_mem_lem_2208 {L : Type} [Field L] (O : ValuationSubring L) {x : L}
    (hx : x ^ 2 ∈ O) : x ∈ O := by
  rcases O.mem_or_inv_mem x with h | h
  · exact h
  · by_cases h0 : x = 0
    · rw [h0]; exact zero_mem O
    · have : x = x ^ 2 * x⁻¹ := by field_simp
      rw [this]; exact mul_mem hx h

theorem aux_lt_lem_1177 {L : Type} [Field L] (O : ValuationSubring L) {x : L} (hx : x ∈ O)
    (hx' : x⁻¹ ∉ O) : O.valuation x < 1 := by
  rw [← O.valuation_le_one_iff] at hx hx'
  rw [map_inv₀] at hx'
  refine lt_of_le_of_ne hx fun h => hx' ?_
  rw [h, inv_one]

theorem aux_eq_lem_14179 {L : Type} [Field L] (O : ValuationSubring L) {x : L} (hx0 : x ≠ 0)
    (hx : x ∈ O) (hx' : x⁻¹ ∈ O) : O.valuation x = 1 := by
  rw [← O.valuation_le_one_iff] at hx hx'
  have h1 : (1 : O.ValueGroup) = O.valuation x⁻¹ * O.valuation x := by
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  refine le_antisymm hx ?_
  calc (1 : O.ValueGroup) = O.valuation x⁻¹ * O.valuation x := h1
    _ ≤ 1 * O.valuation x := mul_le_mul_left hx' _
    _ = O.valuation x := one_mul _

theorem poly_alg_hom_eq_lem_17 {L : Type} [Field L] [Algebra ℂ L] (p : Polynomial ℂ)
    (aux_sym_8921 : p.natDegree = 3) (x : L) :
    Polynomial.aeval x p = algebraMap ℂ L (p.coeff 0) + algebraMap ℂ L (p.coeff 1) * x +
      algebraMap ℂ L (p.coeff 2) * x ^ 2 + algebraMap ℂ L (p.coeff 3) * x ^ 3 ∧
    Polynomial.aeval x (Polynomial.derivative p) = algebraMap ℂ L (p.coeff 1) +
      2 * algebraMap ℂ L (p.coeff 2) * x + 3 * algebraMap ℂ L (p.coeff 3) * x ^ 2 := by
  have hp : p = ∑ i ∈ Finset.range 4, Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow, aux_sym_8921]
  constructor
  · conv_lhs => rw [hp]
    simp [Finset.sum_range_succ]
  · conv_lhs => rw [hp]
    have h2 : (algebraMap ℂ L) 2 = 2 := map_ofNat _ 2
    simp [Finset.sum_range_succ]
    linear_combination (x ^ 2 * algebraMap ℂ L (p.coeff 3)) * h2

theorem kaehler_complex_eq_of_poly_lem {L : Type} [Field L] [Algebra ℂ L] (p : Polynomial ℂ) (t z : L)
    (hp : Squarefree p) (aux_sym_8921 : p.natDegree = 3) (hz : z ≠ 0)
    (h_step_2415 : z ^ 2 = Polynomial.aeval t p)
    (hK : (2 * z) • KaehlerDifferential.D ℂ L z =
      Polynomial.aeval t (Polynomial.derivative p) • KaehlerDifferential.D ℂ L t)
    (O : ValuationSubring L) (hO : ∀ c : ℂ, algebraMap ℂ L c ∈ O) :
    ∃ c ∈ O, ∃ u ∈ O, z⁻¹ • KaehlerDifferential.D ℂ L t = c • KaehlerDifferential.D ℂ L u := by
  have hmem : ∀ x, x ∈ O ↔ O.valuation x ≤ 1 := fun x => (O.valuation_le_one_iff x).symm
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have h2 : (2 : L) ∈ O := by have h := hO 2; rwa [map_ofNat] at h
  have h_step_41701 : (2 : L) ≠ 0 := two_ne_zero
  set P' := Polynomial.aeval t (Polynomial.derivative p) with hP'
  by_cases ht : t ∈ O
  · have h_step_27609 : z ∈ O := aux_mem_lem_2208 O (h_step_2415 ▸ poly_aeval_mem_of_alg_hom_lem O hO p ht)
    by_cases hzi : z⁻¹ ∈ O
    · exact ⟨z⁻¹, hzi, t, ht, rfl⟩
    have h_step_27208 := aux_lt_lem_1177 O h_step_27609 hzi
    obtain ⟨a, b, hab⟩ : IsCoprime p (Polynomial.derivative p) :=
      PerfectField.separable_iff_squarefree.mpr hp
    have aux_sym_398 := congrArg (Polynomial.aeval t) hab
    simp only [map_add, map_mul, map_one] at aux_sym_398
    rw [← h_step_2415, ← hP'] at aux_sym_398
    have ha := (hmem _).1 (poly_aeval_mem_of_alg_hom_lem O hO a ht)
    have hb := (hmem _).1 (poly_aeval_mem_of_alg_hom_lem O hO b ht)
    have h_step_19952 := (hmem _).1 (poly_aeval_mem_of_alg_hom_lem O hO (Polynomial.derivative p) ht)
    have hv1 : O.valuation P' = 1 := by
      by_contra aux_sym_8036
      have hlt : O.valuation P' < 1 := lt_of_le_of_ne h_step_19952 aux_sym_8036
      have h1 : O.valuation (Polynomial.aeval t a * z ^ 2) < 1 := by
        rw [map_mul, map_pow]
        calc _ ≤ 1 * O.valuation z ^ 2 := mul_le_mul_left ha _
          _ < 1 := by rw [one_mul]; exact pow_lt_one' h_step_27208 two_ne_zero
      have h2 : O.valuation (Polynomial.aeval t b * P') < 1 := by
        rw [map_mul]
        calc _ ≤ 1 * O.valuation P' := mul_le_mul_left hb _
          _ < 1 := by rw [one_mul]; exact hlt
      have := O.valuation.map_add_lt h1 h2
      rw [aux_sym_398, map_one] at this
      exact lt_irrefl _ this
    have h_step_52263 : P' ≠ 0 := by intro h; rw [h, map_zero] at hv1; exact zero_ne_one hv1
    refine ⟨2 * P'⁻¹, mul_mem h2 ?_, z, h_step_27609, ?_⟩
    · rw [hmem, map_inv₀, hv1, inv_one]
    · have e : (2 * P'⁻¹) • KaehlerDifferential.D ℂ L z =
          (z⁻¹ * P'⁻¹) • ((2 * z) • KaehlerDifferential.D ℂ L z) := by
        rw [smul_smul]; congr 1; field_simp
      rw [e, hK, smul_smul]; congr 1; field_simp
  ·
    have hti : t⁻¹ ∈ O := (O.mem_or_inv_mem t).resolve_left ht
    have aux_sym_9449 : t ≠ 0 := by rintro rfl; exact ht (zero_mem O)
    have hvs : O.valuation t⁻¹ < 1 := aux_lt_lem_1177 O hti (by rwa [inv_inv])
    have hp0 : p ≠ 0 := by rintro rfl; simp at aux_sym_8921
    have hc3 : p.coeff 3 ≠ 0 := by
      rw [← aux_sym_8921]; exact Polynomial.leadingCoeff_ne_zero.mpr hp0
    obtain ⟨aux_sym_4200, h_step_5570⟩ := poly_alg_hom_eq_lem_17 (L := L) p aux_sym_8921 t
    set a0 := algebraMap ℂ L (p.coeff 0)
    set a1 := algebraMap ℂ L (p.coeff 1)
    set a2 := algebraMap ℂ L (p.coeff 2)
    set a3 := algebraMap ℂ L (p.coeff 3) with aux_sym_8664
    set s := t⁻¹ with hs
    have h_step_38136 : O.valuation a3 = 1 := by
      refine aux_eq_lem_14179 O ?_ (hO _) ?_
      · rw [aux_sym_8664]; exact (map_ne_zero _).mpr hc3
      · rw [aux_sym_8664, ← map_inv₀]; exact hO _
    have h_step_41736 : ∀ w ∈ O, O.valuation (s * w) < 1 := by
      intro w hw
      rw [map_mul, mul_comm]
      calc _ ≤ 1 * O.valuation s := mul_le_mul_left ((hmem _).1 hw) _
        _ < 1 := by rw [one_mul]; exact hvs
    have hi : ∀ i, algebraMap ℂ L (p.coeff i) ∈ O := fun i => hO _
    set A := a3 + s * (a2 + s * (a1 + s * a0)) with hA
    set B := -a3 + s * (s * (a1 + s * (2 * a0))) with hB
    have h_step_3190 : O.valuation A = 1 := by
      rw [hA, O.valuation.map_add_eq_of_lt_left, h_step_38136]
      rw [h_step_38136]; refine h_step_41736 _ (add_mem (hi 2) (mul_mem hti (add_mem (hi 1)
        (mul_mem hti (hi 0)))))
    have h_step_47838 : O.valuation B = 1 := by
      rw [hB, O.valuation.map_add_eq_of_lt_left, O.valuation.map_neg, h_step_38136]
      rw [O.valuation.map_neg, h_step_38136]; refine h_step_41736 _ (mul_mem hti (add_mem (hi 1)
        (mul_mem hti (mul_mem h2 (hi 0)))))
    have h_step_37854 : A ≠ 0 := by intro h; rw [h, map_zero] at h_step_3190; exact zero_ne_one h_step_3190
    have hB0 : B ≠ 0 := by intro h; rw [h, map_zero] at h_step_47838; exact zero_ne_one h_step_47838
    have h_step_51209 : A⁻¹ ∈ O := by rw [hmem, map_inv₀, h_step_3190, inv_one]
    have hBi : B⁻¹ ∈ O := by rw [hmem, map_inv₀, h_step_47838, inv_one]
    have h_step_19002 : z ^ 2 = t ^ 3 * A := by
      rw [h_step_2415, aux_sym_4200, hA, hs]; field_simp; ring
    have hQ : 2 * z ^ 2 - t * P' = t ^ 3 * B := by
      rw [h_step_2415, aux_sym_4200, hP', h_step_5570, hB, hs]; field_simp; ring
    have hu : t * z⁻¹ ∈ O := by
      apply aux_mem_lem_2208
      have : (t * z⁻¹) ^ 2 = s * A⁻¹ := by
        rw [hs, mul_pow, inv_pow, h_step_19002]; field_simp
      rw [this]; exact mul_mem hti h_step_51209
    refine ⟨2 * A * B⁻¹, mul_mem (mul_mem h2 (add_mem (hi 3) (mul_mem hti
      (add_mem (hi 2) (mul_mem hti (add_mem (hi 1) (mul_mem hti (hi 0)))))))) hBi,
      t * z⁻¹, hu, ?_⟩
    have hDz : KaehlerDifferential.D ℂ L z = ((2 * z)⁻¹ * P') • KaehlerDifferential.D ℂ L t := by
      rw [← smul_smul, ← hK, smul_smul, inv_mul_cancel₀ (mul_ne_zero h_step_41701 hz), one_smul]
    rw [Derivation.leibniz, Derivation.leibniz_inv, hDz, smul_smul, smul_smul, ← add_smul,
      smul_smul]
    congr 1
    have htP : t * P' = 2 * (t ^ 3 * A) - t ^ 3 * B := by rw [← hQ, h_step_19002]; ring
    have hw : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    have h_step_45557 : B * B⁻¹ = 1 := mul_inv_cancel₀ hB0
    have key : 2 * A * B⁻¹ * (z⁻¹ - t * P' * z⁻¹ ^ 3 / 2) = z⁻¹ := by
      linear_combination (-A * B⁻¹ * z⁻¹ ^ 3) * htP + (2 * A * B⁻¹ * z⁻¹ ^ 3 - z⁻¹ ^ 3) * h_step_19002 +
        (t ^ 3 * A * z⁻¹ ^ 3) * h_step_45557 + (1 - 2 * A * B⁻¹) * z⁻¹ * (z * z⁻¹ + 1) * hw
    linear_combination -key

theorem complex_of_poly_lem_3 {L : Type} [Field L] [Algebra ℂ L] {p : Polynomial ℂ} {t z : L}
    (hD : AuxNs284 p t z) : AuxNs699 ℂ L := by
  refine ⟨⟨t, hD.1, FiniteDimensional.of_finrank_pos (by rw [hD.2.2.2]; norm_num)⟩, fun x hx => ?_⟩
  have : FiniteDimensional ℂ ℂ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := ℂ⟮x⟯)).2
    (IntermediateField.AdjoinSimple.gen ℂ x)
  refine ⟨c, ?_⟩
  rw [IsScalarTower.algebraMap_apply ℂ ℂ⟮x⟯ L, hc, IntermediateField.AdjoinSimple.algebraMap_gen]

theorem kaehler_complex_ne_zero_of_poly_lem {L : Type} [Field L] [Algebra ℂ L] (p : Polynomial ℂ) (t z : L)
    (hp : Squarefree p) (aux_sym_8921 : p.natDegree = 3) (hD : AuxNs284 p t z) :
    z⁻¹ • KaehlerDifferential.D ℂ L t ∈ aux_decl_512 ℂ L ∧ z⁻¹ • KaehlerDifferential.D ℂ L t ≠ 0 := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at aux_sym_8921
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
  · rw [aux_decl_512, Submodule.mem_iInf]
    intro O
    rw [Submodule.mem_iInf]
    intro hO
    apply Submodule.subset_span
    obtain ⟨c, hc, u, hu, h⟩ := kaehler_complex_eq_of_poly_lem p t z hp aux_sym_8921 hz hD.2.2.1 hK O hO
    exact ⟨c, hc, u, hu, h⟩
  · obtain ⟨E, hE⟩ := (valuation_derivation_le_lem (complex_of_poly_lem_3 hD) t hD.1).1
    intro h0
    have := congrArg E.liftKaehlerDifferential h0
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, hE, map_zero, smul_eq_mul,
      mul_one] at this
    exact hz (inv_eq_zero.mp this)

def auxDef_7334 (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem aux_eq_lem_4929 (γ : Γ) (h0 : γ ≠ 0) (hl : aux_sym_6360 γ = 0) :
    γ = auxDef_7334 (-aux_sym_9748 γ) := by
  unfold aux_sym_6360 at hl
  unfold aux_sym_9748 auxDef_7334
  rw [dif_neg h0] at hl ⊢
  conv_lhs => rw [← WithZero.coe_unzero h0]
  congr 1
  rw [neg_neg, ← hl]
  simp

theorem aux_iff_lem_1287 (k l : ℤ) : auxDef_7334 k ≤ auxDef_7334 l ↔ k ≤ l := by
  unfold auxDef_7334
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem aux_eq_lem_13251 (k l : ℤ) :
    auxDef_7334 k * auxDef_7334 l = auxDef_7334 (k + l) := by
  unfold auxDef_7334
  rw [← WithZero.coe_mul, ← ofAdd_add]
  show ((Multiplicative.ofAdd (toLex ((0 : ℝ) + 0, k + l)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
    _
  rw [zero_add]

theorem aux_eq_lem_2880 : auxDef_7334 0 = 1 := rfl

theorem aux_eq_lem_11125 (k l : ℤ) (h : auxDef_7334 k = auxDef_7334 l) : k = l :=
  le_antisymm ((aux_iff_lem_1287 k l).1 h.le) ((aux_iff_lem_1287 l k).1 h.ge)

theorem mvpoly_poly_lt_of_valuation_lem_2 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : AuxNs445 n c f Φ L x y) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ valuationComplexDef v ∧ v (Polynomial.aeval x f) < 1) (hg : 2 ≤ aux_sym_2928 ℂ L) :
    2 * (Φ.totalDegree : ℤ) < ∑ v ∈ T, (aux_sym_9748 (v (Polynomial.aeval x f)) - 1) := by
  have hL := hP.field.1
  have hx := hP.field.2.1
  have hD0 := valuation_derivation_le_lem hL x hx
  obtain ⟨E, hE⟩ := hD0.1
  have hD := hD0.2 E hE
  have hg' : 2 ≤ finrank ℂ (aux_decl_512 ℂ L) := hg
  obtain ⟨aux_sym_7273, h1⟩ : ∃ aux_sym_7273 : aux_decl_512 ℂ L, aux_sym_7273 ≠ 0 := by
    by_contra h
    push Not at h
    have := finrank_le_one (R := ℂ) (0 : aux_decl_512 ℂ L) (fun w => ⟨0, by simp [h w]⟩)
    omega
  obtain ⟨aux_sym_5193, h2⟩ : ∃ aux_sym_5193 : aux_decl_512 ℂ L, ∀ c : ℂ, c • aux_sym_7273 ≠ aux_sym_5193 := by
    by_contra h
    push Not at h
    have := finrank_le_one aux_sym_7273 h
    omega
  set h_step_7997 := E.liftKaehlerDifferential (aux_sym_7273 : Ω[L⁄ℂ]) with hφ1
  set h_step_48764 := E.liftKaehlerDifferential (aux_sym_5193 : Ω[L⁄ℂ]) with hφ2
  have e1 : (aux_sym_7273 : Ω[L⁄ℂ]) = h_step_7997 • KaehlerDifferential.D ℂ L x := hD.1 aux_sym_7273
  have e2 : (aux_sym_5193 : Ω[L⁄ℂ]) = h_step_48764 • KaehlerDifferential.D ℂ L x := hD.1 aux_sym_5193
  have h_step_50913 : h_step_7997 ≠ 0 := by
    intro h
    apply h1
    ext1
    rw [e1, h, zero_smul]
    simp
  have h_step_45377 : h_step_48764 ≠ 0 := by
    intro h
    apply h2 0
    ext1
    rw [e2, h, zero_smul]
    simp
  set ψ := h_step_48764 / h_step_7997 with hψ
  have h_step_5275 : ψ ≠ 0 := div_ne_zero h_step_45377 h_step_50913
  have h_step_38366 : h_step_7997 * ψ = h_step_48764 := by
    rw [hψ]
    field_simp
  have h_step_20513 : ∀ c : ℂ, algebraMap ℂ L c ≠ ψ := by
    intro c hc
    apply h2 c
    ext1
    rw [Submodule.coe_smul, e1, e2, ← h_step_38366, ← hc, mul_comm, mul_smul, algebraMap_smul]
  have ht : Transcendental ℂ ψ⁻¹ := by
    intro halg
    obtain ⟨c, hc⟩ := hL.2 ψ (by simpa using halg.inv)
    exact h_step_20513 c hc
  have hA := valuation_finrank_iff_lem hL ψ⁻¹ ht 0
  have := hA.1
  obtain ⟨T', hT', hsum⟩ := hA.2
  have hpos : 0 < finrank ℂ⟮ψ⁻¹⟯ L := Module.finrank_pos
  have aux_sym_8036 : ∑ v ∈ T', (aux_sym_9748 (v (ψ⁻¹ - algebraMap ℂ L 0))).toNat ≠ 0 := by
    rw [hsum]
    omega
  obtain ⟨v0, h_step_55015, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero aux_sym_8036
  obtain ⟨hN, hlt⟩ := (hT' v0).1 h_step_55015
  rw [map_zero, sub_zero] at hlt
  have hG := mvpoly_poly_le_of_valuation_lem_2 n c f Φ x y hP E hE T hT h_step_7997 h_step_50913 {v0}
    (fun v => if v = v0 then 1 else 0) (by simpa using hN) (fun v aux_sym_6589 => by simp at aux_sym_6589; simp [aux_sym_6589]) ?_
  · simp only [Finset.sum_singleton, ite_true] at hG
    omega
  intro v aux_sym_6589 π hπ
  by_cases h_step_51869 : v = v0
  · subst h_step_51869
    simp only [ite_true, zpow_one, map_mul]
    have aux_sym_2947 : v h_step_48764 ≤ v (E π) := hD.2 _ aux_sym_5193.2 v aux_sym_6589 π hπ
    have h_step_54432 : E π ≠ 0 := by
      intro h
      rw [h, map_zero] at aux_sym_2947
      exact h_step_45377 ((Valuation.zero_iff v).1 (le_antisymm aux_sym_2947 zero_le))
    have h_step_25499 : π ≠ 0 := by
      intro h
      rw [h, map_zero] at hπ
      simp [aux_sym_9748] at hπ
    have r : ∀ g : L, g ≠ 0 → v g = auxDef_7334 (-aux_sym_9748 (v g)) := fun g hg =>
      aux_eq_lem_4929 _ ((Valuation.ne_zero_iff v).2 hg) (hN.1.1 g)
    have m1 : v h_step_7997 * v ψ = v h_step_48764 := by rw [← map_mul, h_step_38366]
    have aux_sym_9946 : v ψ⁻¹ * v ψ = 1 := by rw [← map_mul, inv_mul_cancel₀ h_step_5275, map_one]
    rw [r h_step_7997 h_step_50913, r ψ h_step_5275, r h_step_48764 h_step_45377, aux_eq_lem_13251] at m1
    rw [r ψ⁻¹ (inv_ne_zero h_step_5275), r ψ h_step_5275, aux_eq_lem_13251, ← aux_eq_lem_2880] at aux_sym_9946
    rw [r ψ⁻¹ (inv_ne_zero h_step_5275), ← aux_eq_lem_2880, lt_iff_not_ge, aux_iff_lem_1287] at hlt
    rw [r h_step_48764 h_step_45377, r (E π) h_step_54432, aux_iff_lem_1287] at aux_sym_2947
    rw [r h_step_7997 h_step_50913, r π h_step_25499, r (E π) h_step_54432, hπ, aux_eq_lem_13251, aux_iff_lem_1287]
    have aux_sym_1323 := aux_eq_lem_11125 _ _ m1
    have aux_sym_4257 := aux_eq_lem_11125 _ _ aux_sym_9946
    omega
  · simp only [h_step_51869, ite_false, zpow_zero, one_mul]
    exact hD.2 _ aux_sym_7273.2 v aux_sym_6589 π hπ

theorem aux_lt_lem_936 (a : Fin 7) (ha : a ≠ 0) : 84 / aux_sym_199 a < 84 := by
  revert ha; revert a; decide

theorem of_valuation_mvpoly_lem_5 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : AuxNs445 n c f Φ L x y) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ valuationComplexDef v ∧ v (Polynomial.aeval x f) < 1) (p : Polynomial ℂ) (t z : L)
    (hp : Squarefree p) (aux_sym_8921 : p.natDegree = 3) (hD : AuxNs284 p t z)
    (hW : ¬ auxDef_14074 ℂ (aux_sym_378 c 1 x y) fun _ e => e = 0 ∨ 7 ≤ e) :
    valuationMvpolyPolyDef c f Φ x y T := by
  obtain ⟨hL, hx, -⟩ := hP.field
  obtain ⟨⟨E, hE⟩, h_step_48561⟩ := valuation_derivation_le_lem hL x hx
  obtain ⟨h_step_14152, h_step_21353⟩ := h_step_48561 E hE
  obtain ⟨hω, h_step_2164⟩ := kaehler_complex_ne_zero_of_poly_lem p t z hp aux_sym_8921 hD
  set ω := z⁻¹ • KaehlerDifferential.D ℂ L t with h_step_8456
  have hφ : E.liftKaehlerDifferential ω ≠ 0 := by
    intro h0
    apply h_step_2164
    rw [h_step_14152 ω, h0, zero_smul]
  have hG := mvpoly_poly_le_of_valuation_lem_2 n c f Φ x y hP E hE T hT (E.liftKaehlerDifferential ω) hφ ∅
    (fun _ => 0) (fun v aux_sym_6589 => by simp at aux_sym_6589) (fun _ _ => rfl)
    (fun v aux_sym_6589 π hπ => by simpa using h_step_21353 ω hω v aux_sym_6589 π hπ)
  simp only [Finset.sum_empty, add_zero] at hG
  obtain ⟨T', hT', h_step_23456, -⟩ := valuation_mvpoly_iff_of_complex_lem n c f Φ x y hP
  have h_step_23329 : T' = T := by
    ext v; rw [hT', hT]
  subst h_step_23329
  obtain ⟨v0, aux_sym_10642, i, h1, aux_sym_10106⟩ := (complex_eq_zero_of_valuation_mvpoly_lem n c f Φ x y hP T' hT).2.1 hW
  let a0 : Fin 7 := ⟨(aux_sym_9748 (v0 (aux_sym_378 c 1 x y i))).toNat, by omega⟩
  have ha0 : a0 ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp [a0] at this; omega
  refine ⟨fun v => if v = v0 then (i, a0) else (0, 0), ?_, ?_⟩
  · intro v _
    by_cases aux_sym_6589 : v = v0
    · right; subst aux_sym_6589; simp [a0]; omega
    · left; simp [aux_sym_6589]
  · have hle : ∀ v ∈ T', 84 / aux_sym_199 (if v = v0 then (i, a0) else (0, 0)).2 ≤ 84 :=
      fun v _ => Nat.div_le_self 84 _
    have hlt : ∃ v ∈ T', 84 / aux_sym_199 (if v = v0 then (i, a0) else (0, 0)).2 < 84 := by
      refine ⟨v0, aux_sym_10642, ?_⟩
      have e : (if v0 = v0 then (i, a0) else ((0 : Fin 4), (0 : Fin 7))) = (i, a0) := by simp
      rw [e]
      exact aux_lt_lem_936 a0 ha0
    have hs := Finset.sum_lt_sum hle hlt
    have key : ∀ v ∈ T', ((84 * (aux_sym_9748 (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) =
        84 + 84 * (aux_sym_9748 (v (Polynomial.aeval x f)) - 1) := by
      intro v aux_sym_6589
      have h1 := h_step_23456 v aux_sym_6589
      push_cast
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have hz : ((∑ v ∈ T', 84 * (aux_sym_9748 (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) =
        ((∑ v ∈ T', 84 : ℕ) : ℤ) + 84 * ∑ v ∈ T', (aux_sym_9748 (v (Polynomial.aeval x f)) - 1) := by
      rw [Nat.cast_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.mul_sum]
      push_cast; rfl
    have hs' : ((∑ v ∈ T', 84 / aux_sym_199 (if v = v0 then (i, a0) else (0, 0)).2 : ℕ) : ℤ) <
        ((∑ v ∈ T', 84 : ℕ) : ℤ) := by exact_mod_cast hs
    have goal : ((∑ v ∈ T', 84 / aux_sym_199 (if v = v0 then (i, a0) else (0, 0)).2 +
        168 * Φ.totalDegree : ℕ) : ℤ) <
        ((∑ v ∈ T', 84 * (aux_sym_9748 (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) := by
      rw [hz]; push_cast at hs' ⊢; linarith
    exact_mod_cast goal

def auxDef_2675 (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem aux_eq_lem_16408 (k : ℤ) : aux_sym_9748 (auxDef_2675 k) = k := by
  simp [auxDef_2675, aux_sym_9748]

theorem aux_ne_zero_lem_1035 (k : ℤ) : auxDef_2675 k ≠ 0 := by
  simp [auxDef_2675]

theorem aux_eq_lem_9698 (a b : ℤ) :
    auxDef_2675 (a + b) = auxDef_2675 a * auxDef_2675 b := by
  simp only [auxDef_2675, ← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  rw [← toLex_add]
  simp only [Prod.mk_add_mk, add_zero, neg_add_rev, add_comm]

theorem aux_sym_3688 : auxDef_2675 0 = 1 := by
  simp [auxDef_2675]; rfl

theorem aux_iff_lem_943 (a b : ℤ) : auxDef_2675 a ≤ auxDef_2675 b ↔ b ≤ a := by
  simp only [auxDef_2675, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h; right; exact ⟨by trivial, by omega⟩

theorem aux_eq_lem_15792 (γ : Γ) (h0 : γ ≠ 0) (hl : aux_sym_6360 γ = 0) : γ = auxDef_2675 (aux_sym_9748 γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe] at hl ⊢
  simp only [auxDef_2675, neg_neg]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_ofAdd]
  apply ofLex.injective
  ext
  · simpa using hl
  · simp

theorem aux_sym_8703 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {g : L} (hg : g ≠ 0) : v g = auxDef_2675 (aux_sym_9748 (v g)) :=
  aux_eq_lem_15792 _ ((Valuation.ne_zero_iff v).mpr hg) (aux_sym_6589.1 g)

theorem aux_sym_548 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 ℂ v) {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) :
    aux_sym_9748 (v (g * h)) = aux_sym_9748 (v g) + aux_sym_9748 (v h) := by
  have h1 := aux_sym_8703 aux_sym_6589 hg
  have h2 := aux_sym_8703 aux_sym_6589 hh
  rw [map_mul]
  generalize aux_sym_9748 (v g) = A at h1 ⊢
  generalize aux_sym_9748 (v h) = B at h2 ⊢
  rw [h1, h2, ← aux_eq_lem_9698, aux_eq_lem_16408]

theorem iff_of_valuation_complex_lem_11 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) : v g ≤ v h ↔ aux_sym_9748 (v h) ≤ aux_sym_9748 (v g) := by
  have h1 := aux_sym_8703 aux_sym_6589 hg
  have h2 := aux_sym_8703 aux_sym_6589 hh
  generalize aux_sym_9748 (v g) = A at h1 ⊢
  generalize aux_sym_9748 (v h) = B at h2 ⊢
  rw [h1, h2, aux_iff_lem_943]

theorem aux_sym_8242 : aux_sym_9748 (1 : Γ) = 0 := by
  rw [← aux_sym_3688, aux_eq_lem_16408]

theorem iff_of_valuation_complex_lem_8 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {g : L} (hg : g ≠ 0) : v g ≤ 1 ↔ 0 ≤ aux_sym_9748 (v g) := by
  have := iff_of_valuation_complex_lem_11 aux_sym_6589 hg one_ne_zero
  rwa [map_one, aux_sym_8242] at this

theorem iff_of_valuation_complex_lem_2 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {g : L} (hg : g ≠ 0) : v g = 1 ↔ aux_sym_9748 (v g) = 0 := by
  constructor
  · intro h; rw [h, aux_sym_8242]
  · intro h; rw [aux_sym_8703 aux_sym_6589 hg, h, aux_sym_3688]

theorem alg_hom_complex_eq_of_valuation_lem_5 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 ℂ v) {q : ℂ} (hq : q ≠ 0) : v (algebraMap ℂ L q) = 1 := by
  rw [iff_of_valuation_complex_lem_2 aux_sym_6589 (by
    intro h; apply hq; exact (algebraMap ℂ L).injective (by rw [h, map_zero]))]
  exact aux_sym_6589.2 q

theorem aux_sym_6986 {L : Type} [Field L] [Algebra ℂ L] {t : L} (ht : Transcendental ℂ t)
    {g : Polynomial ℂ} (hg : g ≠ 0) : Polynomial.aeval t g ≠ 0 :=
  fun h => ht ⟨g, hg, h⟩

theorem le_of_valuation_complex_lem_4 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 ℂ v) (q : ℂ) (u : L) : v (q • u) ≤ v u := by
  rw [Algebra.smul_def, map_mul]
  by_cases hq : q = 0
  · simp [hq]
  · rw [alg_hom_complex_eq_of_valuation_lem_5 aux_sym_6589 hq, one_mul]

theorem poly_aeval_le_of_valuation_lem_7 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {t : L} (aux_sym_799 : v t ≤ 1) (g : Polynomial ℂ) : v (Polynomial.aeval t g) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i _
  refine (le_of_valuation_complex_lem_4 aux_sym_6589 _ _).trans ?_
  rw [map_pow]
  exact pow_le_one' aux_sym_799 i

theorem poly_aeval_le_of_valuation_lem_16 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 ℂ v) {t : L} (aux_sym_799 : 1 ≤ v t) (g : Polynomial ℂ) :
    v (Polynomial.aeval t g) ≤ v t ^ g.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i hi
  refine (le_of_valuation_complex_lem_4 aux_sym_6589 _ _).trans ?_
  rw [map_pow]
  exact pow_le_pow_right₀ aux_sym_799 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

theorem poly_aeval_eq_of_valuation_lem_2 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {t : L} (aux_sym_799 : 1 < v t) {g : Polynomial ℂ} (hg : g ≠ 0) :
    v (Polynomial.aeval t g) = v t ^ g.natDegree := by
  have hlead : v (Polynomial.aeval t (Polynomial.C g.leadingCoeff * Polynomial.X ^ g.natDegree))
      = v t ^ g.natDegree := by
    rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, map_mul, map_pow,
      alg_hom_complex_eq_of_valuation_lem_5 aux_sym_6589 (Polynomial.leadingCoeff_ne_zero.mpr hg), one_mul]
  have hlt : v (Polynomial.aeval t g.eraseLead) < v t ^ g.natDegree := by
    rcases g.eraseLead_natDegree_lt_or_eraseLead_eq_zero with h | h
    · exact (poly_aeval_le_of_valuation_lem_16 aux_sym_6589 aux_sym_799.le _).trans_lt (pow_lt_pow_right₀ aux_sym_799 h)
    · rw [h, map_zero, map_zero]
      exact pow_pos (zero_lt_one.trans aux_sym_799) _
  conv_lhs => rw [← g.eraseLead_add_C_mul_X_pow]
  rw [map_add, v.map_add_eq_of_lt_right (hlead ▸ hlt), hlead]

theorem poly_aeval_eq_of_valuation_lem_8 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {t : L} (aux_sym_799 : v t ≤ 1) {π g : Polynomial ℂ} (hπ : Irreducible π)
    (aux_sym_681 : v (Polynomial.aeval t π) < 1) (hg : ¬ π ∣ g) : v (Polynomial.aeval t g) = 1 := by
  obtain ⟨u, w, huw⟩ := (Irreducible.coprime_iff_not_dvd hπ).mpr hg
  have h1 := congrArg (Polynomial.aeval t) huw
  simp only [map_add, map_mul, map_one] at h1
  refine le_antisymm (poly_aeval_le_of_valuation_lem_7 aux_sym_6589 aux_sym_799 g) (not_lt.mp fun hlt => ?_)
  have hA : v (Polynomial.aeval t u * Polynomial.aeval t π) < 1 := by
    rw [map_mul]
    calc v (Polynomial.aeval t u) * v (Polynomial.aeval t π)
        ≤ 1 * v (Polynomial.aeval t π) :=
          mul_le_mul_of_nonneg_right (poly_aeval_le_of_valuation_lem_7 aux_sym_6589 aux_sym_799 u) zero_le'
      _ = v (Polynomial.aeval t π) := one_mul _
      _ < 1 := aux_sym_681
  have hB : v (Polynomial.aeval t w * Polynomial.aeval t g) < 1 := by
    rw [map_mul]
    calc v (Polynomial.aeval t w) * v (Polynomial.aeval t g)
        ≤ 1 * v (Polynomial.aeval t g) :=
          mul_le_mul_of_nonneg_right (poly_aeval_le_of_valuation_lem_7 aux_sym_6589 aux_sym_799 w) zero_le'
      _ = v (Polynomial.aeval t g) := one_mul _
      _ < 1 := hlt
  have := v.map_add (Polynomial.aeval t u * Polynomial.aeval t π)
    (Polynomial.aeval t w * Polynomial.aeval t g)
  rw [h1, map_one] at this
  exact absurd (this.trans_lt (max_lt hA hB)) (lt_irrefl 1)

theorem poly_aeval_iff_of_valuation_lem_2 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 ℂ v) {t : L} (aux_sym_6778 : Transcendental ℂ t) (aux_sym_799 : v t ≤ 1) {π : Polynomial ℂ}
    (hπ : Irreducible π) (h_step_13317 : aux_sym_9748 (v (Polynomial.aeval t π)) = 1) {g : Polynomial ℂ}
    (hg : g ≠ 0) (k : ℕ) : π ^ k ∣ g ↔ (k : ℤ) ≤ aux_sym_9748 (v (Polynomial.aeval t g)) := by
  have aux_sym_5293 : Polynomial.aeval t π ≠ 0 := aux_sym_6986 aux_sym_6778 hπ.ne_zero
  have aux_sym_681 : v (Polynomial.aeval t π) < 1 := by
    refine lt_of_le_of_ne (poly_aeval_le_of_valuation_lem_7 aux_sym_6589 aux_sym_799 π) fun h => ?_
    rw [iff_of_valuation_complex_lem_2 aux_sym_6589 aux_sym_5293] at h
    omega
  induction k generalizing g with
  | zero =>
    simp only [pow_zero, one_dvd, Nat.cast_zero, true_iff]
    exact (iff_of_valuation_complex_lem_8 aux_sym_6589 (aux_sym_6986 aux_sym_6778 hg)).mp (poly_aeval_le_of_valuation_lem_7 aux_sym_6589 aux_sym_799 g)
  | succ k ih =>
    constructor
    · rintro ⟨q, rfl⟩
      have hq : π ^ k * q ≠ 0 := by
        intro h0; apply hg; rw [pow_succ, mul_assoc, mul_comm π, ← mul_assoc, h0, zero_mul]
      have e1 : π ^ (k + 1) * q = π * (π ^ k * q) := by ring
      rw [e1, map_mul, aux_sym_548 aux_sym_6589 aux_sym_5293 (aux_sym_6986 aux_sym_6778 hq), h_step_13317]
      have := (ih hq).mp (dvd_mul_right _ _)
      push_cast; omega
    · intro hk
      have h_step_37899 : π ∣ g := by
        by_contra hn
        have := (iff_of_valuation_complex_lem_2 aux_sym_6589 (aux_sym_6986 aux_sym_6778 hg)).mp (poly_aeval_eq_of_valuation_lem_8 aux_sym_6589 aux_sym_799 hπ aux_sym_681 hn)
        omega
      obtain ⟨g1, rfl⟩ := h_step_37899
      have hg1 : g1 ≠ 0 := fun h0 => hg (by rw [h0, mul_zero])
      rw [map_mul, aux_sym_548 aux_sym_6589 aux_sym_5293 (aux_sym_6986 aux_sym_6778 hg1), h_step_13317] at hk
      have := (ih hg1).mpr (by push_cast at hk ⊢; omega)
      rw [pow_succ, mul_comm (π ^ k) π]
      exact mul_dvd_mul_left π this


theorem aux_eq_lem_10047 (k : ℤ) (n : ℕ) : auxDef_2675 k ^ n = auxDef_2675 (n * k) := by
  induction n with
  | zero => simp [aux_sym_3688]
  | succ n ih => rw [pow_succ, ih, ← aux_eq_lem_9698]; push_cast; ring_nf

theorem poly_aeval_eq_of_valuation_lem_4 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (aux_sym_6589 : aux_sym_9762 ℂ v) {t : L} (aux_sym_799 : 1 < v t) (aux_sym_1338 : aux_sym_9748 (v t) = -1) {g : Polynomial ℂ}
    (hg : g ≠ 0) : aux_sym_9748 (v (Polynomial.aeval t g)) = -(g.natDegree : ℤ) := by
  have aux_sym_9449 : t ≠ 0 := by
    rintro rfl
    rw [map_zero] at aux_sym_799
    exact not_lt.mpr zero_le' aux_sym_799
  rw [poly_aeval_eq_of_valuation_lem_2 aux_sym_6589 aux_sym_799 hg, aux_sym_8703 aux_sym_6589 aux_sym_9449, aux_sym_1338, aux_eq_lem_10047, aux_eq_lem_16408]
  ring

theorem complex_lem_133 {L : Type} [Field L] [Algebra ℂ L] {t x : L} (hx : Transcendental ℂ x)
    (ht : ℂ⟮t⟯ = ⊤) : Transcendental ℂ t := by
  intro halg
  have h1 := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
  have hxm : x ∈ ℂ⟮t⟯ := by rw [ht]; exact IntermediateField.mem_top
  exact hx (IntermediateField.isAlgebraic_iff.mp (h1.isAlgebraic ⟨x, hxm⟩))

theorem iff_of_valuation_complex_lem_10 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    {g : L} (hg : g ≠ 0) : v g < 1 ↔ 1 ≤ aux_sym_9748 (v g) := by
  have h := iff_of_valuation_complex_lem_11 aux_sym_6589 one_ne_zero hg
  rw [map_one, aux_sym_8242] at h
  constructor
  · intro hlt
    have := mt h.mpr (not_le.mpr hlt)
    omega
  · intro h1
    exact not_le.mp fun hle => by have := h.mp hle; omega


theorem ne_zero_of_derivation_complex_lem {L : Type} [Field L] [Algebra ℂ L] {t x : L} (ht : ℂ⟮t⟯ = ⊤)
    (E : Derivation ℂ L L) (hE : E x = 1) : E t ≠ 0 := by
  intro h0
  have hx : x ∈ ℂ⟮t⟯ := by rw [ht]; exact IntermediateField.mem_top
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ x).mp hx
  have hz : ∀ p : Polynomial ℂ, E (Polynomial.aeval t p) = 0 := by
    intro p; rw [Derivation.map_aeval, h0, smul_zero]
  have h1 : E x = 0 := by rw [hrs, Derivation.leibniz_div, hz, hz]; simp
  rw [hE] at h1
  exact one_ne_zero h1


theorem poly_complex_ne_zero_lem_6 {L : Type} [Field L] [Algebra ℂ L] {t : L} (aux_sym_6778 : Transcendental ℂ t)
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
  have h_step_21322 : Polynomial.aeval t D ≠ 0 := by
    rw [hD, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hQ j
  set U' : Fin 4 → Polynomial ℂ := fun i => P i * ∏ j ∈ Finset.univ.erase i, Q j with hU'
  have h_step_19953 : ∀ i, ℓ i * Polynomial.aeval t D = Polynomial.aeval t (U' i) := by
    intro i
    rw [hD, hU', map_mul, map_prod, map_prod, ← Finset.mul_prod_erase Finset.univ
      (fun j => Polynomial.aeval t (Q j)) (Finset.mem_univ i), hPQ i]
    field_simp [hQ i]
  obtain ⟨U, hUg, aux_sym_8118⟩ := Finset.extract_gcd U' Finset.univ_nonempty
  set g := Finset.univ.gcd U' with hg
  have hg0 : g ≠ 0 := by
    intro h0
    have := (Finset.gcd_eq_zero_iff.mp h0) 0 (Finset.mem_univ 0)
    have h2 := h_step_19953 0
    rw [this, map_zero] at h2
    exact mul_ne_zero (hℓ 0) h_step_21322 h2
  have hgt : Polynomial.aeval t g ≠ 0 := aux_sym_6986 aux_sym_6778 hg0
  refine ⟨U, Polynomial.aeval t g / Polynomial.aeval t D, div_ne_zero hgt h_step_21322, ?_, ?_⟩
  · intro i
    have h2 := h_step_19953 i
    rw [hUg i (Finset.mem_univ i), map_mul] at h2
    field_simp
    rw [h2]
  · intro π hπ
    by_contra aux_sym_3246
    push_neg at aux_sym_3246
    have : π ∣ Finset.univ.gcd U := Finset.dvd_gcd fun i _ => aux_sym_3246 i
    rw [aux_sym_8118] at this
    exact hπ.not_isUnit (isUnit_of_dvd_one this)


theorem eq_of_valuation_complex_lem_2 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (aux_sym_6589 : aux_sym_9762 ℂ v)
    (ℓ : Fin 4 → L) (hℓ : ∀ i, ℓ i ≠ 0) (μ : ℤ) (hμ : ∃ j, aux_sym_9748 (v (ℓ j)) = μ)
    (hle : ∀ j, μ ≤ aux_sym_9748 (v (ℓ j))) (i : Fin 4) : aux_sym_61 v ℓ i = aux_sym_9748 (v (ℓ i)) - μ := by
  obtain ⟨j, hj⟩ := hμ
  have hsup : aux_sym_4 v ℓ = v (ℓ j) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro k _
      rw [iff_of_valuation_complex_lem_11 aux_sym_6589 (hℓ k) (hℓ j), hj]
      exact hle k
    · exact Finset.le_sup (f := fun k => v (ℓ k)) (Finset.mem_univ j)
  show aux_sym_9748 (v (ℓ i)) - aux_sym_9748 (aux_sym_4 v ℓ) = aux_sym_9748 (v (ℓ i)) - μ
  rw [hsup, hj]

theorem aux_le_lem_1736 (o : Fin 4 → ℤ) : ∃ a : ℕ, 1 ≤ a ∧ a ≤ 7 ∧ (a ≤ 6 → ∃ i, o i = a) ∧
    ∀ i, 1 ≤ o i → o i ≤ 6 → (a : ℤ) ≤ o i := by
  by_cases h : ∃ i, 1 ≤ o i ∧ o i ≤ 6
  · obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj, aux_sym_2099⟩ := Finset.exists_min_image
      (Finset.univ.filter fun i => 1 ≤ o i ∧ o i ≤ 6) o ⟨i, by simp [hi]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj aux_sym_2099
    refine ⟨(o j).toNat, by omega, by omega, fun _ => ⟨j, by omega⟩, fun k aux_sym_6640 h_step_30106 => ?_⟩
    have := aux_sym_2099 k ⟨aux_sym_6640, h_step_30106⟩
    omega
  · push_neg at h
    refine ⟨7, by omega, le_refl _, fun h7 => by omega, fun i hi1 h_step_23783 => ?_⟩
    have := h i hi1
    omega

theorem aux_ne_zero_lem_806 (o : Fin 4 → ℤ) : ∃ p : Fin 4 × Fin 7, (p.2 = 0 ∨ o p.1 = p.2) ∧
    ∀ i, 1 ≤ o i → o i ≤ 6 → p.2 ≠ 0 ∧ (p.2 : ℤ) ≤ o i := by
  obtain ⟨a, aux_sym_4153, h_step_35420, hex, hle⟩ := aux_le_lem_1736 o
  by_cases aux_sym_10106 : a ≤ 6
  · obtain ⟨i, hi⟩ := hex aux_sym_10106
    refine ⟨(i, ⟨a, by omega⟩), Or.inr (by simpa using hi), fun k aux_sym_6640 h_step_30106 => ⟨?_, ?_⟩⟩
    · intro h0
      have := congrArg Fin.val h0
      simp at this
      omega
    · simpa using hle k aux_sym_6640 h_step_30106
  · refine ⟨(0, 0), Or.inl rfl, fun k aux_sym_6640 h_step_30106 => ?_⟩
    have := hle k aux_sym_6640 h_step_30106
    omega

theorem aux_le_lem_4017 (a b : Fin 7) (ha : a ≠ 0) (hab : a ≤ b) :
    10 * (7 - ((b : ℕ) : ℤ)) + 12 ≤ 84 - ((84 / aux_sym_199 a : ℕ) : ℤ) := by
  revert a b; decide


theorem poly_eq_of_complex_lem {π : Polynomial ℂ} (hπ : Irreducible π) : π.natDegree = 1 :=
  Polynomial.natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible ℂ hπ)

theorem valuation_alg_hom_le_lem {L : Type} [Field L] [Algebra ℂ L] (hL : AuxNs699 ℂ L) {t : L}
    (aux_sym_6778 : Transcendental ℂ t) (ht : ℂ⟮t⟯ = ⊤) (a : ℂ) :
    ∃ v : Valuation L Γ, valuationComplexDef v ∧ v t ≤ 1 ∧ v (t - algebraMap ℂ L a) < 1 ∧
      aux_sym_9748 (v (t - algebraMap ℂ L a)) = 1 := by
  obtain ⟨-, T, hT, hsum⟩ := valuation_finrank_iff_lem hL t aux_sym_6778 a
  have hfr : Module.finrank ℂ⟮t⟯ L = 1 := IntermediateField.finrank_eq_one_iff_eq_top.mpr ht
  rw [hfr] at hsum
  have ha0 : t - algebraMap ℂ L a ≠ 0 := fun h0 =>
    aux_sym_6778 ⟨Polynomial.X - Polynomial.C a, Polynomial.X_sub_C_ne_zero a, by simp [h0]⟩
  obtain ⟨v, aux_sym_6589⟩ : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hsum
  obtain ⟨h_step_54789, h_step_51978⟩ := (hT v).mp aux_sym_6589
  have h_step_3834 : 1 ≤ aux_sym_9748 (v (t - algebraMap ℂ L a)) := (iff_of_valuation_complex_lem_10 h_step_54789.1 ha0).mp h_step_51978
  have hle : (aux_sym_9748 (v (t - algebraMap ℂ L a))).toNat ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun v => (aux_sym_9748 (v (t - algebraMap ℂ L a))).toNat)
      (fun _ _ => Nat.zero_le _) aux_sym_6589
  have aux_sym_799 : v t ≤ 1 := by
    have e : t = (t - algebraMap ℂ L a) + algebraMap ℂ L a := by ring
    rw [e]
    refine v.map_add_le h_step_51978.le ?_
    by_cases ha : a = 0
    · simp [ha]
    · rw [alg_hom_complex_eq_of_valuation_lem_5 h_step_54789.1 ha]
  exact ⟨v, h_step_54789, aux_sym_799, h_step_51978, by omega⟩

theorem valuation_poly_le_of_complex_lem {L : Type} [Field L] [Algebra ℂ L] (hL : AuxNs699 ℂ L) {t : L}
    (aux_sym_6778 : Transcendental ℂ t) (ht : ℂ⟮t⟯ = ⊤) {π : Polynomial ℂ} (hπ : Irreducible π) :
    ∃ v : Valuation L Γ, valuationComplexDef v ∧ v t ≤ 1 ∧ v (Polynomial.aeval t π) < 1 ∧
      aux_sym_9748 (v (Polynomial.aeval t π)) = 1 := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root π (Polynomial.degree_pos_of_irreducible hπ).ne'
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  have h_step_22354 : IsUnit q := (hπ.isUnit_or_isUnit hq).resolve_left (Polynomial.not_isUnit_X_sub_C a)
  obtain ⟨u, hu, h_step_18138⟩ := Polynomial.isUnit_iff.mp h_step_22354
  obtain ⟨v, h_step_54789, aux_sym_799, hlt, aux_sym_1338⟩ := valuation_alg_hom_le_lem hL aux_sym_6778 ht a
  have hu0 : u ≠ 0 := hu.ne_zero
  have aux_sym_1515 : v (Polynomial.aeval t π) = v (t - algebraMap ℂ L a) := by
    rw [hq, ← h_step_18138, map_mul, Polynomial.aeval_C, map_mul, alg_hom_complex_eq_of_valuation_lem_5 h_step_54789.1 hu0, mul_one]
    simp
  exact ⟨v, h_step_54789, aux_sym_799, aux_sym_1515 ▸ hlt, aux_sym_1515 ▸ aux_sym_1338⟩

theorem valuation_lt_of_complex_lem {L : Type} [Field L] [Algebra ℂ L] (hL : AuxNs699 ℂ L) {t : L}
    (aux_sym_6778 : Transcendental ℂ t) (ht : ℂ⟮t⟯ = ⊤) :
    ∃ w : Valuation L Γ, valuationComplexDef w ∧ 1 < w t ∧ aux_sym_9748 (w t) = -1 ∧
      ∀ v : Valuation L Γ, valuationComplexDef v → 1 < v t → v = w := by
  have h_step_2570 : Transcendental ℂ t⁻¹ := fun h => aux_sym_6778 (IsAlgebraic.inv_iff.mp h)
  obtain ⟨-, T, hT, hsum⟩ := valuation_finrank_iff_lem hL t⁻¹ h_step_2570 0
  have ht' : ℂ⟮t⁻¹⟯ = ⊤ := by
    rw [eq_top_iff, ← ht, IntermediateField.adjoin_simple_le_iff]
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self ℂ t⁻¹)
  have hfr : Module.finrank ℂ⟮t⁻¹⟯ L = 1 := IntermediateField.finrank_eq_one_iff_eq_top.mpr ht'
  rw [hfr] at hsum
  simp only [map_zero, sub_zero] at hT hsum
  have aux_sym_9449 : t ≠ 0 := by
    rintro rfl
    exact aux_sym_6778 (isAlgebraic_zero)
  have hti : t⁻¹ ≠ 0 := inv_ne_zero aux_sym_9449
  have h_step_12338 : ∀ v ∈ T, 1 ≤ (aux_sym_9748 (v t⁻¹)).toNat := by
    intro v aux_sym_6589
    obtain ⟨h_step_54789, h_step_51978⟩ := (hT v).mp aux_sym_6589
    have h1 := (iff_of_valuation_complex_lem_10 h_step_54789.1 hti).mp h_step_51978
    omega
  obtain ⟨w, hw⟩ : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hsum
  have huniq : ∀ v ∈ T, v = w := by
    intro v aux_sym_6589
    by_contra aux_sym_8036
    have hsub : ({v, w} : Finset (Valuation L Γ)) ⊆ T := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact aux_sym_6589
      · exact hw
    have := Finset.sum_le_sum_of_subset (f := fun v => (aux_sym_9748 (v t⁻¹)).toNat) hsub
    rw [Finset.sum_pair aux_sym_8036, hsum] at this
    have := h_step_12338 v aux_sym_6589
    have := h_step_12338 w hw
    omega
  have h_step_28213 : (aux_sym_9748 (w t⁻¹)).toNat ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun v => (aux_sym_9748 (v t⁻¹)).toNat) (fun _ _ => Nat.zero_le _) hw
  obtain ⟨h_step_35341, h_step_46664⟩ := (hT w).mp hw
  have h_step_24609 : aux_sym_9748 (w t⁻¹) = 1 := by
    have := (iff_of_valuation_complex_lem_10 h_step_35341.1 hti).mp h_step_46664
    omega
  have h_step_36049 : ∀ v : Valuation L Γ, aux_sym_9762 ℂ v → aux_sym_9748 (v t) = -aux_sym_9748 (v t⁻¹) := by
    intro v aux_sym_6589
    have := aux_sym_548 aux_sym_6589 aux_sym_9449 hti
    rw [mul_inv_cancel₀ aux_sym_9449, map_one, aux_sym_8242] at this
    omega
  have hwt : aux_sym_9748 (w t) = -1 := by rw [h_step_36049 w h_step_35341.1, h_step_24609]
  refine ⟨w, h_step_35341, ?_, hwt, ?_⟩
  · have := (iff_of_valuation_complex_lem_8 h_step_35341.1 aux_sym_9449).not.mpr (by omega)
    exact not_le.mp this
  · intro v h_step_54789 hvt
    apply huniq v
    rw [hT v]
    refine ⟨h_step_54789, ?_⟩
    rw [iff_of_valuation_complex_lem_10 h_step_54789.1 hti]
    have : ¬ 0 ≤ aux_sym_9748 (v t) := fun h => absurd ((iff_of_valuation_complex_lem_8 h_step_54789.1 aux_sym_9449).mpr h) (not_le.mpr hvt)
    have := h_step_36049 v h_step_54789.1
    omega

theorem of_valuation_mvpoly_lem_9 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : AuxNs445 n c f Φ L x y) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ valuationComplexDef v ∧ v (Polynomial.aeval x f) < 1) (t : L) (ht : ℂ⟮t⟯ = ⊤)
    (h_step_5478 : polySumDef_13 ℂ) :
    valuationMvpolyPolyDef c f Φ x y T := by
  classical
  have hL : AuxNs699 ℂ L := hP.field.1
  have aux_sym_6778 : Transcendental ℂ t := complex_lem_133 hP.field.2.1 ht
  obtain ⟨w, h_step_35341, hw1, h_step_3317, hwu⟩ := valuation_lt_of_complex_lem hL aux_sym_6778 ht
  obtain ⟨E, h_step_9502⟩ := (valuation_derivation_le_lem hL x hP.field.2.1).1
  obtain ⟨h_step_22878, h_step_6812, h_step_44469⟩ := hP.field.2.2.2.2
  obtain ⟨U, h, aux_sym_8602, hU, hcop⟩ := poly_complex_ne_zero_lem_6 aux_sym_6778 ht (aux_sym_378 c 1 x y) h_step_6812
  have h_step_23455 : ∀ i, U i ≠ 0 := fun i h0 => h_step_6812 i (by rw [hU i, h0, map_zero, mul_zero])
  have h_step_3739 : ∑ i, U i = 0 := by
    by_contra aux_sym_8036
    apply aux_sym_6986 aux_sym_6778 aux_sym_8036
    have h2 : h * Polynomial.aeval t (∑ i, U i) = 0 := by
      rw [map_sum, Finset.mul_sum, ← h_step_22878]
      exact Finset.sum_congr rfl fun i _ => (hU i).symm
    exact (mul_eq_zero.mp h2).resolve_left aux_sym_8602
  have h_step_27764 : ∀ i j, i ≠ j → U i + U j ≠ 0 := by
    intro i j hij h0
    apply h_step_44469 i j hij
    rw [hU i, hU j, ← mul_add, ← map_add, h0, map_zero, mul_zero]
  obtain ⟨i0, -, aux_sym_8999⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => (U i).natDegree)
  set aux_sym_4684 := Finset.univ.sup (fun i => (U i).natDegree) with h_step_12493
  have h_step_27260 : ∀ i, (U i).natDegree ≤ aux_sym_4684 := fun i =>
    Finset.le_sup (f := fun i => (U i).natDegree) (Finset.mem_univ i)
  have h_step_21006 : 0 < aux_sym_4684 := by
    rcases Nat.eq_zero_or_pos aux_sym_4684 with h0 | h0
    · exfalso
      obtain ⟨-, -, i, j, hij⟩ := complex_eq_zero_of_valuation_mvpoly_lem n c f Φ x y hP T hT
      have hc : ∀ k, aux_sym_378 c 1 x y k = h * algebraMap ℂ L ((U k).coeff 0) := by
        intro k
        have hc := Polynomial.eq_C_of_natDegree_eq_zero
          (show (U k).natDegree = 0 by have := h_step_27260 k; omega)
        rw [hU k, hc, Polynomial.aeval_C, Polynomial.coeff_C_zero]
      apply hij
      rw [hc i, hc j, mul_div_mul_left _ _ aux_sym_8602, ← map_div₀]
      exact isAlgebraic_algebraMap _
    · exact h0
  have hfin := fun (π : Polynomial ℂ) (hπ : Irreducible π) => valuation_poly_le_of_complex_lem hL aux_sym_6778 ht hπ
  choose! vp h_step_4506 h_step_43156 h_step_9700 h_step_36202 using hfin
  have hA := fun π : Polynomial ℂ =>
    aux_le_lem_1736 (fun i => aux_sym_9748 (vp π (Polynomial.aeval t (U i))))
  choose aux_sym_7430 h_step_30235 h_step_4787 h_step_41338 h_step_21007 using hA
  obtain ⟨aI, h_step_4687, h_step_34349, h_step_16181, h_step_9429⟩ :=
    aux_le_lem_1736 (fun i => (aux_sym_4684 : ℤ) - (U i).natDegree)
  set Fs := (UniqueFactorizationMonoid.normalizedFactors (∏ i, U i)).toFinset with hFs
  have h_step_1915 : ∏ i, U i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => h_step_23455 i
  have h_step_48329 : ∀ π ∈ Fs, Irreducible π := fun π hπ =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor π (Multiset.mem_toFinset.mp hπ)
  have h_step_18064 : ∀ π ∈ Fs, π.Monic := by
    intro π hπ
    have := UniqueFactorizationMonoid.normalize_normalized_factor π (Multiset.mem_toFinset.mp hπ)
    rw [← this]; exact Polynomial.monic_normalize (h_step_48329 π hπ).ne_zero
  set m := ∏ π ∈ Fs, π ^ (7 - aux_sym_7430 π) with hm
  set r := 7 - aI with hr
  have aux_sym_8921 : ∀ i, (U i).natDegree = aux_sym_4684 ∨
      ((U i).natDegree < aux_sym_4684 ∧ (U i).natDegree + 7 ≤ aux_sym_4684 + r) := by
    intro i
    rcases (h_step_27260 i).eq_or_lt with h1 | h1
    · exact Or.inl h1
    · refine Or.inr ⟨h1, ?_⟩
      by_cases aux_sym_10106 : aux_sym_4684 - (U i).natDegree ≤ 6
      · have := h_step_9429 i (by omega) (by omega)
        omega
      · omega
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun π hπ => pow_ne_zero _ (h_step_48329 π hπ).ne_zero
  have aux_sym_2075 : ∀ i π', Irreducible π' → π' ∣ U i → π' ^ 7 ∣ U i * m := by
    intro i π' hπ' h_step_37899
    obtain ⟨π, h_step_6277, h_step_55061⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
      h_step_1915 hπ' (h_step_37899.trans (Finset.dvd_prod_of_mem U (Finset.mem_univ i)))
    have h_step_14575 : π ∈ Fs := Multiset.mem_toFinset.mpr h_step_6277
    have hirr := h_step_48329 π h_step_14575
    refine (pow_dvd_pow_of_dvd h_step_55061.dvd 7).trans ?_
    have hmul := poly_aeval_iff_of_valuation_lem_2 (h_step_4506 π hirr).1 aux_sym_6778 (h_step_43156 π hirr) hirr (h_step_36202 π hirr) (h_step_23455 i)
    have aux_sym_6640 : (1 : ℤ) ≤ aux_sym_9748 (vp π (Polynomial.aeval t (U i))) := by
      have := (hmul 1).mp (by rw [pow_one]; exact h_step_55061.symm.dvd.trans h_step_37899)
      exact_mod_cast this
    by_cases h7 : (7 : ℤ) ≤ aux_sym_9748 (vp π (Polynomial.aeval t (U i)))
    · exact Dvd.dvd.mul_right ((hmul 7).mpr (by exact_mod_cast h7)) _
    · have hale := h_step_21007 π i aux_sym_6640 (by omega)
      obtain ⟨k, hk⟩ : ∃ k : ℕ, aux_sym_9748 (vp π (Polynomial.aeval t (U i))) = k :=
        ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
      have h1 : π ^ k ∣ U i := (hmul k).mpr (by omega)
      have h2 : π ^ (7 - aux_sym_7430 π) ∣ m := Finset.dvd_prod_of_mem (fun π => π ^ (7 - aux_sym_7430 π)) h_step_14575
      calc π ^ 7 ∣ π ^ (k + (7 - aux_sym_7430 π)) := pow_dvd_pow _ (by omega)
        _ = π ^ k * π ^ (7 - aux_sym_7430 π) := pow_add _ _ _
        _ ∣ U i * m := mul_dvd_mul h1 h2
  have h_step_24143 := h_step_5478 U m aux_sym_4684 r h_step_3739 h_step_23455 h_step_27764 hcop h_step_21006 ⟨i0, aux_sym_8999.symm⟩ aux_sym_8921 hm0 aux_sym_2075
  have hdm : m.natDegree = ∑ π ∈ Fs, (7 - aux_sym_7430 π) * π.natDegree := by
    rw [hm, Polynomial.natDegree_prod_of_monic _ _ (fun π hπ => (h_step_18064 π hπ).pow _)]
    exact Finset.sum_congr rfl fun π _ => Polynomial.natDegree_pow _ _
  have h_step_31211 := ne_zero_of_derivation_complex_lem ht E h_step_9502
  have aux_sym_9449 : t ≠ 0 := fun h0 => aux_sym_6778 (h0 ▸ isAlgebraic_zero)
  have hG := mvpoly_poly_le_of_valuation_lem_2 n c f Φ x y hP E h_step_9502 T hT (E t) h_step_31211 {w}
    (fun v => if v = w then -2 else 0)
    (by intro v aux_sym_6589; rw [Finset.mem_singleton] at aux_sym_6589; rw [aux_sym_6589]; exact h_step_35341)
    (by intro v aux_sym_6589; rw [Finset.mem_singleton] at aux_sym_6589; simp [aux_sym_6589]) (by
      intro v aux_sym_6589 π hπ
      by_cases hvw : v = w
      · rw [if_pos hvw]
        subst hvw
        have hinv : v t⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hw1
        have hC' := le_of_valuation_derivation_lem_371 hL v aux_sym_6589 π hπ E t⁻¹ hinv.le
        have h_step_25444 : aux_sym_9748 (v t⁻¹) = 1 := by
          have := aux_sym_548 aux_sym_6589.1 aux_sym_9449 (inv_ne_zero aux_sym_9449)
          rw [mul_inv_cancel₀ aux_sym_9449, map_one, aux_sym_8242] at this
          omega
        have aux_sym_5293 : π ≠ 0 := by
          rintro rfl
          rw [map_zero] at hπ
          simp [aux_sym_9748] at hπ
        have h_step_35391 : v π = v t⁻¹ := by
          rw [aux_sym_8703 aux_sym_6589.1 aux_sym_5293, aux_sym_8703 aux_sym_6589.1 (inv_ne_zero aux_sym_9449), hπ, h_step_25444]
        have h_step_11716 : t ^ 2 * t⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ aux_sym_9449, one_pow]
        have key : E t = -(t ^ 2) * E t⁻¹ := by
          rw [Derivation.leibniz_inv, smul_eq_mul]
          linear_combination (-(E t)) * h_step_11716
        have hz : (v t)⁻¹ ^ (-2 : ℤ) = v t ^ 2 := by
          rw [inv_zpow', neg_neg]; exact zpow_ofNat _ 2
        rw [key, map_mul, Valuation.map_neg, map_pow, map_mul, map_zpow₀, h_step_35391, map_inv₀ v t, hz]
        exact mul_le_mul_right hC' _
      · simp only [if_neg hvw, zpow_zero, one_mul]
        exact le_of_valuation_derivation_lem_371 hL v aux_sym_6589 π hπ E t (by
          by_contra h1; push_neg at h1; exact hvw (hwu v aux_sym_6589 h1)))
  rw [Finset.sum_singleton, if_pos rfl] at hG
  obtain ⟨T', hT', h_step_17384, -⟩ := valuation_mvpoly_iff_of_complex_lem n c f Φ x y hP
  have h_step_39657 : ∀ v ∈ T, 1 ≤ aux_sym_9748 (v (Polynomial.aeval x f)) := fun v aux_sym_6589 =>
    h_step_17384 v ((hT' v).mpr ((hT v).mp aux_sym_6589))
  have hH := (complex_eq_zero_of_valuation_mvpoly_lem n c f Φ x y hP T hT).1
  have aux_sym_446 := fun v : Valuation L Γ => aux_ne_zero_lem_806 (fun i => aux_sym_9748 (v (aux_sym_378 c 1 x y i)))
  choose cl h_step_21150 h_step_8237 using aux_sym_446
  have hspec : ∀ π ∈ Fs, aux_sym_7430 π ≤ 6 →
      vp π ∈ T ∧ (cl (vp π)).2 ≠ 0 ∧ ((cl (vp π)).2 : ℕ) ≤ aux_sym_7430 π := by
    intro π hπ aux_sym_10106
    have hirr := h_step_48329 π hπ
    have aux_sym_6589 := (h_step_4506 π hirr).1
    obtain ⟨i, hi⟩ := h_step_41338 π aux_sym_10106
    have h_step_54317 : ∀ j, aux_sym_9748 (vp π (aux_sym_378 c 1 x y j)) =
        aux_sym_9748 (vp π h) + aux_sym_9748 (vp π (Polynomial.aeval t (U j))) := by
      intro j; rw [hU j, aux_sym_548 aux_sym_6589 aux_sym_8602 (aux_sym_6986 aux_sym_6778 (h_step_23455 j))]
    have hnn : ∀ j, 0 ≤ aux_sym_9748 (vp π (Polynomial.aeval t (U j))) := fun j =>
      (iff_of_valuation_complex_lem_8 aux_sym_6589 (aux_sym_6986 aux_sym_6778 (h_step_23455 j))).mp (poly_aeval_le_of_valuation_lem_7 aux_sym_6589 (h_step_43156 π hirr) _)
    obtain ⟨aux_sym_3336, hj0⟩ := hcop π hirr
    have hz : aux_sym_9748 (vp π (Polynomial.aeval t (U aux_sym_3336))) = 0 :=
      (iff_of_valuation_complex_lem_2 aux_sym_6589 (aux_sym_6986 aux_sym_6778 (h_step_23455 aux_sym_3336))).mp
        (poly_aeval_eq_of_valuation_lem_8 aux_sym_6589 (h_step_43156 π hirr) hirr (h_step_9700 π hirr) hj0)
    have h_step_26621 := eq_of_valuation_complex_lem_2 aux_sym_6589 (aux_sym_378 c 1 x y) h_step_6812 (aux_sym_9748 (vp π h))
      ⟨aux_sym_3336, by rw [h_step_54317, hz, add_zero]⟩ (fun j => by rw [h_step_54317]; linarith [hnn j]) i
    have hrel : aux_sym_61 (vp π) (aux_sym_378 c 1 x y) i = aux_sym_7430 π := by rw [h_step_26621, h_step_54317, hi]; ring
    obtain ⟨h_step_37996, hab⟩ := hH (vp π) (h_step_4506 π hirr) i (by rw [hrel]; exact_mod_cast h_step_30235 π)
    have habs : aux_sym_9748 (vp π (aux_sym_378 c 1 x y i)) = aux_sym_7430 π := by rw [← hab, hrel]
    obtain ⟨hc0, hcle⟩ := h_step_8237 (vp π) i (by rw [habs]; exact_mod_cast h_step_30235 π)
      (by rw [habs]; exact_mod_cast aux_sym_10106)
    exact ⟨h_step_37996, hc0, by rw [habs] at hcle; exact_mod_cast hcle⟩
  have h_step_34300 : aI ≤ 6 → w ∈ T ∧ (cl w).2 ≠ 0 ∧ ((cl w).2 : ℕ) ≤ aI := by
    intro aux_sym_10106
    obtain ⟨i, hi⟩ := h_step_16181 aux_sym_10106
    have h_step_54317 : ∀ j, aux_sym_9748 (w (aux_sym_378 c 1 x y j)) = aux_sym_9748 (w h) - (U j).natDegree := by
      intro j
      rw [hU j, aux_sym_548 h_step_35341.1 aux_sym_8602 (aux_sym_6986 aux_sym_6778 (h_step_23455 j)),
        poly_aeval_eq_of_valuation_lem_4 h_step_35341.1 hw1 h_step_3317 (h_step_23455 j)]
      ring
    have h_step_26621 := eq_of_valuation_complex_lem_2 h_step_35341.1 (aux_sym_378 c 1 x y) h_step_6812 (aux_sym_9748 (w h) - aux_sym_4684)
      ⟨i0, by rw [h_step_54317, aux_sym_8999]⟩ (fun j => by rw [h_step_54317]; have := h_step_27260 j; omega) i
    have hrel : aux_sym_61 w (aux_sym_378 c 1 x y) i = aI := by rw [h_step_26621, h_step_54317]; omega
    obtain ⟨h_step_37996, hab⟩ := hH w h_step_35341 i (by rw [hrel]; exact_mod_cast h_step_4687)
    have habs : aux_sym_9748 (w (aux_sym_378 c 1 x y i)) = aI := by rw [← hab, hrel]
    obtain ⟨hc0, hcle⟩ := h_step_8237 w i (by rw [habs]; exact_mod_cast h_step_4687)
      (by rw [habs]; exact_mod_cast aux_sym_10106)
    exact ⟨h_step_37996, hc0, by rw [habs] at hcle; exact_mod_cast hcle⟩
  have hinj : ∀ π ∈ Fs, ∀ π' ∈ Fs, vp π = vp π' → π = π' := by
    intro π hπ π' hπ' heq
    by_contra aux_sym_8036
    have hirr := h_step_48329 π hπ
    have h_step_46238 := h_step_48329 π' hπ'
    have h_step_22107 : ¬ π' ∣ π := fun hd => aux_sym_8036 (Polynomial.eq_of_monic_of_associated (h_step_18064 π hπ)
      (h_step_18064 π' hπ') (h_step_46238.associated_of_dvd hirr hd).symm)
    have h1 := poly_aeval_eq_of_valuation_lem_8 (h_step_4506 π' h_step_46238).1 (h_step_43156 π' h_step_46238) h_step_46238 (h_step_9700 π' h_step_46238) h_step_22107
    rw [← heq] at h1
    have h2 := h_step_9700 π hirr
    rw [h1] at h2
    exact lt_irrefl _ h2
  have h_step_36821 : ∀ π ∈ Fs, vp π ≠ w := by
    intro π hπ heq
    have := h_step_43156 π (h_step_48329 π hπ)
    rw [heq] at this
    exact absurd hw1 (not_lt.mpr this)
  have h_step_17381 : ∀ v, (0 : ℤ) ≤ 84 - ((84 / aux_sym_199 (cl v).2 : ℕ) : ℤ) := fun v => by
    have := Nat.div_le_self 84 (aux_sym_199 (cl v).2); omega
  set aux_sym_5369 := Fs.filter (fun π => aux_sym_7430 π ≤ 6) with aux_sym_2568
  have h_step_36477 : ∀ π ∈ aux_sym_5369, π ∈ Fs ∧ aux_sym_7430 π ≤ 6 := fun π hπ => Finset.mem_filter.mp hπ
  have hK1 : ∑ π ∈ aux_sym_5369, (π.natDegree : ℤ) * (10 * (7 - (aux_sym_7430 π : ℤ)) + 12) ≤
      ∑ v ∈ aux_sym_5369.image vp, (84 - ((84 / aux_sym_199 (cl v).2 : ℕ) : ℤ)) := by
    rw [Finset.sum_image (fun π hπ π' hπ' => hinj π (h_step_36477 π hπ).1 π' (h_step_36477 π' hπ').1)]
    apply Finset.sum_le_sum
    intro π hπ
    obtain ⟨h_step_14575, aux_sym_10106⟩ := h_step_36477 π hπ
    obtain ⟨-, hc0, hcle⟩ := hspec π h_step_14575 aux_sym_10106
    rw [poly_eq_of_complex_lem (h_step_48329 π h_step_14575), Nat.cast_one, one_mul]
    have := aux_le_lem_4017 (cl (vp π)).2 ⟨aux_sym_7430 π, by omega⟩ hc0 (Fin.le_iff_val_le_val.mpr hcle)
    simpa using this
  have hsub : aux_sym_5369.image vp ⊆ T := by
    intro v aux_sym_6589
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp aux_sym_6589
    exact (hspec π (h_step_36477 π hπ).1 (h_step_36477 π hπ).2).1
  have hK : ∑ π ∈ aux_sym_5369, (π.natDegree : ℤ) * (10 * (7 - (aux_sym_7430 π : ℤ)) + 12) +
      (if aI ≤ 6 then 10 * (7 - (aI : ℤ)) + 12 else 0) ≤
      ∑ v ∈ T, (84 - ((84 / aux_sym_199 (cl v).2 : ℕ) : ℤ)) := by
    split_ifs with aux_sym_10106
    · obtain ⟨h_step_41654, hc0, hcle⟩ := h_step_34300 aux_sym_10106
      have hwn : w ∉ aux_sym_5369.image vp := by
        intro hm'
        obtain ⟨π, hπ, he⟩ := Finset.mem_image.mp hm'
        exact h_step_36821 π (h_step_36477 π hπ).1 he
      have hw' := aux_le_lem_4017 (cl w).2 ⟨aI, by omega⟩ hc0 (Fin.le_iff_val_le_val.mpr hcle)
      calc _ ≤ ∑ v ∈ insert w (aux_sym_5369.image vp), (84 - ((84 / aux_sym_199 (cl v).2 : ℕ) : ℤ)) := by
            rw [Finset.sum_insert hwn]
            linarith
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset h_step_41654 hsub)
            (fun v _ _ => h_step_17381 v)
    · rw [add_zero]
      exact hK1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => h_step_17381 v))
  have h_step_8357 : m.natDegree = ∑ π ∈ aux_sym_5369, (7 - aux_sym_7430 π) * π.natDegree := by
    rw [hdm, aux_sym_2568, Finset.sum_filter_of_ne]
    intro π _ aux_sym_8036
    by_contra h
    exact aux_sym_8036 (by rw [show 7 - aux_sym_7430 π = 0 by have := h_step_4787 π; omega, zero_mul])
  have hcast : ∀ π, ((7 - aux_sym_7430 π : ℕ) : ℤ) = 7 - aux_sym_7430 π := fun π => by have := h_step_4787 π; omega
  have aux_sym_8385 : ∑ π ∈ aux_sym_5369, (π.natDegree : ℤ) * (10 * (7 - (aux_sym_7430 π : ℤ)) + 12) =
      10 * (m.natDegree : ℤ) + 12 * ∑ π ∈ aux_sym_5369, (π.natDegree : ℤ) := by
    rw [h_step_8357]
    simp only [Nat.cast_sum, Nat.cast_mul, hcast, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun π _ => by ring
  have hS : (m.natDegree : ℤ) ≤ 6 * ∑ π ∈ aux_sym_5369, (π.natDegree : ℤ) := by
    rw [h_step_8357, Finset.mul_sum, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro π _
    have h1 := h_step_30235 π
    rw [Nat.cast_mul, hcast]
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have e1 : ((∑ v ∈ T, 84 * (aux_sym_9748 (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) =
      84 * ∑ v ∈ T, (aux_sym_9748 (v (Polynomial.aeval x f)) - 1) + 84 * ∑ v ∈ T, (1 : ℤ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro v aux_sym_6589
    rw [Nat.cast_mul, Int.toNat_of_nonneg (by linarith [h_step_39657 v aux_sym_6589])]
    push_cast
    ring
  have e2 : ((∑ v ∈ T, 84 / aux_sym_199 (cl v).2 : ℕ) : ℤ) =
      84 * ∑ v ∈ T, (1 : ℤ) - ∑ v ∈ T, (84 - ((84 / aux_sym_199 (cl v).2 : ℕ) : ℤ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  refine ⟨cl, fun v _ => h_step_21150 v, ?_⟩
  have h_step_30417 : ((∑ v ∈ T, 84 / aux_sym_199 (cl v).2 + 168 * Φ.totalDegree : ℕ) : ℤ) <
      ((∑ v ∈ T, 84 * (aux_sym_9748 (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) := by
    rw [Nat.cast_add, e1, e2]
    rw [aux_sym_8385] at hK
    have h_step_7023 : (14 : ℤ) ≤ m.natDegree + r := by exact_mod_cast h_step_24143
    split_ifs at hK with aux_sym_10106
    · have hr' : (r : ℤ) = 7 - aI := by omega
      omega
    · have hr' : (r : ℤ) = 0 := by omega
      omega
  exact_mod_cast h_step_30417

end aux_sym_5611

theorem aux_sym_5611 : auxDef_9069 := by
  intro h_step_5478 h_step_16022 h_step_43160 n c f Φ L _ _ x y hP
  obtain ⟨T, hT, h_step_23456, hsum⟩ := aux_sym_5611.valuation_mvpoly_iff_of_complex_lem n c f Φ x y hP
  have h_step_34634 : aux_sym_5611.valuationMvpolyPolyDef c f Φ x y T → AuxNs1384 c f Φ x y := by
    rintro ⟨cl, aux_sym_446, hlt⟩
    refine ⟨T, cl, fun v => (hT v).trans (by simp only [aux_sym_5611.valuationComplexDef, and_assoc]), aux_sym_446, ?_⟩
    have h_step_35297 : ∑ v ∈ T, 84 * (aux_sym_9748 (v (Polynomial.aeval x f))).toNat = 84 * Φ.totalDegree * f.natDegree := by
      rw [mul_assoc, ← hsum, Finset.mul_sum]
    exact lt_of_lt_of_eq hlt h_step_35297
  by_cases hg : 2 ≤ aux_sym_2928 ℂ L
  · left
    apply h_step_34634
    have h2 := aux_sym_5611.mvpoly_poly_lt_of_valuation_lem_2 n c f Φ x y hP T hT hg
    refine ⟨fun _ => (0, 0), fun v _ => Or.inl rfl, ?_⟩
    have hm : aux_sym_199 0 = 1 := rfl
    simp only [hm, Nat.div_one]
    have key : ∀ v ∈ T, ((84 * (aux_sym_9748 (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) =
        84 + 84 * (aux_sym_9748 (v (Polynomial.aeval x f)) - 1) := by
      intro v aux_sym_6589
      have h1 := h_step_23456 v aux_sym_6589
      push_cast
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have hz : ((∑ v ∈ T, 84 + 168 * Φ.totalDegree : ℕ) : ℤ) <
        ((∑ v ∈ T, 84 * (aux_sym_9748 (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) := by
      rw [Nat.cast_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.mul_sum]
      push_cast
      simp only [Finset.sum_const, nsmul_eq_mul]
      linarith
    exact_mod_cast hz
  · have hg1 : aux_sym_2928 ℂ L ≤ 1 := by omega
    by_cases hW : auxDef_14074 ℂ (aux_sym_378 c 1 x y) fun _ e => e = 0 ∨ 7 ≤ e
    · right
      obtain ⟨hs0, aux_sym_8036, h_step_16059⟩ := hP.field.2.2.2.2
      obtain ⟨-, -, aux_sym_6778⟩ := aux_sym_5611.complex_eq_zero_of_valuation_mvpoly_lem n c f Φ x y hP T hT
      exact h_step_43160 L (aux_sym_378 c 1 x y) hP.field.1 hg1 hs0 aux_sym_8036 h_step_16059 aux_sym_6778 hW
    · left
      apply h_step_34634
      rcases h_step_16022 ℂ L hP.field.1 hg1 (aux_sym_5611.aux_sym_9495 hP.field.1) with ⟨t, ht⟩ | ⟨p, t, z, hp, aux_sym_8921, hD⟩
      · exact aux_sym_5611.of_valuation_mvpoly_lem_9         n c f Φ x y hP T hT t ht (h_step_5478 ℂ)
      · exact aux_sym_5611.of_valuation_mvpoly_lem_5         n c f Φ x y hP T hT p t z hp aux_sym_8921 hD hW

end aux_sym_5167.aux_sym_6426.Field
