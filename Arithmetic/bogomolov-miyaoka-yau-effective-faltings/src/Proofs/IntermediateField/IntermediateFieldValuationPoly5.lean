import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs3142

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aux_lem_391 {R A : Subalgebra k K} (h : R ≤ A) {y : K} (hy : IsIntegral R y) :
    IsIntegral A y := by
  obtain ⟨p, hp, hpy⟩ := hy
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, hp.map _, ?_⟩
  rw [eval₂_map]
  exact hpy

theorem aux_sym_1031 {A B : Subalgebra k K} (hAB : A ≤ B) [Algebra.FiniteType k B]
    (hint : ∀ b ∈ B, IsIntegral A b) :
    ∃ N : Submodule A K, N.FG ∧ ∀ y, y ∈ N ↔ y ∈ B := by
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k B).FG)
  set S : Set K := Subtype.val '' (s : Set B) with hS
  have hSB : ∀ y ∈ S, y ∈ B := by
    rintro _ ⟨b, -, rfl⟩
    exact b.2
  refine ⟨(Algebra.adjoin A S).toSubmodule,
    fg_adjoin_of_finite (s.finite_toSet.image _) (fun y hy => hint y (hSB y hy)), fun y => ?_⟩
  constructor
  · intro hy
    change y ∈ Algebra.adjoin A S at hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact hSB x hx
    | algebraMap a => exact hAB a.2
    | add x y _ _ hx hy => exact B.add_mem hx hy
    | mul x y _ _ hx hy => exact B.mul_mem hx hy
  · intro hy
    have h1 : B = Algebra.adjoin k S := by
      rw [hS, ← Subalgebra.coe_val, Algebra.adjoin_image, hs, Algebra.map_top, Subalgebra.range_val]
    have h2 : Algebra.adjoin k S ≤ (Algebra.adjoin A S).restrictScalars k :=
      Algebra.adjoin_le Algebra.subset_adjoin
    rw [h1] at hy
    exact h2 hy

theorem aux_decl_261 {A B : Subalgebra k K} (W : ValuationSubring K) (hAB : A ≤ B)
    (h_step_41714 : ∀ b ∈ B, b ∈ W) [Algebra.FiniteType k B] (hint : ∀ b ∈ B, IsIntegral A b)
    (p₁ p₂ : A) (h₁ : W.valuation (p₁ : K) < 1) (h₂ : W.valuation (p₂ : K) < 1)
    (hcov : ∀ b ∈ B, ∃ a ∈ A, ∃ β ∈ B, ∃ γ ∈ B, b = a + p₁ * β + p₂ * γ) :
    ∃ u ∈ A, W.valuation u = 1 ∧ ∀ b ∈ B, u * b ∈ A := by
  obtain ⟨N, h_step_52733, hN⟩ := aux_sym_1031 hAB hint
  set P : Submodule A K := 1
  set I : Ideal A := Ideal.span {p₁, p₂}
  have hle : N.map P.mkQ ≤ I • N.map P.mkQ := by
    rw [← Submodule.map_smul'']
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨a, ha, β, hβ, γ, hγ, rfl⟩ := hcov b ((hN b).1 hb)
    refine ⟨p₁ • β + p₂ • γ, Submodule.add_mem _
      (Submodule.smul_mem_smul (Ideal.subset_span (by simp)) ((hN β).2 hβ))
      (Submodule.smul_mem_smul (Ideal.subset_span (by simp)) ((hN γ).2 hγ)), ?_⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine Submodule.mem_one.2 ⟨⟨-a, A.neg_mem ha⟩, ?_⟩
    simp only [Algebra.smul_def]
    change -a = _
    simp
  obtain ⟨r, hr1, hr⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I _ (h_step_52733.map _) hle
  have aux_sym_6200 : ∀ c : A, W.valuation (c : K) ≤ 1 := fun c =>
    (W.valuation_le_one_iff _).2 (h_step_41714 _ (hAB c.2))
  have hI : W.valuation ((r - 1 : A) : K) < 1 := by
    obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hr1
    rw [← hcd]
    push_cast
    refine W.valuation.map_add_lt ?_ ?_
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (aux_sym_6200 c)) h₁
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (aux_sym_6200 d)) h₂
  refine ⟨r, r.2, ?_, fun b hb => ?_⟩
  · have : (r : K) = 1 + ((r - 1 : A) : K) := by push_cast; ring
    rw [this, W.valuation.map_add_eq_of_lt_left (by rwa [map_one]), map_one]
  · have := hr _ (Submodule.mem_map_of_mem ((hN b).2 hb))
    rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
    obtain ⟨y, hy⟩ := Submodule.mem_one.1 this
    rw [Algebra.smul_def] at hy
    change _ = (r : K) * b at hy
    rw [← hy]
    exact y.2

theorem aux_lem_114 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a b c : Γ} (hc : c ≠ 0)
    (h : a * c ≤ b * c) : a ≤ b := by
  exact le_of_mul_le_mul_right h (zero_lt_iff.2 hc)

theorem alg_hom_eq_lem_71 {P : ValuationSubring K} (hP : ∀ c : k, algebraMap k K c ∈ P) {c : k}
    (hc : c ≠ 0) : P.valuation (algebraMap k K c) = 1 := by
  have h1 := hP c
  have h2 := hP c⁻¹
  have hu : IsUnit (⟨algebraMap k K c, h1⟩ : P) :=
    IsUnit.of_mul_eq_one (⟨_, h2⟩ : P) (Subtype.ext (by
      change algebraMap k K c * algebraMap k K c⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]))
  exact (P.valuation_eq_one_iff _).1 hu

theorem aux_lem_2296 {P : ValuationSubring K} {f : K} (hf : f ≠ 0) :
    f⁻¹ ∉ P ↔ P.valuation f < 1 := by
  rw [← P.valuation_le_one_iff, not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hf), inv_inv]

theorem aux_ne_zero_lem_490 {P : ValuationSubring K} {f : K} (h : P.valuation f = 1) : f ≠ 0 := by
  rintro rfl
  simp at h

variable [PerfectField k]

theorem aux_decl_21 (h_step_2609 : finrankLinearMapDef_2) (h_step_24275 : subringDef_28) (hPa : AuxNs5072) (hPl : AuxNs2209)
    (h_step_28077 : auxDef_145 k K) (t : K) (W : ValuationSubring K) (ht : auxDef_12956 k t)
    (hW : Over k W) (h_step_26790 : t ∈ W) (h_step_40230 : W ≠ ⊤) :
    ∃ x ∈ aux_sym_354 k t, ∃ u ∈ Algebra.adjoin k {t, x}, W.valuation u = 1 ∧
      ∀ b ∈ aux_sym_354 k t, u * b ∈ Algebra.adjoin k {t, x} := by
  classical
  set B := aux_sym_354 k t with h_step_18648
  obtain ⟨⟨h_step_43811, -, -⟩, aux_sym_446, -⟩ := h_step_2609 k K h_step_28077 t ht.1
  have h_step_41714 : ∀ b ∈ B, b ∈ W := fun b hb => (aux_sym_446 W hW).2 h_step_26790 hb
  have : Algebra.FiniteType k B := h_step_43811.finiteType
  have : IsDedekindDomain B := h_step_43811.fld_1644
  obtain ⟨h_step_4076, h_step_46932, h_step_3927⟩ := h_step_24275 K B.toSubring h_step_43811.fld_1644 h_step_43811.fraction
  have h_step_6001 : ∀ f : K, (∀ P : ValuationSubring K, (B.toSubring : Set K) ⊆ P → f ∈ P) → f ∈ B :=
    fun f h => h_step_4076 B.toSubring le_rfl f h
  have h_step_30557 : (B.toSubring : Set K) ⊆ W := fun b hb => h_step_41714 b hb
  have : IsDiscreteValuationRing W := (((hPl k K h_step_28077).2.2.2 W hW).1 h_step_40230).1
  obtain ⟨ϖ, h_step_12447, h_step_47700, h_step_44170, hϖ⟩ : ∃ ϖ ∈ B, ϖ ≠ 0 ∧ W.valuation ϖ < 1 ∧
      ∀ f : K, W.valuation f < 1 → ∃ w : K, W.valuation w ≤ 1 ∧ f = w * ϖ := by
    obtain ⟨h_step_47251, aux_sym_5293⟩ := IsDiscreteValuationRing.exists_irreducible W
    have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer h_step_47251).1 aux_sym_5293
    obtain ⟨s, hs, aux_sym_4750, h_step_39416⟩ := (h_step_3927 W h_step_30557).1 (h_step_47251 : K) h_step_47251.2
    have hs0 : s ≠ 0 := aux_ne_zero_lem_490 aux_sym_4750
    have h_step_44064 : (h_step_47251 : K) ≠ 0 := fun h => aux_sym_5293.ne_zero (Subtype.ext h)
    refine ⟨s * h_step_47251, h_step_39416, mul_ne_zero hs0 h_step_44064, ?_, fun f hf => ?_⟩
    · rw [map_mul, aux_sym_4750, one_mul]
      exact (W.valuation_lt_one_iff h_step_47251).1 (by rw [hmax]; exact Ideal.mem_span_singleton_self _)
    · have h_step_44254 : f ∈ W := (W.valuation_le_one_iff f).1 hf.le
      have hm : (⟨f, h_step_44254⟩ : W) ∈ IsLocalRing.maximalIdeal W := (W.valuation_lt_one_iff _).2 hf
      rw [hmax] at hm
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hm
      refine ⟨a * s⁻¹, ?_, ?_⟩
      · rw [map_mul, map_inv₀, aux_sym_4750, inv_one, mul_one]
        exact (W.valuation_le_one_iff _).2 a.2
      · have : f = a * h_step_47251 := (congrArg Subtype.val ha).symm
        rw [this]
        field_simp
  have h_step_4288 : ∀ f : K, W.valuation f < 1 → W.valuation f ≤ W.valuation ϖ := by
    intro f hf
    obtain ⟨w, hw, rfl⟩ := hϖ f hf
    rw [map_mul]
    exact mul_le_of_le_one_left' hw
  set φ : B →+* W := (B.val.toRingHom).codRestrict W (fun b => h_step_41714 b b.2)
  set Q : Ideal B := (IsLocalRing.maximalIdeal W).comap φ
  have h_step_5727 : ∀ b : B, b ∈ Q ↔ W.valuation (b : K) < 1 := fun b => W.valuation_lt_one_iff (φ b)
  have h_step_39640 : Q.IsMaximal := by
    refine Ring.DimensionLEOne.maximalOfPrime ?_ inferInstance
    intro h
    have : (⟨ϖ, h_step_12447⟩ : B) ∈ Q := (h_step_5727 _).2 h_step_44170
    rw [h, Ideal.mem_bot] at this
    exact h_step_47700 (congrArg Subtype.val this)
  letI : Field (B ⧸ Q) := Ideal.Quotient.field Q
  have : Algebra.FiniteType k (B ⧸ Q) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Q) (Ideal.Quotient.mkₐ_surjective k Q)
  have : Module.Finite k (B ⧸ Q) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ Q)
  have : Algebra.IsSeparable k (B ⧸ Q) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have aux_sym_1068 : ∀ (b : B) (p : k[X]),
      Ideal.Quotient.mk Q (aeval b p) = aeval (Ideal.Quotient.mk Q b) p :=
    fun b p => (aeval_algHom_apply (Ideal.Quotient.mkₐ k Q) b p).symm
  obtain ⟨α0, hα0⟩ := Field.exists_primitive_element k (B ⧸ Q)
  obtain ⟨α, h_step_35195, h_step_40504⟩ : ∃ α : B ⧸ Q, k⟮α⟯ = ⊤ ∧ α ≠ 0 := by
    by_cases h : α0 = 0
    · refine ⟨1, ?_, one_ne_zero⟩
      rw [IntermediateField.adjoin_one, ← hα0, h, IntermediateField.adjoin_zero]
    · exact ⟨α0, hα0, h⟩
  have hgen : ∀ z : B ⧸ Q, ∃ p : k[X], aeval α p = z := by
    intro z
    have : z ∈ (k⟮α⟯).toSubalgebra := by rw [h_step_35195]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic α), Algebra.adjoin_singleton_eq_range_aeval] at this
    obtain ⟨p, hp⟩ := this
    exact ⟨p, hp⟩
  set g := minpoly k α with h_step_45057
  have hsep : g.Separable := Algebra.IsSeparable.isSeparable k α
  have hg0 : g.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero (Algebra.IsIntegral.isIntegral α) h_step_40504
  have h_step_9240 : aeval α g = 0 := minpoly.aeval k α
  have h_step_20935 : t ∈ B := by
    rw [h_step_18648, aux_sym_354, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
    exact isIntegral_algebraMap (R := Algebra.adjoin k {t}) (A := K)
      (x := ⟨t, Algebra.subset_adjoin rfl⟩)
  set aux_sym_1948 : B := ⟨t, h_step_20935⟩
  set h_step_9880 := minpoly k (Ideal.Quotient.mk Q aux_sym_1948)
  set h_step_51895 : K := aeval t h_step_9880 with h_step_24693
  have h_step_55006 : h_step_51895 ∈ B := by
    rw [h_step_24693, show t = (aux_sym_1948 : K) from rfl, ← aeval_subalgebra_coe]
    exact (aeval aux_sym_1948 h_step_9880).2
  have h_step_54385 : W.valuation h_step_51895 < 1 := by
    have : aeval aux_sym_1948 h_step_9880 ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, aux_sym_1068]
      exact minpoly.aeval k _
    rw [h_step_5727, aeval_subalgebra_coe] at this
    exact this
  have h_step_21620 : h_step_51895 ≠ 0 := fun h0 =>
    ht.1 ⟨h_step_9880, minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), h0⟩

  have h_step_33703 : ∀ b ∈ B, W.valuation b ≤ 1 := fun b hb => (W.valuation_le_one_iff b).2 (h_step_41714 b hb)
  have hcoe : ∀ (b : B) (p : k[X]), ((aeval b p : B) : K) = aeval (b : K) p :=
    fun b p => aeval_subalgebra_coe p B b
  obtain ⟨x0, hx0⟩ := Ideal.Quotient.mk_surjective α
  obtain ⟨x1, h_step_33073, hx1⟩ : ∃ x1 : B, Ideal.Quotient.mk Q x1 = α ∧
      ¬ W.valuation (aeval (x1 : K) g) ≤ W.valuation ϖ ^ 2 := by
    by_contra hcon
    push_neg at hcon
    set h_step_17202 : B := ⟨ϖ, h_step_12447⟩
    have h_step_7238 : h_step_17202 ∈ Q := (h_step_5727 _).2 h_step_44170
    have e0 := hcon x0 hx0
    have e1 := hcon (x0 + h_step_17202) (by rw [map_add, hx0, Ideal.Quotient.eq_zero_iff_mem.2 h_step_7238, add_zero])
    obtain ⟨c, hc⟩ := binomExpansion (g.map (algebraMap k B)) x0 h_step_17202
    rw [derivative_map, eval_map_algebraMap, eval_map_algebraMap, eval_map_algebraMap] at hc
    have hc' := congrArg Subtype.val hc
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, hcoe] at hc' e1
    have key : aeval (x0 : K) (derivative g) * ϖ =
        aeval ((x0 : K) + ϖ) g - aeval (x0 : K) g - (c : K) * ϖ ^ 2 := by
      rw [hc']
      ring
    have hle : W.valuation (aeval (x0 : K) (derivative g)) * W.valuation ϖ ≤
        W.valuation ϖ * W.valuation ϖ := by
      rw [← map_mul, key, ← pow_two]
      refine W.valuation.map_sub_le (W.valuation.map_sub_le e1 e0) ?_
      rw [map_mul, map_pow]
      exact mul_le_of_le_one_left' (h_step_33703 _ c.2)
    have aux_sym_2511 : W.valuation (aeval (x0 : K) (derivative g)) < 1 :=
      lt_of_le_of_lt (aux_lem_114 (by simpa using h_step_47700) hle) h_step_44170
    have : Ideal.Quotient.mk Q (aeval x0 (derivative g)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 ((h_step_5727 _).2 (by rwa [hcoe]))
    rw [aux_sym_1068, hx0] at this
    exact hsep.aeval_derivative_ne_zero h_step_9240 this

  have h_step_35815 : ∀ P : ValuationSubring K, (B.toSubring : Set K) ⊆ P → h_step_51895 ∈ P := fun P hP => hP h_step_55006
  set S : Finset (ValuationSubring K) := (h_step_46932 h_step_51895⁻¹).toFinset with h_step_38171
  have h_step_5151 : ∀ P, P ∈ S ↔ (B.toSubring : Set K) ⊆ P ∧ P.valuation h_step_51895 < 1 := by
    intro P
    rw [h_step_38171, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, aux_lem_2296 h_step_21620]
  have h_step_18403 : W ∈ S := (h_step_5151 W).2 ⟨h_step_30557, h_step_54385⟩
  have h_step_53235 : h_step_51895 ^ 2 ≠ 0 := pow_ne_zero 2 h_step_21620
  obtain ⟨x, hxS, h_step_30374⟩ := hPa K B.toSubring h_step_43811.fld_1644 h_step_43811.fraction S
    (fun P => if P = W then (x1 : K) else 0) (h_step_51895 ^ 2)⁻¹ (fun P hP => ((h_step_5151 P).1 hP).1)
  have hsplit : ∀ P : ValuationSubring K, ∀ a : K,
      x - a = h_step_51895 ^ 2 * ((h_step_51895 ^ 2)⁻¹ * (x - a)) := fun P a => by field_simp
  have hxB : x ∈ B := h_step_6001 x fun P hP => by
    by_cases h_step_32314 : P ∈ S
    · have h_step_42067 : (if P = W then (x1 : K) else 0) ∈ P := by
        split_ifs
        · exact hP x1.2
        · exact P.zero_mem
      have := add_mem h_step_42067 (mul_mem (pow_mem (h_step_35815 P hP) 2) (hxS P h_step_32314))
      rwa [← hsplit P, add_sub_cancel] at this
    · exact h_step_30374 P h_step_32314 hP
  have hxW : W.valuation (x - x1) ≤ W.valuation ϖ ^ 2 := by
    have h1 := hxS W h_step_18403
    rw [if_pos rfl] at h1
    rw [hsplit W, map_mul, map_pow]
    exact le_trans (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 h1))
      (pow_le_pow_left' (h_step_4288 _ h_step_54385) 2)
  have hxP : ∀ P ∈ S, P ≠ W → P.valuation x < 1 := by
    intro P h_step_32314 h_step_42658
    have h1 := hxS P h_step_32314
    rw [if_neg h_step_42658, sub_zero] at h1
    have : x = h_step_51895 ^ 2 * ((h_step_51895 ^ 2)⁻¹ * x) := by field_simp
    rw [this, map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((P.valuation_le_one_iff _).2 h1))
      (pow_lt_one' ((h_step_5151 P).1 h_step_32314).2 two_ne_zero)
  set h_step_35227 : B := ⟨x, hxB⟩
  have h_step_5132 : W.valuation ϖ ^ 2 < 1 := pow_lt_one' h_step_44170 two_ne_zero
  have h_step_2897 : Ideal.Quotient.mk Q h_step_35227 = α := by
    rw [← h_step_33073, Ideal.Quotient.eq, h_step_5727]
    exact lt_of_le_of_lt hxW h_step_5132

  have h_step_30259 : ∀ p : k[X], aeval x p ∈ B := fun p => by
    rw [show x = (h_step_35227 : K) from rfl, ← hcoe]
    exact (aeval h_step_35227 p).2
  obtain ⟨hx, h_step_5469⟩ : ∃ y : K, y = aeval x g := ⟨_, rfl⟩
  have h_step_7458 : hx ∈ B := h_step_5469 ▸ h_step_30259 g
  have hdiff : W.valuation (hx - aeval (x1 : K) g) ≤ W.valuation ϖ ^ 2 := by
    obtain ⟨d, hd⟩ := sub_dvd_eval_sub h_step_35227 x1 (g.map (algebraMap k B))
    rw [eval_map_algebraMap, eval_map_algebraMap] at hd
    have hd' := congrArg Subtype.val hd
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, hcoe] at hd'
    rw [h_step_5469, show x = (h_step_35227 : K) from rfl, hd', map_mul]
    exact le_trans (mul_le_of_le_one_right' (h_step_33703 _ d.2)) hxW
  have h_step_22804 : W.valuation hx < 1 := by
    have : aeval h_step_35227 g ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, aux_sym_1068, h_step_2897, h_step_9240]
    rw [h_step_5727, hcoe] at this
    rwa [h_step_5469]
  have h_step_52505 : ¬ W.valuation hx ≤ W.valuation ϖ ^ 2 := fun h => hx1 (by
    have e : aeval (x1 : K) g = hx - (hx - aeval (x1 : K) g) := by ring
    rw [e]
    exact W.valuation.map_sub_le h hdiff)
  have h_step_40449 : hx ≠ 0 := fun h0 => h_step_52505 (by rw [h0, map_zero]; exact zero_le')
  have h_step_21147 : ∀ f : K, W.valuation f < 1 → W.valuation f ≤ W.valuation hx := by
    obtain ⟨w, hw, hwe⟩ := hϖ hx h_step_22804
    have hw1 : W.valuation w = 1 := by
      refine le_antisymm hw (not_lt.1 fun hlt => h_step_52505 ?_)
      obtain ⟨w', hw', h_step_47400⟩ := hϖ w hlt
      rw [hwe, h_step_47400, map_mul, map_mul, pow_two, mul_assoc]
      exact mul_le_of_le_one_left' hw'
    intro f hf
    rw [hwe, map_mul, hw1, one_mul]
    exact h_step_4288 f hf
  have h_step_36801 : ∀ P ∈ S, P ≠ W → P.valuation hx = 1 := by
    intro P h_step_32314 h_step_42658
    have hP := ((h_step_5151 P).1 h_step_32314).1
    have h_step_13890 : ∀ c : k, algebraMap k K c ∈ P := fun c => hP (B.algebraMap_mem c)
    have e := congrArg (aeval x) (divX_mul_X_add g)
    simp only [map_add, map_mul, aeval_X, aeval_C] at e
    rw [h_step_5469, ← e]
    refine (P.valuation.map_add_eq_of_lt_right ?_).trans (alg_hom_eq_lem_71 h_step_13890 hg0)
    rw [alg_hom_eq_lem_71 h_step_13890 hg0, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((P.valuation_le_one_iff _).2 (hP (h_step_30259 _))))
      (hxP P h_step_32314 h_step_42658)

  have h_step_18925 : ∀ q ∈ B, W.valuation q < 1 → ∃ β ∈ B, ∃ γ ∈ B, q = h_step_51895 * β + hx * γ := by
    intro q h_step_40234 aux_sym_1386
    have h_step_38416 : ∀ P ∈ S, q / hx ∈ P := by
      intro P hP
      rw [← P.valuation_le_one_iff, map_div₀]
      by_cases h_step_42658 : P = W
      · subst h_step_42658
        exact (div_le_one₀ (zero_lt_iff.2 (by simpa using h_step_40449))).2 (h_step_21147 q aux_sym_1386)
      · rw [h_step_36801 P hP h_step_42658, div_one, P.valuation_le_one_iff]
        exact ((h_step_5151 P).1 hP).1 h_step_40234
    obtain ⟨γ, h_step_32501, h_step_28912⟩ := hPa K B.toSubring h_step_43811.fld_1644 h_step_43811.fraction S
      (fun _ => q / hx) h_step_51895⁻¹ (fun P hP => ((h_step_5151 P).1 hP).1)
    have h_step_43724 : γ ∈ B := h_step_6001 γ fun P hP => by
      by_cases h_step_32314 : P ∈ S
      · have e : γ = q / hx + h_step_51895 * (h_step_51895⁻¹ * (γ - q / hx)) := by field_simp; ring
        rw [e]
        exact add_mem (h_step_38416 P h_step_32314) (mul_mem (h_step_35815 P hP) (h_step_32501 P h_step_32314))
      · exact h_step_28912 P h_step_32314 hP
    refine ⟨(q - hx * γ) / h_step_51895, h_step_6001 _ fun P hP => ?_, γ, h_step_43724, by field_simp; ring⟩
    by_cases h_step_32314 : P ∈ S
    · have e : (q - hx * γ) / h_step_51895 = -hx * (h_step_51895⁻¹ * (γ - q / hx)) := by field_simp; ring
      rw [e]
      exact mul_mem (neg_mem (hP h_step_7458)) (h_step_32501 P h_step_32314)
    · have hinv : h_step_51895⁻¹ ∈ P := by
        by_contra hc
        exact h_step_32314 ((h_step_5151 P).2 ⟨hP, (aux_lem_2296 h_step_21620).1 hc⟩)
      rw [div_eq_mul_inv]
      exact mul_mem (sub_mem (hP h_step_40234) (mul_mem (hP h_step_7458) (hP h_step_43724))) hinv
  have hsx : ({x} : Set K) ⊆ {t, x} := Set.singleton_subset_iff.2 (Set.mem_insert_of_mem t rfl)
  have hst : ({t} : Set K) ⊆ {t, x} := Set.singleton_subset_iff.2 (Set.mem_insert t {x})
  have hAB : Algebra.adjoin k {t, x} ≤ B := Algebra.adjoin_le (by
    rintro y (rfl | rfl)
    exacts [h_step_20935, hxB])
  have hint : ∀ b ∈ B, IsIntegral (Algebra.adjoin k {t, x}) b := by
    intro b hb
    rw [h_step_18648, aux_sym_354, Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at hb
    exact aux_lem_391 (Algebra.adjoin_mono hst) hb
  have hA1 : h_step_51895 ∈ Algebra.adjoin k {t, x} :=
    Algebra.adjoin_mono hst (aeval_mem_adjoin_singleton k t)
  have hA2 : hx ∈ Algebra.adjoin k {t, x} :=
    h_step_5469 ▸ Algebra.adjoin_mono hsx (aeval_mem_adjoin_singleton k x)
  obtain ⟨u, h_step_33724, hu1, aux_sym_1520⟩ := aux_decl_261 W hAB h_step_41714 hint ⟨h_step_51895, hA1⟩ ⟨hx, hA2⟩ h_step_54385 h_step_22804 (by
    intro b hb
    obtain ⟨p, hp⟩ := hgen (Ideal.Quotient.mk Q ⟨b, hb⟩)
    have hq : W.valuation (b - aeval x p) < 1 := by
      have : (⟨b, hb⟩ - aeval h_step_35227 p : B) ∈ Q := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, aux_sym_1068, h_step_2897, hp, sub_self]
      have := (h_step_5727 _).1 this
      rw [Subalgebra.coe_sub, hcoe] at this
      exact this
    obtain ⟨β, hβ, γ, hγ, h_step_12378⟩ := h_step_18925 _ (B.sub_mem hb (h_step_30259 p)) hq
    refine ⟨aeval x p, Algebra.adjoin_mono hsx (aeval_mem_adjoin_singleton k x), β, hβ, γ, hγ, ?_⟩
    change b = aeval x p + h_step_51895 * β + hx * γ
    linear_combination h_step_12378)
  exact ⟨x, hxB, u, h_step_33724, hu1, aux_sym_1520⟩

end AuxNs3142

theorem AuxNs3142 : AuxNs1966 := by
  intro _ _ h_step_2609 h_step_24275 hPa hPl k K _ _ _ _ h_step_28077 t W ht hW h_step_26790
  by_cases h_step_40230 : W = ⊤
  · obtain ⟨W', hW', hinv⟩ : ∃ W' : ValuationSubring K, Over k W' ∧ t⁻¹ ∉ W' := by
      by_contra hcon
      push_neg at hcon
      exact ht.1 (IsAlgebraic.inv_iff.1 (((hPl k K h_step_28077).2.1 t⁻¹).1 hcon))
    have h_step_5118 : t ∈ W' := (W'.mem_or_inv_mem t).resolve_right hinv
    have h_step_46389 : W' ≠ ⊤ := fun h => hinv (h ▸ trivial)
    obtain ⟨x, hx, u, hu, hu1, aux_sym_1520⟩ :=
      AuxNs3142.aux_decl_21 h_step_2609 h_step_24275 hPa hPl h_step_28077 t W' ht hW' h_step_5118 h_step_46389
    refine ⟨x, hx, u, hu, ?_, aux_sym_1520⟩
    subst h_step_40230
    have hu0 : u ≠ 0 := AuxNs3142.aux_ne_zero_lem_490 hu1
    exact (ValuationSubring.valuation_eq_one_iff ⊤ ⟨u, trivial⟩).1
      (IsUnit.of_mul_eq_one (⟨u⁻¹, trivial⟩ : (⊤ : ValuationSubring K))
        (Subtype.ext (mul_inv_cancel₀ hu0)))
  · exact AuxNs3142.aux_decl_21 h_step_2609 h_step_24275 hPa hPl h_step_28077 t W ht hW h_step_26790 h_step_40230

end aux_sym_5167.AuxNs2369
