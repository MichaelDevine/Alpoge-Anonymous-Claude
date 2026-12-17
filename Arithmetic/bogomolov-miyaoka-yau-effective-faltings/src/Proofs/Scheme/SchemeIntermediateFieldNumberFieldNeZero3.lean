import Proofs.Scheme.IntegralSchemeIntermediateFieldDefs

noncomputable section

namespace aux_sym_5167.AuxNs6225.Scheme

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs2369 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace AuxNs2178

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem aux_sym_242 {F K : Type} [Field F] [Field K] [Algebra F K] (hK : auxDef_3164 F K) (s b : K) :
    ∃ P : MvPolynomial (Fin 2) F, P ≠ 0 ∧ MvPolynomial.aeval ![s, b] P = 0 := by
  obtain ⟨⟨t, -, hfin⟩, -⟩ := hK
  have h1 : Algebra.trdeg F K ≤ 1 := by
    have : Algebra.IsAlgebraic F⟮t⟯ K := Algebra.IsAlgebraic.of_finite _ _
    have : Algebra.IsAlgebraic (Algebra.adjoin F ({t} : Set K)) K :=
      Algebra.IsAlgebraic.trans (Algebra.adjoin F ({t} : Set K)) F⟮t⟯ K
    simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk F ({t} : Set K)
  by_contra h
  push Not at h
  have hind : AlgebraicIndependent F ![s, b] := by
    rw [algebraicIndependent_iff]
    intro p hp
    by_contra aux_sym_8036
    exact h p aux_sym_8036 hp
  have h2 := hind.cardinalMk_le_trdeg
  simp at h2
  have := h2.trans h1
  norm_num at this

theorem aux_decl_52 {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
    (B : Subalgebra O K)
    (h_step_23599 : ∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] B)) :
    ((IsLocalRing.maximalIdeal O).map (algebraMap O B)).IsRadical := by
  let _ : Field (O ⧸ IsLocalRing.maximalIdeal O) := Ideal.Quotient.field _
  have := h_step_23599 (O ⧸ IsLocalRing.maximalIdeal O)
  rw [Ideal.isRadical_iff_quotient_reduced]
  exact isReduced_of_injective
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B (IsLocalRing.maximalIdeal O))
    (AlgEquiv.injective _)

theorem alg_hom_lem_212 {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}
    {W : ValuationSubring K} (hW : AuxNs4698 O W) (a : F) (ha : O.valuation a < 1) :
    W.valuation (algebraMap F K a) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at ha ⊢
  rcases ha with h | h
  · left
    simp [h]
  · right
    rw [← map_inv₀, hW]
    exact h

theorem aux_lem_1127 {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}
    {W : ValuationSubring K} (hW : AuxNs4698 O W) (a : F) (ha : a ∈ O) :
    W.valuation (algebraMap F K a) ≤ 1 :=
  (ValuationSubring.valuation_le_one_iff _ _).mpr ((hW a).mpr ha)

end AuxNs2178

namespace AuxNs2178

theorem aux_sym_110 {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}
    {W V : ValuationSubring K} (hW : AuxNs4698 O W) {B : Subalgebra O K} {s b : K}
    (hs : s ∈ B) (hb : b ∈ B) (h_step_41714 : (B : Set K) ⊆ W) (h_step_36524 : (B : Set K) ⊆ V)
    (hVW : ∀ x ∈ B, V.valuation x < 1 → W.valuation x < 1)
    (h_step_28077 : ∀ a : F, a ∈ O → O.valuation a < 1 → V.valuation (algebraMap F K a) < 1)
    (h_step_12165 : W.valuation s < 1) (h_step_7101 : V.valuation s = 1)
    (P : MvPolynomial (Fin 2) F) (hP0 : P ≠ 0) (hP : MvPolynomial.aeval ![s, b] P = 0) :
    ∃ p : Polynomial O, p.Monic ∧ Polynomial.aeval b p ∈ W.nonunits := by
  classical
  have hsupp : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    simpa using hP0
  obtain ⟨m₀, h_step_50743, hm₀⟩ := Finset.exists_max_image P.support
    (fun m => O.valuation (P.coeff m)) hsupp
  have hc0 : P.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.mp h_step_50743
  set c : (Fin 2 →₀ ℕ) → F := fun m => (P.coeff m₀)⁻¹ * P.coeff m with h_step_47321
  have h_step_29086 : ∀ m, c m ∈ O := by
    intro m
    by_cases hm : m ∈ P.support
    · rw [← ValuationSubring.valuation_le_one_iff, h_step_47321, map_mul, map_inv₀]
      have hpos : O.valuation (P.coeff m₀) ≠ 0 := by simpa using hc0
      rw [inv_mul_le_iff₀ (zero_lt_iff.mpr hpos), mul_one]
      exact hm₀ m hm
    · simp [h_step_47321, MvPolynomial.notMem_support_iff.mp hm]
  have h_step_18828 : c m₀ = 1 := inv_mul_cancel₀ hc0
  have hrel : ∑ m ∈ P.support, algebraMap F K (c m) * s ^ (m 0) * b ^ (m 1) = 0 := by
    have h1 : ∑ m ∈ P.support, algebraMap F K (P.coeff m) * s ^ (m 0) * b ^ (m 1) = 0 := by
      rw [← hP, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      simp [Fin.prod_univ_two, mul_assoc]
    simp only [h_step_47321, map_mul, mul_assoc]
    rw [← Finset.mul_sum]
    simp only [← mul_assoc, h1, mul_zero]
  set S := P.support with h_step_38171
  set U := S.filter (fun m => O.valuation (c m) = 1) with h_step_6651
  have hcle : ∀ m, O.valuation (c m) ≤ 1 := fun m =>
    (ValuationSubring.valuation_le_one_iff _ _).mpr (h_step_29086 m)
  have h_step_13830 : ∀ m ∈ S, m ∉ U → O.valuation (c m) < 1 := by
    intro m hm h_step_1791
    refine lt_of_le_of_ne (hcle m) ?_
    intro h
    exact h_step_1791 (Finset.mem_filter.mpr ⟨hm, h⟩)
  have h_step_32642 : m₀ ∈ U := Finset.mem_filter.mpr ⟨h_step_50743, by rw [h_step_18828, map_one]⟩
  obtain ⟨m₁, h_step_31831, hm₁⟩ := Finset.exists_min_image U (fun m => m 0) ⟨m₀, h_step_32642⟩
  set k := m₁ 0 with h_step_4589
  set E := U.filter (fun m => m 0 = k) with h_step_41183
  have h_step_26708 : m₁ ∈ E := Finset.mem_filter.mpr ⟨h_step_31831, rfl⟩
  obtain ⟨m₂, h_step_9541, hm₂⟩ := Finset.exists_max_image E (fun m => m 1) ⟨m₁, h_step_26708⟩
  set e := m₂ 1 with h_step_43349
  obtain ⟨h_step_4468, h_step_36217⟩ := Finset.mem_filter.mp h_step_9541
  obtain ⟨h_step_9416, hu1⟩ := Finset.mem_filter.mp h_step_4468
  set u := c m₂ with h_step_37092
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, map_zero] at hu1
    exact zero_ne_one hu1
  have h_step_25764 : u⁻¹ ∈ O := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, hu1, inv_one]
  have hvb : W.valuation b ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).mpr (h_step_41714 hb)
  have hwb : V.valuation b ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).mpr (h_step_36524 hb)
  have h_step_30259 : ∀ m, algebraMap F K (c m) ∈ B := fun m => B.algebraMap_mem ⟨c m, h_step_29086 m⟩
  set aux_sym_10384 := ∑ m ∈ S.filter (fun m => ¬ m 0 < k), algebraMap F K (c m) * s ^ (m 0 - k) * b ^ (m 1)
    with h_step_35404
  have hsplit : s ^ k * aux_sym_10384 =
      - ∑ m ∈ S.filter (fun m => m 0 < k), algebraMap F K (c m) * s ^ (m 0) * b ^ (m 1) := by
    rw [eq_neg_iff_add_eq_zero, ← hrel, ← Finset.sum_filter_add_sum_filter_not S (fun m => m 0 < k),
      add_comm, h_step_35404, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro m hm
    have hm' : k ≤ m 0 := not_lt.mp (Finset.mem_filter.mp hm).2
    rw [show s ^ (m 0) = s ^ k * s ^ (m 0 - k) by rw [← pow_add, Nat.add_sub_cancel' hm']]
    ring
  have h_step_10583 : V.valuation
      (∑ m ∈ S.filter (fun m => m 0 < k), algebraMap F K (c m) * s ^ (m 0) * b ^ (m 1)) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun m hm => ?_
    obtain ⟨h_step_19773, aux_sym_1068⟩ := Finset.mem_filter.mp hm
    have h_step_1791 : m ∉ U := fun h => (not_le.mpr aux_sym_1068) (hm₁ m h)
    have h1 := h_step_28077 (c m) (h_step_29086 m) (h_step_13830 m h_step_19773 h_step_1791)
    rw [map_mul, map_mul, map_pow, h_step_7101, one_pow, mul_one]
    calc V.valuation (algebraMap F K (c m)) * V.valuation (b ^ (m 1))
        ≤ V.valuation (algebraMap F K (c m)) * 1 := by
          gcongr
          rw [map_pow]
          exact pow_le_one₀ zero_le hwb
      _ < 1 := by rw [mul_one]; exact h1
  have h_step_47833 : aux_sym_10384 ∈ B := Subalgebra.sum_mem _ fun m _ =>
    mul_mem (mul_mem (h_step_30259 m) (pow_mem hs _)) (pow_mem hb _)
  have h_step_46369 : V.valuation aux_sym_10384 < 1 := by
    have h : V.valuation (s ^ k * aux_sym_10384) = V.valuation aux_sym_10384 := by
      rw [map_mul, map_pow, h_step_7101, one_pow, one_mul]
    rw [← h, hsplit, Valuation.map_neg]
    exact h_step_10583
  have h_step_41411 := hVW aux_sym_10384 h_step_47833 h_step_46369
  set S' := S.filter (fun m => ¬ m 0 < k) with h_step_9936
  set f : (Fin 2 →₀ ℕ) → K := fun m => algebraMap F K (c m) * s ^ (m 0 - k) * b ^ (m 1) with h_step_21895
  have h_step_49598 := Finset.sum_filter_add_sum_filter_not S' (fun m => m 0 = k) f
  have aux_sym_3543 : W.valuation (∑ m ∈ S'.filter (fun m => ¬ m 0 = k), f m) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun m hm => ?_
    obtain ⟨h_step_55288, aux_sym_1068⟩ := Finset.mem_filter.mp hm
    have h_step_19234 : k ≤ m 0 := not_lt.mp (Finset.mem_filter.mp h_step_55288).2
    have hpos : m 0 - k ≠ 0 := by omega
    rw [h_step_21895, map_mul, map_mul, map_pow, map_pow]
    have ha := aux_lem_1127 hW (c m) (h_step_29086 m)
    have aux_sym_2720 : W.valuation s ^ (m 0 - k) < 1 := pow_lt_one₀ zero_le h_step_12165 hpos
    have aux_sym_6233 : W.valuation b ^ (m 1) ≤ 1 := pow_le_one₀ zero_le hvb
    calc W.valuation (algebraMap F K (c m)) * W.valuation s ^ (m 0 - k) * W.valuation b ^ (m 1)
        ≤ 1 * W.valuation s ^ (m 0 - k) * 1 := by gcongr
      _ < 1 := by rw [one_mul, mul_one]; exact aux_sym_2720
  have hv1 : W.valuation (∑ m ∈ S'.filter (fun m => m 0 = k), f m) < 1 := by
    have h := Valuation.map_sub_lt _ (show W.valuation aux_sym_10384 < 1 from h_step_41411) aux_sym_3543
    rwa [h_step_35404, ← h_step_49598, add_sub_cancel_right] at h
  set aux_sym_5432 := S'.filter (fun m => m 0 = k) with h_step_46760
  have h_step_6269 := Finset.sum_filter_add_sum_filter_not aux_sym_5432 (fun m => m 1 ≤ e) f
  have h_step_4784 : W.valuation (∑ m ∈ aux_sym_5432.filter (fun m => ¬ m 1 ≤ e), f m) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun m hm => ?_
    obtain ⟨h_step_37901, h_step_2717⟩ := Finset.mem_filter.mp hm
    obtain ⟨h_step_55288, aux_sym_1068⟩ := Finset.mem_filter.mp h_step_37901
    have h_step_19773 : m ∈ S := (Finset.mem_filter.mp h_step_55288).1
    have h_step_1791 : m ∉ U := fun h => h_step_2717 (hm₂ m (Finset.mem_filter.mpr ⟨h, aux_sym_1068⟩))
    have ha := alg_hom_lem_212 hW (c m) (h_step_13830 m h_step_19773 h_step_1791)
    rw [h_step_21895, map_mul, map_mul, map_pow, map_pow]
    have aux_sym_2720 : W.valuation s ^ (m 0 - k) ≤ 1 := pow_le_one₀ zero_le h_step_12165.le
    have aux_sym_6233 : W.valuation b ^ (m 1) ≤ 1 := pow_le_one₀ zero_le hvb
    calc W.valuation (algebraMap F K (c m)) * W.valuation s ^ (m 0 - k) * W.valuation b ^ (m 1)
        ≤ W.valuation (algebraMap F K (c m)) * 1 * 1 := by gcongr
      _ < 1 := by rw [mul_one, mul_one]; exact ha
  have h_step_38136 : W.valuation (∑ m ∈ aux_sym_5432.filter (fun m => m 1 ≤ e), f m) < 1 := by
    have h := Valuation.map_sub_lt _ hv1 h_step_4784
    rwa [← h_step_6269, add_sub_cancel_right] at h
  set aux_sym_10123 := aux_sym_5432.filter (fun m => m 1 ≤ e) with h_step_22359
  have h_step_20794 : m₂ ∈ aux_sym_10123 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h_step_9416, ?_⟩, h_step_36217⟩,
      le_rfl⟩
    omega
  have h_step_55899 : ∀ m ∈ aux_sym_10123, m 0 = k ∧ m 1 ≤ e := fun m hm =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2, (Finset.mem_filter.mp hm).2⟩
  let h_step_42461 : (Fin 2 →₀ ℕ) → O := fun m => ⟨c m * u⁻¹, mul_mem (h_step_29086 m) h_step_25764⟩
  have h_step_23484 : h_step_42461 m₂ = 1 := Subtype.ext (by simp [h_step_42461, ← h_step_37092, mul_inv_cancel₀ hu0])
  set g : Polynomial O := ∑ m ∈ aux_sym_10123, Polynomial.C (h_step_42461 m) * Polynomial.X ^ (m 1) with h_step_45057
  refine ⟨g, ?_, ?_⟩
  · rw [h_step_45057, ← Finset.add_sum_erase aux_sym_10123 _ h_step_20794, h_step_23484, map_one, one_mul]
    apply Polynomial.monic_X_pow_add
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe e)).mpr fun m hm => ?_
    obtain ⟨h_step_11822, h_step_46239⟩ := Finset.mem_erase.mp hm
    obtain ⟨aux_sym_1068, h_step_2717⟩ := h_step_55899 m h_step_46239
    have aux_sym_8036 : m 1 ≠ e := by
      intro h
      apply h_step_11822
      ext i
      fin_cases i
      · simp [aux_sym_1068, h_step_36217]
      · simp [h, h_step_43349]
    refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
    exact WithBot.coe_lt_coe.mpr (lt_of_le_of_ne h_step_2717 aux_sym_8036)
  · have hg : Polynomial.aeval b g = algebraMap F K u⁻¹ * ∑ m ∈ aux_sym_10123, f m := by
      rw [h_step_45057, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      obtain ⟨aux_sym_1068, -⟩ := h_step_55899 m hm
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, h_step_21895]
      simp only [aux_sym_1068, Nat.sub_self, pow_zero, mul_one]
      change algebraMap F K (c m * u⁻¹) * b ^ (m 1) = _
      rw [map_mul]
      ring
    rw [ValuationSubring.mem_nonunits_iff, hg, map_mul]
    calc W.valuation (algebraMap F K u⁻¹) * W.valuation (∑ m ∈ aux_sym_10123, f m)
        ≤ 1 * W.valuation (∑ m ∈ aux_sym_10123, f m) := by gcongr; exact aux_lem_1127 hW _ h_step_25764
      _ < 1 := by rw [one_mul]; exact h_step_38136

end AuxNs2178

theorem AuxNs2178 : AuxNs6128 := by
  intro h_step_47409 hComp F K _ _ _ _ hK O d hO hd B θ hB
  have : IsDiscreteValuationRing O := (h_step_47409 F O hO).1
  have := hB.fin
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing O B
  have := hB.aux_sym_4111
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  set π : B := algebraMap O B ϖ with h_step_19126
  have h_step_27302 : (π : K) = algebraMap F K (ϖ : F) := rfl
  have h_step_26873 : (IsLocalRing.maximalIdeal O).map (algebraMap O B) = Ideal.span {π} := by
    rw [hmax, Ideal.map_span, Set.image_singleton]
  have h_step_3470 : (Ideal.span {π}).IsRadical := h_step_26873 ▸ AuxNs2178.aux_decl_52 O B hB.red
  have aux_sym_5293 : π ≠ 0 := by
    intro h
    apply hϖ.ne_zero
    have h2 : algebraMap F K (ϖ : F) = 0 := by rw [← h_step_27302, h]; rfl
    rw [map_eq_zero_iff _ (algebraMap F K).injective] at h2
    exact Subtype.ext h2
  have h_step_40442 : O.valuation (ϖ : F) < 1 :=
    (ValuationSubring.valuation_lt_one_iff O ϖ).mp (hmax ▸ Ideal.mem_span_singleton_self ϖ)
  have aux_sym_2099 := Ideal.finite_minimalPrimes_of_isNoetherianRing B (Ideal.span {π})
  have hC : ∀ q ∈ (Ideal.span {π}).minimalPrimes, ∃ V : ValuationSubring K,
      (∀ f, f ∈ V ↔ ∃ a s : B, s ∉ q ∧ f = a / s) ∧ (∀ a : B, (a : K) ∈ V.nonunits ↔ a ∈ q) ∧
        IsCoatom V := by
    intro q hq
    obtain ⟨V, h1, h2, -, h4⟩ := hComp K B.toSubring π q inferInstance hB.aux_sym_4111 aux_sym_5293 h_step_3470 hq
    exact ⟨V, h1, h2, h4⟩
  choose! aux_sym_4462 h_step_39963 h_step_44359 h_step_4743 using hC
  refine ⟨aux_sym_2099.toFinset.image aux_sym_4462, ?_⟩
  intro W h_step_54597 hW h_step_41714 b hb
  have h_step_40230 : W ≠ ⊤ := by
    intro h
    apply hO
    ext a
    exact ⟨fun _ => ValuationSubring.mem_top _, fun _ => (hW a).mp (h ▸ ValuationSubring.mem_top _)⟩
  have h_step_50092 : B.toSubring ≤ W.toSubring := fun x hx => h_step_41714 hx
  set p : Ideal B := (IsLocalRing.maximalIdeal W).comap (Subring.inclusion h_step_50092) with h_step_12248
  have hp : ∀ x : B, x ∈ p ↔ W.valuation (x : K) < 1 := fun x =>
    ValuationSubring.valuation_lt_one_iff W (Subring.inclusion h_step_50092 x)
  have : p.IsPrime := Ideal.comap_isPrime _ _
  have hπp : Ideal.span {π} ≤ p := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (hp π).mpr (AuxNs2178.alg_hom_lem_212 hW _ h_step_40442)
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le hπp
  have h_step_32535 : q.IsPrime := hq.1.1
  have h_step_47838 : ∀ x : B, W.valuation (x : K) ≤ 1 := fun x =>
    (ValuationSubring.valuation_le_one_iff _ _).mpr (h_step_41714 x.2)
  by_cases hpq : p ≤ q
  · exfalso
    apply h_step_54597
    have hle : aux_sym_4462 q ≤ W := by
      intro f hf
      obtain ⟨a, t, ht, rfl⟩ := (h_step_39963 q hq f).mp hf
      have ht' : W.valuation (t : K) = 1 :=
        le_antisymm (h_step_47838 t) (not_lt.mp fun h => ht (hpq ((hp t).mpr h)))
      rw [← ValuationSubring.valuation_le_one_iff, map_div₀, ht', div_one]
      exact h_step_47838 a
    have heq : aux_sym_4462 q = W := by
      by_contra aux_sym_8036
      exact h_step_40230 ((h_step_4743 q hq).2 W (lt_of_le_of_ne hle aux_sym_8036))
    rw [Finset.mem_image]
    exact ⟨q, aux_sym_2099.mem_toFinset.mpr hq, heq⟩
  · obtain ⟨s, aux_sym_2720, hsq⟩ := Set.not_subset.mp hpq
    obtain ⟨P, hP0, hP⟩ := AuxNs2178.aux_sym_242 hK (s : K) b
    have h_step_36524 : (B : Set K) ⊆ aux_sym_4462 q := by
      intro x hx
      refine (h_step_39963 q hq x).mpr ⟨⟨x, hx⟩, 1, ?_, by simp⟩
      exact (Ideal.ne_top_iff_one q).mp h_step_32535.ne_top
    have hwB : ∀ x : B, (aux_sym_4462 q).valuation (x : K) ≤ 1 := fun x =>
      (ValuationSubring.valuation_le_one_iff _ _).mpr (h_step_36524 x.2)
    have hVW : ∀ x ∈ B, (aux_sym_4462 q).valuation x < 1 → W.valuation x < 1 := by
      intro x hx hxv
      have h1 : (⟨x, hx⟩ : B) ∈ q := (h_step_44359 q hq ⟨x, hx⟩).mp
        ((ValuationSubring.mem_nonunits_iff _).mpr hxv)
      exact (hp ⟨x, hx⟩).mp (hqp h1)
    have h_step_14037 : (aux_sym_4462 q).valuation (π : K) < 1 := by
      have h1 : π ∈ q := hq.1.2 (Ideal.mem_span_singleton_self π)
      exact (ValuationSubring.mem_nonunits_iff _).mp ((h_step_44359 q hq π).mpr h1)
    have h_step_28077 : ∀ a : F, a ∈ O → O.valuation a < 1 → (aux_sym_4462 q).valuation (algebraMap F K a) < 1 := by
      intro a ha hav
      have ha' : (⟨a, ha⟩ : O) ∈ Ideal.span {ϖ} := by
        rw [← hmax]
        exact (ValuationSubring.valuation_lt_one_iff O ⟨a, ha⟩).mpr hav
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha'
      have hac : algebraMap F K a = (algebraMap O B c : K) * (π : K) := by
        change algebraMap F K a = algebraMap F K (c : F) * algebraMap F K (ϖ : F)
        rw [← map_mul]
        exact congrArg (algebraMap F K) (congrArg Subtype.val hc).symm
      rw [hac, map_mul]
      calc (aux_sym_4462 q).valuation (algebraMap O B c : K) * (aux_sym_4462 q).valuation (π : K)
          ≤ 1 * (aux_sym_4462 q).valuation (π : K) := by gcongr; exact hwB _
        _ < 1 := by rw [one_mul]; exact h_step_14037
    have h_step_12165 : W.valuation (s : K) < 1 := (hp s).mp aux_sym_2720
    have h_step_7101 : (aux_sym_4462 q).valuation (s : K) = 1 := le_antisymm (hwB s) (not_lt.mp fun h =>
      hsq ((h_step_44359 q hq s).mp ((ValuationSubring.mem_nonunits_iff _).mpr h)))
    exact AuxNs2178.aux_sym_110 hW s.2 hb h_step_41714 h_step_36524 hVW h_step_28077 h_step_12165 h_step_7101 P hP0 hP

end aux_sym_5167.AuxNs6225.Scheme
