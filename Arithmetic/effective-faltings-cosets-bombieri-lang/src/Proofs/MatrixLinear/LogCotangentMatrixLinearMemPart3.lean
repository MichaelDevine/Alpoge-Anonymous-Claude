module
public import Proofs.PolynomialRings.LogCotangentPolynomialRings230
public import Proofs.PolynomialRings.CoreArithmeticNs190ValueMatrixLinearEq
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace WittSubspaceNs1076
open MvPolynomial Arithmetic2.V

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

private theorem matrix_linear_mem_of_lin_indep_sum_lem {n g : ℕ} {e : Fin n → Fin g → k} (he : LinearIndependent k e) (f : Fin n → K)
    (c : Fin g → k) (h : ∀ a, ∑ j, f j * algebraMap k K (e j a) = algebraMap k K (c a)) (j : Fin n) :
    f j ∈ (algebraMap k K).range := by
  have hK : LinearIndependent K (fun j => algebraMap k K ∘ e j) := linearIndependent_algebraMap_comp_iff.mpr he
  have hc : c ∈ Submodule.span k (Set.range e) := by
    by_contra hc
    have h2 := (linearIndependent_algebraMap_comp_iff (S := K)).mpr (linearIndependent_option'.mpr ⟨he, hc⟩)
    have h3 := Fintype.linearIndependent_iff.mp h2 (fun o => Option.casesOn' o (-1) f) ?_ none
    · simp at h3
    · funext a
      simp [Fintype.sum_option, h]
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hc
  have h4 := Fintype.linearIndependent_iff.mp hK (fun i => f i - algebraMap k K (d i)) ?_ j
  · exact ⟨d j, (sub_eq_zero.mp h4).symm⟩
  · funext a
    have hca : c a = ∑ i, d i * e i a := by rw [← hd]; simp
    simp [sub_mul, Finset.sum_sub_distrib, h, hca, map_sum]

private theorem sum_mem_lem_2000 {n : ℕ} (f : Fin n → Derivation k K K) (y : K) :
    (∑ j, f j) y = ∑ j, f j y :=
  map_sum (AddMonoidHom.mk' (fun D : Derivation k K K => D y) fun _ _ => rfl) f Finset.univ

private theorem sum_eq_lem_1842 (Φ : ω.SchemesCurvesNs168 o ξ) (D : Derivation k K K) (a : Fin ω.g) :
    ω.value_2 a o ξ D = ∑ j, Φ.D.repr D j * algebraMap k K (Φ.e j a) := by
  have hD : ∀ y, D y = ∑ j, Φ.D.repr D j * Φ.D j y := fun y => by
    conv_lhs => rw [← Φ.D.sum_repr D]
    simp only [sum_mem_lem_2000, Derivation.smul_apply, smul_eq_mul]
  simp only [← Φ.tensor_liouville_eq_lem_180, PolynomialRingsNs1216.value_2, hD, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

private theorem matrix_linear_mem_lem_1342 (Φ : ω.SchemesCurvesNs168 o ξ) (D : Derivation k K K)
    (hD : ∀ a, ω.value_2 a o ξ D ∈ (algebraMap k K).range) (j : Fin Φ.n) :
    Φ.D.repr D j ∈ (algebraMap k K).range := by
  choose c hc using hD
  exact matrix_linear_mem_of_lin_indep_sum_lem Φ.independent _ c (fun a => by rw [hc a, sum_eq_lem_1842 Φ D a]) j

private theorem matrix_linear_mem_lem_1710 (O : ValuationSubring K) (hk : ∀ c, algebraMap k K c ∈ O) (c : k) {x : K}
    (hx : x ∈ O.nonunits) : c • x ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hx ⊢
  rw [Algebra.smul_def, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (hk c))) hx

private theorem matrix_linear_eq_lem_7100 (Φ : ω.SchemesCurvesNs168 o ξ) (u : List (Fin Φ.n)) (j : Fin Φ.n) (x : K) :
    polynomialRingsDef_230 Φ (u ++ [j]) x = polynomialRingsDef_230 Φ u (Φ.D j x) := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [List.cons_append, polynomial_rings_eq_lem_3002, polynomial_rings_eq_lem_3002, ih]

private theorem matrix_linear_mem_lem_1364 (Φ : ω.SchemesCurvesNs168 o ξ) (O : ValuationSubring K)
    (hk : ∀ c, algebraMap k K c ∈ O) {x : K} (hx : ∀ u, polynomialRingsDef_230 Φ u x ∈ O.nonunits) (w : List (Derivation k K K))
    (hw : ∀ D ∈ w, ∀ a, ω.value_2 a o ξ D ∈ (algebraMap k K).range) (u : List (Fin Φ.n)) :
    polynomialRingsDef_230 Φ u (w.foldr (fun D f => D f) x) ∈ O.nonunits := by
  induction w generalizing u with
  | nil => exact hx u
  | cons D w ih =>
    have ih' := ih fun D' hD' => hw D' (List.mem_cons_of_mem _ hD')
    choose d hd using matrix_linear_mem_lem_1342 Φ D (hw D (by simp))
    have h_step_hyp_13630 : ∀ y, D y = ∑ j, d j • Φ.D j y := fun y => by
      conv_lhs => rw [← Φ.D.sum_repr D]
      simp only [sum_mem_lem_2000, Derivation.smul_apply, ← hd, Algebra.smul_def, smul_eq_mul,
        Algebra.algebraMap_self, RingHom.id_apply]
    rw [List.foldr_cons, h_step_hyp_13630, map_sum]
    exact sum_mem fun j _ => by
      rw [map_smul, ← matrix_linear_eq_lem_7100]
      exact matrix_linear_mem_lem_1710 O hk _ (ih' _)

private def artinGaloisDef_22 (Φ : ω.SchemesCurvesNs168 o ξ) {ι' : Type} (σ : ι' → MvPolynomial (Fin (r + 1)) k)
    (b : Fin (r + 1)) : Fin (r + 1) ⊕ (ι' × List (Fin Φ.n)) → K :=
  Sum.elim (fun l => ξ l / ξ b) fun p => polynomialRingsDef_230 Φ p.2 (coreArithmeticDef_1896 ξ σ b p.1)

private theorem sum_mem_lem_528 (Φ : ω.SchemesCurvesNs168 o ξ) {ι' : Type} (σ : ι' → MvPolynomial (Fin (r + 1)) k)
    (hσ : ω.IsMvpolyPolyValExistsPred4 o ξ σ) (b : Fin (r + 1)) (hb : ξ b ≠ 0) :
    ∃ (T : Finset (ι' × List (Fin Φ.n))) (c : ι' × List (Fin Φ.n) → K),
      (∀ p, c p ∈ Algebra.adjoin k (Set.range (artinGaloisDef_22 Φ σ b))) ∧
      ∑ p ∈ T, c p * artinGaloisDef_22 Φ σ b (Sum.inr p) = 1 := by
  set S := Algebra.adjoin k (Set.range (artinGaloisDef_22 Φ σ b))
  have hmem : ∀ v, artinGaloisDef_22 Φ σ b v ∈ S := fun v => Algebra.subset_adjoin ⟨v, rfl⟩
  let y : ι' × List (Fin Φ.n) → S.toSubring := fun p => ⟨_, hmem (Sum.inr p)⟩
  have h1 : (1 : S.toSubring) ∈ Ideal.span (Set.range y) := by
    by_contra h
    obtain ⟨B, hAB, hsub⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span (Set.range y))
      fun h' => h (by rw [h']; exact Submodule.mem_top)
    have hk : ∀ c, algebraMap k K c ∈ B := fun c => hAB (S.algebraMap_mem c)
    obtain ⟨i, w, hw, core_arithmetic_eq_lem_15176⟩ := hσ B b hk hb fun l => hAB (hmem (Sum.inl l))
    have h2 := matrix_linear_mem_lem_1364 Φ B hk (x := coreArithmeticDef_1896 ξ σ b i)
      (fun u => hsub ⟨y (i, u), Ideal.subset_span ⟨(i, u), rfl⟩, rfl⟩) w hw []
    rw [polynomial_rings_eq_lem_3390, ValuationSubring.mem_nonunits_iff] at h2
    exact not_le.mpr h2 core_arithmetic_eq_lem_15176
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h1
  refine ⟨c.support, fun p => c p, fun p => (c p).2, ?_⟩
  have := congrArg Subtype.val hc
  simpa [Finsupp.sum, y] using this

private theorem sum_mem_lem_1526 {F : Type} [Field F] (z : CoreArithmeticNs62 K F) {α : Type} (s : Finset α) (g : α → K)
    (h : ∀ i ∈ s, g i ∈ z.A) : ∑ i ∈ s, g i ∈ z.A ∧ z.val (∑ i ∈ s, g i) = ∑ i ∈ s, z.val (g i) := by
  refine ⟨sum_mem h, ?_⟩
  rw [← Finset.sum_coe_sort s g, WittSubspaceNs1084.CoreArithmeticNs190.sum_mem_lem_4 z Finset.univ (fun i : s => g i) fun i => h i i.2]
  exact Finset.sum_coe_sort s fun i => z.val (g i)

private theorem prod_mem_lem {F : Type} [Field F] (z : CoreArithmeticNs62 K F) {α : Type} (s : Finset α) (g : α → K)
    (h : ∀ i ∈ s, g i ∈ z.A) : ∏ i ∈ s, g i ∈ z.A ∧ z.val (∏ i ∈ s, g i) = ∏ i ∈ s, z.val (g i) := by
  refine ⟨prod_mem h, ?_⟩
  rw [← Finset.prod_coe_sort s g, WittSubspaceNs1084.CoreArithmeticNs190.prod_mem_lem_162 z Finset.univ (fun i : s => g i) fun i => h i i.2]
  exact Finset.prod_coe_sort s fun i => z.val (g i)

private theorem tot_deg_val_le_of_mvpoly_poly_lem {σ' : Type} (gen : σ' → K) (P : MvPolynomial σ' k) {F : Type} [Field F]
    (z : CoreArithmeticNs62 K F) (hk : ∀ c : k, algebraMap k K c ∈ z.A) (hgen : ∀ v ∈ P.vars, gen v ∈ z.A)
    (w : AbsoluteValue F ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (hcs : ∀ m ∈ P.support, w (z.val (algebraMap k K (P.coeff m))) ≤ μ)
    (h1 : ∀ v ∈ P.vars, w (z.val (gen v)) ≤ 1) :
    aeval gen P ∈ z.A ∧ w (z.val (aeval gen P)) ≤ P.support.card * μ ∧
      (IsNonarchimedean w → w (z.val (aeval gen P)) ≤ μ) := by
  classical
  have h_step_hyp_20834 : ∀ m ∈ P.support, ∀ v ∈ m.support, v ∈ P.vars := fun m hm v core_arithmetic_eq_lem_15176 => (mem_vars v).mpr ⟨m, hm, core_arithmetic_eq_lem_15176⟩
  set t : (σ' →₀ ℕ) → K := fun m => algebraMap k K (P.coeff m) * ∏ v ∈ m.support, gen v ^ m v with h_step_hyp_29808
  have hP : aeval gen P = ∑ m ∈ P.support, t m := by simp only [aeval_def, eval₂_eq, t]
  have ht : ∀ m ∈ P.support, t m ∈ z.A ∧ w (z.val (t m)) ≤ μ := by
    intro m hm
    obtain ⟨matrix_linear_eq_lem_7668, h_step_hyp_45388⟩ := prod_mem_lem z m.support (fun v => gen v ^ m v)
      fun v core_arithmetic_eq_lem_15176 => pow_mem (hgen v (h_step_hyp_20834 m hm v core_arithmetic_eq_lem_15176)) _
    refine ⟨mul_mem (hk _) matrix_linear_eq_lem_7668, ?_⟩
    rw [h_step_hyp_29808, WittSubspaceNs1084.CoreArithmeticNs190.artin_galois_mem_lem_24 z (hk _) matrix_linear_eq_lem_7668, h_step_hyp_45388, map_mul, map_prod]
    refine (mul_le_mul (hcs m hm) (Finset.prod_le_one₀ (fun _ _ => w.nonneg _) fun v core_arithmetic_eq_lem_15176 => ?_)
      (Finset.prod_nonneg fun _ _ => w.nonneg _) hμ).trans (mul_one μ).le
    rw [WittSubspaceNs1084.CoreArithmeticNs190.artin_galois_eq_zero_lem_8 z (hgen v (h_step_hyp_20834 m hm v core_arithmetic_eq_lem_15176)), map_pow]
    exact pow_le_one₀ (w.nonneg _) (h1 v (h_step_hyp_20834 m hm v core_arithmetic_eq_lem_15176))
  obtain ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560, artin_galois_eq_lem_4258⟩ := sum_mem_lem_1526 z P.support t fun m hm => (ht m hm).1
  rw [hP]
  refine ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560, ?_, fun hna => ?_⟩
  · rw [artin_galois_eq_lem_4258]
    calc _ ≤ ∑ m ∈ P.support, w (z.val (t m)) := w.sum_le _ _
      _ ≤ ∑ _m ∈ P.support, μ := Finset.sum_le_sum fun m hm => (ht m hm).2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  · rw [artin_galois_eq_lem_4258]
    rcases P.support.eq_empty_or_nonempty with he | coeff_ne_zero_of_val_lem
    · rw [he, Finset.sum_empty, map_zero]
      exact hμ
    · obtain ⟨m, hm, hle⟩ := hna.finset_image_add_of_nonempty (fun m => z.val (t m)) coeff_ne_zero_of_val_lem
      exact hle.trans (ht m hm).2

theorem mvpoly_poly_sum_exists_lem_16 (Φ : ω.SchemesCurvesNs168 o ξ) {ι' : Type} (σ : ι' → MvPolynomial (Fin (r + 1)) k)
    (hσ : ω.IsMvpolyPolyValExistsPred4 o ξ σ) (b : Fin (r + 1)) (hb : ξ b ≠ 0) :
    ∃ (Y : Finset (ι' × List (Fin Φ.n))) (𝒢 : Finset K) (cs : Finset k) (M : ℕ),
      ∀ (F : Type) [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F), (∀ g ∈ 𝒢, g ∈ z.A) → (∀ c : k, algebraMap k K c ∈ z.A) →
      ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ c ∈ cs, w (z.val (algebraMap k K c)) ≤ μ) →
      (∀ l, w (z.val (ξ l / ξ b)) ≤ 1) →
      ∃ y ∈ Y, 1 ≤ M * μ * w (z.val (polynomialRingsDef_230 Φ y.2 (coreArithmeticDef_1896 ξ σ b y.1))) ∧
        (IsNonarchimedean w → 1 ≤ μ * w (z.val (polynomialRingsDef_230 Φ y.2 (coreArithmeticDef_1896 ξ σ b y.1)))) := by
  classical
  obtain ⟨T, c, h_mem_hyp_1054, hc1⟩ := sum_mem_lem_528 Φ σ hσ b hb
  set gen := artinGaloisDef_22 Φ σ b
  have hP : ∀ p, ∃ P : MvPolynomial (Fin (r + 1) ⊕ (ι' × List (Fin Φ.n))) k, aeval gen P = c p := fun p => by
    have := h_mem_hyp_1054 p
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this
  choose P hP using hP
  refine ⟨T ∪ T.biUnion fun p => (P p).vars.toRight,
    T.image (fun p => gen (Sum.inr p)) ∪ T.biUnion (fun p => (P p).vars.image gen),
    T.biUnion (fun p => (P p).support.image (P p).coeff), 1 + ∑ p ∈ T, (P p).support.card, ?_⟩
  intro F _ z h𝒢 hk w μ hμ hcs hξ
  have hM : (1 : ℝ) ≤ ((1 + ∑ p ∈ T, (P p).support.card : ℕ) : ℝ) := by
    push_cast
    linarith [(Finset.sum_nonneg fun p _ => Nat.cast_nonneg (P p).support.card :
      (0 : ℝ) ≤ ∑ p ∈ T, ((P p).support.card : ℝ))]
  have hgA : ∀ p ∈ T, ∀ v ∈ (P p).vars, gen v ∈ z.A := fun p hp v core_arithmetic_eq_lem_15176 =>
    h𝒢 _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ core_arithmetic_eq_lem_15176⟩))
  have hyA : ∀ p ∈ T, gen (Sum.inr p) ∈ z.A := fun p hp =>
    h𝒢 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
  by_cases h_eq_hyp_6070 : ∃ p ∈ T, ∃ q ∈ (P p).vars.toRight, 1 ≤ w (z.val (gen (Sum.inr q)))
  · obtain ⟨p, hp, q, hq, h1⟩ := h_eq_hyp_6070
    refine ⟨q, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hq⟩), ?_, fun _ => ?_⟩
    · exact h1.trans (le_mul_of_one_le_left (w.nonneg _) (one_le_mul_of_one_le_of_one_le hM hμ))
    · exact h1.trans (le_mul_of_one_le_left (w.nonneg _) hμ)
  push_neg at h_eq_hyp_6070
  have h_mem_hyp_3162 : ∀ p ∈ T, ∀ v ∈ (P p).vars, w (z.val (gen v)) ≤ 1 := by
    intro p hp v core_arithmetic_eq_lem_15176
    cases v with
    | inl l => exact hξ l
    | inr q => exact (h_eq_hyp_6070 p hp q (Finset.mem_toRight.mpr core_arithmetic_eq_lem_15176)).le
  have hbound : ∀ p ∈ T, c p ∈ z.A ∧ w (z.val (c p)) ≤ (P p).support.card * μ ∧
      (IsNonarchimedean w → w (z.val (c p)) ≤ μ) := fun p hp => by
    rw [← hP p]
    exact tot_deg_val_le_of_mvpoly_poly_lem gen (P p) z hk (hgA p hp) w (by linarith)
      (fun m hm => hcs _ (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ hm⟩)) (h_mem_hyp_3162 p hp)
  have hsum := sum_mem_lem_1526 z T (fun p => c p * gen (Sum.inr p)) fun p hp => mul_mem (hbound p hp).1 (hyA p hp)
  rw [hc1, WittSubspaceNs1084.CoreArithmeticNs190.tensor_liouville_eq_zero_lem_2] at hsum
  have h_abs_hyp_36 : ∀ p ∈ T, z.val (c p * gen (Sum.inr p)) = z.val (c p) * z.val (gen (Sum.inr p)) := fun p hp =>
    WittSubspaceNs1084.CoreArithmeticNs190.artin_galois_mem_lem_24 z (hbound p hp).1 (hyA p hp)
  have hT : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by simp [h] at hc1
  obtain ⟨q, h_step_hyp_43328, h_step_hyp_48790⟩ := T.exists_max_image (fun p => w (z.val (gen (Sum.inr p)))) hT
  have matrix_linear_le_lem_796 : (1 : ℝ) = w (∑ p ∈ T, z.val (c p * gen (Sum.inr p))) := by rw [← hsum.2, map_one]
  refine ⟨q, Finset.mem_union_left _ h_step_hyp_43328, ?_, fun hna => ?_⟩
  · have h1 : (1 : ℝ) ≤ (∑ p ∈ T, ((P p).support.card : ℝ)) * μ * w (z.val (gen (Sum.inr q))) := by
      rw [Finset.sum_mul, Finset.sum_mul, matrix_linear_le_lem_796]
      refine (w.sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
      rw [h_abs_hyp_36 p hp, map_mul]
      exact mul_le_mul (hbound p hp).2.1 (h_step_hyp_48790 p hp) (w.nonneg _) (by positivity)
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by linarith)) (w.nonneg _))
    push_cast
    linarith
  · obtain ⟨p, hp, hle⟩ := hna.finset_image_add_of_nonempty (fun p => z.val (c p * gen (Sum.inr p))) hT
    rw [matrix_linear_le_lem_796]
    refine hle.trans ?_
    rw [h_abs_hyp_36 p hp, map_mul]
    exact mul_le_mul ((hbound p hp).2.2 hna) (h_step_hyp_48790 p hp) (w.nonneg _) (by linarith)

end WittSubspaceNs1076
end Corollaries.LogCotangent
