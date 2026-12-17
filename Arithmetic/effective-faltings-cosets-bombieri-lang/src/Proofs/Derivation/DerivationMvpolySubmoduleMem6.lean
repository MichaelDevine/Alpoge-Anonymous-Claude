module
public import Proofs.MvPolynomial.MvpolyLinearMapList
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq12
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
namespace AuxNs6053
open MvPolynomial aux_sym_5167.V

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

private theorem alg_hom_mem_of_lin_indep_sum_lem {n g : ℕ} {e : Fin n → Fin g → k} (he : LinearIndependent k e) (f : Fin n → K)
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

private theorem sum_eq_of_derivation_lem_32 {n : ℕ} (f : Fin n → Derivation k K K) (y : K) :
    (∑ j, f j) y = ∑ j, f j y :=
  map_sum (AddMonoidHom.mk' (fun D : Derivation k K K => D y) fun _ _ => rfl) f Finset.univ

private theorem sum_eq_lem_643 (Φ : ω.AuxNs1344 o ξ) (D : Derivation k K K) (a : Fin ω.g) :
    ω.aux_sym_42 a o ξ D = ∑ j, Φ.D.repr D j * algebraMap k K (Φ.e j a) := by
  have hD : ∀ y, D y = ∑ j, Φ.D.repr D j * Φ.D j y := fun y => by
    conv_lhs => rw [← Φ.D.sum_repr D]
    simp only [sum_eq_of_derivation_lem_32, Derivation.smul_apply, smul_eq_mul]
  simp only [← Φ.aux_sym_2154, AuxNs3590.aux_sym_42, hD, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

private theorem alg_hom_mem_of_derivation_lem (Φ : ω.AuxNs1344 o ξ) (D : Derivation k K K)
    (hD : ∀ a, ω.aux_sym_42 a o ξ D ∈ (algebraMap k K).range) (j : Fin Φ.n) :
    Φ.D.repr D j ∈ (algebraMap k K).range := by
  choose c hc using hD
  exact alg_hom_mem_of_lin_indep_sum_lem Φ.independent _ c (fun a => by rw [hc a, sum_eq_lem_643 Φ D a]) j

private theorem mem_of_alg_hom_lem_34 (O : ValuationSubring K) (hk : ∀ c, algebraMap k K c ∈ O) (c : k) {x : K}
    (hx : x ∈ O.nonunits) : c • x ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hx ⊢
  rw [Algebra.smul_def, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (hk c))) hx

private theorem eq_of_list_lem_79 (Φ : ω.AuxNs1344 o ξ) (u : List (Fin Φ.n)) (j : Fin Φ.n) (x : K) :
    linearMapListDef Φ (u ++ [j]) x = linearMapListDef Φ u (Φ.D j x) := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [List.cons_append, eq_of_list_lem_65, eq_of_list_lem_65, ih]

private theorem mem_of_derivation_alg_hom_lem_2 (Φ : ω.AuxNs1344 o ξ) (O : ValuationSubring K)
    (hk : ∀ c, algebraMap k K c ∈ O) {x : K} (hx : ∀ u, linearMapListDef Φ u x ∈ O.nonunits) (w : List (Derivation k K K))
    (hw : ∀ D ∈ w, ∀ a, ω.aux_sym_42 a o ξ D ∈ (algebraMap k K).range) (u : List (Fin Φ.n)) :
    linearMapListDef Φ u (w.foldr (fun D f => D f) x) ∈ O.nonunits := by
  induction w generalizing u with
  | nil => exact hx u
  | cons D w ih =>
    have ih' := ih fun D' hD' => hw D' (List.mem_cons_of_mem _ hD')
    choose d hd using alg_hom_mem_of_derivation_lem Φ D (hw D (by simp))
    have h_step_12033 : ∀ y, D y = ∑ j, d j • Φ.D j y := fun y => by
      conv_lhs => rw [← Φ.D.sum_repr D]
      simp only [sum_eq_of_derivation_lem_32, Derivation.smul_apply, ← hd, Algebra.smul_def, smul_eq_mul,
        Algebra.algebraMap_self, RingHom.id_apply]
    rw [List.foldr_cons, h_step_12033, map_sum]
    exact sum_mem fun j _ => by
      rw [map_smul, ← eq_of_list_lem_79]
      exact mem_of_alg_hom_lem_34 O hk _ (ih' _)

private def aux_sym_147 (Φ : ω.AuxNs1344 o ξ) {ι' : Type} (σ : ι' → MvPolynomial (Fin (r + 1)) k)
    (b : Fin (r + 1)) : Fin (r + 1) ⊕ (ι' × List (Fin Φ.n)) → K :=
  Sum.elim (fun l => ξ l / ξ b) fun p => linearMapListDef Φ p.2 (auxDef_9070 ξ σ b p.1)

private theorem sum_eq_lem_214 (Φ : ω.AuxNs1344 o ξ) {ι' : Type} (σ : ι' → MvPolynomial (Fin (r + 1)) k)
    (hσ : ω.derivationMvpolyAlgHomDef_4 o ξ σ) (b : Fin (r + 1)) (hb : ξ b ≠ 0) :
    ∃ (T : Finset (ι' × List (Fin Φ.n))) (c : ι' × List (Fin Φ.n) → K),
      (∀ p, c p ∈ Algebra.adjoin k (Set.range (aux_sym_147 Φ σ b))) ∧
      ∑ p ∈ T, c p * aux_sym_147 Φ σ b (Sum.inr p) = 1 := by
  set S := Algebra.adjoin k (Set.range (aux_sym_147 Φ σ b))
  have hmem : ∀ v, aux_sym_147 Φ σ b v ∈ S := fun v => Algebra.subset_adjoin ⟨v, rfl⟩
  let y : ι' × List (Fin Φ.n) → S.toSubring := fun p => ⟨_, hmem (Sum.inr p)⟩
  have h1 : (1 : S.toSubring) ∈ Ideal.span (Set.range y) := by
    by_contra h
    obtain ⟨B, hAB, hsub⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span (Set.range y))
      fun h' => h (by rw [h']; exact Submodule.mem_top)
    have hk : ∀ c, algebraMap k K c ∈ B := fun c => hAB (S.algebraMap_mem c)
    obtain ⟨i, w, hw, aux_sym_6589⟩ := hσ B b hk hb fun l => hAB (hmem (Sum.inl l))
    have h2 := mem_of_derivation_alg_hom_lem_2 Φ B hk (x := auxDef_9070 ξ σ b i)
      (fun u => hsub ⟨y (i, u), Ideal.subset_span ⟨(i, u), rfl⟩, rfl⟩) w hw []
    rw [aux_eq_lem_7628, ValuationSubring.mem_nonunits_iff] at h2
    exact not_le.mpr h2 aux_sym_6589
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h1
  refine ⟨c.support, fun p => c p, fun p => (c p).2, ?_⟩
  have := congrArg Subtype.val hc
  simpa [Finsupp.sum, y] using this

private theorem sum_eq_of_finset_lem_121 {F : Type} [Field F] (z : AuxStruct13 K F) {α : Type} (s : Finset α) (g : α → K)
    (h : ∀ i ∈ s, g i ∈ z.A) : ∑ i ∈ s, g i ∈ z.A ∧ z.val (∑ i ∈ s, g i) = ∑ i ∈ s, z.val (g i) := by
  refine ⟨sum_mem h, ?_⟩
  rw [← Finset.sum_coe_sort s g, AuxNs6103.AuxNs377.sum_lem_4 z Finset.univ (fun i : s => g i) fun i => h i i.2]
  exact Finset.sum_coe_sort s fun i => z.val (g i)

private theorem prod_eq_of_finset_lem {F : Type} [Field F] (z : AuxStruct13 K F) {α : Type} (s : Finset α) (g : α → K)
    (h : ∀ i ∈ s, g i ∈ z.A) : ∏ i ∈ s, g i ∈ z.A ∧ z.val (∏ i ∈ s, g i) = ∏ i ∈ s, z.val (g i) := by
  refine ⟨prod_mem h, ?_⟩
  rw [← Finset.prod_coe_sort s g, AuxNs6103.AuxNs377.aux_lem_14696 z Finset.univ (fun i : s => g i) fun i => h i i.2]
  exact Finset.prod_coe_sort s fun i => z.val (g i)

private theorem aeval_le_lem_5 {σ' : Type} (gen : σ' → K) (P : MvPolynomial σ' k) {F : Type} [Field F]
    (z : AuxStruct13 K F) (hk : ∀ c : k, algebraMap k K c ∈ z.A) (hgen : ∀ v ∈ P.vars, gen v ∈ z.A)
    (w : AbsoluteValue F ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (hcs : ∀ m ∈ P.support, w (z.val (algebraMap k K (P.coeff m))) ≤ μ)
    (h1 : ∀ v ∈ P.vars, w (z.val (gen v)) ≤ 1) :
    aeval gen P ∈ z.A ∧ w (z.val (aeval gen P)) ≤ P.support.card * μ ∧
      (IsNonarchimedean w → w (z.val (aeval gen P)) ≤ μ) := by
  classical
  have h_step_18435 : ∀ m ∈ P.support, ∀ v ∈ m.support, v ∈ P.vars := fun m hm v aux_sym_6589 => (mem_vars v).mpr ⟨m, hm, aux_sym_6589⟩
  set t : (σ' →₀ ℕ) → K := fun m => algebraMap k K (P.coeff m) * ∏ v ∈ m.support, gen v ^ m v with h_step_26333
  have hP : aeval gen P = ∑ m ∈ P.support, t m := by simp only [aeval_def, eval₂_eq, t]
  have ht : ∀ m ∈ P.support, t m ∈ z.A ∧ w (z.val (t m)) ≤ μ := by
    intro m hm
    obtain ⟨aux_sym_6094, h_step_40064⟩ := prod_eq_of_finset_lem z m.support (fun v => gen v ^ m v)
      fun v aux_sym_6589 => pow_mem (hgen v (h_step_18435 m hm v aux_sym_6589)) _
    refine ⟨mul_mem (hk _) aux_sym_6094, ?_⟩
    rw [h_step_26333, AuxNs6103.AuxNs377.aux_lem_585 z (hk _) aux_sym_6094, h_step_40064, map_mul, map_prod]
    refine (mul_le_mul (hcs m hm) (Finset.prod_le_one₀ (fun _ _ => w.nonneg _) fun v aux_sym_6589 => ?_)
      (Finset.prod_nonneg fun _ _ => w.nonneg _) hμ).trans (mul_one μ).le
    rw [AuxNs6103.AuxNs377.aux_lem_531 z (hgen v (h_step_18435 m hm v aux_sym_6589)), map_pow]
    exact pow_le_one₀ (w.nonneg _) (h1 v (h_step_18435 m hm v aux_sym_6589))
  obtain ⟨aux_sym_4595, aux_sym_4750⟩ := sum_eq_of_finset_lem_121 z P.support t fun m hm => (ht m hm).1
  rw [hP]
  refine ⟨aux_sym_4595, ?_, fun hna => ?_⟩
  · rw [aux_sym_4750]
    calc _ ≤ ∑ m ∈ P.support, w (z.val (t m)) := w.sum_le _ _
      _ ≤ ∑ _m ∈ P.support, μ := Finset.sum_le_sum fun m hm => (ht m hm).2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  · rw [aux_sym_4750]
    rcases P.support.eq_empty_or_nonempty with he | aux_sym_8036
    · rw [he, Finset.sum_empty, map_zero]
      exact hμ
    · obtain ⟨m, hm, hle⟩ := hna.finset_image_add_of_nonempty (fun m => z.val (t m)) aux_sym_8036
      exact hle.trans (ht m hm).2

theorem aux_lem_4896 (Φ : ω.AuxNs1344 o ξ) {ι' : Type} (σ : ι' → MvPolynomial (Fin (r + 1)) k)
    (hσ : ω.derivationMvpolyAlgHomDef_4 o ξ σ) (b : Fin (r + 1)) (hb : ξ b ≠ 0) :
    ∃ (Y : Finset (ι' × List (Fin Φ.n))) (𝒢 : Finset K) (cs : Finset k) (M : ℕ),
      ∀ (F : Type) [Field F] (z : aux_sym_5167.V.AuxStruct13 K F), (∀ g ∈ 𝒢, g ∈ z.A) → (∀ c : k, algebraMap k K c ∈ z.A) →
      ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ c ∈ cs, w (z.val (algebraMap k K c)) ≤ μ) →
      (∀ l, w (z.val (ξ l / ξ b)) ≤ 1) →
      ∃ y ∈ Y, 1 ≤ M * μ * w (z.val (linearMapListDef Φ y.2 (auxDef_9070 ξ σ b y.1))) ∧
        (IsNonarchimedean w → 1 ≤ μ * w (z.val (linearMapListDef Φ y.2 (auxDef_9070 ξ σ b y.1)))) := by
  classical
  obtain ⟨T, c, h_step_13127, hc1⟩ := sum_eq_lem_214 Φ σ hσ b hb
  set gen := aux_sym_147 Φ σ b
  have hP : ∀ p, ∃ P : MvPolynomial (Fin (r + 1) ⊕ (ι' × List (Fin Φ.n))) k, aeval gen P = c p := fun p => by
    have := h_step_13127 p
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
  have hgA : ∀ p ∈ T, ∀ v ∈ (P p).vars, gen v ∈ z.A := fun p hp v aux_sym_6589 =>
    h𝒢 _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ aux_sym_6589⟩))
  have hyA : ∀ p ∈ T, gen (Sum.inr p) ∈ z.A := fun p hp =>
    h𝒢 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
  by_cases h_step_34892 : ∃ p ∈ T, ∃ q ∈ (P p).vars.toRight, 1 ≤ w (z.val (gen (Sum.inr q)))
  · obtain ⟨p, hp, q, hq, h1⟩ := h_step_34892
    refine ⟨q, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hq⟩), ?_, fun _ => ?_⟩
    · exact h1.trans (le_mul_of_one_le_left (w.nonneg _) (one_le_mul_of_one_le_of_one_le hM hμ))
    · exact h1.trans (le_mul_of_one_le_left (w.nonneg _) hμ)
  push_neg at h_step_34892
  have h_step_40865 : ∀ p ∈ T, ∀ v ∈ (P p).vars, w (z.val (gen v)) ≤ 1 := by
    intro p hp v aux_sym_6589
    cases v with
    | inl l => exact hξ l
    | inr q => exact (h_step_34892 p hp q (Finset.mem_toRight.mpr aux_sym_6589)).le
  have hbound : ∀ p ∈ T, c p ∈ z.A ∧ w (z.val (c p)) ≤ (P p).support.card * μ ∧
      (IsNonarchimedean w → w (z.val (c p)) ≤ μ) := fun p hp => by
    rw [← hP p]
    exact aeval_le_lem_5 gen (P p) z hk (hgA p hp) w (by linarith)
      (fun m hm => hcs _ (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ hm⟩)) (h_step_40865 p hp)
  have hsum := sum_eq_of_finset_lem_121 z T (fun p => c p * gen (Sum.inr p)) fun p hp => mul_mem (hbound p hp).1 (hyA p hp)
  rw [hc1, AuxNs6103.AuxNs377.aux_lem_319] at hsum
  have h_step_12338 : ∀ p ∈ T, z.val (c p * gen (Sum.inr p)) = z.val (c p) * z.val (gen (Sum.inr p)) := fun p hp =>
    AuxNs6103.AuxNs377.aux_lem_585 z (hbound p hp).1 (hyA p hp)
  have hT : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by simp [h] at hc1
  obtain ⟨q, h_step_38262, h_step_43181⟩ := T.exists_max_image (fun p => w (z.val (gen (Sum.inr p)))) hT
  have aux_sym_3753 : (1 : ℝ) = w (∑ p ∈ T, z.val (c p * gen (Sum.inr p))) := by rw [← hsum.2, map_one]
  refine ⟨q, Finset.mem_union_left _ h_step_38262, ?_, fun hna => ?_⟩
  · have h1 : (1 : ℝ) ≤ (∑ p ∈ T, ((P p).support.card : ℝ)) * μ * w (z.val (gen (Sum.inr q))) := by
      rw [Finset.sum_mul, Finset.sum_mul, aux_sym_3753]
      refine (w.sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
      rw [h_step_12338 p hp, map_mul]
      exact mul_le_mul (hbound p hp).2.1 (h_step_43181 p hp) (w.nonneg _) (by positivity)
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by linarith)) (w.nonneg _))
    push_cast
    linarith
  · obtain ⟨p, hp, hle⟩ := hna.finset_image_add_of_nonempty (fun p => z.val (c p * gen (Sum.inr p))) hT
    rw [aux_sym_3753]
    refine hle.trans ?_
    rw [h_step_12338 p hp, map_mul]
    exact mul_le_mul ((hbound p hp).2.2 hna) (h_step_43181 p hp) (w.nonneg _) (by linarith)

end AuxNs6053
end AuxNs3019.AuxNs3294
