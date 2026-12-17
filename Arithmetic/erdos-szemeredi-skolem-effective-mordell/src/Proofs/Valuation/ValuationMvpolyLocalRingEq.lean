module
public import Proofs.Valuation.ValuationLocalRingRingHom

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs6310
open MvPolynomial
open scoped NNReal

variable {Φ : Type} [Field Φ]

private theorem local_ring_eq_of_valuation_nnreal_lem (w : Valuation Φ ℝ≥0) {x : Φ} (hx : w x ≤ 1) :
    aux_decl_974 w x = IsLocalRing.residue w.valuationSubring ⟨x, (w.mem_valuationSubring_iff x).2 hx⟩ :=
  dif_pos hx

private theorem aux_iff_lem_1495 (w : Valuation Φ ℝ≥0) {x : Φ} (hx : w x ≤ 1) :
    aux_decl_974 w x = 0 ↔ w x < 1 := by
  rw [local_ring_eq_of_valuation_nnreal_lem w hx, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring w).lt_one_iff_lt_one]

private theorem aux_eq_zero_lem_597 (w : Valuation Φ ℝ≥0) : aux_decl_974 w 0 = 0 :=
  (aux_iff_lem_1495 w (by simp)).2 (by simp)

private theorem aux_eq_lem_9408 (w : Valuation Φ ℝ≥0) : aux_decl_974 w 1 = 1 := by
  rw [local_ring_eq_of_valuation_nnreal_lem w (by simp)]
  exact map_one _

private theorem aux_eq_lem_10977 (w : Valuation Φ ℝ≥0) {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    aux_decl_974 w (x + y) = aux_decl_974 w x + aux_decl_974 w y := by
  rw [local_ring_eq_of_valuation_nnreal_lem w ((w.map_add x y).trans (max_le hx hy)), local_ring_eq_of_valuation_nnreal_lem w hx, local_ring_eq_of_valuation_nnreal_lem w hy,
    ← map_add (IsLocalRing.residue w.valuationSubring)]
  rfl

private theorem aux_eq_lem_9174 (w : Valuation Φ ℝ≥0) {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    aux_decl_974 w (x * y) = aux_decl_974 w x * aux_decl_974 w y := by
  rw [local_ring_eq_of_valuation_nnreal_lem w ((map_mul w x y).trans_le (mul_le_one' hx hy)), local_ring_eq_of_valuation_nnreal_lem w hx, local_ring_eq_of_valuation_nnreal_lem w hy,
    ← map_mul (IsLocalRing.residue w.valuationSubring)]
  rfl

private theorem eq_of_valuation_nnreal_lem_8 (w : Valuation Φ ℝ≥0) {x : Φ} (hx : w x ≤ 1) :
    aux_decl_974 w (-x) = -aux_decl_974 w x := by
  rw [local_ring_eq_of_valuation_nnreal_lem w ((Valuation.map_neg w x).trans_le hx), local_ring_eq_of_valuation_nnreal_lem w hx, ← map_neg (IsLocalRing.residue w.valuationSubring)]
  rfl

private def mvpolyDef {σ R S : Type} [CommSemiring R] [CommSemiring S] (f : R → S) (Q : MvPolynomial σ R) :
    MvPolynomial σ S :=
  ∑ d ∈ Q.support, monomial d (f (Q.coeff d))

private theorem aux_sym_9 {σ R S : Type} [CommSemiring R] [CommSemiring S] (f : R → S) (hf : f 0 = 0)
    (Q : MvPolynomial σ R) (d : σ →₀ ℕ) : (mvpolyDef f Q).coeff d = f (Q.coeff d) := by
  classical
  rw [mvpolyDef, coeff_sum]
  simp only [coeff_monomial]
  first | rw [Finset.sum_ite_eq'] | rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, hf]

private theorem coeff_aeval_lem_3 {σ R A : Type} [CommRing R] [CommRing A] [Algebra R A] (x : σ → A)
    (P : MvPolynomial σ R) {s : Finset (σ →₀ ℕ)} (hs : P.support ⊆ s) :
    aeval x P = ∑ d ∈ s, algebraMap R A (P.coeff d) * ∏ i ∈ d.support, x i ^ d i := by
  rw [aeval_def, eval₂_eq]
  refine Finset.sum_subset hs fun d _ hd => ?_
  rw [notMem_support_iff.1 hd, map_zero, zero_mul]

variable (E : Type) [Field E] [Algebra E Φ]

private theorem alg_hom_mem_of_valuation_nnreal_lem (w : Valuation Φ ℝ≥0) (c : E) :
    aux_decl_974 w (algebraMap E Φ c) ∈ subfieldDef_10 w (Set.range (algebraMap E Φ)) := by
  by_cases h : w (algebraMap E Φ c) ≤ 1
  · exact Subfield.subset_closure ⟨algebraMap E Φ c, ⟨⟨c, rfl⟩, h⟩, rfl⟩
  · rw [aux_decl_974, dif_neg h]
    exact zero_mem _

private def valuationAlgHomNnrealDef_14 (w : Valuation Φ ℝ≥0) (c : E) : subfieldDef_10 w (Set.range (algebraMap E Φ)) :=
  ⟨aux_decl_974 w (algebraMap E Φ c), alg_hom_mem_of_valuation_nnreal_lem E w c⟩

private theorem eq_zero_of_valuation_nnreal_lem_2 (w : Valuation Φ ℝ≥0) : valuationAlgHomNnrealDef_14 E w 0 = 0 :=
  Subtype.ext (show aux_decl_974 w (algebraMap E Φ 0) = 0 by rw [map_zero, aux_eq_zero_lem_597])

private def valuationLocalRingAlgHomDef_3 (w : Valuation Φ ℝ≥0) : Subfield (IsLocalRing.ResidueField w.valuationSubring) where
  carrier := {q | ∃ e : E, w (algebraMap E Φ e) ≤ 1 ∧ aux_decl_974 w (algebraMap E Φ e) = q}
  mul_mem' := by
    rintro _ _ ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
    exact ⟨e * f, by rw [map_mul, map_mul]; exact mul_le_one' he hf, by rw [map_mul, aux_eq_lem_9174 w he hf]⟩
  one_mem' := ⟨1, by simp, by rw [map_one, aux_eq_lem_9408]⟩
  add_mem' := by
    rintro _ _ ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
    exact ⟨e + f, by rw [map_add]; exact (w.map_add _ _).trans (max_le he hf),
      by rw [map_add, aux_eq_lem_10977 w he hf]⟩
  zero_mem' := ⟨0, by simp, by rw [map_zero, aux_eq_zero_lem_597]⟩
  neg_mem' := by
    rintro _ ⟨e, he, rfl⟩
    exact ⟨-e, by rw [map_neg, Valuation.map_neg]; exact he, by rw [map_neg, eq_of_valuation_nnreal_lem_8 w he]⟩
  inv_mem' := by
    rintro _ ⟨e, he, rfl⟩
    by_cases h0 : aux_decl_974 w (algebraMap E Φ e) = 0
    · rw [h0, inv_zero]
      exact ⟨0, by simp, by rw [map_zero, aux_eq_zero_lem_597]⟩
    have h1 : w (algebraMap E Φ e) = 1 :=
      le_antisymm he (not_lt.1 fun h => h0 ((aux_iff_lem_1495 w he).2 h))
    have aux_sym_8036 : algebraMap E Φ e ≠ 0 := fun h => by simp [h] at h1
    have hi : w (algebraMap E Φ e⁻¹) = 1 := by rw [map_inv₀, map_inv₀, h1, inv_one]
    refine ⟨e⁻¹, hi.le, eq_inv_of_mul_eq_one_left ?_⟩
    rw [← aux_eq_lem_9174 w hi.le he, map_inv₀, inv_mul_cancel₀ aux_sym_8036, aux_eq_lem_9408]

private theorem alg_hom_le_of_valuation_local_ring_lem (w : Valuation Φ ℝ≥0) {q : IsLocalRing.ResidueField w.valuationSubring}
    (hq : q ∈ subfieldDef_10 w (Set.range (algebraMap E Φ))) :
    ∃ e : E, w (algebraMap E Φ e) ≤ 1 ∧ aux_decl_974 w (algebraMap E Φ e) = q := by
  refine (Subfield.closure_le.2 ?_ : subfieldDef_10 w (Set.range (algebraMap E Φ)) ≤ valuationLocalRingAlgHomDef_3 E w) hq
  rintro _ ⟨x, ⟨⟨e, rfl⟩, hx⟩, rfl⟩
  exact ⟨e, hx, rfl⟩

variable {E}

private theorem aeval_le_of_valuation_mvpoly_lem (w : Valuation Φ ℝ≥0) {g : ℕ} (t : Fin g → Φ) (ht : ∀ j, w (t j) ≤ 1)
    (P : MvPolynomial (Fin g) E) (hP : ∀ d, w (algebraMap E Φ (P.coeff d)) ≤ 1) :
    w (aeval t P) ≤ 1 ∧ aux_decl_974 w (aeval t P) = aeval (aux_decl_974 w ∘ t) (mvpolyDef (valuationAlgHomNnrealDef_14 E w) P) := by
  have hm : ∀ x, w x ≤ 1 → x ∈ w.valuationSubring := fun x hx => (w.mem_valuationSubring_iff x).2 hx
  obtain ⟨y, h_step_11123⟩ : ∃ y : w.valuationSubring, y = ∑ d ∈ P.support,
      (⟨algebraMap E Φ (P.coeff d), hm _ (hP d)⟩ : w.valuationSubring) *
        ∏ i ∈ d.support, (⟨t i, hm _ (ht i)⟩ : w.valuationSubring) ^ d i := ⟨_, rfl⟩
  have hy : (y : Φ) = aeval t P := by
    rw [coeff_aeval_lem_3 t P subset_rfl, h_step_11123]
    change w.valuationSubring.subtype _ = _
    simp only [map_sum, map_mul, map_prod, map_pow]
    rfl
  have hle : w (aeval t P) ≤ 1 := hy ▸ (w.mem_valuationSubring_iff _).1 y.2
  refine ⟨hle, ?_⟩
  calc aux_decl_974 w (aeval t P) = IsLocalRing.residue w.valuationSubring y := by
        rw [local_ring_eq_of_valuation_nnreal_lem w hle]
        exact congrArg _ (Subtype.ext hy.symm)
    _ = aeval (aux_decl_974 w ∘ t) (mvpolyDef (valuationAlgHomNnrealDef_14 E w) P) := by
        rw [coeff_aeval_lem_3 _ _ (s := P.support) ?_, h_step_11123]
        · simp only [map_sum, map_mul, map_prod, map_pow]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [aux_sym_9 _ (eq_zero_of_valuation_nnreal_lem_2 E w)]
          congr 1
          · change _ = aux_decl_974 w (algebraMap E Φ (P.coeff d))
            rw [local_ring_eq_of_valuation_nnreal_lem w (hP d)]
          · refine Finset.prod_congr rfl fun i _ => ?_
            rw [Function.comp_apply, local_ring_eq_of_valuation_nnreal_lem w (ht i)]
        · intro d hd
          rw [mem_support_iff, aux_sym_9 _ (eq_zero_of_valuation_nnreal_lem_2 E w)] at hd
          rw [mem_support_iff]
          intro h
          exact hd (by rw [h, eq_zero_of_valuation_nnreal_lem_2])

private theorem alg_hom_of_valuation_nnreal_lem_2 (w : Valuation Φ ℝ≥0) {g : ℕ} (t : Fin g → Φ) (ht : ∀ j, w (t j) ≤ 1)
    (hG : Dual.AuxNs4021 (w.comap (algebraMap E Φ)) w t) :
    AlgebraicIndependent (subfieldDef_10 w (Set.range (algebraMap E Φ))) (aux_decl_974 w ∘ t) := by
  rw [algebraicIndependent_iff]
  intro Q hQ
  by_contra aux_sym_8036
  have hex : ∀ q : subfieldDef_10 w (Set.range (algebraMap E Φ)),
      ∃ e : E, w (algebraMap E Φ e) ≤ 1 ∧ valuationAlgHomNnrealDef_14 E w e = q ∧ (q = 0 → e = 0) := by
    intro q
    by_cases h : q = 0
    · exact ⟨0, by simp, by rw [h, eq_zero_of_valuation_nnreal_lem_2], fun _ => rfl⟩
    · obtain ⟨e, he, hr⟩ := alg_hom_le_of_valuation_local_ring_lem E w q.2
      exact ⟨e, he, Subtype.ext hr, fun h' => absurd h' h⟩
  choose lift h_step_10394 h_step_29120 h_step_5721 using hex
  obtain ⟨P, h_step_45036⟩ : ∃ P, P = mvpolyDef lift Q := ⟨_, rfl⟩
  have hPc : ∀ d, P.coeff d = lift (Q.coeff d) := fun d => by
    rw [h_step_45036, aux_sym_9 lift (h_step_5721 0 rfl)]
  have hP : ∀ d, w (algebraMap E Φ (P.coeff d)) ≤ 1 := fun d => by rw [hPc]; exact h_step_10394 _
  obtain ⟨hle, hres⟩ := aeval_le_of_valuation_mvpoly_lem w t ht P hP
  have hQ' : mvpolyDef (valuationAlgHomNnrealDef_14 E w) P = Q := by
    ext d
    rw [aux_sym_9 _ (eq_zero_of_valuation_nnreal_lem_2 E w), hPc, h_step_29120]
  rw [hQ', hQ] at hres
  have hlt := (aux_iff_lem_1495 w hle).1 hres
  obtain ⟨d0, aux_sym_6653⟩ := exists_coeff_ne_zero aux_sym_8036
  have hu : w (algebraMap E Φ (P.coeff d0)) = 1 := by
    refine le_antisymm (hP d0) (not_lt.1 fun h => aux_sym_6653 ?_)
    rw [← h_step_29120 (Q.coeff d0), ← hPc d0]
    exact Subtype.ext ((aux_iff_lem_1495 w (hP d0)).2 h)
  have hmem : d0 ∈ P.support := by
    rw [mem_support_iff]
    intro h0
    rw [h0, map_zero, map_zero] at hu
    exact zero_ne_one hu
  rw [hG P] at hlt
  have h1 : (1 : ℝ≥0) ≤ P.support.sup fun d => (w.comap (algebraMap E Φ)) (P.coeff d) := by
    rw [← hu]
    exact Finset.le_sup (f := fun d => (w.comap (algebraMap E Φ)) (P.coeff d)) hmem
  exact lt_irrefl _ (h1.trans_lt hlt)

private theorem alg_hom_comap_of_valuation_lem (w : Valuation Φ ℝ≥0) {g : ℕ} (t : Fin g → Φ) (ht : ∀ j, w (t j) ≤ 1)
    (hI : AlgebraicIndependent (subfieldDef_10 w (Set.range (algebraMap E Φ))) (aux_decl_974 w ∘ t)) :
    Dual.AuxNs4021 (w.comap (algebraMap E Φ)) w t := by
  intro P
  rcases P.support.eq_empty_or_nonempty with he | aux_sym_8036
  · obtain rfl := support_eq_empty.1 he
    simp
  obtain ⟨d0, aux_sym_6653, hmax⟩ :=
    Finset.exists_max_image P.support (fun d => w (algebraMap E Φ (P.coeff d))) aux_sym_8036
  have ha : P.coeff d0 ≠ 0 := mem_support_iff.1 aux_sym_6653
  have hM : 0 < w (algebraMap E Φ (P.coeff d0)) := by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]
    exact (map_ne_zero _).2 ha
  have hbound : ∀ d, w (algebraMap E Φ (P.coeff d)) ≤ w (algebraMap E Φ (P.coeff d0)) := by
    intro d
    by_cases hd : d ∈ P.support
    · exact hmax d hd
    · rw [notMem_support_iff.1 hd, map_zero, map_zero]
      exact zero_le
  have hsup : (P.support.sup fun d => (w.comap (algebraMap E Φ)) (P.coeff d)) =
      w (algebraMap E Φ (P.coeff d0)) :=
    le_antisymm (Finset.sup_le fun d _ => hbound d)
      (Finset.le_sup (f := fun d => (w.comap (algebraMap E Φ)) (P.coeff d)) aux_sym_6653)
  rw [hsup]
  obtain ⟨P', h_step_4114⟩ : ∃ P', P' = C (P.coeff d0)⁻¹ * P := ⟨_, rfl⟩
  have hP' : ∀ d, w (algebraMap E Φ (P'.coeff d)) ≤ 1 := by
    intro d
    rw [h_step_4114, coeff_C_mul, map_mul, map_mul, map_inv₀, map_inv₀, inv_mul_le_iff₀ hM, mul_one]
    exact hbound d
  obtain ⟨hle, hres⟩ := aeval_le_of_valuation_mvpoly_lem w t ht P' hP'
  have h_step_10306 : mvpolyDef (valuationAlgHomNnrealDef_14 E w) P' ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p : MvPolynomial (Fin g) _ => p.coeff d0) h0
    rw [aux_sym_9 _ (eq_zero_of_valuation_nnreal_lem_2 E w), h_step_4114, coeff_C_mul, inv_mul_cancel₀ ha, MvPolynomial.coeff_zero] at h1
    have h2 : aux_decl_974 w (algebraMap E Φ 1) = 0 := congrArg Subtype.val h1
    rw [map_one, aux_eq_lem_9408] at h2
    exact one_ne_zero h2
  have aux_sym_1515 : w (aeval t P') = 1 := by
    refine le_antisymm hle (not_lt.1 fun hlt => ?_)
    rw [(aux_iff_lem_1495 w hle).2 hlt] at hres
    exact h_step_10306 (algebraicIndependent_iff.1 hI _ hres.symm)
  rw [h_step_4114, map_mul, aeval_C, map_mul, map_inv₀, map_inv₀, inv_mul_eq_one₀ hM.ne'] at aux_sym_1515
  exact aux_sym_1515.symm

theorem aux_lem_23158 : valuationRingHomNnrealDef_4 := by
  intro E Φ _ _ b w g t ht
  letI := b.toAlgebra
  exact ⟨alg_hom_of_valuation_nnreal_lem_2 w t ht, alg_hom_comap_of_valuation_lem w t ht⟩

end aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs6310
