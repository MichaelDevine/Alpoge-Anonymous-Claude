import Proofs.General.AuxDefs32

namespace aux_sym_5167.AuxNs99.AuxNs4107
open IsLocalRing Polynomial Module
variable {F L : Type} [Field F] [Field L] [Algebra F L] {R : ValuationSubring F} {U V : ValuationSubring L}

theorem aux_sym_59 {M : Type} [Field M] (U : ValuationSubring M) (x : M) : U.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ U := by
  rw [← U.mem_nonunits_iff, U.mem_nonunits_iff_or]

theorem alg_hom_lem_212 (h : AuxNs4698 R U) (a : F) : U.valuation (algebraMap F L a) < 1 ↔ R.valuation a < 1 := by
  rw [aux_sym_59, aux_sym_59, ← map_inv₀, h, map_eq_zero]

theorem of_alg_hom_lem_225 (h : ∀ a ∈ R, algebraMap F L a ∈ U)
    (h' : ∀ a, R.valuation a < 1 → U.valuation (algebraMap F L a) < 1) : AuxNs4698 R U := fun a => ⟨fun ha => by
  by_contra c
  rcases (aux_sym_59 _ _).1 (h' a⁻¹ ((aux_sym_59 _ _).2 (.inr (by rwa [inv_inv])))) with e | e
  · rw [map_eq_zero, inv_eq_zero] at e
    exact c (e ▸ R.zero_mem)
  · exact e (by rwa [map_inv₀, inv_inv]), h a⟩

theorem aux_sym_321 {A : Type} [CommRing A] [Algebra A L] (h : ∀ a, algebraMap A L a ∈ U) {x : L}
    (hx : IsIntegral A x) : x ∈ U := by
  let _ : Algebra A U := ((algebraMap A L).codRestrict U h).toAlgebra
  have : IsScalarTower A U L := .of_algebraMap_eq fun _ => rfl
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hx.tower_top (A := U))
  exact y.2

theorem aux_iff_lem_1041 {x : L} : IsIntegral R x ↔ ∀ U, AuxNs4698 R U → x ∈ U := by
  refine ⟨fun hx U hU => aux_sym_321 (A := R) (fun a => (hU a).2 a.2) hx, fun h => of_not_not fun hxR => ?_⟩
  obtain rfl | hx0 := eq_or_ne x 0
  · exact hxR isIntegral_zero
  let := invertibleOfNonzero hx0
  let B := Algebra.adjoin R {x⁻¹}
  let xinv : B.toSubring := ⟨x⁻¹, Algebra.subset_adjoin rfl⟩
  have : (maximalIdeal R).map (algebraMap _ B) + .span {xinv} ≠ ⊤ := fun eq ↦ hxR <|
    have ⟨p, hp, hpx⟩ := Algebra.exists_aeval_invOf_eq_zero_of_idealMap_adjoin_sup_span_eq_top _ _
      (maximalIdeal.isMaximal R).ne_top eq
    have H : IsUnit p.leadingCoeff := of_not_not fun h ↦ by simpa using sub_mem h hp
    ⟨.C H.unit⁻¹.1 * p, by simp [Polynomial.Monic], by simpa using .inr hpx⟩
  have ⟨V, hV⟩ := Ideal.image_subset_nonunits_valuationSubring (A := B.toSubring) _ this
  refine (V.inv_mem_nonunits_iff.mp <| hV.2 ⟨_, le_add_self (α := Ideal B) (Ideal.subset_span rfl), rfl⟩).resolve_left
    hx0 (h V (of_alg_hom_lem_225 (fun r hr ↦ hV.1 (B.algebraMap_mem ⟨r, hr⟩)) fun a ha => ?_))
  have ha' := (R.valuation_le_one_iff a).1 ha.le
  exact V.mem_nonunits_iff.1 (hV.2 ⟨_, le_self_add (α := Ideal B)
    (Ideal.mem_map_of_mem _ ((R.valuation_lt_one_iff ⟨a, ha'⟩).2 ha)), rfl⟩)

theorem aux_lem_10096 (R : ValuationSubring F) {p : F[X]} (hp : p ≠ 0) :
    ∃ c : F, (∀ i, (C c * p).coeff i ∈ R) ∧ ∃ i, (C c * p).coeff i = 1 := by
  obtain ⟨j, hj, hm⟩ := p.support.exists_max_image (fun i => R.valuation (p.coeff i)) (by simpa using hp)
  have aux_sym_3336 : p.coeff j ≠ 0 := mem_support_iff.1 hj
  refine ⟨(p.coeff j)⁻¹, fun i => ?_, j, by simp [aux_sym_3336]⟩
  by_cases hi : i ∈ p.support
  · rw [← R.valuation_le_one_iff, coeff_C_mul, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hm i hi) zero_le
  · rw [coeff_C_mul, notMem_support_iff.1 hi, mul_zero]; exact R.zero_mem

theorem coeff_eq_of_poly_lem_9 (p : F[X]) (j i : ℕ) : (divX^[j] p).coeff i = p.coeff (i + j) := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', coeff_divX, ih]; congr 1; omega

theorem aux_lem_31946 [Algebra.IsAlgebraic F L] (hV : AuxNs4698 R V) {x : L} (hx : x ∈ V) :
    ∃ s, V.valuation s = 1 ∧ IsIntegral R s ∧ IsIntegral R (s * x) := by
  obtain ⟨p₀, h0, e0⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) x
  obtain ⟨c, hc, i, hi⟩ := aux_lem_10096 R h0
  have e : aeval x (C c * p₀) = 0 := by rw [map_mul, e0, mul_zero]
  generalize C c * p₀ = p at hc hi e
  let s : ℕ → L := fun j => aeval x (divX^[j] p)
  have step : ∀ j, s (j + 1) * x = s j - algebraMap F L (p.coeff j) := fun j => by
    have := congrArg (aeval x) (divX_mul_X_add (divX^[j] p))
    rw [map_add, map_mul, aeval_X, aeval_C, coeff_eq_of_poly_lem_9, zero_add] at this
    simp only [s, Function.iterate_succ_apply']
    exact eq_sub_of_add_eq this
  have mem : ∀ j U, AuxNs4698 R U → s j ∈ U := fun j U hU => by
    rcases eq_or_ne x 0 with x0 | x0; swap; rcases U.mem_or_inv_mem x with h | h; swap
    · induction j with
      | zero => exact (show s 0 = 0 from e) ▸ U.zero_mem
      | succ j ih =>
        rw [(eq_mul_inv_iff_mul_eq₀ x0).2 (step j)]
        exact mul_mem (sub_mem ih ((hU _).2 (hc j))) h
    all_goals
      have h : x ∈ U := by first | exact h | exact x0 ▸ U.zero_mem
      simp only [s, aeval_eq_sum_range, Algebra.smul_def, coeff_eq_of_poly_lem_9]
      exact sum_mem fun k _ => mul_mem ((hU _).2 (hc _)) (pow_mem h _)
  by_cases ex : ∃ j, V.valuation (s j) = 1
  · obtain ⟨j, hj⟩ := ex
    refine ⟨s j, hj, aux_iff_lem_1041.2 (mem j), aux_iff_lem_1041.2 fun U hU => ?_⟩
    rcases j with _ | j
    · rw [show s 0 = 0 from e, zero_mul]; exact U.zero_mem
    · rw [step]; exact sub_mem (mem j U hU) ((hU _).2 (hc j))
  · have lt : ∀ j, V.valuation (s j) < 1 := fun j =>
      ((V.valuation_le_one_iff _).2 (mem j V hV)).lt_of_ne fun h => ex ⟨j, h⟩
    have h1 : V.valuation (s (i + 1) * x) < 1 := by
      rw [map_mul]; exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 hx)).trans_lt (lt _)
    have := V.valuation.map_sub_lt (lt i) h1
    rw [step, hi] at this
    simp at this

def aux_decl_415 (h : AuxNs4698 R U) : Ideal (integralClosure R L) :=
  (maximalIdeal U).comap ((algebraMap (integralClosure R L) L).codRestrict U fun x => aux_iff_lem_1041.1 x.2 U h)

theorem aux_iff_lem_361 (h : AuxNs4698 R U) {x : integralClosure R L} : x ∈ aux_decl_415 h ↔ U.valuation x.1 < 1 := by
  rw [aux_decl_415, Ideal.mem_comap, U.valuation_lt_one_iff]; rfl

theorem aux_lem_26402 (h : AuxNs4698 R U) : (aux_decl_415 h).IsMaximal := by
  have : (aux_decl_415 h).IsPrime := Ideal.comap_isPrime _ _
  refine Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := R) _ ?_
  convert maximalIdeal.isMaximal R
  ext a
  rw [Ideal.under_def, Ideal.mem_comap, aux_iff_lem_361, R.valuation_lt_one_iff]
  exact alg_hom_lem_212 h a

variable [Algebra.IsAlgebraic F L]

theorem aux_le_lem_2509 (h : AuxNs4698 R U) (h' : AuxNs4698 R V) (e : aux_decl_415 h = aux_decl_415 h') : U ≤ V := fun x hx => by
  obtain ⟨s, h1, h2, h3⟩ := aux_lem_31946 h hx
  have : ¬ V.valuation s < 1 := fun c => ((aux_iff_lem_361 h).1 (e.ge ((aux_iff_lem_361 h' (x := ⟨s, h2⟩)).2 c))).ne h1
  have h4 := (V.valuation_le_one_iff _).2 (aux_iff_lem_1041.1 h3 V h')
  rw [map_mul] at h4
  exact (V.valuation_le_one_iff _).1 ((le_mul_of_one_le_left' (not_lt.1 this)).trans h4)

theorem aux_lem_14106 (h : AuxNs4698 R U) {x : L} (hx : x ∈ U) : ∃ z : integralClosure R L, U.valuation (z.1 - x) < 1 := by
  obtain ⟨s, h1, h2, h3⟩ := aux_lem_31946 h hx
  obtain ⟨t, a, ha, e⟩ := (aux_lem_26402 h).exists_inv (x := ⟨s, h2⟩) fun c => ((aux_iff_lem_361 h).1 c).ne h1
  refine ⟨t * ⟨_, h3⟩, ?_⟩
  have e' : t.1 * s + a.1 = 1 := congrArg Subtype.val e
  have : (t * ⟨_, h3⟩ : integralClosure R L).1 - x = -(a.1 * x) := by
    change t.1 * (s * x) - x = _
    linear_combination x * e'
  rw [this, Valuation.map_neg, map_mul]
  exact (mul_le_of_le_one_right' ((U.valuation_le_one_iff _).2 hx)).trans_lt ((aux_iff_lem_361 h).1 ha)

theorem approx {ι : Type} [_root_.Finite ι] (U : ι → ValuationSubring L) (inj : Function.Injective U)
    (h : ∀ i, AuxNs4698 R (U i)) (y : ι → L) (hy : ∀ i, y i ∈ U i) :
    ∃ x, IsIntegral R x ∧ ∀ i, (U i).valuation (x - y i) < 1 := by
  choose z hz using fun i => aux_lem_14106 (h i) (hy i)
  obtain ⟨x, hx⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun i => aux_decl_415 (h i)) (fun i j ne => by
    have := aux_lem_26402 (h i)
    have := aux_lem_26402 (h j)
    exact Ideal.isCoprime_of_isMaximal fun e =>
      ne (inj ((aux_le_lem_2509 _ _ e).antisymm (aux_le_lem_2509 _ _ e.symm)))) z
  refine ⟨x.1, x.2, fun i => ?_⟩
  have := (U i).valuation.map_add_lt ((aux_iff_lem_361 _).1 (hx i)) (hz i)
  simpa using this

theorem aux_lem_22786 [FiniteDimensional F L] (R : ValuationSubring F) :
    {U : ValuationSubring L | AuxNs4698 R U}.Finite := by
  classical
  by_contra c
  obtain ⟨S, hS, card⟩ := Set.Infinite.exists_subset_card_eq c (finrank F L + 1)
  choose e he aux_sym_7719 using fun i : S => approx (R := R) (fun j : S => j.1) Subtype.val_injective (fun j => hS j.2)
    (fun j => if j = i then 1 else 0) fun j => by split_ifs; exacts [one_mem _, zero_mem _]
  have li : LinearIndependent F e := Fintype.linearIndependent_iff.2 fun g hg i => by
    obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image (fun i => R.valuation (g i)) ⟨i, Finset.mem_univ _⟩
    suffices g j = 0 by simpa [this] using hj i (Finset.mem_univ _)
    by_contra aux_sym_3336
    have h1 : ∑ k, algebraMap F L ((g j)⁻¹ * g k) * (e k - if j = k then 1 else 0) = -1 := by
      simp only [mul_sub, Finset.sum_sub_distrib, map_mul, mul_assoc, ← Finset.mul_sum, ← Algebra.smul_def _ (e _), hg]
      simp [aux_sym_3336]
    have := j.1.valuation.map_sum_lt (s := Finset.univ) (g := 1) one_ne_zero
      (f := fun k => algebraMap F L ((g j)⁻¹ * g k) * (e k - if j = k then 1 else 0)) fun k _ => by
        rw [map_mul]
        refine (mul_le_of_le_one_left' ((j.1.valuation_le_one_iff _).2 ((hS j.2 _).2 ?_))).trans_lt (aux_sym_7719 k j)
        rw [← R.valuation_le_one_iff, map_mul, map_inv₀]
        exact inv_mul_le_one_of_le₀ (hj k (Finset.mem_univ _)) zero_le
    rw [h1] at this
    simp at this
  have := li.fintype_card_le_finrank
  rw [Fintype.card_coe] at this
  omega

end aux_sym_5167.AuxNs99.AuxNs4107
