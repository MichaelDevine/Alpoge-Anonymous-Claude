import Mathlib
set_option autoImplicit false

namespace AuxNs5267.aux_sym_340
open MvPolynomial Matrix
noncomputable section
variable {k Q L ι : Type} [Field k] [Field Q] [Field L] [Algebra k Q] [Algebra Q L] {E : IntermediateField k Q}
  {I : Ideal (MvPolynomial ι Q)} {P : MvPolynomial ι Q} {Y : Set (ι → Q)} {F F' : ι → MvPolynomial ι Q} {δ : ℕ}

abbrev aux_sym_7508 (I : Ideal (MvPolynomial ι Q)) (x : ι → L) : Prop := I ≤ RingHom.ker (aeval x : MvPolynomial ι Q →ₐ[Q] L)
abbrev aux_sym_10576 (I : Ideal (MvPolynomial ι Q)) : Prop := ∀ P ∈ I, ∀ m, homogeneousComponent m P ∈ I
abbrev aux_sym_10647 (I : Ideal (MvPolynomial ι Q)) (Y : Set (ι → Q)) : Prop :=
  ∀ (G : MvPolynomial ι Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ Y, eval x G ≠ 0
abbrev AuxNs283 (F : ι → MvPolynomial ι Q) (x : ι → L) : ι → L := fun j => aeval x (F j)
abbrev aux_sym_10462 {κ : Type} [Fintype κ] (O : ValuationSubring L) (x : κ → L) : O.ValueGroup := Finset.univ.sup fun i => O.valuation (x i)

theorem aux_sym_7508.ev {x : ι → Q} (h : aux_sym_7508 I x) (hP : P ∈ I) : eval x P = 0 := h hP
theorem aux_sym_10647.aux_sym_208 (h : aux_sym_10647 I Y) {e : ℕ} (hP : P.IsHomogeneous e) (h0 : ∀ x ∈ Y, eval x P = 0) : P ∈ I :=
  by_contra fun n => (h P e hP n).elim fun x q => q.2 (h0 x q.1)
theorem aux_sym_2955 {m : ℕ} (h : P.IsHomogeneous m) (c : L) (x : ι → L) : aeval (c • x) P = c ^ m * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [h.degree_eq_sum_deg_support hα, ← Finset.prod_pow_eq_pow_sum, mul_left_comm, ← Finset.prod_mul_distrib]
  simp [mul_pow]
theorem aux_mem_lem_283 (h : ∀ m, homogeneousComponent m P ∈ I) : P ∈ I := sum_homogeneousComponent P ▸ sum_mem fun m _ => h m
theorem aux_sym_7508.smul (hI : aux_sym_10576 I) {x : ι → L} (h : aux_sym_7508 I x) (c : L) : aux_sym_7508 I (c • x) := fun P hP => aux_mem_lem_283 fun m => by
  rw [RingHom.mem_ker, aux_sym_2955 (homogeneousComponent_isHomogeneous m P), h (hI P hP m), mul_zero]
theorem gen (h : I.IsPrime) : ∃ (K : Type) (_ : Field K) (_ : Algebra Q K) (x : ι → K), ∀ P, aeval x P = 0 ↔ P ∈ I := by
  refine ⟨FractionRing (MvPolynomial ι Q ⧸ I), inferInstance, inferInstance, algebraMap (MvPolynomial ι Q ⧸ I) _ ∘
    fun i => Ideal.Quotient.mk I (X i), fun P => ?_⟩
  rw [aeval_algebraMap_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _), ← Ideal.Quotient.eq_zero_iff_mem]
  have : aeval (fun i => Ideal.Quotient.mk I (X i)) = Ideal.Quotient.mkₐ Q I := algHom_ext fun i => by simp
  rw [this]; rfl

theorem eq_of_linear_map_lem_37 (φ : Q →ₗ[E] E) (c : Q) {e : Q} (he : e ∈ E) : (φ (c * e) : Q) = φ c * e := by
  have := φ.map_smul ⟨e, he⟩ c
  rw [mul_comm c, mul_comm _ e]
  exact congrArg Subtype.val this
theorem aux_sym_1337 (E : IntermediateField k Q) : ∃ φ : Q →ₗ[E] E, ∀ a ∈ E, (φ a : Q) = a := by
  obtain ⟨φ, h⟩ := (Algebra.linearMap E Q).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap E Q).injective)
  exact ⟨φ, fun a ha => congrArg Subtype.val (LinearMap.congr_fun h ⟨a, ha⟩)⟩
def aux_decl_138 (φ : Q →ₗ[E] E) (P : MvPolynomial ι Q) : MvPolynomial ι Q :=
  map (algebraMap E Q) (∑ α ∈ P.support, monomial α (φ (P.coeff α)))
theorem coeff_eq_of_mvpoly_linear_map_lem_6 (φ : Q →ₗ[E] E) (P : MvPolynomial ι Q) (α) : (aux_decl_138 φ P).coeff α = φ (P.coeff α) := by
  classical
  rw [aux_decl_138, coeff_map, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · simp [not_not.1 h]
theorem eval_of_mvpoly_lem (φ : Q →ₗ[E] E) (P : MvPolynomial ι Q) {x : ι → Q} (hx : ∀ i, x i ∈ E) : eval x (aux_decl_138 φ P) = φ (eval x P) := by
  rw [eval_eq x P, aux_decl_138, map_sum, map_sum, map_sum, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [eq_of_linear_map_lem_37 _ _ (prod_mem fun i _ => pow_mem (hx i) _), map_monomial, eval_monomial]
  rfl
theorem aux_lem_15153 (φ : Q →ₗ[E] E) {m : ℕ} (h : P.IsHomogeneous m) : (aux_decl_138 φ P).IsHomogeneous m :=
  fun α q => h fun e => q (by rw [coeff_eq_of_mvpoly_linear_map_lem_6, e]; simp)
theorem mem_of_linear_map_lem_3 (h : ∀ φ : Q →ₗ[E] E, aux_decl_138 φ P ∈ I) : P ∈ I := by
  classical
  let b := Module.Basis.ofVectorSpace E Q
  have : P = ∑ a ∈ P.support.biUnion fun α => (b.repr (P.coeff α)).support, C (b a) * aux_decl_138 (b.coord a) P := by
    ext α
    rw [coeff_sum]
    simp only [coeff_C_mul, coeff_eq_of_mvpoly_linear_map_lem_6]
    by_cases q : P.coeff α = 0
    · simp [q]
    conv_lhs => rw [← b.linearCombination_repr (P.coeff α), Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun α => (b.repr (P.coeff α)).support)
      (mem_support_iff.2 q)) (fun i a => a • b i) fun _ _ => zero_smul _ _]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [this]
  exact sum_mem fun a _ => I.mul_mem_left _ (h _)
theorem aux_mem_lem_602 (hI : aux_sym_10576 I) (hY : aux_sym_10647 I Y) (h : ∀ x ∈ Y, aux_sym_7508 I x ∧ ∀ j, x j ∈ E) (φ : Q →ₗ[E] E) (hP : P ∈ I) : aux_decl_138 φ P ∈ I :=
  aux_mem_lem_283 fun m => by
    have : homogeneousComponent m (aux_decl_138 φ P) = aux_decl_138 φ (homogeneousComponent m P) := by
      ext α
      simp only [coeff_eq_of_mvpoly_linear_map_lem_6, coeff_homogeneousComponent]
      split_ifs <;> simp
    rw [this]
    refine hY.aux_sym_208 (aux_lem_15153 φ (homogeneousComponent_isHomogeneous m P)) fun x hx => ?_
    rw [eval_of_mvpoly_lem _ _ (h x hx).2, (h x hx).1.ev (hI P hP m)]
    simp

theorem aux_lem_351 (O : ValuationSubring L) (x : ι → L) {β μ ν : O.ValueGroup} (hx : ∀ i, O.valuation (x i) ≤ μ)
    (hβ : ∀ α, O.valuation (algebraMap Q L (P.coeff α)) ≤ β) (hν : ∀ α ∈ P.support, μ ^ ∑ i ∈ α.support, α i ≤ ν) :
    O.valuation (aeval x P) ≤ β * ν := by
  rw [aeval_def, eval₂_eq]
  refine Valuation.map_sum_le _ fun α hα => ?_
  rw [map_mul, map_prod]
  refine mul_le_mul' (hβ α) (le_trans ?_ (hν α hα))
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun i _ => (map_pow _ _ _).trans_le (pow_le_pow_left' (hx i) _)
theorem aux_le_lem_5747 {κ : Type} [Fintype κ] (O : ValuationSubring L) (x : κ → L) (i) : O.valuation (x i) ≤ aux_sym_10462 O x :=
  Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ i)
theorem aux_lt_lem_653 {κ : Type} [Fintype κ] (O : ValuationSubring L) {x : κ → L} (h : x ≠ 0) : 0 < aux_sym_10462 O x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact (zero_lt_iff.2 ((map_ne_zero _).2 hi)).trans_le (aux_le_lem_5747 O x i)
theorem aux_ne_zero_lem_340 {κ : Type} [Fintype κ] (O : ValuationSubring L) {x : κ → L} (h : x ≠ 0) : ∃ m, x m ≠ 0 ∧ aux_sym_10462 O x = O.valuation (x m) := by
  obtain ⟨i, -⟩ := Function.ne_iff.1 h
  obtain ⟨m, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun i => O.valuation (x i)
  exact ⟨m, (map_ne_zero O.valuation).1 (e ▸ (aux_lt_lem_653 O h).ne'), e⟩
theorem aux_le_lem {κ : Type} (O : ValuationSubring L) (hO : ∀ c, algebraMap Q L c ∈ O) {v : κ → L} {a : L} {β : O.ValueGroup}
    (h : a ∈ Submodule.span Q (Set.range v)) (aux_sym_6589 : ∀ i, O.valuation (v i) ≤ β) : O.valuation a ≤ β := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨i, rfl⟩ := h; exact aux_sym_6589 i
  | zero => simp
  | add _ _ _ _ p q => exact Valuation.map_add_le _ p q
  | smul c _ _ p =>
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO c))).trans p

variable [Fintype ι]
theorem aux_lem_435 [IsAlgClosed Q] (nd : ∀ x : ι → Q, aux_sym_7508 I x → AuxNs283 F x = 0 → x = 0) :
    ∃ (N : ι → ℕ) (g : ι → ι → MvPolynomial ι Q), ∀ i, X i ^ N i - ∑ j, g i j * F j ∈ I := by
  have (i : ι) : ∃ (N : ℕ) (g : ι → MvPolynomial ι Q), X i ^ N - ∑ j, g j * F j ∈ I := by
    have : X i ∈ (I ⊔ Ideal.span (Set.range F)).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := Q), mem_vanishingIdeal_iff]
      intro x hx
      rw [nd x (fun P hP => hx P (Ideal.mem_sup_left hP)) (funext fun j =>
        hx _ (Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩))), aeval_X]
      rfl
    obtain ⟨N, h⟩ := this
    obtain ⟨p, hp, q, hq, e⟩ := Submodule.mem_sup.1 h
    obtain ⟨g, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hq
    exact ⟨N, g, by rwa [← e, add_sub_cancel_right]⟩
  choose N g h using this
  exact ⟨N, g, h⟩
theorem aux_sym_308 (hI : aux_sym_10576 I) (hF : ∀ j, (F j).IsHomogeneous δ) {N : ι → ℕ} {g : ι → ι → MvPolynomial ι Q}
    (h : ∀ i, X i ^ N i - ∑ j, g i j * F j ∈ I) (O : ValuationSubring L) {β : O.ValueGroup}
    (hβ : ∀ i j α, O.valuation (algebraMap Q L ((g i j).coeff α)) ≤ β) {x : ι → L} (hx : aux_sym_7508 I x) (h0 : x ≠ 0) :
    aux_sym_10462 O x ^ δ ≤ β * aux_sym_10462 O (AuxNs283 F x) := by
  obtain ⟨m, m0, e⟩ := aux_ne_zero_lem_340 O h0
  have q : aeval ((x m)⁻¹ • x) _ = 0 := hx.smul hI (x m)⁻¹ (h m)
  simp only [map_sub, map_pow, aeval_X, map_sum, map_mul, aux_sym_2955 (hF _), Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ m0, one_pow,
    sub_eq_zero] at q
  rw [e, ← map_pow, ← mul_one (x m ^ δ), q, Finset.mul_sum]
  refine Valuation.map_sum_le _ fun j _ => ?_
  rw [mul_left_comm, ← mul_assoc (x m ^ δ), ← mul_pow, mul_inv_cancel₀ m0, one_pow, one_mul, map_mul]
  refine mul_le_mul' ((aux_lem_351 O _ (μ := 1) (fun i => ?_) (hβ m j) fun _ _ => (one_pow _).le).trans_eq (mul_one _)) (aux_le_lem_5747 O (AuxNs283 F x) j)
  rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
  exact inv_mul_le_one_of_le₀ (e ▸ aux_le_lem_5747 O x i) zero_le
theorem const [IsAlgClosed Q] {r : L} (h : ∀ O : ValuationSubring L, (∀ c, algebraMap Q L c ∈ O) → r ∈ O) :
    ∃ c, algebraMap Q L c = r := by
  have h1 : r ∈ (integralClosure (Subring.closure (Set.range (algebraMap Q L))) L).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    exact fun O => h O.1 fun c => O.2 ⟨c, rfl⟩
  rw [← RingHom.coe_range, Subring.closure_eq] at h1
  obtain ⟨p, hp, e⟩ := h1
  obtain ⟨q, rfl, -, hq⟩ := Polynomial.lifts_and_degree_eq_and_monic ((Polynomial.mem_lifts p).2
    (Polynomial.map_surjective _ (algebraMap Q L).rangeRestrict_surjective p)) hp
  have : IsIntegral Q r := ⟨q, hq, by rw [Polynomial.eval₂_map] at e; exact e⟩
  exact minpoly.mem_range_of_degree_eq_one Q r (IsAlgClosed.degree_eq_one_of_irreducible Q (minpoly.irreducible this))
theorem aux_sym_215 [IsAlgClosed Q] (hp : I.IsPrime) (hI : aux_sym_10576 I) (hF : ∀ j, (F j).IsHomogeneous δ) (hF' : ∀ j, (F' j).IsHomogeneous δ)
    (nd : ∀ x : ι → Q, aux_sym_7508 I x → AuxNs283 F x = 0 → x = 0) (h : ∀ i j, F' i * F j - F' j * F i ∈ I) {l : ι} (hl : F l ∉ I) :
    ∃ c, ∀ j, F' j - C c * F j ∈ I := by
  obtain ⟨K, _, _, x, hx⟩ := gen hp
  obtain ⟨N, g, hg⟩ := aux_lem_435 nd
  have aux_sym_7933 := mt (hx _).1 hl
  have e (j) : aeval x (F' j) = aeval x (F' l) / aeval x (F l) * aeval x (F j) := by
    have := (hx _).2 (h j l)
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
    rw [div_mul_eq_mul_div, ← this, mul_div_cancel_right₀ _ aux_sym_7933]
  obtain ⟨c, hc⟩ : ∃ c, algebraMap Q K c = aeval x (F' l) / aeval x (F l) := by
    rcases eq_or_ne x 0 with rfl | h0
    · exact ⟨_, by rw [aeval_zero, aeval_zero, ← map_div₀]⟩
    refine const fun O hO => (O.valuation_le_one_iff _).1 ?_
    have o c := (O.valuation_le_one_iff _).2 (hO c)
    obtain ⟨m, m0, q⟩ := aux_ne_zero_lem_340 O (x := AuxNs283 F x) fun q => aux_sym_7933 (congrFun q l)
    have := (aux_lem_351 O x (aux_le_lem_5747 O x) (fun _ => o _) fun α hα => by rw [← (hF' m).degree_eq_sum_deg_support hα]).trans
      (mul_le_mul_right (aux_sym_308 hI hF hg O (fun _ _ _ => o _) (fun P => (hx P).2) h0) _)
    rwa [one_mul, q, e m, map_mul, mul_le_mul_iff_left₀ (zero_lt_iff.2 ((map_ne_zero _).2 m0))] at this
  exact ⟨c, fun j => (hx _).1 (by rw [map_sub, map_mul, aeval_C, hc, e j, sub_self])⟩
theorem aux_decl_209 [IsAlgClosed Q] (hp : I.IsPrime) (hI : aux_sym_10576 I) (hF : ∀ j, (F j).IsHomogeneous δ)
    (nd : ∀ x : ι → Q, aux_sym_7508 I x → AuxNs283 F x = 0 → x = 0) (hY : aux_sym_10647 I Y)
    (h : ∀ x ∈ Y, aux_sym_7508 I x ∧ (∀ j, x j ∈ E) ∧ ∃ c : Q, c ≠ 0 ∧ ∀ j, c * AuxNs283 F x j ∈ E) :
    ∃ (c : Q) (F' : ι → MvPolynomial ι Q), c ≠ 0 ∧ (∀ j, (F' j).IsHomogeneous δ ∧ F' j - C c * F j ∈ I) ∧
      ∀ j α, (F' j).coeff α ∈ E := by
  by_cases h0 : ∀ j, F j ∈ I
  · exact ⟨1, 0, one_ne_zero, fun j => ⟨isHomogeneous_zero _ _ _, sub_mem (zero_mem _) (I.mul_mem_left _ (h0 j))⟩,
      fun _ _ => zero_mem _⟩
  obtain ⟨l, hl⟩ := not_forall.1 h0
  obtain ⟨φ, hφ⟩ := not_forall.1 (mt (mem_of_linear_map_lem_3 (E := E)) hl)
  obtain ⟨c, hc⟩ := aux_sym_215 hp hI hF (fun j => aux_lem_15153 φ (hF j)) nd (fun i j => hY.aux_sym_208
    (((aux_lem_15153 φ (hF i)).mul (hF j)).sub ((aux_lem_15153 φ (hF j)).mul (hF i))) fun x hx => by
      obtain ⟨-, p, c, c0, q⟩ := h x hx
      have q : ∀ j, c * eval x (F j) ∈ E := q
      rw [← mul_eq_zero_iff_left c0, map_sub, map_mul, map_mul, eval_of_mvpoly_lem _ _ p, eval_of_mvpoly_lem _ _ p, mul_sub, mul_left_comm,
        mul_left_comm c, ← eq_of_linear_map_lem_37 _ _ (q _), ← eq_of_linear_map_lem_37 _ _ (q _), sub_eq_zero]
      congr 2
      ring) hl
  refine ⟨c, _, fun e => hφ (by simpa [e] using hc l), fun j => ⟨aux_lem_15153 φ (hF j), hc j⟩, fun j α => ?_⟩
  rw [coeff_eq_of_mvpoly_linear_map_lem_6]
  exact (φ _).2
theorem small [IsAlgClosed Q] (hp : I.IsPrime) (hI : aux_sym_10576 I) (hF : ∀ j, (F j).IsHomogeneous δ)
    (nd : ∀ x : ι → Q, aux_sym_7508 I x → AuxNs283 F x = 0 → x = 0) (hY : aux_sym_10647 I Y)
    (h : ∀ x ∈ Y, aux_sym_7508 I x ∧ (∀ j, x j ∈ E) ∧ ∃ c : Q, c ≠ 0 ∧ ∀ j, c * AuxNs283 F x j ∈ E) :
    ∃ (c : Q) (s : Finset Q), c ≠ 0 ∧ (∀ a ∈ s, a ∈ E) ∧ ∀ x : ι → Q, aux_sym_7508 I x → x ≠ 0 → ∀ O : ValuationSubring Q,
      aux_sym_10462 O x ^ δ ≤ aux_sym_10462 O (fun a : s => a.1) * aux_sym_10462 O (c • AuxNs283 F x) := by
  classical
  obtain ⟨c, F', c0, h1, h2⟩ := aux_decl_209 hp hI hF nd hY h
  have e (x : ι → Q) (hx : aux_sym_7508 I x) : AuxNs283 F' x = c • AuxNs283 F x := funext fun j => by
    simpa [sub_eq_zero, AuxNs283, aeval_eq_eval] using hx.ev (h1 j).2
  obtain ⟨N, g, hg⟩ := aux_lem_435 (F := F') fun x hx q => nd x hx ((smul_eq_zero_iff_right c0).1 (e x hx ▸ q))
  obtain ⟨φ, hφ⟩ := aux_sym_1337 E
  refine ⟨c, Finset.univ.biUnion fun p : ι × ι => (aux_decl_138 φ (g p.1 p.2)).coeffs, c0, fun a ha => ?_, fun x hx h0 O => ?_⟩
  · obtain ⟨p, -, q⟩ := Finset.mem_biUnion.1 ha
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 q
    rw [coeff_eq_of_mvpoly_linear_map_lem_6]
    exact (φ _).2
  rw [← e x hx]
  refine aux_sym_308 hI (fun j => (h1 j).1) (N := N) (g := fun i j => aux_decl_138 φ (g i j)) (fun i => ?_) O (fun i j α => ?_) hx h0
  · convert aux_mem_lem_602 hI hY (fun x hx => ⟨(h x hx).1, (h x hx).2.1⟩) φ (hg i) using 1
    ext α
    simp only [coeff_eq_of_mvpoly_linear_map_lem_6, coeff_sub, coeff_sum, coeff_mul, map_sub, map_sum, AddSubgroupClass.coe_sub,
      AddSubmonoidClass.coe_finsetSum, eq_of_linear_map_lem_37 _ _ (h2 _ _)]
    rw [hφ]
    rw [coeff_X_pow]
    split_ifs
    exacts [one_mem _, zero_mem _]
  · by_cases q : (aux_decl_138 φ (g i j)).coeff α = 0
    · simp [q]
    exact aux_le_lem_5747 O (fun a : (Finset.univ.biUnion fun p : ι × ι => (aux_decl_138 φ (g p.1 p.2)).coeffs : Finset Q) => a.1)
      ⟨_, Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_univ _, coeff_mem_coeffs α q⟩⟩

section
variable {κ κ' : Type} [Fintype κ] [Fintype κ']
def aux_sym_1193 (t : κ → Q) (ψ : κ → MvPolynomial ι Q) : MvPolynomial ι Q := ∑ l, C (t l) * ψ l
omit [Fintype ι] in
theorem of_mvpoly_lem_404 (t : κ → Q) {ψ : κ → MvPolynomial ι Q} (h : ∀ l, (ψ l).IsHomogeneous δ) : (aux_sym_1193 t ψ).IsHomogeneous δ :=
  .sum _ _ _ fun l _ => (h l).C_mul _
omit [Fintype ι] in
theorem aeval_sum_eq_of_mvpoly_lem_8 (t : κ → Q) (ψ : κ → MvPolynomial ι Q) (x : ι → L) : aeval x (aux_sym_1193 t ψ) = ∑ l, t l • aeval x (ψ l) := by
  simp [aux_sym_1193, Algebra.smul_def]
omit [Fintype ι] in
theorem eval_eq_of_mvpoly_lem_52 (t : κ → Q) (ψ : κ → MvPolynomial ι Q) (x : ι → Q) : eval x (aux_sym_1193 t ψ) = t ⬝ᵥ fun l => eval x (ψ l) := by
  simp [aux_sym_1193, dotProduct]
theorem aux_sym_6780 (t x : ι → Q) : eval x (aux_sym_1193 t X) = t ⬝ᵥ x := by simp [eval_eq_of_mvpoly_lem_52]
def aux_sym_7730 (E : IntermediateField k Q) (v : κ → Q) : Prop := ∃ s, s ≠ 0 ∧ ∀ j, s * v j ∈ E
theorem aux_sym_5992 [DecidableEq κ] {B : Matrix κ κ Q} (h : B.det ≠ 0) (v : κ → L) (j : κ) :
    v j ∈ Submodule.span Q (Set.range fun a => ∑ l, B a l • v l) := by
  refine (Submodule.mem_span_range_iff_exists_fun Q).2 ⟨B⁻¹ j, ?_⟩
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, B.nonsing_inv_mul h.isUnit]
  simp [Matrix.one_apply]
theorem solve {A : Matrix κ κ' Q} (inj : ∀ v, A *ᵥ v = 0 → v = 0) (hA : ∀ i j, A i j ∈ E) {t : κ' → Q} (h : ∀ i, (A *ᵥ t) i ∈ E)
    (j : κ') : t j ∈ E := by
  obtain ⟨φ, hφ⟩ := aux_sym_1337 E
  have := inj (t - fun j => (φ (t j) : Q)) (funext fun i => by
    rw [mulVec_sub, Pi.sub_apply, ← hφ _ (h i)]
    simp only [mulVec, dotProduct, map_sum, AddSubmonoidClass.coe_finsetSum, mul_comm (A _ _), eq_of_linear_map_lem_37 _ _ (hA _ _), sub_self]
    rfl)
  rw [congrFun (sub_eq_zero.1 this) j]
  exact (φ _).2
theorem aux_sym_288 {A : Matrix κ κ' Q} (inj : ∀ v, A *ᵥ v = 0 → v = 0) (hA : ∀ j, aux_sym_7730 E fun i => A i j) {t : κ' → Q}
    (ht : ∀ j, t j ≠ 0 ∧ t j ∈ E) (h : aux_sym_7730 E (A *ᵥ t)) : aux_sym_7730 E (Function.uncurry A) := by
  choose r aux_sym_6612 hr using hA
  obtain ⟨s, s0, h⟩ := h
  have e (v : κ' → Q) : (of fun i j => r j * A i j) *ᵥ v = A *ᵥ (r * v) := funext fun i => Finset.sum_congr rfl fun j _ => by
    simp only [of_apply, Pi.mul_apply]; ring
  have := solve (A := of fun i j => r j * A i j) (fun v q => funext fun j =>
    (mul_eq_zero.1 (congrFun (inj _ (e v ▸ q)) j)).resolve_left (aux_sym_6612 j)) (fun i j => hr j i) (t := fun j => (r j)⁻¹ * (s * t j)) fun i => by
      rw [e, show (r * fun j => (r j)⁻¹ * (s * t j)) = s • t from funext fun j => mul_inv_cancel_left₀ (aux_sym_6612 j) _, mulVec_smul]
      exact h i
  refine ⟨s, s0, fun p => ?_⟩
  convert div_mem (mul_mem (hr p.2 p.1) (this p.2)) (ht p.2).2 using 1
  have := aux_sym_6612 p.2
  have := (ht p.2).1
  change s * A p.1 p.2 = _
  field_simp
theorem mem_of_matrix_lem_21 {A : Matrix κ κ' Q} (inj : ∀ v, A *ᵥ v = 0 → v = 0) {s r : Q} (s0 : s ≠ 0) (hA : ∀ p, s * Function.uncurry A p ∈ E)
    {t : κ' → Q} (h : ∀ i, r * (A *ᵥ t) i ∈ E) (j : κ') : s⁻¹ * r * t j ∈ E :=
  solve (A := s • A) (fun v q => inj v ((smul_eq_zero_iff_right s0).1 (smul_mulVec s A v ▸ q))) (fun i j => hA (i, j))
    (t := (s⁻¹ * r) • t) (fun i => by rw [smul_mulVec, mulVec_smul, smul_smul, mul_inv_cancel_left₀ s0]; exact h i) j
theorem aux_decl_334 [DecidableEq ι] {x : ι → L} (hx : ∀ P, aeval x P = 0 ↔ P ∈ I) {ψ : κ → MvPolynomial ι Q} {χ : κ' → MvPolynomial ι Q}
    {e e' : ℕ} (hψ : ∀ a, (ψ a).IsHomogeneous e) (hχ : ∀ l, (χ l).IsHomogeneous e')
    (h1 : ∀ i a, x i * aeval x (ψ a) ∈ Submodule.span Q (Set.range fun l => aeval x (χ l)))
    (h2 : ∀ G H : MvPolynomial ι Q, (∀ a, aeval x G / aeval x H * aeval x (ψ a) ∈
      Submodule.span Q (Set.range fun l => aeval x (χ l))) → aeval x G / aeval x H ∈ Submodule.span Q (Set.range x))
    (h3 : ∀ G ∈ I, G.IsHomogeneous 1 → G = 0) (hY : aux_sym_10647 I Y)
    (h : ∀ z ∈ Y, aux_sym_7508 I z ∧ (∃ a, eval z (ψ a) ≠ 0) ∧ (aux_sym_7730 E fun a => eval z (ψ a)) ∧ aux_sym_7730 E fun l => eval z (χ l)) :
    ∃ N T : Matrix ι ι Q, T * N = 1 ∧ (∀ j, ∃ z ∈ Y, ∃ s : Q, s ≠ 0 ∧ N.col j = s • z) ∧ (∀ z ∈ Y, aux_sym_7730 E (T *ᵥ z)) ∧
      ∃ z ∈ Y, ∀ j, (T *ᵥ z) j ≠ 0 := by
  choose! p p0 hp using fun z hz => (h z hz).2.2.1
  choose! q q0 hq using fun z hz => (h z hz).2.2.2
  obtain ⟨φ, hφ⟩ := aux_sym_1337 E
  have l1 (t : ι → Q) := of_mvpoly_lem_404 t (isHomogeneous_X Q)
  have aux_sym_7933 (t : ι → Q) (ht : aux_sym_1193 t X ∈ I) (z) : t ⬝ᵥ z = 0 := by rw [← aux_sym_6780, h3 _ ht (l1 t), map_zero]
  let w (z : ι → Q) := (q z / p z) • z
  have aux_sym_472 (t : ι → Q) : ∃ t', ∀ z ∈ Y, (φ (t ⬝ᵥ w z) : Q) = t' ⬝ᵥ w z := by
    have (a : κ) : ∃ c : κ' → Q, ∑ l, c l • aeval x (χ l) = aeval x (aux_sym_1193 t X * ψ a) := (Submodule.mem_span_range_iff_exists_fun Q).1 (by
      rw [map_mul, aeval_sum_eq_of_mvpoly_lem_8, Finset.sum_mul]
      exact sum_mem fun i _ => by rw [smul_mul_assoc, aeval_X]; exact Submodule.smul_mem _ _ (h1 i a))
    choose c hc using this
    let H (a) := aux_sym_1193 (fun l => (φ (c a l) : Q)) χ
    have e2 (z) (hz : z ∈ Y) (a) : φ (t ⬝ᵥ w z) * (p z * eval z (ψ a)) = q z * eval z (H a) := by
      have e1 := (h z hz).1.ev ((hx (aux_sym_1193 t X * ψ a - aux_sym_1193 (c a) χ)).1 (by rw [map_sub, aeval_sum_eq_of_mvpoly_lem_8 (c a), hc, sub_self]))
      rw [map_sub, map_mul, aux_sym_6780, eval_eq_of_mvpoly_lem_52, sub_eq_zero] at e1
      rw [← eq_of_linear_map_lem_37 _ _ (hp z hz a), dotProduct_smul, smul_eq_mul, mul_mul_mul_comm, div_mul_cancel₀ _ (p0 z hz), e1, eval_eq_of_mvpoly_lem_52]
      simp only [dotProduct, Finset.mul_sum, mul_left_comm (q z), map_sum, AddSubmonoidClass.coe_finsetSum, eq_of_linear_map_lem_37 _ _ (hq z hz _)]
    obtain ⟨z₀, hz₀, -⟩ := hY 1 0 (isHomogeneous_one _ _) fun o => by simpa using (hx 1).2 o
    obtain ⟨b, hb⟩ := (h z₀ hz₀).2.1
    have aux_sym_3389 : aeval x (ψ b) ≠ 0 := fun o => hb ((h z₀ hz₀).1.ev ((hx _).1 o))
    have aux_sym_7858 (a) : aeval x (H b) / aeval x (ψ b) * aeval x (ψ a) = aeval x (H a) := by
      have := (hx _).2 (hY.aux_sym_208 (((of_mvpoly_lem_404 _ hχ).mul (hψ a)).sub ((of_mvpoly_lem_404 _ hχ).mul (hψ b)) : (H b * ψ a - H a * ψ b).IsHomogeneous _)
        fun z hz => by
          rw [← mul_eq_zero_iff_left (q0 z hz), map_sub, map_mul, map_mul]
          linear_combination eval z (ψ b) * e2 z hz a - eval z (ψ a) * e2 z hz b)
      rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
      rw [div_mul_eq_mul_div, this, mul_div_cancel_right₀ _ aux_sym_3389]
    obtain ⟨t', ht⟩ := (Submodule.mem_span_range_iff_exists_fun Q).1 (h2 (H b) (ψ b) fun a => by
      rw [aux_sym_7858, aeval_sum_eq_of_mvpoly_lem_8]
      exact sum_mem fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
    refine ⟨t', fun z hz => ?_⟩
    obtain ⟨a, ha⟩ := (h z hz).2.1
    have aux_sym_755 := (h z hz).1.ev ((hx (aux_sym_1193 t' X * ψ a - H a)).1 (by
      rw [map_sub, map_mul, ← aux_sym_7858 a, ← ht, aeval_sum_eq_of_mvpoly_lem_8 t']; simp))
    rw [map_sub, map_mul, aux_sym_6780, sub_eq_zero] at aux_sym_755
    refine mul_right_cancel₀ (mul_ne_zero (p0 z hz) ha) ?_
    rw [e2 z hz, dotProduct_smul, smul_eq_mul, mul_mul_mul_comm, div_mul_cancel₀ _ (p0 z hz), aux_sym_755]
  have top : Submodule.span Q (w '' Y) = ⊤ := by_contra fun n => by
    obtain ⟨f, aux_sym_1305, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have e (z) : f z = (fun i => f fun j => if i = j then 1 else 0) ⬝ᵥ z := by
      rw [f.pi_apply_eq_sum_univ z, dotProduct_comm]; rfl
    refine aux_sym_1305 (LinearMap.ext fun z => (e z).trans (aux_sym_7933 _ (hY.aux_sym_208 (l1 _) fun y hy => ?_) z))
    have : f (w y) = 0 := hf (Submodule.subset_span ⟨y, hy, rfl⟩)
    rwa [map_smul, smul_eq_zero_iff_right (div_ne_zero (q0 y hy) (p0 y hy)), e, ← aux_sym_6780] at this
  obtain ⟨f, f1, -, f2⟩ := Submodule.exists_fun_fin_finrank_span_eq Q (w '' Y)
  let ε := Fintype.equivFinOfCardEq (α := ι) (n := Module.finrank Q (Submodule.span Q (w '' Y))) (by rw [top]; simp)
  let N : Matrix ι ι Q := of fun i j => f (ε j) i
  have u : IsUnit N.det := N.isUnit_iff_isUnit_det.1 (linearIndependent_cols_iff_isUnit.1 (f2.comp ε ε.injective))
  have u1 := N.nonsing_inv_mul u
  refine ⟨N, N⁻¹, u1, fun j => ?_, fun z hz => ⟨_, div_ne_zero (q0 z hz) (p0 z hz), fun j => ?_⟩, ?_⟩
  · obtain ⟨z, hz, e⟩ := f1 (ε j)
    exact ⟨z, hz, _, div_ne_zero (q0 z hz) (p0 z hz), e.symm⟩
  · obtain ⟨t', ht⟩ := aux_sym_472 (N⁻¹ j)
    have : t' ᵥ* N = N⁻¹ j ᵥ* N := funext fun l => by
      obtain ⟨y, hy, e⟩ := f1 (ε l)
      have := ht y hy
      rw [e] at this
      refine this.symm.trans (hφ _ ?_)
      rw [show N⁻¹ j ⬝ᵥ f (ε l) = (N⁻¹ * N) j l from rfl, u1, Matrix.one_apply]
      split_ifs
      exacts [one_mem _, zero_mem _]
    have : t' = N⁻¹ j := by simpa [N.mul_nonsing_inv u] using congrArg (· ᵥ* N⁻¹) this
    have e := ht z hz
    rw [this, dotProduct_smul _ _ z] at e
    exact (e ▸ (φ _).2 : (q z / p z) • (N⁻¹ j ⬝ᵥ z) ∈ E)
  · obtain ⟨z, hz, e⟩ := hY _ _ (.prod Finset.univ _ _ fun j _ => l1 (N⁻¹ j)) fun o => by
      rw [← hx, map_prod, Finset.prod_eq_zero_iff] at o
      obtain ⟨j, -, o⟩ := o
      have : (N⁻¹ * N) j j = 0 := aux_sym_7933 _ ((hx _).1 o) _
      simp [u1] at this
    rw [map_prod, Finset.prod_ne_zero_iff] at e
    exact ⟨z, hz, fun j => (aux_sym_6780 (N⁻¹ j) z).symm.trans_ne (e j (Finset.mem_univ j))⟩
end

def aux_sym_6682 (T : Matrix ι ι Q) : MvPolynomial ι Q →ₐ[Q] MvPolynomial ι Q := aeval fun i => aux_sym_1193 (T i) X
theorem eval_eq_of_mvpoly_matrix_lem (T : Matrix ι ι Q) (z : ι → Q) (P : MvPolynomial ι Q) : eval z (aux_sym_6682 T P) = eval (T *ᵥ z) P :=
  AlgHom.congr_fun (algHom_ext (f := (aeval z).comp (aux_sym_6682 T)) (g := aeval (T *ᵥ z)) fun i => by
    rw [AlgHom.comp_apply, aux_sym_6682, aeval_X, aeval_X]; exact aux_sym_6780 _ _) P
theorem of_matrix_lem_289 (T : Matrix ι ι Q) (h : P.IsHomogeneous δ) : (aux_sym_6682 T P).IsHomogeneous δ :=
  one_mul δ ▸ h.aeval _ fun i => of_mvpoly_lem_404 (T i) (isHomogeneous_X Q)
theorem comap_of_matrix_lem (T : Matrix ι ι Q) (hI : aux_sym_10576 I) : aux_sym_10576 (I.comap (aux_sym_6682 T)) := fun P hP m => by
  have := hI _ hP m
  rw [← sum_homogeneousComponent P, map_sum, map_sum] at this
  simp only [homogeneousComponent_of_mem (of_matrix_lem_289 T (homogeneousComponent_isHomogeneous _ P)), Finset.sum_ite_eq] at this
  split_ifs at this with h
  · exact this
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using h)]
    exact zero_mem _
theorem aux_sym_6681 [IsAlgClosed Q] [DecidableEq ι] (hp : I.IsPrime) (hI : aux_sym_10576 I) (hF : ∀ j, (F j).IsHomogeneous δ)
    (nd : ∀ x : ι → Q, aux_sym_7508 I x → AuxNs283 F x = 0 → x = 0) (hY : aux_sym_10647 I Y) {N T : Matrix ι ι Q} (u : T * N = 1)
    (h : ∀ x ∈ Y, aux_sym_7508 I x ∧ aux_sym_7730 E (T *ᵥ x) ∧ aux_sym_7730 E (T *ᵥ AuxNs283 F x)) :
    ∃ (c : Q) (s : Finset Q), c ≠ 0 ∧ (∀ a ∈ s, a ∈ E) ∧ ∀ x : ι → Q, aux_sym_7508 I x → x ≠ 0 → ∀ O : ValuationSubring Q,
      aux_sym_10462 O (T *ᵥ x) ^ δ ≤ aux_sym_10462 O (fun a : s => a.1) * aux_sym_10462 O (c • T *ᵥ AuxNs283 F x) := by
  have u1 (z) : T *ᵥ N *ᵥ z = z := by rw [mulVec_mulVec, u, one_mulVec]
  have aux_sym_8753 (z) : N *ᵥ T *ᵥ z = z := by rw [mulVec_mulVec, mul_eq_one_comm.1 u, one_mulVec]
  have e (y : ι → Q) : AuxNs283 (fun j => aux_sym_6682 N (aux_sym_1193 (T j) F)) y = T *ᵥ AuxNs283 F (N *ᵥ y) := funext fun j => (eval_eq_of_mvpoly_matrix_lem _ _ _).trans (eval_eq_of_mvpoly_lem_52 _ _ _)
  have o (x : ι → Q) (hx : aux_sym_7508 I x) : aux_sym_7508 (I.comap (aux_sym_6682 T)) (T *ᵥ x) := fun P hP => (eval_eq_of_mvpoly_matrix_lem T x P).symm.trans (hx hP)
  obtain ⟨c, s, c0, h1, h2⟩ := small (E := E) (Y := {y | ∃ x ∈ Y, ∃ s : Q, s ≠ 0 ∧ y = s • T *ᵥ x ∧ ∀ j, y j ∈ E})
    (Ideal.comap_isPrime (aux_sym_6682 T) I) (comap_of_matrix_lem T hI) (fun j => of_matrix_lem_289 N (of_mvpoly_lem_404 (T j) hF)) (fun y hy q => by
      rw [← u1 y, nd (N *ᵥ y) (fun P hP => (eval_eq_of_mvpoly_matrix_lem N y P).symm.trans (hy (by
        rwa [Ideal.mem_comap, show aux_sym_6682 T (aux_sym_6682 N P) = P from MvPolynomial.funext fun z => by rw [eval_eq_of_mvpoly_matrix_lem, eval_eq_of_mvpoly_matrix_lem, aux_sym_8753]])))
        (by rw [← aux_sym_8753 (AuxNs283 F _), ← e, q, mulVec_zero]), mulVec_zero]) (fun G m hG n => by
      obtain ⟨x, hx, q⟩ := hY _ _ (of_matrix_lem_289 T hG) n
      obtain ⟨s, s0, hs⟩ := (h x hx).2.1
      exact ⟨_, ⟨x, hx, s, s0, rfl, hs⟩, (aux_sym_2955 hG s _).trans_ne (mul_ne_zero (pow_ne_zero _ s0) (eval_eq_of_mvpoly_matrix_lem T x G ▸ q))⟩) (by
      rintro _ ⟨x, hx, s, s0, rfl, hs⟩
      obtain ⟨r, aux_sym_6612, hr⟩ := (h x hx).2.2
      refine ⟨(o x (h x hx).1).smul (comap_of_matrix_lem T hI) s, hs, r / s ^ δ, div_ne_zero aux_sym_6612 (pow_ne_zero _ s0), fun j => ?_⟩
      rw [e, mulVec_smul, aux_sym_8753, show AuxNs283 F (s • x) = s ^ δ • AuxNs283 F x from funext fun j => aux_sym_2955 (hF j) s x, mulVec_smul, Pi.smul_apply,
        smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ s0)]
      exact hr j)
  refine ⟨c, s, c0, h1, fun x hx h0 O => ?_⟩
  have := h2 _ (o x hx) (fun q => h0 (by rw [← aux_sym_8753 x, q, mulVec_zero])) O
  rwa [e, aux_sym_8753] at this

section
variable {Ω κ κ' : Type} [Field Ω] [Algebra Ω Q] [Fintype κ] [Fintype κ']
omit [Fintype ι] in
theorem aux_sym_6746 {x : ι → L} (hx : ∀ P, aeval x P = 0 ↔ P ∈ I) {f : κ → MvPolynomial ι Ω} {g : MvPolynomial ι Ω}
    (h : Ideal.Quotient.mk (I.comap (map (algebraMap Ω Q))) g ∈
      Submodule.span Ω (Set.range fun j => Ideal.Quotient.mk (I.comap (map (algebraMap Ω Q))) (f j))) :
    aeval x (map (algebraMap Ω Q) g) ∈ Submodule.span Q (Set.range fun j => aeval x (map (algebraMap Ω Q) (f j))) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 h
  have : aux_sym_1193 c f - g ∈ I.comap (map (algebraMap Ω Q)) := Ideal.Quotient.eq.1 (by
    rw [← hc, aux_sym_1193, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [C_mul']; rfl)
  refine (Submodule.mem_span_range_iff_exists_fun Q).2 ⟨fun j => algebraMap Ω Q (c j), ?_⟩
  have := (hx _).2 this
  simp only [aux_sym_1193, map_sub, map_sum, map_mul, map_C, aeval_C, sub_eq_zero] at this
  simpa only [Algebra.smul_def] using this
theorem aux_decl_76 [DecidableEq ι] [DecidableEq κ] [DecidableEq κ'] (hp : I.IsPrime) (h3 : ∀ G ∈ I, G.IsHomogeneous 1 → G = 0)
    (aux_sym_7045 : ∀ (L : Type) [Field L] [Algebra Q L] (x : ι → L), RingHom.ker (aeval x : MvPolynomial ι Q →ₐ[Q] L) = I →
      ∀ a ∈ IntermediateField.adjoin Q (Set.range x), (∀ O : ValuationSubring L, (∀ c, algebraMap Q L c ∈ O) →
        O.valuation a ≤ aux_sym_10462 O x) → a ∈ Submodule.span Q (Set.range x))
    {f : κ → MvPolynomial ι Ω} {g : κ' → MvPolynomial ι Ω} {e e' : ℕ} (hf : ∀ a, (f a).IsHomogeneous e)
    (hg : ∀ l, (g l).IsHomogeneous e')
    (mul : Submodule.span Ω (Set.range fun j => Ideal.Quotient.mk (I.comap (map (algebraMap Ω Q))) (g j)) = Submodule.span Ω
      (Set.range fun p : ι × κ => Ideal.Quotient.mk (I.comap (map (algebraMap Ω Q))) (X p.1 * f p.2)))
    {A : Matrix κ κ Q} {B : Matrix κ' κ' Q} (hA : A.det ≠ 0) (hB : B.det ≠ 0) (hY : aux_sym_10647 I Y)
    (h : ∀ z ∈ Y, aux_sym_7508 I z ∧ (∃ j, aeval z (f j) ≠ 0) ∧ aux_sym_7730 E (A *ᵥ fun j => aeval z (f j)) ∧ aux_sym_7730 E (B *ᵥ fun j => aeval z (g j))) :
    ∃ N T : Matrix ι ι Q, T * N = 1 ∧ (∀ j, ∃ z ∈ Y, ∃ s : Q, s ≠ 0 ∧ N.col j = s • z) ∧ (∀ z ∈ Y, aux_sym_7730 E (T *ᵥ z)) ∧
      ∃ z ∈ Y, ∀ j, (T *ᵥ z) j ≠ 0 := by
  obtain ⟨L, _, _, x, hx⟩ := gen hp
  have h' : ∀ z ∈ Y, aux_sym_7508 I z ∧ (∃ a, eval z (aux_sym_1193 (A a) fun j => map (algebraMap Ω Q) (f j)) ≠ 0) ∧
      (aux_sym_7730 E fun a => eval z (aux_sym_1193 (A a) fun j => map (algebraMap Ω Q) (f j))) ∧
      aux_sym_7730 E fun a => eval z (aux_sym_1193 (B a) fun j => map (algebraMap Ω Q) (g j)) := fun z hz => by
    simp only [eval_eq_of_mvpoly_lem_52, eval_map, ← aeval_def]
    exact ⟨(h z hz).1, Function.ne_iff.1 (mt (eq_zero_of_mulVec_eq_zero hA) (Function.ne_iff.2 (h z hz).2.1)), (h z hz).2.2⟩
  refine aux_decl_334 hx (fun a => of_mvpoly_lem_404 _ fun j => (hf j).map _) (fun a => of_mvpoly_lem_404 _ fun j => (hg j).map _) (fun i a => ?_)
    (fun G H q => ?_) h3 hY h'
  · simp only [aeval_sum_eq_of_mvpoly_lem_8, Finset.mul_sum, mul_smul_comm]
    refine sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.span_le.2 (Set.range_subset_iff.2 (aux_sym_5992 hB _)) ?_)
    simpa only [map_mul, map_X, aeval_X] using aux_sym_6746 hx (g := X i * f j) (mul.ge (Submodule.subset_span ⟨(i, j), rfl⟩))
  have m (G : MvPolynomial ι Q) : aeval x G ∈ IntermediateField.adjoin Q (Set.range x) :=
    IntermediateField.algebra_adjoin_le_adjoin _ _ (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨G, rfl⟩)
  refine aux_sym_7045 L x (Ideal.ext hx) _ (div_mem (m G) (m H)) fun O hO => ?_
  obtain ⟨z, hz, -⟩ := hY 1 0 (isHomogeneous_one _ _) hp.one_notMem
  obtain ⟨b, hb⟩ := (h' z hz).2.1
  obtain ⟨a, a0, e⟩ := aux_ne_zero_lem_340 O (x := fun a => aeval x (aux_sym_1193 (A a) fun j => map (algebraMap Ω Q) (f j)))
    fun o => hb ((h z hz).1.ev ((hx _).1 (congrFun o b)))
  refine le_of_mul_le_mul_right ?_ (zero_lt_iff.2 ((map_ne_zero O.valuation).2 a0))
  rw [← map_mul, ← e]
  refine aux_le_lem O hO (q a) fun l => aux_le_lem O hO ((Submodule.mem_span_range_iff_exists_fun Q).2 ⟨_, (aeval_sum_eq_of_mvpoly_lem_8 _ _ _).symm⟩)
    fun j => aux_le_lem O hO (aux_sym_6746 hx (mul.le (Submodule.subset_span ⟨j, rfl⟩))) fun p => ?_
  simp only [map_mul, map_X, aeval_X, aeval_sum_eq_of_mvpoly_lem_8]
  exact mul_le_mul' (aux_le_lem_5747 O x _) (aux_le_lem O hO (aux_sym_5992 hA (fun j => aeval x (map (algebraMap Ω Q) (f j))) _) (aux_le_lem_5747 O _))
omit [Algebra Q L] in
theorem le_of_matrix_lem_82 (O : ValuationSubring L) (T : Matrix κ κ' L) (x : κ' → L) :
    aux_sym_10462 O (T *ᵥ x) ≤ aux_sym_10462 O (Function.uncurry T) * aux_sym_10462 O x := Finset.sup_le fun i _ => Valuation.map_sum_le _ fun j _ =>
  (map_mul _ _ _).trans_le (mul_le_mul' (aux_le_lem_5747 O (Function.uncurry T) (i, j)) (aux_le_lem_5747 O x j))
end

end
end AuxNs5267.aux_sym_340
