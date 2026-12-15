import Proofs.LinearRecurrence.LinearRecurrenceNs142PolynomialRings42

set_option linter.unusedSectionVars false

namespace LinearRecurrenceNs142

open LinearRecurrenceNs142.K MvPolynomial

variable [Primcodable AlgebraicNumbers] [LinearRecurrenceNatNs8.ComputableTypeclass] {R : Type} [CommRing R] [Algebra R AlgebraicNumbers] [ComputableInjTypeclass R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

variable {σ : Type} [Fintype σ] {S : A → Finset (MvPolynomial σ R)}
  {t : σ → A → ∀ i, (ι → Ω i) → Ω i}

section
omit [Primcodable AlgebraicNumbers] [LinearRecurrenceNatNs8.ComputableTypeclass]

variable (σ) in
noncomputable def wittSubspaceDef_64 (l : List ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k => l.count (Fintype.equivFin σ k).1

theorem witt_subspace_eq_lem_3440 (l : List ℕ) (k : σ) : wittSubspaceDef_64 σ l k = l.count (Fintype.equivFin σ k).1 := rfl

end

omit [LinearRecurrenceNatNs8.ComputableTypeclass] [Algebra R AlgebraicNumbers] [ComputableInjTypeclass R] [Primcodable AlgebraicNumbers] in
theorem witt_subspace_eq_lem_1426 (k : σ) : combinatoricsGraphDef_34 R σ (Fintype.equivFin σ k) = X k := by simp [combinatoricsGraphDef_34]

omit [LinearRecurrenceNatNs8.ComputableTypeclass] [Algebra R AlgebraicNumbers] [ComputableInjTypeclass R] [Primcodable AlgebraicNumbers] in
theorem card_abs_exists_lem_14 (l : List ℕ) : (l.map (combinatoricsGraphDef_34 R σ)).prod = monomial (wittSubspaceDef_64 σ l) 1 := by
  induction l with
  | nil => rw [show wittSubspaceDef_64 σ [] = 0 from Finsupp.ext fun _ => rfl]; rfl
  | cons n l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases h : n < Fintype.card σ
    · obtain ⟨k, rfl⟩ : ∃ k, (Fintype.equivFin σ k).1 = n :=
        ⟨(Fintype.equivFin σ).symm ⟨n, h⟩, by simp⟩
      rw [witt_subspace_eq_lem_1426, X, monomial_mul_monomial, one_mul]
      congr 2
      ext j
      classical
      simp [witt_subspace_eq_lem_3440, List.count_cons, Finsupp.single_apply, Fin.val_inj, add_comm]
    · rw [combinatoricsGraphDef_34, dif_neg h, one_mul]
      congr 2
      ext j
      rw [witt_subspace_eq_lem_3440, witt_subspace_eq_lem_3440, List.count_cons_of_ne]
      rintro rfl
      exact h (Fin.isLt _)

omit [LinearRecurrenceNatNs8.ComputableTypeclass] in
theorem witt_subspace_eq_lem_2360 (m : CoreArithmeticNs3006) :
    matrix_linear_eq_of_mvpoly_poly_lem_274 R σ m = (m.map fun t => monomial (wittSubspaceDef_64 σ t.1) (supp_coeff_eq_lem_16 t.2 : R)).sum := by
  simp only [matrix_linear_eq_of_mvpoly_poly_lem_274, card_abs_exists_lem_14, C_mul_monomial, mul_one]

omit [Primcodable AlgebraicNumbers] [LinearRecurrenceNatNs8.ComputableTypeclass] in
theorem computable_eq_lem_418 {l : A → List ℕ} (hl : Computable l) (n : ℕ) :
    Computable fun a => (l a).count n :=
  (LinearRecurrenceNatNs8.computable_eq_lem_26 (LinearRecurrenceNatNs8.computable_eq_lem_38 hl (h := fun _ b => decide (b = n))
    (LinearRecurrenceNatNs8.computable_eq_lem_590 Computable.snd (Computable.const n)).decide)).of_eq fun a => by
    rw [List.count_eq_countP, List.countP_eq_length_filter]
    congr 2

omit [Primcodable AlgebraicNumbers] [LinearRecurrenceNatNs8.ComputableTypeclass] in
theorem computable_abs_sum_eq_lem {f : σ → A → ℕ} (h : ∀ k, Computable (f k)) : Computable fun a => ∑ k, f k a := by
  classical
  induction (Finset.univ : Finset σ) using Finset.induction_on with
  | empty => exact Computable.const 0
  | insert k s hk ih => exact (LinearRecurrenceNatNs8.add (h k) ih).of_eq fun a => by rw [Finset.sum_insert hk]

attribute [local irreducible] WittSubspaceNs282 WittSubspaceNs1102

section
variable {R' : Type} [CommRing R'] [Algebra R' AlgebraicNumbers] [ComputableInjTypeclass R'] {f : ∀ i, R' →+* Ω i}

theorem witt_subspace_eq_of_computable_lem_10 (hf : WittSubspaceNs282 e fun (n : ℕ) i (_ : ι → Ω i) => f i (supp_coeff_eq_lem_16 n)) {m : A → CoreArithmeticNs3006}
    (hm : Computable m) (ht : ∀ k, WittSubspaceNs282 e (t k)) :
    WittSubspaceNs282 e fun a i x => eval₂ (f i) (fun k => t k a i x) (matrix_linear_eq_of_mvpoly_poly_lem_274 R' σ (m a)) :=
  (WittSubspaceNs282.linear_recurrence_eq_of_computable_lem_2 (F := fun y : A × List ℕ × ℕ => fun i x => f i (supp_coeff_eq_lem_16 y.2.2) *
      ∏ k, t k y.1 i x ^ y.2.1.count (Fintype.equivFin σ k).1)
    ((hf.comp (LinearRecurrenceNatNs8.snd .snd)).mul (.prod_eq_lem_138 fun k => ((ht k).comp .fst).pow
      (computable_eq_lem_418 (LinearRecurrenceNatNs8.computable_eq_lem_10 .snd) _))) hm).core_arithmetic_eq_lem_216 fun a i x => by
    rw [witt_subspace_eq_lem_2360, ← coe_eval₂Hom, map_list_sum, List.map_map]
    refine congrArg _ (List.map_congr_left fun s _ => ?_)
    simp [eval₂_monomial, Finsupp.prod_fintype, witt_subspace_eq_lem_3440]

theorem witt_subspace_eq_zero_of_mvpoly_poly_lem_18 (hf : WittSubspaceNs282 e fun (n : ℕ) i (_ : ι → Ω i) => f i (supp_coeff_eq_lem_16 n))
    {S : A → Finset (MvPolynomial σ R')} (h : WittSubspaceNs1200 S) (ht : ∀ k, WittSubspaceNs282 e (t k)) :
    WittSubspaceNs1102 e fun a i x => ∀ m ∈ S a, eval₂ (f i) (fun k => t k a i x) m = 0 := by
  obtain ⟨L, hL, k⟩ := h
  have h0 := witt_subspace_eq_of_computable_lem_10 (t := fun k (y : A × CoreArithmeticNs3006) => t k y.1) (m := fun y => y.2) hf .snd
    fun k => (ht k).comp (g := fun y : A × CoreArithmeticNs3006 => y.1) .fst
  have h1 := (h0.eq WittSubspaceNs282.mvpoly_poly_eq_lem_20).linear_recurrence_mem_of_prime_computable_lem hL
  exact h1.congr fun a i x => by simp [k, mvpoly_poly_coeff_le_lem_12]

theorem witt_subspace_eq_of_mvpoly_poly_lem_108 {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)]
    (hf : WittSubspaceNs282 e fun (n : ℕ) i (_ : ι ⊕ J → Ω i) => f i (supp_coeff_eq_lem_16 n))
    {S : A → Finset (MvPolynomial (Σ j, d j) R')} {t : A → ∀ i, (ι → Ω i) → ∀ j, d j → Ω i}
    (h : WittSubspaceNs1200 S) (ht : ∀ j k, WittSubspaceNs282 e fun a i x => t a i x j k) :
    WittSubspaceNs1102 e fun a i x => PolynomialRingsNs1530 (f i) (S a) (t a i x) := by
  have h0 := witt_subspace_eq_zero_of_mvpoly_poly_lem_18 hf h fun y : Σ j, d j =>
    (WittSubspaceNs282.polynomialRingsDef_42 (Sum.inr y.1)).mul ((ht y.1 y.2).tensor_liouville_eq_of_matrix_lem Sum.inl)
  exact WittSubspaceNs1102.all (P := fun a i x (c : J → Ω i) =>
    ∀ m ∈ S a, eval₂ (f i) (fun y => c y.1 * t a i x y.1 y.2) m = 0) h0

end

theorem witt_subspace_eq_lem_2088 : WittSubspaceNs282 e fun (n : ℕ) i (_ : ι → Ω i) => e i (supp_coeff_eq_lem_16 n) := .IsAbelianHeightsLePred24 ComputableInjTypeclass.comp

theorem witt_subspace_eq_lem_3574 {e : ∀ i, AlgebraicNumbers →+* Ω i} :
    WittSubspaceNs282 e fun (n : ℕ) i (_ : ι → Ω i) => ((e i).comp (algebraMap R AlgebraicNumbers)) (supp_coeff_eq_lem_16 n) :=
  WittSubspaceNs282.IsAbelianHeightsLePred24 (c := fun n => algebraMap R AlgebraicNumbers (supp_coeff_eq_lem_16 n)) ComputableInjTypeclass.comp

theorem witt_subspace_eq_of_computable_lem_8 {σ : Type} {t : σ → A → ∀ i, (ι → Ω i) → Ω i} (ht : ∀ k, WittSubspaceNs282 e (t k)) (l : List σ)
    {n : A → ℕ} (hn : Computable n) :
    WittSubspaceNs282 e fun a i x => (l.map fun k => t k a i x).getD (n a) 0 := by
  induction l generalizing n with
  | nil => exact WittSubspaceNs282.mvpoly_poly_eq_lem_20.core_arithmetic_eq_lem_216 fun _ _ _ => by simp
  | cons k l ih =>
    refine (WittSubspaceNs282.computable_eq_lem_50 (LinearRecurrenceNatNs8.computable_eq_lem_590 hn (.const 0)) (ht k) (ih (LinearRecurrenceNatNs8.core_arithmetic_prop_lem_12 hn (.const 1)))).core_arithmetic_eq_lem_216 fun a i x => ?_
    cases n a <;> simp

theorem mvpoly_poly_surj_eq_lem_2 : Function.Surjective (matrix_linear_eq_of_mvpoly_poly_lem_274 R σ) := fun p => by
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨n, rfl⟩ := ComputableInjTypeclass.surj a
    exact ⟨[([], n)], by simp [matrix_linear_eq_of_mvpoly_poly_lem_274]⟩
  | add p q h k =>
    obtain ⟨m, rfl⟩ := h
    obtain ⟨m', rfl⟩ := k
    exact ⟨m ++ m', by simp [matrix_linear_eq_of_mvpoly_poly_lem_274]⟩
  | mul_X p k h =>
    obtain ⟨m, rfl⟩ := h
    refine ⟨m.map fun t => ((Fintype.equivFin σ k).1 :: t.1, t.2), ?_⟩
    rw [matrix_linear_eq_of_mvpoly_poly_lem_274, matrix_linear_eq_of_mvpoly_poly_lem_274, ← List.sum_map_mul_right, List.map_map]
    refine congrArg _ (List.map_congr_left fun s _ => ?_)
    simp only [Function.comp_apply, List.map_cons, List.prod_cons, witt_subspace_eq_lem_1426]
    ring

theorem surj_eq_lem_40 : Function.Surjective (mvpoly_poly_coeff_le_lem_12 R σ) := fun S => by
  obtain ⟨L, hL⟩ := (mvpoly_poly_surj_eq_lem_2 (R := R) (σ := σ)).list_map S.toList
  exact ⟨L, by ext; simp [mvpoly_poly_coeff_le_lem_12, hL]⟩

theorem tot_deg_le_lem_94 (m : CoreArithmeticNs3006) : (matrix_linear_eq_of_mvpoly_poly_lem_274 R σ m).totalDegree ≤ (m.map fun t => t.1.length).sum := by
  have := (algebraMap R AlgebraicNumbers).domain_nontrivial
  have h : ∀ l : List ℕ, (l.map (combinatoricsGraphDef_34 R σ)).prod.totalDegree ≤ l.length := fun l => by
    induction l with
    | nil => simp
    | cons n l ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
      refine (totalDegree_mul _ _).trans (add_le_add ?_ ih)
      unfold combinatoricsGraphDef_34
      split_ifs <;> simp
  induction m with
  | nil => simp [matrix_linear_eq_of_mvpoly_poly_lem_274]
  | cons s m ih =>
    rw [matrix_linear_eq_of_mvpoly_poly_lem_274, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    refine (totalDegree_add _ _).trans (max_le (le_add_right ((totalDegree_mul _ _).trans ?_))
      (le_add_left ih))
    rw [totalDegree_C, zero_add]
    exact h _

theorem WittSubspaceNs1200.polynomial_rings_eq_lem_6 : WittSubspaceNs1200 (mvpoly_poly_coeff_le_lem_12 R σ) := ⟨_, Computable.id, fun _ => rfl⟩

theorem WittSubspaceNs1200.const (S : Finset (MvPolynomial σ R)) : WittSubspaceNs1200 fun _ : A => S :=
  let ⟨L, h⟩ := surj_eq_lem_40 S
  ⟨_, Computable.const L, fun _ => h.symm⟩

theorem WittSubspaceNs1200.comp (h : WittSubspaceNs1200 S) {g : B → A} (hg : Computable g) : WittSubspaceNs1200 fun b => S (g b) :=
  let ⟨_, hL, k⟩ := h
  ⟨_, hL.comp hg, fun _ => k _⟩

theorem WittSubspaceNs282.matrix_linear_eq_of_mvpoly_poly_lem_274 {m : A → CoreArithmeticNs3006} (hm : Computable m) (ht : ∀ k, WittSubspaceNs282 e (t k)) :
    WittSubspaceNs282 e fun a i x => eval₂ (e i) (fun k => t k a i x) (LinearRecurrenceNs142.matrix_linear_eq_of_mvpoly_poly_lem_274 R σ (m a)) :=
  witt_subspace_eq_of_computable_lem_10 witt_subspace_eq_lem_2088 hm ht

theorem WittSubspaceNs282.mvpoly_poly_eq_of_computable_lem {m : A → CoreArithmeticNs3006} (hm : Computable m) (ht : ∀ k, WittSubspaceNs282 e (t k)) (j : σ) :
    WittSubspaceNs282 e fun a i x => eval₂ (e i) (fun k => t k a i x) (MvPolynomial.pderiv j (LinearRecurrenceNs142.matrix_linear_eq_of_mvpoly_poly_lem_274 R σ (m a))) := by
  classical
  refine (WittSubspaceNs282.linear_recurrence_eq_of_computable_lem_2 (F := fun y : A × List ℕ × ℕ => fun i x => e i (supp_coeff_eq_lem_16 y.2.2) *
      (y.2.1.count (Fintype.equivFin σ j).1 : ℕ) *
      ∏ k, t k y.1 i x ^ (y.2.1.count (Fintype.equivFin σ k).1 - Finsupp.single j 1 k))
    (((witt_subspace_eq_lem_2088.comp (LinearRecurrenceNatNs8.snd .snd)).mul (.polynomial_rings_eq_of_mvpoly_poly_lem_4 (computable_eq_lem_418 (LinearRecurrenceNatNs8.computable_eq_lem_10 .snd) _))).mul
      (.prod_eq_lem_138 fun k => ((ht k).comp .fst).pow
      (LinearRecurrenceNatNs8.core_arithmetic_prop_lem_12 (computable_eq_lem_418 (LinearRecurrenceNatNs8.computable_eq_lem_10 .snd) _) (.const _)))) hm).core_arithmetic_eq_lem_216 fun a i x => ?_
  rw [witt_subspace_eq_lem_2360, map_list_sum, ← coe_eval₂Hom, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun s _ => ?_)
  simp [pderiv_monomial, eval₂_monomial, Finsupp.prod_fintype, witt_subspace_eq_lem_3440]

theorem WittSubspaceNs282.witt_subspace_eq_of_mvpoly_poly_lem {σ : Type} (p : MvPolynomial σ R) {t : σ → A → ∀ i, (ι → Ω i) → Ω i}
    (ht : ∀ k, WittSubspaceNs282 e (t k)) : WittSubspaceNs282 e fun a i x => eval₂ (e i) (fun k => t k a i x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact (WittSubspaceNs282.IsAbelianHeightsLePred24 (c := fun _ => c) (.const _)).core_arithmetic_eq_lem_216 fun _ _ _ => by simp
  | add p q h k => exact (h.add k).core_arithmetic_eq_lem_216 fun _ _ _ => by simp
  | mul_X p n h => exact (h.mul (ht n)).core_arithmetic_eq_lem_216 fun _ _ _ => by simp

theorem WittSubspaceNs282.witt_subspace_eq_of_computable_lem_6 {e : ∀ i, AlgebraicNumbers →+* Ω i} {m : A → CoreArithmeticNs3006} (hm : Computable m) (ht : ∀ k, WittSubspaceNs282 e (t k)) :
    WittSubspaceNs282 e fun a i x => eval₂ ((e i).comp (algebraMap R AlgebraicNumbers)) (fun k => t k a i x) (LinearRecurrenceNs142.matrix_linear_eq_of_mvpoly_poly_lem_274 R σ (m a)) :=
  witt_subspace_eq_of_computable_lem_10 witt_subspace_eq_lem_3574 hm ht

theorem WittSubspaceNs1102.witt_subspace_eq_zero_lem (h : WittSubspaceNs1200 S) (ht : ∀ k, WittSubspaceNs282 e (t k)) :
    WittSubspaceNs1102 e fun a i x => ∀ m ∈ S a, eval₂ (e i) (fun k => t k a i x) m = 0 :=
  witt_subspace_eq_zero_of_mvpoly_poly_lem_18 witt_subspace_eq_lem_2088 h ht

section
variable {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)]
  {S : A → Finset (MvPolynomial (Σ j, d j) R)} {t : A → ∀ i, (ι → Ω i) → ∀ j, d j → Ω i}

theorem WittSubspaceNs1102.witt_subspace_eq_lem_2366 (h : WittSubspaceNs1200 S) (ht : ∀ j k, WittSubspaceNs282 e fun a i x => t a i x j k) :
    WittSubspaceNs1102 e fun a i x => PolynomialRingsNs1530 (e i) (S a) (t a i x) :=
  witt_subspace_eq_of_mvpoly_poly_lem_108 witt_subspace_eq_lem_2088 h ht

theorem WittSubspaceNs1102.witt_subspace_eq_lem_734 {e : ∀ i, AlgebraicNumbers →+* Ω i} (h : WittSubspaceNs1200 S) (ht : ∀ j k, WittSubspaceNs282 e fun a i x => t a i x j k) :
    WittSubspaceNs1102 e fun a i x => PolynomialRingsNs1530 ((e i).comp (algebraMap R AlgebraicNumbers)) (S a) (t a i x) :=
  witt_subspace_eq_of_mvpoly_poly_lem_108 witt_subspace_eq_lem_3574 h ht

end

theorem weighted_homog_eq_of_computable_lem {M : Type} [Fintype M] (w : σ → M → ℕ) : ComputablePred fun x : CoreArithmeticNs3006 × List ℕ =>
    IsWeightedHomogeneous w (matrix_linear_eq_of_mvpoly_poly_lem_274 R σ x.1) fun j => x.2.getD (Fintype.equivFin M j) 0 := by
  have h1 : Computable fun y : (CoreArithmeticNs3006 × List ℕ) × List ℕ × ℕ => (y.1.1.map fun s =>
      if ∀ k, s.1.count (Fintype.equivFin σ k).1 = y.2.1.count (Fintype.equivFin σ k).1 then
        algebraMap R AlgebraicNumbers (supp_coeff_eq_lem_16 s.2) else 0).sum :=
    LinearRecurrenceNatNs8.matrix_det_card_mem_lem_4 (LinearRecurrenceNatNs8.map (LinearRecurrenceNatNs8.computable_eq_lem_10 .fst) (LinearRecurrenceNatNs8.computable_eq_lem_50 (LinearRecurrenceNatNs8.computable_eq_lem_264 fun k => LinearRecurrenceNatNs8.computable_eq_lem_590 (computable_eq_lem_418 (LinearRecurrenceNatNs8.computable_eq_lem_10 .snd) _)
      (computable_eq_lem_418 (LinearRecurrenceNatNs8.computable_eq_lem_10 (LinearRecurrenceNatNs8.snd .fst)) _)) (ComputableInjTypeclass.comp.comp (LinearRecurrenceNatNs8.snd .snd)) (.const 0)))
  refine (LinearRecurrenceNatNs8.computable_mem_lem_4 (r := fun (x : CoreArithmeticNs3006 × List ℕ) (y : List ℕ × ℕ) => ¬ (x.1.map fun s =>
      if ∀ k, s.1.count (Fintype.equivFin σ k).1 = y.1.count (Fintype.equivFin σ k).1 then
        algebraMap R AlgebraicNumbers (supp_coeff_eq_lem_16 s.2) else 0).sum = 0 →
      ∀ j, ∑ k, y.1.count (Fintype.equivFin σ k).1 * w k j = x.2.getD (Fintype.equivFin M j) 0)
    (LinearRecurrenceNatNs8.computable_iff_lem_10 (LinearRecurrenceNatNs8.computable_eq_lem_590 h1 (.const 0)).not (LinearRecurrenceNatNs8.computable_eq_lem_264 fun j => LinearRecurrenceNatNs8.computable_eq_lem_590
    (computable_abs_sum_eq_lem fun k => LinearRecurrenceNatNs8.mul (computable_eq_lem_418 (LinearRecurrenceNatNs8.computable_eq_lem_10 .snd) (Fintype.equivFin σ k).1) (.const (w k j)))
    (LinearRecurrenceNatNs8.computable_eq_lem_20 (LinearRecurrenceNatNs8.snd .fst) (.const (Fintype.equivFin M j).1) (.const 0)))) .fst).of_eq
    fun ⟨m, v⟩ => ?_
  classical
  have c : ∀ d, (matrix_linear_eq_of_mvpoly_poly_lem_274 R σ m).coeff d =
      (m.map fun s => if wittSubspaceDef_64 σ s.1 = d then (supp_coeff_eq_lem_16 s.2 : R) else 0).sum := fun d => by
    rw [witt_subspace_eq_lem_2360, ← lcoeff_apply (R := R), map_list_sum, List.map_map]
    exact congrArg _ (List.map_congr_left fun s _ => coeff_monomial _ _ _)
  have c' : ∀ l : List ℕ, (m.map fun s =>
      if ∀ k, s.1.count (Fintype.equivFin σ k).1 = l.count (Fintype.equivFin σ k).1 then
        algebraMap R AlgebraicNumbers (supp_coeff_eq_lem_16 s.2) else 0).sum = 0 ↔ (matrix_linear_eq_of_mvpoly_poly_lem_274 R σ m).coeff (wittSubspaceDef_64 σ l) = 0 := fun l => by
    rw [← map_eq_zero_iff _ (ComputableInjTypeclass.inj (R := R)), c, map_list_sum, List.map_map]
    refine Eq.congr_left (congrArg _ (List.map_congr_left fun s _ => ?_))
    simp only [Function.comp_apply, Finsupp.ext_iff, witt_subspace_eq_lem_3440]
    split_ifs <;> simp
  have wt : ∀ l : List ℕ, (∀ j, ∑ k, l.count (Fintype.equivFin σ k).1 * w k j =
      v.getD (Fintype.equivFin M j) 0) ↔
      Finsupp.weight w (wittSubspaceDef_64 σ l) = fun j => v.getD (Fintype.equivFin M j) 0 := fun l => by
    simp [_root_.funext_iff, Finsupp.weight_apply, Finsupp.sum_fintype, witt_subspace_eq_lem_3440]
  simp only [c', wt]
  refine ⟨fun h d hd => ?_, fun h s _ k => h k⟩
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ m, wittSubspaceDef_64 σ s.1 = d := by
    by_contra k
    refine hd ((c d).trans (List.sum_eq_zero fun x hx => ?_))
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    exact if_neg fun e => k ⟨s, hs, e⟩
  exact h s hs hd

end LinearRecurrenceNs142
