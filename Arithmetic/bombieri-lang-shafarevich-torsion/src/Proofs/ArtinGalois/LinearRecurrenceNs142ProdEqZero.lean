import Proofs.LinearRecurrence.LinearRecurrenceNs142LinearRecurrenceEq
import Proofs.WittSubspace.LinearRecurrenceNs142WittSubspace64
import Proofs.ArtinGalois.LinearRecurrenceNs24ArtinGaloisExists

namespace LinearRecurrenceNs142

open LinearRecurrenceNs142.K MvPolynomial

theorem prod_eq_zero_of_coeff_lem (M : AlgClosureLoc10) [NumberField M] : ∃ α, M = gen α := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ M
  refine ⟨α, ?_⟩
  exact (IntermediateField.lift_top ℚ M).symm.trans
    ((congrArg IntermediateField.lift hα.symm).trans (IntermediateField.lift_adjoin_simple ℚ M α))

variable [Primcodable AlgebraicNumbers] [LinearRecurrenceNatNs8.ComputableTypeclass] {R : Type} [CommRing R] [Algebra R AlgebraicNumbers] [ComputableInjTypeclass R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

variable {K : Type} [Field K] [IsAlgClosed K] {ε : AlgebraicNumbers →+* K}

theorem ArtinGaloisNs78.mvpoly_poly_exists_lem_76 {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)]
    {Z : (∀ j, d j → K) → Prop} (h : ArtinGaloisNs78 ε fun x : (Σ j, d j) → K => Z fun j k => x ⟨j, k⟩)
    (k : ∃ S : Finset (MvPolynomial (Σ j, d j) R), ∀ P, (∀ j, P j ≠ 0) →
      (PolynomialRingsNs1530 (ε.comp (algebraMap R AlgebraicNumbers)) S P ↔ Z P)) :
    PolynomialRingsNs1106 (mvpoly_poly_coeff_le_lem_12 R _) fun S => ∀ P, (∀ j, P j ≠ 0) → (PolynomialRingsNs1530 (ε.comp (algebraMap R AlgebraicNumbers)) S P ↔ Z P) := by
  refine .linear_recurrence_eq_of_computable_lem (ComputablePred.to_re ((WittSubspaceNs1102.decide (ε := ε)
    (P := fun (L : List CoreArithmeticNs3006) (x : (Σ j, d j) → K) =>
    (∀ j, (fun k => x ⟨j, k⟩) ≠ 0) → (PolynomialRingsNs1530 (ε.comp (algebraMap R AlgebraicNumbers)) (mvpoly_poly_coeff_le_lem_12 R _ L)
      (fun j k => x ⟨j, k⟩) ↔ Z fun j k => x ⟨j, k⟩))
    (.core_arithmetic_eq_lem_240 (.linear_recurrence_eq_lem_338 fun j => (WittSubspaceNs1102.matrix_linear_iff_lem_12 fun k => (⟨j, k⟩ : Σ j, d j)).core_arithmetic_eq_lem_174)
      (.iff (.witt_subspace_eq_lem_734 .polynomial_rings_eq_lem_6 fun j k => .polynomialRingsDef_42 _) (WittSubspaceNs1102.comp h (.const ()))))).of_eq fun L =>
    ⟨fun h P => h fun s => P s.1 s.2, fun h x => h _⟩)) ?_
  obtain ⟨S, k⟩ := k
  obtain ⟨L, rfl⟩ := surj_eq_lem_40 S
  exact ⟨L, k⟩

theorem ArtinGaloisNs78.core_arithmetic_prop_lem_2 [Fintype κ] {P : (κ → K) → K → Prop}
    (h : ArtinGaloisNs78 ε fun x : Option κ → K => P (fun k => x (some k)) (x none))
    (hf : ∀ x, {y | P x y}.Finite) : PolynomialRingsNs1106 (mvpoly_poly_coeff_le_lem_12 AlgebraicNumbers (Option κ)) fun S => ∀ x y, P x y →
      ∃ s ∈ S, eval₂ ε (fun o : Option κ => o.elim y x) s = 0 ∧
        ∃ z, eval₂ ε (fun o : Option κ => o.elim z x) s ≠ 0 := by
  classical
  refine .linear_recurrence_eq_of_computable_lem ((WittSubspaceNs1102.decide (ε := ε) (P := fun (L : List CoreArithmeticNs3006) (v : Option κ → K) =>
    P (fun k => v (some k)) (v none) → ∃ m ∈ L,
      eval₂ ε (fun o : Option κ => o.elim (v none) fun k => v (some k)) (matrix_linear_eq_of_mvpoly_poly_lem_274 AlgebraicNumbers _ m) = 0 ∧
      ∃ z, eval₂ ε (fun o : Option κ => o.elim z fun k => v (some k)) (matrix_linear_eq_of_mvpoly_poly_lem_274 AlgebraicNumbers _ m) ≠ 0)
    (.core_arithmetic_eq_lem_240 (WittSubspaceNs1102.comp h (.const ())) (WittSubspaceNs1102.artin_galois_exists_of_computable_lem (P := fun (a : List CoreArithmeticNs3006 × CoreArithmeticNs3006) _ (v : Option κ → K) =>
      eval₂ ε (fun o : Option κ => o.elim (v none) fun k => v (some k)) (matrix_linear_eq_of_mvpoly_poly_lem_274 AlgebraicNumbers _ a.2) = 0 ∧
      ∃ z, eval₂ ε (fun o : Option κ => o.elim z fun k => v (some k)) (matrix_linear_eq_of_mvpoly_poly_lem_274 AlgebraicNumbers _ a.2) ≠ 0)
      (.core_arithmetic_eq_lem_264 (WittSubspaceNs282.eq (.matrix_linear_eq_of_mvpoly_poly_lem_274 .snd fun o => by cases o <;> exact .polynomialRingsDef_42 _) .mvpoly_poly_eq_lem_20)
        (.linear_recurrence_exists_lem_78 (WittSubspaceNs282.eq (.matrix_linear_eq_of_mvpoly_poly_lem_274 .snd fun o => by cases o <;> exact .polynomialRingsDef_42 _) .mvpoly_poly_eq_lem_20).core_arithmetic_eq_lem_174)) .id))).of_eq
    fun L => ?_).to_re ?_
  · simp only [mvpoly_poly_coeff_le_lem_12, List.mem_toFinset, List.mem_map, exists_exists_and_eq_and]
    exact ⟨fun h x y => h fun o => o.elim y x, fun h v => h _ _⟩
  obtain ⟨Q, -, hQ, coreArithmeticDef_482⟩ := WittSubspaceNs1102.lift h
  obtain ⟨C, hC, k⟩ := hQ ()
  obtain ⟨T, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.2 hC
  have k' : ∀ x y, P x y ↔ ∃ c ∈ T,
      (∀ i, eval₂Hom ε (fun o : Option κ => o.elim y x) (c.g i) = 0) ∧
        eval₂Hom ε (fun o : Option κ => o.elim y x) c.f ≠ 0 := fun x y =>
    ((coreArithmeticDef_482 () ⟨⟩ fun o => o.elim y x).trans (k K ε fun o => o.elim y x)).trans (prime_iff_lem_30 _ T)
  obtain ⟨L, hL⟩ := surj_eq_lem_40 (T.biUnion fun c => Finset.univ.image c.g)
  refine ⟨L, fun x y hy => ?_⟩
  rw [hL]
  obtain ⟨c, hc, h1, h2⟩ := (k' x y).1 hy
  by_contra hn
  push Not at hn
  have h3 : ∀ i z, eval₂ ε (fun o : Option κ => o.elim z x) (c.g i) = 0 := fun i =>
    hn _ (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) (h1 i)
  let g := (optionEquivLeft AlgebraicNumbers κ c.f).map (eval₂Hom ε x)
  have h4 : ∀ z, eval₂Hom ε (fun o : Option κ => o.elim z x) c.f = g.eval z := fun z =>
    polynomial_rings_eq_of_mvpoly_poly_lem_1326 ε x z c.f
  have matrixLinearDef_936 : g ≠ 0 := fun e => h2 (by rw [h4, e, Polynomial.eval_zero])
  refine Set.infinite_univ (((hf x).union (Polynomial.finite_setOfPred_isRoot matrixLinearDef_936)).subset
    fun z _ => ?_)
  by_cases e : g.eval z = 0
  · exact Or.inr e
  · exact Or.inl ((k' x z).2 ⟨c, hc, fun i => h3 i z, by rwa [h4]⟩)

theorem artin_galois_prop_lem_1934 [Finite ι] {P : A → (ι → K) → K → Prop}
    (h : WittSubspaceNs1102 (Ω := fun _ => K) (ArtinGaloisNs1958 ε) fun a _ (x : Option ι → K) => P a (fun k => x (some k)) (x none))
    {n : A → ℕ} (hn : Computable n) :
    WittSubspaceNs1102 (Ω := fun _ => K) (ArtinGaloisNs1958 ε) fun a _ x => {y | P a x y}.encard ≤ n a := by
  refine (WittSubspaceNs1102.card (P := fun a _ x (y : Unit → K) => P a x (y ()))
    (h.tensor_liouville_eq_of_matrix_lem fun o => (o.elim (.inr ()) .inl : ι ⊕ Unit)) hn).congr fun a _ x =>
    iff_of_eq (congrArg (· ≤ _) ?_)
  exact Set.encard_congr ((Equiv.funUnique Unit K).subtypeEquiv fun _ => Iff.rfl)

omit [Primcodable AlgebraicNumbers] [LinearRecurrenceNatNs8.ComputableTypeclass] in
theorem ncard_abs_le_lem_22 {Q : LinearRecurrenceNs142.K.MatrixLinearNs100 AlgebraicNumbers (Option ι)} (h : PolynomialRingsNs30 Q) (ε : AlgebraicNumbers →+* K) : ∃ n : ℕ, ∀ x : ι → K,
    {y | Q K ε fun o => o.elim y x}.encard ≤ n ∨ {y | ¬ Q K ε fun o => o.elim y x}.encard ≤ n := by
  classical
  refine h.induction ε (T := fun X => ∃ n : ℕ, ∀ x : ι → K,
    {y | (fun o : Option ι => o.elim y x) ∈ X}.encard ≤ n ∨
      {y | (fun o : Option ι => o.elim y x) ∉ X}.encard ≤ n) (fun s => ?_)
    (fun X ⟨n, hn⟩ => ⟨n, fun x => by simpa using (hn x).symm⟩) fun X Y ⟨n, hn⟩ ⟨m, hm⟩ => ?_
  · refine ⟨(optionEquivLeft AlgebraicNumbers ι s).natDegree, fun x => ?_⟩
    have e := fun y => polynomial_rings_eq_of_mvpoly_poly_lem_1326 ε x y s
    simp only [coe_eval₂Hom] at e
    simp only [Set.mem_ofPred_eq, e]
    by_cases z : (optionEquivLeft AlgebraicNumbers ι s).map (eval₂Hom ε x) = 0
    · simp [z]
    · left
      refine (Set.encard_le_encard (t := ((optionEquivLeft AlgebraicNumbers ι s).map
        (eval₂Hom ε x)).roots.toFinset) fun y hy => Finset.mem_coe.2 (Multiset.mem_toFinset.2
          ((Polynomial.mem_roots z).2 hy))).trans ?_
      rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
      exact (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
  · refine ⟨n + m, fun x => ?_⟩
    rw [Nat.cast_add]
    rcases hn x with a | a
    · rcases hm x with b | b
      · exact .inl ((Set.encard_union_le _ _).trans (add_le_add a b))
      · exact .inr (le_trans (Set.encard_le_encard fun y hy c => hy (.inr c)) (b.trans le_add_self))
    · exact .inr (le_trans (Set.encard_le_encard fun y hy c => hy (.inl c)) (a.trans le_self_add))

theorem WittSubspaceNs1102.convex_measure_eq_of_measurable_lem [Finite ι] {P : A → (ι → K) → K → Prop}
    (h : WittSubspaceNs1102 (Ω := fun _ => K) (ArtinGaloisNs1958 ε) fun a _ (x : Option ι → K) => P a (fun k => x (some k)) (x none)) :
    WittSubspaceNs1102 (Ω := fun _ => K) (ArtinGaloisNs1958 ε) fun a _ x => {y | P a x y}.Finite := by
  obtain ⟨n, n1, polynomial_rings_not_lem_24⟩ := LinearRecurrenceNatNs8.core_arithmetic_exists_lem_312 (r := fun a (n : ℕ) =>
      ∀ x, {y | P a x y}.encard ≤ n ∨ {y | ¬ P a x y}.encard ≤ n)
    (WittSubspaceNs1102.decide (ε := ε) (.core_arithmetic_eq_lem_128 (artin_galois_prop_lem_1934 (P := fun a : A × ℕ => P a.1) (h.comp .fst) .snd)
      (artin_galois_prop_lem_1934 (P := fun (a : A × ℕ) x y => ¬ P a.1 x y) (h.comp .fst).core_arithmetic_eq_lem_174 .snd))) fun a => by
    obtain ⟨Q, -, hQ, coreArithmeticDef_482⟩ := WittSubspaceNs1102.lift h
    obtain ⟨n, hn⟩ := ncard_abs_le_lem_22 (hQ a) ε
    refine ⟨n, fun x => ?_⟩
    have : ∀ y, P a x y ↔ Q a K ε fun o => o.elim y x := fun y => coreArithmeticDef_482 a ⟨⟩ fun o => o.elim y x
    simpa only [this] using hn x
  refine (artin_galois_prop_lem_1934 h n1).congr fun a _ x => ⟨Set.finite_of_encard_le_coe, fun f => ?_⟩
  exact (polynomial_rings_not_lem_24 a x).resolve_right fun c => Set.infinite_univ
    ((f.union (Set.finite_of_encard_le_coe c)).subset fun y _ => em _)

theorem artin_galois_mem_lem_784 (l : List AlgebraicNumbers) : PolynomialRingsNs1106 id fun b : ℕ => ∀ z ∈ l, z ∈ CoreArithmeticNs1004 b := by
  obtain ⟨S, -, h⟩ := LinearRecurrenceNs24.computable_iff_lem_20
  exact .val (S l).2 fun z hz => ((h l).2 z).1 ((h l).1 z hz)

theorem ArtinGaloisNs78.matrix_linear_exists_lem_10 {P : AlgebraicNumbers → Prop} (h : ArtinGaloisNs78 (RingHom.id AlgebraicNumbers) fun x : Unit → AlgebraicNumbers => P (x ()))
    (hf : {y | P y}.Finite) : PolynomialRingsNs1106 id fun b : ℕ => ∀ y, P y → y ∈ CoreArithmeticNs1004 b := by
  obtain ⟨S, h1, h2⟩ := LinearRecurrenceNs24.computable_iff_lem_14
  refine .linear_recurrence_eq_of_computable_lem ((WittSubspaceNs1102.decide (ε := RingHom.id AlgebraicNumbers) (P := fun b (x : Unit → AlgebraicNumbers) =>
    P (x ()) → ∃ z ∈ S b, x () = z) (.core_arithmetic_eq_lem_240 (WittSubspaceNs1102.comp h (.const ()))
      (WittSubspaceNs1102.artin_galois_exists_of_computable_lem (P := fun (a : ℕ × AlgebraicNumbers) _ (x : Unit → AlgebraicNumbers) => x () = a.2)
        (WittSubspaceNs282.eq (.polynomialRingsDef_42 ()) (WittSubspaceNs282.IsAbelianHeightsLePred24 (c := fun a : ℕ × AlgebraicNumbers => a.2) .snd)) h1))).of_eq fun b => ?_).to_re ?_
  · simp only [exists_eq_right', h2, id]
    exact ⟨fun h y => h fun _ => y, fun h x => h _⟩
  · obtain ⟨b, hb⟩ := ArtinGaloisNs1542.abs_exists_lem_528 hf.toFinset.toList
    exact ⟨b, fun y hy => hb y (by simpa using hy)⟩

theorem abs_mem_lem_360 (l : List AlgebraicNumbers) : PolynomialRingsNs1106 id fun θ : AlgebraicNumbers =>
    gen θ = IntermediateField.adjoin ℚ {x | x ∈ l} := by
  obtain ⟨J, h1, h2⟩ := LinearRecurrenceNs24.linear_recurrence_mem_of_computable_lem artin_galois_eq_lem_8308
  have : Finite {q | q ∈ l} := l.finite_toSet
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {q | q ∈ l}) :=
    IntermediateField.finiteDimensional_adjoin fun q _ =>
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic q).isIntegral
  have : NumberField (IntermediateField.adjoin ℚ {q | q ∈ l}) := ⟨⟩
  refine .linear_recurrence_eq_of_computable_lem ((LinearRecurrenceNatNs8.computable_eq_lem_1214 (LinearRecurrenceNatNs8.computable_mem_lem_4 (r := fun (θ : AlgebraicNumbers) z => z ∈ gen θ)
      (LinearRecurrenceNatNs8.computable_eq_lem_722 (LinearRecurrenceNs24.linear_recurrence_mem_of_computable_lem_6 artin_galois_eq_lem_8308) .id) (.const l))
    (LinearRecurrenceNatNs8.computable_mem_lem_4 (r := fun (θ : AlgebraicNumbers) artinGaloisDef_1116 => artinGaloisDef_1116 = [θ]) (LinearRecurrenceNatNs8.computable_eq_lem_590 (by fun_prop) (by fun_prop))
      (l := fun θ => J (l, [θ])) (by fun_prop))).of_eq fun θ => ?_).to_re
    ((prod_eq_zero_of_coeff_lem _).imp fun _ => Eq.symm)
  obtain ⟨α, hα⟩ := prod_eq_zero_of_coeff_lem (IntermediateField.adjoin ℚ {q | q ∈ l})
  have m : ∀ z ∈ l, z ∈ gen α := fun z hz => hα ▸ IntermediateField.subset_adjoin _ _ hz
  refine ⟨fun ⟨a, b⟩ => le_antisymm (IntermediateField.adjoin_simple_le_iff.2 ?_)
    (IntermediateField.adjoin_le_iff.2 a), fun e => ⟨fun z hz => ?_, fun artinGaloisDef_1116 hy => ?_⟩⟩
  · rw [hα, ArtinGaloisNs1542.artin_galois_eq_lem_5522]
    exact fun g hg => by
      simpa using b _ ((h2 _ _ _).2 ⟨g, fun z hz => ArtinGaloisNs1542.artin_galois_eq_lem_5522.1 (m z hz) g hg, rfl⟩)
  · exact (show gen θ = _ from e) ▸ IntermediateField.subset_adjoin _ _ hz
  · obtain ⟨g, hg, rfl⟩ := (h2 _ _ _).1 hy
    have t : θ ∈ IntermediateField.adjoin ℚ {q | q ∈ l} :=
      (show gen θ = _ from e).le (IntermediateField.mem_adjoin_simple_self ℚ θ)
    have : ∀ z ∈ IntermediateField.adjoin ℚ {q | q ∈ l}, g z = z := fun z hz => by
      induction hz using IntermediateField.adjoin_induction with
      | mem x hx => exact hg x hx
      | algebraMap x => simp
      | add x y _ _ a b => rw [map_add, a, b]
      | inv x _ a => rw [map_inv₀, a]
      | mul x y _ _ a b => rw [map_mul, a, b]
    simp [this θ t]

theorem coeff_mem_of_mvpoly_poly_lem_36 {σ : Type} [Fintype σ] (S : Finset (MvPolynomial σ R)) :
    PolynomialRingsNs1106 id fun l : List AlgebraicNumbers => ∀ m ∈ S, ∀ d, algebraMap R AlgebraicNumbers (m.coeff d) ∈ l := by
  refine .val (0 :: S.toList.flatMap fun m => m.support.toList.map fun d =>
    algebraMap R AlgebraicNumbers (m.coeff d)) fun m hm d => ?_
  by_cases c : d ∈ m.support
  · exact List.mem_cons_of_mem _ (List.mem_flatMap.2
      ⟨m, Finset.mem_toList.2 hm, List.mem_map.2 ⟨d, Finset.mem_toList.2 c, rfl⟩⟩)
  · rw [notMem_support_iff.1 c, map_zero]
    exact List.mem_cons_self

theorem artin_galois_prop_lem_1022 [Fintype ι] {P : A → (ι → AlgebraicNumbers) → Prop}
    (h : WittSubspaceNs1102 (Ω := fun _ => AlgebraicNumbers) (ArtinGaloisNs1958 (RingHom.id AlgebraicNumbers)) fun a _ x => P a x) (k : ∀ a, ∃ x, P a x) :
    ∃ x : A → ι → AlgebraicNumbers, (∀ j, Computable (x · j)) ∧ ∀ a, P a (x a) := by
  obtain ⟨l, l1, sqrtNormIntegralDef⟩ := LinearRecurrenceNatNs8.core_arithmetic_exists_lem_312
    (r := fun a (l : List AlgebraicNumbers) => P a fun j => l.getD (Fintype.equivFin ι j) 0)
    (WittSubspaceNs1102.linear_recurrence_prop_lem_2 (ε := RingHom.id AlgebraicNumbers) ((h.comp (g := fun a : A × List AlgebraicNumbers => a.1) .fst).subst
      fun j => WittSubspaceNs282.IsAbelianHeightsLePred24 (c := fun a : A × List AlgebraicNumbers => a.2.getD (Fintype.equivFin ι j) 0)
        (by simp only [Algebra.algebraMap_self, RingHom.id_apply]; fun_prop))) fun a => by
    obtain ⟨x, hx⟩ := k a
    exact ⟨List.ofFn fun i => x ((Fintype.equivFin ι).symm i), by simpa using hx⟩
  exact ⟨fun a j => (l a).getD (Fintype.equivFin ι j) 0, fun j => by fun_prop, sqrtNormIntegralDef⟩

end LinearRecurrenceNs142
