import Proofs.MvPolynomial.MvpolyRingHomAlgHom4
import Proofs.MvPolynomial.MvpolyRingHomAlgHom2
import Proofs.Galois.GaloisPolyAlgHomEq

namespace aux_sym_9224

open aux_sym_9224.K MvPolynomial

theorem aux_lem_7490 (M : AuxStruct297) [NumberField M] : ∃ α, M = gen α := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ M
  refine ⟨α, ?_⟩
  exact (IntermediateField.lift_top ℚ M).symm.trans
    ((congrArg IntermediateField.lift hα.symm).trans (IntermediateField.lift_adjoin_simple ℚ M α))

variable [Primcodable aux_sym_4014] [aux_sym_7783.ComputableClass] {R : Type} [CommRing R] [Algebra R aux_sym_4014] [aux_sym_8072 R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

variable {K : Type} [Field K] [IsAlgClosed K] {ε : aux_sym_4014 →+* K}

theorem AuxNs399.aux_sym_2835 {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)]
    {Z : (∀ j, d j → K) → Prop} (h : AuxNs399 ε fun x : (Σ j, d j) → K => Z fun j k => x ⟨j, k⟩)
    (k : ∃ S : Finset (MvPolynomial (Σ j, d j) R), ∀ P, (∀ j, P j ≠ 0) →
      (aux_sym_7044 (ε.comp (algebraMap R aux_sym_4014)) S P ↔ Z P)) :
    AuxNs3287 (mvpoly_finset_aux R _) fun S => ∀ P, (∀ j, P j ≠ 0) → (aux_sym_7044 (ε.comp (algebraMap R aux_sym_4014)) S P ↔ Z P) := by
  refine .aux_sym_152 (ComputablePred.to_re ((aux_sym_9950.decide (ε := ε)
    (P := fun (L : List aux_sym_8100) (x : (Σ j, d j) → K) =>
    (∀ j, (fun k => x ⟨j, k⟩) ≠ 0) → (aux_sym_7044 (ε.comp (algebraMap R aux_sym_4014)) (mvpoly_finset_aux R _ L)
      (fun j k => x ⟨j, k⟩) ↔ Z fun j k => x ⟨j, k⟩))
    (.aux_lem_508 (.aux_lem_11152 fun j => (aux_sym_9950.aux_lem_211 fun k => (⟨j, k⟩ : Σ j, d j)).aux_decl_246)
      (.iff (.aux_sym_2529 .aux_decl_6 fun j k => .aux_sym_353 _) (aux_sym_9950.comp h (.const ()))))).of_eq fun L =>
    ⟨fun h P => h fun s => P s.1 s.2, fun h x => h _⟩)) ?_
  obtain ⟨S, k⟩ := k
  obtain ⟨L, rfl⟩ := aux_surjective_lem_33 S
  exact ⟨L, k⟩

theorem AuxNs399.aux_sym_23 [Fintype κ] {P : (κ → K) → K → Prop}
    (h : AuxNs399 ε fun x : Option κ → K => P (fun k => x (some k)) (x none))
    (hf : ∀ x, {y | P x y}.Finite) : AuxNs3287 (mvpoly_finset_aux aux_sym_4014 (Option κ)) fun S => ∀ x y, P x y →
      ∃ s ∈ S, eval₂ ε (fun o : Option κ => o.elim y x) s = 0 ∧
        ∃ z, eval₂ ε (fun o : Option κ => o.elim z x) s ≠ 0 := by
  classical
  refine .aux_sym_152 ((aux_sym_9950.decide (ε := ε) (P := fun (L : List aux_sym_8100) (v : Option κ → K) =>
    P (fun k => v (some k)) (v none) → ∃ m ∈ L,
      eval₂ ε (fun o : Option κ => o.elim (v none) fun k => v (some k)) (aux_sym_5331 aux_sym_4014 _ m) = 0 ∧
      ∃ z, eval₂ ε (fun o : Option κ => o.elim z fun k => v (some k)) (aux_sym_5331 aux_sym_4014 _ m) ≠ 0)
    (.aux_lem_508 (aux_sym_9950.comp h (.const ())) (aux_sym_9950.mem_of_computable_list_lem_2 (P := fun (a : List aux_sym_8100 × aux_sym_8100) _ (v : Option κ → K) =>
      eval₂ ε (fun o : Option κ => o.elim (v none) fun k => v (some k)) (aux_sym_5331 aux_sym_4014 _ a.2) = 0 ∧
      ∃ z, eval₂ ε (fun o : Option κ => o.elim z fun k => v (some k)) (aux_sym_5331 aux_sym_4014 _ a.2) ≠ 0)
      (.aux_decl_400 (aux_sym_2464.eq (.aux_sym_5331 .snd fun o => by cases o <;> exact .aux_sym_353 _) .aux_sym_256)
        (.aux_sym_6604 (aux_sym_2464.eq (.aux_sym_5331 .snd fun o => by cases o <;> exact .aux_sym_353 _) .aux_sym_256).aux_decl_246)) .id))).of_eq
    fun L => ?_).to_re ?_
  · simp only [mvpoly_finset_aux, List.mem_toFinset, List.mem_map, exists_exists_and_eq_and]
    exact ⟨fun h x y => h fun o => o.elim y x, fun h v => h _ _⟩
  obtain ⟨Q, -, hQ, aux_sym_1855⟩ := aux_sym_9950.lift h
  obtain ⟨C, hC, k⟩ := hQ ()
  obtain ⟨T, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.2 hC
  have k' : ∀ x y, P x y ↔ ∃ c ∈ T,
      (∀ i, eval₂Hom ε (fun o : Option κ => o.elim y x) (c.g i) = 0) ∧
        eval₂Hom ε (fun o : Option κ => o.elim y x) c.f ≠ 0 := fun x y =>
    ((aux_sym_1855 () ⟨⟩ fun o => o.elim y x).trans (k K ε fun o => o.elim y x)).trans (ring_hom_iff_lem_5 _ T)
  obtain ⟨L, hL⟩ := aux_surjective_lem_33 (T.biUnion fun c => Finset.univ.image c.g)
  refine ⟨L, fun x y hy => ?_⟩
  rw [hL]
  obtain ⟨c, hc, h1, h2⟩ := (k' x y).1 hy
  by_contra hn
  push Not at hn
  have h3 : ∀ i z, eval₂ ε (fun o : Option κ => o.elim z x) (c.g i) = 0 := fun i =>
    hn _ (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) (h1 i)
  let g := (optionEquivLeft aux_sym_4014 κ c.f).map (eval₂Hom ε x)
  have h4 : ∀ z, eval₂Hom ε (fun o : Option κ => o.elim z x) c.f = g.eval z := fun z =>
    eval_of_mvpoly_ring_hom_lem_10 ε x z c.f
  have aux_sym_6713 : g ≠ 0 := fun e => h2 (by rw [h4, e, Polynomial.eval_zero])
  refine Set.infinite_univ (((hf x).union (Polynomial.finite_setOfPred_isRoot aux_sym_6713)).subset
    fun z _ => ?_)
  by_cases e : g.eval z = 0
  · exact Or.inr e
  · exact Or.inl ((k' x z).2 ⟨c, hc, fun i => h3 i z, by rwa [h4]⟩)

theorem le_of_computable_option_lem [Finite ι] {P : A → (ι → K) → K → Prop}
    (h : aux_sym_9950 (Ω := fun _ => K) (aux_sym_6738 ε) fun a _ (x : Option ι → K) => P a (fun k => x (some k)) (x none))
    {n : A → ℕ} (hn : Computable n) :
    aux_sym_9950 (Ω := fun _ => K) (aux_sym_6738 ε) fun a _ x => {y | P a x y}.encard ≤ n a := by
  refine (aux_sym_9950.card (P := fun a _ x (y : Unit → K) => P a x (y ()))
    (h.aux_sym_89 fun o => (o.elim (.inr ()) .inl : ι ⊕ Unit)) hn).congr fun a _ x =>
    iff_of_eq (congrArg (· ≤ _) ?_)
  exact Set.encard_congr ((Equiv.funUnique Unit K).subtypeEquiv fun _ => Iff.rfl)

omit [Primcodable aux_sym_4014] [aux_sym_7783.ComputableClass] in
theorem le_of_ring_hom_option_lem {Q : aux_sym_9224.K.AuxNs297 aux_sym_4014 (Option ι)} (h : AuxNs111 Q) (ε : aux_sym_4014 →+* K) : ∃ n : ℕ, ∀ x : ι → K,
    {y | Q K ε fun o => o.elim y x}.encard ≤ n ∨ {y | ¬ Q K ε fun o => o.elim y x}.encard ≤ n := by
  classical
  refine h.induction ε (T := fun X => ∃ n : ℕ, ∀ x : ι → K,
    {y | (fun o : Option ι => o.elim y x) ∈ X}.encard ≤ n ∨
      {y | (fun o : Option ι => o.elim y x) ∉ X}.encard ≤ n) (fun s => ?_)
    (fun X ⟨n, hn⟩ => ⟨n, fun x => by simpa using (hn x).symm⟩) fun X Y ⟨n, hn⟩ ⟨m, hm⟩ => ?_
  · refine ⟨(optionEquivLeft aux_sym_4014 ι s).natDegree, fun x => ?_⟩
    have e := fun y => eval_of_mvpoly_ring_hom_lem_10 ε x y s
    simp only [coe_eval₂Hom] at e
    simp only [Set.mem_ofPred_eq, e]
    by_cases z : (optionEquivLeft aux_sym_4014 ι s).map (eval₂Hom ε x) = 0
    · simp [z]
    · left
      refine (Set.encard_le_encard (t := ((optionEquivLeft aux_sym_4014 ι s).map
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

theorem aux_sym_9950.aux_lem_200 [Finite ι] {P : A → (ι → K) → K → Prop}
    (h : aux_sym_9950 (Ω := fun _ => K) (aux_sym_6738 ε) fun a _ (x : Option ι → K) => P a (fun k => x (some k)) (x none)) :
    aux_sym_9950 (Ω := fun _ => K) (aux_sym_6738 ε) fun a _ x => {y | P a x y}.Finite := by
  obtain ⟨n, n1, aux_sym_6544⟩ := aux_sym_7783.aux_lem_6996 (r := fun a (n : ℕ) =>
      ∀ x, {y | P a x y}.encard ≤ n ∨ {y | ¬ P a x y}.encard ≤ n)
    (aux_sym_9950.decide (ε := ε) (.aux_lem_284 (le_of_computable_option_lem (P := fun a : A × ℕ => P a.1) (h.comp .fst) .snd)
      (le_of_computable_option_lem (P := fun (a : A × ℕ) x y => ¬ P a.1 x y) (h.comp .fst).aux_decl_246 .snd))) fun a => by
    obtain ⟨Q, -, hQ, aux_sym_1855⟩ := aux_sym_9950.lift h
    obtain ⟨n, hn⟩ := le_of_ring_hom_option_lem (hQ a) ε
    refine ⟨n, fun x => ?_⟩
    have : ∀ y, P a x y ↔ Q a K ε fun o => o.elim y x := fun y => aux_sym_1855 a ⟨⟩ fun o => o.elim y x
    simpa only [this] using hn x
  refine (le_of_computable_option_lem h n1).congr fun a _ x => ⟨Set.finite_of_encard_le_coe, fun f => ?_⟩
  exact (aux_sym_6544 a x).resolve_right fun c => Set.infinite_univ
    ((f.union (Set.finite_of_encard_le_coe c)).subset fun y _ => em _)

theorem mem_of_list_lem_37 (l : List aux_sym_4014) : AuxNs3287 id fun b : ℕ => ∀ z ∈ l, z ∈ AuxNs1833 b := by
  obtain ⟨S, -, h⟩ := AuxNs810.computable_list_iff_lem_7
  exact .val (S l).2 fun z hz => ((h l).2 z).1 ((h l).1 z hz)

theorem AuxNs399.aux_lem_356 {P : aux_sym_4014 → Prop} (h : AuxNs399 (RingHom.id aux_sym_4014) fun x : Unit → aux_sym_4014 => P (x ()))
    (hf : {y | P y}.Finite) : AuxNs3287 id fun b : ℕ => ∀ y, P y → y ∈ AuxNs1833 b := by
  obtain ⟨S, h1, h2⟩ := AuxNs810.computable_list_iff_lem_5
  refine .aux_sym_152 ((aux_sym_9950.decide (ε := RingHom.id aux_sym_4014) (P := fun b (x : Unit → aux_sym_4014) =>
    P (x ()) → ∃ z ∈ S b, x () = z) (.aux_lem_508 (aux_sym_9950.comp h (.const ()))
      (aux_sym_9950.mem_of_computable_list_lem_2 (P := fun (a : ℕ × aux_sym_4014) _ (x : Unit → aux_sym_4014) => x () = a.2)
        (aux_sym_2464.eq (.aux_sym_353 ()) (aux_sym_2464.aux_sym_2745 (c := fun a : ℕ × aux_sym_4014 => a.2) .snd)) h1))).of_eq fun b => ?_).to_re ?_
  · simp only [exists_eq_right', h2, id]
    exact ⟨fun h y => h fun _ => y, fun h x => h _⟩
  · obtain ⟨b, hb⟩ := AuxNs3469.mem_of_list_lem_67 hf.toFinset.toList
    exact ⟨b, fun y hy => hb y (by simpa using hy)⟩

theorem intermediate_field_eq_of_list_lem (l : List aux_sym_4014) : AuxNs3287 id fun θ : aux_sym_4014 =>
    gen θ = IntermediateField.adjoin ℚ {x | x ∈ l} := by
  obtain ⟨J, h1, h2⟩ := AuxNs810.computable_list_iff_lem_2 aux_lem_26308
  have : Finite {q | q ∈ l} := l.finite_toSet
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {q | q ∈ l}) :=
    IntermediateField.finiteDimensional_adjoin fun q _ =>
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic q).isIntegral
  have : NumberField (IntermediateField.adjoin ℚ {q | q ∈ l}) := ⟨⟩
  refine .aux_sym_152 ((aux_sym_7783.aux_lem_30575 (aux_sym_7783.mem_of_computable_list_lem (r := fun (θ : aux_sym_4014) z => z ∈ gen θ)
      (aux_sym_7783.aux_lem_18339 (AuxNs810.aux_mem_lem_2240 aux_lem_26308) .id) (.const l))
    (aux_sym_7783.mem_of_computable_list_lem (r := fun (θ : aux_sym_4014) aux_sym_7479 => aux_sym_7479 = [θ]) (aux_sym_7783.aux_eq_lem_7371 (by fun_prop) (by fun_prop))
      (l := fun θ => J (l, [θ])) (by fun_prop))).of_eq fun θ => ?_).to_re
    ((aux_lem_7490 _).imp fun _ => Eq.symm)
  obtain ⟨α, hα⟩ := aux_lem_7490 (IntermediateField.adjoin ℚ {q | q ∈ l})
  have m : ∀ z ∈ l, z ∈ gen α := fun z hz => hα ▸ IntermediateField.subset_adjoin _ _ hz
  refine ⟨fun ⟨a, b⟩ => le_antisymm (IntermediateField.adjoin_simple_le_iff.2 ?_)
    (IntermediateField.adjoin_le_iff.2 a), fun e => ⟨fun z hz => ?_, fun aux_sym_7479 hy => ?_⟩⟩
  · rw [hα, AuxNs3469.aux_iff_lem_1152]
    exact fun g hg => by
      simpa using b _ ((h2 _ _ _).2 ⟨g, fun z hz => AuxNs3469.aux_iff_lem_1152.1 (m z hz) g hg, rfl⟩)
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

theorem alg_hom_coeff_mem_of_mvpoly_lem_4 {σ : Type} [Fintype σ] (S : Finset (MvPolynomial σ R)) :
    AuxNs3287 id fun l : List aux_sym_4014 => ∀ m ∈ S, ∀ d, algebraMap R aux_sym_4014 (m.coeff d) ∈ l := by
  refine .val (0 :: S.toList.flatMap fun m => m.support.toList.map fun d =>
    algebraMap R aux_sym_4014 (m.coeff d)) fun m hm d => ?_
  by_cases c : d ∈ m.support
  · exact List.mem_cons_of_mem _ (List.mem_flatMap.2
      ⟨m, Finset.mem_toList.2 hm, List.mem_map.2 ⟨d, Finset.mem_toList.2 c, rfl⟩⟩)
  · rw [notMem_support_iff.1 c, map_zero]
    exact List.mem_cons_self

theorem aux_lem_10339 [Fintype ι] {P : A → (ι → aux_sym_4014) → Prop}
    (h : aux_sym_9950 (Ω := fun _ => aux_sym_4014) (aux_sym_6738 (RingHom.id aux_sym_4014)) fun a _ x => P a x) (k : ∀ a, ∃ x, P a x) :
    ∃ x : A → ι → aux_sym_4014, (∀ j, Computable (x · j)) ∧ ∀ a, P a (x a) := by
  obtain ⟨l, l1, aux_sym_1247⟩ := aux_sym_7783.aux_lem_6996
    (r := fun a (l : List aux_sym_4014) => P a fun j => l.getD (Fintype.equivFin ι j) 0)
    (aux_sym_9950.aux_lem_592 (ε := RingHom.id aux_sym_4014) ((h.comp (g := fun a : A × List aux_sym_4014 => a.1) .fst).subst
      fun j => aux_sym_2464.aux_sym_2745 (c := fun a : A × List aux_sym_4014 => a.2.getD (Fintype.equivFin ι j) 0)
        (by simp only [Algebra.algebraMap_self, RingHom.id_apply]; fun_prop))) fun a => by
    obtain ⟨x, hx⟩ := k a
    exact ⟨List.ofFn fun i => x ((Fintype.equivFin ι).symm i), by simpa using hx⟩
  exact ⟨fun a j => (l a).getD (Fintype.equivFin ι j) 0, fun j => by fun_prop, aux_sym_1247⟩

end aux_sym_9224
