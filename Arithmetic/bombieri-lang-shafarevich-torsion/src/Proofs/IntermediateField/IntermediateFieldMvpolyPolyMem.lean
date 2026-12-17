import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly23
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal14
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly59
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq19
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly69
import Proofs.Matrix.MatrixDetSubmodule5
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealNe
import Proofs.IntermediateField.IntermediateFieldMvpolySubmoduleEq5
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealIff

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs3786.C

open aux_sym_1422 aux_sym_2662 AuxNs1566 MvPolynomial
open AuxNs4326 (aux_sym_7125)

noncomputable section

theorem intermediate_field_complex_mem_of_finset_lem (S : Finset ℂ) : ∃ aux_sym_5270 : IntermediateField ℚ ℂ, Countable aux_sym_5270 ∧
    (∀ z : ℂ, IsAlgebraic aux_sym_5270 z → z ∈ aux_sym_5270) ∧ ∀ c ∈ S, c ∈ aux_sym_5270 := by
  let K1 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (S : Set ℂ)
  have hK1 : Countable K1 := by
    have e : (K1 : Set ℂ) = (Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪ (S : Set ℂ)) : Set ℂ) := by
      show ((K1.toSubfield : Subfield ℂ) : Set ℂ) = _
      rw [IntermediateField.adjoin_toSubfield]
    have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap ℚ ℂ) ∪ (S : Set ℂ))
    have h2 : Cardinal.mk ↥(Set.range (algebraMap ℚ ℂ) ∪ (S : Set ℂ)) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.2 ((Set.countable_range _).union S.countable_toSet)
    have h3 : ((K1 : Set ℂ)).Countable := by
      rw [e]
      exact Cardinal.le_aleph0_iff_set_countable.1 (h1.trans (max_le h2 le_rfl))
    exact h3.to_subtype
  let E : IntermediateField K1 ℂ := algebraicClosure K1 ℂ
  refine ⟨E.restrictScalars ℚ, ?_, ?_, ?_⟩
  · have h1 : {z : ℂ | IsAlgebraic K1 z}.Countable := Algebraic.countable K1 ℂ
    have h2 : ((E.restrictScalars ℚ : IntermediateField ℚ ℂ) : Set ℂ).Countable :=
      h1.mono fun z hz => mem_algebraicClosure_iff.mp hz
    exact h2.to_subtype
  · intro z hz
    have h1 : IsAlgebraic E z := hz
    have h2 : z ∈ algebraicClosure E ℂ := mem_algebraicClosure_iff.mpr h1
    rw [algebraicClosure.algebraicClosure_eq_bot] at h2
    obtain ⟨w, hw⟩ := IntermediateField.mem_bot.mp h2
    rw [← hw]
    exact w.2
  · intro c hc
    have h1 : c ∈ K1 := IntermediateField.subset_adjoin ℚ (S : Set ℂ) hc
    show c ∈ E
    rw [mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap (R := K1) (A := ℂ) ⟨c, h1⟩

theorem le_of_complex_lem_46 {aux_sym_5270 : IntermediateField ℚ ℂ} (h : ∀ z : ℂ, IsAlgebraic aux_sym_5270 z → z ∈ aux_sym_5270) :
    algebraicClosure ℚ ℂ ≤ aux_sym_5270 := by
  intro z hz
  exact h z ((mem_algebraicClosure_iff.mp hz).tower_top _)

theorem mvpoly_ideal_le_lem_14 {n δ : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} (h : complexDef_231 Set.univ δ p) :
    ∃ bs : Finset (MvPolynomial (Fin n) ℂ), (∀ b ∈ bs, b ∈ p ∧ b.totalDegree ≤ δ) ∧
      p ≤ (Ideal.span (bs : Set (MvPolynomial (Fin n) ℂ))).radical := by
  classical
  set A : Set (MvPolynomial (Fin n) ℂ) :=
    {F | F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ (Set.univ : Set ℂ)} with hA
  have hfg : (Submodule.span (MvPolynomial (Fin n) ℂ) A).FG := IsNoetherian.noetherian _
  obtain ⟨bs, h_step_1919, h_step_26873⟩ := (Submodule.fg_span_iff_fg_span_finset_subset A).mp hfg
  refine ⟨bs, fun b hb => ⟨(h_step_1919 hb).1, (h_step_1919 hb).2.1⟩, ?_⟩
  refine le_trans (le_of_eq h) ?_
  show (Ideal.span A).radical ≤ _
  rw [Ideal.span, h_step_26873]

theorem mvpoly_alg_hom_mem_of_intermediate_field_lem {n : ℕ} {aux_sym_5270 : IntermediateField ℚ ℂ} {g : MvPolynomial (Fin n) ℂ}
    (h : ∀ c ∈ g.coeffs, c ∈ aux_sym_5270) : g ∈ Set.range (MvPolynomial.map (algebraMap aux_sym_5270 ℂ)) := by
  rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
  intro c hc
  exact ⟨⟨c, h c hc⟩, rfl⟩

theorem mvpoly_alg_hom_eq_of_intermediate_field_lem_4 {n : ℕ} {aux_sym_5270 : IntermediateField ℚ ℂ} (G : MvPolynomial (Fin n) aux_sym_5270) :
    (MvPolynomial.map (algebraMap aux_sym_5270 ℂ) G).totalDegree = G.totalDegree := by
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree,
    MvPolynomial.support_map_of_injective G (RingHom.injective (algebraMap aux_sym_5270 ℂ))]

theorem mvpoly_alg_hom_eq_of_intermediate_field_lem_3 {n : ℕ} {aux_sym_5270 : IntermediateField ℚ ℂ} (G : MvPolynomial (Fin n) aux_sym_5270) :
    (MvPolynomial.map (algebraMap aux_sym_5270 ℂ) G).vars = G.vars :=
  MvPolynomial.vars_map_of_injective (p := G) (RingHom.injective (algebraMap aux_sym_5270 ℂ))

theorem card_le_of_intermediate_field_complex_lem {n : ℕ} {aux_sym_5270 : IntermediateField ℚ ℂ} {ξ : Fin n → ℂ} {S : Finset (Fin n)}
    (h : AlgebraicIndependent aux_sym_5270 (fun i : S => ξ i)) : S.card ≤ aux_sym_7125 aux_sym_5270 ξ := by
  have h1 : ((S.card : ℕ) : ℕ∞) ≤ aux_sym_2662.aux_sym_332 aux_sym_5270 (Set.range ξ) := by
    unfold aux_sym_2662.aux_sym_332
    calc ((S.card : ℕ) : ℕ∞) = ENat.card S := by simp
      _ ≤ (Set.range (fun i : S => ξ i)).encard := h.injective.encard_range.ge
      _ ≤ (AlgebraicIndependent.matroid aux_sym_5270 ℂ).eRk (Set.range ξ) := by
        refine Matroid.le_eRk_iff.2 ⟨Set.range (fun i : S => ξ i), ?_, ?_, rfl⟩
        · rintro _ ⟨s, rfl⟩
          exact ⟨s, rfl⟩
        · rw [AlgebraicIndependent.matroid_indep_iff]
          exact h.to_subtype_range
  rw [← AuxNs4326.aux_sym_7320.aux_eq_lem_7652] at h1
  exact_mod_cast h1

theorem aux_lem_18200 {K1 K2 : Type} [Field K1] [Field K2] [Algebra K1 ℂ] [Algebra K2 ℂ] (φ : K1 →+* K2)
    (hφ : ∀ c, algebraMap K2 ℂ (φ c) = algebraMap K1 ℂ c) {z : ℂ} (h : IsAlgebraic K1 z) :
    IsAlgebraic K2 z := by
  obtain ⟨p, hp0, hpz⟩ := h
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have e : (algebraMap K2 ℂ).comp φ = algebraMap K1 ℂ := RingHom.ext hφ
  rw [e, ← Polynomial.aeval_def]
  exact hpz

theorem aux_lem_7226 {aux_sym_5270 : IntermediateField ℚ ℂ} {A B : Set ℂ} {a : ℂ}
    (ha : IsAlgebraic (IntermediateField.adjoin aux_sym_5270 A) a) (hA : ∀ b ∈ A, IsAlgebraic (IntermediateField.adjoin aux_sym_5270 B) b) :
    IsAlgebraic (IntermediateField.adjoin aux_sym_5270 B) a := by
  rw [← aux_sym_2662.S.IntermediateFieldMvpolyNs13.aux_sym_315] at ha ⊢
  have h1 : A ⊆ (AlgebraicIndependent.matroid aux_sym_5270 ℂ).closure B := fun b hb =>
    (aux_sym_2662.S.IntermediateFieldMvpolyNs13.aux_sym_315 B b).2 (hA b hb)
  exact (AlgebraicIndependent.matroid aux_sym_5270 ℂ).closure_subset_closure_of_subset_closure h1 ha

theorem of_intermediate_field_complex_lem_7 {n : ℕ} {aux_sym_5270 : IntermediateField ℚ ℂ} {x : Fin n → ℂ} (h : aux_sym_7125 aux_sym_5270 x = 0) (i : Fin n) :
    IsAlgebraic aux_sym_5270 (x i) := by
  by_contra hi
  have h1 : AlgebraicIndependent aux_sym_5270 (fun j : ({i} : Finset (Fin n)) => x j) := by
    have : Subsingleton ({i} : Finset (Fin n)) := ⟨fun a b => Subtype.ext
      ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)⟩
    exact (algebraicIndependent_singleton_iff ⟨i, Finset.mem_singleton_self i⟩).mpr
      (show Transcendental aux_sym_5270 (x i) from hi)
  have h2 := card_le_of_intermediate_field_complex_lem h1
  simp [h] at h2

theorem intermediate_field_of_complex_finset_lem {n : ℕ} {aux_sym_5270 : IntermediateField ℚ ℂ} (hQb : algebraicClosure ℚ ℂ ≤ aux_sym_5270) {x : Fin n → ℂ}
    {T1 : Finset (Fin n)} {a i : Fin n} (ha : a ∈ T1) {N : ℕ} (h : complexDef_349 N (x a) (x i)) :
    IsAlgebraic (IntermediateField.adjoin aux_sym_5270 (x '' (T1 : Set (Fin n)))) (x i) := by
  have h1 := aux_sym_2662.Z.IntermediateFieldMvpolyNs15.aux_lem_31619 N (x a) (x i) h
  have hsub : ((IntermediateField.adjoin aux_sym_4014 {x a}).toSubfield : Set ℂ) ⊆
      (IntermediateField.adjoin aux_sym_5270 (x '' (T1 : Set (Fin n)))).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield]
    apply Subfield.closure_mono
    apply Set.union_subset_union
    · rintro _ ⟨c, rfl⟩
      exact ⟨⟨c, hQb c.2⟩, rfl⟩
    · rintro _ rfl
      exact ⟨a, ha, rfl⟩
  let φ : IntermediateField.adjoin aux_sym_4014 {x a} →+* IntermediateField.adjoin aux_sym_5270 (x '' (T1 : Set (Fin n))) :=
    { toFun := fun c => ⟨c, hsub c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact aux_lem_18200 φ (fun _ => rfl) h1

theorem intermediate_field_finset_eq_of_complex_lem {n : ℕ} (aux_sym_5270 : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (T1 : Finset (Fin n))
    (h : ∀ i, IsAlgebraic (IntermediateField.adjoin aux_sym_5270 (x '' (T1 : Set (Fin n)))) (x i)) :
    ∃ I : Finset (Fin n), I ⊆ T1 ∧ AlgebraicIndependent aux_sym_5270 (fun i : I => x i) ∧
      (∀ i, IsAlgebraic (IntermediateField.adjoin aux_sym_5270 (x '' (I : Set (Fin n)))) (x i)) ∧ I.card = aux_sym_7125 aux_sym_5270 x := by
  classical
  obtain ⟨I', h_step_16184, h_step_24350, h_step_6642⟩ := AuxNs4326.aux_sym_7320.intermediate_field_finset_eq_lem_2 aux_sym_5270 ℂ T1 (fun t : T1 => x t)
  let I : Finset (Fin n) := I'.map (Function.Embedding.subtype _)
  have h_step_32675 : x '' (I : Set (Fin n)) = Set.range (fun t : I' => x t) := by
    ext z
    simp only [I, Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
    · rintro ⟨⟨t, ht⟩, rfl⟩
      exact ⟨t, ⟨t, ht, rfl⟩, rfl⟩
  have h_step_24750 : x '' (T1 : Set (Fin n)) = Set.range (fun t : T1 => x t) := by
    ext z
    simp
  refine ⟨I, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [I, Finset.mem_map, Function.Embedding.coe_subtype] at hi
    obtain ⟨t, _, rfl⟩ := hi
    exact t.2
  · have hf : ∀ i : I, ∃ t : I', (t : T1).1 = i.1 := fun i => by
      have h2 := i.2
      simp only [I, Finset.mem_map, Function.Embedding.coe_subtype] at h2
      obtain ⟨t, ht, he⟩ := h2
      exact ⟨⟨t, ht⟩, he⟩
    choose f hf using hf
    have hfinj : Function.Injective f := fun i j hij =>
      Subtype.ext ((hf i).symm.trans ((congrArg (fun t : I' => (t : T1).1) hij).trans (hf j)))
    have h3 := h_step_24350.comp f hfinj
    have e : (fun i : I => x i) = (fun t : I' => x t) ∘ f := by
      funext i
      simp only [Function.comp]
      rw [hf i]
    rw [e]
    exact h3
  · intro i
    rw [h_step_32675]
    refine aux_lem_7226 (h i) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact h_step_6642 ⟨t, ht⟩
  · have hcard : I.card = I'.card := Finset.card_map _
    rw [hcard, h_step_16184]
    apply le_antisymm
    · exact AuxNs5688.aux_sym_3064.le_of_intermediate_field_lem_12 _ _ fun t => (isAlgebraic_algebraMap (R := IntermediateField.adjoin aux_sym_5270 (Set.range x))
        (A := ℂ) ⟨x t, IntermediateField.subset_adjoin _ _ ⟨t, rfl⟩⟩)
    · exact AuxNs5688.aux_sym_3064.le_of_intermediate_field_lem_12 _ _ fun i => by rw [← h_step_24750]; exact h i

theorem finset_ne_of_complex_lem {n : ℕ} (ξ : Fin n → ℂ) (J : Finset (Fin n)) :
    ∃ S : Finset (Fin n), Disjoint S J ∧ (∀ i ∈ S, ∀ a ∈ S, i ≠ a → ∀ N, ¬ complexDef_349 N (ξ i) (ξ a)) ∧
      ∀ i, i ∉ J → i ∉ S → ∃ s ∈ S, ∃ N, complexDef_349 N (ξ s) (ξ i) := by
  classical
  let U : Finset (Finset (Fin n)) := (Finset.univ.filter (fun i => i ∉ J)).powerset.filter
    (fun S => ∀ i ∈ S, ∀ a ∈ S, i ≠ a → ∀ N, ¬ complexDef_349 N (ξ i) (ξ a))
  have h_step_23455 : (∅ : Finset (Fin n)) ∈ U := by simp [U]
  obtain ⟨S, hSU, h_step_39238⟩ := Finset.exists_max_image U Finset.card ⟨∅, h_step_23455⟩
  simp only [U, Finset.mem_filter, Finset.mem_powerset] at hSU
  obtain ⟨h_step_8908, h_step_53752⟩ := hSU
  refine ⟨S, ?_, h_step_53752, ?_⟩
  · rw [Finset.disjoint_left]
    intro i hi h_step_1603
    have := h_step_8908 hi
    simp at this
    exact this h_step_1603
  · intro i h_step_1603 hiS
    by_contra hno
    push Not at hno
    have hmem : insert i S ∈ U := by
      simp only [U, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset (by simpa using h_step_1603) h_step_8908, ?_⟩
      intro u hu v aux_sym_6589 huv N hN
      rw [Finset.mem_insert] at hu aux_sym_6589
      rcases hu with rfl | hu <;> rcases aux_sym_6589 with rfl | aux_sym_6589
      · exact huv rfl
      · exact hno v aux_sym_6589 N (aux_sym_1422.J.aux_lem_25185 N _ _ hN)
      · exact hno u hu N hN
      · exact h_step_53752 u hu v aux_sym_6589 huv N hN
    have := h_step_39238 _ hmem
    rw [Finset.card_insert_of_notMem hiS] at this
    omega

theorem mvpoly_ideal_mem_of_intermediate_field_lem {n : ℕ} (aux_sym_5270 : IntermediateField ℚ ℂ) (ξ : Fin n → ℂ) :
    ξ ∈ mvpolyIdealComplexDef_50 (Ideal.map (MvPolynomial.map (algebraMap aux_sym_5270 ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) aux_sym_5270 →ₐ[aux_sym_5270] ℂ))) := by
  have h : Ideal.map (MvPolynomial.map (algebraMap aux_sym_5270 ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) aux_sym_5270 →ₐ[aux_sym_5270] ℂ)) ≤
      RingHom.ker (aeval ξ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) := by
    rw [Ideal.map_le_iff_le_comap]
    intro F hF
    rw [Ideal.mem_comap, RingHom.mem_ker, MvPolynomial.aeval_map_algebraMap]
    exact RingHom.mem_ker.mp hF
  intro F hF
  exact RingHom.mem_ker.mp (h hF)

theorem aux_lem_22977 (hB : auxDef_6276) (aux_sym_1113 : auxDef_2668) (h_step_48549 : auxDef_5472) : auxDef_4500 := by
  intro n δ p q hδ h_step_26491 h_step_45595
  classical
  obtain ⟨hq, hpq, aux_sym_2099⟩ := h_step_45595
  obtain ⟨aux_sym_7356, hgs⟩ : q.FG := IsNoetherian.noetherian q
  obtain ⟨bs, hbs, h_step_12103⟩ := mvpoly_ideal_le_lem_14 h_step_26491
  let aux_sym_2745 : Fin n → ℂ := fun i => if h : ∃ c : ℂ, ∀ y ∈ mvpolyIdealComplexDef_50 q, y i = c then h.choose else 0
  have hcst : ∀ i, (∃ c : ℂ, ∀ y ∈ mvpolyIdealComplexDef_50 q, y i = c) → ∀ y ∈ mvpolyIdealComplexDef_50 q, y i = aux_sym_2745 i := by
    intro i h y hy
    simp only [aux_sym_2745, dif_pos h]
    exact h.choose_spec y hy
  obtain ⟨aux_sym_5270, h_step_22623, h_step_34142, h_step_11715⟩ := intermediate_field_complex_mem_of_finset_lem
    (aux_sym_7356.biUnion (fun g => g.coeffs) ∪ bs.biUnion (fun g => g.coeffs) ∪ Finset.univ.image aux_sym_2745)
  have hQb : algebraicClosure ℚ ℂ ≤ aux_sym_5270 := le_of_complex_lem_46 h_step_34142
  have h_step_52300 : ∀ g ∈ aux_sym_7356, g ∈ Set.range (MvPolynomial.map (algebraMap aux_sym_5270 ℂ)) := fun g hg =>
    mvpoly_alg_hom_mem_of_intermediate_field_lem fun c hc => h_step_11715 c (by
      simp only [Finset.mem_union, Finset.mem_biUnion]
      exact Or.inl (Or.inl ⟨g, hg, hc⟩))
  obtain ⟨x, hxq, -, hrel⟩ := aux_sym_2662.Z.IntermediateFieldMvpolyNs10.aux_lem_593 aux_sym_2662.Z.IntermediateFieldMvpolyNs15.aux_lem_29882
    aux_sym_2662.Z.IntermediateFieldMvpolyNs15.aux_lem_16461 aux_sym_5270 h_step_22623 q hq aux_sym_7356 hgs h_step_52300
  have h_step_14307 : Ideal.map (MvPolynomial.map (algebraMap aux_sym_5270 ℂ))
      (RingHom.ker (aeval x : MvPolynomial (Fin n) aux_sym_5270 →ₐ[aux_sym_5270] ℂ)) = q := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro F hF
      exact hrel F (RingHom.mem_ker.mp hF)
    · rw [← hgs, Ideal.span_le]
      intro g hg
      obtain ⟨aux_sym_6713, rfl⟩ := h_step_52300 g hg
      apply Ideal.mem_map_of_mem
      rw [RingHom.mem_ker]
      have h1 := hxq _ (hgs ▸ Ideal.subset_span hg)
      rwa [MvPolynomial.aeval_map_algebraMap] at h1
  have h_step_55130 : mvpolyIdealComplexDef_34 q = aux_sym_7125 aux_sym_5270 x := by
    have h := (hB n aux_sym_5270 h_step_34142 x).2
    rwa [h_step_14307] at h
  let J : Finset (Fin n) := Finset.univ.filter fun i => IsAlgebraic aux_sym_5270 (x i)
  have h_step_47790 : ∀ i, i ∈ J ↔ IsAlgebraic aux_sym_5270 (x i) := fun i => by simp [J]
  have aux_sym_8385 : ∀ i, i ∈ J → ∃ c : aux_sym_5270, (c : ℂ) = x i := fun i hi =>
    ⟨⟨x i, h_step_34142 _ ((h_step_47790 i).mp hi)⟩, rfl⟩
  have h_step_21458 : ∀ i ∈ J, ∀ y ∈ mvpolyIdealComplexDef_50 q, y i = x i := by
    intro i hi y hy
    obtain ⟨c, hc⟩ := aux_sym_8385 i hi
    have h1 : MvPolynomial.map (algebraMap aux_sym_5270 ℂ) (X i - C c) ∈ q := hrel _ (by simp [hc])
    have h2 := hy _ h1
    simp at h2
    rw [← hc]
    exact sub_eq_zero.mp h2
  have h_step_6023 : ∀ i, i ∉ J → ¬ ∃ c : ℂ, ∀ y ∈ mvpolyIdealComplexDef_50 q, y i = c := by
    intro i hi h
    apply hi
    rw [h_step_47790, hcst i h x hxq]
    have h2 : aux_sym_2745 i ∈ aux_sym_5270 := h_step_11715 _ (by simp)
    exact isAlgebraic_algebraMap (R := aux_sym_5270) (A := ℂ) ⟨aux_sym_2745 i, h2⟩
  have h_step_15790 : {r : ℕ | complexFinsetCardDef_8 (mvpolyIdealComplexDef_50 q) r}.Nonempty :=
    ⟨n, Finset.univ, by simp, fun i => Or.inr ⟨i, Finset.mem_univ _, 1, fun y _ => aux_sym_2662.Z.aux_sym_8946.of_complex_lem_624 _⟩⟩
  obtain ⟨T1, h_step_3915, aux_sym_9572⟩ := Nat.sInf_mem h_step_15790
  have h_step_2177 : ∀ i, i ∉ J → ∃ a ∈ T1, ∃ N, complexDef_349 N (x i) (x a) := by
    intro i hi
    rcases aux_sym_9572 i with h | ⟨a, ha, N, hN⟩
    · exact absurd h (h_step_6023 i hi)
    · exact ⟨a, ha, N, aux_sym_1422.J.aux_lem_25185 N _ _ (hN x hxq)⟩
  have h_step_22616 : ∀ i, IsAlgebraic (IntermediateField.adjoin aux_sym_5270 (x '' (T1 : Set (Fin n)))) (x i) := by
    intro i
    by_cases hi : i ∈ J
    · exact ((h_step_47790 i).mp hi).tower_top _
    · obtain ⟨a, ha, N, hN⟩ := h_step_2177 i hi
      exact intermediate_field_of_complex_finset_lem hQb ha (aux_sym_1422.J.aux_lem_25185 N _ _ hN)
  obtain ⟨I, h_step_8570, h_step_12331, h_step_23670, h_step_17777⟩ := intermediate_field_finset_eq_of_complex_lem aux_sym_5270 x T1 h_step_22616
  by_cases aux_sym_6653 : mvpolyIdealComplexDef_34 q = 0
  · have aux_sym_3246 : ∀ i, i ∈ J := fun i => (h_step_47790 i).mpr (of_intermediate_field_complex_lem_7 (h_step_55130 ▸ aux_sym_6653) i)
    refine ⟨?_, ?_⟩
    · intro S hS
      rw [aux_sym_6653] at hS
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS
      obtain ⟨c, hc⟩ := aux_sym_8385 i (aux_sym_3246 i)
      have h1 : MvPolynomial.map (algebraMap aux_sym_5270 ℂ) (X i - C c) ∈ q := hrel _ (by simp [hc])
      refine ⟨MvPolynomial.map (algebraMap aux_sym_5270 ℂ) (X i - C c), h1, ?_, ?_, ?_, fun _ => trivial⟩
      · intro h0
        have h2 := congrArg (MvPolynomial.eval (fun _ => (c : ℂ) + 1)) h0
        simp at h2
      · rw [mvpoly_alg_hom_eq_of_intermediate_field_lem_4]
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · rw [MvPolynomial.totalDegree_X]
          exact Nat.one_le_pow _ _ (by omega)
        · rw [MvPolynomial.totalDegree_C]
          exact Nat.zero_le _
      · rw [mvpoly_alg_hom_eq_of_intermediate_field_lem_3]
        intro j hj
        have h2 : j ∈ (X i : MvPolynomial (Fin n) aux_sym_5270).vars ∪ (C c : MvPolynomial (Fin n) aux_sym_5270).vars :=
          MvPolynomial.vars_sub_subset (X i) hj
        simp [MvPolynomial.vars_X, MvPolynomial.vars_C] at h2
        simpa using h2
    · rintro i k N ⟨aux_sym_2778, hy1, y2, hy2, aux_sym_8036⟩ -
      exact absurd ((h_step_21458 i (aux_sym_3246 i) aux_sym_2778 hy1).trans (h_step_21458 i (aux_sym_3246 i) y2 hy2).symm) aux_sym_8036
  have h_step_11975 : I.Nonempty := by
    rw [← Finset.card_pos, h_step_17777, ← h_step_55130]
    exact Nat.pos_of_ne_zero aux_sym_6653
  have hpos : AuxNs11 aux_sym_5270 x J T1 I :=
    { aux_sym_4293 := h_step_22623, aux_sym_5581 := hQb, mem := h_step_47790, sub := h_step_8570, ne := h_step_11975, ind := h_step_12331, alg := h_step_23670, aux_sym_6453 := h_step_2177 }
  obtain ⟨ξ, hD, h_step_21305, aux_sym_446⟩ := aux_sym_1113 n δ aux_sym_5270 aux_sym_5270 x J T1 I le_rfl hpos hδ
  obtain ⟨hQp, h_step_17269⟩ := hB n aux_sym_5270 h_step_34142 ξ
  set Q := Ideal.map (MvPolynomial.map (algebraMap aux_sym_5270 ℂ))
    (RingHom.ker (aeval ξ : MvPolynomial (Fin n) aux_sym_5270 →ₐ[aux_sym_5270] ℂ)) with h_step_49587
  have h_step_26900 : ξ ∈ mvpolyIdealComplexDef_50 Q := mvpoly_ideal_mem_of_intermediate_field_lem aux_sym_5270 ξ
  have h_step_12561 : ∀ F : MvPolynomial (Fin n) aux_sym_5270, aeval ξ F = 0 → MvPolynomial.map (algebraMap aux_sym_5270 ℂ) F ∈ Q :=
    fun F hF => Ideal.mem_map_of_mem _ (RingHom.mem_ker.mpr hF)
  have hQq : Q ≤ q := by
    rw [h_step_49587, Ideal.map_le_iff_le_comap]
    intro F hF
    exact hrel F (hD.1 F (RingHom.mem_ker.mp hF))
  have hpQ : p ≤ Q := by
    refine h_step_12103.trans ((Ideal.radical_mono ?_).trans hQp.isRadical.radical.le)
    rw [Ideal.span_le]
    intro b hb
    have h_step_2843 : b ∈ Set.range (MvPolynomial.map (algebraMap aux_sym_5270 ℂ)) := mvpoly_alg_hom_mem_of_intermediate_field_lem fun c hc => h_step_11715 c (by
      simp only [Finset.mem_union, Finset.mem_biUnion]
      exact Or.inl (Or.inr ⟨b, hb, hc⟩))
    obtain ⟨aux_sym_3389, rfl⟩ := h_step_2843
    apply h_step_12561
    refine hD.2.1 aux_sym_3389 ?_ ?_
    · rw [← mvpoly_alg_hom_eq_of_intermediate_field_lem_4]
      exact (hbs _ hb).2
    · have h1 := hxq _ (hpq (hbs _ hb).1)
      rwa [MvPolynomial.aeval_map_algebraMap] at h1
  have h_step_13282 : ∀ F : MvPolynomial (Fin n) aux_sym_4014, aeval ξ F = 0 → MvPolynomial.map (algebraMap aux_sym_4014 ℂ) F ∈ Q := by
    intro F hF
    have h1 := h_step_12561 (MvPolynomial.map (IntermediateField.inclusion hQb : _ →+* aux_sym_5270) F)
      (by rw [aux_sym_2662.Z.IntermediateFieldMvpolyNs10.intermediate_field_mvpoly_of_complex_lem hQb]; exact hF)
    rwa [aux_sym_2662.Z.IntermediateFieldMvpolyNs10.intermediate_field_mvpoly_lem] at h1
  have h_step_11621 : ∀ i ∈ J, ∀ y ∈ mvpolyIdealComplexDef_50 Q, y i = x i := by
    intro i hi y hy
    obtain ⟨c, hc⟩ := aux_sym_8385 i hi
    have h0 : aeval ξ (X i - C c : MvPolynomial (Fin n) aux_sym_5270) = 0 := by
      refine hD.2.1 _ ?_ (by simp [hc])
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree_X]
        omega
      · rw [MvPolynomial.totalDegree_C]
        omega
    have h2 := hy _ (h_step_12561 _ h0)
    simp at h2
    rw [← hc]
    exact sub_eq_zero.mp h2
  obtain ⟨S, h_step_8908, h_step_53752, h_step_39238⟩ := finset_ne_of_complex_lem ξ J
  have h_step_46369 : complexFinsetCardDef_8 (mvpolyIdealComplexDef_50 Q) S.card := by
    refine ⟨S, le_rfl, fun i => ?_⟩
    by_cases hi : i ∈ J
    · exact Or.inl ⟨x i, fun y hy => h_step_11621 i hi y hy⟩
    · by_cases hiS : i ∈ S
      · exact Or.inr ⟨i, hiS, 1, fun y _ => aux_sym_2662.Z.aux_sym_8946.of_complex_lem_624 _⟩
      · obtain ⟨s, hs, N, hN⟩ := h_step_39238 i hi hiS
        exact Or.inr ⟨s, hs, N, fun y hy => aux_sym_2662.Z.IntermediateFieldMvpolyNs10.of_mvpoly_ideal_lem_36 Q ξ h_step_13282 N s i hN y hy⟩
  have h_step_42591 := aux_sym_446 S h_step_8908 h_step_53752
  have hgd : mvpolyIdealComplexDef_5 Q ≤ mvpolyIdealComplexDef_5 q := by
    have h1 : sInf {r : ℕ | complexFinsetCardDef_8 (mvpolyIdealComplexDef_50 Q) r} ≤ S.card := Nat.sInf_le h_step_46369
    unfold mvpolyIdealComplexDef_5
    rw [h_step_17269, h_step_55130, ← h_step_17777]
    omega
  have h_step_52439 : Q = q := by
    by_contra aux_sym_8036
    have h1 := aux_sym_2099 Q hQp hpQ (lt_of_le_of_ne hQq aux_sym_8036)
    exact absurd (lt_of_lt_of_le h1 hgd) (lt_irrefl _)
  have h_step_2756 : mvpolyIdealComplexDef_34 q = aux_sym_7125 aux_sym_5270 ξ := h_step_52439 ▸ h_step_17269
  refine ⟨?_, ?_⟩
  · intro S' hS'
    rcases hD.2.2 S' with h_step_5858 | ⟨G, h_step_41509, h_step_53182, h_step_22662, h_step_7652⟩
    · have h1 := card_le_of_intermediate_field_complex_lem h_step_5858
      omega
    · refine ⟨MvPolynomial.map (algebraMap aux_sym_5270 ℂ) G, h_step_52439 ▸ h_step_12561 G h_step_7652, ?_, ?_, ?_, fun _ => trivial⟩
      · exact fun h0 => h_step_41509 (MvPolynomial.map_injective _ (RingHom.injective (algebraMap aux_sym_5270 ℂ))
          (h0.trans (map_zero _).symm))
      · rw [mvpoly_alg_hom_eq_of_intermediate_field_lem_4]
        exact h_step_53182
      · rw [mvpoly_alg_hom_eq_of_intermediate_field_lem_3]
        intro i hi
        exact h_step_22662 i hi
  · rintro i k N ⟨aux_sym_2778, hy1, y2, hy2, aux_sym_8036⟩ hN
    have h_step_1603 : i ∉ J := fun hi => aux_sym_8036 ((h_step_21458 i hi aux_sym_2778 hy1).trans (h_step_21458 i hi y2 hy2).symm)
    have h_step_12266 : ξ ∈ mvpolyIdealComplexDef_50 q := h_step_52439 ▸ h_step_26900
    exact h_step_21305 i k N h_step_1603 (hN ξ h_step_12266)

end

end AuxNs3786.C
