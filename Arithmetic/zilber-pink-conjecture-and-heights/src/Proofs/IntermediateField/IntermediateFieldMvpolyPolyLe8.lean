import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly23
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly59
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq19
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly69
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyExists

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open MvPolynomial aux_sym_1422 aux_sym_2662 AuxNs1566

namespace AuxNs3786.IntermediateFieldMvpolyNs35

noncomputable section

theorem poly_finrank_le_of_intermediate_field_lem_4 {E : IntermediateField ℚ ℂ} (K0 : IntermediateField E ℂ) [FiniteDimensional E K0]
    (z : ℂ) (P : Polynomial ℂ) (hP : P ≠ 0) (hc : ∀ j, P.coeff j ∈ K0) (hz : P.eval z = 0) :
    IsAlgebraic E z ∧ (minpoly E z).natDegree ≤ Module.finrank E K0 * P.natDegree := by
  have hl : P ∈ Polynomial.lifts (algebraMap K0 ℂ) :=
    (Polynomial.lifts_iff_coeff_lifts P).2 fun j => ⟨⟨_, hc j⟩, rfl⟩
  obtain ⟨P', rfl⟩ := (Polynomial.mem_lifts _).1 hl
  have h_step_52263 : P' ≠ 0 := fun h => hP (by rw [h, Polynomial.map_zero])
  have hz' : Polynomial.aeval z P' = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hz
  have halg : IsAlgebraic K0 z := ⟨P', h_step_52263, hz'⟩
  have hint : IsIntegral K0 z := halg.isIntegral
  have : FiniteDimensional K0 (IntermediateField.adjoin K0 {z}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have h := aux_sym_1422.C.AuxNs975.aux_sym_2988 K0 (IntermediateField.adjoin K0 {z}) z
    (IntermediateField.mem_adjoin_simple_self K0 z)
  refine ⟨h.1, h.2.trans (Nat.mul_le_mul_left _ ?_)⟩
  rw [IntermediateField.adjoin.finrank hint,
    Polynomial.natDegree_map_eq_of_injective (algebraMap K0 ℂ).injective]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K0 z hz') h_step_52263

theorem aux_lem_20466 {F E : IntermediateField ℚ ℂ} (hFE : F ≤ E) (K₀ : IntermediateField F ℂ)
    [FiniteDimensional F K₀] : ∃ K0 : IntermediateField E ℂ, FiniteDimensional E K0 ∧
      Module.finrank E K0 ≤ Module.finrank F K₀ ∧ ∀ y ∈ K₀, y ∈ K0 := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F K₀
  have hFa : IsIntegral F (α : ℂ) := (IsIntegral.of_finite F α).map K₀.val
  let ι : F →+* E := (IntermediateField.inclusion hFE).toRingHom
  have hcomp : (algebraMap E ℂ).comp ι = algebraMap F ℂ := RingHom.ext fun _ => rfl
  have aux_sym_6094 : ((minpoly F (α : ℂ)).map ι).Monic := (minpoly.monic hFa).map ι
  have aux_sym_398 : Polynomial.aeval (α : ℂ) ((minpoly F (α : ℂ)).map ι) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def]
    exact minpoly.aeval F _
  have h_step_38690 : IsIntegral E (α : ℂ) := ⟨_, aux_sym_6094, by rw [← Polynomial.aeval_def]; exact aux_sym_398⟩
  refine ⟨IntermediateField.adjoin E {(α : ℂ)}, IntermediateField.adjoin.finiteDimensional h_step_38690, ?_, ?_⟩
  · rw [IntermediateField.adjoin.finrank h_step_38690]
    calc (minpoly E (α : ℂ)).natDegree ≤ ((minpoly F (α : ℂ)).map ι).natDegree :=
          Polynomial.natDegree_le_of_dvd (minpoly.dvd E _ aux_sym_398) aux_sym_6094.ne_zero
      _ = (minpoly F (α : ℂ)).natDegree := Polynomial.natDegree_map_eq_of_injective ι.injective _
      _ ≤ Module.finrank F K₀ := by
          rw [show minpoly F (α : ℂ) = minpoly F α from
            minpoly.algebraMap_eq (algebraMap K₀ ℂ).injective α]
          haveI : Module.Free F K₀ := Module.Free.of_divisionRing F K₀
          exact minpoly.natDegree_le α
  · intro y hy
    have h1 : (⟨y, hy⟩ : K₀) ∈ IntermediateField.adjoin F {α} := by rw [hα]; exact IntermediateField.mem_top
    have h2 : y ∈ (IntermediateField.adjoin F {α}).map K₀.val :=
      (IntermediateField.mem_map _).2 ⟨⟨y, hy⟩, h1, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
    have h4 : (IntermediateField.adjoin F {(α : ℂ)}).toSubfield ≤
        (IntermediateField.adjoin E {(α : ℂ)}).toSubfield := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.2 ?_
      rintro z (⟨w, rfl⟩ | hz)
      · exact (IntermediateField.adjoin E {(α : ℂ)}).algebraMap_mem ⟨w, hFE w.2⟩
      · exact IntermediateField.subset_adjoin E _ hz
    exact h4 h2

theorem eq_of_complex_lem_373 {σ : Type} (k : IntermediateField ℚ ℂ) {F : MvPolynomial σ ℂ} (h : ∀ m, F.coeff m ∈ k) :
    ∃ F' : MvPolynomial σ k, MvPolynomial.map (algebraMap k ℂ) F' = F :=
  (mem_range_map_iff_coeffs_subset (f := algebraMap k ℂ)).2 fun _ hz =>
    (mem_coeffs_iff.1 hz).elim fun m e => ⟨⟨_, h m⟩, e.2.symm⟩

theorem aux_lem_30607 (aux_sym_5336 L : IntermediateField ℚ ℂ) {n : ℕ} (x : Fin n → ℂ) {aux_sym_3096 : Type} (g : aux_sym_3096 → Fin n)
    (hind : AlgebraicIndependent aux_sym_5336 fun s => x (g s)) (l : Fin n) (hl : ∀ s, g s ≠ l)
    (G : MvPolynomial (Fin n) ℂ) (h_step_41509 : G ≠ 0) (hk : ∀ m, G.coeff m ∈ aux_sym_5336) (hL : ∀ m, G.coeff m ∈ L)
    (aux_sym_6589 : ∀ j ∈ G.vars, j = l ∨ ∃ s, g s = j) (hxL : ∀ s, x (g s) ∈ L) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧ P.natDegree ≤ G.totalDegree ∧ (∀ j, P.coeff j ∈ L) ∧
      P.eval (x l) = aeval x G := by
  classical
  obtain ⟨f, hfX, hfC, aux_sym_706⟩ : ∃ f : Fin n → Polynomial ℂ, f l = Polynomial.X ∧
      (∀ s, f (g s) = Polynomial.C (x (g s))) ∧ ∀ j, j ≠ l → (¬ ∃ s, g s = j) → f j = 0 :=
    ⟨fun j => if j = l then Polynomial.X else if ∃ s, g s = j then Polynomial.C (x j) else 0,
      by simp, fun s => by simp [hl s], fun j h1 h2 => by simp [h1, h2]⟩
  have hf1 : ∀ j, (f j).natDegree ≤ 1 := fun j => by
    by_cases h1 : j = l
    · rw [h1, hfX]; exact Polynomial.natDegree_X_le
    by_cases h2 : ∃ s, g s = j
    · obtain ⟨s, rfl⟩ := h2; rw [hfC, Polynomial.natDegree_C]; exact zero_le_one
    · rw [aux_sym_706 j h1 h2, Polynomial.natDegree_zero]; exact zero_le_one
  have h_step_29554 : ∀ j, f j ∈ Polynomial.lifts (algebraMap L ℂ) := fun j => by
    by_cases h1 : j = l
    · rw [h1, hfX]; exact Polynomial.X_mem_lifts _
    by_cases h2 : ∃ s, g s = j
    · obtain ⟨s, rfl⟩ := h2; rw [hfC]; exact Polynomial.C_mem_lifts (algebraMap L ℂ) ⟨_, hxL s⟩
    · rw [aux_sym_706 j h1 h2]; exact zero_mem _
  have aux_sym_4200 : aeval f G = ∑ d ∈ G.support, Polynomial.C (G.coeff d) * ∏ i ∈ d.support, f i ^ d i := by
    rw [aeval_def, eval₂_eq, Polynomial.algebraMap_eq]
  refine ⟨aeval f G, ?_, ?_, ?_, ?_⟩
  ·
    have hginj : Function.Injective g := Function.Injective.of_comp (f := x) hind.injective
    let y' : Option aux_sym_3096 → Fin n := fun o => o.elim l g
    have hy' : Function.Injective y' := by
      rintro (_ | a) (_ | b) h
      · rfl
      · exact absurd h.symm (hl b)
      · exact absurd h (hl a)
      · exact congrArg some (hginj h)
    have h_step_714 : (G.vars : Set (Fin n)) ⊆ Set.range y' := fun j hj => by
      rcases aux_sym_6589 j hj with rfl | ⟨s, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some s, rfl⟩
    obtain ⟨Q, hQ⟩ := exists_rename_eq_of_vars_subset_range G y' hy' h_step_714
    have h_step_17065 : ∀ m, Q.coeff m ∈ aux_sym_5336 := fun m => by
      rw [← coeff_rename_mapDomain y' hy' Q m, hQ]; exact hk _
    obtain ⟨Q', rfl⟩ := eq_of_complex_lem_373 aux_sym_5336 h_step_17065
    let φ : MvPolynomial aux_sym_3096 aux_sym_5336 →ₐ[aux_sym_5336] ℂ := aeval fun s => x (g s)
    have hφ : Function.Injective φ := algebraicIndependent_iff_injective_aeval.1 hind
    have hhom : (aeval (f ∘ y') : MvPolynomial (Option aux_sym_3096) aux_sym_5336 →ₐ[aux_sym_5336] Polynomial ℂ) =
        (Polynomial.mapAlgHom φ).comp (optionEquivLeft aux_sym_5336 aux_sym_3096).toAlgHom := by
      apply MvPolynomial.algHom_ext
      rintro (_ | s)
      · simp [y', hfX]
      · simp [y', hfC, φ]
    have key : aeval f G = Polynomial.map (φ : MvPolynomial aux_sym_3096 aux_sym_5336 →+* ℂ) (optionEquivLeft aux_sym_5336 aux_sym_3096 Q') := by
      rw [← hQ, aeval_rename, aeval_map_algebraMap, hhom]
      rfl
    intro h0
    rw [key] at h0
    have h1 : optionEquivLeft aux_sym_5336 aux_sym_3096 Q' = 0 :=
      Polynomial.map_injective (φ : MvPolynomial aux_sym_3096 aux_sym_5336 →+* ℂ) hφ (by rw [h0, Polynomial.map_zero])
    have h2 : Q' = 0 := (optionEquivLeft aux_sym_5336 aux_sym_3096).injective (by rw [h1, map_zero])
    exact h_step_41509 (by rw [← hQ, h2, map_zero, map_zero])
  · rw [aux_sym_4200]
    refine Polynomial.natDegree_sum_le_of_forall_le (s := G.support) _ fun d hd => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_prod_le (s := d.support) (f := fun i => f i ^ d i)).trans ?_)
    refine (Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans
      ((Nat.mul_le_mul_left (d i) (hf1 i)).trans (le_of_eq (mul_one _)))).trans ?_
    exact le_totalDegree hd
  · have hmem : aeval f G ∈ Polynomial.lifts (algebraMap L ℂ) := by
      rw [aux_sym_4200]
      exact sum_mem fun d _ => mul_mem (Polynomial.C_mem_lifts (algebraMap L ℂ) ⟨_, hL d⟩)
        (prod_mem fun i _ => pow_mem (h_step_29554 i) _)
    intro j
    obtain ⟨c, hc⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 hmem j
    rw [← hc]; exact c.2
  · have h1 : ∀ Q : MvPolynomial (Fin n) ℂ,
        Polynomial.eval (x l) (aeval f Q) = aeval (fun j => (f j).eval (x l)) Q := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => simp [hp]
    rw [h1, aeval_def, aeval_def]
    apply MvPolynomial.eval₂_congr
    intro i c hi hc
    have h_step_41242 : i ∈ G.vars := (mem_vars i).2 ⟨c, (mem_support_iff).2 hc, hi⟩
    rcases aux_sym_6589 i h_step_41242 with rfl | ⟨s, rfl⟩
    · rw [hfX, Polynomial.eval_X]
    · rw [hfC, Polynomial.eval_C]

theorem aux_lem_33197 (h_step_30272 : AuxNs1566.AuxNs4084) : intermediateFieldMvpolyIdealDef_3 := by
  intro A B n e D K q hA hU hFG he hq h_step_48966
  classical
  obtain ⟨r, t, K₀, ht, hfin, hrank, hK⟩ := hFG
  have aux_sym_4237 : ∀ y : ℂ, y ∈ K → y ∈ K₀ := fun y hy => by
    rw [← hK] at hy; exact (IntermediateField.mem_restrictScalars ℚ).1 hy
  have hG : ∀ S : Finset (Fin n), ∃ G : MvPolynomial (Fin n) ℂ, S.card = aux_sym_2662.mvpolyIdealComplexDef_34 q + 1 →
      G ∈ q ∧ G ≠ 0 ∧ G.totalDegree ≤ e ∧ G.vars ⊆ S ∧ ∀ m, G.coeff m ∈ (K : Set ℂ) := fun S => by
    by_cases hS : S.card = aux_sym_2662.mvpolyIdealComplexDef_34 q + 1
    · obtain ⟨G, h1, h2, h3, h4, h5⟩ := h_step_48966 S hS
      exact ⟨G, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨0, fun h => absurd h hS⟩
  choose aux_sym_7260 hGf using hG
  obtain ⟨aux_sym_7356, hgs⟩ : q.FG := IsNoetherian.noetherian q
  let aux_sym_8737 : Finset ℂ := (aux_sym_7356.biUnion fun g => g.coeffs) ∪
    ((Finset.univ : Finset (Finset (Fin n))).biUnion fun S => (aux_sym_7260 S).coeffs) ∪ Finset.univ.image t
  let aux_sym_4990 : Set ℂ := (algebraicClosure ℚ ℂ : Set ℂ) ∪ (aux_sym_8737 : Set ℂ)
  let aux_sym_5336 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ aux_sym_4990
  have h_step_52683 : aux_sym_4990.Countable :=
    ((Algebraic.countable ℚ ℂ).mono fun z hz => (mem_algebraicClosure_iff).1 hz).union aux_sym_8737.countable_toSet
  have aux_sym_6640 : Countable aux_sym_5336 := by
    have e : (aux_sym_5336 : Set ℂ) = (Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪ aux_sym_4990) : Set ℂ) := by
      show ((aux_sym_5336.toSubfield : Subfield ℂ) : Set ℂ) = _
      rw [IntermediateField.adjoin_toSubfield]
    have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap ℚ ℂ) ∪ aux_sym_4990)
    have h2 : Cardinal.mk ↥(Set.range (algebraMap ℚ ℂ) ∪ aux_sym_4990) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.2 ((Set.countable_range _).union h_step_52683)
    have h3 : ((aux_sym_5336 : Set ℂ)).Countable := by
      rw [e]
      exact Cardinal.le_aleph0_iff_set_countable.1 (h1.trans (max_le h2 le_rfl))
    exact h3.to_subtype
  have h_step_55572 : ∀ z ∈ aux_sym_4990, z ∈ aux_sym_5336 := fun z hz => IntermediateField.subset_adjoin ℚ aux_sym_4990 hz
  have h_step_47369 : ∀ z ∈ aux_sym_8737, z ∈ aux_sym_5336 := fun z hz => h_step_55572 z (Or.inr (Finset.mem_coe.2 hz))
  have hk : ∀ g ∈ aux_sym_7356, g ∈ Set.range (MvPolynomial.map (algebraMap aux_sym_5336 ℂ)) := by
    intro g hg
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    exact ⟨⟨c, h_step_47369 c (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨g, hg, hc⟩)))⟩, rfl⟩
  have h_step_36882 : ∀ S m, (aux_sym_7260 S).coeff m ∈ aux_sym_5336 := fun S m => by
    by_cases h0 : (aux_sym_7260 S).coeff m = 0
    · rw [h0]; exact zero_mem _
    · exact h_step_47369 _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨S, Finset.mem_univ _, coeff_mem_coeffs m h0⟩)))
  have aux_sym_3163 : ∀ i, t i ∈ aux_sym_5336 := fun i =>
    h_step_47369 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem t (Finset.mem_univ i)))
  have h_step_17065 : ∀ z, complexDef_637 z → z ∈ aux_sym_5336 := fun z hz => h_step_55572 z (Or.inl (aux_sym_2662.Z.aux_sym_8946.complex_mem_lem_61 hz))
  obtain ⟨x, hx, ⟨aux_sym_3096, hSC, y, hcard, hind⟩, hrel⟩ := aux_sym_2662.Z.IntermediateFieldMvpolyNs10.aux_lem_593
    aux_sym_2662.Z.IntermediateFieldMvpolyNs15.aux_lem_29882 aux_sym_2662.Z.IntermediateFieldMvpolyNs15.aux_lem_16461 aux_sym_5336 aux_sym_6640 q hq aux_sym_7356 hgs hk
  have h_step_14541 : Function.Injective y := Function.Injective.of_comp (f := x) hind.injective
  haveI : Fintype aux_sym_3096 := Fintype.ofFinite aux_sym_3096
  let aux_sym_5370 : aux_sym_3096 ≃ Fin (Fintype.card aux_sym_3096) := Fintype.equivFin aux_sym_3096
  let u : Fin (Fintype.card aux_sym_3096) → ℂ := fun j => x (y (aux_sym_5370.symm j))
  let t2 : Fin (Fintype.card aux_sym_3096 + r) → ℂ := fun j => Sum.elim u t (finSumFinEquiv.symm j)
  have hu : AlgebraicIndependent aux_sym_5336 u := hind.comp aux_sym_5370.symm aux_sym_5370.symm.injective
  have aux_sym_4050 : AlgebraicIndependent ℚ t2 :=
    (ht.sumElim_of_tower (S := aux_sym_5336) (fun z ⟨i, hi⟩ => ⟨⟨t i, aux_sym_3163 i⟩, hi⟩) hu).comp _
      finSumFinEquiv.symm.injective
  let E : IntermediateField ℚ ℂ := aux_sym_1422.C.aux_sym_3604 t2
  have h_step_26774 : ∀ j, t2 j ∈ E := fun j => IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have hxE : ∀ s, x (y s) ∈ E := fun s => by
    have := h_step_26774 (finSumFinEquiv (Sum.inl (aux_sym_5370 s)))
    simpa [t2, u] using this
  have h_step_1203 : ∀ i, t i ∈ E := fun i => by
    have := h_step_26774 (finSumFinEquiv (Sum.inr i))
    simpa [t2] using this
  have hFE : aux_sym_1422.C.aux_sym_3604 t ≤ E :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact h_step_1203 i)
  obtain ⟨K0, h_step_56124, h_step_15978, h_step_5581⟩ := aux_lem_20466 hFE K₀
  have h_step_50004 : ∀ z ∈ E, z ∈ K0 := fun z hz => K0.algebraMap_mem ⟨z, hz⟩
  have h_step_13599 : ∀ a ∈ K0, ∀ j, (Polynomial.X - Polynomial.C a).coeff j ∈ K0 := by
    intro a ha j
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    refine sub_mem ?_ ?_ <;> split_ifs <;> first | exact one_mem K0 | exact zero_mem K0 | exact ha
  have halg : ∀ l, IsAlgebraic E (x l) ∧ (minpoly E (x l)).natDegree ≤ D * e := by
    intro l
    by_cases hl : ∃ s, y s = l
    · obtain ⟨s, rfl⟩ := hl
      obtain ⟨h1, h2⟩ := poly_finrank_le_of_intermediate_field_lem_4 K0 (x (y s)) (Polynomial.X - Polynomial.C (x (y s)))
        (Polynomial.X_sub_C_ne_zero _) (h_step_13599 _ (h_step_50004 _ (hxE s))) (by simp)
      refine ⟨h1, h2.trans ?_⟩
      rw [Polynomial.natDegree_X_sub_C, mul_one]
      exact h_step_15978.trans (hrank.trans (Nat.le_mul_of_pos_right D he))
    · push_neg at hl
      have h_step_34078 : l ∉ Finset.univ.image y := by simpa using hl
      have hS : (insert l (Finset.univ.image y)).card = aux_sym_2662.mvpolyIdealComplexDef_34 q + 1 := by
        rw [Finset.card_insert_of_notMem h_step_34078, Finset.card_image_of_injective _ h_step_14541,
          Finset.card_univ, ← hcard, Nat.card_eq_fintype_card]
      obtain ⟨h_step_17067, h_step_41509, h_step_43943, h_step_22868, hGK⟩ := hGf _ hS
      obtain ⟨P, hP0, h_step_28935, hPc, hPe⟩ := aux_lem_30607 aux_sym_5336 (K0.restrictScalars ℚ) x y hind l hl _ h_step_41509
        (h_step_36882 _) (fun m => (IntermediateField.mem_restrictScalars ℚ).2 (h_step_5581 _ (aux_sym_4237 _ (hGK m))))
        (fun j hj => by
          rcases Finset.mem_insert.1 (h_step_22868 hj) with h | h
          · exact Or.inl h
          · obtain ⟨s, -, hs⟩ := Finset.mem_image.1 h
            exact Or.inr ⟨s, hs⟩)
        (fun s => (IntermediateField.mem_restrictScalars ℚ).2 (h_step_50004 _ (hxE s)))
      have hz : P.eval (x l) = 0 := hPe.trans (hx _ h_step_17067)
      obtain ⟨h1, h2⟩ := poly_finrank_le_of_intermediate_field_lem_4 K0 (x l) P hP0
        (fun j => (IntermediateField.mem_restrictScalars ℚ).1 (hPc j)) hz
      exact ⟨h1, h2.trans (Nat.mul_le_mul (h_step_15978.trans hrank) (h_step_28935.trans h_step_43943))⟩
  have hL := h_step_30272 (A : ℝ) B (by exact_mod_cast hA) hU (Fintype.card aux_sym_3096 + r) t2 aux_sym_4050 (D * e)
  have key : (((2 * A * D * e) ^ aux_sym_10288 B : ℕ) : ℝ) = (2 * (A : ℝ) * ((D * e : ℕ) : ℝ)) ^ aux_sym_10288 B := by
    push_cast; ring
  refine ⟨fun i c hc aux_sym_3246 => ?_, fun i k N ⟨z, hz, h_step_45960⟩ h_step_26987 => ?_⟩
  · have hxi : x i = c := aux_sym_3246 x hx
    have h := (hL.2 (x i) (halg i).1 (halg i).2 (by rw [hxi]; exact hc)).1
    rw [hxi, ← key] at h
    exact h
  · have hM : complexDef_349 N (x i) (x k) := h_step_26987 x hx
    have hnc : ¬ complexDef_637 (x i) := by
      intro aux_sym_7610
      have hmem := h_step_17065 _ aux_sym_7610
      have h0 : aeval x (X i - C (⟨x i, hmem⟩ : aux_sym_5336) : MvPolynomial (Fin n) aux_sym_5336) = 0 := by simp
      have h1 := hz _ (hrel _ h0)
      have h2 : z i = x i := by simpa [sub_eq_zero] using h1
      exact h_step_45960 (h2 ▸ aux_sym_7610)
    have h := hL.1 (x i) (x k) N (halg i).1 (halg k).1 (halg i).2 (halg k).2 hnc hM
    rw [← key] at h
    exact_mod_cast h

end

end AuxNs3786.IntermediateFieldMvpolyNs35

namespace AuxNs3786

theorem aux_lem_6695 : AuxNs1566.AuxNs4084 → intermediateFieldMvpolyIdealDef_3 := AuxNs3786.IntermediateFieldMvpolyNs35.aux_lem_33197

end AuxNs3786
