import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs1714PolynomialRingsNs756
import Proofs.PolynomialRings.PolynomialRingsNs366PolyPoly2
import Proofs.PolynomialRings.PolynomialRingsNs576PolynomialRingsEq
import Proofs.ArtinGalois.CoreArithmeticNs3310ArtinGalois1528
import Proofs.ArtinGalois.CArtinGalois248

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open MvPolynomial PolynomialRingsNs360 TensorLiouvilleNs66 MatrixLinearNs610

namespace ArtinGaloisNs1714.ArtinGaloisNs1746

noncomputable section

theorem finrank_nat_deg_le_of_poly_coeff_lem {E : IntermediateField ℚ ℂ} (K0 : IntermediateField E ℂ) [FiniteDimensional E K0]
    (z : ℂ) (P : Polynomial ℂ) (hP : P ≠ 0) (hc : ∀ j, P.coeff j ∈ K0) (hz : P.eval z = 0) :
    IsAlgebraic E z ∧ (minpoly E z).natDegree ≤ Module.finrank E K0 * P.natDegree := by
  have hl : P ∈ Polynomial.lifts (algebraMap K0 ℂ) :=
    (Polynomial.lifts_iff_coeff_lifts P).2 fun j => ⟨⟨_, hc j⟩, rfl⟩
  obtain ⟨P', rfl⟩ := (Polynomial.mem_lifts _).1 hl
  have h_poly_hyp_96 : P' ≠ 0 := fun h => hP (by rw [h, Polynomial.map_zero])
  have hz' : Polynomial.aeval z P' = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hz
  have halg : IsAlgebraic K0 z := ⟨P', h_poly_hyp_96, hz'⟩
  have hint : IsIntegral K0 z := halg.isIntegral
  have : FiniteDimensional K0 (IntermediateField.adjoin K0 {z}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have h := PolynomialRingsNs360.C.AbelianHeightsNs78.convex_measure_le_lem_1108 K0 (IntermediateField.adjoin K0 {z}) z
    (IntermediateField.mem_adjoin_simple_self K0 z)
  refine ⟨h.1, h.2.trans (Nat.mul_le_mul_left _ ?_)⟩
  rw [IntermediateField.adjoin.finrank hint,
    Polynomial.natDegree_map_eq_of_injective (algebraMap K0 ℂ).injective]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K0 z hz') h_poly_hyp_96

theorem polynomial_rings_exists_lem_518 {F E : IntermediateField ℚ ℂ} (hFE : F ≤ E) (K₀ : IntermediateField F ℂ)
    [FiniteDimensional F K₀] : ∃ K0 : IntermediateField E ℂ, FiniteDimensional E K0 ∧
      Module.finrank E K0 ≤ Module.finrank F K₀ ∧ ∀ y ∈ K₀, y ∈ K0 := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F K₀
  have hFa : IsIntegral F (α : ℂ) := (IsIntegral.of_finite F α).map K₀.val
  let ι : F →+* E := (IntermediateField.inclusion hFE).toRingHom
  have hcomp : (algebraMap E ℂ).comp ι = algebraMap F ℂ := RingHom.ext fun _ => rfl
  have matrix_linear_eq_lem_7668 : ((minpoly F (α : ℂ)).map ι).Monic := (minpoly.monic hFa).map ι
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : Polynomial.aeval (α : ℂ) ((minpoly F (α : ℂ)).map ι) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def]
    exact minpoly.aeval F _
  have h_mem_hyp_2988 : IsIntegral E (α : ℂ) := ⟨_, matrix_linear_eq_lem_7668, by rw [← Polynomial.aeval_def]; exact matrix_linear_eq_of_mvpoly_poly_lem_12⟩
  refine ⟨IntermediateField.adjoin E {(α : ℂ)}, IntermediateField.adjoin.finiteDimensional h_mem_hyp_2988, ?_, ?_⟩
  · rw [IntermediateField.adjoin.finrank h_mem_hyp_2988]
    calc (minpoly E (α : ℂ)).natDegree ≤ ((minpoly F (α : ℂ)).map ι).natDegree :=
          Polynomial.natDegree_le_of_dvd (minpoly.dvd E _ matrix_linear_eq_of_mvpoly_poly_lem_12) matrix_linear_eq_lem_7668.ne_zero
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

theorem mvpoly_poly_eq_lem_922 {σ : Type} (k : IntermediateField ℚ ℂ) {F : MvPolynomial σ ℂ} (h : ∀ m, F.coeff m ∈ k) :
    ∃ F' : MvPolynomial σ k, MvPolynomial.map (algebraMap k ℂ) F' = F :=
  (mem_range_map_iff_coeffs_subset (f := algebraMap k ℂ)).2 fun _ hz =>
    (mem_coeffs_iff.1 hz).elim fun m e => ⟨⟨_, h m⟩, e.2.symm⟩

theorem witt_poly_coeff_eq_lem_2 (linear_recurrence_eq_lem_486 L : IntermediateField ℚ ℂ) {n : ℕ} (x : Fin n → ℂ) {CurveReduction : Type} (g : CurveReduction → Fin n)
    (hind : AlgebraicIndependent linear_recurrence_eq_lem_486 fun s => x (g s)) (l : Fin n) (hl : ∀ s, g s ≠ l)
    (G : MvPolynomial (Fin n) ℂ) (h_ne_zero_hyp_1506 : G ≠ 0) (hk : ∀ m, G.coeff m ∈ linear_recurrence_eq_lem_486) (hL : ∀ m, G.coeff m ∈ L)
    (core_arithmetic_eq_lem_15176 : ∀ j ∈ G.vars, j = l ∨ ∃ s, g s = j) (hxL : ∀ s, x (g s) ∈ L) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧ P.natDegree ≤ G.totalDegree ∧ (∀ j, P.coeff j ∈ L) ∧
      P.eval (x l) = aeval x G := by
  classical
  obtain ⟨f, hfX, hfC, core_arithmetic_eq_zero_lem_46⟩ : ∃ f : Fin n → Polynomial ℂ, f l = Polynomial.X ∧
      (∀ s, f (g s) = Polynomial.C (x (g s))) ∧ ∀ j, j ≠ l → (¬ ∃ s, g s = j) → f j = 0 :=
    ⟨fun j => if j = l then Polynomial.X else if ∃ s, g s = j then Polynomial.C (x j) else 0,
      by simp, fun s => by simp [hl s], fun j h1 h2 => by simp [h1, h2]⟩
  have hf1 : ∀ j, (f j).natDegree ≤ 1 := fun j => by
    by_cases h1 : j = l
    · rw [h1, hfX]; exact Polynomial.natDegree_X_le
    by_cases h2 : ∃ s, g s = j
    · obtain ⟨s, rfl⟩ := h2; rw [hfC, Polynomial.natDegree_C]; exact zero_le_one
    · rw [core_arithmetic_eq_zero_lem_46 j h1 h2, Polynomial.natDegree_zero]; exact zero_le_one
  have h_le_hyp_8228 : ∀ j, f j ∈ Polynomial.lifts (algebraMap L ℂ) := fun j => by
    by_cases h1 : j = l
    · rw [h1, hfX]; exact Polynomial.X_mem_lifts _
    by_cases h2 : ∃ s, g s = j
    · obtain ⟨s, rfl⟩ := h2; rw [hfC]; exact Polynomial.C_mem_lifts (algebraMap L ℂ) ⟨_, hxL s⟩
    · rw [core_arithmetic_eq_zero_lem_46 j h1 h2]; exact zero_mem _
  have matrix_linear_eq_lem_5150 : aeval f G = ∑ d ∈ G.support, Polynomial.C (G.coeff d) * ∏ i ∈ d.support, f i ^ d i := by
    rw [aeval_def, eval₂_eq, Polynomial.algebraMap_eq]
  refine ⟨aeval f G, ?_, ?_, ?_, ?_⟩
  ·
    have hginj : Function.Injective g := Function.Injective.of_comp (f := x) hind.injective
    let y' : Option CurveReduction → Fin n := fun o => o.elim l g
    have hy' : Function.Injective y' := by
      rintro (_ | a) (_ | b) h
      · rfl
      · exact absurd h.symm (hl b)
      · exact absurd h (hl a)
      · exact congrArg some (hginj h)
    have h_step_hyp_868 : (G.vars : Set (Fin n)) ⊆ Set.range y' := fun j hj => by
      rcases core_arithmetic_eq_lem_15176 j hj with rfl | ⟨s, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some s, rfl⟩
    obtain ⟨Q, hQ⟩ := exists_rename_eq_of_vars_subset_range G y' hy' h_step_hyp_868
    have h_coeff_mem_hyp_6 : ∀ m, Q.coeff m ∈ linear_recurrence_eq_lem_486 := fun m => by
      rw [← coeff_rename_mapDomain y' hy' Q m, hQ]; exact hk _
    obtain ⟨Q', rfl⟩ := mvpoly_poly_eq_lem_922 linear_recurrence_eq_lem_486 h_coeff_mem_hyp_6
    let φ : MvPolynomial CurveReduction linear_recurrence_eq_lem_486 →ₐ[linear_recurrence_eq_lem_486] ℂ := aeval fun s => x (g s)
    have hφ : Function.Injective φ := algebraicIndependent_iff_injective_aeval.1 hind
    have hhom : (aeval (f ∘ y') : MvPolynomial (Option CurveReduction) linear_recurrence_eq_lem_486 →ₐ[linear_recurrence_eq_lem_486] Polynomial ℂ) =
        (Polynomial.mapAlgHom φ).comp (optionEquivLeft linear_recurrence_eq_lem_486 CurveReduction).toAlgHom := by
      apply MvPolynomial.algHom_ext
      rintro (_ | s)
      · simp [y', hfX]
      · simp [y', hfC, φ]
    have key : aeval f G = Polynomial.map (φ : MvPolynomial CurveReduction linear_recurrence_eq_lem_486 →+* ℂ) (optionEquivLeft linear_recurrence_eq_lem_486 CurveReduction Q') := by
      rw [← hQ, aeval_rename, aeval_map_algebraMap, hhom]
      rfl
    intro h0
    rw [key] at h0
    have h1 : optionEquivLeft linear_recurrence_eq_lem_486 CurveReduction Q' = 0 :=
      Polynomial.map_injective (φ : MvPolynomial CurveReduction linear_recurrence_eq_lem_486 →+* ℂ) hφ (by rw [h0, Polynomial.map_zero])
    have h2 : Q' = 0 := (optionEquivLeft linear_recurrence_eq_lem_486 CurveReduction).injective (by rw [h1, map_zero])
    exact h_ne_zero_hyp_1506 (by rw [← hQ, h2, map_zero, map_zero])
  · rw [matrix_linear_eq_lem_5150]
    refine Polynomial.natDegree_sum_le_of_forall_le (s := G.support) _ fun d hd => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_prod_le (s := d.support) (f := fun i => f i ^ d i)).trans ?_)
    refine (Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans
      ((Nat.mul_le_mul_left (d i) (hf1 i)).trans (le_of_eq (mul_one _)))).trans ?_
    exact le_totalDegree hd
  · have hmem : aeval f G ∈ Polynomial.lifts (algebraMap L ℂ) := by
      rw [matrix_linear_eq_lem_5150]
      exact sum_mem fun d _ => mul_mem (Polynomial.C_mem_lifts (algebraMap L ℂ) ⟨_, hL d⟩)
        (prod_mem fun i _ => pow_mem (h_le_hyp_8228 i) _)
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
    have h_eq_hyp_7176 : i ∈ G.vars := (mem_vars i).2 ⟨c, (mem_support_iff).2 hc, hi⟩
    rcases core_arithmetic_eq_lem_15176 i h_eq_hyp_7176 with rfl | ⟨s, rfl⟩
    · rw [hfX, Polynomial.eval_X]
    · rw [hfC, Polynomial.eval_C]

theorem artin_galois_eq_lem_10498 (h_step_hyp_34352 : MatrixLinearNs610.ArtinGaloisNs1842) : IsMvpolyPolyIdealExistsPred32 := by
  intro A B n e D K q hA hU hFG he hq h_mem_hyp_3828
  classical
  obtain ⟨r, t, K₀, ht, hfin, hrank, hK⟩ := hFG
  have prop_fld_846 : ∀ y : ℂ, y ∈ K → y ∈ K₀ := fun y hy => by
    rw [← hK] at hy; exact (IntermediateField.mem_restrictScalars ℚ).1 hy
  have hG : ∀ S : Finset (Fin n), ∃ G : MvPolynomial (Fin n) ℂ, S.card = TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206 q + 1 →
      G ∈ q ∧ G ≠ 0 ∧ G.totalDegree ≤ e ∧ G.vars ⊆ S ∧ ∀ m, G.coeff m ∈ (K : Set ℂ) := fun S => by
    by_cases hS : S.card = TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206 q + 1
    · obtain ⟨G, h1, h2, h3, h4, h5⟩ := h_mem_hyp_3828 S hS
      exact ⟨G, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨0, fun h => absurd h hS⟩
  choose MatrixLinearNs1836 hGf using hG
  obtain ⟨subsetLogPrice, hgs⟩ : q.FG := IsNoetherian.noetherian q
  let LinearRecurrenceNs138 : Finset ℂ := (subsetLogPrice.biUnion fun g => g.coeffs) ∪
    ((Finset.univ : Finset (Finset (Fin n))).biUnion fun S => (MatrixLinearNs1836 S).coeffs) ∪ Finset.univ.image t
  let MatrixLinearNs1282 : Set ℂ := (algebraicClosure ℚ ℂ : Set ℂ) ∪ (LinearRecurrenceNs138 : Set ℂ)
  let linear_recurrence_eq_lem_486 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ MatrixLinearNs1282
  have h_mem_hyp_4102 : MatrixLinearNs1282.Countable :=
    ((Algebraic.countable ℚ ℂ).mono fun z hz => (mem_algebraicClosure_iff).1 hz).union LinearRecurrenceNs138.countable_toSet
  have schemes_curves_mem_lem_272 : Countable linear_recurrence_eq_lem_486 := by
    have e : (linear_recurrence_eq_lem_486 : Set ℂ) = (Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪ MatrixLinearNs1282) : Set ℂ) := by
      show ((linear_recurrence_eq_lem_486.toSubfield : Subfield ℂ) : Set ℂ) = _
      rw [IntermediateField.adjoin_toSubfield]
    have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap ℚ ℂ) ∪ MatrixLinearNs1282)
    have h2 : Cardinal.mk ↥(Set.range (algebraMap ℚ ℂ) ∪ MatrixLinearNs1282) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.2 ((Set.countable_range _).union h_mem_hyp_4102)
    have h3 : ((linear_recurrence_eq_lem_486 : Set ℂ)).Countable := by
      rw [e]
      exact Cardinal.le_aleph0_iff_set_countable.1 (h1.trans (max_le h2 le_rfl))
    exact h3.to_subtype
  have h_mem_hyp_4330 : ∀ z ∈ MatrixLinearNs1282, z ∈ linear_recurrence_eq_lem_486 := fun z hz => IntermediateField.subset_adjoin ℚ MatrixLinearNs1282 hz
  have h_step_hyp_53510 : ∀ z ∈ LinearRecurrenceNs138, z ∈ linear_recurrence_eq_lem_486 := fun z hz => h_mem_hyp_4330 z (Or.inr (Finset.mem_coe.2 hz))
  have hk : ∀ g ∈ subsetLogPrice, g ∈ Set.range (MvPolynomial.map (algebraMap linear_recurrence_eq_lem_486 ℂ)) := by
    intro g hg
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    exact ⟨⟨c, h_step_hyp_53510 c (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨g, hg, hc⟩)))⟩, rfl⟩
  have h_le_hyp_10348 : ∀ S m, (MatrixLinearNs1836 S).coeff m ∈ linear_recurrence_eq_lem_486 := fun S m => by
    by_cases h0 : (MatrixLinearNs1836 S).coeff m = 0
    · rw [h0]; exact zero_mem _
    · exact h_step_hyp_53510 _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨S, Finset.mem_univ _, coeff_mem_coeffs m h0⟩)))
  have abs_exists_of_submodule_lem_2 : ∀ i, t i ∈ linear_recurrence_eq_lem_486 := fun i =>
    h_step_hyp_53510 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem t (Finset.mem_univ i)))
  have h_coeff_mem_hyp_6 : ∀ z, IsCM z → z ∈ linear_recurrence_eq_lem_486 := fun z hz => h_mem_hyp_4330 z (Or.inl (TensorLiouvilleNs66.Z.CoreArithmeticNs3310.artin_galois_mem_lem_980 hz))
  obtain ⟨x, hx, ⟨CurveReduction, hSC, y, hcard, hind⟩, hrel⟩ := TensorLiouvilleNs66.Z.PolynomialRingsNs366.mvpoly_poly_ne_zero_lem_8
    TensorLiouvilleNs66.Z.PolynomialRingsNs576.polynomial_rings_eq_lem_6650 TensorLiouvilleNs66.Z.PolynomialRingsNs576.polynomial_rings_eq_lem_3688 linear_recurrence_eq_lem_486 schemes_curves_mem_lem_272 q hq subsetLogPrice hgs hk
  have h_inj_hyp_86 : Function.Injective y := Function.Injective.of_comp (f := x) hind.injective
  haveI : Fintype CurveReduction := Fintype.ofFinite CurveReduction
  let coreArithmeticDef_1410 : CurveReduction ≃ Fin (Fintype.card CurveReduction) := Fintype.equivFin CurveReduction
  let u : Fin (Fintype.card CurveReduction) → ℂ := fun j => x (y (coreArithmeticDef_1410.symm j))
  let t2 : Fin (Fintype.card CurveReduction + r) → ℂ := fun j => Sum.elim u t (finSumFinEquiv.symm j)
  have hu : AlgebraicIndependent linear_recurrence_eq_lem_486 u := hind.comp coreArithmeticDef_1410.symm coreArithmeticDef_1410.symm.injective
  have polynomial_rings_eq_lem_2624 : AlgebraicIndependent ℚ t2 :=
    (ht.sumElim_of_tower (S := linear_recurrence_eq_lem_486) (fun z ⟨i, hi⟩ => ⟨⟨t i, abs_exists_of_submodule_lem_2 i⟩, hi⟩) hu).comp _
      finSumFinEquiv.symm.injective
  let E : IntermediateField ℚ ℂ := PolynomialRingsNs360.C.MatrixLinearNs972 t2
  have h_step_hyp_30336 : ∀ j, t2 j ∈ E := fun j => IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have hxE : ∀ s, x (y s) ∈ E := fun s => by
    have := h_step_hyp_30336 (finSumFinEquiv (Sum.inl (coreArithmeticDef_1410 s)))
    simpa [t2, u] using this
  have h_mem_hyp_104 : ∀ i, t i ∈ E := fun i => by
    have := h_step_hyp_30336 (finSumFinEquiv (Sum.inr i))
    simpa [t2] using this
  have hFE : PolynomialRingsNs360.C.MatrixLinearNs972 t ≤ E :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact h_mem_hyp_104 i)
  obtain ⟨K0, h_step_hyp_63374, h_le_hyp_4364, h_step_hyp_6376⟩ := polynomial_rings_exists_lem_518 hFE K₀
  have h_mem_hyp_3888 : ∀ z ∈ E, z ∈ K0 := fun z hz => K0.algebraMap_mem ⟨z, hz⟩
  have h_mem_hyp_1096 : ∀ a ∈ K0, ∀ j, (Polynomial.X - Polynomial.C a).coeff j ∈ K0 := by
    intro a ha j
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    refine sub_mem ?_ ?_ <;> split_ifs <;> first | exact one_mem K0 | exact zero_mem K0 | exact ha
  have halg : ∀ l, IsAlgebraic E (x l) ∧ (minpoly E (x l)).natDegree ≤ D * e := by
    intro l
    by_cases hl : ∃ s, y s = l
    · obtain ⟨s, rfl⟩ := hl
      obtain ⟨h1, h2⟩ := finrank_nat_deg_le_of_poly_coeff_lem K0 (x (y s)) (Polynomial.X - Polynomial.C (x (y s)))
        (Polynomial.X_sub_C_ne_zero _) (h_mem_hyp_1096 _ (h_mem_hyp_3888 _ (hxE s))) (by simp)
      refine ⟨h1, h2.trans ?_⟩
      rw [Polynomial.natDegree_X_sub_C, mul_one]
      exact h_le_hyp_4364.trans (hrank.trans (Nat.le_mul_of_pos_right D he))
    · push_neg at hl
      have h_mem_hyp_2646 : l ∉ Finset.univ.image y := by simpa using hl
      have hS : (insert l (Finset.univ.image y)).card = TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206 q + 1 := by
        rw [Finset.card_insert_of_notMem h_mem_hyp_2646, Finset.card_image_of_injective _ h_inj_hyp_86,
          Finset.card_univ, ← hcard, Nat.card_eq_fintype_card]
      obtain ⟨h_card_hyp_48, h_ne_zero_hyp_1506, h_eq_hyp_7670, h_step_hyp_25874, hGK⟩ := hGf _ hS
      obtain ⟨P, hP0, h_eq_hyp_4996, hPc, hPe⟩ := witt_poly_coeff_eq_lem_2 linear_recurrence_eq_lem_486 (K0.restrictScalars ℚ) x y hind l hl _ h_ne_zero_hyp_1506
        (h_le_hyp_10348 _) (fun m => (IntermediateField.mem_restrictScalars ℚ).2 (h_step_hyp_6376 _ (prop_fld_846 _ (hGK m))))
        (fun j hj => by
          rcases Finset.mem_insert.1 (h_step_hyp_25874 hj) with h | h
          · exact Or.inl h
          · obtain ⟨s, -, hs⟩ := Finset.mem_image.1 h
            exact Or.inr ⟨s, hs⟩)
        (fun s => (IntermediateField.mem_restrictScalars ℚ).2 (h_mem_hyp_3888 _ (hxE s)))
      have hz : P.eval (x l) = 0 := hPe.trans (hx _ h_card_hyp_48)
      obtain ⟨h1, h2⟩ := finrank_nat_deg_le_of_poly_coeff_lem K0 (x l) P hP0
        (fun j => (IntermediateField.mem_restrictScalars ℚ).1 (hPc j)) hz
      exact ⟨h1, h2.trans (Nat.mul_le_mul (h_le_hyp_4364.trans hrank) (h_eq_hyp_4996.trans h_eq_hyp_7670))⟩
  have hL := h_step_hyp_34352 (A : ℝ) B (by exact_mod_cast hA) hU (Fintype.card CurveReduction + r) t2 polynomial_rings_eq_lem_2624 (D * e)
  have key : (((2 * A * D * e) ^ ackermannBound B : ℕ) : ℝ) = (2 * (A : ℝ) * ((D * e : ℕ) : ℝ)) ^ ackermannBound B := by
    push_cast; ring
  refine ⟨fun i c hc core_arithmetic_eq_lem_7230 => ?_, fun i k N ⟨z, hz, h_mem_hyp_3560⟩ h_step_hyp_30580 => ?_⟩
  · have hxi : x i = c := core_arithmetic_eq_lem_7230 x hx
    have h := (hL.2 (x i) (halg i).1 (halg i).2 (by rw [hxi]; exact hc)).1
    rw [hxi, ← key] at h
    exact h
  · have hM : IsPolynomialRingsExistsPred266 N (x i) (x k) := h_step_hyp_30580 x hx
    have hnc : ¬ IsCM (x i) := by
      intro abs_eq_lem_1044
      have hmem := h_coeff_mem_hyp_6 _ abs_eq_lem_1044
      have h0 : aeval x (X i - C (⟨x i, hmem⟩ : linear_recurrence_eq_lem_486) : MvPolynomial (Fin n) linear_recurrence_eq_lem_486) = 0 := by simp
      have h1 := hz _ (hrel _ h0)
      have h2 : z i = x i := by simpa [sub_eq_zero] using h1
      exact h_mem_hyp_3560 (h2 ▸ abs_eq_lem_1044)
    have h := hL.1 (x i) (x k) N (halg i).1 (halg k).1 (halg i).2 (halg k).2 hnc hM
    rw [← key] at h
    exact_mod_cast h

end

end ArtinGaloisNs1714.ArtinGaloisNs1746

namespace ArtinGaloisNs1714

theorem artin_galois_eq_lem_2078 : MatrixLinearNs610.ArtinGaloisNs1842 → IsMvpolyPolyIdealExistsPred32 := ArtinGaloisNs1714.ArtinGaloisNs1746.artin_galois_eq_lem_10498

end ArtinGaloisNs1714
