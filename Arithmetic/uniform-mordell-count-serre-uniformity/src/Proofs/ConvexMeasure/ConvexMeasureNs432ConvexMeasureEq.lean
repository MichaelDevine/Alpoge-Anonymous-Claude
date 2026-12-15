module

public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs432
open MatrixLinearNs370 (val_iff_lem_8 artinGaloisDef_50)

theorem convex_measure_eq_lem_6372 {π : Type} [Fintype π] [DecidableEq π] (q : π → ℕ) [∀ p, NeZero (q p)] (hq : ∀ p, 2 ≤ q p)
    (idx : π ↪ ℕ) : MatrixLinearNs1134 fun ω p => artinGaloisDef_50 (q p) (idx p) ω := by
  have h₁ : ∀ p, MatrixLinearNs1134 (artinGaloisDef_50 (q p) (idx p)) := fun p =>
    (MatrixLinearNs370.convex_measure_iff_lem_316.1 (MatrixLinearNs370.convex_measure_eq_lem_5760 (hq p) (σ := Unit) ⟨fun _ => idx p, fun _ _ _ => rfl⟩)).1 ()
  refine MatrixLinearNs370.convex_measure_iff_lem_316.2 ⟨h₁, fun p => (h₁ p).1, fun c => ?_⟩
  have hinj : Function.Injective fun p => val_iff_lem_8 (q p) (idx p) := fun p p' h => idx.injective (congrArg Prod.snd h)
  have hind : iIndepFun (fun (n : CombinatoricsGraphNs16) (ω : towerBound) => ω n) CoreArithmeticInjNs2 :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have h := (hind.precomp hinj).measure_inter_preimage_eq_mul Finset.univ
    (sets := fun p => {a | ((a : ℕ) : ZMod (q p)) = c p}) fun _ _ => MeasurableSet.of_discrete
  simp only [card_abs_prod_le_lem, measureReal_def, ← ENNReal.toReal_prod]
  refine congrArg ENNReal.toReal (Eq.trans (congrArg CoreArithmeticInjNs2 ?_) h)
  ext ω
  simp [artinGaloisDef_50]

theorem convex_measure_eq_of_zmod_lem_424 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {E : towerBound → ∀ α, ZMod (q α)} (h : MatrixLinearNs1134 E) :
    CoreArithmeticInjNs2.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun α => IsConvexMeasureLePred120 (q α) := by
  have := fun α => exp_le_lem_536 (u := q α) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (q α)))
  have l : Loc fun ω α => ((E ω α).val : ℤ) := h.1.comp fun x α => ((x α).val : ℤ)
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.pi_singleton,
    ENNReal.toReal_prod, ← measureReal_def, map_measureReal_apply (measurable_eq_lem_70 l) MeasurableSet.of_discrete]
  have hc : ∀ α, (Set.Ico (0 : ℤ) (q α)).ncard = q α := fun α => by
    rw [← Finset.coe_Ico, Set.ncard_coe_finset]
    simp
  simp only [← measureReal_def, ncard_mem_lem (Set.finite_Ico _ _), hc]
  by_cases core_arithmetic_prop_lem_2620 : ∀ α, c α ∈ Set.Ico (0 : ℤ) (q α)
  · have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod (q α))} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
      refine forall_congr' fun α => ⟨fun h' => by rw [← h', Int.cast_natCast, ZMod.natCast_zmod_val], fun h' => ?_⟩
      rw [h', ZMod.val_intCast, Int.emod_eq_of_lt (core_arithmetic_prop_lem_2620 α).1 (core_arithmetic_prop_lem_2620 α).2]
    rw [e]
    refine (h.2 _).trans ?_
    simp [core_arithmetic_prop_lem_2620]
  · obtain ⟨α, hα⟩ := not_forall.1 core_arithmetic_prop_lem_2620
    have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hα ?_
      rw [← Set.mem_singleton_iff.1 hω]
      exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩
    rw [e, measureReal_empty, Finset.prod_eq_zero (Finset.mem_univ α) (by simp [hα])]

variable {κ σ ι : Type} [Fintype κ] [Fintype σ] [DecidableEq ι] (core_arithmetic_eq_lem_17920 : σ → ι) (c : κ → ι) {Q : κ → ℕ}

theorem abelian_heights_exists_lem_34 (hQ : ∀ b, 2 ≤ Q b) (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b')) (idx : κ × σ ↪ ℕ) :
    ∃ F : towerBound → σ → ℤ, Loc F ∧ (CoreArithmeticInjNs2.map F = Measure.pi fun α => IsConvexMeasureLePred120 (∏ b with c b = core_arithmetic_eq_lem_17920 α, Q b : ℕ)) ∧
      ∀ b α, core_arithmetic_eq_lem_17920 α = c b → ∀ ω ω' : towerBound, ω (val_iff_lem_8 (Q b) (idx (b, α))) = ω' (val_iff_lem_8 (Q b) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b] := by
  classical
  have e : ∀ α, ∏ b with c b = core_arithmetic_eq_lem_17920 α, Q b = ∏ b : {b // c b = core_arithmetic_eq_lem_17920 α}, Q b := fun α =>
    Finset.prod_subtype _ (by simp) _
  simp only [e]
  have : ∀ b, NeZero (Q b) := fun b => ⟨by have := hQ b; omega⟩
  have : ∀ α, NeZero (∏ b : {b // c b = core_arithmetic_eq_lem_17920 α}, Q b) := fun α => ⟨Finset.prod_ne_zero_iff.2 fun b _ => NeZero.ne _⟩
  let witt_subspace_le_of_fin_place_lem_18 := fun α => ZMod.prodEquivPi (fun b : {b // c b = core_arithmetic_eq_lem_17920 α} => Q b) fun b b' h => hc (Subtype.coe_ne_coe.2 h)
  let polynomial_rings_finite_lem_24 : (Σ α, {b // c b = core_arithmetic_eq_lem_17920 α}) ↪ ℕ := ⟨fun p => idx (p.2, p.1), by
    rintro ⟨α, b, hb⟩ ⟨α', b', hb'⟩ h
    obtain ⟨rfl, rfl⟩ : b = b' ∧ α = α' := Prod.ext_iff.1 (idx.injective h)
    rfl⟩
  have hE := (convex_measure_eq_lem_6372 (fun p : Σ α, {b // c b = core_arithmetic_eq_lem_17920 α} => Q p.2) (fun p => hQ _) polynomial_rings_finite_lem_24).comp (MatrixLinearNs370.convex_measure_eq_lem_4216
    ((Equiv.piCurry fun α (b : {b // c b = core_arithmetic_eq_lem_17920 α}) => ZMod (Q b)).trans
      (Equiv.piCongrRight fun α => (witt_subspace_le_of_fin_place_lem_18 α).symm.toEquiv)))
  refine ⟨_, hE.1.comp fun x α => ((x α).val : ℤ), convex_measure_eq_of_zmod_lem_424 hE, fun b α hb ω ω' h => ?_⟩
  have h_step_hyp_60122 : ∀ x, (((ZMod.val x : ℕ) : ℤ) : ZMod (Q b)) = witt_subspace_le_of_fin_place_lem_18 α x ⟨b, hb.symm⟩ := fun x => by
    rw [Int.cast_natCast, ZMod.natCast_val]
    exact ((ZMod.prodEquivPi_apply (fun b : {b // c b = core_arithmetic_eq_lem_17920 α} => Q b) _ x ⟨b, hb.symm⟩).trans
      (ZMod.castHom_apply _)).symm
  have key : ∀ ω : towerBound, ((((witt_subspace_le_of_fin_place_lem_18 α).symm fun b => artinGaloisDef_50 (Q b) (idx (b, α)) ω).val : ℤ) : ZMod (Q b)) =
      artinGaloisDef_50 (Q b) (idx (b, α)) ω := fun ω => by
    have := congrFun ((witt_subspace_le_of_fin_place_lem_18 α).apply_symm_apply fun b => artinGaloisDef_50 (Q b) (idx (b, α)) ω) ⟨b, hb.symm⟩
    exact (h_step_hyp_60122 _).trans this
  refine (ZMod.intCast_eq_intCast_iff _ _ _).1 ((key ω).trans (Eq.trans ?_ (key ω').symm))
  simp only [artinGaloisDef_50, h]

theorem convex_measure_exists_lem_112 {Z : σ → towerBound → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b, 2 ≤ Q b)
    (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b')) (idx : κ × σ ↪ ℕ) :
    ∃ g : SchemesCurvesNs400, ∀ b α, core_arithmetic_eq_lem_17920 α = c b → ∀ h : SchemesCurvesNs400,
      (∀ ω, (g⁻¹ * h * g : SchemesCurvesNs400).1 ω (val_iff_lem_8 (Q b) (idx (b, α))) = ω (val_iff_lem_8 (Q b) (idx (b, α)))) →
      CoreArithmeticInjNs2.real {ω | ¬ Z α ω ≡ convex_measure_eq_lem_1760 h (Z α) ω [ZMOD Q b]} ≤
        2 * absMeasurableDef (CoreArithmeticInjNs2.map fun ω α => Z α ω % (∏ b with c b = core_arithmetic_eq_lem_17920 α, Q b : ℕ))
          (Measure.pi fun α => IsConvexMeasureLePred120 (∏ b with c b = core_arithmetic_eq_lem_17920 α, Q b : ℕ)) := by
  obtain ⟨F, lF, hF, hres⟩ := abelian_heights_exists_lem_34 core_arithmetic_eq_lem_17920 c hQ hc idx
  have h_step_hyp_60890 : Loc fun ω α => Z α ω % (∏ b with c b = core_arithmetic_eq_lem_17920 α, Q b : ℕ) :=
    (MatrixLinearNs370.Loc.coreArithmeticDef_34 l).comp fun x α => x α % (∏ b with c b = core_arithmetic_eq_lem_17920 α, Q b : ℕ)
  obtain ⟨g, hg⟩ := abs_ne_of_measurable_lem lF h_step_hyp_60890
  rw [hF, convex_measure_eq_zero_lem_282] at hg
  refine ⟨g, fun b α hb h hh => ?_⟩
  set schemes_curves_prop_lem_1272 : towerBound → Prop := fun ω => convex_measure_eq_lem_1760 g F ω ≠ fun α => Z α ω % (∏ b with c b = core_arithmetic_eq_lem_17920 α, Q b : ℕ) with h_step_hyp_23802
  have h_step_hyp_2614 : Loc schemes_curves_prop_lem_1272 := ((lF.convex_measure_eq_lem_1760 g).mvpoly_poly_eq_lem_28 h_step_hyp_60890).comp fun v => v.1 ≠ v.2
  have h_step_hyp_58940 : ∀ ω, ¬ schemes_curves_prop_lem_1272 ω → F (g.1.symm ω) α ≡ Z α ω [ZMOD Q b] := fun ω hω => by
    rw [show F (g.1.symm ω) α = _ from congrFun (not_not.1 hω) α]
    refine (Int.mod_modEq _ _).of_dvd (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ ?_))
    simp [hb]
  have hsub : {ω | ¬ Z α ω ≡ convex_measure_eq_lem_1760 h (Z α) ω [ZMOD Q b]} ⊆ {ω | schemes_curves_prop_lem_1272 ω} ∪ {ω | convex_measure_eq_lem_1760 h schemes_curves_prop_lem_1272 ω} := fun ω hω => by
    by_contra hcon
    obtain ⟨h₁, h₂⟩ := not_or.1 hcon
    refine hω ((h_step_hyp_58940 ω h₁).symm.trans ((hres b α hb _ _ ?_).trans (h_step_hyp_58940 _ h₂)))
    rw [← hh (g.1.symm (h.1.symm ω))]
    simp [Equiv.Perm.inv_def]
  have matrix_linear_mem_of_ideal_lem_42 : CoreArithmeticInjNs2.real {ω | convex_measure_eq_lem_1760 h schemes_curves_prop_lem_1272 ω} = CoreArithmeticInjNs2.real {ω | schemes_curves_prop_lem_1272 ω} := MatrixLinearNs370.convex_measure_eq_lem_3330 h h_step_hyp_2614
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [matrix_linear_mem_of_ideal_lem_42, two_mul]
  exact add_le_add hg hg

end PlacedTensorLiouville.Heights.ConvexMeasureNs432
