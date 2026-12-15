module

public import Proofs.ConvexMeasure.ConvexMeasureNs432ConvexMeasureEq

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs676
open MatrixLinearNs370 (val_iff_lem_8 artinGaloisDef_50)
open ConvexMeasureNs432

variable {κ σ : Type} [Fintype κ] [Fintype σ] {Q : κ → σ → ℕ}

theorem abelian_heights_exists_lem_34 (hQ : ∀ b α, 2 ≤ Q b α) (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α))
    (idx : κ × σ ↪ ℕ) :
    ∃ F : towerBound → σ → ℤ, Loc F ∧ (CoreArithmeticInjNs2.map F = Measure.pi fun α => IsConvexMeasureLePred120 (∏ b, Q b α : ℕ)) ∧
      ∀ b α, ∀ ω ω' : towerBound, ω (val_iff_lem_8 (Q b α) (idx (b, α))) = ω' (val_iff_lem_8 (Q b α) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b α] := by
  classical
  have : ∀ b α, NeZero (Q b α) := fun b α => ⟨by have := hQ b α; omega⟩
  have : ∀ α, NeZero (∏ b, Q b α) := fun α => ⟨Finset.prod_ne_zero_iff.2 fun b _ => NeZero.ne _⟩
  let witt_subspace_le_of_fin_place_lem_18 := fun α => ZMod.prodEquivPi (fun b => Q b α) (hc α)
  let polynomial_rings_finite_lem_24 : (Σ _ : σ, κ) ↪ ℕ := ⟨fun p => idx (p.2, p.1), by
    rintro ⟨α, b⟩ ⟨α', b'⟩ h
    obtain ⟨rfl, rfl⟩ : b = b' ∧ α = α' := Prod.ext_iff.1 (idx.injective h)
    rfl⟩
  have hE := (convex_measure_eq_lem_6372 (fun p : Σ _ : σ, κ => Q p.2 p.1) (fun p => hQ _ _) polynomial_rings_finite_lem_24).comp (MatrixLinearNs370.convex_measure_eq_lem_4216
    ((Equiv.piCurry fun α (b : κ) => ZMod (Q b α)).trans (Equiv.piCongrRight fun α => (witt_subspace_le_of_fin_place_lem_18 α).symm.toEquiv)))
  refine ⟨_, hE.1.comp fun x α => ((x α).val : ℤ), convex_measure_eq_of_zmod_lem_424 hE, fun b α ω ω' h => ?_⟩
  have h_step_hyp_60122 : ∀ x, (((ZMod.val x : ℕ) : ℤ) : ZMod (Q b α)) = witt_subspace_le_of_fin_place_lem_18 α x b := fun x => by
    rw [Int.cast_natCast, ZMod.natCast_val]
    exact ((ZMod.prodEquivPi_apply (fun b => Q b α) _ x b).trans (ZMod.castHom_apply _)).symm
  have key : ∀ ω : towerBound, ((((witt_subspace_le_of_fin_place_lem_18 α).symm fun b => artinGaloisDef_50 (Q b α) (idx (b, α)) ω).val : ℤ) : ZMod (Q b α)) =
      artinGaloisDef_50 (Q b α) (idx (b, α)) ω := fun ω => by
    have := congrFun ((witt_subspace_le_of_fin_place_lem_18 α).apply_symm_apply fun b => artinGaloisDef_50 (Q b α) (idx (b, α)) ω) b
    exact (h_step_hyp_60122 _).trans this
  refine (ZMod.intCast_eq_intCast_iff _ _ _).1 ((key ω).trans (Eq.trans ?_ (key ω').symm))
  simp only [artinGaloisDef_50, h]

theorem convex_measure_exists_lem_112 {Z : σ → towerBound → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b α, 2 ≤ Q b α)
    (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α)) (idx : κ × σ ↪ ℕ) :
    ∃ g : SchemesCurvesNs400, ∀ b α, ∀ h : SchemesCurvesNs400,
      (∀ ω, (g⁻¹ * h * g : SchemesCurvesNs400).1 ω (val_iff_lem_8 (Q b α) (idx (b, α))) = ω (val_iff_lem_8 (Q b α) (idx (b, α)))) →
      CoreArithmeticInjNs2.real {ω | ¬ Z α ω ≡ convex_measure_eq_lem_1760 h (Z α) ω [ZMOD Q b α]} ≤
        2 * absMeasurableDef (CoreArithmeticInjNs2.map fun ω α => Z α ω % (∏ b, Q b α : ℕ)) (Measure.pi fun α => IsConvexMeasureLePred120 (∏ b, Q b α : ℕ)) := by
  obtain ⟨F, lF, hF, hres⟩ := abelian_heights_exists_lem_34 hQ hc idx
  have h_step_hyp_60890 : Loc fun ω α => Z α ω % (∏ b, Q b α : ℕ) := (MatrixLinearNs370.Loc.coreArithmeticDef_34 l).comp fun x α => x α % (∏ b, Q b α : ℕ)
  obtain ⟨g, hg⟩ := abs_ne_of_measurable_lem lF h_step_hyp_60890
  rw [hF, convex_measure_eq_zero_lem_282] at hg
  refine ⟨g, fun b α h hh => ?_⟩
  set schemes_curves_prop_lem_1272 : towerBound → Prop := fun ω => convex_measure_eq_lem_1760 g F ω ≠ fun α => Z α ω % (∏ b, Q b α : ℕ) with h_step_hyp_23802
  have h_step_hyp_2614 : Loc schemes_curves_prop_lem_1272 := ((lF.convex_measure_eq_lem_1760 g).mvpoly_poly_eq_lem_28 h_step_hyp_60890).comp fun v => v.1 ≠ v.2
  have h_step_hyp_58940 : ∀ ω, ¬ schemes_curves_prop_lem_1272 ω → F (g.1.symm ω) α ≡ Z α ω [ZMOD Q b α] := fun ω hω => by
    rw [show F (g.1.symm ω) α = _ from congrFun (not_not.1 hω) α]
    exact (Int.mod_modEq _ _).of_dvd
      (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem (fun b => Q b α) (Finset.mem_univ b)))
  have hsub : {ω | ¬ Z α ω ≡ convex_measure_eq_lem_1760 h (Z α) ω [ZMOD Q b α]} ⊆ {ω | schemes_curves_prop_lem_1272 ω} ∪ {ω | convex_measure_eq_lem_1760 h schemes_curves_prop_lem_1272 ω} := fun ω hω => by
    by_contra hcon
    obtain ⟨h₁, h₂⟩ := not_or.1 hcon
    refine hω ((h_step_hyp_58940 ω h₁).symm.trans ((hres b α _ _ ?_).trans (h_step_hyp_58940 _ h₂)))
    rw [← hh (g.1.symm (h.1.symm ω))]
    simp [Equiv.Perm.inv_def]
  have matrix_linear_mem_of_ideal_lem_42 : CoreArithmeticInjNs2.real {ω | convex_measure_eq_lem_1760 h schemes_curves_prop_lem_1272 ω} = CoreArithmeticInjNs2.real {ω | schemes_curves_prop_lem_1272 ω} := MatrixLinearNs370.convex_measure_eq_lem_3330 h h_step_hyp_2614
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [matrix_linear_mem_of_ideal_lem_42, two_mul]
  exact add_le_add hg hg

theorem convex_measure_mem_of_coprime_prod_lem_2 {R : ConvexMeasureNs2052} {Z : σ → convexMeasureDef_416} (l : ∀ α i, Loc (Z α i)) (Q : κ → σ → ℕ → ℕ)
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b α, 2 ≤ Q b α i) ∧
      ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i))
    (hu : R.IsConvexMeasureEqPred190 Z fun α i => ∏ b, Q b α i) :
    ∃ H : κ → Set ProjectiveVarieties, ConvexMeasureNs2052.ConvexMeasureNs1580 H ∧ ∀ b, ∀ g ∈ H b, ∀ α, R.IsAbsEqPred2 (Q b α) (Z α) (g • Z α) := by
  classical
  obtain ⟨idx⟩ := nonempty_embedding_nat (κ × σ)
  let I : κ → ℕ → Finset CombinatoricsGraphNs16 := fun b i => Finset.univ.image fun α => val_iff_lem_8 (Q b α i) (idx (b, α))
  choose! g hg using fun i (hi : (∀ b α, 2 ≤ Q b α i) ∧
      ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i)) =>
    convex_measure_exists_lem_112 (Q := fun b α => Q b α i) (fun α => l α i) hi.1 hi.2 idx
  refine ⟨_, ⟨g, I, fun i b b' hb => ?_, fun _ => rfl⟩, fun b h hh α => ?_⟩
  · refine Finset.disjoint_left.2 fun m hm hm' => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨α', -, e⟩ := Finset.mem_image.1 hm'
    exact hb (congrArg Prod.fst (idx.injective (congrArg Prod.snd e))).symm
  · refine (ConvexMeasureNs2052.ConvexMeasureNs178.sum_mem_lem_8 hu 2).mono' (Eventually.of_forall fun _ => measureReal_nonneg)
      (hQ.mono fun i hi => ?_)
    exact hg i hi b α (h i) fun ω => hh i ω _ (Finset.mem_image_of_mem _ (Finset.mem_univ α))

end PlacedTensorLiouville.Heights.ConvexMeasureNs676
