module

public import Proofs.ConvexMeasure.ConvexMeasureNs432ConvexMeasureEqPart2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs676
open MatrixLinearNs370 (val_iff_lem_8 artinGaloisDef_50)
open ConvexMeasureNs432

variable {κ σ : Type} [Fintype κ] [Fintype σ] {Q : κ → σ → ℕ}

theorem abelian_heights_exists_lem_34 (hQ : ∀ b α, 2 ≤ Q b α)
    (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α)) (idx : κ × σ ↪ ℕ) :
    ∃ F : towerBound → σ → ℤ, Loc F ∧
      (CoreArithmeticInjNs2.map F = Measure.pi fun α => IsConvexMeasureLePred120 (∏ b, Q b α : ℕ)) ∧
      ∀ b α, ∀ ω ω' : towerBound,
        ω (val_iff_lem_8 (Q b α) (idx (b, α))) = ω' (val_iff_lem_8 (Q b α) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b α] := by
  classical
  have : ∀ b α, NeZero (Q b α) := fun b α => ⟨by have := hQ b α; omega⟩
  have : ∀ α, NeZero (∏ b, Q b α) := fun _ =>
    ⟨Finset.prod_ne_zero_iff.2 fun _ _ => NeZero.ne _⟩
  let e : ∀ α, ZMod (∏ b, Q b α) ≃+* ∀ b, ZMod (Q b α) := fun α =>
    ZMod.prodEquivPi _ (hc α)
  let E : towerBound → ∀ α, ZMod (∏ b, Q b α) := fun ω α =>
    (e α).symm fun b => artinGaloisDef_50 (Q b α) (idx (b, α)) ω
  have hE : MatrixLinearNs1134 E := MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042
    (convex_measure_eq_lem_6372 (π := κ × σ) _ (fun p => hQ p.1 p.2) idx)
    ⟨fun x α => (e α).symm fun b => x (b, α), fun c p => e p.2 (c p.2) p.1,
      fun x => by ext; simp, fun c => funext fun α => (e α).symm_apply_apply (c α)⟩
  refine ⟨fun ω α => ((E ω α).val : ℤ), hE.1.comp fun x α => ((x α).val : ℤ),
    convex_measure_eq_of_zmod_lem_424 hE, fun b α ω ω' hω => ?_⟩
  have hk : ∀ x : ZMod (∏ b, Q b α), ((x.val : ℤ) : ZMod (Q b α)) = e α x b := fun x => by
    have hd : Q b α ∣ ∏ b, Q b α := Finset.dvd_prod_of_mem _ (Finset.mem_univ b)
    rw [Int.cast_natCast, ZMod.natCast_val, ← ZMod.castHom_apply (h := hd)]
    exact congrArg (· x) (RingHom.ext_zmod _ ((Pi.evalRingHom _ b).comp (e α).toRingHom))
  rw [← ZMod.intCast_eq_intCast_iff, hk, hk]
  simp [E, artinGaloisDef_50, hω]

theorem convex_measure_exists_lem_112 {Z : σ → towerBound → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b α, 2 ≤ Q b α)
    (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α)) (idx : κ × σ ↪ ℕ) :
    ∃ g : SchemesCurvesNs400, ∀ b α, ∀ h : SchemesCurvesNs400,
      (∀ ω, (g⁻¹ * h * g : SchemesCurvesNs400).1 ω (val_iff_lem_8 (Q b α) (idx (b, α))) =
        ω (val_iff_lem_8 (Q b α) (idx (b, α)))) →
      CoreArithmeticInjNs2.real {ω | ¬ Z α ω ≡ convex_measure_eq_lem_1760 h (Z α) ω [ZMOD Q b α]} ≤
        2 * absMeasurableDef (CoreArithmeticInjNs2.map fun ω α => Z α ω % (∏ b, Q b α : ℕ))
          (Measure.pi fun α => IsConvexMeasureLePred120 (∏ b, Q b α : ℕ)) := by
  classical
  obtain ⟨F, hF, h_step_hyp_28838, hres⟩ := abelian_heights_exists_lem_34 hQ hc idx
  let CoreArithmeticNs1934 : towerBound → σ → ℤ := fun ω α => Z α ω % (∏ b, Q b α : ℕ)
  have h_step_hyp_47756 : Loc CoreArithmeticNs1934 := by
    choose I hI using l
    exact ⟨Finset.univ.biUnion I, fun x y hxy => funext fun α =>
      congrArg (· % _) (hI α fun i hi => hxy i (by simpa using ⟨α, hi⟩))⟩
  obtain ⟨g, hg⟩ := abs_ne_of_measurable_lem hF h_step_hyp_47756
  refine ⟨g, fun b α h hh => ?_⟩
  let A := {ω | convex_measure_eq_lem_1760 g F ω ≠ CoreArithmeticNs1934 ω}
  have hA : CoreArithmeticInjNs2.real A ≤ absMeasurableDef (CoreArithmeticInjNs2.map CoreArithmeticNs1934) (Measure.pi fun α => IsConvexMeasureLePred120 (∏ b, Q b α : ℕ)) := by
    rw [convex_measure_eq_zero_lem_282, ← h_step_hyp_28838]; exact hg
  have hpre : CoreArithmeticInjNs2.real (h.1.symm ⁻¹' A) ≤ CoreArithmeticInjNs2.real A := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    have := Measure.le_map_apply (measurable_eq_lem_66 h⁻¹).aemeasurable (μ := CoreArithmeticInjNs2) A
    rwa [convex_measure_mem_lem_222] at this
  have hd : ((Q b α : ℕ) : ℤ) ∣ ((∏ b, Q b α : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ (Finset.mem_univ b))
  have hsub : {ω | ¬ Z α ω ≡ convex_measure_eq_lem_1760 h (Z α) ω [ZMOD Q b α]} ⊆ A ∪ h.1.symm ⁻¹' A := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_union, Set.mem_preimage, A, Set.mem_ofPred_eq, not_or, not_not] at hn
    have h1 := congrFun hn.1 α
    have h2 := congrFun hn.2 α
    refine hω (((Int.mod_modEq _ _).symm.of_dvd hd).trans ?_)
    simp only [convex_measure_eq_lem_1760, Function.comp_apply, CoreArithmeticNs1934] at h1 h2 ⊢
    rw [← h1]
    have hn' := hh (g.1.symm (h.1.symm ω))
    simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, Equiv.Perm.inv_def] at hn'
    exact (hres b α _ _ hn').trans (h2 ▸ (Int.mod_modEq _ _).of_dvd hd)
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

theorem convex_measure_mem_of_coprime_prod_lem_2 {R : ConvexMeasureNs2052} {Z : σ → convexMeasureDef_416} (l : ∀ α i, Loc (Z α i))
    (Q : κ → σ → ℕ → ℕ)
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b α, 2 ≤ Q b α i) ∧
      ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i))
    (hu : R.IsConvexMeasureEqPred190 Z fun α i => ∏ b, Q b α i) :
    ∃ H : κ → Set ProjectiveVarieties, ConvexMeasureNs2052.ConvexMeasureNs1580 H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, R.IsAbsEqPred2 (Q b α) (Z α) (g • Z α) := by
  classical
  let idx : κ × σ ↪ ℕ := (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
  have := fun i => convex_measure_exists_lem_112 (Q := fun b α => Q b α i) (fun α => l α i)
  choose! g hg using fun i (hi : _ ∧ _) => this i hi.1 hi.2 idx
  let I : κ → ℕ → Finset CombinatoricsGraphNs16 := fun b i =>
    Finset.univ.image fun α => val_iff_lem_8 (Q b α i) (idx (b, α))
  refine ⟨fun b => {h | ∀ i ω, ∀ m ∈ I b i, ((g i)⁻¹ * h i * g i : SchemesCurvesNs400).1 ω m = ω m},
    ⟨g, I, fun i b b' hb => ?_, fun _ => rfl⟩, fun b h hh α => ?_⟩
  · simp only [I, Finset.disjoint_left, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    rintro _ ⟨α, rfl⟩ α' he
    exact hb (congrArg Prod.fst (idx.injective (congrArg Prod.snd he))).symm
  · refine (hu.sum_mem_lem_8 2).mono' (.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [hQ] with i hi
    exact hg i hi b α (h i) fun ω => hh i ω _ (by simp [I])

end PlacedTensorLiouville.Heights.ConvexMeasureNs676
