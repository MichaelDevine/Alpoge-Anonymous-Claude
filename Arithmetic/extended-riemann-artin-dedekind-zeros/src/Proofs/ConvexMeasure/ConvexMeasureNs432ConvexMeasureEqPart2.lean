module

public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart5

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs432
open MatrixLinearNs370 (val_iff_lem_8 artinGaloisDef_50)

theorem convex_measure_eq_lem_6372 {π : Type} [Fintype π] [DecidableEq π] (q : π → ℕ) [∀ p, NeZero (q p)]
    (hq : ∀ p, 2 ≤ q p) (idx : π ↪ ℕ) : MatrixLinearNs1134 fun ω p => artinGaloisDef_50 (q p) (idx p) ω := by
  have hlt : ∀ p (x : Fin (ConvexMeasureTypeclass.size (val_iff_lem_8 (q p) (idx p)))), (x : ℕ) < q p := fun p x => by
    have : (x : ℕ) < q p - 2 + 2 := x.isLt
    have := hq p
    omega
  let f : (∀ n : ↥(Finset.univ.image fun p => val_iff_lem_8 (q p) (idx p)), Fin (ConvexMeasureTypeclass.size n.1)) →
      ∀ p, ZMod (q p) := fun x p => (x ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩ : ℕ)
  have hf : f.Injective := fun x y h => funext fun ⟨n, hn⟩ => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hn
    have e := congrFun h p
    simp only [f, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt p _)] at e
    exact Fin.ext e
  refine (MatrixLinearNs370.discr_measurable_eq_lem _).comp (MatrixLinearNs370.convex_measure_eq_lem_4216 (.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, ?_⟩)))
  simp only [Fintype.card_pi, Fintype.card_fin, ZMod.card, Finset.prod_coe_sort]
  rw [Finset.prod_image (g := fun p => val_iff_lem_8 (q p) (idx p))
    fun p _ p' _ h => idx.injective (congrArg Prod.snd h)]
  exact Finset.prod_congr rfl fun p _ => Nat.sub_add_cancel (hq p)
theorem convex_measure_eq_of_zmod_lem_424 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {E : towerBound → ∀ α, ZMod (q α)} (h : MatrixLinearNs1134 E) :
    CoreArithmeticInjNs2.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun α => IsConvexMeasureLePred120 (q α) := by
  have := fun α => exp_le_lem_536 (u := q α) (by exact_mod_cast NeZero.one_le)
  have l : Loc fun ω α => ((E ω α).val : ℤ) := h.1.comp fun x α => ((x α).val : ℤ)
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    Measure.pi_singleton, ENNReal.toReal_prod, ← measureReal_def,
    map_measureReal_apply (measurable_eq_lem_70 l) MeasurableSet.of_discrete]
  simp only [← measureReal_def, ncard_mem_lem (Set.finite_Ico _ _), Set.ncard_Ico,
    Int.toNat_natCast, sub_zero]
  by_cases core_arithmetic_prop_lem_2620 : ∀ α, c α ∈ Set.Ico (0 : ℤ) (q α)
  · have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod (q α))} :=
      Set.ext fun ω => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq, funext_iff]
        refine forall_congr' fun α => ⟨fun h' => ?_, fun h' => ?_⟩
        · simp [← h']
        · rw [h', ZMod.val_intCast, Int.emod_eq_of_lt (core_arithmetic_prop_lem_2620 α).1 (core_arithmetic_prop_lem_2620 α).2]
    rw [e, ← card_abs_prod_le_lem, h.2]
    simp [core_arithmetic_prop_lem_2620, Fintype.card_pi]
  · obtain ⟨α, hα⟩ := not_forall.1 core_arithmetic_prop_lem_2620
    rw [Finset.prod_eq_zero (Finset.mem_univ α) (by simp [hα]), Set.preimage_eq_empty
      (Set.disjoint_singleton_left.2 fun ⟨ω, hω⟩ => hα (by
        rw [← hω]; exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩)),
      measureReal_empty]
variable {κ σ ι : Type} [Fintype κ] [Fintype σ] [DecidableEq ι] (core_arithmetic_eq_lem_17920 : σ → ι) (c : κ → ι) {Q : κ →
    ℕ}

theorem abelian_heights_exists_lem_34 (hQ : ∀ b, 2 ≤ Q b) (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b'))
    (idx : κ × σ ↪ ℕ) :
    ∃ F : towerBound → σ → ℤ, Loc F ∧
      (CoreArithmeticInjNs2.map F = Measure.pi fun α => IsConvexMeasureLePred120 (∏ b with c b = core_arithmetic_eq_lem_17920 α, Q b : ℕ)) ∧
      ∀ b α, core_arithmetic_eq_lem_17920 α = c b → ∀ ω ω' : towerBound, ω (val_iff_lem_8 (Q b) (idx (b, α))) = ω' (val_iff_lem_8 (Q b) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b] := by
  classical
  haveI : ∀ b, NeZero (Q b) := fun b => ⟨by linarith [hQ b]⟩
  let s α : Finset κ := Finset.univ.filter fun b => c b = core_arithmetic_eq_lem_17920 α
  let e α : ZMod (∏ b ∈ s α, Q b) ≃+* ∀ i : s α, ZMod (Q i) :=
    (ZMod.ringEquivCongr (Finset.prod_coe_sort _ Q).symm).trans
      (ZMod.prodEquivPi (fun i : s α => Q i) fun i j hij => hc fun h => hij (Subtype.ext h))
  haveI : ∀ α, NeZero (∏ b ∈ s α, Q b) := fun _ =>
    ⟨Finset.prod_ne_zero_iff.2 fun b _ => NeZero.ne _⟩
  let f : (∀ p : κ × σ, ZMod (Q p.1)) →+ ∀ α, ZMod (∏ b ∈ s α, Q b) :=
    { toFun x α := (e α).symm fun i => x (i.1, α)
      map_zero' := funext fun α => (e α).symm.map_zero
      map_add' x y := funext fun α => (e α).symm.map_add _ _ }
  have hG := (convex_measure_eq_lem_6372 (fun p => Q p.1) (fun p => hQ p.1) idx).comp (MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 f
    fun z => ⟨fun p => if hp : c p.1 = core_arithmetic_eq_lem_17920 p.2 then e p.2 (z p.2) ⟨p.1, by simp [s, hp]⟩ else 0,
      funext fun α => (e α).symm_apply_eq.2 (funext fun i => by
        simp [(Finset.mem_filter.1 i.2).2])⟩)
  refine ⟨_, hG.1.comp fun y α => ((y α).val : ℤ), convex_measure_eq_of_zmod_lem_424 hG, fun b α hb ω ω' hω => ?_⟩
  have hmem : b ∈ s α := by simp [s, hb]
  have key ω : (((f (fun p => artinGaloisDef_50 (Q p.1) (idx p) ω) α).val : ℤ) : ZMod (Q b)) =
      artinGaloisDef_50 (Q b) (idx (b, α)) ω := by
    have := RingHom.congr_fun (Subsingleton.elim ((Pi.evalRingHom (fun i : s α => ZMod (Q i))
      ⟨b, hmem⟩).comp (e α)) (ZMod.castHom (Finset.dvd_prod_of_mem Q hmem) (ZMod (Q b))))
    rw [Int.cast_natCast, ZMod.natCast_val]
    simpa [f] using (this (f (fun p => artinGaloisDef_50 (Q p.1) (idx p) ω) α)).symm
  rw [← ZMod.intCast_eq_intCast_iff]
  exact (key ω).trans ((congrArg (fun v : Fin _ => ((v : ℕ) : ZMod (Q b))) hω).trans (key ω').symm)
theorem convex_measure_exists_lem_112 {Z : σ → towerBound → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b, 2 ≤ Q b)
    (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b')) (idx : κ × σ ↪ ℕ) :
    ∃ g : SchemesCurvesNs400, ∀ b α, core_arithmetic_eq_lem_17920 α = c b → ∀ h : SchemesCurvesNs400,
      (∀ ω, (g⁻¹ * h * g : SchemesCurvesNs400).1 ω (val_iff_lem_8 (Q b) (idx (b, α))) = ω (val_iff_lem_8 (Q b) (idx (b, α)))) →
      CoreArithmeticInjNs2.real {ω | ¬ Z α ω ≡ convex_measure_eq_lem_1760 h (Z α) ω [ZMOD Q b]} ≤
        2 * absMeasurableDef (CoreArithmeticInjNs2.map fun ω α => Z α ω % (∏ b with c b = core_arithmetic_eq_lem_17920 α, Q b : ℕ))
          (Measure.pi fun α => IsConvexMeasureLePred120 (∏ b with c b = core_arithmetic_eq_lem_17920 α, Q b : ℕ)) := by
  classical
  obtain ⟨F, lF, hF, hres⟩ := abelian_heights_exists_lem_34 core_arithmetic_eq_lem_17920 c hQ hc idx
  have ideal_mem_lem_64 : Loc fun ω α => Z α ω % (∏ b with c b = core_arithmetic_eq_lem_17920 α, Q b : ℕ) :=
    (MatrixLinearNs370.Loc.coreArithmeticDef_34 l).comp fun x α => x α % (∏ b with c b = core_arithmetic_eq_lem_17920 α, Q b : ℕ)
  obtain ⟨g, hg⟩ := abs_ne_of_measurable_lem lF ideal_mem_lem_64
  rw [hF, convex_measure_eq_zero_lem_282] at hg
  refine ⟨g, fun b α hb h hh => ?_⟩
  let A ω := convex_measure_eq_lem_1760 g F ω ≠ fun α => Z α ω % (∏ b with c b = core_arithmetic_eq_lem_17920 α, Q b : ℕ)
  have sum_ne_zero_of_abs_lem ω (hω : ¬ A ω) : Z α ω ≡ F (g.1.symm ω) α [ZMOD Q b] := by
    rw [show F (g.1.symm ω) α = _ from congrFun (not_not.1 hω) α]
    exact (Int.mod_modEq _ _).symm.of_dvd (Int.natCast_dvd_natCast.2
      (Finset.dvd_prod_of_mem Q (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb.symm⟩)))
  have inv ω : F (g.1.symm (h.1.symm ω)) α ≡ F (g.1.symm ω) α [ZMOD Q b] :=
    hres b α hb _ _ (by simpa [Equiv.Perm.inv_def] using (hh (g.1.symm (h.1.symm ω))).symm)
  have e2 : card_abs_prod_le_lem (convex_measure_eq_lem_1760 h A) = card_abs_prod_le_lem A := MatrixLinearNs370.convex_measure_eq_lem_3330 h (((lF.convex_measure_eq_lem_1760 g).mvpoly_poly_eq_lem_28 ideal_mem_lem_64).comp fun p => p.1 ≠ p.2)
  calc CoreArithmeticInjNs2.real {ω | ¬ Z α ω ≡ convex_measure_eq_lem_1760 h (Z α) ω [ZMOD Q b]}
    _ ≤ CoreArithmeticInjNs2.real ({ω | A ω} ∪ {ω | convex_measure_eq_lem_1760 h A ω}) := measureReal_mono fun ω hω => by_contra fun hn =>
        hω ((sum_ne_zero_of_abs_lem ω (not_or.1 hn).1).trans ((inv ω).symm.trans (sum_ne_zero_of_abs_lem _ (not_or.1 hn).2).symm))
    _ ≤ card_abs_prod_le_lem A + card_abs_prod_le_lem (convex_measure_eq_lem_1760 h A) := measureReal_union_le _ _
    _ ≤ _ := by rw [e2]; unfold card_abs_prod_le_lem; linarith
end PlacedTensorLiouville.Heights.ConvexMeasureNs432
