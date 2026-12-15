import Proofs.CoreArithmetic.WittSubspaceNs904PolynomialRingsNs2308


noncomputable section

open MvPolynomial Arithmetic2.V Arithmetic2.V.SchemeSetting

namespace Arithmetic2.WittSubspaceNs904.ArtinGaloisNs140

theorem matrix_linear_eq_of_mvpoly_poly_lem_186 {σ R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {H : MvPolynomial σ R} {d : ℕ} (hH : H.IsHomogeneous d) (c : S) (v : σ → S) :
    aeval (fun i => c * v i) H = c ^ d * aeval v H := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ i ∈ s.support, s i = d := by
    have := hH (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def artinGaloisDef_776 (Y : ArtinGaloisNs80 k K) : PolynomialRingsNs1372 Y where
  count := 0
  size := 0
  eqn := fun j => j.elim0
  deg := fun j => j.elim0
  level := 1
  weight := fun j => j.elim0
  witt_subspace_le_lem_176 := one_pos
  homogeneous := fun j => j.elim0
  proper := fun j => j.elim0

theorem val_eq_lem_54 (O : ValuationSubring K) {z : K} (hz : z ∈ O) :
    ∃ u : K, O.valuation u = 1 ∧ KaehlerDifferential.D k K u = KaehlerDifferential.D k K z := by
  by_cases h : O.valuation z = 1
  · exact ⟨z, h, rfl⟩
  · refine ⟨1 + z, O.valuation.map_one_add_of_lt (lt_of_le_of_ne ((O.valuation_le_one_iff z).2 hz) h), ?_⟩
    rw [map_add, Derivation.map_one_eq_zero, zero_add]

theorem artin_galois_prop_lem_1106 (Y : ArtinGaloisNs80 k K) (O : ValuationSubring K) {p m : ℕ}
    {ω : PluriForm k K p m} (h : IsRegularOn k p m (O : Set K) ω) : (artinGaloisDef_776 Y).LinearRecurrenceNs O ω := by
  classical
  obtain ⟨t, c, z, hc, hz, rfl⟩ := h
  choose u hu hD using fun a e i => val_eq_lem_54 (k := k) O (hz a e i)
  have hu0 : ∀ a, ∏ e, ∏ i, u a e i ≠ 0 := fun a =>
    Finset.prod_ne_zero_iff.2 fun e _ => Finset.prod_ne_zero_iff.2 fun i _ => by
      intro h0; simpa [h0] using hu a e i
  have hw : ∀ a e, wedgeD k p (u a e) = wedgeD k p (z a e) := fun a e => by
    simp only [wedgeD, hD]
  refine ⟨t, fun a => c a * ∏ e, ∏ i, u a e i, u, fun _ _ _ => none, fun a e i => hu a e i, fun a => ?_, ?_⟩
  · have hmem : c a * ∏ e, ∏ i, u a e i ∈ O := mul_mem (hc a) (prod_mem fun e _ =>
      prod_mem fun i _ => (O.valuation_le_one_iff _).1 (hu a e i).le)
    simpa [artinGaloisDef_776] using (O.valuation_le_one_iff _).2 hmem
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_div_cancel_right₀ _ (hu0 a)]
    simp only [hw]

section SchemesCurvesPointsNs

variable {k : Type} [Field k] (V : PolynomialRingsNs1224 k)

theorem mvpoly_poly_mem_lem_88 (P : MvPolynomial (Fin (V.M + 1)) k) :
    aeval V.artinGaloisDef_50 P = algebraMap _ V.MvpolyPolyStruct28 (Ideal.Quotient.mk V.ideal P) := by
  have h : (aeval V.artinGaloisDef_50 : MvPolynomial (Fin (V.M + 1)) k →ₐ[k] V.MvpolyPolyStruct28) =
      (IsScalarTower.toAlgHom k (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.MvpolyPolyStruct28).comp
        (Ideal.Quotient.mkₐ k V.ideal) :=
    algHom_ext fun i => by simp [PolynomialRingsNs1224.artinGaloisDef_50]
  exact congrArg (· P) h

theorem artin_galois_iff_of_mvpoly_poly_lem_34 (P : MvPolynomial (Fin (V.M + 1)) k) :
    aeval V.artinGaloisDef_50 P = 0 ↔ P ∈ V.ideal := by
  rw [mvpoly_poly_mem_lem_88, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

theorem mvpoly_poly_ideal_iff_lem_10 (i : Fin (V.M + 1)) : V.artinGaloisDef_50 i = 0 ↔ X i ∈ V.ideal := by
  rw [← artin_galois_iff_of_mvpoly_poly_lem_34, aeval_X]

theorem abelian_heights_exists_lem_34 : ∃ (Y : ArtinGaloisNs80 k V.SchemesCurvesStruct8) (ι : Fin (Y.M + 1) → Fin (V.M + 1)),
    (∀ j, (Y.x j : V.MvpolyPolyStruct28) = V.artinGaloisDef_50 (ι j) / V.artinGaloisDef_50 (ι 0)) ∧ (∀ j, X (ι j) ∉ V.ideal) ∧
      ∀ i, X i ∉ V.ideal → ∃ j, ι j = i := by
  classical
  obtain ⟨b, hb⟩ := V.relevant
  let S := {i : Fin (V.M + 1) // X i ∉ V.ideal}
  have hcard : Fintype.card S = Fintype.card S - 1 + 1 :=
    (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.2 ⟨⟨b, hb⟩⟩)).symm
  let e : Fin (Fintype.card S - 1 + 1) ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  let ι : Fin (Fintype.card S - 1 + 1) → Fin (V.M + 1) := fun j => (e j).1
  have hι : ∀ j, X (ι j) ∉ V.ideal := fun j => (e j).2
  have hsurj : ∀ i, X i ∉ V.ideal → ∃ j, ι j = i := fun i hi => ⟨e.symm ⟨i, hi⟩, by simp [ι]⟩
  have hc : ∀ j, V.artinGaloisDef_50 (ι j) ≠ 0 := fun j => (mvpoly_poly_ideal_iff_lem_10 V _).not.2 (hι j)
  have hmem : ∀ j, V.artinGaloisDef_50 (ι j) / V.artinGaloisDef_50 (ι 0) ∈ V.SchemesCurvesStruct8 := fun j =>
    IntermediateField.subset_adjoin _ _ ⟨ι j, ι 0, hι 0, rfl⟩
  let x : Fin (Fintype.card S - 1 + 1) → V.SchemesCurvesStruct8 := fun j => ⟨_, hmem j⟩
  refine ⟨{ M := Fintype.card S - 1, x := x, x_zero := ?_, x_ne := ?_, adjoin_x := ?_ }, ι,
    fun j => rfl, hι, hsurj⟩
  · exact Subtype.ext (div_self (hc 0))
  · intro j h
    exact div_ne_zero (hc j) (hc 0) (congrArg Subtype.val h)
  · rw [eq_top_iff]
    rintro y -
    have hle : V.SchemesCurvesStruct8 ≤ IntermediateField.adjoin k (V.SchemesCurvesStruct8.val '' Set.range x) := by
      change IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.artinGaloisDef_50 i / V.artinGaloisDef_50 j} ≤ _
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, j, hj, rfl⟩
      by_cases hi : X i ∈ V.ideal
      · rw [(mvpoly_poly_ideal_iff_lem_10 V i).2 hi, zero_div]
        exact zero_mem _
      · obtain ⟨a, rfl⟩ := hsurj i hi
        obtain ⟨a', rfl⟩ := hsurj j hj
        have h : V.artinGaloisDef_50 (ι a) / V.artinGaloisDef_50 (ι a') = (x a : V.MvpolyPolyStruct28) / x a' := by
          simp only [x, div_div_div_cancel_right₀ (hc 0)]
        rw [h]
        exact div_mem (IntermediateField.subset_adjoin _ _ ⟨x a, ⟨a, rfl⟩, rfl⟩)
          (IntermediateField.subset_adjoin _ _ ⟨x a', ⟨a', rfl⟩, rfl⟩)
    have hy : (y : V.MvpolyPolyStruct28) ∈ (IntermediateField.adjoin k (Set.range x)).map V.SchemesCurvesStruct8.val := by
      rw [IntermediateField.adjoin_map]
      exact hle y.2
    obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).1 hy
    rwa [show z = y from Subtype.ext hzy] at hz

theorem artin_galois_iff_of_mvpoly_poly_lem_74 (Y : ArtinGaloisNs80 k V.SchemesCurvesStruct8) (ι : Fin (Y.M + 1) → Fin (V.M + 1))
    (hx : ∀ j, (Y.x j : V.MvpolyPolyStruct28) = V.artinGaloisDef_50 (ι j) / V.artinGaloisDef_50 (ι 0)) (hc : V.artinGaloisDef_50 (ι 0) ≠ 0)
    {H : MvPolynomial (Fin (Y.M + 1)) k} {d : ℕ} (hH : H.IsHomogeneous d) :
    aeval Y.x H = 0 ↔ rename ι H ∈ V.ideal := by
  have h : ((aeval Y.x H : V.SchemesCurvesStruct8) : V.MvpolyPolyStruct28) =
      (V.artinGaloisDef_50 (ι 0))⁻¹ ^ d * aeval V.artinGaloisDef_50 (rename ι H) := by
    have h2 : (fun i => V.SchemesCurvesStruct8.val (Y.x i)) = fun i => (V.artinGaloisDef_50 (ι 0))⁻¹ * V.artinGaloisDef_50 (ι i) :=
      funext fun i => by
        change (Y.x i : V.MvpolyPolyStruct28) = _
        rw [hx, div_eq_inv_mul]
    calc ((aeval Y.x H : V.SchemesCurvesStruct8) : V.MvpolyPolyStruct28) = V.SchemesCurvesStruct8.val (aeval Y.x H) := rfl
      _ = aeval (fun i => V.SchemesCurvesStruct8.val (Y.x i)) H := comp_aeval_apply _ _ _
      _ = aeval (fun i => (V.artinGaloisDef_50 (ι 0))⁻¹ * V.artinGaloisDef_50 (ι i)) H := by rw [h2]
      _ = (V.artinGaloisDef_50 (ι 0))⁻¹ ^ d * aeval (V.artinGaloisDef_50 ∘ ι) H := matrix_linear_eq_of_mvpoly_poly_lem_186 hH _ _
      _ = _ := by rw [aeval_rename]
  rw [← artin_galois_iff_of_mvpoly_poly_lem_34, ← ZeroMemClass.coe_eq_zero, h]
  simp [hc]

end SchemesCurvesPointsNs

end Arithmetic2.WittSubspaceNs904.ArtinGaloisNs140

namespace Arithmetic2.WittSubspaceNs904

open ArtinGaloisNs140 in
theorem artin_galois_eq_lem_9004 : IsCoreArithmeticEqPred2854 := by
  intro h_step_hyp_16998 k _ _ V F _ _ _ h_cont_eq_hyp hspec
  apply h_cont_eq_hyp
  obtain ⟨p, m, τ, f, hp, hind, hreg⟩ := hspec
  obtain ⟨Y, ι, hx, hι, hsurj⟩ := abelian_heights_exists_lem_34 V
  have hc : V.artinGaloisDef_50 (ι 0) ≠ 0 := (mvpoly_poly_ideal_iff_lem_10 V _).not.2 (hι 0)
  have h_step_hyp_26934 : (artinGaloisDef_776 Y).IsFinPlaceEqZeroPred m τ f :=
    ⟨hp, hind, fun i O hO => artin_galois_prop_lem_1106 Y O (hreg i O hO)⟩
  obtain ⟨G, g, hG, h_ne_zero_hyp_1812, h_tendsto_hyp_40⟩ := h_step_hyp_16998 k V.SchemesCurvesStruct8 Y (artinGaloisDef_776 Y) p m τ f h_step_hyp_26934 F ∅
  refine ⟨rename ι G, g, hG.rename_isHomogeneous,
    fun hmem => h_ne_zero_hyp_1812 ((artin_galois_iff_of_mvpoly_poly_lem_74 V Y ι hx hc hG).2 hmem), fun y hy => ?_⟩
  have matrix_linear_exists_lem_288 : IsArtinGaloisPropPred76 Y (y ∘ ι) := by
    refine ⟨fun h0 => ?_, fun H e hH h_step_hyp_45232 => ?_⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy.1
      have h_step_hyp_38152 : X i ∉ V.ideal := fun h_step_hyp_38152 => hi (by simpa using hy.2 _ h_step_hyp_38152)
      obtain ⟨j, rfl⟩ := hsurj i h_step_hyp_38152
      exact hi (congrFun h0 j)
    · rw [← aeval_rename]
      exact hy.2 _ ((artin_galois_iff_of_mvpoly_poly_lem_74 V Y ι hx hc hH).1 h_step_hyp_45232)
  have h := h_tendsto_hyp_40 (y ∘ ι) matrix_linear_exists_lem_288 fun w ⟨j, _⟩ => j.elim0
  rwa [← aeval_rename] at h

end Arithmetic2.WittSubspaceNs904
