import Proofs.General.AuxLemmas639


noncomputable section

open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5216.IntermediateFieldDerivationNs2

theorem aeval_lem_22 {σ R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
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

def auxDef_6688 (Y : AuxNs400 k K) : AuxNs4000 Y where
  count := 0
  size := 0
  eqn := fun j => j.elim0
  deg := fun j => j.elim0
  level := 1
  weight := fun j => j.elim0
  aux_sym_1705 := one_pos
  homogeneous := fun j => j.elim0
  proper := fun j => j.elim0

theorem kaehler_eq_lem (O : ValuationSubring K) {z : K} (hz : z ∈ O) :
    ∃ u : K, O.valuation u = 1 ∧ KaehlerDifferential.D k K u = KaehlerDifferential.D k K z := by
  by_cases h : O.valuation z = 1
  · exact ⟨z, h, rfl⟩
  · refine ⟨1 + z, O.valuation.map_one_add_of_lt (lt_of_le_of_ne ((O.valuation_le_one_iff z).2 hz) h), ?_⟩
    rw [map_add, Derivation.map_one_eq_zero, zero_add]

theorem aux_lem_11247 (Y : AuxNs400 k K) (O : ValuationSubring K) {p m : ℕ}
    {ω : PluriFormInternal k K p m} (h : auxDef_11757 k p m (O : Set K) ω) : (auxDef_6688 Y).AuxNs19 O ω := by
  classical
  obtain ⟨t, c, z, hc, hz, rfl⟩ := h
  choose u hu hD using fun a e i => kaehler_eq_lem (k := k) O (hz a e i)
  have hu0 : ∀ a, ∏ e, ∏ i, u a e i ≠ 0 := fun a =>
    Finset.prod_ne_zero_iff.2 fun e _ => Finset.prod_ne_zero_iff.2 fun i _ => by
      intro h0; simpa [h0] using hu a e i
  have hw : ∀ a e, wedgeD_2 k p (u a e) = wedgeD_2 k p (z a e) := fun a e => by
    simp only [wedgeD_2, hD]
  refine ⟨t, fun a => c a * ∏ e, ∏ i, u a e i, u, fun _ _ _ => none, fun a e i => hu a e i, fun a => ?_, ?_⟩
  · have hmem : c a * ∏ e, ∏ i, u a e i ∈ O := mul_mem (hc a) (prod_mem fun e _ =>
      prod_mem fun i _ => (O.valuation_le_one_iff _).1 (hu a e i).le)
    simpa [auxDef_6688] using (O.valuation_le_one_iff _).2 hmem
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_div_cancel_right₀ _ (hu0 a)]
    simp only [hw]

section AuxNs4790

variable {k : Type} [Field k] (V : ProjVarietyInternal k)

theorem aeval_eq_lem_44 (P : MvPolynomial (Fin (V.M + 1)) k) :
    aeval V.aux_sym_271 P = algebraMap _ V.mvpolyLocalizationDef_2 (Ideal.Quotient.mk V.ideal P) := by
  have h : (aeval V.aux_sym_271 : MvPolynomial (Fin (V.M + 1)) k →ₐ[k] V.mvpolyLocalizationDef_2) =
      (IsScalarTower.toAlgHom k (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.mvpolyLocalizationDef_2).comp
        (Ideal.Quotient.mkₐ k V.ideal) :=
    algHom_ext fun i => by simp [ProjVarietyInternal.aux_sym_271]
  exact congrArg (· P) h

theorem aeval_iff_of_mvpoly_lem_14 (P : MvPolynomial (Fin (V.M + 1)) k) :
    aeval V.aux_sym_271 P = 0 ↔ P ∈ V.ideal := by
  rw [aeval_eq_lem_44, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

theorem aux_iff_lem_625 (i : Fin (V.M + 1)) : V.aux_sym_271 i = 0 ↔ X i ∈ V.ideal := by
  rw [← aeval_iff_of_mvpoly_lem_14, aeval_X]

theorem aux_lem_5303 : ∃ (Y : AuxNs400 k V.auxDef_212) (ι : Fin (Y.M + 1) → Fin (V.M + 1)),
    (∀ j, (Y.x j : V.mvpolyLocalizationDef_2) = V.aux_sym_271 (ι j) / V.aux_sym_271 (ι 0)) ∧ (∀ j, X (ι j) ∉ V.ideal) ∧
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
  have hc : ∀ j, V.aux_sym_271 (ι j) ≠ 0 := fun j => (aux_iff_lem_625 V _).not.2 (hι j)
  have hmem : ∀ j, V.aux_sym_271 (ι j) / V.aux_sym_271 (ι 0) ∈ V.auxDef_212 := fun j =>
    IntermediateField.subset_adjoin _ _ ⟨ι j, ι 0, hι 0, rfl⟩
  let x : Fin (Fintype.card S - 1 + 1) → V.auxDef_212 := fun j => ⟨_, hmem j⟩
  refine ⟨{ M := Fintype.card S - 1, x := x, x_zero := ?_, x_ne := ?_, intermediate_field_fld_3 := ?_ }, ι,
    fun j => rfl, hι, hsurj⟩
  · exact Subtype.ext (div_self (hc 0))
  · intro j h
    exact div_ne_zero (hc j) (hc 0) (congrArg Subtype.val h)
  · rw [eq_top_iff]
    rintro y -
    have hle : V.auxDef_212 ≤ IntermediateField.adjoin k (V.auxDef_212.val '' Set.range x) := by
      change IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.aux_sym_271 i / V.aux_sym_271 j} ≤ _
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, j, hj, rfl⟩
      by_cases hi : X i ∈ V.ideal
      · rw [(aux_iff_lem_625 V i).2 hi, zero_div]
        exact zero_mem _
      · obtain ⟨a, rfl⟩ := hsurj i hi
        obtain ⟨a', rfl⟩ := hsurj j hj
        have h : V.aux_sym_271 (ι a) / V.aux_sym_271 (ι a') = (x a : V.mvpolyLocalizationDef_2) / x a' := by
          simp only [x, div_div_div_cancel_right₀ (hc 0)]
        rw [h]
        exact div_mem (IntermediateField.subset_adjoin _ _ ⟨x a, ⟨a, rfl⟩, rfl⟩)
          (IntermediateField.subset_adjoin _ _ ⟨x a', ⟨a', rfl⟩, rfl⟩)
    have hy : (y : V.mvpolyLocalizationDef_2) ∈ (IntermediateField.adjoin k (Set.range x)).map V.auxDef_212.val := by
      rw [IntermediateField.adjoin_map]
      exact hle y.2
    obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).1 hy
    rwa [show z = y from Subtype.ext hzy] at hz

theorem aeval_iff_of_mvpoly_lem_25 (Y : AuxNs400 k V.auxDef_212) (ι : Fin (Y.M + 1) → Fin (V.M + 1))
    (hx : ∀ j, (Y.x j : V.mvpolyLocalizationDef_2) = V.aux_sym_271 (ι j) / V.aux_sym_271 (ι 0)) (hc : V.aux_sym_271 (ι 0) ≠ 0)
    {H : MvPolynomial (Fin (Y.M + 1)) k} {d : ℕ} (hH : H.IsHomogeneous d) :
    aeval Y.x H = 0 ↔ rename ι H ∈ V.ideal := by
  have h : ((aeval Y.x H : V.auxDef_212) : V.mvpolyLocalizationDef_2) =
      (V.aux_sym_271 (ι 0))⁻¹ ^ d * aeval V.aux_sym_271 (rename ι H) := by
    have h2 : (fun i => V.auxDef_212.val (Y.x i)) = fun i => (V.aux_sym_271 (ι 0))⁻¹ * V.aux_sym_271 (ι i) :=
      funext fun i => by
        change (Y.x i : V.mvpolyLocalizationDef_2) = _
        rw [hx, div_eq_inv_mul]
    calc ((aeval Y.x H : V.auxDef_212) : V.mvpolyLocalizationDef_2) = V.auxDef_212.val (aeval Y.x H) := rfl
      _ = aeval (fun i => V.auxDef_212.val (Y.x i)) H := comp_aeval_apply _ _ _
      _ = aeval (fun i => (V.aux_sym_271 (ι 0))⁻¹ * V.aux_sym_271 (ι i)) H := by rw [h2]
      _ = (V.aux_sym_271 (ι 0))⁻¹ ^ d * aeval (V.aux_sym_271 ∘ ι) H := aeval_lem_22 hH _ _
      _ = _ := by rw [aeval_rename]
  rw [← aeval_iff_of_mvpoly_lem_14, ← ZeroMemClass.coe_eq_zero, h]
  simp [hc]

end AuxNs4790

end aux_sym_5167.AuxNs5216.IntermediateFieldDerivationNs2

namespace aux_sym_5167.AuxNs5216

open IntermediateFieldDerivationNs2 in
theorem aux_lem_28365 : auxDef_13298 := by
  intro h_step_14981 k _ _ V F _ _ _ h_step_39047 hspec
  apply h_step_39047
  obtain ⟨p, m, τ, f, hp, hind, hreg⟩ := hspec
  obtain ⟨Y, ι, hx, hι, hsurj⟩ := aux_lem_5303 V
  have hc : V.aux_sym_271 (ι 0) ≠ 0 := (aux_iff_lem_625 V _).not.2 (hι 0)
  have h_step_23817 : (auxDef_6688 Y).algHomDef_213 m τ f :=
    ⟨hp, hind, fun i O hO => aux_lem_11247 Y O (hreg i O hO)⟩
  obtain ⟨G, g, hG, h_step_48548, h_step_17485⟩ := h_step_14981 k V.auxDef_212 Y (auxDef_6688 Y) p m τ f h_step_23817 F ∅
  refine ⟨rename ι G, g, hG.rename_isHomogeneous,
    fun hmem => h_step_48548 ((aeval_iff_of_mvpoly_lem_25 V Y ι hx hc hG).2 hmem), fun y hy => ?_⟩
  have aux_sym_2202 : auxDef_6025 Y (y ∘ ι) := by
    refine ⟨fun h0 => ?_, fun H e hH h_step_39941 => ?_⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy.1
      have h_step_33693 : X i ∉ V.ideal := fun h_step_33693 => hi (by simpa using hy.2 _ h_step_33693)
      obtain ⟨j, rfl⟩ := hsurj i h_step_33693
      exact hi (congrFun h0 j)
    · rw [← aeval_rename]
      exact hy.2 _ ((aeval_iff_of_mvpoly_lem_25 V Y ι hx hc hH).1 h_step_39941)
  have h := h_step_17485 (y ∘ ι) aux_sym_2202 fun w ⟨j, _⟩ => j.elim0
  rwa [← aeval_rename] at h

end aux_sym_5167.AuxNs5216
