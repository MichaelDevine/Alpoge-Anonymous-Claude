import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem7
import Proofs.IntermediateField.IntermediateFieldNumberFieldAlgHom5

noncomputable section

namespace aux_sym_5167.AuxNs4562

open aux_sym_5167.V.aux_sym_956

namespace AuxNs1187

open scoped ENNReal

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem aux_mem_lem_2069 (X : AuxNs400 L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.aux_sym_7565 b)) {y : K}
    (hy : y ∈ X.aux_sym_7565 b) : y ∈ X.aux_sym_5398 b q :=
  ⟨1, Ideal.one_notMem q.asIdeal, by simpa using hy⟩

theorem aux_lem_13864 {X Y Z : AuxNs400 L K} (h1 : aux_decl_277 X Y) (h2 : aux_decl_277 Y Z) : aux_decl_277 X Z := by
  intro b
  obtain ⟨aux_sym_8407, hb1⟩ := h1 b
  obtain ⟨aux_sym_3389, aux_sym_989⟩ := h2 aux_sym_8407
  exact ⟨aux_sym_3389, aux_sym_989.trans hb1⟩

def idealSubalgebraDef_5 (A : Subalgebra L K) (Q : Ideal A) [hQ : Q.IsPrime] : Subalgebra L K where
  carrier := {y | ∃ s : A, s ∉ Q ∧ (s : K) * y ∈ A}
  mul_mem' := by
    rintro y z ⟨s, hs, hsy⟩ ⟨t, ht, h_step_16013⟩
    refine ⟨s * t, fun h => (hQ.mem_or_mem h).elim hs ht, ?_⟩
    have := A.mul_mem hsy h_step_16013
    convert this using 1
    push_cast
    ring
  add_mem' := by
    rintro y z ⟨s, hs, hsy⟩ ⟨t, ht, h_step_16013⟩
    refine ⟨s * t, fun h => (hQ.mem_or_mem h).elim hs ht, ?_⟩
    have := A.add_mem (A.mul_mem t.2 hsy) (A.mul_mem s.2 h_step_16013)
    convert this using 1
    push_cast
    ring
  algebraMap_mem' r := ⟨1, Ideal.one_notMem Q, by simp⟩
  one_mem' := ⟨1, Ideal.one_notMem Q, by simp⟩
  zero_mem' := ⟨1, Ideal.one_notMem Q, by simp⟩

def toAuxStruct4 (A : Subalgebra L K) (O : ValuationSubring K) (hA : ∀ a ∈ A, a ∈ O) : A →+* O where
  toFun a := ⟨a, hA a a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem aux_lem_65 (O : ValuationSubring K) {z : K} (h_step_18726 : z ≠ 0) (hz : z ∈ O)
    (hz' : z⁻¹ ∈ O) :
    O.valuation z = 1 := by
  have hu : IsUnit (⟨z, hz⟩ : O) :=
    isUnit_iff_exists_inv.2 ⟨⟨z⁻¹, hz'⟩, Subtype.ext (by simp [mul_inv_cancel₀ h_step_18726])⟩
  exact (O.valuation_eq_one_iff _).1 hu

theorem aux_lem_22493 (hC : AuxNs4442) (X X' : AuxNs400 L K) (h_step_26865 : aux_decl_277 X' X) (O : ValuationSubring K)
    (hO : AuxNs4105 X O) : AuxNs4105 X' O := by
  obtain ⟨aux_sym_8036, b, q, h_step_21732⟩ := hO
  have hmem : ∀ y, y ∈ O ↔ y ∈ X.aux_sym_5398 b q := fun y => by
    rw [← SetLike.mem_coe, h_step_21732]
  have h_step_206 : ∀ y ∈ X.aux_sym_7565 b, y ∈ O := fun y hy => (hmem y).2 (aux_mem_lem_2069 X b q hy)
  have hL : ∀ a : L, algebraMap L K a ∈ O := fun a => h_step_206 _ (Subalgebra.algebraMap_mem _ a)
  obtain ⟨b', q', -, hq'⟩ := hC L K X' O hL
  have hA : ∀ y ∈ X'.aux_sym_7565 b', y ∈ O := fun y hy => hq' (aux_mem_lem_2069 X' b' q' hy)
  obtain ⟨aux_sym_3389, aux_sym_989⟩ := h_step_26865 b'
  let P : PrimeSpectrum (X'.aux_sym_7565 b') :=
    ⟨Ideal.comap (toAuxStruct4 _ O hA) (IsLocalRing.maximalIdeal O), inferInstance⟩
  have hP : ∀ a : X'.aux_sym_7565 b', a ∈ P.asIdeal ↔ O.valuation (a : K) < 1 := fun a =>
    O.valuation_lt_one_iff (toAuxStruct4 _ O hA a)
  have h_step_22719 : ∀ a : X'.aux_sym_7565 b', a ∉ P.asIdeal → O.valuation (a : K) = 1 := fun a ha =>
    le_antisymm (O.valuation_le_one (toAuxStruct4 _ O hA a)) (not_lt.1 fun h => ha ((hP a).2 h))
  let S := idealSubalgebraDef_5 (X'.aux_sym_7565 b') P.asIdeal
  have hSA : ∀ y ∈ X'.aux_sym_7565 b', y ∈ S := fun y hy =>
    ⟨1, Ideal.one_notMem _, by simpa using hy⟩
  have h_step_41095 : ∀ y ∈ S, O.valuation y = 1 → y⁻¹ ∈ S := by
    rintro y ⟨t, ht, h_step_40749⟩ hy
    refine ⟨⟨_, h_step_40749⟩, fun h => ?_, ?_⟩
    · have h1 := (hP _).1 h
      simp only [map_mul, h_step_22719 t ht, hy, one_mul, lt_self_iff_false] at h1
    · have hy0 : y ≠ 0 := fun h0 => by simp [h0] at hy
      simp [mul_assoc, mul_inv_cancel₀ hy0]
  have hx0 : ∀ i, X.x i ≠ 0 := X.x_ne
  have h_step_42629 : X.aux_sym_7565 b ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    have hi : X.x i / X.x aux_sym_3389 ∈ X'.aux_sym_7565 b' := aux_sym_989 (Algebra.subset_adjoin ⟨i, rfl⟩)
    have h_step_51704 : X.x b / X.x aux_sym_3389 ∈ X'.aux_sym_7565 b' := aux_sym_989 (Algebra.subset_adjoin ⟨b, rfl⟩)
    have aux_sym_6589 : O.valuation (X.x b / X.x aux_sym_3389) = 1 := by
      refine aux_lem_65 O (div_ne_zero (hx0 b) (hx0 aux_sym_3389)) (hA _ h_step_51704) ?_
      rw [inv_div]
      exact h_step_206 _ (Algebra.subset_adjoin ⟨aux_sym_3389, rfl⟩)
    have key : X.x i / X.x b = X.x i / X.x aux_sym_3389 * (X.x b / X.x aux_sym_3389)⁻¹ := by
      rw [inv_div, div_mul_div_comm, mul_comm (X.x aux_sym_3389) (X.x b), mul_div_mul_right _ _ (hx0 aux_sym_3389)]
    show X.x i / X.x b ∈ S
    rw [key]
    exact S.mul_mem (hSA _ hi) (h_step_41095 _ (hSA _ h_step_51704) aux_sym_6589)
  refine ⟨aux_sym_8036, b', P, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨s, hs, hsy⟩ := (hmem y).1 hy
    have hs0 : (s : K) ≠ 0 := fun h => hs (by
      have : s = 0 := Subtype.ext h
      rw [this]
      exact q.asIdeal.zero_mem)
    have h_step_31629 : (s : K)⁻¹ ∈ O := (hmem _).2
      ⟨s, hs, by rw [mul_inv_cancel₀ hs0]; exact (X.aux_sym_7565 b).one_mem⟩
    have aux_sym_4750 : O.valuation (s : K) = 1 := aux_lem_65 O hs0 (h_step_206 _ s.2) h_step_31629
    have : y = (s * y) * (s : K)⁻¹ := by field_simp
    rw [this]
    exact S.mul_mem (h_step_42629 hsy) (h_step_41095 _ (h_step_42629 s.2) aux_sym_4750)
  · rintro ⟨s, hs, hsy⟩
    have aux_sym_4750 := h_step_22719 s hs
    have hs0 : (s : K) ≠ 0 := fun h => by simp [h] at aux_sym_4750
    have : y = ((s : K) * y) * (s : K)⁻¹ := by field_simp
    change y ∈ O
    rw [this]
    refine O.mul_mem _ _ (hA _ hsy) (O.mem_of_valuation_le_one _ ?_)
    rw [map_inv₀, aux_sym_4750, inv_one]

theorem of_ennreal_nnreal_lem_3 {E : Type} [Field E] [Algebra L E] (Y : AuxNs400 L E)
    {μ μ' : ValuationSubring E → ℝ≥0∞} (h : ∀ D, μ' D ≤ μ D) {p : ℕ}
    (hB : AuxNs6264 Y μ' p) :
    AuxNs6264 Y μ p := by
  obtain ⟨m, ω, hind, hω⟩ := hB
  refine ⟨m, ω, hind, fun i D hD => ?_⟩
  obtain ⟨u, a, hu, ha, hreg⟩ := hω i D hD
  refine ⟨u, a, hu, le_trans ?_ ha, hreg⟩
  gcongr
  exact h D

theorem aux_le_lem_40 (X : AuxNs400 L K) (Δ : AuxNs4000 X) (O : ValuationSubring K) :
    1 ≤ ennrealNnrealISupDef Δ O := by
  unfold ennrealNnrealISupDef
  exact le_sup_left

theorem le_of_intermediate_field_ennreal_lem (X X' : AuxNs400 L K) (E : IntermediateField L K)
    (μ μ' : ValuationSubring K → ℝ≥0∞) (hμ : ∀ O, μ' O ≤ μ O)
    (hX : ∀ O, AuxNs4105 X O → AuxNs4105 X' O) (D : ValuationSubring E) :
    intermediateFieldEnnrealNnrealDef X' μ' E D ≤ intermediateFieldEnnrealNnrealDef X μ E D := by
  unfold intermediateFieldEnnrealNnrealDef
  refine le_iInf fun O => le_iInf fun e => le_iInf fun h => ?_
  refine iInf_le_of_le O <| iInf_le_of_le e <| iInf_le_of_le ⟨hX O h.1, h.2⟩ ?_
  gcongr
  exact hμ O

theorem aux_lem_187 {n : ℕ} (r : Fin (n + 1) → Fin (n + 1) → Prop) (hrefl : ∀ i, r i i)
    (h_step_25190 : ∀ i j, r i j ∨ r j i) (h_step_11660 : ∀ i j k, r i j → r j k → r i k) :
    ∃ c, ∀ i, r i c := by
  classical
  obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ
    (fun c => (Finset.univ.filter fun i => r i c).card) Finset.univ_nonempty
  refine ⟨c, fun i => ?_⟩
  by_contra h
  have hci := (h_step_25190 i c).resolve_left h
  have hsub : (Finset.univ.filter fun j => r j c) ⊆ Finset.univ.filter fun j => r j i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact h_step_11660 _ _ _ hj hci
  have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2
    ⟨i, by simp [hrefl], by simpa using h⟩)
  exact absurd (hc i (Finset.mem_univ _)) (not_le.2 hlt)

end AuxNs1187

open AuxNs1187 in
theorem AuxNs1187 : auxDef_7419 := by
  intro hS hC hR L K _ _ _ _ X E hE
  classical
  obtain ⟨h_step_29079, p, hp, aux_sym_6778, aux_sym_3246⟩ := hE
  refine ⟨h_step_29079, p, hp, aux_sym_6778, fun Y hY => ?_⟩
  obtain ⟨Y', h_step_28363, hY'⟩ := hR L K X (Finset.univ.image
    fun aux_sym_9412 : Fin (Y.M + 1) × Fin (Y.M + 1) => (Y.x aux_sym_9412.1 : K) / (Y.x aux_sym_9412.2 : K))
  obtain ⟨X', h_step_5129, h_step_54168⟩ := hS L K Y'
  have hx : ∀ i, (Y.x i : K) ≠ 0 := fun i h => Y.x_ne i (by simpa using h)
  have h_step_30233 : intermediateFieldDef_10 X' Y := by
    intro b q
    obtain ⟨b', hb'⟩ := h_step_54168 b
    obtain ⟨c, hc⟩ := aux_lem_187 (fun i j => (Y.x i : K) / (Y.x j : K) ∈ Y'.aux_sym_7565 b')
      (fun i => by rw [div_self (hx i)]; exact (Y'.aux_sym_7565 b').one_mem)
      (fun i j => by
        have := hY' b' _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)
        rwa [inv_div] at this)
      (fun i j k hij hjk => by
        have := (Y'.aux_sym_7565 b').mul_mem hij hjk
        rwa [div_mul_div_comm, mul_comm (Y.x i : K), mul_div_mul_left _ _ (hx j)] at this)
    exact ⟨c, fun i => aux_mem_lem_2069 X' b q (hb' (by push_cast; exact hc i))⟩
  have hX : ∀ O, AuxNs4105 X O → AuxNs4105 X' O := fun O hO =>
    aux_lem_22493 hC X X' (aux_lem_13864 h_step_54168 h_step_28363) O hO
  exact of_ennreal_nnreal_lem_3 Y (fun D => le_of_intermediate_field_ennreal_lem X X' E _ _ (fun O => aux_le_lem_40 X _ O) hX D)
    (aux_sym_3246 X' Y h_step_5129 hY h_step_30233)

end aux_sym_5167.AuxNs4562
