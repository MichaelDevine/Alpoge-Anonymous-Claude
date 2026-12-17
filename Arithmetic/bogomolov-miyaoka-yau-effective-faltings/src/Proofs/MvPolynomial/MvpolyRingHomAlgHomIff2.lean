import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem7
import Proofs.IntermediateField.IntermediateFieldNumberFieldAlgHom5

noncomputable section

namespace aux_sym_5167.AuxNs4562

open aux_sym_5167.V.aux_sym_956

namespace AuxNs4143

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem comap_iff_of_ring_hom_lem_8 {E : Type} [Field E] (φ : E →+* K) (O : ValuationSubring K) (a : E) :
    (O.comap φ).valuation a = 1 ↔ O.valuation (φ a) = 1 := by
  have h1 := comap_iff_of_ring_hom_lem_24 φ O a 1
  have h2 := comap_iff_of_ring_hom_lem_24 φ O 1 a
  simp only [map_one] at h1 h2
  constructor
  · intro h
    exact le_antisymm (h1.1 h.le) (h2.1 h.ge)
  · intro h
    exact le_antisymm (h1.2 h.le) (h2.2 h.ge)

end AuxNs4143

theorem AuxNs4143 : auxDef_4232 := by
  intro aux_sym_2155 trdeg centre aux_sym_1540 finiteSupport restriction refine aux_sym_4845 aux_sym_5900
  rintro L K _ _ _ _ X E hX ⟨Y₀⟩
  classical
  obtain ⟨n, hn⟩ := trdeg L K ⟨X⟩
  obtain ⟨p, hp⟩ := trdeg L E ⟨Y₀⟩
  obtain ⟨T, h_step_40164, hT⟩ := aux_sym_5900 L K X E Y₀ n p hn hp hX
  have hS : {O : ValuationSubring K | AuxNs4105 X O ∧ ∃ a ∈ T, O.valuation a ≠ 1}.Finite := by
    refine Set.Finite.subset (Set.Finite.biUnion T.finite_toSet fun a ha =>
      finiteSupport L K X a fun h0 => h_step_40164 (h0 ▸ ha)) ?_
    rintro O ⟨hO, a, ha, aux_sym_6589⟩
    exact Set.mem_biUnion (x := a) ha ⟨hO, aux_sym_6589⟩
  let aux_sym_8275 : ValuationSubring K → Fin (p - 1) → E := fun O =>
    if h : mvpolyAlgHomAevalDef_18 L p (O.comap (algebraMap E K)) then Classical.choose h.2.2 else 0
  have hzf : ∀ O, mvpolyAlgHomAevalDef_18 L p (O.comap (algebraMap E K)) →
      AuxNs670 L (O.comap (algebraMap E K)) (aux_sym_8275 O) := by
    intro O h
    have hs := (Classical.choose_spec h.2.2).2
    have he : aux_sym_8275 O = Classical.choose h.2.2 := by simp only [aux_sym_8275, h, dite_true]
    rw [he]
    exact hs
  let aux_sym_7292 : Finset E := hS.toFinset.biUnion fun O => Finset.univ.image (aux_sym_8275 O)
  obtain ⟨Y₁, h_step_34180, h_step_1081⟩ := refine L E Y₀ aux_sym_7292
  obtain ⟨Y, hY, h_step_50003⟩ := aux_sym_2155 L E Y₁
  refine ⟨Y, hY, fun O hO => ?_⟩
  by_cases htop : O.comap (algebraMap E K) = ⊤
  · exact Or.inl htop
  right
  have aux_sym_2075 := aux_sym_1540 L K X n O hn hX hO
  have hL : ∀ a : L, algebraMap L E a ∈ O.comap (algebraMap E K) := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact aux_sym_2075.1 a
  obtain ⟨b, q, -, hq⟩ := centre L E Y (O.comap (algebraMap E K)) hL
  have h_step_206 : ∀ a ∈ Y.aux_sym_7565 b, a ∈ O.comap (algebraMap E K) := fun a ha =>
    hq (aux_mem_lem_2205 q ha)
  obtain ⟨b₁, hb₁⟩ := h_step_50003 b
  by_cases hgen : ∀ a ∈ T, O.valuation a = 1
  ·
    obtain ⟨hx, σ, h_step_31574⟩ := hT O hO hgen
    obtain ⟨b₀, hb₀⟩ := h_step_34180 b₁
    have hunit : ∀ i, (O.comap (algebraMap E K)).valuation (Y₀.x i) = 1 := fun i =>
      (AuxNs4143.comap_iff_of_ring_hom_lem_8 (algebraMap E K) O (Y₀.x i)).2 (hx i)
    refine aux_sym_4845 L E Y p b _ (fun i => Y₀.x (σ i)) hp hY htop h_step_206 ?_ ?_
    · intro P hP
      rw [AuxNs4143.comap_iff_of_ring_hom_lem_8, ← MvPolynomial.aeval_algebraMap_apply]
      exact h_step_31574 P hP
    · intro i
      refine ⟨Y₀.x (σ i) / Y₀.x b₀, hb₁ (hb₀ (aux_mem_lem_2109 Y₀ b₀ _)), Y₀.x 0 / Y₀.x b₀,
        hb₁ (hb₀ (aux_mem_lem_2109 Y₀ b₀ _)), ?_, ?_⟩
      · rw [map_div₀, hunit 0, hunit b₀, div_one]
      · have := Y₀.x_ne b₀
        rw [Y₀.x_zero]
        field_simp
  ·
    simp only [not_forall] at hgen
    obtain ⟨a, ha, hva⟩ := hgen
    have h_step_30401 : O ∈ {O : ValuationSubring K | AuxNs4105 X O ∧ ∃ a ∈ T, O.valuation a ≠ 1} :=
      ⟨hO, a, ha, hva⟩
    have h_step_31574 := hzf O (restriction L K E n p O hn hp aux_sym_2075 htop)
    refine aux_sym_4845 L E Y p b _ (aux_sym_8275 O) hp hY htop h_step_206 h_step_31574 fun i => ?_
    have hmem : aux_sym_8275 O i ∈ aux_sym_7292 := Finset.mem_biUnion.2
      ⟨O, hS.mem_toFinset.2 h_step_30401, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have hunit : (O.comap (algebraMap E K)).valuation (aux_sym_8275 O i) = 1 := by
      have := h_step_31574 (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
      rwa [MvPolynomial.aeval_X] at this
    rcases h_step_1081 b₁ _ hmem with h | h
    · exact ⟨aux_sym_8275 O i, hb₁ h, 1, one_mem _, map_one _, (div_one _).symm⟩
    · refine ⟨1, one_mem _, (aux_sym_8275 O i)⁻¹, hb₁ h, ?_, ?_⟩
      · rw [map_inv₀, hunit, inv_one]
      · rw [one_div, inv_inv]

end aux_sym_5167.AuxNs4562
