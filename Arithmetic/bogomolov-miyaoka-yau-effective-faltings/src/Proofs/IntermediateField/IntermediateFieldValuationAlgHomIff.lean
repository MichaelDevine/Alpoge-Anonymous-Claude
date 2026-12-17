import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem7
import Proofs.IntermediateField.IntermediateFieldNumberFieldAlgHom5

noncomputable section

namespace aux_sym_5167.AuxNs4562

open aux_sym_5167.V.aux_sym_956

namespace AuxNs1052

theorem aux_iff_lem_316 {L K : Type} [Field L] [Field K] [Algebra L K] (X : AuxNs400 L K)
    {p m : ℕ} (O : ValuationSubring K) (ω : PluriFormInternal L K p m) :
    (AuxNs4000.empty X).AuxNs19 O ω ↔ auxDef_11757 L p m (O : Set K) ω := by
  classical
  constructor
  · rintro ⟨t, c, z, aux_sym_5829, aux_sym_9320, hc, rfl⟩
    have hnone : ∀ a e i, aux_sym_5829 a e i = none := fun a e i => by
      rcases aux_sym_5829 a e i with _ | j
      · rfl
      · exact j.elim0
    have hz : ∀ a e i, O.valuation (z a e i) = 1 := fun a e i => by
      have h := aux_sym_9320 a e i
      rw [hnone] at h
      exact h
    have hc' : ∀ a, O.valuation (c a) ≤ 1 := fun a => by
      have h := hc a
      simpa [hnone, AuxNs4000.empty] using h
    refine ⟨t, fun a => c a / ∏ e, ∏ i, z a e i, z, fun a => ?_, fun a e i => ?_, rfl⟩
    · rw [SetLike.mem_coe, ← ValuationSubring.valuation_le_one_iff]
      simp [map_div₀, map_prod, hz, hc']
    · rw [SetLike.mem_coe, ← ValuationSubring.valuation_le_one_iff, hz]
  · rintro ⟨t, c, z, hc, hz, rfl⟩
    let z' : Fin t → Fin m → Fin p → K := fun a e i =>
      if O.valuation (z a e i) = 1 then z a e i else 1 + z a e i
    have hz' : ∀ a e i, O.valuation (z' a e i) = 1 := by
      intro a e i
      simp only [z']
      split_ifs with h
      · exact h
      · have hle : O.valuation (z a e i) ≤ 1 :=
          (ValuationSubring.valuation_le_one_iff _ _).2 (hz a e i)
        exact Valuation.map_one_add_of_lt _ (lt_of_le_of_ne hle h)
    have hD : ∀ a e, wedgeD_2 L p (z' a e) = wedgeD_2 L p (z a e) := by
      intro a e
      unfold wedgeD_2
      congr 1
      funext i
      simp only [z']
      split_ifs <;> simp
    have aux_sym_8036 : ∀ a, (∏ e, ∏ i, z' a e i) ≠ 0 := by
      intro a
      refine Finset.prod_ne_zero_iff.2 fun e _ => Finset.prod_ne_zero_iff.2 fun i _ => ?_
      intro h0
      have h1 := hz' a e i
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    have hc' : ∀ a, O.valuation (c a) ≤ 1 := fun a =>
      (ValuationSubring.valuation_le_one_iff _ _).2 (hc a)
    refine ⟨t, fun a => c a * ∏ e, ∏ i, z' a e i, z', fun _ _ _ => none, fun a e i => hz' a e i,
      fun a => ?_, ?_⟩
    · simp [AuxNs4000.empty, map_mul, map_prod, hz', hc']
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_div_assoc, div_self (aux_sym_8036 a), mul_one]
      simp only [hD]

theorem aux_eq_lem_12662 {L K : Type} [Field L] [Field K] [Algebra L K] (X : AuxNs400 L K) :
    ennrealNnrealISupDef (AuxNs4000.empty X) = 1 := by
  funext O
  simp [ennrealNnrealISupDef, AuxNs4000.empty]

theorem aux_lem_6573 (hP : auxDef_13270) {L K : Type} [Field L] [CharZero L] [Field K]
    [Algebra L K] (X : AuxNs400 L K) (n : ℕ) (hn : HasTrdeg2 L K n) (hX : auxDef_92 X) :
    auxDef_6863 (AuxNs4000.empty X) n := by
  refine ⟨hn, hX, fun j => j.elim0, fun b q hq => ?_⟩
  obtain ⟨z, hz⟩ := hP L K X n b q hn hX hq
  exact ⟨z, fun j => j.elim0, ⟨hz, fun j => j.elim0, fun j => j.elim0⟩⟩

theorem alg_hom_lt_of_intermediate_field_lem (h_step_45050 : auxDef_9117) (hP : auxDef_13270) (hT : auxDef_11861)
    (h_step_36524 : intermediateFieldDef_75) (h_step_45446 : auxDef_13646) (h_step_49761 : intermediateFieldDef_63) {L K : Type} [Field L]
    [CharZero L] [Field K] [Algebra L K] (X₀ : AuxNs400 L K) (E : IntermediateField L K)
    (hE : intermediateFieldDef_46 E) :
    ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
      IndependentRatios2 L p m (fun i => aux_decl_196 L m τ (f i)) ∧ ∀ i (O : ValuationSubring K),
        (∀ a : L, algebraMap L K a ∈ O) → auxDef_11757 L p m (O : Set K) (aux_decl_196 L m τ (f i)) := by
  obtain ⟨X, hX, -⟩ := h_step_45050 L K X₀
  obtain ⟨n, hn⟩ := hT L K ⟨X₀⟩
  have h_step_16059 := aux_lem_6573 hP X n hn hX
  have hB := h_step_36524 L K X E hE
  obtain ⟨h_step_7437, p, -, h_step_36968, -⟩ := id hB
  obtain ⟨m, τ, f, h_step_41530⟩ := ((h_step_49761 L K X (AuxNs4000.empty X) n h_step_16059).2 E p h_step_7437 h_step_36968).1 hB
  have hF := (h_step_45446 L K X (AuxNs4000.empty X) n p m _ _ h_step_16059).1 h_step_41530
  exact ⟨p, m, _, _, hF.1, hF.2.1, fun i O hO => (aux_iff_lem_316 X O _).1 (hF.2.2 i O hO)⟩

theorem intermediate_field_exists_of_alg_hom_lem (hR : intermediateFieldDef_7) (h_step_28516 : intermediateFieldDef_43) (aux_sym_9408 : aux_sym_10545)
    {L K : Type} [Field L] [CharZero L] [Field K] [Algebra L K] (X₀ : AuxNs400 L K) (p m : ℕ)
    (τ : Fin p → K) (f : Fin (p + 1) → K) (hp : 0 < p)
    (hind : IndependentRatios2 L p m (fun i => aux_decl_196 L m τ (f i)))
    (hreg : ∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) →
      auxDef_11757 L p m (O : Set K) (aux_decl_196 L m τ (f i))) :
    ∃ E : IntermediateField L K, intermediateFieldDef_66 E ∧ intermediateFieldDef_46 E := by
  have h_step_23817 : ∀ X : AuxNs400 L K, (AuxNs4000.empty X).algHomDef_213 m τ f := fun X =>
    ⟨hp, hind, fun i O hO => (aux_iff_lem_316 X O _).2 (hreg i O hO)⟩
  obtain ⟨E, τ₀, f₀, h_step_7437, hconn, hbasis, hτ, hf⟩ := aux_sym_9408 L K X₀ (AuxNs4000.empty X₀) p m τ f (h_step_23817 X₀)
  have e1 : (fun a => (τ₀ a : K)) = τ := funext hτ
  have e2 : (fun i => (f₀ i : K)) = f := funext hf
  refine ⟨E, hconn, h_step_7437, p, hp, ⟨τ₀, hbasis⟩, fun X' Y _ _ _ =>
    ⟨m, fun i => aux_decl_196 L m τ₀ (f₀ i), ?_, fun i => ?_⟩⟩
  · refine (hR L K E p m τ₀ f₀ hbasis.1).2 ?_
    have aux_sym_7858 : (fun i => aux_decl_196 L m (fun a => (τ₀ a : K)) (f₀ i : K)) =
        fun i => aux_decl_196 L m τ (f i) := by
      funext i
      rw [e1, hf]
    rw [aux_sym_7858]
    exact hind
  · have hF : (AuxNs4000.empty X').algHomDef_213 m (fun a => (τ₀ a : K)) (fun i => (f₀ i : K)) := by
      rw [e1, e2]
      exact h_step_23817 X'
    have h := h_step_28516 L K X' (AuxNs4000.empty X') p m E Y τ₀ f₀ ⟨τ₀, hbasis⟩ hF i
    rw [aux_eq_lem_12662] at h
    exact h

end AuxNs1052

open AuxNs1052 in
theorem AuxNs1052 : auxDef_2575 := by
  intro h_step_45050 hP hT hR h_step_28516 aux_sym_9408 h_step_36524 h_step_45446 h_step_49761 L K _ _ _ _ aux_sym_8036
  obtain ⟨X₀⟩ := aux_sym_8036
  have hA := fun E hE => alg_hom_lt_of_intermediate_field_lem h_step_45050 hP hT h_step_36524 h_step_45446 h_step_49761 X₀ E hE
  have hB := fun p m τ f hp hind hreg => intermediate_field_exists_of_alg_hom_lem hR h_step_28516 aux_sym_9408 X₀ p m τ f hp hind hreg
  refine ⟨⟨fun hs hF => ?_, fun h_step_27243 E _ hg => h_step_27243 (hA E hg)⟩, ⟨fun hs E hg => ?_, fun h E _ => h E⟩⟩
  · obtain ⟨p, m, τ, f, hp, hind, hreg⟩ := hF
    obtain ⟨E, hc, hg⟩ := hB p m τ f hp hind hreg
    exact hs E hc hg
  · obtain ⟨p, m, τ, f, hp, hind, hreg⟩ := hA E hg
    obtain ⟨E', hc, hg'⟩ := hB p m τ f hp hind hreg
    exact hs E' hc hg'

end aux_sym_5167.AuxNs4562
