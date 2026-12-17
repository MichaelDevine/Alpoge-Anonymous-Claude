module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace18

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

namespace AuxNs5877

variable {F : Type} [Field F] [CharZero F] (E : IntermediateField ℚ F)

def auxDef_10170 (x : Fin 2 → E) : Fin 2 → F := fun i => (x i : F)

lemma aux_ne_zero_lem_854 {x : Fin 2 → E} (hx : x ≠ 0) : auxDef_10170 E x ≠ 0 := by
  intro h0
  apply hx
  funext i
  have := congrFun h0 i
  simpa [auxDef_10170] using this

lemma aux_eq_lem_8968 (a : E) (x : Fin 2 → E) : auxDef_10170 E (a • x) = (a : F) • auxDef_10170 E x := by
  funext i
  simp [auxDef_10170]

def auxDef_6941 (Q : Projectivization E (Fin 2 → E)) : Projectivization F (Fin 2 → F) :=
  Projectivization.mk F (auxDef_10170 E Q.rep) (aux_ne_zero_lem_854 E Q.rep_nonzero)

lemma aux_eq_lem_14748 (x : Fin 2 → E) (hx : x ≠ 0) :
    auxDef_6941 E (Projectivization.mk E x hx) = Projectivization.mk F (auxDef_10170 E x) (aux_ne_zero_lem_854 E hx) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep E x hx
  unfold auxDef_6941
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨((a : E) : F), by rw [← ha, Units.smul_def, aux_eq_lem_8968]⟩

end AuxNs5877

open AuxNs5877 in
theorem aux_lem_15233 : AuxNs5877 := by
  intro h_step_33053 h_step_53304 F _ _ E δ f h c hc hf hE B hB
  have key : ∀ (x : Fin 2 → E) (hx : x ≠ 0), f.auxDef_7416 (auxDef_10170 E x) →
      Projectivization.mk F (auxDef_10170 E x) (aux_ne_zero_lem_854 E hx) ∈
        auxDef_6941 E '' {Q : Projectivization E (Fin 2 → E) | h.auxDef_7416 Q.rep} := by
    intro x hx hfx
    refine ⟨Projectivization.mk E x hx, ?_, aux_eq_lem_14748 E x hx⟩
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep E x hx
    show h.auxDef_7416 (Projectivization.mk E x hx).rep
    rw [← ha, Units.smul_def, h_step_53304 _ _ h _ _ a.ne_zero, h_step_33053 F E δ f h c hc hf x]
    exact hfx
  have hsub : {P : Projectivization F (Fin 2 → F) | f.auxDef_7416 P.rep} ⊆
      auxDef_6941 E '' {Q : Projectivization E (Fin 2 → E) | h.auxDef_7416 Q.rep} := by
    intro P hP
    have hP' : f.auxDef_7416 P.rep := hP
    have hr := P.rep_nonzero
    by_cases h1 : P.rep 1 = 0
    · have h0 : P.rep 0 ≠ 0 := by
        intro h0
        apply hr
        funext i
        fin_cases i <;> simp [h0, h1]
      have aux_sym_6589 : P.rep = P.rep 0 • ![(1 : F), 0] := by
        funext i
        fin_cases i <;> simp [h1]
      have hx : (![1, 0] : Fin 2 → E) ≠ 0 := fun h0 => one_ne_zero (congrFun h0 0)
      have hc' : auxDef_10170 E ![1, 0] = ![(1 : F), 0] := by
        funext i
        fin_cases i <;> simp [auxDef_10170]
      have hfx : f.auxDef_7416 (auxDef_10170 E ![1, 0]) := by
        rw [hc', ← h_step_53304 _ _ f _ _ h0, ← aux_sym_6589]
        exact hP'
      convert key _ hx hfx using 1
      rw [← Projectivization.mk_rep P, Projectivization.mk_eq_mk_iff']
      exact ⟨P.rep 0, by rw [hc', ← aux_sym_6589]⟩
    · set t := P.rep 0 / P.rep 1 with ht
      have aux_sym_6589 : P.rep = P.rep 1 • ![t, 1] := by
        funext i
        fin_cases i <;> simp [ht, mul_div_cancel₀ _ h1]
      have htp : f.auxDef_7416 ![t, 1] := by
        rw [← h_step_53304 _ _ f _ _ h1, ← aux_sym_6589]
        exact hP'
      have h_step_1203 := hE t htp
      have hx : (![⟨t, h_step_1203⟩, 1] : Fin 2 → E) ≠ 0 := fun h0 => one_ne_zero (congrFun h0 1)
      have hc' : auxDef_10170 E ![⟨t, h_step_1203⟩, 1] = ![t, 1] := by
        funext i
        fin_cases i <;> simp [auxDef_10170]
      have hfx : f.auxDef_7416 (auxDef_10170 E ![⟨t, h_step_1203⟩, 1]) := by
        rw [hc']
        exact htp
      convert key _ hx hfx using 1
      rw [← Projectivization.mk_rep P, Projectivization.mk_eq_mk_iff']
      exact ⟨P.rep 1, by rw [hc', ← aux_sym_6589]⟩
  calc {P : Projectivization F (Fin 2 → F) | f.auxDef_7416 P.rep}.encard
      ≤ (auxDef_6941 E '' {Q : Projectivization E (Fin 2 → E) | h.auxDef_7416 Q.rep}).encard :=
        Set.encard_le_encard hsub
    _ ≤ {Q : Projectivization E (Fin 2 → E) | h.auxDef_7416 Q.rep}.encard := Set.encard_image_le _ _
    _ ≤ B := hB

end aux_sym_5167.AuxNs1607
