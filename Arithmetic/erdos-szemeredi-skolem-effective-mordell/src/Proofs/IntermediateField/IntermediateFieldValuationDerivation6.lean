module
public import Proofs.IntermediateField.IntermediateFieldMvpolyLinIndepMem
public import Proofs.IntermediateField.IntermediateFieldValuationMvpolyLe2

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open Dual IntermediateField KaehlerDifferential
open scoped NNReal

namespace AuxNs1549

variable {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] {n : ℕ} (w : Valuation Ω ℝ≥0) (U : Fin n → Ω)

def AuxNs1362 (ω : Ω[Ω⁄aux_sym_7787]) : Prop :=
  ∃ c : Fin n → Ω, (∀ i, w (c i) ≤ 1) ∧ ω = ∑ i, c i • D aux_sym_7787 Ω (U i)

variable {w U}

theorem aux_lem_13488 : AuxNs1362 w U 0 := ⟨0, fun i => by simp, by simp⟩

theorem AuxNs1362.add {ω ω' : Ω[Ω⁄aux_sym_7787]} (h : AuxNs1362 w U ω) (h' : AuxNs1362 w U ω') : AuxNs1362 w U (ω + ω') := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  exact ⟨c + c', fun i => (w.map_add_le (hc i) (hc' i)), by simp [add_smul, Finset.sum_add_distrib]⟩

theorem AuxNs1362.smul {ω : Ω[Ω⁄aux_sym_7787]} (h : AuxNs1362 w U ω) {c : Ω} (hc : w c ≤ 1) : AuxNs1362 w U (c • ω) := by
  obtain ⟨c', hc', rfl⟩ := h
  refine ⟨fun i => c * c' i, fun i => ?_, ?_⟩
  · rw [map_mul]
    exact mul_le_one' hc (hc' i)
  · simp [Finset.smul_sum, smul_smul]

theorem AuxNs1362.aux_sym_191 {ω : Ω[Ω⁄aux_sym_7787]} (h : AuxNs1362 w U ω) : AuxNs1362 w U (-ω) := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨-c, fun i => by simpa using hc i, by simp [neg_smul, Finset.sum_neg_distrib]⟩

theorem sum_mem_of_finset_lem_37 {ι : Type} (s : Finset ι) {ω : ι → Ω[Ω⁄aux_sym_7787]} (h : ∀ i ∈ s, AuxNs1362 w U (ω i)) :
    AuxNs1362 w U (∑ i ∈ s, ω i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_13488
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem aux_lem_29937 (i : Fin n) : AuxNs1362 w U (D aux_sym_7787 Ω (U i)) := by
  refine ⟨Pi.single i 1, fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj
      simp
    · simp [Pi.single_apply, hj]
  · simp [Pi.single_apply]

variable (w U) in
def subringDef_11 : Subring Ω where
  carrier := {f | w f ≤ 1 ∧ AuxNs1362 w U (D aux_sym_7787 Ω f)}
  zero_mem' := ⟨by simp, by simpa using aux_lem_13488⟩
  one_mem' := ⟨by simp, by simpa using aux_lem_13488⟩
  add_mem' := fun ha hb => ⟨w.map_add_le ha.1 hb.1, by rw [map_add]; exact ha.2.add hb.2⟩
  mul_mem' := fun ha hb => ⟨by rw [map_mul]; exact mul_le_one' ha.1 hb.1, by
    rw [Derivation.leibniz]; exact (hb.2.smul ha.1).add (ha.2.smul hb.1)⟩
  neg_mem' := fun ha => ⟨by rw [Valuation.map_neg]; exact ha.1, by rw [map_neg]; exact ha.2.aux_sym_191⟩

theorem aux_mem_lem_247 {f b : Ω} (hf : w f ≤ 1) (hb : b ∈ subringDef_11 w U) (hb1 : w b = 1)
    (hfb : f * b ∈ subringDef_11 w U) : f ∈ subringDef_11 w U := by
  refine ⟨hf, ?_⟩
  have aux_sym_989 : b ≠ 0 := by
    rintro rfl
    simp at hb1
  have hD : D aux_sym_7787 Ω f = b⁻¹ • (D aux_sym_7787 Ω (f * b) - f • D aux_sym_7787 Ω b) := by
    rw [Derivation.leibniz, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ aux_sym_989, one_smul]
  rw [hD, sub_eq_add_neg]
  exact (hfb.2.add (hb.2.smul hf).aux_sym_191).smul (by rw [map_inv₀, hb1, inv_one])

theorem aux_mem_lem_23 {F : Type} [Field F] [Algebra aux_sym_7787 F] {g : ℕ} (a : F →ₐ[aux_sym_7787] Ω) {T : Fin g → F}
    (hT : AuxNs564 (aux_sym_6637 w a) T) (e : Fin g → Fin n) (he : ∀ i, U (e i) = a (T i)) {x : F}
    (hx : w (a x) ≤ 1) : a x ∈ subringDef_11 w U := by
  refine ⟨hx, ?_⟩
  obtain ⟨c, hc, hD⟩ := hT.span x hx
  letI : Algebra F Ω := (a : F →+* Ω).toAlgebra
  haveI : IsScalarTower aux_sym_7787 F Ω := IsScalarTower.of_algebraMap_eq fun r => (a.commutes r).symm
  have aux_sym_5060 := congrArg (KaehlerDifferential.map aux_sym_7787 aux_sym_7787 F Ω) hD
  rw [KaehlerDifferential.map_D, map_sum] at aux_sym_5060
  have hx' : algebraMap F Ω x = a x := rfl
  rw [hx'] at aux_sym_5060
  rw [aux_sym_5060]
  refine sum_mem_of_finset_lem_37 _ fun i _ => ?_
  rw [LinearMap.map_smul, KaehlerDifferential.map_D, ← algebraMap_smul Ω (c i)]
  have hTi : algebraMap F Ω (T i) = U (e i) := (he i).symm
  rw [hTi]
  exact (aux_lem_29937 (e i)).smul (hc i)

theorem aux_lem_7872 (hA : algHomDef_130) (hB : auxDef_3781) : auxDef_11987 := by
  intro facts _ h_step_11989 _ h_step_21189
  intro F E Ω _ _ _ _ _ _ a b s w hw g g' T T' aux_sym_8200 h_step_12597 hT hT'
  constructor
  · intro h_step_31574
    have h_step_43002 := (h_step_21189 F E Ω a b s w hw g aux_sym_8200 ⟨T, hT⟩ h_step_31574).1
    set U := Fin.append (a ∘ T) (b ∘ T')
    have hsub : Subring.closure (a '' {x | w (a x) ≤ 1} ∪ b '' {x | w (b x) ≤ 1}) ≤ subringDef_11 w U := by
      rw [Subring.closure_le]
      rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact aux_mem_lem_23 a hT.frame (Fin.castAdd g') (fun i => by simp [U, Fin.append_left]) hx
      · exact aux_mem_lem_23 b hT'.frame (Fin.natAdd g) (fun i => by simp [U, Fin.append_right]) hy
    refine ⟨hA F E Ω a b g g' T T' aux_sym_8200 hT.frame.basis hT'.frame.basis, fun i => ?_, fun f hf => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa [U, Fin.append_left] using hT.frame.mem i
      · simpa [U, Fin.append_right] using hT'.frame.mem i
    · obtain ⟨α, hα, β, hβ, h_step_10953, hfb⟩ := h_step_43002 f (Set.mem_univ f) hf
      exact (aux_mem_lem_247 hf (hsub hβ) h_step_10953 (hfb ▸ hsub hα)).2
  · intro hframe
    have hG := facts.aux_sym_3934 Ω s w (g + g') _ h_step_12597 hframe
    exact h_step_11989 F E Ω a b s w hw g T ⟨T, hT⟩ (hB F E Ω a b s w hw g g' T T' hT' hG)

end AuxNs1549

public theorem aux_lem_19966 : auxDef_11987 := AuxNs1549.aux_lem_7872 AuxNs1549.aux_lem_17388 aux_lem_18371

end aux_sym_5167.aux_sym_6953.AuxNs4104
