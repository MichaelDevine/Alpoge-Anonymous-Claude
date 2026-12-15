module
public import Proofs.ArtinGalois.CoreArithmeticNs2408SuppProdMem
public import Proofs.ArtinGalois.CoreArithmeticNs2408ArtinGaloisLePart2

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open Dual IntermediateField KaehlerDifferential
open scoped NNReal

namespace ArtinGaloisNs626

variable {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] {n : ℕ} (w : Valuation Ω ℝ≥0) (U : Fin n → Ω)

def ArtinGaloisNs544 (ω : Ω[Ω⁄ArtinGaloisStruct462]) : Prop :=
  ∃ c : Fin n → Ω, (∀ i, w (c i) ≤ 1) ∧ ω = ∑ i, c i • D ArtinGaloisStruct462 Ω (U i)

variable {w U}

theorem witt_sum_mem_lem : ArtinGaloisNs544 w U 0 := ⟨0, fun i => by simp, by simp⟩

theorem ArtinGaloisNs544.add {ω ω' : Ω[Ω⁄ArtinGaloisStruct462]} (h : ArtinGaloisNs544 w U ω) (h' : ArtinGaloisNs544 w U ω') : ArtinGaloisNs544 w U (ω + ω') := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  exact ⟨c + c', fun i => (w.map_add_le (hc i) (hc' i)), by simp [add_smul, Finset.sum_add_distrib]⟩

theorem ArtinGaloisNs544.smul {ω : Ω[Ω⁄ArtinGaloisStruct462]} (h : ArtinGaloisNs544 w U ω) {c : Ω} (hc : w c ≤ 1) : ArtinGaloisNs544 w U (c • ω) := by
  obtain ⟨c', hc', rfl⟩ := h
  refine ⟨fun i => c * c' i, fun i => ?_, ?_⟩
  · rw [map_mul]
    exact mul_le_one' hc (hc' i)
  · simp [Finset.smul_sum, smul_smul]

theorem ArtinGaloisNs544.mvpoly_poly_eq_lem_14 {ω : Ω[Ω⁄ArtinGaloisStruct462]} (h : ArtinGaloisNs544 w U ω) : ArtinGaloisNs544 w U (-ω) := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨-c, fun i => by simpa using hc i, by simp [neg_smul, Finset.sum_neg_distrib]⟩

theorem sum_mem_of_witt_lem_4 {ι : Type} (s : Finset ι) {ω : ι → Ω[Ω⁄ArtinGaloisStruct462]} (h : ∀ i ∈ s, ArtinGaloisNs544 w U (ω i)) :
    ArtinGaloisNs544 w U (∑ i ∈ s, ω i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_sum_mem_lem
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem artin_galois_eq_lem_9478 (i : Fin n) : ArtinGaloisNs544 w U (D ArtinGaloisStruct462 Ω (U i)) := by
  refine ⟨Pi.single i 1, fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj
      simp
    · simp [Pi.single_apply, hj]
  · simp [Pi.single_apply]

variable (w U) in
def artinGaloisDef_430 : Subring Ω where
  carrier := {f | w f ≤ 1 ∧ ArtinGaloisNs544 w U (D ArtinGaloisStruct462 Ω f)}
  zero_mem' := ⟨by simp, by simpa using witt_sum_mem_lem⟩
  one_mem' := ⟨by simp, by simpa using witt_sum_mem_lem⟩
  add_mem' := fun ha hb => ⟨w.map_add_le ha.1 hb.1, by rw [map_add]; exact ha.2.add hb.2⟩
  mul_mem' := fun ha hb => ⟨by rw [map_mul]; exact mul_le_one' ha.1 hb.1, by
    rw [Derivation.leibniz]; exact (hb.2.smul ha.1).add (ha.2.smul hb.1)⟩
  neg_mem' := fun ha => ⟨by rw [Valuation.map_neg]; exact ha.1, by rw [map_neg]; exact ha.2.mvpoly_poly_eq_lem_14⟩

theorem artin_galois_mem_lem_132 {f b : Ω} (hf : w f ≤ 1) (hb : b ∈ artinGaloisDef_430 w U) (hb1 : w b = 1)
    (hfb : f * b ∈ artinGaloisDef_430 w U) : f ∈ artinGaloisDef_430 w U := by
  refine ⟨hf, ?_⟩
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by
    rintro rfl
    simp at hb1
  have hD : D ArtinGaloisStruct462 Ω f = b⁻¹ • (D ArtinGaloisStruct462 Ω (f * b) - f • D ArtinGaloisStruct462 Ω b) := by
    rw [Derivation.leibniz, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ polynomial_rings_eq_lem_496, one_smul]
  rw [hD, sub_eq_add_neg]
  exact (hfb.2.add (hb.2.smul hf).mvpoly_poly_eq_lem_14).smul (by rw [map_inv₀, hb1, inv_one])

theorem matrix_linear_mem_of_mvpoly_poly_lem {F : Type} [Field F] [Algebra ArtinGaloisStruct462 F] {g : ℕ} (a : F →ₐ[ArtinGaloisStruct462] Ω) {T : Fin g → F}
    (hT : IsFrame (mvpolyPolyDerivDef_50 w a) T) (e : Fin g → Fin n) (he : ∀ i, U (e i) = a (T i)) {x : F}
    (hx : w (a x) ≤ 1) : a x ∈ artinGaloisDef_430 w U := by
  refine ⟨hx, ?_⟩
  obtain ⟨c, hc, hD⟩ := hT.span x hx
  letI : Algebra F Ω := (a : F →+* Ω).toAlgebra
  haveI : IsScalarTower ArtinGaloisStruct462 F Ω := IsScalarTower.of_algebraMap_eq fun r => (a.commutes r).symm
  have mvpoly_poly_coeff_eq_lem_106 := congrArg (KaehlerDifferential.map ArtinGaloisStruct462 ArtinGaloisStruct462 F Ω) hD
  rw [KaehlerDifferential.map_D, map_sum] at mvpoly_poly_coeff_eq_lem_106
  have hx' : algebraMap F Ω x = a x := rfl
  rw [hx'] at mvpoly_poly_coeff_eq_lem_106
  rw [mvpoly_poly_coeff_eq_lem_106]
  refine sum_mem_of_witt_lem_4 _ fun i _ => ?_
  rw [LinearMap.map_smul, KaehlerDifferential.map_D, ← algebraMap_smul Ω (c i)]
  have hTi : algebraMap F Ω (T i) = U (e i) := (he i).symm
  rw [hTi]
  exact (artin_galois_eq_lem_9478 (e i)).smul (hc i)

theorem artin_galois_eq_lem_2428 (hA : ArtinGaloisStruct306) (hB : IsArtinGaloisEqPred622) : IsCoreArithmeticEqPred2546 := by
  intro facts _ h_step_hyp_13586 _ h_step_hyp_23912
  intro F E Ω _ _ _ _ _ _ a b s w hw g g' T T' mvpoly_poly_tot_deg_le_lem_206 h_step_hyp_14294 hT hT'
  constructor
  · intro h_supp_mem_hyp_54
    have h_eq_hyp_7502 := (h_step_hyp_23912 F E Ω a b s w hw g mvpoly_poly_tot_deg_le_lem_206 ⟨T, hT⟩ h_supp_mem_hyp_54).1
    set U := Fin.append (a ∘ T) (b ∘ T')
    have hsub : Subring.closure (a '' {x | w (a x) ≤ 1} ∪ b '' {x | w (b x) ≤ 1}) ≤ artinGaloisDef_430 w U := by
      rw [Subring.closure_le]
      rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact matrix_linear_mem_of_mvpoly_poly_lem a hT.frame (Fin.castAdd g') (fun i => by simp [U, Fin.append_left]) hx
      · exact matrix_linear_mem_of_mvpoly_poly_lem b hT'.frame (Fin.natAdd g) (fun i => by simp [U, Fin.append_right]) hy
    refine ⟨hA F E Ω a b g g' T T' mvpoly_poly_tot_deg_le_lem_206 hT.frame.basis hT'.frame.basis, fun i => ?_, fun f hf => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa [U, Fin.append_left] using hT.frame.mem i
      · simpa [U, Fin.append_right] using hT'.frame.mem i
    · obtain ⟨α, hα, β, hβ, h_le_hyp_2972, hfb⟩ := h_eq_hyp_7502 f (Set.mem_univ f) hf
      exact (artin_galois_mem_lem_132 hf (hsub hβ) h_le_hyp_2972 (hfb ▸ hsub hα)).2
  · intro hframe
    have hG := facts.core_arithmetic_eq_lem_8938 Ω s w (g + g') _ h_step_hyp_14294 hframe
    exact h_step_hyp_13586 F E Ω a b s w hw g T ⟨T, hT⟩ (hB F E Ω a b s w hw g g' T T' hT' hG)

end ArtinGaloisNs626

public theorem artin_galois_eq_lem_6256 : IsCoreArithmeticEqPred2546 := ArtinGaloisNs626.artin_galois_eq_lem_2428 ArtinGaloisNs626.artin_galois_eq_lem_5430 artin_galois_eq_lem_5740

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
