import Mathlib
import Proofs.Weierstrass.WeierstrassGaloisNumberFieldEq
import Proofs.Weierstrass.WeierstrassNumberFieldPlaceLe2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.F.AuxNs5033

open NumberField IsDedekindDomain

noncomputable section

theorem finrank_eq_of_ring_hom_lem_4 {E L : Type} [Field E] [Field L] [CharZero E] [CharZero L]
    (f : E →+* L) : Module.finrank ℚ f.toRatAlgHom.fieldRange = Module.finrank ℚ E :=
  ((AlgEquiv.ofInjectiveField f.toRatAlgHom).toLinearEquiv.finrank_eq).symm

theorem finrank_le_of_number_field_ring_hom_lem_7 {E L : Type} [Field E] [Field L] [NumberField E] [CharZero L]
    (ι τ : E →+* L) : Module.finrank ℚ (AuxStruct24 ι τ) ≤ Module.finrank ℚ E ^ 2 := by
  have h := IntermediateField.finrank_sup_le ι.toRatAlgHom.fieldRange τ.toRatAlgHom.fieldRange
  rw [finrank_eq_of_ring_hom_lem_4, finrank_eq_of_ring_hom_lem_4] at h
  unfold AuxStruct24
  rw [sq]
  exact h

theorem eq_of_ring_hom_lem_289 {E F : Type} [Field E] [Field F] (φ : E →+* F) (y : Fin 5 → E) :
    (fun i => φ (G.aux_sym_3975 y i)) = G.aux_sym_3975 (fun i => φ (y i)) := by
  funext i
  fin_cases i <;> simp [G.aux_sym_3975]

theorem aux_ne_zero_lem_517 {E : Type} [Field E] (y : Fin 5 → E) : G.aux_sym_3975 y ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [G.aux_sym_3975] at this

theorem aux_le_lem_9020 (h_step_48495 : Core.Core) (h_step_36796 : G.numberFieldDef_183) (h_step_45233 : G.numberFieldRingHomDef_11)
    {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] (ι τ : E →+* L)
    (aux_sym_3129 : Fin 5 → E) (h_step_52168 : aux_sym_8606 aux_sym_3129) (ht : τ (aux_sym_3129 0) ≠ ι (aux_sym_3129 0)) (aux_sym_5781 : ℕ) (h_step_15953 : 1024 ≤ aux_sym_5781)
    (hh : ¬ aux_decl_372 (aux_sym_3129 0) ≤ (Core.aux_sym_2850 aux_sym_5781 : ℝ)) (h_step_38439 : ¬ Core.AuxNs3273 aux_sym_3129 (Core.aux_sym_2850 aux_sym_5781)) (h_step_14586 : ℝ)
    (hB : Height.logHeight (G.aux_sym_3975 aux_sym_3129) / (Module.finrank ℚ E : ℝ) ≤ h_step_14586)
    (P : Finset ℕ) (aux_sym_6643 : ℕ → HeightOneSpectrum (𝓞 (AuxStruct24 ι τ))) (hinj : Set.InjOn aux_sym_6643 P)
    (aux_sym_5417 : ∀ p ∈ P, Real.log p ≤
      Real.log (Core.numberFieldDef_19 (aux_sym_6643 p) (AuxStruct24.right ι τ (aux_sym_3129 0) - AuxStruct24.left ι τ (aux_sym_3129 0)))⁻¹)
    (hT : ∀ p ∈ P, ∀ k ≤ Core.aux_sym_2850 aux_sym_5781,
      Core.AuxNs272 (aux_sym_6643 p) (fun i => AuxStruct24.left ι τ (aux_sym_3129 i)) (fun i => AuxStruct24.right ι τ (aux_sym_3129 i)) k) :
    ∑ p ∈ P, Real.log p ≤
      (Module.finrank ℚ (AuxStruct24 ι τ) : ℝ) * (2 * h_step_14586 / aux_sym_5781 + (Core.aux_sym_2850 aux_sym_5781 : ℝ)) := by
  classical
  set aux_sym_7006 : Fin 5 → AuxStruct24 ι τ := fun i => AuxStruct24.left ι τ (aux_sym_3129 i) with aux_sym_8175
  set h_step_18979 : Fin 5 → AuxStruct24 ι τ := fun i => AuxStruct24.right ι τ (aux_sym_3129 i) with h_step_37999
  have gy : aux_sym_8606 aux_sym_7006 := (h_step_45233 E (AuxStruct24 ι τ) (AuxStruct24.left ι τ) aux_sym_3129 0).1.mpr h_step_52168
  have aux_sym_5088 : aux_sym_8606 h_step_18979 := (h_step_45233 E (AuxStruct24 ι τ) (AuxStruct24.right ι τ) aux_sym_3129 0).1.mpr h_step_52168
  have ht' : h_step_18979 0 - aux_sym_7006 0 ≠ 0 := by
    intro h0
    apply ht
    have := congrArg Subtype.val (sub_eq_zero.mp h0)
    exact this
  have h_step_23571 : (0 : ℝ) < Module.finrank ℚ (AuxStruct24 ι τ) := by exact_mod_cast Module.finrank_pos
  have h_step_9963 : (0 : ℝ) < Module.finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have hK : (0 : ℝ) < aux_sym_5781 := by exact_mod_cast (show (0 : ℕ) < aux_sym_5781 by omega)
  rcases h_step_48495 (AuxStruct24 ι τ) aux_sym_7006 h_step_18979 gy aux_sym_5088 ht' aux_sym_5781 h_step_15953 with h1 | h1 | h1
  · exfalso; apply hh
    rwa [show aux_sym_7006 0 = AuxStruct24.left ι τ (aux_sym_3129 0) from rfl, aux_sym_8266.G.aux_lem_33105] at h1
  · exfalso; exact h_step_38439 ((h_step_45233 E (AuxStruct24 ι τ) (AuxStruct24.left ι τ) aux_sym_3129 _).2.mp h1)
  · have hS := h1 (P.image aux_sym_6643) (by
      intro w hw k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
      exact hT p hp k hk)
    have h_step_40754 := aux_sym_8266.G.aux_lem_7585 E (AuxStruct24 ι τ) (AuxStruct24.left ι τ) (Fin 6) (G.aux_sym_3975 aux_sym_3129) (aux_ne_zero_lem_517 aux_sym_3129)
    have hq3 := aux_sym_8266.G.aux_lem_7585 E (AuxStruct24 ι τ) (AuxStruct24.right ι τ) (Fin 6) (G.aux_sym_3975 aux_sym_3129) (aux_ne_zero_lem_517 aux_sym_3129)
    rw [eq_of_ring_hom_lem_289] at h_step_40754 hq3
    have h4 := h_step_36796 (AuxStruct24 ι τ) aux_sym_7006 h_step_18979
    have aux_sym_6589 : Height.logHeight (Core.aux_sym_3542 aux_sym_7006 h_step_18979) / (Module.finrank ℚ (AuxStruct24 ι τ) : ℝ) ≤ 2 * h_step_14586 := by
      rw [div_le_iff₀ h_step_23571]
      have e1 : Height.logHeight (G.aux_sym_3975 aux_sym_7006) =
          Height.logHeight (G.aux_sym_3975 aux_sym_3129) / (Module.finrank ℚ E : ℝ) * Module.finrank ℚ (AuxStruct24 ι τ) := by
        rw [← h_step_40754, div_mul_cancel₀ _ h_step_23571.ne']
      have e2 : Height.logHeight (G.aux_sym_3975 h_step_18979) =
          Height.logHeight (G.aux_sym_3975 aux_sym_3129) / (Module.finrank ℚ E : ℝ) * Module.finrank ℚ (AuxStruct24 ι τ) := by
        rw [← hq3, div_mul_cancel₀ _ h_step_23571.ne']
      nlinarith
    have hsum : ∑ p ∈ P, Real.log p ≤ ∑ w ∈ P.image aux_sym_6643, Real.log (Core.numberFieldDef_19 w (h_step_18979 0 - aux_sym_7006 0))⁻¹ := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_le_sum aux_sym_5417
    rw [← Finset.sum_div] at hS
    rw [div_le_iff₀ h_step_23571] at hS
    have : Height.logHeight (Core.aux_sym_3542 aux_sym_7006 h_step_18979) / (Module.finrank ℚ (AuxStruct24 ι τ) : ℝ) / (aux_sym_5781 : ℝ) ≤
        2 * h_step_14586 / aux_sym_5781 := div_le_div_of_nonneg_right aux_sym_6589 hK.le
    nlinarith

theorem sum_le_of_finset_lem_77 {Z : Type} [DecidableEq Z] (Ps : Finset ℕ) (g : ℕ → Z) (D : ℕ)
    (hD : (Ps.image g).card ≤ D) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ z ∈ Ps.image g, ∑ p ∈ Ps with g p = z, Real.log p ≤ B) :
    ∑ p ∈ Ps, Real.log p ≤ D * B := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Ps.image g) (g := g)
    (fun p hp => Finset.mem_image_of_mem g hp)]
  calc _ ≤ ∑ _z ∈ Ps.image g, B := Finset.sum_le_sum hB
    _ = (Ps.image g).card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ D * B := by
      apply mul_le_mul_of_nonneg_right _ hB0
      exact_mod_cast hD

section h_step_11404

variable {F : Type} [Field F] [NumberField F]

theorem aux_le_lem_7523 (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.numberFieldDef_19 w (a + b) ≤ max (Core.numberFieldDef_19 w a) (Core.numberFieldDef_19 w b) := by
  rw [AuxNs2877.place_eq_lem_8, AuxNs2877.place_eq_lem_8, AuxNs2877.place_eq_lem_8]
  exact FinitePlace.add_le _ _ _

theorem aux_eq_lem_3973 (w : HeightOneSpectrum (𝓞 F)) (a : F) : Core.numberFieldDef_19 w (-a) = Core.numberFieldDef_19 w a :=
  AbsoluteValue.map_neg _ a

theorem aux_eq_lem_5695 (w : HeightOneSpectrum (𝓞 F)) {a b : F} (hb : Core.numberFieldDef_19 w b = 1)
    (hab : Core.numberFieldDef_19 w (a - b) < 1) : Core.numberFieldDef_19 w a = 1 := by
  have h1 : Core.numberFieldDef_19 w a ≤ 1 := by
    have := aux_le_lem_7523 w (a - b) b
    rw [sub_add_cancel, hb] at this
    exact this.trans (max_le hab.le le_rfl)
  have h2 : 1 ≤ Core.numberFieldDef_19 w a := by
    have := aux_le_lem_7523 w (-(a - b)) a
    rw [neg_sub, sub_add_cancel, hb] at this
    have hba : Core.numberFieldDef_19 w (b - a) < 1 := by rw [← neg_sub, aux_eq_lem_3973]; exact hab
    rcases le_max_iff.mp this with h | h
    · exact absurd h (not_le.mpr hba)
    · exact h
  exact le_antisymm h1 h2

end h_step_11404

end

end aux_sym_8266.F.AuxNs5033
