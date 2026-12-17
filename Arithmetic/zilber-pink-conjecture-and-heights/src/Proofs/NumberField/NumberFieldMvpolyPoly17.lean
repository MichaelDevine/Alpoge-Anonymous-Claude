import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation3
import Proofs.General.AuxLemmas248
import Proofs.General.AuxLemmas317

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392

noncomputable section

def numberFieldPolyFinrankDef_15 : Prop :=
  ∀ (l : ℂ) (Λ : AuxNs420 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.aux_sym_3081 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
    Height.logHeight (aux_sym_7047 l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ aux_sym_284 l1 Λ.N →
    1000 * (Module.finrank ℚ K1 : ℝ) * aux_sym_284 l1 Λ.N ≤ ℓ → 46000 ≤ ℓ →
    (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n) →
      Λ.N ≤ (144 * aux_sym_4818 ℓ) ^ 6 ∧ Λ.N ≤ ℓ ^ 90

def numberFieldPolyFinrankDef_60 : Prop :=
  ∀ (l : ℂ) (Λ : AuxNs420 l) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.aux_sym_3081 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
    Height.logHeight (aux_sym_7047 l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ aux_sym_284 l1 Λ.N →
    46000 ≤ logDef_26 (Module.finrank ℚ K1) (aux_decl_372 l1) Λ.N →
    (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n) →
      Λ.N ≤ (144 * aux_sym_4818 (logDef_26 (Module.finrank ℚ K1) (aux_decl_372 l1) Λ.N)) ^ 6 ∧
        Λ.N ≤ logDef_26 (Module.finrank ℚ K1) (aux_decl_372 l1) Λ.N ^ 90

namespace NumberFieldMvpolyNs4

theorem mvpoly_complex_ne_zero_lem_9 (F : MvPolynomial (Fin 4) ℤ) (D : ℕ) (hF : F ≠ 0)
    (hD : ∀ i, F.degreeOf i < D) :
    MvPolynomial.map (Int.castRingHom ℂ) F ≠ 0 ∧
      ∀ i, (MvPolynomial.map (Int.castRingHom ℂ) F).degreeOf i < D := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  refine ⟨?_, fun i => ?_⟩
  · intro h_step_51736
    apply hF
    apply MvPolynomial.map_injective _ hinj
    rw [h_step_51736, map_zero]
  · classical
    rw [MvPolynomial.degreeOf_def, MvPolynomial.degrees_map_of_injective _ hinj,
      ← MvPolynomial.degreeOf_def]
    exact hD i

end NumberFieldMvpolyNs4

theorem aux_lem_13378 : numberFieldPolyFinrankDef_15 := by
  intro l Λ ℓ K1 _ _ ι l1 r hι hg hh h_step_47870 h_step_44469 hβ
  obtain ⟨F, hF0, h_step_55963, h_step_34492⟩ := aux_lem_24580 l Λ ℓ K1 ι l1 r hι hg hh h_step_47870 h_step_44469
  obtain ⟨h_step_41509, h_step_43943⟩ := NumberFieldMvpolyNs4.mvpoly_complex_ne_zero_lem_9 F (aux_sym_4818 ℓ) hF0 h_step_55963
  have h1 : Λ.N ≤ (144 * aux_sym_4818 ℓ) ^ 6 :=
    aux_lem_6744 l Λ (aux_sym_4818 ℓ) (aux_sym_5232 ℓ) (aux_lt_lem_386 ℓ (by omega)) _ h_step_41509 h_step_43943 h_step_34492 hβ
  exact ⟨h1, h1.trans (aux_le_lem_111 ℓ (by omega))⟩

theorem aux_lem_3798 : numberFieldPolyFinrankDef_60 := by
  intro l Λ K1 _ _ ι l1 r hι hg hh h_step_44469 hβ
  refine aux_lem_13378 l Λ _ K1 ι l1 r hι hg hh ?_ h_step_44469 hβ
  have hd : (0 : ℝ) ≤ (Module.finrank ℚ K1 : ℝ) := Nat.cast_nonneg _
  have hc : 36000 * (Module.finrank ℚ K1 : ℝ) * aux_sym_284 l1 Λ.N ≤
      (logDef_26 (Module.finrank ℚ K1) (aux_decl_372 l1) Λ.N : ℝ) := Nat.le_ceil _
  rcases le_total 0 (aux_sym_284 l1 Λ.N) with hp | hn
  · nlinarith [mul_nonneg hd hp]
  · have : (Module.finrank ℚ K1 : ℝ) * aux_sym_284 l1 Λ.N ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd hn
    have hz : (0 : ℝ) ≤ (logDef_26 (Module.finrank ℚ K1) (aux_decl_372 l1) Λ.N : ℝ) := Nat.cast_nonneg _
    nlinarith

end

end aux_sym_8266.aux_sym_6392
