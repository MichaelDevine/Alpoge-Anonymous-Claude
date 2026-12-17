import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.Weierstrass.WeierstrassNumberFieldFinrank5
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation3
import Proofs.Weierstrass.WeierstrassNumberFieldPoly4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.WeierstrassIntermediateFieldNs7

noncomputable section

def weierstrassNumberFieldPolyDef_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (l : AlgebraicClosure K), weierstrassDef_63 W l → weierstrassAlgHomDef_3 W N → 1 ≤ N →
      ∃ (ι : AlgebraicClosure K →+* ℂ) (Λ : AuxNs420 (ι l)), Λ.N = N ∧
        ∃ (K1 : Type) (_ : Field K1) (_ : NumberField K1) (h_step_47526 : K1 →+* ℂ) (l1 : K1)
          (r : Fin 3 → K1), h_step_47526 l1 = ι l ∧
          Λ.aux_sym_3081 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (h_step_47526 (r i))) ∧
          Module.finrank ℚ K1 ≤ 36 * Module.finrank ℚ K

def ringHomDef_75 : Prop :=
  ∀ (F E : Type) [Field F] [CharZero F] [Field E] [CharZero E] (φ : F →+* E) (x : F),
    aux_decl_372 (φ x) = aux_decl_372 x

def numberFieldPolyFinrankDef_25 : Prop :=
  ∀ (l : ℂ) (Λ : AuxNs420 l) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.aux_sym_3081 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
      Height.logHeight (aux_sym_7047 l1 r) / (Module.finrank ℚ K1 : ℝ) ≤
        3 * aux_decl_372 l1 + 13 * Real.log (Λ.N : ℝ) + 143 / 10

def auxDef_13375 : Prop := auxDef_1718 → complexDef_390 → U.aux_sym_3476 → weierstrassNumberFieldPolyDef_3 → ringHomDef_75 → numberFieldPolyFinrankDef_25 → weierstrassNumberFieldFinrankDef_59

def auxDef_1306 : Prop := AuxNs57 → weierstrassNumberFieldFinrankDef_59 → auxDef_3491 → logDef_97 → auxDef_674

def auxDef_1410 : Prop :=
  auxDef_1718 → complexDef_390 → U.aux_sym_3476 → weierstrassNumberFieldPolyDef_3 → ringHomDef_75 → numberFieldPolyFinrankDef_25 → AuxNs57 → auxDef_3491 → logDef_97 → auxDef_674

open IntermediateField in
theorem aux_le_lem_7636 {F : Type} [Field F] [CharZero F] (x : F) : 0 ≤ aux_decl_372 x := by
  unfold aux_decl_372 NumberField.absLogHeight₁ NumberField.absMulHeight₁
  split_ifs with hx
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
    have : NumberField ℚ⟮x⟯ := {}
    exact Real.log_nonneg (Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity))
  · simp

theorem log_lt_lem_8 : (1 : ℝ) < Real.log 6 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem aux_lem_30412 : auxDef_13375 := by
  intro h_step_16822 aux_sym_10447 h_step_29993 h_step_27805 h_step_53494 h_step_42719 K _ _ W _ N l h_step_3829 aux_sym_7610 hst
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; exact Nat.zero_le _
  obtain ⟨ι, Λ, h_step_30753, K1, _, _, h_step_47526, l1, r, aux_sym_2961, hg, aux_sym_1538⟩ := h_step_27805 K W N l h_step_3829 hst hN
  have h_step_53483 : aux_decl_372 l1 = aux_decl_372 l := by
    rw [← h_step_53494 K1 ℂ h_step_47526 l1, aux_sym_2961, h_step_53494 _ ℂ ι l]
  have hnn : 0 ≤ aux_decl_372 l := aux_le_lem_7636 l
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hdR : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd
  have h_step_44819 : (Module.finrank ℚ K1 : ℝ) ≤ 36 * (Module.finrank ℚ K : ℝ) := by exact_mod_cast aux_sym_1538
  have h_step_42370 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h_step_33088 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg h_step_42370
  have h_step_41957 : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log (N : ℝ) :=
    Real.log_mul (by norm_num) (by positivity)
  have aux_sym_10106 := log_lt_lem_8
  have hH : 26 ≤ 3 * aux_decl_372 l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [h_step_41957]; nlinarith
  have hceil : 36000 * (Module.finrank ℚ K : ℝ) * (3 * aux_decl_372 l + 26 * Real.log (6 * (N : ℝ))) ≤
      (logDef_26 (Module.finrank ℚ K) (aux_decl_372 l) N : ℝ) := Nat.le_ceil _
  have aux_sym_8602 : aux_sym_284 l1 Λ.N = 3 * aux_decl_372 l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [aux_sym_284, h_step_53483, h_step_30753]
  generalize hℓ : logDef_26 (Module.finrank ℚ K) (aux_decl_372 l) N = ℓ at hceil ⊢
  have h_step_21204 : (46000 : ℝ) ≤ (ℓ : ℝ) := by nlinarith
  have aux_sym_464 : 46000 ≤ ℓ := by exact_mod_cast h_step_21204
  have h_step_47979 : 1000 * (Module.finrank ℚ K1 : ℝ) * aux_sym_284 l1 Λ.N ≤ ℓ := by
    rw [aux_sym_8602]; nlinarith
  have h_step_43670 : Height.logHeight (aux_sym_7047 l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ aux_sym_284 l1 Λ.N := by
    have := h_step_42719 (ι l) Λ K1 h_step_47526 l1 r aux_sym_2961 hg
    rw [aux_sym_8602]; rw [h_step_30753, h_step_53483] at this
    rw [h_step_41957]; linarith
  obtain ⟨F, hF0, h_step_33338, h_step_34492⟩ := h_step_16822 (ι l) Λ ℓ K1 h_step_47526 l1 r aux_sym_2961 hg h_step_43670 h_step_47979 aux_sym_464
  have hinj : Function.Injective (Int.castRingHom ℂ) := by
    intro a b h; simpa using h
  have h_step_11022 : MvPolynomial.map (Int.castRingHom ℂ) F ≠ 0 := by
    intro h
    exact hF0 (MvPolynomial.map_injective _ hinj (h.trans (map_zero _).symm))
  have h_step_25708 : ∀ i, (MvPolynomial.map (Int.castRingHom ℂ) F).degreeOf i < aux_sym_4818 ℓ := by
    intro i
    refine lt_of_le_of_lt ?_ (h_step_33338 i)
    exact MvPolynomial.degreeOf_le_iff.mpr fun m hm =>
      MvPolynomial.monomial_le_degreeOf i (MvPolynomial.support_map_subset _ _ hm)
  have h_step_39849 : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n := by
    intro β hβ
    by_contra aux_sym_8036
    exact aux_sym_7610 (h_step_29993 K W l h_step_3829 ι Λ.L1 Λ.aux_sym_10249 β hβ fun n hn => aux_sym_8036 ⟨n, hn⟩)
  have aux_sym_5944 := aux_sym_10447 (ι l) Λ (aux_sym_4818 ℓ) (aux_sym_5232 ℓ) (aux_lt_lem_386 ℓ (by omega)) _ h_step_11022 h_step_25708 h_step_34492 h_step_39849
  rw [h_step_30753] at aux_sym_5944
  exact aux_sym_5944.trans (aux_le_lem_111 ℓ (by omega))

theorem aux_lem_14396 : auxDef_1306 := fun hS hI hL hB => hS hI hL hB

theorem aux_lem_1147 : auxDef_1410 := fun hA aux_sym_5944 hU hL hH hR hS h_step_27164 h_step_27561 =>
  aux_lem_14396 hS (aux_lem_30412 hA aux_sym_5944 hU hL hH hR) h_step_27164 h_step_27561

end

end aux_sym_8266.aux_sym_6392.WeierstrassIntermediateFieldNs7
