import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticStruct160

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace CoreArithmeticNs3948

variable {M : ArtinGaloisNs80} {Γ : CoreArithmeticNs1128 M}

theorem core_arithmetic_mem_lem_212 {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K} (hA : MatrixLinearStruct96 Γ Q A) {x : M.K}
    (hx : x ∈ A) : x ∈ Γ.V :=
  hA.le hx

theorem core_arithmetic_mem_lem_240 {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K} (hA : MatrixLinearStruct96 Γ Q A) (x : Γ.V)
    (hx : x.1 ∈ A) : Γ.ρ x ∈ Q := by
  have : Γ.ρ x ∈ (Q : Set Γ.L) := by rw [← hA.image]; exact ⟨x, hx, rfl⟩
  exact this

theorem val_lt_lem_308 {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K} {W : ValuationSubring M.K}
    (hA : MatrixLinearStruct96 Γ Q A) (hW : Dominates W (A : Set M.K)) (x : Γ.V) (hx : x.1 ∈ A)
    (hq : Q.valuation (Γ.ρ x) < 1) : W.valuation x.1 < 1 := by
  rcases lt_or_eq_of_le ((W.valuation_le_one_iff x.1).2 (hW.1 hx)) with h | h
  · exact h
  · exfalso
    have hx0 : x.1 ≠ 0 := by rintro h0; rw [h0, map_zero] at h; exact zero_ne_one h
    have hinv : x.1⁻¹ ∈ A := hW.2 x.1 hx h
    have hxV : x.1⁻¹ ∈ Γ.V := core_arithmetic_mem_lem_212 hA hinv
    have h1 : Γ.ρ x * Γ.ρ ⟨x.1⁻¹, hxV⟩ = 1 := by
      rw [← map_mul]
      have : x * ⟨x.1⁻¹, hxV⟩ = 1 := Subtype.ext (by simp [hx0])
      rw [this, map_one]
    have hmem : Γ.ρ ⟨x.1⁻¹, hxV⟩ ∈ Q := core_arithmetic_mem_lem_240 hA ⟨x.1⁻¹, hxV⟩ hinv
    have h2 := (Q.valuation_le_one_iff _).2 hmem
    have h3 := congrArg Q.valuation h1
    rw [map_mul, map_one] at h3
    have : Q.valuation (Γ.ρ x) * Q.valuation (Γ.ρ ⟨x.1⁻¹, hxV⟩) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' h2) hq
    rw [h3] at this
    exact lt_irrefl _ this

theorem val_lt_lem_132 {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K} {W : ValuationSubring M.K}
    (hA : MatrixLinearStruct96 Γ Q A) (hW : Dominates W (A : Set M.K)) (x : Γ.V) (hx : x.1 ∈ A)
    (hw : W.valuation x.1 < 1) : Q.valuation (Γ.ρ x) < 1 := by
  have hmem : Γ.ρ x ∈ Q := core_arithmetic_mem_lem_240 hA x hx
  rcases lt_or_eq_of_le ((Q.valuation_le_one_iff _).2 hmem) with h | h
  · exact h
  · exfalso
    have hx0 : x.1 ≠ 0 := by
      intro h0
      have : x = 0 := Subtype.ext h0
      rw [this, map_zero, map_zero] at h; exact zero_ne_one h
    have hinv := hA.unit x hx h
    have val_fld_3716 : W.valuation x.1⁻¹ ≤ 1 := (W.valuation_le_one_iff _).2 (hW.1 hinv)
    have h3 : W.valuation x.1 * W.valuation x.1⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    have : W.valuation x.1 * W.valuation x.1⁻¹ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' val_fld_3716) hw
    rw [h3] at this
    exact lt_irrefl _ this

theorem artin_galois_iff_lem_438 (matrixMatrixDef_114 : CoreArithmeticStruct334) {Q : ValuationSubring Γ.L} {A A' : Subalgebra M.O M.K}
    (hA : MatrixLinearStruct96 Γ Q A) (hA' : MatrixLinearStruct96 Γ Q A') : A = A' := by
  obtain ⟨-, CoreArithmeticNs2152, -, h_prod_ne_zero_hyp_6⟩ := matrixMatrixDef_114.val_fld_3982 M.K Γ.L Γ.V Γ.ρ Q Γ.combinatorics_graph_eq_lem_462
  have dom : ∀ A : Subalgebra M.O M.K, MatrixLinearStruct96 Γ Q A → Dominates CoreArithmeticNs2152 (A : Set M.K) := by
    intro A hA
    refine ⟨fun x hx => ?_, fun x hx h => ?_⟩
    · exact (h_prod_ne_zero_hyp_6 ⟨x, core_arithmetic_mem_lem_212 hA hx⟩).1.2 (core_arithmetic_mem_lem_240 hA ⟨x, core_arithmetic_mem_lem_212 hA hx⟩ hx)
    · exact hA.unit ⟨x, core_arithmetic_mem_lem_212 hA hx⟩ hx ((h_prod_ne_zero_hyp_6 ⟨x, core_arithmetic_mem_lem_212 hA hx⟩).2.1 h)
  exact (matrixMatrixDef_114.val_fld_3988 M Γ Γ Q Q A A' hA hA').1 CoreArithmeticNs2152 (dom A hA) (dom A' hA')

end CoreArithmeticNs3948

theorem CoreArithmeticNs3948 : IsCoreArithmeticEqPred2246 := by
  classical
  intro matrixMatrixDef_114 h_step_hyp_55322 h_step_hyp_47444 h_step_hyp_15638 M Γ P₀ T B hO y hy
  have h_step_hyp_36928 : ArtinGaloisNs2378 M.artin_galois_iff_of_mvpoly_poly_lem_72 T := fun c hc => by
    obtain ⟨J, matrix_eq_zero_lem_168, hu⟩ := hO.core_arithmetic_prop_of_prime_lem_8 c hc
    exact ⟨J, fun f hf P hP => matrix_eq_zero_lem_168 f hf P (Set.mem_insert_of_mem _ hP), hu⟩
  have h_step_hyp_14294 : ∀ P ∈ T, Over M.F P ∧ P ≠ ⊤ := fun P hP =>
    hO.place P (Set.mem_insert_of_mem _ hP)
  have h_nonempty_hyp_30 : ∀ P ∈ T, P ≠ P₀ := fun P hP h => hO.off (h ▸ hP)
  obtain ⟨e, heB, h_mem_hyp_4246, h_mem_hyp_2844⟩ :
      ∃ e ∈ B, (∀ P ∈ T, P.valuation e < 1) ∧ Γ.V.valuation e = 1 := by
    set D := Algebra.adjoin M.F (B : Set M.K) with h_step_hyp_8568
    have hD := hO.generic
    have := hD.fraction
    have h_eq_hyp_7458 : ∀ P : ValuationSubring M.K, P ≠ P₀ → Over M.F P → ∀ x ∈ D, x ∈ P := by
      intro P hP hF x hx
      let S : Subalgebra M.F M.K := { P.toSubring with algebraMap_mem' := hF }
      have hle : D ≤ S := Algebra.adjoin_le (fun f hf => ((hO.mem f).1 hf).2 P hP hF)
      exact hle hx
    have hd : ∀ P ∈ T, ∃ d ∈ D, d ≠ 0 ∧ P.valuation d < 1 := by
      intro P hP
      obtain ⟨hF, coeff_ne_zero_of_val_lem⟩ := h_step_hyp_14294 P hP
      obtain ⟨x, hx⟩ : ∃ x, x ∉ P := by
        by_contra hc; exact coeff_ne_zero_of_val_lem (eq_top_iff.2 fun x _ => not_not.1 fun h => hc ⟨x, h⟩)
      obtain ⟨d1, d2, has_deriv_eq_lem_62, hxd⟩ := IsFractionRing.div_surjective (A := D) x
      have e1 : algebraMap D M.K d1 = (d1 : M.K) := rfl
      have e2 : algebraMap D M.K d2 = (d2 : M.K) := rfl
      rw [e1, e2] at hxd
      have h_ne_zero_hyp_670 : (d2 : M.K) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero has_deriv_eq_lem_62 (Subtype.ext h0)
      refine ⟨d2, d2.2, h_ne_zero_hyp_670, ?_⟩
      by_contra IsSumExistsPred28
      have h1 : P.valuation (d2 : M.K) = 1 :=
        le_antisymm ((P.valuation_le_one_iff _).2 (h_eq_hyp_7458 P (h_nonempty_hyp_30 P hP) hF _ d2.2)) (not_lt.1 IsSumExistsPred28)
      have h2 : P.valuation (d1 : M.K) ≤ 1 :=
        (P.valuation_le_one_iff _).2 (h_eq_hyp_7458 P (h_nonempty_hyp_30 P hP) hF _ d1.2)
      have h3 : (d1 : M.K) = x * d2 := by rw [← hxd]; field_simp
      rw [h3, map_mul, h1, mul_one] at h2
      exact hx ((P.valuation_le_one_iff _).1 h2)
    choose! d h_le_hyp_12744 core_arithmetic_exists_lem_828 h_step_hyp_42908 using hd
    have hT := hO.finite
    set e0 := ∏ P ∈ hT.toFinset, d P with he0
    have h_mem_hyp_12 : e0 ∈ D := Subalgebra.prod_mem _ fun P hP => h_le_hyp_12744 P (hT.mem_toFinset.1 hP)
    have h_ne_zero_hyp_702 : e0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun P hP => core_arithmetic_exists_lem_828 P (hT.mem_toFinset.1 hP)
    have h_val_lt_hyp_16 : ∀ P ∈ T, P.valuation e0 < 1 := by
      intro P hP
      rw [he0, map_prod, ← Finset.mul_prod_erase _ _ (hT.mem_toFinset.2 hP)]
      refine lt_of_le_of_lt (mul_le_of_le_one_right' (Finset.prod_le_one fun P' hP' => ?_))
        (h_step_hyp_42908 P hP)
      exact (P.valuation_le_one_iff _).2 (h_eq_hyp_7458 P (h_nonempty_hyp_30 P hP) (h_step_hyp_14294 P hP).1 _
        (h_le_hyp_12744 P' (hT.mem_toFinset.1 (Finset.mem_of_mem_erase hP'))))
    obtain ⟨-, -, hgen, -⟩ := matrixMatrixDef_114.val_fld_5492 M Γ
    obtain ⟨a, ha⟩ := hgen e0
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero] at ha
      exact h_ne_zero_hyp_702 ((Valuation.zero_iff _).1 ha)
    have zmodDef_48 : Γ.V.valuation (algebraMap M.F M.K a⁻¹ * e0) = 1 := by
      rw [map_mul, ha, map_inv₀, map_inv₀, inv_mul_cancel₀]
      rw [Ne, Valuation.zero_iff, map_eq_zero]
      exact ha0
    refine ⟨algebraMap M.F M.K a⁻¹ * e0, ?_, fun P hP => ?_, zmodDef_48⟩
    · refine (hO.mem _).2 ⟨(Γ.V.valuation_le_one_iff _).1 zmodDef_48.le, fun P hP hF => ?_⟩
      exact mul_mem (hF a⁻¹) (h_eq_hyp_7458 P hP hF e0 h_mem_hyp_12)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((P.valuation_le_one_iff _).2
        ((h_step_hyp_14294 P hP).1 a⁻¹))) (h_val_lt_hyp_16 P hP)
  have h_mem_hyp_2822 : e ∈ Γ.V := (Γ.V.valuation_le_one_iff e).1 h_mem_hyp_2844.le
  set coreArithmeticDef_2818 : Γ.V := ⟨e, h_mem_hyp_2822⟩ with h_step_hyp_1516
  have h_step_hyp_12360 : Γ.ρ coreArithmeticDef_2818 ≠ 0 := by
    obtain ⟨h0, -⟩ := matrixMatrixDef_114.val_fld_3982 M.K Γ.L Γ.V Γ.ρ ⊤ Γ.combinatorics_graph_eq_lem_462
    intro h; have := (h0 coreArithmeticDef_2818).1 h; rw [show coreArithmeticDef_2818.1 = e from rfl, h_mem_hyp_2844] at this
    exact lt_irrefl _ this
  obtain ⟨B', h_step_hyp_62222, hB'⟩ := hO.fibre
  have h_step_hyp_23908 : IsDedekindDomain B'.toSubring := hB'.val_fld_3698
  have h_step_hyp_16372 : IsFractionRing B'.toSubring Γ.L := hB'.fraction
  have h_iff_hyp_62 : ∀ z, z ∈ B'.toSubring ↔ ∃ g : Γ.V, g.1 ∈ B ∧ Γ.ρ g = z := by
    intro z
    change z ∈ (B' : Set Γ.L) ↔ _
    rw [h_step_hyp_62222]; rfl
  have h_mem_hyp_2288 : Γ.ρ coreArithmeticDef_2818 ∈ B'.toSubring := (h_iff_hyp_62 _).2 ⟨coreArithmeticDef_2818, heB, rfl⟩
  let R : ValuationSubring Γ.L → Γ.V → Prop := fun Q a => ∃ P ∈ T, ∃ A : Subalgebra M.O M.K,
    MatrixLinearStruct96 Γ Q A ∧ a.1 ∈ A ∧ (A : Set M.K) ⊆ P ∧ P.valuation (y - a.1) < 1
  let tgt : ValuationSubring Γ.L → Γ.L := fun Q =>
    if hQ : ∃ a, R Q a then Γ.ρ hQ.choose else 0
  have h_mem_hyp_44 : ∀ Q, tgt Q ∈ Q := by
    intro Q
    by_cases hQ : ∃ a, R Q a
    · have e1 : tgt Q = Γ.ρ hQ.choose := dite_eq_left hQ
      obtain ⟨P, -, A, hA, ha, -⟩ := hQ.choose_spec
      rw [e1]; exact CoreArithmeticNs3948.core_arithmetic_mem_lem_240 hA _ ha
    · have e1 : tgt Q = 0 := dite_eq_right hQ
      rw [e1]; exact Q.zero_mem
  have hfin := ((matrixMatrixDef_114.val_fld_2674 Γ.L B'.toSubring h_step_hyp_23908 h_step_hyp_16372).2.1 (Γ.ρ coreArithmeticDef_2818)⁻¹)
  obtain ⟨f, hf1, hf2⟩ := matrixMatrixDef_114.mvpoly_poly_eq_zero_lem_208 Γ.L B'.toSubring h_step_hyp_23908 h_step_hyp_16372 hfin.toFinset tgt (Γ.ρ coreArithmeticDef_2818)⁻¹
    (fun Q hQ => ((hfin.mem_toFinset).1 hQ).1)
  have h_mem_hyp_3614 : f ∈ B'.toSubring := by
    refine (matrixMatrixDef_114.val_fld_2674 Γ.L B'.toSubring h_step_hyp_23908 h_step_hyp_16372).1 B'.toSubring le_rfl f (fun Q hQ => ?_)
    by_cases hS : Q ∈ hfin.toFinset
    · have h1 := hf1 Q hS
      have h2 : Γ.ρ coreArithmeticDef_2818 ∈ Q := hQ h_mem_hyp_2288
      have : f = Γ.ρ coreArithmeticDef_2818 * ((Γ.ρ coreArithmeticDef_2818)⁻¹ * (f - tgt Q)) + tgt Q := by
        field_simp
        ring
      rw [this]
      exact add_mem (mul_mem h2 h1) (h_mem_hyp_44 Q)
    · exact hf2 Q hS hQ
  obtain ⟨g, hgB, hgf⟩ := (h_iff_hyp_62 f).1 h_mem_hyp_3614
  refine ⟨g.1, hgB, fun P hP W h_step_hyp_20602 h_cont_hyp_88 => ?_⟩
  have h_val_lt_hyp_28 : ∀ z, P.valuation z < 1 → W.valuation z < 1 := fun z hz =>
    (W.mem_nonunits_iff).1
      (ValuationSubring.nonunits_le_nonunits.2 h_step_hyp_20602 ((P.mem_nonunits_iff).2 hz))
  obtain ⟨Q, A, hA, h_step_hyp_45492⟩ := h_step_hyp_55322 M Γ W h_cont_hyp_88
  obtain ⟨-, h_step_hyp_36418⟩ := h_step_hyp_15638 M Γ P₀ T B hO P hP W h_step_hyp_20602 h_cont_hyp_88
  obtain ⟨hBA, hyA⟩ := h_step_hyp_36418 Q A hA h_step_hyp_45492
  obtain ⟨a, h_le_hyp_12114, ha⟩ := (hyA y).1 (hy P hP W h_step_hyp_20602 h_cont_hyp_88)
  have h_eq_hyp_2550 : (A : Set M.K) ⊆ P := fun x hx => h_step_hyp_20602 (h_step_hyp_45492.1 hx)
  have hex : ∃ a, R Q a := ⟨⟨a, CoreArithmeticNs3948.core_arithmetic_mem_lem_212 hA h_le_hyp_12114⟩, P, hP, A, hA, h_le_hyp_12114, h_eq_hyp_2550, ha⟩
  obtain ⟨P', hP', A', hA', h_step_hyp_57328, h_step_hyp_35074, ha'⟩ := hex.choose_spec
  have h_step_hyp_46682 : A' = A := CoreArithmeticNs3948.artin_galois_iff_lem_438 matrixMatrixDef_114 hA' hA
  subst h_step_hyp_46682
  have h_eq_hyp_7050 : P' = P := (h_step_hyp_47444 M Γ Q A' T hA h_step_hyp_36928 h_step_hyp_14294 P hP h_eq_hyp_2550).1 P' hP' h_step_hyp_35074
  subst h_eq_hyp_7050
  set a' := hex.choose with h_step_hyp_11394
  have h_step_hyp_22374 : tgt Q = Γ.ρ a' := dite_eq_left hex
  have h_val_hyp_202 : Q.valuation (Γ.ρ coreArithmeticDef_2818) < 1 :=
    CoreArithmeticNs3948.val_lt_lem_132 hA h_step_hyp_45492 coreArithmeticDef_2818 (hBA heB) (h_val_lt_hyp_28 e (h_mem_hyp_4246 P' hP'))
  have h_lt_hyp_898 : Q ∈ hfin.toFinset := by
    rw [hfin.mem_toFinset]
    refine ⟨fun z hz => ?_, fun core_arithmetic_prop_lem_2620 => ?_⟩
    · obtain ⟨g', h_card_hyp_148, rfl⟩ := (h_iff_hyp_62 z).1 hz
      exact CoreArithmeticNs3948.core_arithmetic_mem_lem_240 hA g' (hBA h_card_hyp_148)
    · have h3 : Q.valuation (Γ.ρ coreArithmeticDef_2818) * Q.valuation (Γ.ρ coreArithmeticDef_2818)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ h_step_hyp_12360, map_one]
      have : Q.valuation (Γ.ρ coreArithmeticDef_2818) * Q.valuation (Γ.ρ coreArithmeticDef_2818)⁻¹ < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_right' ((Q.valuation_le_one_iff _).2 core_arithmetic_prop_lem_2620)) h_val_hyp_202
      rw [h3] at this
      exact lt_irrefl _ this
  have h1 := hf1 Q h_lt_hyp_898
  rw [h_step_hyp_22374] at h1
  have matrix_eq_lem_2288 : Q.valuation (Γ.ρ (a' - g)) < 1 := by
    have : Γ.ρ (a' - g) = -(Γ.ρ coreArithmeticDef_2818 * ((Γ.ρ coreArithmeticDef_2818)⁻¹ * (f - Γ.ρ a'))) := by
      rw [map_sub, hgf]; field_simp; ring
    rw [this, Valuation.map_neg, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((Q.valuation_le_one_iff _).2 h1)) h_val_hyp_202
  have h_iff_hyp_24 : (a' - g).1 ∈ A' := by
    have : (a' - g).1 = a'.1 - g.1 := rfl
    rw [this]; exact A'.sub_mem h_step_hyp_57328 (hBA hgB)
  have val_fld_3716 := CoreArithmeticNs3948.val_lt_lem_308 hA h_step_hyp_45492 (a' - g) h_iff_hyp_24 matrix_eq_lem_2288
  have val_fld_2744 := h_val_lt_hyp_28 _ ha'
  have : y - g.1 = (y - a'.1) + (a' - g).1 := by
    have : (a' - g).1 = a'.1 - g.1 := rfl
    rw [this]; ring
  rw [this]
  exact Valuation.map_add_lt _ val_fld_2744 val_fld_3716

end Arithmetic2.SmoothCurve
