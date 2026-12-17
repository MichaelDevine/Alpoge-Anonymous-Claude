module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly25
public import Proofs.NumberField.NumberFieldPlacePolyEq2

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry NumberField Module AuxNs4306

attribute [-instance] AuxNs4306.witt_lem_2

theorem aux_lem_30173 (h_step_3579 : auxDef_2031) (h_step_20385 : idealFinsetProdDef) :
    AuxNs4531 schemeSheafDef_31 :=
  fun y => ⟨h_step_3579 y, h_step_20385 y⟩

private theorem le_of_number_field_lem_37 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ aux_sym_4157.finrankIdealLogDef_6 x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

private theorem log_le_lem_384 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast h

theorem of_alg_hom_lem_224 (h_step_47062 : AuxNs4531 schemeSheafDef_31)
    (h_step_5138 : ∀ i,
      matrixDef_191.sheafIdealAlgHomDef schemeSheafDef_31 0 (kaehlerDef_4 i))
    (h_step_22293 : numberFieldDef_138) (h_step_39162 : intermediateFieldNumberFieldAlgHomDef_10) (h_step_29745 : algHomDef_192)
    (aux_sym_5603 : ∀ (F : Type) [Field F] [Algebra ℚ F] (P : matrixDef_191.AuxStruct13 F)
      (s : matrixDef_191.X.presheaf.stalk P.pt) (x : F),
      algebraMap _ matrixDef_191.K s = auxDef_2334 →
      P.iso ((matrixDef_191.X.residue P.pt).hom s) = x → x ≠ 0 → x ≠ 1 →
      P.pt ∉ schemeSheafDef_31.support)
    (hRoot : polyAlgHomAevalDef_13) (h_step_44460 : numberFieldDef_116) (h_step_28962 : numberFieldFinrankAlgHomDef_22) :
    auxDef_962 := by
  intro hV ε hε d
  set ε' : ℝ := ε / (1 + ε) with hε'
  have h_step_13643 : (0 : ℝ) < 1 + ε := by linarith
  have hε'0 : 0 < ε' := div_pos hε h_step_13643
  have h_step_7337 : 1 - ε' = 1 / (1 + ε) := by rw [hε']; field_simp; ring
  obtain ⟨Z, C, aux_sym_5944, hB⟩ :=
    hV ℚ matrixDef_191 schemeSheafDef_31 h_step_47062 0 1 kaehlerDef_4 h_step_5138 d ε' hε'0
  obtain ⟨f, hfm, hf⟩ := hRoot Z aux_sym_5944
  refine ⟨max ((1 + ε) * C) (AuxNs3019.polyFinsetCoeffDef_5 f + Real.log 2), ?_⟩
  intro F _ _ aux_sym_8921 x hx0 hx1
  obtain ⟨P, s, hs, hPx⟩ := h_step_39162 F x
  set L := IntermediateField.adjoin ℚ {x}
  set ξ : L := ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩ with h_step_39748
  have hξ : algebraMap L F ξ = x := rfl
  have h_step_12211 : ξ ≠ 0 := fun h => hx0 (by rw [← hξ, h, map_zero])
  have h_step_28908 : ξ ≠ 1 := fun h => hx1 (by rw [← hξ, h, map_one])
  have h_step_43670 : aux_sym_4157.ht x = aux_sym_4157.ht ξ := by rw [← hξ]; exact AuxNs3019.alg_hom_eq_of_number_field_lem_2 ξ
  have hnn : 0 ≤ aux_sym_4157.finrankIdealLogDef_6 x + Real.log |(discr F : ℝ)| / d :=
    add_nonneg (le_of_number_field_lem_37 x) (div_nonneg (log_le_lem_384 F) (Nat.cast_nonneg _))
  have h_step_7688 : aux_sym_4157.ht x ≤ (1 + ε) * (aux_sym_4157.finrankIdealLogDef_6 x + Real.log |(discr F : ℝ)| / d) +
      max ((1 + ε) * C) (AuxNs3019.polyFinsetCoeffDef_5 f + Real.log 2) := by
    by_cases h_step_8033 : P.pt ∈ Z
    · have hr := hf L P s hs h_step_8033
      rw [hPx] at hr
      have hb := AuxNs3019.log_le_of_number_field_poly_lem_2 (F := ℚ) hfm hr
      have := le_max_right ((1 + ε) * C) (AuxNs3019.polyFinsetCoeffDef_5 f + Real.log 2)
      nlinarith
    · have h_step_49761 := aux_sym_5603 L P s ξ hs hPx h_step_12211 h_step_28908
      obtain ⟨hy, hz⟩ := h_step_29745 L P s ξ hs hPx
      have h_step_40507 : finrank ℚ L ≤ d := by
        rw [← aux_sym_8921]
        exact LinearMap.finrank_le_finrank_of_injective
          (f := (IsScalarTower.toAlgHom ℚ L F).toLinearMap) (RingHom.injective _)
      have key := hB L h_step_40507 P h_step_8033 h_step_49761 ![1, ξ] ![1, ξ] hy hz
      have hc := h_step_22293 L ξ h_step_12211 h_step_28908
      have ht := h_step_28962 L F ξ h_step_12211 h_step_28908
      rw [hξ, aux_sym_8921] at ht
      simp only [discr_rat] at key
      have h_step_25146 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
      have h_step_33791 : aux_sym_4157.ht ξ = Height.logHeight₁ ξ / finrank ℚ L := rfl
      simp only [Int.cast_one, abs_one, Real.log_one, sub_zero, Nat.cast_zero, zero_add] at key
      have hH : Height.logHeight (![1, ξ] : Fin (matrixDef_191.M + 1) → L) /
          (finrank ℚ L : ℝ) = aux_sym_4157.ht ξ := by
        rw [h_step_33791]
        exact congrArg (· / (finrank ℚ L : ℝ)) (h_step_44460 L ξ)
      have h_step_47210 : Height.logHeight (![1, ξ] : Fin (1 + 1) → L) / (finrank ℚ L : ℝ) =
          aux_sym_4157.ht ξ := by
        rw [h_step_33791]
        exact congrArg (· / (finrank ℚ L : ℝ)) (h_step_44460 L ξ)
      rw [hH, h_step_47210] at key
      have h2 : (1 - ε') * aux_sym_4157.ht ξ ≤ aux_sym_4157.finrankIdealLogDef_6 x + Real.log |(discr F : ℝ)| / d + C := by
        linarith
      rw [h_step_7337] at h2
      have h3 : aux_sym_4157.ht ξ ≤ (1 + ε) * (aux_sym_4157.finrankIdealLogDef_6 x + Real.log |(discr F : ℝ)| / d + C) := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h_step_13643] at h2
        linarith
      have := le_max_left ((1 + ε) * C) (AuxNs3019.polyFinsetCoeffDef_5 f + Real.log 2)
      nlinarith
  exact h_step_7688

theorem aux_lem_1752 (s₁ : polyRingHomAlgHomDef_11) (s₂ : auxDef_1258)
    (s₃ : auxDef_13102) (s₄ : auxDef_609)
    (s₅ : auxDef_13890) (s₆ : auxDef_6732)
    (s₇ : auxDef_6271) (s₈ : auxDef_9188)
    (h_step_44222 : auxDef_4281) (h_step_46643 : algHomDef_192) (h_step_37290 : algHomDef_53)
    (s₁₂ : auxDef_7899) (h_step_43224 : numberFieldDef_116) (h_step_38785 : numberFieldFinrankAlgHomDef_22) :
    auxDef_962 :=
  have h_step_12015 : idealAlgHomDef_4 := s₄ (s₃ s₁)
  of_alg_hom_lem_224 (aux_lem_30173 (s₂ s₁) (s₅ s₁ h_step_12015)) (s₆ h_step_12015)
    (s₈ (s₇ h_step_12015)) (h_step_44222 s₁) h_step_46643 (h_step_37290 h_step_12015) (s₁₂ s₁) h_step_43224 h_step_38785

end aux_sym_5167.V.aux_sym_956
