import Proofs.General.AuxLemmas811
import Proofs.Valuation.ValuationDerivationKaehlerEq4

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs5216

namespace aux_sym_5167.AuxNs5921.AuxNs5975

def aux_decl_105 (G : MvPolynomial (Fin 2) ℚ) : Polynomial ℚ := aeval ![1, Polynomial.X] G

theorem poly_aeval_eq_of_mvpoly_lem_13 {A : Type} [CommRing A] [Algebra ℚ A] (G : MvPolynomial (Fin 2) ℚ) (a : A) :
    aeval ![1, a] G = Polynomial.aeval a (aux_decl_105 G) := by
  have h : (fun i => Polynomial.aeval a ((![1, Polynomial.X] : Fin 2 → Polynomial ℚ) i)) = ![1, a] := by
    funext i
    fin_cases i <;> simp
  rw [aux_decl_105, MvPolynomial.comp_aeval_apply, h]

theorem eq_zero_of_mvpoly_aeval_lem_11 {G : MvPolynomial (Fin 2) ℚ} (h : aeval aux_sym_215.x G = 0) : aux_decl_105 G = 0 :=
  transcendental_iff.1 (RatFunc.transcendental_X (K := ℚ)) _ (by rw [← poly_aeval_eq_of_mvpoly_lem_13]; exact h)

theorem aux_lem_16843 {F : Type} [Field F] [CharZero F] (t : F) : auxDef_6025 aux_sym_215 (![1, t] : Fin 2 → F) := by
  refine ⟨fun h => one_ne_zero (congrFun h 0), fun G _ _ hG => ?_⟩
  exact (poly_aeval_eq_of_mvpoly_lem_13 G t).trans (by rw [eq_zero_of_mvpoly_aeval_lem_11 hG, map_zero])

theorem finset_lem_36 {F : Type} [Field F] [CharZero F] (t : F)
    (ht : ∀ O : ValuationSubring F, O.valuation 6 = 1 → O.valuation (t ^ 6 - 1) < 1 →
      ∃ ξ, O.valuation ξ < 1 ∧ O.valuation (t ^ 6 - 1) ≤ O.valuation ξ ^ 2) :
    auxDef_13688.finsetAevalDef ({1 / 6} : Finset F) (![1, t] : Fin 2 → F) := by
  show ∀ O : ValuationSubring F, (∀ c ∈ ({1 / 6} : Finset F), c ∈ O) → ∀ (_ : Fin 1) (b : Fin 2),
    (![1, t] : Fin 2 → F) b ≠ 0 → (∀ i : Fin 2, (![1, t] : Fin 2 → F) i / (![1, t] : Fin 2 → F) b ∈ O) →
      (∃ _ : Fin 1, 1 ≤ O.valuation (aeval (![1, t] : Fin 2 → F) mvpolyDef_13 / (![1, t] : Fin 2 → F) b ^ 6)) ∨
        ∃ x, O.valuation x < 1 ∧ ∀ _ : Fin 1,
          O.valuation (aeval (![1, t] : Fin 2 → F) mvpolyDef_13 / (![1, t] : Fin 2 → F) b ^ 6) ^ 1 ≤ O.valuation x ^ 2
  intro O hO _ b hb hbO
  have aux_sym_10106 : O.valuation 6 = 1 := aux_eq_lem_15137 O (b := 1 / 6) (by simp) (hO _ (by simp)) (by norm_num)
  have hT : aeval (![1, t] : Fin 2 → F) mvpolyDef_13 = t ^ 6 - 1 := by simp [mvpolyDef_13]
  suffices key : 1 ≤ O.valuation ((t ^ 6 - 1) / (![1, t] : Fin 2 → F) b ^ 6) ∨
      (O.valuation ((t ^ 6 - 1) / (![1, t] : Fin 2 → F) b ^ 6) ≤ O.valuation (t ^ 6 - 1) ∧
        O.valuation (t ^ 6 - 1) < 1) by
    rw [hT]
    rcases key with key | ⟨hle, hlt⟩
    · exact Or.inl ⟨0, key⟩
    · obtain ⟨ξ, hξ, h_step_28997⟩ := ht O aux_sym_10106 hlt
      exact Or.inr ⟨ξ, hξ, fun _ => by rw [pow_one]; exact hle.trans h_step_28997⟩
  have hunit : ∀ r : F, O.valuation r = O.valuation (t ^ 6 - 1) →
      1 ≤ O.valuation r ∨ (O.valuation r ≤ O.valuation (t ^ 6 - 1) ∧ O.valuation (t ^ 6 - 1) < 1) := by
    intro r hr
    by_cases hlt : O.valuation (t ^ 6 - 1) < 1
    · exact Or.inr ⟨hr.le, hlt⟩
    · exact Or.inl (hr ▸ not_lt.1 hlt)
  fin_cases b
  · exact hunit _ (by simp)
  · have aux_sym_9449 : t ≠ 0 := by simpa using hb
    have hinv : O.valuation     t⁻¹ ≤ 1 := (O.valuation_le_one_iff _).2 (by simpa using hbO 0)
    rw [map_inv₀, inv_le_one₀   (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 aux_sym_9449))] at hinv
    rcases hinv.eq_or_lt with   h1 | h1
    · exact hunit _ (by simp    [map_div₀, ← h1])
    · refine Or.inl (le_of_eq   ?_)
      have h_step_34256 : O.valuation 1 < O.valuation (t ^ 6) := by
        rw [map_pow, map_one]
        exact one_lt_pow₀ h1    (by norm_num)
      simp [map_div₀, Valuation.map_sub_eq_of_lt_left _ h_step_34256, map_pow,
        pow_ne_zero 6 ((Valuation.ne_zero_iff _).2 aux_sym_9449)]

theorem aeval_eq_lem_44 (i : Fin 2) :
    aeval (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) (X i : MvPolynomial (Fin 2) ℚ) = auxDef_5222 * coeff i := by
  fin_cases i <;> simp [coeff, aux_ne_zero_lem_1172, mul_div_cancel₀ _ aux_ne_zero_lem_1172]

theorem aux_lem_26866 (h : AuxNs5216.intermediateFieldMvpolyFinsetDef_3) : intermediateFieldDef_74 := by
  intro F _ _ hF
  obtain ⟨G, g, -, hG, hfin⟩ := h ℚ (RatFunc ℚ) aux_sym_215 auxDef_13688 1 2 1 aux_sym_363 coeff (fun i => X i) auxDef_5222
    ⟨∅, eq_top_iff.2 fun x _ => by simpa using SubfieldClass.ratCast_mem (⊥ : IntermediateField ℚ ℚ) x⟩
    coeff_lem_38 aux_ne_zero_lem_1172 (fun i => ⟨isHomogeneous_X ℚ i, aeval_eq_lem_44 i⟩)
  have hP : aux_decl_105 G ≠ 0 := fun h0 => hG ((poly_aeval_eq_of_mvpoly_lem_13 G RatFunc.X).trans (by rw [h0, map_zero]))
  refine ((Polynomial.finite_setOfPred_isRoot (Polynomial.map_ne_zero (f := algebraMap ℚ F) hP)).union
    ((hfin F {1 / 6} hF).image fun v => v 0)).subset fun t ht => ?_
  by_cases h0 : aeval (![1, t] : Fin 2 → F) G = 0
  · left
    show Polynomial.IsRoot _ t
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (poly_aeval_eq_of_mvpoly_lem_13 G t).symm.trans h0
  · right
    refine ⟨fun _ => t, ⟨![1, t], aux_lem_16843 t, h0, finset_lem_36 t ht, fun i => ?_⟩, rfl⟩
    fin_cases i
    show t * aeval (![1, t] : Fin 2 → F) (X 0 : MvPolynomial (Fin 2) ℚ) =
      aeval (![1, t] : Fin 2 → F) (X 1 : MvPolynomial (Fin 2) ℚ)
    simp

end aux_sym_5167.AuxNs5921.AuxNs5975

namespace aux_sym_5167.AuxNs5921

theorem aux_lem_15774 : auxDef_8643 :=
  AuxNs5975.aux_lem_26866

end aux_sym_5167.AuxNs5921
