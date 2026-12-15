module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs894CoreArithmetic2930

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CombinatoricsGraphNs894.CombinatoricsGraphNs502

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem combinatorics_graph_prop_lem_18 {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {act : Γ → Δ → Γ} {ξ : ConvexMeasureNs1988 w Γ} {y : ConvexMeasureNs1988 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (e : Γ' ≃ Γ) (f : Δ' ≃ Δ) {act' : Γ' → Δ' → Γ'} {val_fld_48 : ConvexMeasureNs1988 w Γ'} {y' : ConvexMeasureNs1988 w Δ'}
    (hact : ∀ a d, e (act' a d) = act (e a) (f d))
    (hξ : ∀ A : towerBound → Γ', MatrixLinearNs1134 A → val_fld_48.Y A = ξ.Y fun o => e (A o))
    (hy : ∀ X : towerBound → Δ', MatrixLinearNs1134 X → y'.Y X = y.Y fun o => f (X o)) : Le act' val_fld_48 y' δ := by
  have hbij : ∀ d, Function.Bijective fun a => act' a d := by
    intro d
    have h1 : (fun a => act' a d) = e.symm ∘ (fun b => act b (f d)) ∘ e := by
      funext a
      simp only [Function.comp_apply, ← hact, Equiv.symm_apply_apply]
    rw [h1]
    exact e.symm.bijective.comp ((h.1 (f d)).comp e.bijective)
  refine ⟨hbij, fun A X h_log_hyp_334 => ?_⟩
  have polynomial_rings_le_lem_644 : MatrixLinearNs1134 fun o => (e (A o), f (X o)) :=
    ArtinDedekindLSeries.PolynomialRingsNs52.convex_measure_eq_lem_5558 (ArtinDedekindLSeries.PolynomialRingsNs52.convex_measure_eq_lem_4216 (e.prodCongr f)) _ h_log_hyp_334
  let g : Γ' × Δ' → Γ' × Δ' := fun p => (act' p.1 p.2, p.2)
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ hp
      simp only [g, Prod.mk.injEq] at hp
      obtain ⟨h1, rfl⟩ := hp
      rw [(hbij d).1 h1]
    · rintro ⟨b, d⟩
      obtain ⟨a, ha⟩ := (hbij d).2 b
      exact ⟨(a, d), by simp only [g, ha]⟩
  have hA : MatrixLinearNs1134 A := MatrixLinearNs1134.computable_eq_lem_10 (E := A) (E' := X) h_log_hyp_334
  have hX : MatrixLinearNs1134 X := MatrixLinearNs1134.snd (E := A) (E' := X) h_log_hyp_334
  have hg' : MatrixLinearNs1134 fun o => (act' (A o) (X o), X o) :=
    ArtinDedekindLSeries.PolynomialRingsNs52.convex_measure_eq_lem_5558 (ArtinDedekindLSeries.PolynomialRingsNs52.convex_measure_eq_lem_4216 (Equiv.ofBijective g hg)) _ h_log_hyp_334
  have hA' : MatrixLinearNs1134 fun o => act' (A o) (X o) := MatrixLinearNs1134.computable_eq_lem_10 (E := fun o => act' (A o) (X o)) (E' := X) hg'
  rw [hξ A hA, hξ _ hA', hy X hX]
  have h_eq_hyp_9734 : (fun o => e (act' (A o) (X o))) = fun o => act (e (A o)) (f (X o)) := funext fun o => hact _ _
  rw [h_eq_hyp_9734]
  exact h.2 _ _ polynomial_rings_le_lem_644

theorem combinatorics_graph_le_lem_2678 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [Nonempty Γ] [Nonempty Δ] {act : Γ → Δ → Γ}
    {ξ : ConvexMeasureNs1988 w Γ} {y : ConvexMeasureNs1988 w Δ} {δ : ℝ} (h : Le act ξ y δ) : 0 ≤ δ := by
  obtain ⟨E, J, -, hE, -⟩ := disjoint_exists_lem_62 (Γ × Δ) ∅
  exact dist_nonneg.trans (h.2 (fun o => (E o).1) (fun o => (E o).2) hE)

theorem combinatorics_graph_eq_lem_5292 {σ : Type} [Fintype σ] [DecidableEq σ] (N : ℕ) {Γ : σ × Fin N → Type}
    [∀ k, Fintype (Γ k)] (F : ∀ k, ConvexMeasureNs1988 w (Γ k)) (X : towerBound → ∀ k, Γ k) (hX : MatrixLinearNs1134 X) :
    (ConvexMeasureNs1988.coreArithmeticDef_34 fun l : Fin N => ConvexMeasureNs1988.coreArithmeticDef_34 fun i : σ => F (i, l)).Y (fun o l i => X o (i, l)) = (ConvexMeasureNs1988.coreArithmeticDef_34 F).Y X := by
  obtain ⟨hU, hI⟩ := (convex_measure_iff_lem_316 (E := fun k ω => X ω k)).mp hX
  have hx : ∀ k : σ × Fin N, ConvexMeasureConeNs14 ((F k).Y fun ω => X ω k) ∧ ConvexMeasureConeNs2 (fun ω => X ω k) ((F k).Y fun ω => X ω k) :=
    fun k => ⟨convex_measure_mem_lem_406 w.A.prod ((F k).mean _ (hU k)), (F k).fix _ (hU k)⟩
  obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 hI hx
  have hp := hK.core_arithmetic_eq_lem_576 hmem
  have hc := hK.core_arithmetic_eq_lem_3778 (s := Finset.univ) (t := Finset.univ)
    (u := fun (i : σ) (l : Fin N) => (F (i, l)).Y fun ω => X ω (i, l)) (fun i _ l _ => hmem (i, l))
  exact (hp.trans hc).symm

theorem sqrt_card_abs_eq_lem (σ : Type) [Fintype σ] (N : ℕ) (δ : ℝ) :
    Real.sqrt (∑ _l : Fin N, (δ * Real.sqrt (Fintype.card σ)) ^ 2) =
      |δ| * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [show (N : ℝ) * (δ ^ 2 * (Fintype.card σ : ℝ)) = δ ^ 2 * ((Fintype.card σ * N : ℕ) : ℝ) by push_cast; ring]
  rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq_eq_abs]

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CombinatoricsGraphNs894.CombinatoricsGraphNs502

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CombinatoricsGraphNs894

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CombinatoricsGraphNs54

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem log_le_lem_498 {sc : CoreArithmeticNs3364} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {θ : ℝ≥0} {K P : σ → AbelianHeightsNs136}
    {e ex e₃ : ℕ} {D R o ε S Λ em lo U δ δ₁ : ℝ}
    (matrix_linear_le_lem_1054 : ConvexMeasureStruct16 w sc h η σ θ K P e ex e₃ D R o ε S Λ em lo U δ δ₁) (N : ℕ) :
    (∀ (Q : σ × Fin N → ℕ) [∀ k, NeZero (Q k)], (∀ k, ((2 ^ ex : ℕ) : ℝ) * sc.T ^ 10 ≤ Q k) →
        (∀ k, lo ≤ Real.log (Q k) ∧ Real.log (Q k) ≤ U) → ∀ J : ∀ k, w.ConvexMeasureNs1206 sc (Q k) (convexMeasureDef_770 h η P k.1),
          Le CoreArithmeticNs162.IsZmodZmodPropPred14 (ConvexMeasureNs1988.coreArithmeticDef_34 fun k => (J k).toArtinGaloisNs814.toConvexMeasureNs1988)
            (IsZmodPropPred8 N (coreArithmeticDef_1378 (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) matrix_linear_le_lem_1054.st.y))
            (δ * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ))) ∧
      ∀ ζ : ∀ k : σ × Fin N, ZmodLogZmodStruct w sc (2 ^ e₃) (convexMeasureDef_770 h η P k.1), (∀ k, ConvexMeasureNs1482.AbsZmodStruct2 (ζ k)) →
        Le (IsCoreArithmeticIffPred66 (CoreArithmeticNs162.polynomialRingsDef_384 (σ₀ := σ) fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)))
          (IsZmodPropPred8 N (coreArithmeticDef_1378 (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) matrix_linear_le_lem_1054.st.y)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun k => (ζ k).toConvexMeasureNs1988)
          (δ₁ * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) := by
  classical
  let f : (∀ k : (σ ⊕ σ) × Fin N, ZMod (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) k.1)) ≃
      (Fin N → Box (Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex))) :=
    { toFun := fun X l => coreArithmeticDef_2930 (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) (fun s => X (s, l))
      invFun := fun Y k => (coreArithmeticDef_2930 (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e)).symm (Y k.2) k.1
      left_inv := fun X => by funext k; simp only [Equiv.symm_apply_apply]
      right_inv := fun Y => by funext l; simp only [Equiv.apply_symm_apply] }
  have hbound : ∀ (δ' : ℝ), (N = 0 ∨ IsEmpty σ ∨ 0 ≤ δ') →
      Real.sqrt (∑ _l : Fin N, (δ' * Real.sqrt (Fintype.card σ)) ^ 2) ≤
        δ' * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
    intro δ' prop_fld_1140
    rw [CombinatoricsGraphNs502.sqrt_card_abs_eq_lem]
    rcases prop_fld_1140 with h0 | h0 | h0
    · subst h0; simp
    · simp [Fintype.card_eq_zero]
    · rw [abs_of_nonneg h0]
  have h_mem_hyp_3830 : ∀ (δ' : ℝ), (∀ l : Fin N, Nonempty σ → 0 ≤ δ' * Real.sqrt (Fintype.card σ)) →
      N = 0 ∨ IsEmpty σ ∨ 0 ≤ δ' := by
    intro δ' h
    by_cases hN : N = 0
    · exact Or.inl hN
    by_cases hσ : IsEmpty σ
    · exact Or.inr (Or.inl hσ)
    refine Or.inr (Or.inr ?_)
    have coeff_ne_zero_of_val_lem : Nonempty σ := not_isEmpty_iff.mp hσ
    have h0 := h ⟨0, Nat.pos_of_ne_zero hN⟩ coeff_ne_zero_of_val_lem
    have hpos : 0 < Real.sqrt (Fintype.card σ) := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
    by_contra hneg
    have hlt : δ' < 0 := lt_of_not_ge hneg
    nlinarith
  refine ⟨fun Q _ h_step_hyp_9322 h_le_hyp_5894 J => ?_, fun ζ hζ => ?_⟩
  · have hl : ∀ l : Fin N, Le IsAbsZmodZmodExistsPred2 (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => (J (i, l)).toArtinGaloisNs814.toConvexMeasureNs1988) matrix_linear_le_lem_1054.st.y
        (δ * Real.sqrt (Fintype.card σ)) := fun l =>
      matrix_linear_le_lem_1054.abs_le_lem_984 (fun i => Q (i, l)) (fun i => h_step_hyp_9322 (i, l)) (fun i => h_le_hyp_5894 (i, l)) (fun i => J (i, l))
    have hP := PolynomialRingsNs52.sqrt_sum_eq_lem hl
    let c : (∀ k : σ × Fin N, ZMod (Q k)) ≃ (∀ l : Fin N, ∀ i : σ, ZMod (Q (i, l))) :=
      { toFun := fun a l i => a (i, l)
        invFun := fun b k => b k.2 k.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hT := CombinatoricsGraphNs502.combinatorics_graph_prop_lem_18 hP c f
      (act' := CoreArithmeticNs162.IsZmodZmodPropPred14) (val_fld_48 := ConvexMeasureNs1988.coreArithmeticDef_34 fun k => (J k).toArtinGaloisNs814.toConvexMeasureNs1988)
      (y' := IsZmodPropPred8 N (coreArithmeticDef_1378 (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) matrix_linear_le_lem_1054.st.y))
      (fun a d => rfl)
      (fun A hA => (CombinatoricsGraphNs502.combinatorics_graph_eq_lem_5292 N (fun k => (J k).toArtinGaloisNs814.toConvexMeasureNs1988) A hA).symm)
      (fun X _ => rfl)
    exact PolynomialRingsNs52.polynomial_rings_prop_lem_1776 hT (hbound δ (h_mem_hyp_3830 δ fun l _ => CombinatoricsGraphNs502.combinatorics_graph_le_lem_2678 (hl l)))
  · have hl : ∀ l : Fin N, Le IsAbsZmodPropPred10 matrix_linear_le_lem_1054.st.y (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => (ζ (i, l)).toConvexMeasureNs1988)
        (δ₁ * Real.sqrt (Fintype.card σ)) := fun l =>
      matrix_linear_le_lem_1054.upper (fun i => ζ (i, l)) (fun i => hζ (i, l))
    have hP := PolynomialRingsNs52.sqrt_sum_eq_lem hl
    let c : (∀ k : σ × Fin N, ZMod (2 ^ e₃)) ≃ (∀ l : Fin N, ∀ i : σ, ZMod (2 ^ e₃)) :=
      { toFun := fun a l i => a (i, l)
        invFun := fun b k => b k.2 k.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hT := CombinatoricsGraphNs502.combinatorics_graph_prop_lem_18 hP f c
      (act' := IsCoreArithmeticIffPred66 (CoreArithmeticNs162.polynomialRingsDef_384 (σ₀ := σ) fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)))
      (val_fld_48 := IsZmodPropPred8 N (coreArithmeticDef_1378 (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) matrix_linear_le_lem_1054.st.y))
      (y' := ConvexMeasureNs1988.coreArithmeticDef_34 fun k => (ζ k).toConvexMeasureNs1988)
      (fun a d => by
        funext l s
        cases s with
        | inl i =>
          show a (Sum.inr i, l) + (((0 : ℤ)) : ZMod _) = a (Sum.inr i, l)
          rw [Int.cast_zero, add_zero]
        | inr i =>
          show a (Sum.inl i, l) + ((((d (i, l)).val : ℤ)) : ZMod _) = a (Sum.inl i, l) + ((d (i, l)).val : ZMod _)
          rw [Int.cast_natCast])
      (fun X _ => rfl)
      (fun X hX => (CombinatoricsGraphNs502.combinatorics_graph_eq_lem_5292 N (fun k => (ζ k).toConvexMeasureNs1988) X hX).symm)
    exact PolynomialRingsNs52.polynomial_rings_prop_lem_1776 hT (hbound δ₁ (h_mem_hyp_3830 δ₁ fun l _ => CombinatoricsGraphNs502.combinatorics_graph_le_lem_2678 (hl l)))

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CombinatoricsGraphNs894
