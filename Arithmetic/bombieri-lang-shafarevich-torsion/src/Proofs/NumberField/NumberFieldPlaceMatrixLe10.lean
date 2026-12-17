import Proofs.NumberField.NumberFieldPlaceMvpoly9
import Proofs.NumberField.NumberFieldPlaceMatrix9

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField aux_sym_5167.AuxNs108 aux_sym_5167.AuxNs108.AuxNs3317 AuxNs5225
open aux_sym_5167.One (lead matrixDef_112)

namespace AuxNs1958
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

theorem le_of_place_lem_119 {w : FinitePlace F} {κ : AuxNs38 (Fin s ⊕ Fin r)} {u : F} (hu : u ≠ 0)
    (huw : w u ≤ 1) (h_step_3829 : κ.kind = 1 → κ.e κ.i₀ ≠ 0) (hwe : κ.kind = 1 → w (κ.e κ.i₀) = 1)
    (i l : Fin s ⊕ Fin r) : w (matrixDef_245 κ u i l) ≤ 1 := by
  by_cases hk : κ.kind = 1
  · have hM := matrix_eq_lem_28 (Int.cast_ne_zero.2 (h_step_3829 hk) : (κ.e κ.i₀ : F) ≠ 0) hu
    simp only [matrixDef_245, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM, matrixDef_89,
      Matrix.updateCol_apply]
    split_ifs with hl hi
    · rw [map_div₀, hwe hk, div_one]
      exact huw
    · rw [show -(κ.e i : F) = ((-κ.e i : ℤ) : F) by push_cast; rfl, map_div₀, hwe hk, div_one]
      exact aux_le_lem_6103 w _
    · rw [Matrix.one_apply]
      split_ifs <;> simp
  · simp only [matrixDef_245, hk, ↓reduceIte, Matrix.one_apply]
    split_ifs <;> simp

omit [NumberField F] in
theorem le_of_matrix_lem_38 (h_step_47252 : matrixDef_112) (h_step_35789 : AuxNs277) {w : AbsoluteValue F ℝ}
    (hna : IsNonarchimedean w) {M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F}
    (hM : ∀ l k, w (M l k) ≤ 1) :
    (∀ l i, w ((aux_decl_115 M (matrixDef_161 w M)).1 l i) ≤ 1) ∧
      ∀ i k, w ((aux_decl_115 M (matrixDef_161 w M)).2 i k) ≤ 1 := by
  unfold aux_decl_115
  split_ifs with h
  · set τ := matrixDef_161 w M
    obtain ⟨Y, B, h_step_49671⟩ := h_step_35789 F _ _ M τ h
    have hF := Classical.epsilon_spec (p := fun p : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F ×
      Matrix (Fin (s + r)) (Fin (s + r)) F => AuxNs169 M τ p.1 p.2) ⟨(Y, B), h_step_49671⟩
    have hτ : ∀ i l, w (One.aux_sym_14 M τ i l) ≤ w (lead M τ i.succ) := by
      obtain ⟨τ', h', hp⟩ := h_step_47252 F _ w _ M τ (h (Fin.last _))
      exact (Classical.epsilon_spec (p := fun τ : Fin (s + r) ≃ Fin s ⊕ Fin r =>
        (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.aux_sym_14 M τ i l) ≤ w (lead M τ i.succ))
        ⟨τ', h', fun i => (hp i).1⟩).2
    obtain ⟨hY, hB, -⟩ := hF.2.2.2.2.2 w hτ 1 (Or.inr ⟨le_rfl, hna⟩)
    exact ⟨hY, fun i k => by simpa using hB k 1 (fun l => hM l k) i⟩
  · refine ⟨hM, fun i k => ?_⟩
    change w ((1 : Matrix (Fin (s + r)) (Fin (s + r)) F) i k) ≤ 1
    rw [Matrix.one_apply]
    split_ifs <;> simp

end AuxNs1958
open AuxNs1958

theorem aux_lem_8288 : AuxNs1958 := by
  intro h_step_47252 h_step_35789 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j w i
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hK, hMin, -⟩ := hP
  obtain ⟨hu, -, hfin, -⟩ := hK
  obtain ⟨h_step_26446, h_step_38824, -, huw, aux_sym_4200, aux_sym_3753⟩ := hfin w
  have h_step_22970 := (hu false).1
  obtain ⟨h_step_19888, horder⟩ := hC.2.1 (d.κ₁ w) h_step_26446
    fun j => matrixDef_161 w.1 (d.aux_sym_3876 ch (d.κ₁ w) j)
  replace h_step_19888 : ch.shape (d.placeDef_4 ch w) = d.κ₁ w := h_step_19888
  replace horder : ch.order (d.placeDef_4 ch w) =
      fun j : Fin (s + 1) => matrixDef_161 w.1 (d.aux_sym_3876 ch (d.κ₁ w) j) := horder
  have hΦ : ∀ a b, w (matrixDef_245 (d.κ₁ w) (d.u false) a b) ≤ 1 :=
    le_of_place_lem_119 h_step_22970 huw h_step_26446.2.2 fun h => (aux_sym_3753 h).2
  have hM : ∀ (aux_sym_4775 : ℕ) l aux_sym_2730, w (d.aux_sym_3876 ch (d.κ₁ w) aux_sym_4775 l aux_sym_2730) ≤ 1 := by
    intro aux_sym_4775 l aux_sym_2730
    simp only [aux_sym_3910.aux_sym_3876, h_step_38824, aux_sym_3910.aux_sym_9852, Bool.false_eq_true, ↓reduceIte,
      one_pow, Matrix.diagonal_one, Matrix.mul_one]
    by_cases hk : (aux_sym_2730 : ℕ) < aux_sym_4775 ∧ (aux_sym_2730 : ℕ) < s
    · simpa [Matrix.mul_apply, aux_sym_3910.aux_sym_288, hk] using (hMin.2.2.1 l ⟨aux_sym_2730, hk.2⟩).1 w
    · simpa [Matrix.mul_apply, aux_sym_3910.aux_sym_288, hk] using hΦ l (ch.π aux_sym_4775 aux_sym_2730)
  have hfac : ∀ j₀ : Fin (s + 1),
      (∀ l i, w ((d.matrixDef_282 ch (d.placeDef_4 ch w) j₀).1 l i) ≤ 1) ∧
        ∀ i k', w ((d.matrixDef_282 ch (d.placeDef_4 ch w) j₀).2 i k') ≤ 1 := by
    intro j₀
    rw [aux_sym_3910.matrixDef_282, h_step_19888, horder]
    dsimp only
    rw [Fin.ofNat_val_eq_self]
    exact le_of_matrix_lem_38 h_step_47252 h_step_35789 (fun x y => w.add_le x y) (hM j₀)
  have h_step_17731 := hfac (j.getD 0)
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · simpa [aux_sym_3711.aux_sym_201, aux_sym_3910.aux_sym_8509, aux_sym_3910.aux_sym_77, h_step_19888, h_step_38824] using huw
  · simpa [aux_sym_3711.aux_sym_201, aux_sym_3910.aux_sym_8509, aux_sym_3910.aux_sym_77, h_step_19888, h_step_38824] using (aux_sym_4200 l).1
  · simp only [aux_sym_3711.aux_sym_201, aux_sym_3910.aux_sym_8509, aux_sym_3910.aux_sym_77, h_step_19888, h_step_38824, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    convert (aux_sym_4200 l).2 using 2
    by_cases aux_sym_969 : (d.κ₁ w).kind = 2 <;>
      simp only [aux_sym_969, ↓reduceIte, pow_one, pow_zero, add_zero, zpow_add₀ h_step_22970, zpow_one, zpow_neg,
        div_eq_mul_inv, mul_inv, inv_inv] <;> ring
  · simp only [aux_sym_3711.aux_sym_201, aux_sym_3910.aux_sym_8509, aux_sym_3910.aux_sym_77, h_step_19888, h_step_38824, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact h_step_17731.1 _ _ | simp
  · simp only [aux_sym_3711.aux_sym_201, aux_sym_3910.aux_sym_8509, aux_sym_3910.aux_sym_77, h_step_19888, h_step_38824, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact h_step_17731.1 _ _ | simp
  · simp [aux_sym_3711.aux_sym_201, aux_sym_3910.aux_sym_8509, aux_sym_3910.aux_sym_77, aux_sym_3910.aux_sym_9852, h_step_19888, h_step_38824]
  · simpa [aux_sym_3711.aux_sym_201, aux_sym_3910.aux_sym_8509, aux_sym_3910.aux_sym_77] using h_step_17731.2 q.1 q.2

end aux_sym_5167.AuxNs1036
