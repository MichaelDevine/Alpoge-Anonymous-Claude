import Proofs.General.AuxModule69

noncomputable section

namespace aux_sym_5167.AuxNs6225.Val

open Polynomial IntermediateField
open scoped NNReal

namespace IntermediateFieldValuationNs22

variable {E : Type} [Field E]

theorem aux_le_lem_8739 (w : Valuation E ℝ≥0) (n : ℕ) : w (n : E) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (w.map_add _ _).trans (max_le ih (by simp))

theorem poly_le_of_valuation_derivation_lem (hR : valuationPolyNnrealDef) (hI : AuxNs3282) [IsAlgClosed E] [CharZero E]
    (w : Valuation E ℝ≥0) (D : Derivation ℤ E E) (k : Subfield E) (γ : ℝ≥0) (N : ℕ)
    (hk : ∀ a ∈ k, γ * w (D a) ≤ w a) (d : ℕ) : d ≤ N → ∀ α : E, IsIntegral k α →
      (minpoly k α).natDegree = d → γ * w (N.factorial : E) ^ d ^ 2 * w (D α) ≤ w α := by
  classical
  set l := w (N.factorial : E)
  have aux_sym_2961 : l ≤ 1 := aux_le_lem_8739 w _
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro h_step_27621 α hα aux_sym_8921
  set p := minpoly k α
  set f := p.map (algebraMap k E) with hf
  have hfm : f.Monic := (minpoly.monic hα).map _
  have aux_sym_706 : f ≠ 0 := hfm.ne_zero
  have hfd : f.natDegree = d := by rw [hf, natDegree_map, aux_sym_8921]
  have aux_sym_6822 : f = (f.roots.map (X - C ·)).prod :=
    (IsAlgClosed.splits f).eq_prod_roots_of_monic hfm
  have hcard : f.roots.card = d := by rw [IsAlgClosed.card_roots_eq_natDegree, hfd]
  have aux_sym_5102 : ∀ b, b ∈ f.roots ↔ aeval b p = 0 := by
    intro b
    rw [mem_roots aux_sym_706, IsRoot.def, hf, eval_map, ← aeval_def]
  have h_step_56181 : α ∈ f.roots := (aux_sym_5102 α).2 (minpoly.aeval _ _)
  have hnd : f.roots.Nodup := nodup_roots ((minpoly.irreducible hα).separable.map)
  have aux_sym_1538 : 1 ≤ d := aux_sym_8921 ▸ minpoly.natDegree_pos hα
  by_cases h_step_49023 : ∀ b ∈ f.roots.erase α, l * w α ≤ w (α - b)
  · by_cases hα0 : α = 0
    · simp [hα0]
    have hcons : α ::ₘ f.roots.erase α = f.roots := Multiset.cons_erase h_step_56181
    have key := hI E w D α (f.roots.erase α) l γ ?_ hα0 ?_
    · rw [Multiset.card_erase_of_mem h_step_56181, hcard] at key
      refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le) zero_le) key
      exact pow_le_pow_of_le_one zero_le aux_sym_2961 (by rw [Nat.pred_eq_sub_one]; exact (Nat.sub_le d 1).trans (Nat.le_self_pow two_ne_zero d))
    · intro b hb
      rcases le_or_gt (w b) (w α) with h | h
      · rw [max_eq_left h]
        exact h_step_49023 b hb
      · rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right _ h]
        exact mul_le_of_le_one_left zero_le aux_sym_2961
    · intro j
      rw [hcons, ← aux_sym_6822, hf, coeff_map]
      exact hk _ (p.coeff j).2
  · push Not at h_step_49023
    obtain ⟨b₀, hb₀, h_step_2138⟩ := h_step_49023
    obtain ⟨α', h_step_52814, aux_sym_2099⟩ := (f.roots.erase α).toFinset.exists_min_image (fun b => w (α - b))
      ⟨b₀, Multiset.mem_toFinset.2 hb₀⟩
    rw [Multiset.mem_toFinset] at h_step_52814
    have h_step_32670 : α' ≠ α := ((Multiset.Nodup.mem_erase_iff hnd).1 h_step_52814).1
    have h_step_40501 : α' ∈ f.roots := Multiset.mem_of_mem_erase h_step_52814
    have h_step_32803 : w (α - α') < l * w α := (aux_sym_2099 b₀ (Multiset.mem_toFinset.2 hb₀)).trans_lt h_step_2138
    obtain ⟨a, ha, aux_sym_8854⟩ := hR E w f N α α' aux_sym_706 (hfd ▸ h_step_27621) ((mem_roots aux_sym_706).1 h_step_56181)
      ((mem_roots aux_sym_706).1 h_step_40501) h_step_32670.symm
    have h_step_30657 : derivative p ≠ 0 := by
      rw [Ne, derivative_eq_zero]
      omega
    have hpa : aeval a (derivative p) = 0 := by
      rw [aeval_def, ← eval_map, ← derivative_map, ← hf]
      exact ha
    have h_step_53615 : IsIntegral k a := IsAlgebraic.isIntegral ⟨_, h_step_30657, hpa⟩
    have h_step_13811 : (minpoly k a).natDegree ≤ d - 1 :=
      (natDegree_le_of_dvd (minpoly.dvd k a hpa) h_step_30657).trans
        ((natDegree_derivative_le p).trans (by rw [aux_sym_8921]))
    have : FiniteDimensional k k⟮a⟯ := adjoin.finiteDimensional h_step_53615
    have : Module.Free k k⟮a⟯ := Module.Free.of_divisionRing _ _
    have hK : ∀ b : k⟮a⟯, γ * l ^ (d - 1) ^ 2 * w (D b) ≤ w b := by
      intro b
      have h_step_41791 : IsIntegral k (b : E) :=
        (IsIntegral.of_finite k b).map (IsScalarTower.toAlgHom k k⟮a⟯ E)
      have h_step_16948 : (minpoly k (b : E)).natDegree ≤ d - 1 := by
        rw [← IntermediateField.minpoly_eq]
        exact (minpoly.natDegree_le b).trans ((adjoin.finrank h_step_53615).le.trans h_step_13811)
      refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le) zero_le)
        (ih _ (by omega) (by omega) (b : E) h_step_41791 rfl)
      exact pow_le_pow_of_le_one zero_le aux_sym_2961 (Nat.pow_le_pow_left h_step_16948 2)
    set g : (k⟮a⟯)[X] := (p.map (algebraMap k k⟮a⟯)).taylor (AdjoinSimple.gen k a) with hg
    have h_step_5022 : g.map (algebraMap k⟮a⟯ E) = ((f.roots.map (· - a)).map (X - C ·)).prod := by
      rw [hg, map_taylor, Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
        AdjoinSimple.algebraMap_gen, ← hf]
      conv_lhs => rw [aux_sym_6822]
      rw [taylor_apply, multiset_prod_comp, Multiset.map_map, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro b _
      simp only [Function.comp, sub_comp, X_comp, C_comp, map_sub]
      ring
    set β := α - a with hβ
    have h_step_8900 : γ * l ^ (d - 1) ^ 2 * l ^ (d - 1) * w (D β) ≤ w β := by
      by_cases h_step_45916 : β = 0
      · simp [h_step_45916]
      have key := hI E w D β ((f.roots.erase α).map (· - a)) l (γ * l ^ (d - 1) ^ 2) ?_ h_step_45916 ?_
      · rwa [Multiset.card_map, Multiset.card_erase_of_mem h_step_56181, hcard, Nat.pred_eq_sub_one] at key
      · intro x hx
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
        have h_step_55500 : w (α - α') ≤ w (α - b) := aux_sym_2099 b (Multiset.mem_toFinset.2 hb)
        have h1 : β - (b - a) = α - b := by rw [hβ]; ring
        rw [h1, mul_max_of_nonneg _ _ zero_le]
        refine max_le (aux_sym_8854.trans h_step_55500) ?_
        have h2 : b - a = (b - α) + β := by rw [hβ]; ring
        rw [h2]
        calc l * w (b - α + β) ≤ l * max (w (b - α)) (w β) :=
              mul_le_mul_of_nonneg_left (w.map_add _ _) zero_le
          _ = max (l * w (b - α)) (l * w β) := mul_max_of_nonneg _ _ zero_le
          _ ≤ w (α - b) := max_le (by
                rw [Valuation.map_sub_swap]
                exact mul_le_of_le_one_left zero_le aux_sym_2961) (aux_sym_8854.trans h_step_55500)
      · intro j
        have aux_sym_8200 : ((β ::ₘ (f.roots.erase α).map (· - a)).map (X - C ·)).prod =
            g.map (algebraMap k⟮a⟯ E) := by
          rw [h_step_5022, hβ, ← Multiset.cons_erase h_step_56181, Multiset.map_cons, Multiset.erase_cons_head]
          simp only [Multiset.map_cons]
        rw [aux_sym_8200, coeff_map]
        exact hK _
    have h_step_49909 : w β < w α := lt_of_mul_lt_mul_left (aux_sym_8854.trans_lt h_step_32803) zero_le
    have hwa : w a = w α := by
      have h3 : a = α - β := by rw [hβ]; ring
      rw [h3, Valuation.map_sub_eq_of_lt_left _ h_step_49909]
    have h_step_47264 : γ * l ^ (d - 1) ^ 2 * w (D a) ≤ w a := hK ⟨a, mem_adjoin_simple_self k a⟩
    have h_step_11354 : D α = D β + D a := by
      rw [← map_add]
      congr 1
      rw [hβ]
      ring
    have hsq : ∀ e : ℕ, e ^ 2 + e ≤ (e + 1) ^ 2 := fun e => by nlinarith
    have aux_sym_4200 : l ^ d ^ 2 ≤ l ^ (d - 1) ^ 2 * l ^ (d - 1) := by
      rw [← pow_add]
      refine pow_le_pow_of_le_one zero_le aux_sym_2961 ?_
      have := hsq (d - 1)
      rwa [Nat.sub_add_cancel aux_sym_1538] at this
    calc γ * l ^ d ^ 2 * w (D α)
        ≤ γ * (l ^ (d - 1) ^ 2 * l ^ (d - 1)) * max (w (D β)) (w (D a)) := by
          rw [h_step_11354]
          exact mul_le_mul (mul_le_mul_of_nonneg_left aux_sym_4200 zero_le) (w.map_add _ _) zero_le zero_le
      _ = max (γ * (l ^ (d - 1) ^ 2 * l ^ (d - 1)) * w (D β))
            (γ * (l ^ (d - 1) ^ 2 * l ^ (d - 1)) * w (D a)) := mul_max_of_nonneg _ _ zero_le
      _ ≤ max (w β) (w a) := by
          refine max_le_max (by rw [← mul_assoc]; exact h_step_8900) ?_
          rw [← mul_assoc]
          refine le_trans (mul_le_mul_of_nonneg_right ?_ zero_le) h_step_47264
          exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le aux_sym_2961)
      _ = w α := by rw [hwa]; exact max_eq_right h_step_49909.le

end IntermediateFieldValuationNs22

theorem aux_lem_7244 : auxDef_3337 := by
  intro hR hI E _ _ _ w D k γ N hk α hα hN
  have aux_sym_2961 : w (N.factorial : E) ≤ 1 := IntermediateFieldValuationNs22.aux_le_lem_8739 w _
  calc γ * w (N.factorial : E) ^ N ^ 2 * w (D α)
      ≤ γ * w (N.factorial : E) ^ (minpoly k α).natDegree ^ 2 * w (D α) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one zero_le aux_sym_2961 (Nat.pow_le_pow_left hN 2)) zero_le) zero_le
    _ ≤ w α := IntermediateFieldValuationNs22.poly_le_of_valuation_derivation_lem hR hI w D k γ N hk _ hN α hα rfl

end aux_sym_5167.AuxNs6225.Val
