import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace56
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly69
import Proofs.NumberField.NumberFieldPlaceFinrankLt5

noncomputable section

namespace aux_sym_5167.AuxNs436

open aux_sym_4157 NumberField MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934
open Fintype (card)

namespace AuxNs4363

theorem of_number_field_lem_87 {ι F : Type} [Fintype ι] [Field F] [NumberField F] {x : ι → F} {g g₁ e e₁ : ℕ} {Λ Λ₁ : ℝ}
    (hg : g ≤ g₁) (he : e₁ ≤ e) (hΛ : Λ₁ ≤ Λ) (h : auxDef_182 g₁ e₁ Λ₁ x) : auxDef_182 g e Λ x := by
  obtain ⟨s, hs, u, htan, h_step_26873, heq, hinf, hfin⟩ := h
  refine ⟨s, hs.trans he, u, fun a p hp => htan a p (AuxNs2150.aux_sym_6714 hg hp), fun n hn T => ?_, heq,
    fun v a l => (hinf v a l).trans (Real.exp_le_exp.2 hΛ), hfin⟩
  rcases h_step_26873 n (hn.trans hg) T with h | h
  · exact Or.inl (AuxNs2150.aux_lem_7501 he h)
  · exact Or.inr h

theorem of_number_field_lem_13 {ι F : Type} [Fintype ι] [Field F] [NumberField F] {x : ι → F} {g e : ℕ} (Λ : ℝ)
    (hx : ∀ l, aux_sym_6190 e fun _ : Fin 1 => x l) : auxDef_182 g e Λ x := by
  refine ⟨0, Nat.zero_le _, fun a => a.elim0, fun a => a.elim0, fun n _ T => ?_, fun _ _ _ _ a => a.elim0,
    fun _ a => a.elim0, fun _ => ⟨fun a => a.elim0, fun a => a.elim0,
      fun _ _ _ => ⟨0, by simp, fun _ => by simp, fun a => a.elim0⟩⟩⟩
  rcases n with _ | n
  · exact Or.inr (linearIndependent_empty_type)
  · left
    obtain ⟨H, h0, hb, he⟩ := hx (T 0)
    have hf : Function.Injective fun _ : Fin 1 => (0 : Fin (n + 1)) := fun a b _ => Subsingleton.elim a b
    refine ⟨rename (fun _ : Fin 1 => (0 : Fin (n + 1))) H,
      fun h => h0 (rename_injective _ hf (h.trans (map_zero _).symm)),
      (aux_lem_31905 (Fin 1) (Fin (n + 1)) e 0 H 0).2.2.2.2.2.2.2.2.2.1 hb _, ?_⟩
    rw [aeval_rename]
    exact he

end AuxNs4363

open AuxNs4363 in
theorem aux_lem_13994 : auxDef_2962 := by
  intro base aux_sym_2099 G H G' _ hGH hL adjoin deep low g ι F _ _ _ x hι hF hx0
  have hH := hL.1
  obtain ⟨J, aux_sym_5952⟩ : ∃ J, J = ∑ l, ht (x l) := ⟨_, rfl⟩
  rw [← aux_sym_5952]
  have h_step_35628 : 0 ≤ J := aux_sym_5952 ▸ Finset.sum_nonneg fun l _ => AuxNs3019.aux_sym_6339 (x l)
  have hxJ : ∀ l, ht (x l) ≤ J := fun l =>
    aux_sym_5952 ▸ Finset.single_le_sum (fun l _ => AuxNs3019.aux_sym_6339 (x l)) (Finset.mem_univ l)
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, g₀ = 2 * (g + 1) ^ 2 := ⟨_, rfl⟩
  have h_step_13593 : g ≤ g₀ := by rw [hg₀]; nlinarith
  have h1 : g + 1 ≤ H^[1] g := Nat.succ_le_of_lt (hH.aux_sym_117 g)
  have h2 : 2 ≤ H^[1] g := (Nat.le_add_left 2 g).trans (hH.aux_le_lem_2123 g)
  have h_step_5742 : g₀ ≤ H^[3] g := by
    rw [hg₀]
    exact hH.aux_sym_351 (i := 2) (hH.up h2 (by norm_num)) (hH.aux_sym_32 (i := 1) h1 h2)
  have hb : H (H g₀) ≤ G' g := hL.le (hH.aux_le_lem_6 (hH.aux_le_lem_6 h_step_5742)) (by norm_num)
  by_cases h_step_41736 : J < H g₀
  · refine of_number_field_lem_87 le_rfl hb le_rfl (of_number_field_lem_13 _ fun l => ?_)
    exact (low (H g₀) F (x l)).1 (hF.trans (h_step_13593.trans (hH.aux_sym_117 _).le)) ((hxJ l).trans h_step_41736.le)
  · have h_step_34892 : (H g₀ : ℝ) ≤ J := not_lt.1 h_step_41736
    have h_step_31738 : (1 : ℝ) ≤ J := (Nat.one_le_cast.2 (Nat.one_le_of_lt (hH.aux_sym_117 g₀))).trans h_step_34892
    have h_step_34781 : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast hF
    have h_step_51815 : (2 * g : ℝ) ≤ g₀ := by rw [hg₀]; push_cast; nlinarith
    obtain ⟨X₀, h_step_36059⟩ := base
    have hcard : card (ι × Fin (finrank ℚ F + 1)) ≤ g₀ := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact (Nat.mul_le_mul hι (Nat.add_le_add_right hF 1)).trans (by rw [hg₀]; nlinarith)
    have h_step_43670 : ∀ t : ι × Fin (finrank ℚ F + 1), ht ((minpoly ℚ (x t.1)).coeff t.2) ≤ g₀ * J := fun t =>
      calc ht ((minpoly ℚ (x t.1)).coeff t.2) ≤ finrank ℚ F * (ht (x t.1) + 1) := aux_sym_2099 F (x t.1) t.2
        _ ≤ g * (J + J) := mul_le_mul h_step_34781 (add_le_add (hxJ _) h_step_31738)
          (by linarith [AuxNs3019.aux_sym_6339 (x t.1)]) (by positivity)
        _ = (2 * g) * J := by ring
        _ ≤ g₀ * J := mul_le_mul_of_nonneg_right h_step_51815 h_step_35628
    obtain ⟨X', ε, g₁, ⟨a, ha, -⟩, hg₁, h_step_15109, h_step_47722⟩ :=
      adjoin X₀ g₀ J (ι × Fin (finrank ℚ F + 1)) (fun t => (minpoly ℚ (x t.1)).coeff t.2) hcard h_step_43670
        (h_step_36059 H g₀ J h_step_34892)
    have h_step_34859 : g ≤ g₁ := h_step_13593.trans hg₁
    have hD := deep X' g₁ J ι F x (fun l k => a (l, k)) h_step_47722 (hι.trans h_step_34859) (hF.trans h_step_34859) hx0
      fun l k => ha (l, k)
    refine of_number_field_lem_87 h_step_34859 ((hGH g₁).trans ((hH.1 h_step_15109).trans hb)) ?_ hD
    exact div_le_div_of_nonneg_left h_step_35628 (by positivity) (by exact_mod_cast Nat.add_le_add_right h_step_34859 1)

end aux_sym_5167.AuxNs436
