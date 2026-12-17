import Proofs.Matrix.MatrixDetComplexNeZero5
import Proofs.Matrix.MatrixDetComplexNeZero2
import Proofs.Matrix.MatrixSubmoduleLinearMapEq3

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.P
open aux_sym_9078 Matrix Complex
open aux_sym_9078.aux_sym_5475 (complexDef_360 aux_sym_6959 sym aux_sym_1184 aux_sym_7103)
open AuxNs119

theorem aux_lem_6127 : auxDef_766 := fun aux_sym_7527 tm aux_sym_4847 g M hM => by
  obtain ⟨Λ₁, Λ₂⟩ := aux_sym_8482 hM
  have N := (aux_le_lem_5009 g).2
  have h_step_51148 : (((M / 2 : ℕ) : ℝ))⁻¹ ≤ (aux_sym_6 g : ℝ) ^ (-16 : ℤ) := by
    rw [_root_.zpow_neg, zpow_ofNat]
    exact inv_anti₀ (by positivity) (by exact_mod_cast Λ₂)
  have h_step_36708 : (aux_sym_6 g : ℝ) ^ (-16 : ℤ) ≤ 1 / 2 := (zpow_le_zpow_right₀ (by linarith) (show -16 ≤ -1 by norm_num)).trans (by
    rw [_root_.zpow_neg_one, one_div]
    exact inv_anti₀ two_pos (by linarith))
  have ke : ∀ (i i' : Option (Fin g)) j, (0 : ℝ) ≤ (aux_sym_2758 i + aux_sym_2758 i') j ∧ ((aux_sym_2758 i + aux_sym_2758 i') j : ℝ) ≤ 2 := fun i i' j => by
    have : ∀ i : Option (Fin g), 0 ≤ aux_sym_2758 i j ∧ aux_sym_2758 i j ≤ 1 := fun i => by
      cases i
      exacts [⟨le_rfl, zero_le_one⟩, by rw [aux_sym_2758, Option.elim, Pi.single_apply]; split_ifs <;> omega]
    have a := this i
    have b := this i'
    rw [Pi.add_apply]
    exact ⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩
  have ne : ∀ v ∈ aux_sym_6687 g, ∀ i j c, aux_sym_4578 M (aux_sym_2758 i + aux_sym_2758 j) c 1 v ≠ 0 := fun v aux_sym_6589 i j c z => by
    have a := (aux_sym_4847 g _ (fun l => (aux_sym_2758 i + aux_sym_2758 j) l - (c (.inr l) % 2 : ℕ) / M) (fun l => (c (.inl l) % 2 : ℕ) / M) [] Λ₁
      (fun l => by
        have : ((c (.inr l) % 2 : ℕ) : ℝ) / M ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.2 (by
          have := (Nat.two_pow_pos _).trans_le Λ₁
          omega)) M.cast_nonneg
        have : 0 ≤ ((c (.inr l) % 2 : ℕ) : ℝ) / M := by positivity
        exact abs_le.2 ⟨by linarith [ke i j l], by linarith [ke i j l]⟩) (by simp) v aux_sym_6589).2.1
    simp only [if_true, List.map_nil, List.prod_nil, one_div] at a
    rw [show aux_sym_10448 _ _ _ (fun _ => 1) v = 0 from z, zero_div, zero_sub, norm_neg, norm_one] at a
    linarith
  obtain ⟨L, hL⟩ : ∃ L : (Fin g → ℤ) → complexDef_360 g → ℂ, ∀ k v,
    ex ((fun j => (k j : ℂ)) ⬝ᵥ sym v *ᵥ (fun j => (k j : ℂ)) / 2) = L k v := ⟨_, fun _ _ => rfl⟩
  have h_step_43083 : ∀ k v, L k v ≠ 0 := fun k v => hL k v ▸ AuxNs6879.aux_ne_zero_lem_866 _
  have e : ∀ i i' (l : List (Fin g)), l.length ≤ 2 → aux_sym_2464 (fun v => (aux_sym_6 g : ℝ) ^ (-16 : ℤ) * (l.map fun j =>
      (aux_sym_6666 v j j ^ 2)⁻¹).prod) fun v => aux_sym_4578 M (aux_sym_2758 i + aux_sym_2758 i') 0 (fun u => (l.map fun j => u j - (aux_sym_2758 i + aux_sym_2758 i') j).prod) v /
        L (aux_sym_2758 i + aux_sym_2758 i') v - if l = [] then 1 else 0 := fun i i' l hl => by
    have a := aux_sym_4847 g _ (fun j => (aux_sym_2758 i + aux_sym_2758 i') j) 0 l Λ₁ (fun j => abs_le.2 ⟨by linarith [ke i i' j], by
      linarith [ke i i' j]⟩) hl
    generalize aux_sym_2758 i + aux_sym_2758 i' = k at a
    refine congr tm (mono tm a fun v _ => ?_) fun v _ => by simp [aux_sym_4578, ← hL, Pi.zero_def]
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right h_step_51148 (List.prod_nonneg fun x hx => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      positivity)
  have e₀ := fun i i' => ((tm g _ 0 _ 0).2.2.1 (e i i' [] (by simp))).2.2.2 fun _ _ => (mul_one _).trans_le h_step_36708
  simp only [if_true, add_sub_cancel, List.map_nil, List.prod_nil, mul_one] at e₀
  have aux_sym_8292 : ∀ i i', aux_sym_2464 (fun _ => 4 * (aux_sym_6 g : ℝ) ^ (-16 : ℤ)) (aux_sym_6360 M (aux_sym_2758 i + aux_sym_2758 i')) := fun i i' =>
    congr tm (mono tm (mul tm (e₀ i i').2 (const tm (2 * Real.pi * I)⁻¹)) fun v _ => by
      have : ‖(2 * Real.pi * I : ℂ)⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ (by simp [abs_of_pos Real.pi_pos]; linarith [Real.pi_gt_three])
      have := mul_le_of_le_one_right (show 0 ≤ (aux_sym_6 g : ℝ) ^ (-16 : ℤ) by positivity) this
      simp only [Pi.mul_apply, Pi.ofNat_apply]
      linarith) fun v _ => by rw [aux_sym_6360, hL, div_eq_mul_inv (log _)]; rfl
  have z : aux_sym_2758 (none : Option (Fin g)) = 0 := rfl
  have ψ : ∀ p, aux_sym_2464 (fun _ => 16 * (aux_sym_6 g : ℝ) ^ (-16 : ℤ)) fun v : complexDef_360 g => aux_sym_18 M v p := fun p =>
    congr tm (mono tm (add tm (add tm (add tm (aux_sym_8292 (some p.1.1) (some p.1.2)) (aux_sym_191 (aux_sym_8292 (some p.1.1) none)))
      (aux_sym_191 (aux_sym_8292 (some p.1.2) none))) (aux_sym_8292 none none)) fun _ _ => by linarith) fun v _ => by
        simp only [aux_sym_18, z, add_zero, sub_eq_add_neg]
  have Ψ : aux_sym_9930 (-15) 0 0 fun v : complexDef_360 g => sym (aux_sym_18 M v) := .aux_sym_302 tm (n := -16) N fun i j => by
    simp only [sym, of_apply, zpow_zero, mul_one]
    split_ifs <;> exact ψ _
  have ψ' : ∀ p, aux_sym_2464 (fun _ => 1 / (aux_sym_6 g : ℝ) ^ 4) fun v : complexDef_360 g => aux_sym_18 M v p := fun p => by
    simpa [sym, p.2, zpow_ofNat] using (Ψ.le tm : aux_sym_9930 (-4) 0 0 _) p.1.1 p.1.2
  have D : aux_sym_9930 (-15) 0 (-1) fun v : complexDef_360 g => aux_sym_5487 M v - 1 := .aux_sym_302 tm (n := -16) (κ := 4) (by linarith) fun i j =>
    congr tm (mono tm (mul tm (e (some i) none [j] (by simp)) (e₀ (some i) none).1) fun v _ => by
      simp only [List.map, List.prod_cons, List.prod_nil, Pi.ofNat_apply, zpow_zero, _root_.zpow_neg_one]
      linarith) fun v aux_sym_6589 => by
      have a := (aux_lem_19156 aux_sym_7527 hM (aux_sym_2758 (some i)) 0).sub' aux_sym_7527 (aux_mem_lem_1557 aux_sym_7527 aux_sym_6589) (aux_lem_2488 aux_sym_7527 j) (of_complex_lem_737 aux_sym_7527 (aux_sym_2758 (some i) j))
      have b := (aux_lem_19156 aux_sym_7527 hM (aux_sym_2758 (some i)) 0).aux_sym_828 (v := v) (aux_sym_2758 (some i) j) fun _ => 1
      have n := ne v aux_sym_6589 (some i) none 0
      have l := h_step_43083 (aux_sym_2758 (some i)) v
      simp only [z, add_zero, List.map, List.prod_cons, List.prod_nil, mul_one, Pi.one_def] at b n ⊢
      rw [a, b, if_neg (by simp), Matrix.sub_apply, show (1 : aux_sym_3628 g) i j = aux_sym_2758 (some i) j by
        simp [aux_sym_2758, one_apply, Pi.single_apply, eq_comm], aux_sym_5487, of_apply, Pi.one_def]
      field
  have m : aux_sym_9930 (-15) (-1) (-1) (aux_decl_370 (g := g) M) := .aux_sym_302 tm (n := -16) (κ := 4) (by linarith) fun i j =>
    congr tm (mono tm (mul tm (e none none [i, j] (by simp)) (e₀ none none).1) fun v _ => by
      simp only [List.map, List.prod_cons, List.prod_nil, Pi.ofNat_apply, _root_.zpow_neg_one]
      linarith) fun v aux_sym_6589 => by
      have l := h_step_43083 0 v
      simp only [z, add_zero, List.map, List.prod_cons, List.prod_nil, mul_one, Pi.zero_apply, Int.cast_zero, sub_zero]
      rw [if_neg (by simp), aux_decl_370, of_apply, aux_sym_8380, Pi.one_def]
      field
  obtain ⟨d, G⟩ := aux_sym_97 tm D (H := fun v => (2 * Real.pi * I : ℂ) • aux_decl_370 M v) (.aux_sym_302 tm (n := -15)
    (κ := 2 * ‖(2 * Real.pi * I : ℂ)‖) (by simp [abs_of_pos Real.pi_pos]; linarith [Real.pi_lt_four]) fun i j =>
      mono tm (mul tm (const tm _) (m i j)) fun _ _ => (mul_assoc _ _ _).ge) Ψ
  simp only [add_sub_cancel] at d G
  refine ⟨ψ', fun i j => congr tm (G i j) fun v _ => by rw [aux_sym_4202, show sym (v + _) = _ from linearMapDef_78.map_add _ _]; rfl,
    fun v aux_sym_6589 => ⟨ne v aux_sym_6589, d v aux_sym_6589, det_ne_zero_lem_30 aux_sym_6589 (d v aux_sym_6589) ψ', fun p => ?_⟩⟩
  have x : ∀ i i', aux_sym_4578 M (aux_sym_2758 i + aux_sym_2758 i') 0 1 v = ex (aux_sym_6360 M (aux_sym_2758 i + aux_sym_2758 i') v) * L (aux_sym_2758 i + aux_sym_2758 i') v := fun i i' => by
    rw [aux_sym_6360, hL, ex, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log (div_ne_zero (ne v aux_sym_6589 _ _ _) (h_step_43083 _ _)),
      div_mul_cancel₀ _ (h_step_43083 _ _)]
  have x₁ := fun i => x i none
  have n := fun i => ne v aux_sym_6589 i none 0
  simp only [z, add_zero] at x₁ n
  have s : ∀ i : Fin g, (fun j => (aux_sym_2758 (some i) j : ℂ)) = Pi.single i 1 := fun i => funext fun j => by
    simp [aux_sym_2758, Pi.single_apply]
  rw [eq_div_iff (mul_ne_zero (n _) (n _)), aux_sym_8380, ← z, x, x₁, x₁, x₁]
  simp only [← hL, ← AuxNs6879.aux_lem_32162, Pi.add_apply, Int.cast_add]
  rw [show (fun j => (aux_sym_2758 (some p.1.1) j : ℂ) + aux_sym_2758 (some p.1.2) j) = _ from congrArg₂ (· + ·) (s _) (s _), s, s, aux_sym_18,
    show v p = sym v p.1.1 p.1.2 by simp [sym, p.2]]
  refine congrArg _ ?_
  simp [z, mulVec_add, aux_lem_21318 v p.1.1 p.1.2, ← Pi.zero_def]
  ring

end aux_sym_3620.P
