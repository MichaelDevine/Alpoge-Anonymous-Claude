import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly45
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly7
set_option autoImplicit false

namespace AuxNs5267.AuxNs2529
open Polynomial IntermediateField aux_sym_10583
noncomputable section

theorem aux_sym_8147 : auxDef_9151 := fun k L _ _ _ _ _ n D y c g A l s aux_sym_2105 reg O o aux_sym_4826 => by_contra fun aux_sym_8494 => by
  have top : ∀ a, a ∈ auxDef_8242 k y (n + 1) := fun a => by
    rw [aux_iff_lem_405, show y '' {i | i.1 < n + 1} = Set.range y by ext; simp [Fin.is_le]]
    exact c.tb.isAlgebraic_field.isAlgebraic a
  have pa : ∀ z : Fin (n + 1) → L, aux_sym_297 z (n + 1) = ∏ i, z i := fun z => by simp [aux_sym_297, Fin.is_le]
  have aux_sym_5690 : ∀ (i : Fin (n + 1)) (z : L), y i - z ∈ auxDef_8242 k y i → z ≠ 0 := fun i z a b => aux_lem_7887 c.tb.1 i
    (isAlgebraic_algebraMap (⟨_, by simpa [b] using a⟩ : auxDef_8242 k y i))
  replace aux_sym_8494 : ∀ z : Fin (n + 1) → L, (∀ i : Fin (n + 1), y i - z i ∈ auxDef_8242 k y i) → ∀ i, O.valuation (s i) ≤ O.valuation (g * ∏ j, z j) ^ A :=
    fun z b i => (Finset.le_sup (f := fun i => O.valuation (s i)) (Finset.mem_univ i)).trans
      (not_lt.1 fun e => aux_sym_8494 ⟨z, fun j => ⟨aux_sym_5690 j _ (b j), aux_iff_lem_405.1 (b j)⟩, e⟩)
  choose H hH using fun i => IsAlgClosed.exists_pow_nat_eq (s i) aux_sym_2105
  have aux_sym_6713 : ∀ i, g * (H i / g) = H i := fun i => (eq_or_ne g 0).elim (fun z => by
    have : s i = 0 := by simpa [z, aux_sym_2105.ne'] using aux_sym_8494 y (by simp) i
    rw [z, zero_mul, (pow_eq_zero_iff aux_sym_2105.ne').1 ((hH i).trans this)]) (mul_div_cancel₀ _)
  obtain ⟨W, z, a, i₀, o', -, b, aux_sym_4725, aux_sym_7356, e⟩ := aux_sym_8097 c.tb.1 (n + 1) le_rfl O o 
    (by_contra fun u => aux_sym_4826 (eq_top_iff.2 fun a _ => by_contra fun m => u ⟨a, top a, m⟩)) l (fun i => H i / g) (fun _ => top _) fun z b i => by
      have := aux_sym_8494 z b i
      rw [← hH, map_pow, pow_le_pow_iff_left₀ zero_le' zero_le' aux_sym_2105.ne', map_mul] at this
      rw [pa, map_div₀]
      exact div_le_of_le_mul₀ zero_le' zero_le' (this.trans_eq (mul_comm _ _))
  have aux_sym_6643 : ∀ i, z i / a i ≠ 0 := fun i => div_ne_zero (aux_sym_5690 i _ (b i).1) (b i).2.2
  obtain ⟨ε, e1, e2, aux_sym_7858⟩ : ∃ ε : Fin (n + 1) → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ (∀ i, i ≠ i₀ → ε i = 1) ∧
      W.valuation ((z i₀ / a i₀) ^ ε i₀) < 1 := by
    rcases not_and_or.1 aux_sym_4725 with u | u <;> replace u := (div_lt_one₀ (zero_le'.trans_lt (not_le.1 u))).2 (not_le.1 u)
    · exact ⟨Function.update 1 i₀ (-1), fun i => by by_cases r : i = i₀ <;> simp [r], fun i r => by simp [r], by
        rwa [Function.update_self, zpow_neg_one, inv_div, map_div₀]⟩
    · exact ⟨1, fun _ => .inl rfl, fun _ _ => rfl, by rwa [Pi.one_apply, zpow_one, map_div₀]⟩
  have kill : ∀ (i : Fin (n + 1)), ∀ x ∈ auxDef_8242 k y i, D i x = 0 := fun i x m => (Submodule.mem_bot _).1 (aux_lem_3550 (D i) _ ⊤
    (fun _ _ => mem_top) ⊥ (Set.forall_mem_image.2 fun j r => (Submodule.mem_bot _).2 ((c.dual i j).trans (if_neg (Fin.ne_of_gt r))))
      mem_top (aux_iff_lem_405.1 m))
  have mm : ∀ i j : Fin (n + 1), i < j → z i / a i ∈ auxDef_8242 k y j := fun i j r => div_mem (aux_mem_lem_1929 r (b i).1) (aux_le_lem_7413 r.le (b i).2.1)
  obtain ⟨π, p0, p1⟩ : ∃ π : Equiv.Perm (Fin (n + 1)), π 0 = i₀ ∧ ∀ i : Fin n, π i.succ = i₀.succAbove i.rev :=
    ⟨((finSuccEquiv n).trans Fin.revPerm.optionCongr).trans (finSuccEquiv' i₀).symm, by simp, by simp⟩
  have aux_sym_7356 := fun i : Fin n => aux_sym_7356 _ (i₀.succAbove i.rev).2 (i₀.succAbove_ne _)
  have jac : W.valuation (auxDef_7729 D fun i => (z (π i) / a (π i)) ^ ε (π i)) * W.valuation (∏ i, z i) = 1 := by
    obtain ⟨M, hM⟩ : ∃ M : Matrix _ _ L, M = .of fun r i => D r ((z i / a i) ^ ε i) / (z i / a i) ^ ε i := ⟨_, rfl⟩
    have t : M.BlockTriangular id := fun r i u => by rw [hM, Matrix.of_apply, kill r _ (zpow_mem (mm i r u) _), zero_div]
    have u : ∀ i, W.valuation (M i i * z i) = 1 := fun i => by
      have d := kill i _ (b i).1
      rw [map_sub, c.dual, if_pos rfl, sub_eq_zero] at d
      have := aux_sym_5690 i _ (b i).1
      have := (b i).2.2
      have := zpow_ne_zero (ε i) (aux_sym_6643 i)
      have : M i i * z i = ε i := by
        rw [hM, Matrix.of_apply, Derivation.leibniz_zpow, Derivation.leibniz_div_const _ _ _ (kill i _ (b i).2.1), ← d,
          zpow_sub_one₀ (aux_sym_6643 i), smul_eq_mul, smul_eq_mul, zsmul_eq_mul]
        generalize (z i / a i) ^ ε i = w at *
        field_simp
      rcases e1 i with u | u <;> simp [this, u, -map_mul]
    rw [show (auxDef_7729 D fun i => (z (π i) / a (π i)) ^ ε (π i)) = (M.submatrix id π).det from hM ▸ rfl, Matrix.det_permute',
      Matrix.det_of_upperTriangular t, map_mul, mul_assoc, ← map_mul W.valuation (∏ i, M i i), ← Finset.prod_mul_distrib, map_prod,
      Finset.prod_eq_one fun i _ => u i]
    rcases Int.units_eq_one_or π.sign with u | u <;> simp [u]
  have aux_sym_755 : ∀ i, ε (i₀.succAbove i) = 1 := fun i => e2 _ (i₀.succAbove_ne i)
  refine (reg W (fun i => (z (π i) / a (π i)) ^ ε (π i)) ⟨o', zpow_ne_zero _ (aux_sym_6643 _), by simpa only [p0] using aux_sym_7858, fun P r => ?_⟩).not_ge ?_
  · simp only [p1, aux_sym_755, zpow_one]
    refine le_antisymm ?_ (aux_lem_150 o' _ (fun i => auxDef_8242 k y (i₀.succAbove i.rev)) (fun i => ⟨aux_sym_7356 i, fun j u =>
      mm _ _ (Fin.succAbove_lt_succAbove_iff.2 (Fin.rev_lt_rev.2 u))⟩) P r)
    exact ((Over.mvpoly_ideal_iff_lem o' fun i => (W.valuation_le_one_iff _).1 (aux_sym_7356 i).1).choose_spec.2 P).1
  refine (mul_le_mul_right (Finset.sup_le fun i _ => ?_ : aux_sym_9734 W s ≤ (W.valuation (∏ i, z i) * W.valuation g) ^ A) _).trans_eq
    (by rw [← mul_pow, ← mul_assoc, jac, one_mul])
  rw [← hH, ← aux_sym_6713, map_pow, map_mul, mul_comm, ← pa]
  exact pow_le_pow_left' (mul_le_mul_left (e i) _) _

end
end AuxNs5267.AuxNs2529
