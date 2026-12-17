import Proofs.Matrix.MatrixZmodPrime10

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs1517
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs5507 aux_sym_5167.aux_sym_10058 aux_sym_10020

theorem aux_lem_17842 : auxDef_11087 := by
  intro h_step_45702 aux_sym_3530 h_step_42902 h_step_1523 h_step_29371 p _ _ W n ζ ξ κ l ι _ _ dep E s hp h_step_32633 hC hE
  have hj : ∀ β : aux_sym_9450.aux_sym_384 dep, aux_sym_10603 dep β < n := fun β => lt_of_lt_of_le β.2 (h_step_32633 β.1.1)
  obtain ⟨b, hb⟩ := hC.action (aux_sym_10603 dep) hj E hE
  let d : AuxStruct249 ζ κ (aux_sym_10603 dep) E := ⟨hC.exact, hj, hE, b⟩
  choose c₁ hc₁ using fun β : aux_sym_9450.aux_sym_384 dep => h_step_45702 p (b.X β) (b.aux_sym_6360 β) hp
  let aux_sym_8248 : (ι → AuxNs265 p) → ι → AuxNs265 p := fun y i => (WittVector.frobenius)^[dep i - 1] (y i)
  choose c₂ hc₂ using fun q : aux_sym_9450.aux_sym_384 dep × s => hb q.1 (aux_sym_8248 q.2.1 q.1.1.1)
  obtain ⟨C, h_step_8670⟩ := (Set.finite_range (Sum.elim c₁ c₂)).bddAbove
  have hK₁ : ∀ β, c₁ β ≤ ⌈C⌉₊ := fun β => (h_step_8670 ⟨Sum.inl β, rfl⟩).trans (Nat.le_ceil C)
  have hK₂ : ∀ q, c₂ q ≤ ⌈C⌉₊ := fun q => (h_step_8670 ⟨Sum.inr q, rfl⟩).trans (Nat.le_ceil C)
  refine ⟨d, Fintype.card (aux_sym_9450.aux_sym_384 dep) * ⌈C⌉₊, ?_⟩
  filter_upwards [eventually_all.2 hc₁, eventually_all.2 hc₂] with D h_step_41229 h_step_1551
  choose u hu using h_step_41229
  let u' : ∀ β, AuxNs6210 (d.aux_decl_299 β) D (⌈C⌉₊ : ℕ) := fun β => (u β).mono (hK₁ β)
  obtain ⟨w, hw⟩ := aux_sym_3530 p W n ζ κ (aux_sym_10603 dep) E d D ⌈C⌉₊ u'
  refine ⟨w, fun y hy x hx T a => ?_⟩
  have hsplit := h_step_1523 p W n ζ ξ κ dep E (aux_sym_8248 y) hj hC.aux_sym_5969 hE (h_step_42902 p dep (aux_sym_8248 y))
  have h_step_5827 : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have ht : ∀ β, AuxNs4561 ((u' β).U (x β)).1 (d.aux_decl_299 β 0).up
      (ξ E (matrixDef_179 β (aux_sym_8248 y β.1.1)) (Pi.single ((), ⟨β.1.2, hj β⟩) 1)) ((⌈C⌉₊ : ℕ) / (p : ℝ) ^ D) := by
    intro β
    have hn := (aux_iff_lem_300.1 (h_step_1551 ⟨β, y, hy⟩ (x β) (hx β))).1
    rw [← hu β (x β)] at hn
    exact hn.mono (div_le_div_of_nonneg_right (hK₂ _) h_step_5827.le)
  have h_step_27897 := h_step_29371 p W n ζ κ (aux_sym_10603 dep) E d D _ u' x _ (matrixZmodFinsetDef_2 ξ E (aux_sym_8248 y)) _ hsplit.1 hsplit.2 ht T
  have hcard : (T.card : ℝ) * ((⌈C⌉₊ : ℕ) / (p : ℝ) ^ D) ≤
      ((Fintype.card (aux_sym_9450.aux_sym_384 dep) * ⌈C⌉₊ : ℕ) : ℝ) / (p : ℝ) ^ D := by
    rw [Nat.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ T)) (by positivity)
  have key := h_step_27897.mono hcard a
  rw [hw x]
  simp only [auxDef_2123, mul_one]
  exact key

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs1517
