import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix30
import Proofs.Complex.ComplexLe4
import Proofs.General.AuxLemmas1470
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly150

set_option autoImplicit false
namespace AuxNs5875.J
open aux_sym_6671 AuxNs1671
open aux_sym_4729 (AuxStruct114 aux_decl_957 aux_sym_8270)
open aux_sym_4729.J (AuxNs407 B)
abbrev aux_sym_2504 := aux_sym_4729.J.aux_sym_2504
variable {m i : ℕ} {S : aux_sym_10109} {X Y : (ℕ → ℕ) → Prop}
theorem up (h : aux_sym_2504 m i X) (m' i' : ℕ) (a : m ≤ m' := by decide) (b : i ≤ i' := by decide) : aux_sym_2504 m' i' X := fun _ g l => aux_sym_4729.J.aux_sym_2504.at h g l i' a b
theorem aux_sym_5420 (h : aux_sym_2504 m i X) (h' : aux_sym_2504 m i Y) : aux_sym_2504 m i fun F => X F ∧ Y F := fun F g l => ⟨h F g l, h' F g l⟩
theorem aux_sym_212 (j : ∀ F, AuxStruct114 F → X F → Y (aux_sym_8270 F)) (h : aux_sym_2504 m i X) : aux_sym_2504 m (1 + i) Y := aux_sym_4729.J.aux_sym_2504.aux_decl_399 fun F g l => j _ (aux_sym_4729.J.aux_lem_27188 g i) (h F g l)
theorem aux_sym_5035 {X Y : (ℕ → ℕ) → aux_sym_10109 → Prop} (j : aux_sym_10509 X Y) (p : aux_sym_2504 m i (aux_sym_703 · S)) (h : aux_sym_2504 m i (X · S)) : aux_sym_2504 m (1 + i) (Y · S) :=
  aux_sym_4729.J.aux_sym_2504.aux_decl_399 fun F g l => j _ S (p F g l) (h F g l)
theorem lo (M : AuxNs407 Y) (k n : ℕ) (j : ∀ F, AuxStruct114 F → X F → Y (aux_sym_8270^[k] (aux_sym_4729.aux_sym_17 (aux_sym_8270^[n] F)))) (h : aux_sym_2504 m i X) (a : 6 ≤ m := by decide)
    (b : n + i ≤ 999 := by decide) : aux_sym_2504 (m + 1) k Y :=
  aux_sym_4729.J.aux_sym_2504.aux_sym_17 M k (i := n + i) (fun g => by rw [Function.iterate_add_apply]; exact j _ (aux_sym_4729.J.aux_lem_27188 g i) (h _ g le_rfl)) a b
theorem aux_lem_3444 : AuxNs407 (auxDef_7254 · S) := fun F G l h D R s y k _ ξ t p w => by
  have := h D R s y k ξ t p w
  have z : 0 ≤ aux_sym_2832.aux_sym_7288.ht ξ := div_nonneg (Finset.sum_nonneg fun i _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have t0 : 0 ≤ t := nonneg_of_mul_nonneg_left (by simpa using w ∅ (by simp)) (Nat.cast_pos.2 (Module.finrank_pos (R := ℚ) (M := k)))
  have aux_sym_6612 : 0 ≤ aux_sym_2832.aux_sym_7288.finrankLogDef_3 k := div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k))) (Nat.cast_nonneg _)
  exact this.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (l R)) (by positivity))
theorem aux_lem_1980 : AuxNs407 (numberFieldFinrankDef_106 · S) := fun F G l h D R s A a y y' k₀ k _ _ b c d => (h D R s A a y y' k₀ k b c d).imp
  (fun ⟨U, N, u1, aux_sym_8753, aux_sym_10939, u4, h_step_45198⟩ => ⟨U, N, u1, aux_sym_8753, aux_sym_10939, u4.trans (pow_le_pow_right₀ (by linarith) (l R)), h_step_45198⟩) fun w T t =>
    (w T t).trans (mul_le_mul_of_nonneg_right (add_le_add_right (pow_le_pow_right₀
      (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)]) (l R)) _) (Nat.cast_nonneg _))
theorem aux_lem_8261 : AuxNs407 (auxDef_4151 · S) := fun F G l h D R s A a y y' k _ ξ b c => (h D R s A a y y' k ξ b c).imp
  (fun ⟨U, N, u1, aux_sym_8753, aux_sym_10939, u4, h_step_45198⟩ => ⟨U, N, u1, aux_sym_8753, aux_sym_10939, u4, h_step_45198.trans (pow_le_pow_right₀ (by linarith) (l R))⟩) fun w T t =>
    (w T t).trans (mul_le_mul_of_nonneg_right (add_le_add_right (pow_le_pow_right₀ (by linarith) (l R)) _) (Nat.cast_nonneg _))
theorem aux_lem_11790 (h0 : aux_sym_2832.aux_sym_7288.auxDef_6) : AuxNs407 (auxDef_2178 · S) := fun F G l h g M lv a f R aux_sym_8806 μ b 𝒢 c x d H e =>
  let ⟨ω, u, v⟩ := h g M lv a f R aux_sym_8806 μ b 𝒢 c x d H e
  ⟨ω, u.trans (pow_le_pow_right₀ (by linarith [(AuxNs893.P.aux_le_lem_3008 h0 e).2.2, Nat.cast_nonneg (α := ℝ) d]) (l R)), v⟩
theorem aux_lem_33227 : AuxNs407 (auxDef_3325 · S) := fun F G l h g r M R b lv aux_sym_8806 s δ V c =>
  let ⟨u, v, w⟩ := h g r M R b lv aux_sym_8806 s δ V c
  ⟨u, v.trans (l _), fun W o i => let ⟨P, p1, ⟨⟨k, aux_sym_5336, aux_sym_5555⟩, p2⟩, aux_sym_838⟩ := w W o i; ⟨P, p1, ⟨⟨k, aux_sym_5336.trans (l _), aux_sym_5555⟩, p2⟩, aux_sym_838⟩⟩
end AuxNs5875.J
