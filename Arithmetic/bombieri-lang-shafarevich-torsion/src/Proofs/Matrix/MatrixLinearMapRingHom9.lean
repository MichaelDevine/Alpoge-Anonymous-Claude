import Proofs.Matrix.MatrixLinearMapRingHomEq5
import Proofs.NumberField.NumberFieldMatrixLinearMap6
import Proofs.NumberField.NumberFieldMatrixLinearMap
import Proofs.Matrix.MatrixLinearMapRingHom8

open AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Module
noncomputable section
namespace aux_sym_4240.aux_sym_7528

variable {K M : AuxStruct297} {A B C : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A}
variable {T : aux_sym_9092 (AuxNs4571 (Fin g)) ≃ₗ[ℚ] aux_sym_9092 (AuxNs4571 (Fin g))} {l : ℕ}

theorem aux_sym_5085.lift (h : aux_sym_3305 A X π) (z : aux_sym_5085 π.ker T l) {γ : AuxNs181 K} (f : aux_sym_4831 A ε γ) :
    ∃ c : ℕ, c ≠ 0 ∧ ∀ (N : ℕ) (U : aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 (Fin g)), c ∣ N →
      (∀ a, π (N • a) = 0 → γ • π a = π (U a) ∧
        ∀ b, π (N • b) = 0 → γ.1 (ε (aux_sym_4960 a b)) = ε (aux_sym_4960 (U a) (U b))) →
      ∀ a, 8 • a ∈ aux_sym_1701.AuxStruct291 _ → T.symm (linearMapDef_36 (fun _ : Fin 8 => U) (T a)) - a ∈ aux_sym_1701.AuxStruct291 _ := by
  obtain ⟨k₁, m, m0, k₂⟩ := h.ker
  have t := X.aux_sym_7835.aux_sym_2332 2 le_rfl
  obtain ⟨c, hc⟩ : ∃ c, c = m * (m * 8) := ⟨_, rfl⟩
  have c0 : c ≠ 0 := by rw [hc]; positivity
  refine ⟨c, c0, fun N U ⟨d, hd⟩ u a ha => ?_⟩
  have lv : ∀ {j : ℕ} {a}, j ∣ c → π (j • a) = 0 → π (N • a) = 0 := fun ⟨i, p⟩ q => by
    rw [hd, p, mul_assoc, mul_comm, mul_smul, map_nsmul, q, smul_zero]
  have l1 : ∀ {a}, π a = 0 → π (N • a) = 0 := fun q => by rw [map_nsmul, q, smul_zero]
  have u1 : ∀ {a}, π a = 0 → π (U a) = 0 := fun q => by rw [← (u _ (l1 q)).1, q, smul_zero]
  have h_step_19994 : ∀ a, π (8 • a) = 0 → π (U a - a) = 0 := fun a q => by
    rw [map_sub, ← (u _ (lv ⟨m * m, by rw [hc]; ring⟩ q)).1, f.1 _ (map_nsmul π 8 a ▸ q), sub_self]
  obtain ⟨y, hy⟩ : ∃ y : aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 (Fin g), ∀ a, y (8 • a) = U a - a :=
    ⟨(8 : ℚ)⁻¹ • (U - LinearMap.id), fun a => by
      rw [map_nsmul, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      norm_num⟩
  convert z.keep y (fun x q => ?_) (fun x q b hb => ?_) _ ha using 1
  · refine T.injective (aux_eq_lem_15925 fun i => ?_)
    rw [map_sub, T.apply_symm_apply, T.apply_symm_apply, map_sub, eq_of_linear_map_lem_47, eq_of_linear_map_lem_47, map_nsmul T,
      map_nsmul (aux_sym_3763 i), hy]
  · obtain ⟨x, rfl⟩ := aux_eq_lem_9315 (m := 8) (by decide) x
    exact hy x ▸ h_step_19994 x q
  obtain ⟨x, rfl⟩ := aux_eq_lem_9315 (m := 8) (by decide) x
  have x1 : π (c • x) = 0 := by
    rw [hc, mul_smul, mul_smul]
    exact k₂ _ (aux_mem_lem_743 fun w p => by
      simpa only [aux_eq_lem_8131, map_nsmul, LinearMap.smul_apply, smul_comm m 8] using q _ (k₂ w p))
  obtain ⟨b, rfl⟩ := aux_eq_lem_9315 c0 b
  have aux_sym_8407 : c • γ⁻¹ • π b = 0 := by rw [← smul_comm, ← map_nsmul, hb, smul_zero]
  obtain ⟨s, hs⟩ := h.aux_sym_1139 _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨c, Nat.pos_of_ne_zero c0, aux_sym_8407⟩)
  rw [← hs, ← map_nsmul] at aux_sym_8407
  have aux_sym_3055 : π (b - U s) = 0 := by
    rw [map_sub, ← (u _ (lv dvd_rfl aux_sym_8407)).1, hs, smul_inv_smul, sub_self]
  obtain ⟨v, aux_sym_6589⟩ := aux_eq_lem_9315 (m := 8) (by decide) (c • s)
  obtain ⟨z₁, e₁⟩ := MvpolyMatrixNs52.aux_lem_21247 (k₁ (u1 x1)) (k₁ aux_sym_3055)
  obtain ⟨z₂, e₂⟩ := MvpolyMatrixNs52.aux_lem_21247 (k₁ x1) (k₁ aux_sym_3055)
  obtain ⟨z₃, e₃⟩ := q _ (h_step_19994 v (aux_sym_6589 ▸ aux_sym_8407))
  obtain ⟨h_step_5260, e₄⟩ := q _ aux_sym_8407
  have e₅ := (u x (lv dvd_rfl x1)).2 _ (l1 aux_sym_8407)
  have e₆ : aux_sym_4960 x (c • s) = h_step_5260 * (1 / 8) := by
    rw [← e₄, aux_eq_lem_8131 (8 • x), map_nsmul (linearMapDef_61 _), LinearMap.smul_apply, nsmul_eq_mul, aux_eq_lem_8131]
    ring
  rw [e₆, (MvpolyMatrixNs52.aux_ne_zero_lem_812 t _ _).1, map_zpow₀, f.2, ← (MvpolyMatrixNs52.aux_ne_zero_lem_812 t _ _).1, ← e₆] at e₅
  have e₇ : ε (aux_sym_4960 (U x) (U (c • s)) - aux_sym_4960 x (c • s)) = 1 := mul_right_cancel₀ (MvpolyMatrixNs52.aux_ne_zero_lem_812 t 0 _).2
    (by rw [← t.add, sub_add_cancel, one_mul, e₅])
  obtain ⟨h_step_8834, e₈⟩ := (aux_iff_lem_838 _).1 ((X.aux_sym_5355.ex _).symm.trans (by
    rw [two_mul, t.add, e₇, one_mul, map_one]))
  have h_step_24692 := congrArg (fun w => aux_sym_4960 x (U w - w)) aux_sym_6589
  refine ⟨z₁ - z₂ - z₃ + h_step_8834, ?_⟩
  simp only [hy]
  simp only [aux_eq_lem_8131, map_sub, map_nsmul, LinearMap.sub_apply, LinearMap.smul_apply] at e₁ e₂ e₃ e₈ h_step_24692 ⊢
  simp only [nsmul_eq_mul] at e₁ e₂ e₃ e₈ h_step_24692 ⊢
  push_cast at *
  linear_combination e₁ - e₂ - e₃ + e₈ - h_step_24692

end aux_sym_4240.aux_sym_7528

end
