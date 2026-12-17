import Proofs.MvPolynomial.MvpolyMatrixDetLe46

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs399
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671.S MvPolynomial
open AuxNs1671 hiding aux_sym_6119
open aux_sym_9078 (aux_sym_3628 aux_sym_6119 aux_sym_6975 aux_sym_5808 aux_sym_9136 AuxNs5727 aux_sym_1465)
open aux_sym_2832 (co aux_sym_10858 aux_sym_9323 aux_sym_358 aux_sym_3063 aux_sym_6554)
open aux_sym_3620 (E Le aux_sym_6058 aux_sym_302 aux_sym_10407 aux_sym_8093)
open aux_sym_4729.B
variable {g M R : ℕ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}

theorem aux_decl_349 (lv : F.aux_sym_3085) (go : AuxNs893.auxDef_9242) (aux_sym_3836 : auxDef_13765) (sp : auxDef_11148) (aux_sym_641 : auxDef_7491) (mu : cardDef_82) : auxDef_4329 := by
  intro n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R aux_sym_3644 cs aux_sym_4565 q0 aux_sym_8297 bal aux_sym_2908
  have G := (go g' M (aux_sym_2908.mono (by norm_num) le_add_self)).good
  have l := G.aux_sym_5190
  obtain ⟨h_step_33566, aux_sym_10448, -⟩ : aux_sym_4729.aux_sym_2788 B.D R := aux_sym_3644.2.2.1.1
  replace h_step_33566 : aux_sym_6058 R := h_step_33566
  obtain ⟨R', h⟩ := exists_nat_ge ‖B.D.y₀‖
  have aux_sym_10648 : aux_sym_7087 B.D (R + R') := ⟨h_step_33566.mono le_self_add, ⟨aux_sym_10448.1.trans le_self_add, fun i j k => (aux_sym_10448.2 i j k).trans (Int.ofNat_le.2 le_self_add)⟩,
    _, mem_connectedComponentIn B.D.mem, fun i => (norm_le_pi_norm _ i).trans (h.trans (Nat.cast_le.2 le_add_self))⟩
  obtain ⟨_, -, hc⟩ := aux_sym_3836 B.D g' m c _ aux_sym_10648 ⟨cs.1.trans le_self_add, cs.2.1.trans le_self_add,
    fun _ _ _ => aux_lem_31587 (cs.2.2.1 _ _ _) le_self_add, fun _ _ _ => aux_lem_31587 (cs.2.2.2 _ _ _) le_self_add⟩ q τ q0 bal aux_sym_4565
  obtain ⟨y, u, tr, -⟩ := sp _ _ aux_sym_10648
  obtain ⟨𝒥, aux_sym_5344⟩ := aux_sym_641 _ _ _ _ _ _ y u hc tr
  have ms := fun y u => (aux_sym_4565 y u).1.1
  obtain ⟨C, C0, hC⟩ := det_norm_ne_zero_lem aux_sym_5344 ms
  have aux_sym_8407 := aux_sym_2622 (cs.1.trans (le_self_add : R ≤ R + M)) le_add_self
  have aux_sym_9404 := (mu g' M _ l).1
  have M0 := aux_sym_2908.1
  have aux_sym_3389 : 0 < 8 * M ^ 2 * (Fintype.card (aux_sym_6119 g' M)).factorial := by positivity
  have aux_sym_8738 : Even (8 * M ^ 2 * (Fintype.card (aux_sym_6119 g' M)).factorial) := ((show Even 8 from ⟨4, rfl⟩).mul_right _).mul_right _
  generalize 8 * M ^ 2 * (Fintype.card (aux_sym_6119 g' M)).factorial = b at aux_sym_8407 aux_sym_9404 aux_sym_3389 aux_sym_8738
  replace h_step_33566 := h_step_33566.mono (le_self_add : R ≤ R + M)
  have k : ∀ y ∈ B.D.X, ‖𝒥 y ^ b‖ ^ 2 * aux_sym_10665.aux_decl_156 B.D y ^ (2 * q * b) = (C * ((τ y).map im).det) ^ b := fun y u => by
    rw [norm_pow, pow_right_comm, pow_mul, ← mul_pow, (hC y u).2]
  refine ⟨2 * b, aux_sym_10407 h_step_33566 (.mul .aux_sym_373 aux_sym_8407.mono), 2 * q * b, aux_sym_10407 h_step_33566 (.mul (.mul .aux_sym_373 (.aux_decl_256 (aux_sym_8297.trans le_self_add))) aux_sym_8407.mono),
    fun y => 𝒥 y ^ b, ⟨⟨by positivity, by positivity, (AuxStruct23.aux_sym_5811 _).pow_mem aux_sym_5344.aux_sym_5811.1 b, fun i => of_complex_lem_382 aux_sym_5344 ms (u := (aux_sym_9136 M · i)) (G.base.aux_sym_5811 i)⟩,
      ?_, ?_, fun y₁ u₁ => ?_⟩, ms⟩
  · rintro δ ⟨δ', v, t⟩
    refine ⟨AuxStruct23.aux_decl_416 lv t.1, fun y u => ?_⟩
    obtain ⟨s, -, hs⟩ := ((aux_sym_9078.aux_lem_5356 _ M _ l).1 δ').1 v _ (ms y u)
    exact ⟨s, (congrArg (aux_sym_9136 M) (t.2 y u)).trans hs, eq_of_complex_lem_552 aux_sym_5344 ms l (aux_sym_2908.aux_lem_104 (by norm_num) (aux_sym_8093 9 (by omega))) aux_sym_8738 aux_sym_9404 v t u hs⟩
  · obtain ⟨C₁, _, _, _, -, -, -, -, s⟩ := aux_decl_373 l
    refine ⟨(C₁ / C) ^ b, fun y u => (one_le_pow₀ (n := b) (s _ (ms y u)).1).trans_eq ?_⟩
    rw [k y u, show 2 * (2 * b) = 4 * b by ring, pow_mul, ← mul_pow, ← mul_pow, mul_left_comm _ C, ← mul_assoc (C₁ / C),
      div_mul_cancel₀ _ C0.ne']
  · obtain ⟨U, hU, u⟩ := G.base.aux_sym_4076 _ (ms _ u₁)
    refine ⟨_, aux_sym_10407 h_step_33566 (.pow .aux_sym_373 (.aux_decl_256 (cs.1.trans le_self_add))), _, AuxNs383.AuxNs1785.mvpoly_complex_mem_of_finset_lem_4 l hU, by simpa only [map_prod, eval_X] using u,
      fun j => (aux_sym_722 l hU j).elim fun K hK => ⟨(C ^ (4 ^ g' + j) * K) ^ b, fun y u => ?_⟩⟩
    have := (ms y u).2.det_pos
    rw [k y u, ← mul_assoc 2, pow_mul, pow_right_comm (C * _), ← mul_pow, mul_pow C, mul_left_comm]
    simp only [map_prod, eval_X]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hK _ (ms y u)) (by positivity)) b

end AuxNs5875.AuxNs399
