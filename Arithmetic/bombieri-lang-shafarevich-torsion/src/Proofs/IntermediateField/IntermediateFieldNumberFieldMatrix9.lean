import Proofs.NumberField.NumberFieldMatrixDet2
import Proofs.General.AuxLeLemmas20
set_option autoImplicit false

open aux_sym_3085 aux_sym_3085.P.AuxNs5883 Matrix in
theorem aux_sym_3085.P.aux_sym_2263 (aux_sym_7488 : aux_sym_3085.auxDef_8356) (hk : aux_sym_3085.aux_sym_7685) (ql : aux_sym_3085.AuxNs300) (mod : aux_sym_3085.auxDef_229) (aux_sym_3716 : aux_sym_3085.auxDef_10684) (aux_sym_8081 : aux_sym_3085.auxDef_3802) (aux_sym_7120 : aux_sym_3085.cardDef_32) (aux_sym_9921 : aux_sym_3085.auxDef_10099) (ker : aux_sym_3085.auxDef_3462) (aux_sym_4794 : aux_sym_3085.auxDef_9268) (aux_sym_7377 : aux_sym_3085.aux_sym_7264)
    (aux_sym_2793 : aux_sym_3085.finrankDef_78) (aux_sym_6075 : aux_sym_3085.numberFieldMatrixFinrankDef_19) : aux_sym_3085.auxDef_13533 := by
  intro ι T D _ _ _ k R β x ξ τ M d S t hd t0 aux_sym_4494 hS aux_sym_9054 iso
  obtain ⟨L, G₀, E, -, hL⟩ := mod ι T D k R β x ξ τ M
  obtain ⟨⟨-, pr⟩, hq⟩ := aux_sym_3716 ι T D k R β x ξ τ M L G₀ E
  obtain ⟨aux_sym_1323, -, aux_sym_4257⟩ := ql T _ pr
  have := M.fd
  have d1 : 1 ≤ d := (Module.finrank_pos (R := ℚ) (M := k)).trans_le hd
  have r1 := M.le.1
  replace aux_sym_8081 := aux_sym_8081 ι T D k R β x ξ τ M
  replace ker := ker ι T D k R β x ξ τ M
  replace aux_sym_4794 := aux_sym_4794 ι T D k R β x ξ τ M
  replace aux_sym_7377 := aux_sym_7377 ι T D k R β x ξ τ M
  replace aux_sym_2793 := aux_sym_2793 ι T D k R β x ξ τ M
  replace aux_sym_6075 := fun g (k₁ : aux_sym_789) (_ : NumberField k₁) F => aux_sym_6075 ι T D k R β x ξ τ M g k₁ F (aux_sym_8248 9 R)
  beta_reduce at aux_sym_8081 ker aux_sym_4794 aux_sym_7377 aux_sym_2793 aux_sym_6075 hq hL
  have m := fun j j' h => aux_sym_7488.1 j j' R R h le_rfl
  have c0 := aux_sym_7488.2.1 3 R
  have c1 := m 1 3 (by omega)
  have c2 := m 2 3 (by omega)
  have aux_sym_10046 := m 4 6 (by omega)
  have aux_sym_4544 := m 6 9 (by omega)
  have aux_sym_6327 := (AuxNs5883.aux_sym_4751 (show 10 ≤ aux_sym_8248 3 R by omega)).trans ((aux_sym_7488.2.2.1 3 R _ le_rfl).trans (m (3 + 1) 9 (by omega)))
  have aux_sym_6317 := aux_sym_7488.2.1 6 R
  have g1 := lt_ack_right 7 (aux_sym_8248 9 R)
  have g2 : _ ≤ ack 8 R := (aux_sym_7488.2.2.1 8 _ _ (le_self_add.trans (aux_sym_7488.2.1 8 (ack 7 (aux_sym_8248 9 R))))).trans (aux_sym_7488.2.2.2.2.2 7 R (by omega) (by omega)).2
  generalize ack 7 (aux_sym_8248 9 R) = G at aux_sym_6075 g1 g2
  generalize ack 8 R = W at g2 ⊢
  generalize aux_sym_8248 9 R = κ at aux_sym_6075 aux_sym_4544 aux_sym_6327 g1
  generalize aux_sym_8248 6 R = e₆ at ker aux_sym_10046 aux_sym_4544 aux_sym_6317
  generalize aux_sym_8248 4 R = e₄ at aux_sym_2793 aux_sym_10046
  generalize aux_sym_8248 3 R = c at aux_sym_8081 hq c0 c1 c2 aux_sym_6327
  generalize aux_sym_8248 2 R = w₂ at aux_sym_7377 c2
  generalize aux_sym_8248 1 R = w₁ at aux_sym_4794 hL c1
  clear m aux_sym_7488
  replace c0 : R + 16 ≤ c := by omega
  replace aux_sym_6317 : 1 ≤ e₆ := by omega
  have aux_sym_4986 : c ≤ c ^ 3 := Nat.le_self_pow three_ne_zero c
  have C1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 (by omega)
  have aux_sym_2249 : (4 : ℝ) ≤ G := by exact_mod_cast (by omega : 4 ≤ G)
  have aux_sym_4746 : (0 : ℝ) < G := by linarith
  have wd : ∀ e ≤ G, ∀ b, b ∈ auxDef_778 e x {a | a ∈ AddSubgroup.closure S ∧ aux_sym_7115 (ht ∘ x) a ≤ ((G : ℝ) ^ (2 * G)) ^ 2 * t} := fun e he b p hp => by
    have u : ∀ y : ι → Q, (fun r : (Fin e → ι) × (Fin 0 → ι) => p r.1) ⬝ᵥ aux_sym_3085.aux_sym_4751 (aux_sym_176 e y) (aux_sym_176 0 y) = p ⬝ᵥ aux_sym_176 e y := fun y => by
      simp [dotProduct, aux_sym_3085.aux_sym_4751, aux_sym_176, Fintype.sum_prod_type]
    refine aux_sym_9054 b e p fun a s => (u _).symm.trans (aux_sym_7120 ι ι T x x _ _ e 0 _ S E.aux_sym_8728 E.aux_sym_8728 (fun w r => (u _).trans (hp w ⟨?_,
      (aux_sym_4257 S _ t t0 (fun a s => (hS a s).2) w r).trans (mul_le_mul_of_nonneg_right (aux_decl_439 (by omega) he (by omega)) t0)⟩)) a s)
    obtain ⟨l, -, h, rfl⟩ := r
    exact list_sum_mem fun b hb => (h b hb).elim (fun z => AddSubgroup.subset_closure z) fun z => neg_mem_iff.1 (AddSubgroup.subset_closure z)
  have aux_sym_10678 : (1 : ℝ) ≤ (G : ℝ) ^ (2 * G) := one_le_pow₀ (by linarith)
  obtain ⟨aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := aux_sym_10904 (c := c) (R := G) (E := e₆) (by omega) (by omega) d1 (by omega) (by omega) le_rfl (by omega) g2
  have aux_sym_5944 : ((16 * c ^ 2 * G ^ 2 * (G ^ (2 * G)) ^ 2 * d ^ 3 : ℕ) : ℝ) = 16 * c ^ 2 * G ^ 2 * ((G : ℝ) ^ (2 * G)) ^ 2 * d ^ 3 := by push_cast; rfl
  generalize 16 * c ^ 2 * G ^ 2 * (G ^ (2 * G)) ^ 2 * d ^ 3 = Z at aux_sym_7014 aux_sym_619 aux_sym_2634 aux_sym_5944
  generalize (G : ℝ) ^ (2 * G) = N at wd aux_sym_10678 aux_sym_5944
  have eq : ∀ (g : (ι → Q) ≃ₗ[Q] ι → Q) (k₁ : aux_sym_789) (H : ℝ), 0 ≤ H → (∀ a ∈ AddSubgroup.closure S, aux_sym_7115 (ht ∘ x) a ≤ 4 * (N ^ 2 * t) → aux_sym_9773 k₁ (g (x a)) ∧ ht (g (x a)) ≤ H) →
      aux_sym_7179 ξ (c * (c * (H + 1) + 1)) ∧ ∃ F : Matrix ι (Fin 4 → ι) Q, (∀ i, AuxStruct101 k₁ (F i)) ∧ ∀ a, aux_sym_5591 (F *ᵥ aux_sym_176 4 (g (x a))) (g (x (2 • a))) := fun g k₁ H H0 h =>
    (aux_sym_7377 g k₁ _ H (wd (2 * R) (by omega)) fun a ha n hn => h _ (nsmul_mem ha.1 n) (((congrArg _ (natCast_zsmul a n)).symm.trans (aux_sym_1323 n a)).trans_le (aux_sym_105 hn (by positivity) ha.2))).imp_left
      fun j n a => ((aux_sym_8081 _ j).2 n a).trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c2) (by linarith)) le_rfl) c.cast_nonneg)
  have aux_sym_2141 : ∀ y : ι → Q, aux_sym_9773 ⊤ y := fun y => ⟨y, fun _ => IntermediateField.mem_top, 1, one_ne_zero, (one_smul _ _).symm⟩
  have n0 : ∀ H, aux_sym_7179 ξ H → 0 ≤ H := fun H j => (hk _ Unit _ 0).1.trans (j 0 Fin.elim0)
  have h0 := (hk _ Unit (co L G₀) 0).1
  obtain ⟨V, aux_sym_9885, h_step_12565⟩ : ∃ V, aux_sym_7179 ξ V ∧ ∀ H, aux_sym_7179 ξ H → V ≤ H := ⟨sInf {H | aux_sym_7179 ξ H}, fun n a => le_csInf ⟨_, (eq (.refl _ _) ⊤ (4 * (N ^ 2 * t) + c * (ht (co L G₀) + 1)) (by positivity)
    fun a _ l => ⟨aux_sym_2141 _, (hq a).trans (add_le_add l le_rfl)⟩).1⟩ fun H j => j n a, fun H j => csInf_le ⟨0, n0⟩ j⟩
  have aux_sym_1489 := n0 V aux_sym_9885
  have aux_sym_3055 : (w₁ : ℝ) ≤ c := Nat.cast_le.2 c1
  obtain ⟨u1, aux_sym_8753, aux_sym_10939⟩ := aux_decl_79 C1 aux_sym_3055 aux_sym_1489 (hL V aux_sym_9885)
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = 2 * c ^ 2 * (V + 1) := ⟨_, rfl⟩
  rw [← hU] at u1 aux_sym_8753 aux_sym_10939
  have aux_sym_10448 : aux_sym_10453 k x S t U := ⟨t0, aux_sym_8753, hS, fun a => (hq a).trans (add_le_add le_rfl u1)⟩
  have aux_sym_10725 : (1 : ℝ) ≤ Z := Nat.one_le_cast.2 (by omega)
  have key : V ≤ Z ^ e₆ * (t + 1) := not_lt.1 fun h => by
    obtain ⟨ω, rfl⟩ : ∃ ω : ℝ, G * ω = V := ⟨V / G, mul_div_cancel₀ _ aux_sym_4746.ne'⟩
    obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩ := aux_sym_7269 (κ := κ) C1 (by exact_mod_cast aux_sym_6327) aux_sym_2249 aux_sym_10678 (Nat.one_le_cast.2 d1) t0 aux_sym_5944 hU
      ((mul_le_mul_of_nonneg_right (le_self_pow₀ aux_sym_10725 (by omega)) (by linarith)).trans h.le)
    have h_step_6805 : 0 ≤ U / Z := div_nonneg (by linarith) (by linarith)
    obtain ⟨k₁, aux_sym_1319, aux_sym_2730, fx, aux_sym_4711⟩ := aux_sym_9921 k (U / Z) M.fd h_step_6805
    obtain ⟨g, a1, -, a2⟩ := aux_sym_4794 S t U aux_sym_10448 aux_sym_9054
    have aux_sym_7136 := a2 k₁ fun z hz f => fx z hz fun s aux_sym_5344 => f s (iso s (ker s Z S t U aux_sym_4494 (by omega) aux_sym_10448 (h.le.trans aux_sym_10939) aux_sym_5344))
    have hb : ∀ a, aux_sym_7115 (ht ∘ x) a ≤ ω → ht (g (x a)) ≤ κ * (G * ω) := fun a l =>
      ((a1 _).trans (add_le_add ((aux_sym_10448.2.2.2 a).trans (add_le_add l le_rfl)) (mul_le_mul_of_nonneg_right aux_sym_3055 (by linarith)))).trans aux_sym_9087
    obtain ⟨F, f1, f2⟩ := (eq g k₁ _ (mul_nonneg κ.cast_nonneg aux_sym_1489) fun a ha l => ⟨aux_sym_7136 a ha, hb a (l.trans aux_sym_5404)⟩).2
    obtain ⟨g', hg⟩ := aux_sym_6075 g k₁ aux_sym_1319 F ω (by omega) f1 f2 (aux_sym_377 (IntermediateField.finrank_le_of_le_right aux_sym_2730) hd h_step_6805 aux_sym_4711 aux_sym_8407)
      (fun b p hp => wd G le_rfl b p fun a ha => hp a ⟨aux_sym_7136 a ha.1, (mul_le_mul_of_nonneg_left ha.2 aux_sym_4746.le).trans aux_sym_6691⟩) hb
    exact aux_sym_7089.not_ge (h_step_12565 _ (eq g' ⊤ _ (div_nonneg aux_sym_1489 κ.cast_nonneg) fun a ha l => ⟨aux_sym_2141 _, hg a (aux_sym_7136 a ha) (l.trans aux_sym_5404)⟩).1)
  obtain ⟨f1, f2⟩ := small (d := d) C1 (by exact_mod_cast aux_sym_619) (Nat.cast_le.2 (by omega)) (by omega) aux_sym_10046 t0 key fun l =>
    (aux_sym_2793 (Z ^ (e₆ + 1)) S t U aux_sym_10448 (((add_le_add (Nat.cast_le.2 hd) hU.le).trans l).trans_eq (Nat.cast_pow _ _).symm) aux_sym_9054).trans_eq (by rw [Nat.cast_pow])
  have aux_sym_6603 : (Z : ℝ) ^ (e₆ + 1) ^ 2 * t ≤ (2 * d) ^ W * t := mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_2634) t0
  exact ⟨f1.trans aux_sym_6603, fun n a => (aux_sym_9885 n a).trans (f2.trans aux_sym_6603)⟩
