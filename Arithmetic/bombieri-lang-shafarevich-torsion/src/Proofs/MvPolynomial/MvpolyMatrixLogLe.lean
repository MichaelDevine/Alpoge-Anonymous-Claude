import Proofs.MvPolynomial.MvpolyMatrixLinIndepLe
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs3482.C
open MvPolynomial Module Matrix aux_sym_10004.AuxNs3998
open AuxNs (aux_sym_7787 aux_sym_7951 AuxNs781)
open aux_sym_10583 (aux_decl_372)
noncomputable section
attribute [local irreducible] AuxNs3482.aux_sym_8248

theorem AuxNs4464.mono {f : aux_sym_5412 2} {J β β' : ℕ} {H H' : ℝ} (h : AuxNs4464 f J β H) (a : β ≤ β') (b : H ≤ H') : AuxNs4464 f J β' H' :=
  let ⟨E, V, ⟨e1, e2⟩, v⟩ := h
  ⟨E, V, ⟨fun i => ⟨(e1 i).1, (e1 i).2.1, (e1 i).2.2.trans a⟩, e2⟩, fun i =>
    ⟨⟨(v i).1.1, (v i).1.2.trans a⟩, (v i).2.1.trans b, (v i).2.2⟩⟩
theorem AuxNs5337.mono {f : aux_sym_5412 2} {E : aux_sym_123 2} {L L' : ℕ} (h : AuxNs5337 f E L) (a : L' ≤ L) : AuxNs5337 f E L' :=
  ⟨h.1, h.2.1, fun s t x y => h.2.2 s t x (y.trans a)⟩
theorem aux_le_lem_2495 {k x y : ℕ} (h : k + x + 4 ≤ y) : T k x ≤ aux_sym_8248 y 1 := (aux_le_lem_8094 k x).trans (aux_le_lem_2757 h 1)

theorem aux_lem_13678 (one : aux_sym_605) (aux_sym_3940 : aux_sym_5200) (a7 : aux_sym_10471) (h_step_11318 : auxDef_4761) (aux_sym_1696 : evalDef_26) (aux_sym_6329 : aux_sym_6087) (h_step_38517 : linIndepDef_7) : auxDef_9921 := by
  intro f n J c j hn hj w
  have d2 := c.aux_sym_10448.1
  obtain ⟨L, hL⟩ : ∃ L, L = T (220 * f.d) f.d := ⟨_, rfl⟩
  rw [← hL] at w
  have aux_sym_5214 : f.d ≤ L := hL ▸ aux_le_lem_4708 _ _
  have bL : 65536 ≤ L := hL ▸ aux_lem_30024 _ _
  have aux_sym_5109 : ∀ k ≤ 150, T k L ≤ n := fun k a => (aux_decl_548 (aux_le_lem_10082 hL.le)).trans hn
  have aux_sym_8736 : ∀ k ≤ 150, T k L ≤ c.m j := fun k a => (aux_le_lem_2495 ((show k + L + 4 ≤ L + 65536 by omega).trans
    (aux_le_lem_8309 25 _))).trans w.2.2.1
  have L1 : L + f.d ≤ T 1 L := aux_decl_769 1 0 ((Le.aux_decl_256 (aux_le_lem_4708 0 L)).add (Le.aux_decl_256 (aux_sym_8093 0 aux_sym_5214)))
  have aux_sym_7338 : 0 ≤ c.U := zero_le_one.trans c.aux_sym_10448.2.1
  have aux_sym_6704 : 15 * T 34 L ≤ J := c.aux_decl_875 (aux_decl_769 1 34 (Le.mul Le.aux_sym_373 (Le.aux_decl_256 le_rfl)) le_rfl) (aux_sym_8093 _ aux_sym_5214) (aux_sym_5109 _ (by omega))
  have aux_sym_2033 : 65536 ≤ T 34 L := aux_lem_30024 _ _
  have src : ∀ β k : ℕ, β ≤ T 34 L → k ≤ T 34 L → ¬ AuxNs4464 f J β (k * c.U) := fun β k a b h => aux_sym_6329 f n J c _ j (aux_sym_8093 _ aux_sym_5214)
    ((aux_le_lem_10082 le_rfl).trans (aux_sym_5109 _ (by omega))) (by omega) (h.mono a (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) aux_sym_7338))
    ((aux_le_lem_10082 le_rfl).trans (aux_sym_8736 _ (by omega)))
  by_cases aux_sym_6360 : ∃ E, E ∣ f.aux_sym_211 ∧ AuxNs5337 f E L
  · obtain ⟨E, e1, e2⟩ := aux_sym_6360
    by_cases aux_sym_3750 : ∀ i ≤ 4, (T 20 f.d : ℕ) * (aux_sym_4529 (c.ι (j + i)) E).encard ≤ c.m (j + i)
    · obtain ⟨e, he, P, p1, p2, aux_sym_838⟩ := a7 f _ c.toAuxStruct76 j E d2 (by omega) (e2.mono (by omega)) e1
        ((aux_le_lem_5015 le_rfl aux_sym_5214).trans (aux_sym_8736 30 (by omega))) aux_sym_3750
      have aux_sym_7858 : f.d + 1 + e ≤ T 12 L := by
        have := aux_decl_548 he le_rfl aux_sym_5214
        exact aux_decl_769 2 10 (((Le.aux_decl_256 (aux_sym_8093 _ aux_sym_5214)).add Le.aux_sym_373).add (Le.aux_decl_256 this))
      have := (h_step_38517 f n J c 1 e P one_pos ((aux_le_lem_10082 aux_sym_7858).trans (aux_sym_5109 _ (by omega))) p1 p2 (by rwa [f.aux_eq_lem_114]) j (by omega)).le (c.pr j) p1 p2
      have := aux_sym_8736 12 (by omega)
      omega
    push Not at aux_sym_3750
    obtain ⟨i, aux_sym_6145, hi⟩ := aux_sym_3750
    obtain ⟨B, aux_sym_8407, aux_sym_6691⟩ := aux_sym_3940 f _ c.toAuxStruct76 _ L j (j + i) E d2 (le_trans (aux_sym_2321 _ (aux_decl_769 1 20
      ((Le.aux_decl_256 (aux_le_lem_4708 _ _)).add (Le.aux_decl_256 le_rfl)) le_rfl)) hL.ge) w (by omega) (by omega) e2 e1 hi
    have := (aux_le_lem_4708 _ _).trans aux_sym_8407
    exact src _ _ (aux_sym_8093 _) (aux_decl_548 (aux_sym_10381 (j := 10) aux_sym_8407)) (h_step_11318 f _ B E J c.aux_sym_10448 (e2.mono aux_sym_8407) aux_sym_6691)
  rcases aux_sym_1696 f _ L J c.aux_sym_10448 (by omega) (fun E a b => aux_sym_6360 ⟨E, a, b⟩) with h | ⟨G, g1, ⟨G', g2⟩, aux_sym_8244⟩
  · exact src _ _ (aux_sym_2321 34 L1) (aux_sym_2321 34 L1) h
  obtain ⟨aux_sym_5336, a, a0, aux_sym_5555⟩ := aux_sym_158 f _ c.toAuxStruct76 j J (by omega)
  have aux_sym_3657 := one _ _ _ _ _ _ a (c.pr j) a0 aux_sym_5555 ((c.one j (by omega) 1 _ G {y | eval y G = 0} one_pos g1 ((aux_decl_769 3 3
    ((Le.aux_decl_256 (aux_le_lem_5015 le_rfl aux_sym_5214)).mul ((Le.aux_decl_256 (aux_sym_8093 _ aux_sym_5214)).pow Le.aux_sym_373)) le_rfl).trans (aux_sym_5109 6 (by omega))) (fun _ => id)
    (fun y h x => (aux_sym_10004.eval_lem g1.1.2 x y).trans (mul_eq_zero_of_right _ h)) (by rw [f.aux_eq_lem_114]; exact aux_sym_8244)).anti fun t h => by
      obtain ⟨s, h⟩ := eval_eq_zero_lem_11 f h
      replace h : eval (f.aux_sym_387^[s] (aux_sym_283 (c.ι j) t.rep)) G = 0 := by rw [g2, map_mul, h, zero_mul]
      induction s with
      | zero => exact h
      | succ s ih => exact ih ((aux_sym_8244 _).2 (by rwa [Function.iterate_succ_apply'] at h)))
  have aux_sym_9236 := c.le (j + J) (by omega)
  have aux_sym_4183 : 2 * c.D ≤ f.d ^ J := (Nat.mul_le_mul (by have := aux_sym_5109 34 (by omega); omega)
    (Nat.le_self_pow (show ex f.d ≠ 0 by rw [ex]; omega) _)).trans c.aux_sym_7269
  exact ((Nat.mul_le_mul_right _ aux_sym_4183).trans (aux_sym_5336.ge.trans (Nat.mul_le_mul_left _ aux_sym_9236))).not_gt
    ((Nat.mul_lt_mul_of_pos_right aux_sym_3657 c.aux_sym_10774).trans_eq (mul_right_comm _ _ _))

theorem aux_sym_1727 {m : ℕ → ℕ} {δ D M R : ℕ} (h2 : 2 ≤ δ) (h : ∀ j ≤ R, m j ≤ D) (r j : ℕ) (a : D < δ ^ r * m j) (b : j + r * M ≤ R) :
    ∃ j', j ≤ j' ∧ j' + M ≤ R ∧ m j ≤ m j' ∧ ∀ i ≤ M, m (j' + i) ≤ δ * m j' := by
  induction r generalizing j with
  | zero => rw [pow_zero, one_mul] at a; exact absurd (h j (by omega)) (by omega)
  | succ r ih =>
    rw [Nat.succ_mul] at b
    by_cases e : ∀ i ≤ M, m (j + i) ≤ δ * m j
    · exact ⟨j, le_rfl, by omega, le_rfl, e⟩
    push Not at e
    obtain ⟨i, e1, e2⟩ := e
    obtain ⟨j', c, c1, c2, c'⟩ := ih (j + i) (a.trans_le (by rw [pow_succ, mul_assoc]; exact Nat.mul_le_mul_left _ e2.le)) (by omega)
    exact ⟨j', by omega, c1, ((Nat.le_mul_of_pos_left _ (by omega)).trans e2.le).trans c2, c'⟩

theorem aux_lem_28454 : auxDef_1786 := fun aux_sym_1028 aux_sym_1587 aux_sym_4440 δ h2 => by
  obtain ⟨L, hL⟩ : ∃ L, L = T (220 * δ) δ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = aux_sym_8248 (T 25 L) 1 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = T 120 b := ⟨_, rfl⟩
  have aux_sym_5214 : δ ≤ T 0 L := aux_sym_8093 0 (hL ▸ aux_le_lem_4708 _ _)
  have aux_sym_8407 : T (300 * δ) δ ≤ b := hb ▸ aux_le_lem_2495 (aux_decl_769 3 0 (((Le.mul Le.aux_sym_373 (Le.aux_decl_256 aux_sym_5214)).add (Le.aux_decl_256 aux_sym_5214)).add Le.aux_sym_373))
  have aux_sym_1288 : L ≤ b := hL ▸ (aux_le_lem_5015 (by omega) le_rfl).trans aux_sym_8407
  have aux_sym_3338 : δ ≤ b := (aux_le_lem_4708 _ _).trans aux_sym_8407
  have aux_sym_8874 : b ≤ n := hn ▸ aux_le_lem_4708 _ _
  refine ⟨n * n, ?_, ⟨fun d => ?_⟩⟩
  · have l : Le (120 + (0 + 1)) b n := hn ▸ (Le.aux_decl_256 le_rfl).T 120
    refine ((l.mul l) ((aux_lem_30024 _ _).mono aux_sym_8407)).trans ?_
    rw [hb, aux_eq_lem_8616]
    exact aux_le_lem_2757 (aux_decl_769 1 (220 * δ + 26) (Le.add Le.aux_sym_373 (Le.aux_decl_256 (aux_sym_2321 _ hL.le)))) 1
  obtain ⟨F, rfl, ⟨c⟩⟩ := aux_sym_1028 δ n h2 (((aux_le_lem_5015 (by omega) le_rfl).trans aux_sym_8407).trans aux_sym_8874) d
  generalize d.J = J at c
  have w : F.d ^ (L + T 60 b + L) ≤ n := le_trans (aux_decl_769 4 60 ((Le.aux_decl_256 (aux_sym_8093 _ aux_sym_3338)).pow
    (((Le.aux_decl_256 (aux_sym_8093 _ aux_sym_1288)).add (Le.aux_decl_256 le_rfl)).add (Le.aux_decl_256 (aux_sym_8093 _ aux_sym_1288))))) hn.ge
  have w' := c.aux_sym_5807 w
  obtain ⟨i, aux_sym_7635, aux_sym_4725⟩ := aux_sym_4440 F n J c b L aux_sym_3338 hn.ge (by omega)
  have a : L + T 60 b + L + Nat.log F.d c.D * L ≤ J := (Nat.pow_le_pow_iff_right h2).1 (le_trans (by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul w ((Nat.pow_le_pow_left (Nat.pow_log_le_self _ c.aux_sym_10774.ne') L).trans
      (Nat.pow_le_pow_right c.aux_sym_10774 hL.le))) c.aux_sym_7269)
  obtain ⟨j, aux_sym_7167, aux_sym_4350, aux_sym_725, aux_sym_5151⟩ := aux_sym_1727 (R := J) (M := L) h2 (fun j e => c.le j (by omega)) (Nat.log F.d c.D + 1) (L + i)
    ((Nat.lt_pow_succ_log_self h2 _).trans_le (Nat.le_mul_of_pos_right _ (c.pr _).aux_sym_233)) (by rw [Nat.succ_mul]; omega)
  exact aux_sym_1587 F n J c j (aux_sym_8407.trans aux_sym_8874) (by omega) (hL ▸ ⟨by omega, by omega, by omega, aux_sym_5151⟩)

end
end AuxNs3482.C
