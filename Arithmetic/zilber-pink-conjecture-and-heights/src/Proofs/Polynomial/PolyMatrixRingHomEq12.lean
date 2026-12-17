import Proofs.IntermediateField.IntermediateFieldMatrixDetDefs3
import Proofs.MvPolynomial.MvpolyMatrixDet218
import Proofs.MvPolynomial.MvpolyMatrixRingHom6

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.T.H
open Matrix Complex aux_sym_9078
open aux_sym_9078.AuxNs6879 hiding aux_sym_9701 aux_sym_1372 aux_sym_7755
open aux_sym_7303 aux_sym_7303.P
variable {g : ℕ}
theorem aux_sym_60 (M : ℕ) {N : ℕ} (hN : 0 < N) : ∃ j : aux_sym_6119 g M → aux_sym_6119 g (M * N), ∀ τ i, aux_sym_9136 (M * N) τ (j i) = aux_sym_9136 M τ i :=
  ⟨fun i a => ⟨i a * N, Nat.mul_lt_mul_of_pos_right (i a).2 hN⟩, fun τ i => congrArg (aux_sym_9078.aux_sym_5344 τ) (funext fun a => by
    push_cast; exact mul_div_mul_right _ _ (Nat.cast_ne_zero.2 hN.ne'))⟩
theorem aux_decl_967 {Q : ℕ} (q0 : (Q : ℚ) ≠ 0) {k t : ℤ} (h : k = 1 + 2 * Q ^ 2 * t) (y : Fin g ⊕ Fin g → ℤ) (l) :
    (((fromBlocks (k • 1) 0 0 1 *ᵥ y) l : ℤ) : ℚ) / Q = y l / Q + (Sum.elim (fun j => 2 * Q * t * y (.inl j)) 0 l : ℤ) := by
  rw [fromBlocks_mulVec, smul_mulVec, one_mulVec, one_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add, h]
  obtain l | l := l
  · simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    push_cast
    field_simp
  · simp
theorem aux_sym_2003 (base : aux_sym_9078.auxDef_369) (g1 : auxDef_7294) : aux_sym_8900 := fun g => by
  classical
  obtain ⟨M₀, m0, H⟩ := base g 1 one_pos
  obtain ⟨M₁, m1, g1⟩ := g1 g
  refine ⟨_, Nat.mul_pos m0 m1, fun M hM hd τ hτ N hN => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := H M hM (dvd_of_mul_right_dvd hd)
  have aux_sym_9284 := Nat.mul_pos hM hN
  obtain ⟨-, h_step_53088, b'⟩ := H _ aux_sym_9284 ((dvd_of_mul_right_dvd hd).mul_right N)
  replace g1 := g1 _ aux_sym_9284 ((dvd_of_mul_left_dvd hd).mul_right N)
  obtain ⟨j, hj⟩ := aux_sym_60 (g := g) M hN
  generalize M * N = Q at *
  have q0 : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_9284.ne'
  have aux_sym_1323 : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_9284.ne'
  refine ⟨((Polynomial.nthRoots (8 * Q ^ 2) (1 : ℂ)).toFinset ×ˢ (.univ : Finset (aux_sym_6119 g Q × aux_sym_6119 g Q))).image fun p =>
    p.1 * (aux_sym_9136 Q τ p.2.1 / aux_sym_9136 Q τ p.2.2), Finset.card_image_le.trans ?_, fun σ f ⟨c, c0, e⟩ i i' => ?_⟩
  · rw [Finset.card_product, show 8 * Q ^ (4 * g + 2) = 8 * Q ^ 2 * (Q ^ (g + g) * Q ^ (g + g)) by ring]
    exact Nat.mul_le_mul ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)) (by simp)
  obtain ⟨τ', u, mk, k, hu, hk⟩ := g1 σ τ hτ
  obtain ⟨t, ht⟩ := aux_eq_lem_10596 (hk.symm.trans (f _ (K.eq_of_complex_lem_274 1 (by push_cast; field_simp))))
  replace ht : k = 1 + 2 * Q ^ 2 * t := by
    field_simp at ht
    exact_mod_cast ht
  obtain ⟨a, a0, v⟩ := mk.val
  replace v : ∀ i, σ (aux_sym_9136 Q τ i) = a * aux_sym_9136 Q τ' i := fun i => (v Q _ (by positivity) dvd_rfl fun l => (i l : ℕ)).trans (by
    rw [hu, show (fun l => (((fromBlocks (k • 1) 0 0 1 *ᵥ fun l => ((i l : ℕ) : ℤ)) l : ℤ) : ℚ) / Q) = fun l => ((i l : ℕ) : ℚ) / Q +
      (Sum.elim (fun j => 2 * Q * t * (i (.inl j) : ℕ)) 0 l : ℤ) from funext (aux_decl_967 q0 ht _), aux_lem_30812, eq_of_complex_lem_13 (b := 0) (∑ j, -(t * (i (.inr j) : ℕ) * (i (.inl j) : ℕ))) (by
          simp only [Finset.sum_div, Int.cast_sum, zero_add]
          exact Finset.sum_congr rfl fun j _ => by simp; field_simp), aux_eq_lem_5043, one_mul, aux_sym_9136])
  obtain ⟨γ, -, rfl⟩ := b.sep τ hτ τ' mk.tgt ⟨c / a, div_ne_zero c0 a0, funext fun i => by
    have := congrFun e i
    rw [Function.comp_apply, ← hj, v, hj] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff a0, mul_comm]; exact this⟩
  obtain ⟨π, ζ, aux_sym_7014, -, aux_sym_619⟩ := b'.mono γ
  obtain ⟨s, -, aux_sym_619⟩ := aux_sym_619 τ hτ
  obtain ⟨l, hl⟩ := aux_ne_zero_lem_848 b' mk.tgt
  have s0 : s ≠ 0 := fun z => hl (by rw [← π.apply_symm_apply l, aux_sym_619, z, zero_mul, zero_mul])
  refine Finset.mem_image.2 ⟨(ζ (π.symm i) / ζ (π.symm i'), π.symm i, π.symm i'), Finset.mem_product.2 ⟨Multiset.mem_toFinset.2
    ((Polynomial.mem_nthRoots (by positivity)).2 (by rw [div_pow, aux_sym_7014, aux_sym_7014, div_one])), Finset.mem_univ _⟩, ?_⟩
  rw [map_div₀, v, v, mul_div_mul_left _ _ a0, div_mul_div_comm, ← mul_div_mul_left _ _ s0, ← mul_assoc, ← mul_assoc, ← aux_sym_619, ← aux_sym_619,
    π.apply_symm_apply, π.apply_symm_apply]
theorem exp_card_le_lem_11 {R n : ℕ} (l : R ≤ n) (n0 : 0 < n) : (Fintype.card (Option (aux_sym_6119 g R)) : ℝ) ≤ Real.exp ((2 * g + 1) * n) := by
  have a := (pow_le_pow_left₀ R.cast_nonneg (Nat.cast_le.2 l) _).trans (aux_le_lem_9885 n (g + g))
  have b := Real.one_le_exp (x := (g + g : ℕ) * n) (by positivity)
  have c := Real.add_one_le_exp (n : ℝ)
  have d : (1 : ℝ) ≤ n := Nat.one_le_cast.2 n0
  rw [show (2 * g + 1 : ℝ) * n = (g + g : ℕ) * n + n by push_cast; ring, Real.exp_add]
  simp only [Fintype.card_option, Fintype.card_fun, Fintype.card_fin, Fintype.card_sum, Nat.cast_succ, Nat.cast_pow]
  nlinarith
theorem aux_sym_2101 (σ : ℂ ≃+* ℂ) {x y s : ℂ} (h : σ (s * y) = s * y) (n : y ≠ 0) : 2 ^ g * (s * y) * σ (x / y) = σ (2 ^ g * s * x) := by
  rw [show 2 ^ g * s * x = 2 ^ g * (s * y) * (x / y) by field_simp, map_mul, map_mul σ (2 ^ g), h, map_pow, map_ofNat]
theorem aux_sym_4696 {M Q : ℕ} {τ : aux_sym_3628 g} {s : ℂ} {B : ℝ} (l : M ≤ Q) (aux_sym_9284 : 0 < Q) (hB : 0 ≤ B) (s0 : s ≠ 0) (hs : ∀ i, aux_sym_1830 B (s * aux_sym_9136 M τ i))
    (a : AuxNs366 (2 ^ g * s) (6 * g + B) τ) {i₀ j₀} (e : aux_sym_9136 Q τ j₀ = aux_sym_9136 M τ i₀) (n0 : aux_sym_9136 M τ i₀ ≠ 0) {T : Finset ℂ}
    (c : T.card ≤ 8 * Q ^ (4 * g + 2)) (o : ∀ σ : ℂ ≃+* ℂ, (∀ z, z ^ (2 * Q ^ 2) = 1 → σ z = z) → aux_sym_5591 (aux_sym_9136 M τ) (σ ∘ aux_sym_9136 M τ) → ∀ i j,
      σ (aux_sym_9136 Q τ i / aux_sym_9136 Q τ j) ∈ T) : ∃ κ : K.aux_sym_9700, κ.Q = Q ∧ aux_sym_789 (Real.exp ((14 * g + 13) * (2 * Q ^ 2 : ℕ) + B) - 1) κ.K ∧
        K.AuxNs366 (2 ^ g * s) (6 * g + B) τ := by
  classical
  have n1 : Q ≤ 2 * Q ^ 2 := by nlinarith
  have aux_sym_6544 := aux_sym_9284.trans_le n1
  have : NeZero (2 * Q ^ 2) := ⟨aux_sym_6544.ne'⟩
  have p := isPrimitiveRoot_exp _ aux_sym_6544.ne'
  have u := aux_sym_6651 aux_sym_6544 p.pow_eq_one
  have c1 := exp_card_le_lem_11 (g := g) (l.trans n1) aux_sym_6544
  have c2 := exp_card_le_lem_11 (g := g) n1 aux_sym_6544
  have aux_sym_1186 : (Q : ℝ) ≤ (2 * Q ^ 2 : ℕ) := Nat.cast_le.2 n1
  have aux_sym_9071 : (1 : ℝ) ≤ (2 * Q ^ 2 : ℕ) := Nat.one_le_cast.2 aux_sym_6544
  replace p := fun z => p.eq_pow_of_pow_eq_one (ξ := z)
  generalize exp (2 * Real.pi * I / (2 * Q ^ 2 : ℕ)) = ζ, ((2 * Q ^ 2 : ℕ) : ℝ) = n at *
  have aux_sym_6713 : (0 : ℝ) ≤ g := g.cast_nonneg
  have g1 := mul_le_mul_of_nonneg_left aux_sym_9071 aux_sym_6713
  have g2 := mul_le_mul_of_nonneg_left aux_sym_1186 aux_sym_6713
  obtain ⟨L, l1, aux_sym_1247⟩ := exp_mem_of_complex_finset_lem (B := (2 * g + 1) * n + (B + n) + (10 * g + 10) * n) (f := fun o : Option (aux_sym_6119 g Q) =>
    o.elim ζ fun i => 2 ^ g * s * aux_sym_9136 Q τ i) .univ (fun i _ => i.rec (mono u (by linarith)) fun i => aux_sym_7303.P.aux_sym_1032 (f := fun o : Option (aux_sym_6119 g M) =>
      o.elim ζ fun i => s * aux_sym_9136 M τ i) (W.aux_sym_3091.mono (a _) (by linarith)) (Option.rec (mono u (by linarith)) fun i =>
        mono (hs i) (by linarith)) (by linarith) (by linarith) (by linarith) c1 (T.image (2 ^ g * (s * aux_sym_9136 M τ i₀) * ·))
      ((Nat.cast_le.2 (Finset.card_image_le.trans c)).trans (by
        rw [Nat.cast_mul, Nat.cast_pow]
        refine (mul_le_mul (show _ ≤ Real.exp 8 by linarith [Real.add_one_le_exp 8, Nat.cast_ofNat (R := ℝ) (n := 8)]) (aux_le_lem_9885 Q _)
          (by positivity) (by positivity)).trans ((Real.exp_add _ _).ge.trans (Real.exp_le_exp.2 ?_))
        push_cast; linarith)) fun σ f => Finset.mem_image.2 ⟨_, o σ (fun z h => by
          obtain ⟨k, -, rfl⟩ := p z h
          exact (map_pow σ ζ k).trans (congrArg (· ^ k) (f none))) ⟨s / σ s, div_ne_zero s0 ((map_ne_zero σ).2 s0), funext fun i => by
            rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff ((map_ne_zero σ).2 s0), mul_comm]
            exact (map_mul σ _ _).symm.trans (f (some i))⟩ i j₀, by
          rw [e]; exact aux_sym_2101 σ (f (some i₀)) n0⟩) (by linarith) (by linarith) c2
  exact ⟨⟨L, Q, fun z h => let ⟨k, _, e⟩ := p z h; e ▸ pow_mem (aux_sym_1247 none (Finset.mem_univ _)) k⟩, rfl,
    l1.mono (le_of_eq (by congr 2; ring)), K.all (κ := _) aux_sym_9284 a fun i => aux_sym_1247 (some i) (Finset.mem_univ _)⟩
theorem aux_sym_5344 (base : aux_sym_9078.auxDef_369) (aux_sym_2003 : aux_sym_8900) : aux_sym_7303.auxDef_502 := fun g => by
  obtain ⟨M₀, m0, H⟩ := base g 1 one_pos
  obtain ⟨M₁, m1, aux_sym_2003⟩ := aux_sym_2003 g
  refine ⟨_, Nat.mul_pos m0 m1, fun M hM hd => ⟨15 * g + 8 * g * M ^ 2 + 2 + 4 + ((14 * g + 13) * (8 * M ^ 4) + 1 + 8),
    fun τ hτ B N hB hN ⟨_, s, s0, hs⟩ => ?_⟩⟩
  obtain ⟨T, c, o⟩ := aux_sym_2003 M hM (dvd_of_mul_left_dvd hd) τ hτ (2 * N ^ 4 * M) (by positivity)
  replace hd := dvd_of_mul_right_dvd hd
  obtain ⟨⟨m, hm⟩, 𝒯, b⟩ := H M hM hd
  obtain ⟨m', h_step_53088, b'⟩ := H (M * N) (by positivity) (hd.mul_right N)
  have a : AuxNs366 (2 ^ g * s) (6 * g + B) τ := by
    obtain rfl : M = 2 * (2 * m) := by omega
    exact all (aux_sym_7320.aux_sym_3693 aux_lem_18853 base (aux_sym_7320.aux_decl_247 aux_lem_18853)) hτ (by omega) s0 fun i => (hs i).aux_sym_6542
  have s1 : 2 ^ g * s ≠ 0 := by simp [s0]
  have aux_sym_9368 : 2 ≤ B + N + 2 := by have : (0 : ℝ) ≤ N := N.cast_nonneg; linarith
  have aux_sym_2926 : 3 * g * N + 4 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + 2 * (6 * g + B) ≤ (B + N + 2) ^ (15 * g + 8 * g * M ^ 2 + 2 + 4) := by
    refine le_trans ?_ (aux_decl_80 _ 4 aux_sym_9368)
    have h1 := le_self_pow₀ (one_le_two.trans aux_sym_9368) four_ne_zero
    have h2 := pow_le_pow_left₀ N.cast_nonneg (show (N : ℝ) ≤ B + N + 2 by linarith) 4
    have h3 : (0 : ℝ) ≤ N := N.cast_nonneg
    generalize (B + N + 2) ^ 4 = y at h1 h2
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ g * M ^ 2 by positivity),
      mul_le_mul_of_nonneg_left (show (N : ℝ) ≤ y by linarith) (show (0 : ℝ) ≤ g by positivity),
      mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ y by linarith) (show (0 : ℝ) ≤ g by positivity)]
  obtain ⟨i₀, n0⟩ := aux_ne_zero_lem_848 b hτ
  obtain ⟨j, hj⟩ := aux_sym_60 (g := g) M (N := 2 * N ^ 4 * M) (by positivity)
  obtain ⟨κ, hQ, fd, a⟩ := aux_sym_4696 (Nat.le_mul_of_pos_right M (by positivity)) (by positivity) hB s0 hs a (hj τ i₀) n0 c o
  replace hQ : κ.Q = 2 * N ^ 4 * M ^ 2 := hQ.trans (by ring)
  have mono : ∀ {x β}, K.aux_sym_1830 β x → β ≤ (B + N + 2) ^ (15 * g + 8 * g * M ^ 2 + 2 + 4) → aux_sym_1830 ((B + N + 2) ^ (15 * g + 8 * g * M ^ 2 + 2 + 4 +
      ((14 * g + 13) * (8 * M ^ 4) + 1 + 8))) x := fun h l => .aux_decl_157 (W.aux_sym_3091.mono h.1 (l.trans (pow_le_pow_right₀ (one_le_two.trans aux_sym_9368)
    le_self_add))) fd h.2 (sub_le_sub_right (Real.exp_le_exp.2 (le_trans (by
      have h1 := le_self_pow₀ (one_le_two.trans aux_sym_9368) (n := 8) (by omega)
      have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ N.cast_nonneg (show (N : ℝ) ≤ B + N + 2 by linarith) 8)
        (show (0 : ℝ) ≤ (14 * g + 13) * (8 * M ^ 4) by positivity)
      have h3 : (0 : ℝ) ≤ N := N.cast_nonneg
      generalize (B + N + 2) ^ 8 = y at h1 h2
      push_cast
      linarith) ((aux_decl_80 _ 8 aux_sym_9368).trans (pow_le_pow_right₀ (one_le_two.trans aux_sym_9368) le_add_self)))) 1)
  refine ⟨⟨Function.ne_iff.2 (aux_ne_zero_lem_848 b' hτ), _, s1, fun i => mono (a _ (fun l => (i l : ℕ) * (2 * N ^ 3 * M)) fun l => by
    rw [hQ]; push_cast; field_simp) (le_trans ?_ aux_sym_2926)⟩, fun α hα hn => ?_⟩
  · have : (0 : ℝ) ≤ 3 * g * N + 4 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + (6 * g + B) := by positivity
    linarith
  · obtain ⟨s', h0, h1⟩ := K.aux_sym_138 b hM hN hτ s1 a hQ hα hn
    obtain ⟨i, hi⟩ := aux_ne_zero_lem_848 b (aux_eq_lem_16387 aux_lem_15994 hα hτ).1
    exact ⟨Function.ne_iff.2 ⟨.inl i, pow_ne_zero 2 hi⟩, s', h0, fun i => mono (h1 i) aux_sym_2926⟩
end aux_sym_6671.aux_sym_10278.T.H
