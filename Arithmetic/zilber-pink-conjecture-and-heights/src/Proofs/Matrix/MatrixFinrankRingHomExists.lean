import Proofs.MvPolynomial.MvpolyPolyMatrix232
import Proofs.Matrix.MatrixDetZmod22
set_option autoImplicit false
noncomputable section

namespace aux_sym_6671.aux_sym_6966.Q
open Matrix Complex Asymptotics aux_sym_6671.Z.AuxNs34
open aux_sym_7836 (aux_sym_83 aux_sym_10647 aux_sym_3395 aux_sym_225)
open W (Le AuxNs173 aux_sym_816)
open E (AuxStruct297)
open aux_sym_6671.aux_sym_2902 (aux_lem_30736 aux_lem_4726 aux_sym_6933 aux_sym_6724 aux_lem_21845)
variable {D : AuxStruct54} (C : D.AuxNs171) {σ : ℂ ≃+* ℂ} {x y : aux_sym_3583 D.n ℝ}

theorem aux_sym_6215 {k : AuxStruct297} (h : C.AuxStruct101 k y) (e : ∀ a ∈ k, σ a = a) : ∃ u, C.AuxNs1714 σ y y u := by
  obtain ⟨⟨x, u, m, c⟩, q⟩ := (C.ex 3 σ three_pos dvd_rfl (e _ h.2.2.1)).imp_left (· y h.1)
  have q := q y x u m c
  obtain ⟨a, n⟩ := Function.ne_iff.1 ((aux_sym_5404 C).model.ne y h.1)
  obtain ⟨γ, g, z⟩ := ((aux_sym_5404 C).sep x q.2.1 y h.1).1 (aux_sym_4935 ((of_complex_lem_913 q a).2 n) n fun b =>
    (e _ (h.2.2.2 b a)).symm.trans (eq_of_complex_lem_246 q a b))
  have := ((aux_sym_2902.aux_lem_419 D (aux_sym_2902.auxDef_13783 C) σ y x u m).2.2.1 γ g).1
  rw [← z] at this
  exact ⟨_, this⟩
theorem aux_sym_7916 {N u u₀ x'} (p : 0 < N) (h : C.aux_sym_2561 σ u N x' x) (m : C.AuxNs1714 σ x x u₀) :
    ∃ γ ∈ D.aux_sym_5807 3, x' = aux_sym_47 γ x ∧ aux_sym_2711 N (u N * γ.1) (u₀ N) := by
  obtain ⟨v, a, c⟩ := h
  obtain ⟨v', a', i⟩ := C.inv _ _ _ _ a
  have := C.mul _ _ _ _ _ _ _ m a'
  rw [RingEquiv.self_trans_symm] at this
  obtain ⟨γ, g, e, q⟩ := (C.one x (C.wf _ _ _ _ m).1 _ _).1 this
  have := aux_sym_6724 (aux_lem_21845 (i N p)) (aux_sym_6933 (A := u₀ N))
  rw [one_mul, mul_assoc] at this
  exact ⟨γ, g, e, aux_lem_30736 (aux_lem_4726 (aux_sym_6724 c (q N p))) this⟩
theorem aux_sym_373 {ρ m E n w B d s Y : ℝ} {a b : ℕ} (aux_sym_9724 : 0 < ρ) (aux_sym_5432 : 0 < E) (n0 : 0 ≤ n) (aux_sym_6643 : 0 ≤ w) (aux_sym_9577 : 0 ≤ B) (d0 : 0 ≤ d)
    (s0 : 0 ≤ s) (aux_sym_10151 : 2 ≤ Y) (h1 : E ≤ Y) (h2 : d ≤ Y) (h3 : s ≤ Y ^ a)
    (h : ρ * m / E - E * (ρ * (n * w)) ≤ 2 * d * s * (ρ * (n * B) + ρ * (n * w) * Y ^ b)) :
    m ≤ n * (w + B) * Y ^ (a + b + 4) := by
  have aux_sym_6754 : 1 ≤ Y := one_le_two.trans aux_sym_10151
  have k : m ≤ E * (n * (E * w + 2 * d * s * (B + w * Y ^ b))) := le_of_mul_le_mul_left (by
    rw [sub_le_iff_le_add, div_le_iff₀ aux_sym_5432] at h
    exact h.trans_eq (by ring)) aux_sym_9724
  have a1 := one_le_pow₀ (n := a + b) aux_sym_6754
  have a2 := one_le_pow₀ (n := b) aux_sym_6754
  calc m ≤ Y * (n * (Y * Y ^ (a + b) * (w + B) + 2 * Y * Y ^ a * (B * Y ^ b + w * Y ^ b))) := by
        refine k.trans ?_
        gcongr
        exacts [h1.trans (le_mul_of_one_le_right (by positivity) a1), le_add_of_nonneg_right aux_sym_9577, le_mul_of_one_le_right aux_sym_9577 a2]
    _ = n * (w + B) * (Y ^ (a + b + 2) * 3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (show 3 ≤ Y ^ 2 by nlinarith) (by positivity)).trans_eq
        (by ring)) (by positivity)

theorem aux_lem_12868 (S : aux_sym_10109) : auxDef_8883 S := by
  intro pf aux_sym_2141 aux_sym_10475 aux_sym_10011 cls aux_sym_8472 h_step_22961 D cr
  obtain ⟨c, hc⟩ := h_step_22961 D cr
  refine ⟨2 * D.n ^ 2 + 2 * c + 4, fun X B N k x y p v E n w m ψ lv aux_sym_9982 h_step_42991 ho hX aux_sym_9577 st h o aux_sym_7269 => by_contra fun ne => ?_⟩
  generalize S.C D = C at hc aux_sym_9982 h_step_42991 ho st h o
  obtain ⟨aux_sym_3759, aux_sym_5246, cp⟩ := id lv
  obtain ⟨k₀, wt⟩ := (aux_sym_5404 C).full
  have aux_sym_6746 : ∀ i, D.AuxStruct153 N k₀ fun x => C.θ 3 x i := fun i =>
    ⟨(aux_sym_5404 C).aux_sym_5811 i, fun γ g => (aux_sym_7103.P.of_complex_lem_817 wt i).2 γ (aux_sym_2902.aux_sym_10111 aux_sym_5246 g)⟩
  obtain ⟨r, aux_sym_6612, aux_sym_4629⟩ := aux_sym_10475 D C N k₀ aux_sym_3759 aux_sym_5246 wt
  obtain ⟨e, f, e0, aux_sym_4243, hf⟩ := aux_sym_10011 D _ (C.θ 3) N k₀ w n B ψ aux_sym_6746 h r aux_sym_6612
  obtain ⟨cl, s, s1, s2, aux_sym_7098⟩ := cls D p E N v.hp.1 cp
  have nz := (aux_sym_5404 C).model.ne
  have aux_sym_1718 : ∀ g ∈ aux_sym_995 D p E N, aux_sym_816 g y ∈ D.X := fun g q => q.1.2 y h_step_42991.1
  have ac : ∀ (γ : aux_sym_5527 D.n) g, aux_sym_816 (aux_sym_3395 γ.1 * g) y = aux_sym_47 γ (aux_sym_816 g y) := fun γ g => (aux_lem_29333 (aux_sym_5088 γ) g y).trans (aux_eq_lem_7574 γ _)
  obtain ⟨-, j, -, aux_sym_10280, -⟩ := st 0 0 0 ⟨(aux_sym_10665.P.aux_sym_10006 D).zero_mem, fun _ _ => by simp, fun _ _ _ _ _ _ => by simp⟩ (isBigO_zero _ _)
  have aux_sym_5432 : (0 : ℝ) < E := Nat.cast_pos.2 ((pow_pos v.hp.1.pos j).trans_le aux_sym_10280)
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have aux_sym_2679 := ho.1
  have := pf p v k _ _ s (fun g => f (aux_sym_816 g y)) (fun g => C.θ 3 (aux_sym_816 g y)) _ _ ((X + 2) ^ (2 * c))
    ((r * (e * m) : ℕ) / E - E * (r * (e * n * w) : ℕ)) h_step_42991.2.1 (by positivity) (by positivity) (fun g q => ⟨fun z => ?_,
      (hf _ (aux_sym_1718 g (s2 q))).1, ?_⟩) fun σ hσ => ?_
  · refine (aux_sym_373 (ρ := r * e) (by positivity) aux_sym_5432 n.cast_nonneg w.cast_nonneg aux_sym_9577 d0 s.card.cast_nonneg (by linarith)
      (by linarith) (by linarith) ((Nat.cast_le.2 s1).trans ((Nat.cast_pow _ _).trans_le
        (pow_le_pow_left₀ aux_sym_5432.le (by linarith) _))) ?_).not_gt aux_sym_7269
    push_cast at this
    simpa only [mul_assoc] using this
  · obtain ⟨γ, a, i, z⟩ := (hf _ (aux_sym_1718 g (s2 q))).2.1 z
    exact ne ⟨_, (cl g (s2 q) γ (aux_sym_2902.aux_sym_10111 aux_sym_5246 a)).2 a, i, (congrArg _ (ac γ g)).trans z⟩
  · obtain ⟨g1, ⟨j, l, d⟩, -⟩ := s2 q
    obtain ⟨a, t, t0, b⟩ := hc y h_step_42991.1 X g _ aux_sym_2679 ⟨nz y h_step_42991.1, ho.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).2⟩⟩ g1 d
    have := (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 l)
    have := Real.log_natCast_nonneg (p ^ j)
    exact ⟨a, t, t0, fun i => W.aux_sym_3091.mono (b i) ((pow_le_pow_left₀ (by positivity) (by nlinarith) c).trans_eq
      (pow_mul _ 2 c).symm)⟩
  obtain ⟨u, mu⟩ := aux_sym_6215 C h_step_42991 hσ
  obtain ⟨u₀, h_step_48375⟩ := aux_sym_6215 C aux_sym_9982 hσ
  have aux_sym_2634 := hσ _ h_step_42991.2.2.1
  obtain ⟨f', h_step_34112, hf'⟩ := aux_sym_4629 σ y y u _ _ f aux_sym_2634 mu aux_sym_4243 fun x q => (hf x q).1
  generalize r * (e * n * w) = K at aux_sym_4243 h_step_34112 hf hf' ⊢
  obtain ⟨x', aux_sym_1372⟩ := aux_sym_1139 C aux_sym_3759 aux_sym_5246 mu x aux_sym_9982.1
  obtain ⟨γ, g, rfl, cg⟩ := aux_sym_7916 C aux_sym_3759 aux_sym_1372 h_step_48375
  obtain ⟨v', h_step_56152, aux_sym_3836⟩ := aux_sym_1372
  obtain ⟨α, j, a1, a2, a3, aux_sym_6438, l⟩ := st K _ f' ⟨h_step_34112.1, fun x q => by
      obtain ⟨x₁, aux_sym_1372⟩ := aux_sym_1139 C aux_sym_3759 aux_sym_5246 mu x q
      obtain ⟨t, -, t1, t2⟩ := hf' _ _ aux_sym_1372
      exact aux_le_lem_9233 v ((congrArg₂ (Le _ K) t2 t1).mpr (aux_lem_6993 (of_ring_hom_complex_lem_24 (hf _ (C.wf _ _ _ _ aux_sym_1372.choose_spec.1).1).1 σ) t)) (nz x q),
    fun γ a x q t b => by
      rw [h_step_34112.2 γ a x q, pow_mul, smul_left_injective ℂ (nz x q) (b.symm.trans (Z.aux_sym_9554.aux_lem_12720 aux_sym_6746 a q))]; rfl⟩
    (aux_sym_2141 D C σ _ x v' N _ _ (Option _) (fun i => i.elim f fun i x => C.θ 3 x i ^ K) (fun i => i.elim f' fun i x => C.θ 3 x i ^ K)
      aux_sym_3759 aux_sym_5246 aux_sym_2634 h_step_56152 (fun i => by cases i; exacts [⟨aux_sym_4243, h_step_34112⟩, ⟨aux_sym_7250 (aux_sym_6746 _) K, aux_sym_7250 (aux_sym_6746 _) K⟩])
      (fun x q => (Function.ne_iff.1 (nz x q)).elim fun i n => ⟨some i, pow_ne_zero K n⟩) (fun z z' ⟨t, a, b⟩ => by
        obtain ⟨t, t0, t1, t2⟩ := hf' z z' ⟨t, a, aux_lem_30736 b aux_sym_3836⟩
        refine ⟨t ^ K, pow_ne_zero K t0, funext fun i => ?_⟩
        cases i
        exacts [t2, (congrArg (· ^ K) (congrFun t1 _)).trans ((mul_pow _ _ _).trans (congrArg _ (map_pow σ _ _).symm))]) none
      ((hf _ (aux_sym_3705 g aux_sym_9982.1)).2.2 m fun δ a => by
        rw [← aux_sym_10665.P.aux_sym_10662]
        refine o _ (mul_mem (aux_sym_2902.aux_sym_10111 aux_sym_5246 a) g) u u₀ ⟨σ, hσ, mu⟩ ⟨σ, hσ, h_step_48375⟩ (aux_lem_30736 (aux_sym_6724 aux_sym_6933 ?_) cg)
        simpa using aux_sym_6724 (aux_sym_8451 a) (aux_sym_6933 (A := γ.1))))
  obtain ⟨g', q, aux_sym_1372⟩ := aux_sym_8472 D C σ y u p E N v.hp.1 lv mu α ⟨a1, ⟨j, a2, a3⟩, aux_sym_6438⟩
  obtain ⟨δ, a, g₀, q₀, rfl⟩ := aux_sym_7098 g' q
  obtain ⟨t, t0, t1, t2⟩ := hf' _ _ aux_sym_1372
  have n1 := nz _ (aux_sym_1718 _ q)
  rw [ac, Z.aux_sym_9554.aux_lem_12720 aux_sym_6746 a (aux_sym_1718 _ (s2 q₀))] at t1 n1
  rw [ac, aux_sym_4243.2 δ a _ (aux_sym_1718 _ (s2 q₀)), pow_mul, map_mul, map_pow σ _ K, ← mul_assoc, ← mul_pow] at t2
  have p0 := v.ν.pos (mul_ne_zero t0 ((map_ne_zero σ).2 (left_ne_zero_of_smul n1)))
  refine ⟨g₀, q₀, le_of_mul_le_mul_left (le_of_eq_of_le ?_ (l.trans_eq ?_)) (pow_pos p0 K)⟩
  · exact ((congrArg v.ν t2).trans ((map_mul _ _ _).trans (congrArg (· * _) (map_pow _ _ _)))).symm
  · rw [neg_sub, ← mul_assoc (v.ν _ ^ K), ← mul_pow, Real.mul_iSup_of_nonneg p0.le]
    refine congrArg (· ^ K * _) (iSup_congr fun i => (congrArg v.ν ((congrFun t1 i).trans ?_)).trans (map_mul _ _ _))
    exact (congrArg (t * ·) (map_mul σ _ _)).trans (mul_assoc _ _ _).symm

end aux_sym_6671.aux_sym_6966.Q
