import Proofs.Matrix.MatrixComplexEventually6
import Proofs.MvPolynomial.MvpolyMatrixSubmodule74
import Proofs.Matrix.MatrixDetFinrankIff2
import Proofs.MvPolynomial.MvpolyPolyMatrixEq97

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace aux_sym_4729.aux_sym_3388.AuxNs492
open aux_sym_6671 aux_sym_6671.AuxStruct54 Matrix Metric K
open H (aux_sym_192)
open aux_sym_298 (AuxStruct68)
variable {D : AuxStruct54} {R a j r : ℕ} {F : ℕ → ℕ} {S : aux_sym_10109}

theorem aux_sym_1895 (i j R : ℕ) : A i (A j R) = A (i + j) R := (Function.iterate_add_apply _ _ _ _).symm
theorem aux_lem_24355 (K : Type) [Field K] [CharZero K] {q : ℚ} (h : aux_sym_1701 a q) : aux_sym_1701 a (q : K) := h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, by
  have := Polynomial.aeval_algHom_apply (Rat.castHom K).toIntAlgHom q P
  rw [k.2.2.2, map_zero] at this
  exact this⟩
theorem aux_lem_15474 {α : aux_sym_5046 D.n ℚ} {z : aux_sym_3583 D.n ℝ} (h : D.AuxNs199 D α) (m : z ∈ D.X) (c : D.aux_sym_1508 (D.aux_decl_364 z) = ⊥) :
    D.aux_sym_1508 (D.aux_decl_364 (aux_sym_192 D α z)) = ⊥ := by
  have aux_sym_1303 : ∀ a ∈ (D.aux_decl_364 z).map α.mulVecLin, ∀ b ∈ (D.aux_decl_364 z).map α.mulVecLin, ad D.L ℚ a *ᵥ b = 0 := by
    rintro _ ⟨a, a1, rfl⟩ _ ⟨b, aux_sym_8407, rfl⟩
    have : ad D.L ℚ a *ᵥ b = 0 := c.le (Submodule.subset_span ⟨a, a1, b, aux_sym_8407, rfl⟩)
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← h.2.2.1, ← mulVec_mulVec, this, mulVec_zero]
  have l : D.aux_decl_364 (aux_sym_192 D α z) ≤ (D.aux_decl_364 z).map α.mulVecLin := by
    refine sInf_le ⟨fun a ha b hb => ?_, ?_⟩
    · rw [aux_sym_1303 a ha b hb]
      exact zero_mem _
    · rw [L.aux_lem_7492]
      exact ⟨z, (L.aux_lem_32166 m).2.2, rfl⟩
  exact Submodule.span_eq_bot.2 fun _ ⟨a, ha, b, hb, e⟩ => e.trans (aux_sym_1303 a (l ha) b (l hb))
theorem aux_sym_5811 (c : AuxStruct68 D) {θ : aux_sym_3583 D.n ℝ → Fin r → ℂ} (h : ∀ i, D.aux_sym_8435 (θ · i)) : DifferentiableOn ℂ (fun v => θ (c.pt v)) c.Ω := by
  have e : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v m => by rw [← (c.bij.2 _ (c.bij.1 v m).1).2.2, (c.bij.1 v m).2]
  refine differentiableOn_pi.2 fun i => ?_
  obtain ⟨φ, d, k⟩ := h i
  exact (d.comp (LinearMap.toContinuousLinearMap c.B.mulVecLin).differentiable.differentiableOn
    fun v m => ⟨_, (c.bij.1 v m).1, e v m⟩).congr fun v m => (k _ (c.bij.1 v m).1).trans (congrArg φ (e v m))

section
variable (B : aux_sym_6058 R)
include B
theorem aux_lem_25318 : {α : aux_sym_5046 D.n ℚ | AuxNs4330 R α}.Finite :=
  Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => (((AuxNs366.aux_sym_4696 R {z | aux_sym_1701 R z} B fun _ => id).1.preimage
    (Rat.cast_injective (α := ℂ)).injOn).subset (s := _) (t := {q : ℚ | aux_sym_1701 R q}) fun _ => aux_lem_24355 ℂ)
theorem aux_lem_2645 (n : D.n ≤ R) {α : aux_sym_5046 D.n ℚ} {z : aux_sym_3583 D.n ℝ} (h : AuxNs4330 R α) (k : auxDef_6426 ℝ R z) : auxDef_6426 ℝ (A 9 R) (aux_sym_192 D α z) := by
  have : aux_sym_2733 (aux_sym_10768 B) D.n 0 := ⟨n⟩
  have : K.aux_sym_8737 ℝ (aux_sym_10768 B) z 0 := ⟨k⟩
  have u : K.aux_sym_8737 ℝ (aux_sym_10768 B) (α.map (Rat.cast : ℚ → ℝ)) 0 := ⟨fun y => aux_lem_24355 ℝ (h y.1 y.2.1)⟩
  unfold aux_sym_192
  generalize α.map (Rat.cast : ℚ → ℝ) = M at u
  exact aux_sym_13 (aux_sym_10768 B) 9
theorem small (l : r ≤ R) (l' : j ≤ R) {G : (Fin r → ℂ) × (Fin r → ℂ) → Prop} (h : aux_sym_7604 R G) {u : Fin r → ℂ}
    (e : ∀ p, G p → ∃ s : ℂ, p.2 = s • u) {i : Fin r} (n : u i ≠ 0) (x : ∃ v, G (v, (u i)⁻¹ • u)) :
    auxDef_6426 ℂ (A 20 R) (aux_sym_176 j ((u i)⁻¹ • u)) := by
  have := AuxNs366.aux_lem_10622.aux_sym_10768 B
  have : aux_sym_2733 (aux_sym_10768 B) r 0 := ⟨l⟩
  have : aux_sym_2733 (aux_sym_10768 B) j 0 := ⟨l'⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 B) h).comp
  have d : aux_sym_7604 (A 12 R) fun w : Fin r → ℂ => (∃ v, G (v, w)) ∧ w i = 1 := aux_sym_10488 (aux_sym_10768 B) 12
  have k := ((complex_le_lem_20 (AuxNs4961.aux_sym_7269 B) (aux_sym_5 (aux_sym_10768 B) _ 12) d ⟨x, inv_mul_cancel₀ n⟩).2 ((Set.countable_singleton ((u i)⁻¹ • u)).mono
    fun w ⟨⟨v, p⟩, q⟩ => by
      obtain ⟨s, (rfl : w = _)⟩ := e _ p
      exact congrArg (· • u) (eq_inv_of_mul_eq_one_left q))).1
  rw [aux_sym_1895] at k
  generalize (u i)⁻¹ • u = w at k
  have : K.aux_sym_8737 ℂ (aux_sym_10768 B) w 17 := ⟨k⟩
  exact fun t => aux_sym_13 (aux_sym_10768 B) 20 (b := ∏ l, w (t.1 l)) (by decide) t.2
theorem aux_sym_378 {μ : Type} [Fintype μ] (l : Fintype.card μ ≤ R) {W : Set (μ → ℂ)} (h : ∀ w ∈ W, auxDef_6426 ℂ R w) {v c : μ → ℂ} {s m : ℝ}
    (aux_sym_6589 : ∀ c, (∀ w ∈ W, c ⬝ᵥ w = 0) → c ⬝ᵥ v = 0) (hc : ∀ w ∈ W, ‖c ⬝ᵥ w‖ ≤ s) (hm : ∀ i, ‖v i‖ ≤ m) :
    ∃ n ≤ R, ‖c ⬝ᵥ v‖ ≤ n * (s * (Fintype.card μ * ((A 17 R + 1 : ℕ) * m))) := by
  obtain ⟨n, hn, M, w, ⟨N, e⟩, sp⟩ := aux_decl_33 W
  obtain ⟨t, rfl⟩ := sp v aux_sym_6589
  have : aux_sym_2733 (aux_sym_10768 B) (Fintype.card μ) 0 := ⟨l⟩
  have : aux_sym_2733 (aux_sym_10768 B) n 0 := ⟨hn.trans l⟩
  have : K.aux_sym_8737 ℂ (aux_sym_10768 B) M 0 := ⟨fun y => h _ (w y.2.1) (y.1, y.2.2)⟩
  have d : aux_sym_7604 (A 12 R) fun N : Matrix (Fin n) μ ℂ => N * M = 1 := aux_sym_10488 (aux_sym_10768 B) 12
  obtain ⟨N', e', k⟩ := (complex_le_lem_20 (AuxNs4961.aux_sym_7269 B) (aux_sym_5 (aux_sym_10768 B) _ 12) d e).1
  rw [aux_sym_1895] at k
  exact ⟨n, hn.trans l, aux_sym_4440 e' (fun a i => (AuxNs366.aux_sym_1298 _ _ (k (a, i, ()))).1.trans_eq (Nat.cast_succ _).symm) (fun a => hc _ (w a)) hm⟩
end

theorem aux_sym_158 (g : AuxStruct114 F) (N : AuxNs3439 F S) (cm : aux_sym_3590 F) (aux_sym_4091 : auxDef_2806 F) (aux_sym_6753 : auxDef_11976 F) : auxDef_10406 (aux_sym_8270 F) S := by
  intro D R b sd l j aux_sym_10144 P s hP hs x hx y hy
  have up : ∀ {i k : ℕ}, i ≤ k → F^[i] R ≤ F^[k] R := fun h => J.aux_lem_28344 g h R
  have lv : ∀ i, AuxNs34 3 (F^[i] R) := fun i => ⟨by decide, dvd_rfl, le_trans (by decide) (aux_lem_3922 g sd i).1⟩
  have nm : AuxStruct196 (S.C D) 3 (F^[1] R) := N.nm D 3 R sd (lv 0)
  have aux_sym_8744 := fun z => N.aux_sym_8744 D D 0 z 3 3 _ (aux_lem_3922 g sd 9) (aux_lem_3922 g sd 9) (lv 9) (lv 9)
    fun _ _ => (K.aux_sym_8737.aux_sym_256 (K := ℚ) (s := aux_sym_6872 g sd.1) (β := ℚ)).up (j := 9) (by decide) ()
  rw [← Function.iterate_succ_apply' F] at aux_sym_8744
  obtain ⟨k, hk, -, -, aux_sym_4243, -⟩ := nm.bs
  have hr := nm.r
  have sc := nm.sc
  generalize (S.C D).θ 3 = θ at *
  have aux_sym_3129 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have one : ∀ {n : ℕ} {u v : aux_sym_3583 D.n ℝ}, ‖u - v‖ ≤ 1 / n → ‖u‖ ≤ ‖v‖ + 1 := fun {n u v} h => by
    linarith [norm_sub_norm_le u v, (one_div (n : ℝ)).trans_le (Nat.cast_inv_le_one n)]
  have : ∀ i, aux_sym_2733 (aux_sym_6872 g sd.1) (F^[i] R) i := fun i => ⟨le_rfl⟩
  have : aux_sym_2733 (aux_sym_6872 g sd.1) j 0 := ⟨aux_sym_10144⟩
  have : aux_sym_2733 (aux_sym_6872 g sd.1) k 1 := ⟨hk⟩
  have : aux_sym_2733 (aux_sym_6872 g sd.1) ((S.C D).r 3) 1 := ⟨hr⟩
  have aux_sym_8905 : ∀ u : aux_sym_3583 D.n ℝ, ‖u‖ ≤ (F^[1] R : ℕ) + 2 → aux_sym_68 (F^[2] R) u ≤ (F^[5] R : ℕ) := fun u h =>
    aux_lem_31275 (a := F^[1] R + 2) (by exact_mod_cast h) (aux_sym_5 (aux_sym_6872 g sd.1) _ 5)
  have r2 : ∀ {n : ℕ}, F^[2] R ≤ n → ((F^[1] R : ℕ) : ℝ) + 2 ≤ n := fun h => by
    exact_mod_cast (aux_sym_5 (aux_sym_6872 g sd.1) (F^[1] R + 2) 2).trans h
  obtain ⟨z, aux_sym_10669, aux_sym_3384, zc⟩ := cm.at g sd 0 1
  obtain ⟨c, -, -, ch⟩ := (aux_sym_6753.at g sd 0 1).1
  obtain ⟨α₁, ⟨a1, a2⟩, aux_sym_4537⟩ := Set.exists_max_image {α | aux_sym_7169 D (F^[2] R) α ∧ ‖aux_sym_192 D α z - z‖ ≤ 1 / (F^[1] R : ℕ)}
    (fun α => ‖θ (aux_sym_192 D α z)‖) ((aux_lem_25318 (aux_lem_3922 g sd 2).1).subset fun _ h => h.1.2) (by_contra fun n => by
      have := aux_sym_4091.at g sd 1 2 (by decide) _ (Nat.zero_le _) _ (-1) (aux_sym_2962.K.aux_lem_1535 aux_sym_4243 (MvPolynomial.isHomogeneous_zero _ _ 0)) z aux_sym_10669
        (fun α p q => (n ⟨α, p, q⟩).elim) z aux_sym_10669.1
      linarith [(norm_nonneg _).trans this, aux_lt_lem_489 (b := F^[2] R) (y := z)])
  have h_step_53111 : aux_sym_192 D α₁ z ∈ D.X := a1.1.2.2.2 z aux_sym_10669.1
  have aux_sym_1733 := aux_lem_15474 a1.1 aux_sym_10669.1 zc
  have aux_sym_4203 : auxDef_6426 ℝ (F^[8] R) (aux_sym_192 D α₁ z) :=
    aux_lem_25768 (aux_lem_2645 (aux_lem_3922 g sd 2).1 (aux_lem_3922 g sd 2).2.1.1 a1.2 (aux_lem_25768 aux_sym_3384 (up (by decide)))) (aux_le_lem_3118 g R)
  have wn : ‖aux_sym_192 D α₁ z‖ ≤ (F^[1] R : ℕ) + 1 := by linarith [one a2, aux_sym_10669.2]
  have hb : ∀ u ∈ D.X, ‖θ u‖ ≤ ‖θ (aux_sym_192 D α₁ z)‖ * aux_sym_68 (F^[2] R) u := fun u m =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) aux_lt_lem_489.le)).2 fun i => aux_sym_4091.at g sd 1 2 (by decide) k hk _ _ (aux_sym_4243 i) z aux_sym_10669
      (fun α p q => (norm_le_pi_norm _ i).trans (aux_sym_4537 α ⟨p, q⟩)) u m
  clear aux_sym_4537 a2
  generalize aux_sym_192 D α₁ z = w at *
  have hb' : ∀ u ∈ D.X, ‖u‖ ≤ (F^[1] R : ℕ) + 2 → ‖θ u‖ ≤ ‖θ w‖ * (F^[5] R : ℕ) := fun u m h =>
    (hb u m).trans (mul_le_mul_of_nonneg_left (aux_sym_8905 u h) (norm_nonneg _))
  have s0 : 0 < ‖θ w‖ := (mul_pos_iff_of_pos_right aux_lt_lem_489).1 (one_pos.trans_le (sc.ge.trans (hb _ aux_sym_3129)))
  obtain ⟨-, c1, c2⟩ := ch w h_step_53111
  have aux_sym_10648 : ∀ u ∈ D.X, ‖u - w‖ ≤ 1 / (F^[7] R : ℕ) → ∃ i, θ u i ≠ 0 ∧ ‖(θ u i)⁻¹‖ ≤ 4 / ‖θ w‖ := fun u m h => by
    have aux_sym_7726 : aux_sym_68 (F^[1] R) w ≤ (F^[5] R : ℕ) := (aux_le_lem_5750 (up (by decide))).trans (aux_sym_8905 w (by linarith))
    have p0 := aux_lt_lem_489.trans_le aux_sym_7726
    have := aux_sym_3679 (f := fun v => θ (c.pt v)) (c := c.cd w) (v := c.cd u) aux_le_lem_1824 aux_sym_7726
      ((aux_sym_5811 c fun i => (aux_sym_4243 i).1.1).mono fun v a => (c1 v (ball_subset_closedBall a)).1) (fun v a => by
        obtain ⟨p, q⟩ := c1 v (ball_subset_closedBall a)
        have := (q.trans (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 a).le aux_lt_lem_489.le)).trans_eq (mul_inv_cancel₀ aux_lt_lem_489.ne')
        rw [(c.bij.2 w h_step_53111).2.1]
        exact hb' _ (c.bij.1 v p).1 (by linarith [norm_sub_norm_le (c.pt v) w]))
      ((c2 u m).trans (mul_le_mul_of_nonneg_left (h.trans (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast aux_sym_5 (aux_sym_6872 g sd.1) (4 * F^[5] R ^ 3) 7))) aux_lt_lem_489.le))
    rw [(c.bij.2 w h_step_53111).2.1, (c.bij.2 u m).2.1] at this
    exact aux_sym_7269 s0 this
  obtain ⟨aux_sym_6792, aux_sym_2418⟩ := rep hP
  obtain ⟨n, hn, fin⟩ := aux_sym_378 (aux_lem_3922 g sd 13).1 (aux_sym_5 (aux_sym_6872 g sd.1) _ 13) (v := aux_sym_176 j (θ y)) (c := aux_sym_6792) (s := (4 / ‖θ w‖) ^ j * s)
    (W := {v | ∃ α, aux_sym_7169 D (F^[8] R) α ∧ ‖aux_sym_192 D α w - w‖ ≤ 1 / (F^[7] R : ℕ) ∧ ∃ i, θ (aux_sym_192 D α w) i ≠ 0 ∧
      ‖(θ (aux_sym_192 D α w) i)⁻¹‖ ≤ 4 / ‖θ w‖ ∧ v = aux_sym_176 j ((θ (aux_sym_192 D α w) i)⁻¹ • θ (aux_sym_192 D α w))})
    (by
      rintro _ ⟨α, p, -, i, n, -, rfl⟩
      have q : aux_sym_4062 (0 : aux_sym_5046 D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
      have d := aux_sym_8744 _ (aux_lem_25768 (aux_lem_2645 (aux_lem_3922 g sd 8).1 (aux_lem_3922 g sd 8).2.1.1 p.2 aux_sym_4203) (aux_le_lem_3118 g R))
        ⟨fun _ => by rw [zero_mul, mul_zero], ⟨by rw [q, mul_zero], aux_lem_15474 p.1 h_step_53111 aux_sym_1733⟩, fun _ _ => by
          rw [q, zero_mulVec, zero_add]; exact p.1.2.2.2 w h_step_53111⟩
      simp only [q, zero_mulVec, zero_add] at d
      exact aux_lem_25768 (small (aux_lem_3922 g sd 10).1 (hr.trans (up (by decide))) (aux_sym_10144.trans (up (i := 0) (by decide))) d
        (fun _ ⟨_, _, _, t, _, _, e⟩ => ⟨t, congrArg Prod.snd e⟩) n ⟨_, w, h_step_53111, 1, _, one_ne_zero, inv_ne_zero n, rfl⟩) (aux_le_lem_3118 g R))
    (fun c' h => by
      obtain ⟨Q, hQ, aux_sym_1855⟩ := aux_sym_5201 c'
      have := aux_sym_4091.at g sd 7 8 (by decide) _ (aux_sym_5 (aux_sym_6872 g sd.1) _ 7) _ 0 (aux_sym_2962.K.aux_lem_1535 aux_sym_4243 hQ) w
        ⟨h_step_53111, by linarith [r2 (up (k := 7) (by decide))]⟩ (fun α p q => by
          obtain ⟨i, n, e⟩ := aux_sym_10648 _ (p.1.2.2.2 w h_step_53111) q
          have := h _ ⟨α, p, q, i, n, e, rfl⟩
          rw [aux_eq_lem_2920, dotProduct_smul, ← aux_sym_1855] at this
          exact norm_le_zero_iff.2 ((smul_eq_zero.1 this).resolve_left (pow_ne_zero _ (inv_ne_zero n)))) y hy
      rwa [zero_mul, norm_le_zero_iff, aux_sym_1855] at this)
    (by
      rintro _ ⟨α, p, q, i, -, e, rfl⟩
      rw [aux_eq_lem_2920, dotProduct_smul, ← aux_sym_2418, norm_smul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) e j) (hs _ ⟨p.1.2.2.2 w h_step_53111, by linarith [one q, r2 (aux_le_lem_3286 g l)]⟩)
        (norm_nonneg _) (by positivity))
    (aux_le_lem_5528 _)
  have : aux_sym_2733 (aux_sym_6872 g sd.1) n 13 := ⟨hn⟩
  have : aux_sym_2733 (aux_sym_6872 g sd.1) (A 17 (F^[13] R)) 15 := ⟨aux_le_lem_3118 g R⟩
  rw [aux_sym_2418]
  refine aux_decl_348 s0 ((norm_nonneg _).trans (hs z (aux_lem_19794 (aux_le_lem_3286 g l) aux_sym_10669))) (norm_nonneg _) (by positivity) (Nat.cast_nonneg _) fin
    (hb' x hx.1 (by linarith [(aux_lem_19794 (up (i := 0) (k := 1) (by decide)) hx).2])) ?_
  exact_mod_cast (aux_sym_5 (aux_sym_6872 g sd.1) (n * (Fintype.card (Fin j → Fin ((S.C D).r 3)) * ((A 17 (F^[13] R) + 1) * (4 * F^[5] R) ^ j))) 30).trans
    (aux_le_lem_3286 g l)

end aux_sym_4729.aux_sym_3388.AuxNs492
