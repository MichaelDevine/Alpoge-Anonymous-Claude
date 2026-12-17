import Proofs.Matrix.MatrixDetComplex64
import Proofs.Finset.ExpLogFinset14

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs475.AuxStruct153
open aux_sym_6671 aux_sym_6671.L Matrix Complex Filter Topology Metric MvPolynomial
open aux_sym_6671.aux_sym_298 (aux_sym_211 complex_deriv_eq_lem_10)
open aux_sym_6671.aux_sym_298.MatrixDetNs28 (aux_sym_9876)

theorem hom {r d : ℕ} {P : MvPolynomial (Fin r) ℂ} (h : P.IsHomogeneous d) (c : ℂ) (x : V r) :
    eval (fun i => c * x i) P = c ^ d * eval x P := by
  simp only [eval_eq', mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : ∑ i, m i = d := by rw [← h (mem_support_iff.1 hm)]; simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  rw [this]; ring
theorem aux_sym_373 {b : ℕ} (h : aux_sym_6058 b) : 2 ^ (400 * b) ≤ A 1 b := by
  have := Nat.two_mul_sq_add_one_le_two_pow_two_mul (b / 2 + 1)
  have l : 2 ^ (2 * (b / 2 + 1)) ≤ 2 ^ (b + 5) := Nat.pow_le_pow_right two_pos (by omega)
  have : 400 * b ≤ 2 * (b / 2 + 1) ^ 2 := by
    have a : b ≤ 2 * (b / 2 + 1) := by omega
    have c : 400 ≤ b / 2 + 1 := by unfold aux_sym_6058 at h; omega
    nlinarith [Nat.mul_le_mul c a]
  exact (Nat.pow_le_pow_right two_pos (by omega)).trans (N.aux_sym_7269 b)
theorem aux_le_lem_6531 {b c j : ℕ} {x : ℝ} (h : 1 ≤ b) (l : b ≤ c) (l' : j ≤ c) (x0 : 0 ≤ x) : (b * (1 + x)) ^ j ≤ aux_sym_9569 c x := by
  have : (1 : ℝ) ≤ b := by exact_mod_cast h
  have : (b : ℝ) ≤ c := by exact_mod_cast l
  exact (pow_le_pow_right₀ (by nlinarith) l').trans (pow_le_pow_left₀ (by positivity) (by gcongr) _)
variable {D : AuxStruct54}
theorem aux_sym_5632 (K : aux_sym_2962.AuxStruct76 D) {β : ℂ → aux_sym_3583 D.n ℝ} (m : ∀ᶠ u in 𝓝 0, β u ∈ D.X) (a : AnalyticAt ℂ (fun u => D.co D.y₀ (β u)) 0) :
    DifferentiableAt ℂ (fun u => K.cd (β u)) 0 :=
  ((aux_sym_2962.AuxNs2466.aux_decl_274 K).differentiableAt.comp 0 a.differentiableAt).congr_of_eventuallyEq (m.mono fun u hu => by
    show K.cd (β u) = aux_sym_2962.AuxNs2466.aux_decl_274 K (D.co D.y₀ (β u)); rw [← (K.bij.2 _ hu).2.2, aux_sym_2962.AuxNs2466.eq_of_complex_lem_655])

theorem aux_sym_7649 (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (aux_sym_5355 : aux_sym_298.auxDef_229) (wo : aux_sym_298.complexDef_385) (aux_sym_822 : aux_sym_2962.aux_sym_7375) : auxDef_12162 := by
  intro D K M b k r θ J hb aux_sym_10448 aux_sym_3824 aux_sym_5270 aux_sym_1352 aux_sym_8370 aux_sym_4243 full nu W
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have wf : D.AuxStruct153 M ((k + 1) * (K.N + 1) + 1) (aux_sym_7879 K θ J) := by rw [mul_comm]; exact wo D K.toAuxStruct68 M _ _ fun i => aux_sym_4243 (J i)
  refine ⟨wf, ?_⟩
  have h_step_21921 : 65536 ≤ b := hb
  have N := (aux_sym_9794 K).trans aux_sym_10448.1
  have n := aux_sym_10448.1
  obtain ⟨s, aux_sym_6682, h1, sU, sZ, sh, co, ht, nz, hd⟩ := aux_sym_4392 K J aux_sym_5355 (by omega) aux_sym_10448.1 aux_sym_3824 aux_sym_1352 (fun i => (aux_sym_4243 i).1) wf.1 nu
  obtain ⟨e, Ψ, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, aux_sym_8362⟩ := aux_sym_3824.mid
  have m : aux_sym_7899 e Ψ := ⟨m1, aux_sym_1112, aux_sym_9946, aux_sym_3185⟩
  have aux_sym_1749 : (b : ℝ) ≤ s.b := by rw [aux_sym_6682]; exact_mod_cast b.le_succ
  obtain ⟨aux_sym_4629, cG, h_step_37611, h_step_42461, h_step_42444⟩ := complex_of_det_norm_lem K (ε := e) (Ψ := Ψ) (by omega) (by omega) (by omega) (fun i j l => by
    rw [norm_intCast]; exact le_trans (by exact_mod_cast aux_sym_10448.2 i j l) aux_sym_1749) (fun i p => ⟨(aux_sym_3824.sz.2 i p).1.trans aux_sym_1749,
      (aux_sym_3824.sz.2 i p).2.trans aux_sym_1749⟩) (fun i j => ⟨(aux_sym_8362 i j).1.trans aux_sym_1749, (aux_sym_8362 i j).2.trans aux_sym_1749⟩) co ht hd
  have U : ∀ v, v ∈ s.U ↔ v ∈ K.Ω ∧ aux_sym_106 K (k + 1) θ J (K.pt v) ≠ 0 := fun v => by rw [sU]; rfl
  have h_step_24890 : ∀ y ∈ D.X, aux_sym_106 K (k + 1) θ J y ≠ 0 → K.cd y ∈ s.U := fun y hy h =>
    (U _).2 ⟨(K.bij.2 y hy).1, by rwa [(K.bij.2 y hy).2.1]⟩
  have aux_sym_1670 : ∀ y ∈ {y ∈ D.X | θ y (J 0) ≠ 0 ∧ W y ≠ 0}, K.cd y ∈ s.U := fun y h =>
    h_step_24890 y h.1 (mul_ne_zero h.2.1 (pow_ne_zero _ h.2.2))
  have P := fun v aux_sym_6589 => aux_sym_283 K aux_sym_1524 m (nz v aux_sym_6589)
  have aux_sym_5035 : ∀ γ ∈ D.aux_sym_5807 M, ∀ y ∈ D.X, aux_sym_47 γ y ∈ D.X ∧ D.aux_sym_9256 (aux_sym_10665.aux_sym_364 D γ) y ≠ 0 ∧ aux_sym_106 K (k + 1) θ J (aux_sym_47 γ y) =
      D.aux_sym_9256 (aux_sym_10665.aux_sym_364 D γ) y ^ ((k + 1) * ((k + 1) * (K.N + 1) + 1 + 1)) * aux_sym_106 K (k + 1) θ J y := fun γ g y hy => by
    obtain ⟨aux_sym_7014, -, aux_sym_2634⟩ := aux_sym_10665.P.aux_eq_lem_10405 (aux_sym_298.aux_sym_9507.aux_lem_7335 g)
    refine ⟨(aux_sym_2634 y hy).1, aux_sym_2962.AuxNs2466.ne_zero_of_complex_lem_39 ch aux_sym_1524 hy aux_sym_7014 (aux_sym_2634 y hy), ?_⟩
    rw [aux_sym_106, aux_sym_106, wf.2 γ g y hy, show θ (aux_sym_47 γ y) (J 0) = _ from (aux_sym_4243 (J 0)).2 γ g y hy, aux_sym_10665.aux_sym_364]; ring
  have mv : ∀ γ ∈ D.aux_sym_5807 M, ∃ z, (∀ v ∈ s.U, K.cd (aux_sym_47 γ (K.pt v)) ∈ s.U ∧ ((aux_sym_10665.aux_sym_364 D γ - 1) ^ 3 = 0 → z = aux_sym_10665.aux_sym_364 D γ) ∧
      aux_sym_1699 K (aux_decl_268 K θ J) e (K.cd (aux_sym_47 γ (K.pt v))) = z * aux_sym_1699 K (aux_decl_268 K θ J) e v ∧
      auxDef_7178 K (aux_decl_268 K θ J) e Ψ (K.cd (aux_sym_47 γ (K.pt v))) * z = auxDef_7178 K (aux_decl_268 K θ J) e Ψ v ∧ zᵀ * aux_sym_9261 D.L ℂ * z = aux_sym_9261 D.L ℂ) ∧
      ∀ v ∈ s.U, ∀ q, aux_sym_1797 K (aux_decl_268 K θ J) e Ψ (K.cd (aux_sym_47 γ (K.pt v))) q = aux_sym_1797 K (aux_decl_268 K θ J) e Ψ v q := fun γ g => by
    have a := aux_sym_298.aux_sym_9507.aux_lem_7335 g
    have aux_sym_7014 := (aux_sym_10665.P.aux_eq_lem_10405 a).1
    have u := mul_nonsing_inv _ aux_sym_7014.1
    have aux_sym_8046 : ∀ v ∈ s.U, K.cd (aux_sym_47 γ (K.pt v)) ∈ s.U := fun v aux_sym_6589 => by
      obtain ⟨aux_sym_7167, aux_sym_4350, aux_sym_725⟩ := aux_sym_5035 γ g _ (K.bij.1 v ((U v).1 aux_sym_6589).1).1
      exact h_step_24890 _ aux_sym_7167 (aux_sym_725 ▸ mul_ne_zero (pow_ne_zero _ aux_sym_4350) ((U v).1 aux_sym_6589).2)
    have aux_sym_1530 : ∀ q : Fin K.N, ∀ x ∈ D.X, θ (aux_sym_47 γ x) (J q.succ) / θ (aux_sym_47 γ x) (J 0) = θ x (J q.succ) / θ x (J 0) := fun q x hx => by
      rw [show θ (aux_sym_47 γ x) (J 0) = _ from (aux_sym_4243 _).2 γ g x hx, show θ (aux_sym_47 γ x) (J q.succ) = _ from (aux_sym_4243 _).2 γ g x hx]
      exact mul_div_mul_left _ _ (pow_ne_zero _ (aux_sym_5035 γ g x hx).2.1)
    have δ := fun v (aux_sym_6589 : v ∈ s.U) => @aux_decl_102 D K (aux_decl_268 K θ J) v _ (K.aux_sym_5811 γ a v ((U v).1 aux_sym_6589).1).differentiableAt
      (fun q => ((ht q).aux_sym_5420 _ (aux_sym_8046 v aux_sym_6589)).differentiableAt) (by
        filter_upwards [K.op.1.mem_nhds ((U v).1 aux_sym_6589).1] with w hw q
        have hx := (K.bij.1 w hw).1
        rw [aux_decl_268, (K.bij.2 _ (aux_sym_5035 γ g _ hx).1).2.1, aux_sym_1530 q _ hx, aux_decl_268]) (nz v aux_sym_6589) (nz _ (aux_sym_8046 v aux_sym_6589))
    have aux_sym_3644 : ∀ v ∈ s.U, aux_sym_8367 K (aux_decl_268 K θ J) (K.cd (aux_sym_47 γ (K.pt v))) = aux_sym_10665.aux_sym_364 D γ * aux_sym_8367 K (aux_decl_268 K θ J) v := fun v aux_sym_6589 =>
      eq_of_complex_analytic_lem_8 K aux_sym_1524 aux_sym_822 (τ := fun q y => θ y (J q.succ) / θ y (J 0)) a aux_sym_1530 ((U v).1 aux_sym_6589).1 (fun q => (ht q).aux_sym_5420 v aux_sym_6589) fun q => (ht q).aux_sym_5420 _ (aux_sym_8046 v aux_sym_6589)
    have aux_sym_1168 := fun v (aux_sym_6589 : v ∈ s.U) => rel K m (P v aux_sym_6589) (P _ (aux_sym_8046 v aux_sym_6589)) aux_sym_7014.2 u (by
      rw [aux_sym_5116 (aux_eq_lem_12569 K).1, aux_sym_5116 (aux_eq_lem_12569 K).1, Matrix.mul_assoc, Matrix.mul_assoc]; exact aux_sym_3644 v aux_sym_6589) (by
      rw [aux_lem_68 K aux_sym_1524 (aux_sym_4629.aux_sym_3558 (aux_sym_8046 v aux_sym_6589)) (nz _ (aux_sym_8046 v aux_sym_6589)), aux_lem_68 K aux_sym_1524 (aux_sym_4629.aux_sym_3558 aux_sym_6589) (nz v aux_sym_6589), mulVec_smul, mulVec_sum]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [δ v aux_sym_6589 (aux_sym_4711 K aux_sym_1524 (d := 0) (aux_sym_4629.aux_sym_3558 aux_sym_6589)).1 (aux_sym_4711 K aux_sym_1524 (d := 0) (aux_sym_4629.aux_sym_3558 (aux_sym_8046 v aux_sym_6589))).1
        (mem_of_superset (s.op.mem_nhds aux_sym_6589) aux_sym_3644) i, aux_sym_139])
    refine ⟨_, fun v aux_sym_6589 => ⟨aux_sym_8046 v aux_sym_6589, fun h => ?_, (aux_sym_1168 v aux_sym_6589).2⟩, fun v aux_sym_6589 q => ?_⟩
    · rw [mul_sub, eq_of_complex_lem_891 m.c m.aux_sym_3129 (r := γ.1.map Int.cast) (by ext i j; simp [aux_sym_10665.aux_sym_364]) (aux_sym_10576.aux_sym_9261 aux_sym_7014.2 u) (aux_sym_1168 v aux_sym_6589).1 h, mul_one,
        sub_add_cancel]
    · rw [aux_sym_1797, δ v aux_sym_6589 (cG.aux_sym_3558 aux_sym_6589) (cG.aux_sym_3558 (aux_sym_8046 v aux_sym_6589)) (mem_of_superset (s.op.mem_nhds aux_sym_6589) fun w hw => (aux_sym_1168 w hw).2.1) q]
      exact aux_sym_5116 (aux_sym_1168 v aux_sym_6589).2.2.1 _
  have Y : b + 1 ≤ 2 ^ b := Nat.lt_two_pow_self
  have nm := aux_sym_373 hb
  have poly : ∀ F, aux_sym_995 s 0 (300 * s.b) F → (∀ γ ∈ D.aux_sym_5807 M, ∀ v ∈ s.U, F (K.cd (aux_sym_47 γ (K.pt v))) = F v) →
      ∃ Q : MvPolynomial (Fin (r + 1)) ℂ, Q.totalDegree ≤ A 1 b ∧
        ∀ y ∈ {y ∈ D.X | θ y (J 0) ≠ 0 ∧ W y ≠ 0}, F (K.cd y) = eval (aux_sym_6886 K (k + 1) θ J y) Q := fun F c i => by
    obtain ⟨H, hH, q⟩ := c.2.1
    have q' : ∀ y ∈ D.X, aux_sym_106 K (k + 1) θ J y ≠ 0 → H (K.cd y) = F (K.cd y) * aux_sym_106 K (k + 1) θ J y ^ 2 ^ (300 * s.b) := fun y hy h => by
      rw [← q _ (h_step_24890 y hy h), (sh _).1, (K.bij.2 y hy).2.1]
    generalize hc : 2 ^ (300 * s.b) = c at q'
    obtain ⟨Q, aux_sym_4884, aux_sym_6486⟩ := full (((k + 1) * (K.N + 1) + 1 + 1) * (c + 1)) (fun y => H (K.cd y) * aux_sym_106 K (k + 1) θ J y)
      ⟨aux_sym_9876 ((h1 _).1 (mul_mem hH s.hh.1)) fun y hy => by rw [Pi.mul_apply, (sh _).1, (K.bij.2 y hy).2.1], fun γ g y hy => by
        obtain ⟨aux_sym_7167, aux_sym_4350, aux_sym_725⟩ := aux_sym_5035 γ g y hy
        by_cases h : aux_sym_106 K (k + 1) θ J y = 0
        · simp only [aux_sym_725, h, mul_zero]
        · have := i γ g _ (h_step_24890 y hy h)
          rw [(K.bij.2 y hy).2.1] at this
          show H _ * _ = _ * (H _ * _)
          rw [q' y hy h, q' _ aux_sym_7167 (aux_sym_725 ▸ mul_ne_zero (pow_ne_zero _ aux_sym_4350) h), this, aux_sym_725, ← mul_assoc (k + 1), pow_mul, aux_sym_10665.aux_sym_364]; ring⟩
    refine ⟨rename Fin.succ Q * X 0 ^ (c + 1), (totalDegree_mul _ _).trans ((add_le_add ((totalDegree_rename_le _ _).trans
      aux_sym_4884.totalDegree_le) (totalDegree_X_pow _ _).le).trans (le_trans ?_ nm)), fun y h => ?_⟩
    · have c1 : c + 1 ≤ 2 ^ (390 * b) := hc ▸ Nat.pow_lt_pow_right one_lt_two (by omega)
      have c2 : (k + 1) * (K.N + 1) + 1 + 1 + 1 ≤ 2 ^ (10 * b) := (aux_sym_8639 (by omega) aux_sym_1352 N).1.trans (Nat.pow_le_pow_right two_pos (by omega))
      rw [← Nat.succ_mul, show 400 * b = 10 * b + 390 * b by omega, pow_add]
      exact Nat.mul_le_mul c2 c1
    · obtain ⟨hy, n0, n1 : aux_sym_7879 K θ J y ≠ 0⟩ := h
      have a := aux_sym_6486 y hy
      have a' := hom aux_sym_4884 (θ y (J 0)) fun i => θ y i / θ y (J 0)
      simp only [mul_div_cancel₀ _ n0] at a'
      rw [q' y hy (mul_ne_zero n0 (pow_ne_zero _ n1)), a', aux_sym_106, mul_assoc, ← pow_succ, pow_mul, pow_succ' (θ y (J 0)), mul_pow,
        mul_pow, mul_left_comm, mul_assoc, mul_right_inj' (pow_ne_zero _ n0)] at a
      rw [map_mul, eval_rename, map_pow, eval_X, aux_sym_6886, Fin.cons_zero, div_pow, ← mul_div_assoc,
        eq_div_iff (pow_ne_zero _ (pow_ne_zero _ n1)), a, mul_comm]
      rfl
  have aux_sym_8744 : ∀ F, aux_sym_995 s 0 (300 * s.b) F → ∀ y ∈ {y ∈ D.X | θ y (J 0) ≠ 0 ∧ W y ≠ 0}, aux_sym_2962.complexEventuallyNhdsDef_25 D (fun x => F (K.cd x)) y ∧
      ‖F (K.cd y)‖ ≤ aux_sym_9569 (A 1 b) (‖y‖ + ‖aux_sym_6886 K (k + 1) θ J y‖) := fun F c y h => by
    refine ⟨(aux_sym_2962.AuxNs2466.complex_analytic_iff_lem K h.1).2 ((c.aux_sym_5420 _ (aux_sym_1670 y h)).congr ?_), (c.2.2 _ (sZ ▸ aux_sym_1670 y h) _ (mem_closedBall_self (by simp))).trans ?_⟩
    · filter_upwards [K.op.1.mem_nhds (K.bij.2 y h.1).1] with w hw
      rw [(K.bij.1 w hw).2]
    · rw [(sh _).2, (K.bij.2 y h.1).2.1, ← pow_mul, ← pow_mul, ← pow_add]
      refine aux_le_lem_6531 (by omega) (le_trans (by omega) ((Nat.lt_two_pow_self (n := 400 * b)).le.trans nm)) (le_trans ?_ nm) (by positivity)
      exact (Nat.mul_le_mul_right _ Y).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))
  choose! z aux_sym_5343 h_step_18072 using mv
  choose Ω h_step_13572 h_step_35092 using fun q i j => poly _ (h_step_42461 q i j) fun γ g v aux_sym_6589 => congrFun (congrFun (h_step_18072 γ g v aux_sym_6589 q) i) j
  choose Γ h_step_51700 h_step_20331 using fun i j => poly _ (h_step_42444 i j) fun γ g v aux_sym_6589 => congrFun (congrFun (by
    obtain ⟨-, -, a, -, c⟩ := aux_sym_5343 γ g v aux_sym_6589
    rw [mul_assoc] at c
    simp only [a, transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (aux_sym_9261 D.L ℂ), aux_sym_5116 c] :
      (aux_sym_1699 K (aux_decl_268 K θ J) e (K.cd (aux_sym_47 γ (K.pt v))))ᵀ * aux_sym_9261 D.L ℂ * aux_sym_1699 K (aux_decl_268 K θ J) e (K.cd (aux_sym_47 γ (K.pt v))) =
        (aux_sym_1699 K (aux_decl_268 K θ J) e v)ᵀ * aux_sym_9261 D.L ℂ * aux_sym_1699 K (aux_decl_268 K θ J) e v) i) j
  let σ := (Fintype.equivFin (aux_sym_8737 K.N ⊕ Fin D.n)).symm
  refine ⟨_, fun y => (aux_sym_1699 K (aux_decl_268 K θ J) e (K.cd y)).submatrix id σ, fun y => (auxDef_7178 K (aux_decl_268 K θ J) e Ψ (K.cd y)).submatrix σ id,
    (AuxNs78 K).submatrix σ σ, (AuxNs238 K).submatrix σ id, ⟨?_, fun y h i j => ⟨(aux_sym_8744 _ (cG i (σ j)) y h).1, (aux_sym_8744 _ (h_step_37611 (σ j) i) y h).1⟩⟩,
    fun γ g u y h => ?_, fun y h => ⟨?_, congrArg (·.submatrix σ id) (aux_eq_lem_9665 K), fun v => ?_, fun v => ?_⟩,
    ⟨fun l => of fun i j => ∑ q with (J q.succ).succ = l, Ω q (σ i) (σ j), fun l i j => totalDegree_finsetSum_le
      (s := Finset.univ.filter fun q : Fin K.N => (J q.succ).succ = l) (f := fun q => Ω q (σ i) (σ j)) fun q _ => h_step_13572 _ _ _,
      fun β e1 e2 i j => ?_⟩, ⟨of fun i j => Γ (σ i) (σ j), fun i j => h_step_51700 (σ i) (σ j), fun y h => Matrix.ext fun i j => h_step_20331 (σ i) (σ j) y h⟩,
    fun y h i j => ⟨(aux_sym_8744 _ (cG i (σ j)) y h).2, (aux_sym_8744 _ (h_step_37611 (σ j) i) y h).2⟩⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (Nat.add_le_add_left n _).trans ((aux_sym_8639 (by omega) aux_sym_1352 N).2.1.trans ((Nat.pow_le_pow_right two_pos (by omega)).trans nm))
  · obtain ⟨-, a1, a2, a3, -⟩ := aux_sym_5343 γ g _ (aux_sym_1670 y h)
    rw [(K.bij.2 y h.1).2.1, a1 u] at a2 a3
    exact ⟨congrArg (·.submatrix id σ) a2, congrArg (·.submatrix σ id) a3⟩
  · exact (submatrix_mul_equiv _ _ _ σ _).trans (aux_sym_62 K m (P _ (aux_sym_1670 y h)))
  · beta_reduce
    rw [submatrix_mul_equiv]
    exact (aux_sym_4638 K aux_sym_1524 ch h.1 v).1.trans (aux_decl_311 K m (P _ (aux_sym_1670 y h)) v).1
  · beta_reduce
    rw [submatrix_mul_equiv]
    refine ((aux_sym_4638 K aux_sym_1524 ch h.1 v).2.trans (aux_decl_311 K m (P _ (aux_sym_1670 y h)) v).2).trans ⟨fun ⟨u, a⟩ => ⟨u ∘ σ, ?_⟩, fun ⟨u, a⟩ => ⟨u ∘ σ.symm, ?_⟩⟩
    · rw [submatrix_mulVec_equiv, Function.comp_assoc u, σ.self_comp_symm]; exact a
    · rw [submatrix_mulVec_equiv] at a; exact a
  · have h := e1.self_of_nhds
    have aux_sym_6589 := aux_sym_1670 _ h
    have aux_sym_3308 := (aux_sym_5632 K (e1.mono fun _ => And.left) e2).hasDerivAt
    generalize deriv (fun u => K.cd (β u)) 0 = d at aux_sym_3308
    have dt : ∀ q : Fin K.N, deriv (fun u => aux_sym_6886 K (k + 1) θ J (β u) (J q.succ).succ) 0 = (aux_sym_211 (aux_decl_268 K θ J) (K.cd (β 0)) *ᵥ d) q :=
      fun q => by
        rw [← complex_deriv_eq_lem_10, ← (((ht q).aux_sym_5420 _ aux_sym_6589).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 aux_sym_3308).deriv]
        refine EventuallyEq.deriv_eq (e1.mono fun u hu => ?_)
        show _ = aux_decl_268 K θ J q (K.cd (β u))
        rw [aux_decl_268, (K.bij.2 _ hu.1).2.1]; rfl
    have aux_sym_10448 : (∑ l, deriv (fun u => aux_sym_6886 K (k + 1) θ J (β u) l) 0 • (of fun i j => ∑ q with (J q.succ).succ = l,
        Ω q (σ i) (σ j)).map (eval (aux_sym_6886 K (k + 1) θ J (β 0)))) =
        (auxDef_7178 K (aux_decl_268 K θ J) e Ψ (K.cd (β 0)) * aux_sym_1133 (aux_sym_1699 K (aux_decl_268 K θ J) e) (K.cd (β 0)) d).submatrix σ σ := by
      have aux_sym_4684 : aux_sym_1133 (aux_sym_1699 K (aux_decl_268 K θ J) e) (K.cd (β 0)) d = ∑ q, (aux_sym_211 (aux_decl_268 K θ J) (K.cd (β 0)) *ᵥ d) q •
          aux_sym_1133 (aux_sym_1699 K (aux_decl_268 K θ J) e) (K.cd (β 0)) ((aux_sym_211 (aux_decl_268 K θ J) (K.cd (β 0)))⁻¹ᵀ q) := by
        ext i j
        conv_lhs => rw [← one_mulVec d, ← nonsing_inv_mul _ (nz _ aux_sym_6589).isUnit, ← mulVec_mulVec, mulVec_eq_sum]
        simp only [aux_sym_1133, of_apply, map_sum, Matrix.sum_apply, op_smul_eq_smul, map_smul, Matrix.smul_apply]
      ext i j
      rw [aux_sym_4684, Matrix.mul_sum, submatrix_apply, Matrix.sum_apply, Matrix.sum_apply,
        ← Finset.sum_fiberwise Finset.univ fun q : Fin K.N => (J q.succ).succ]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.smul_apply, map_apply, of_apply, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [← (Finset.mem_filter.1 hq).2, dt, ← h_step_35092 q _ _ _ h, Matrix.mul_smul]; rfl
    refine ((cG.aux_sym_3558 aux_sym_6589 i (σ j)).hasFDerivAt.comp_hasDerivAt 0 aux_sym_3308).deriv.trans (Eq.symm ?_)
    refine (congrArg (fun X : aux_sym_9930 _ => ((aux_sym_1699 K (aux_decl_268 K θ J) e (K.cd (β 0))).submatrix id σ * X : aux_sym_3528 _ _) i j) aux_sym_10448).trans ?_
    beta_reduce
    rw [submatrix_mul_equiv, aux_sym_5116 (show aux_sym_1699 K _ e _ * auxDef_7178 K _ e Ψ _ = 1 from aux_sym_62 K m (P _ aux_sym_6589)), Matrix.one_mul]; rfl

end aux_sym_4729.AuxNs475.AuxStruct153
