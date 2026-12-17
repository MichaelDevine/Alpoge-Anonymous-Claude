import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.Matrix.MatrixRingHomAlgHom6
import Proofs.Norm.RingHomPrimeNorm2
import Proofs.NumberField.NumberFieldValuationPadicEq
import Proofs.MvPolynomial.MvpolyRingHomComplexMem
import Proofs.Polynomial.PolyMatrixRingHom4
import Proofs.MvPolynomial.MvpolyMatrixRingHom7
import Proofs.NumberField.NumberFieldMod12
import Proofs.NumberField.NumberFieldMvpolyMatrix41
import Proofs.MvPolynomial.MvpolyMatrixFinrankEq5
import Proofs.Matrix.MatrixLinearMapComplexNeZero

namespace aux_sym_4191.H

open Matrix Complex Filter Topology AuxNs2092.K AuxNs2092.K.aux_sym_6445
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω Ω' : Matrix ν ν ℂ}

omit [DecidableEq ν] in
theorem aux_lem_5129 {k k' : ℝ} {F G : V ν → ℂ} (h : aux_sym_8435 Ω k F) (h' : aux_sym_8435 Ω k' G) :
    aux_sym_8435 Ω (k + k') (F * G) := by
  obtain ⟨f, f1, f2⟩ := h
  obtain ⟨g, g1, g2⟩ := h'
  exact ⟨f * g, f1.mul g1, fun a => by
    simp only [Pi.mul_apply, f2, g2, ofReal_add, add_mul, aux_lem_32162]; ring⟩

theorem aux_eq_lem_2848 (a b : V ν) (F) : aux_sym_79 1 a (aux_sym_79 1 b F) = ex (2 * sym b a) • aux_sym_79 1 b (aux_sym_79 1 a F) := by
  rw [eq_of_complex_lem_1000, eq_of_complex_lem_1000, smul_smul, ← aux_lem_32162, aux_eq_lem_2536 a, add_comm a]
  congr 2
  push_cast
  ring

theorem aux_lem_5485 {K : ℕ} (s : aux_sym_4990 Ω) (K0 : K ≠ 0) (e : Even K) {F : V ν → ℂ} (h₂ : aux_sym_8435 Ω K F)
    (h₃ : ∀ l, aux_sym_79 K (aux_sym_5846 l) F = F) {G} (hG : G = fun y : V ν => F (y.1, (K : ℝ)⁻¹ • y.2)) :
    aux_sym_4990 ((K : ℂ) • Ω) ∧ ∀ b : aux_sym_6119 ν K, ∃ c : ℂ, P b G = c • aux_sym_79 1 (aux_sym_283 b) (aux_sym_4578 ((K : ℂ) • Ω)) ∧
      (P b G ≠ 0 → b.2 = fun _ => ⟨0, K0.bot_lt⟩) := by
  have := NeZero.mk K0
  have aux_sym_5270 : (K : ℝ) ≠ 0 := NeZero.ne _
  have aux_sym_5336 : (K : ℂ) ≠ 0 := NeZero.ne _
  have s' : aux_sym_4990 ((K : ℂ) • Ω) := ⟨s.1.smul _, by
    convert s.2.smul (a := (K : ℝ)) (by positivity) using 1
    ext
    simp⟩
  have t : ∀ l : (ν → ℤ) × (ν → ℤ), aux_sym_79 1 (aux_sym_5846 (l.1, (K : ℤ) • l.2)) G = G := fun l => funext fun y => by
    have := congrFun (h₃ l) (y.1, (K : ℝ)⁻¹ • y.2)
    rw [hG]
    convert this using 1
    simp only [aux_sym_79]
    congr 2
    · simp only [sym, aux_sym_5846, dotProduct, Pi.smul_apply, smul_eq_mul, ← ofReal_mul, mul_sub,
        Finset.mul_sum]
      congr 2 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> push_cast <;> field_simp
    · ext i <;> simp [aux_sym_5846, mul_add, aux_sym_5270]
  have g : aux_sym_8435 ((K : ℂ) • Ω) 1 G := by
    obtain ⟨f, f₁, f₂⟩ := h₂
    refine ⟨fun z => f ((K : ℂ)⁻¹ • z), f₁.comp (by fun_prop), fun y => ?_⟩
    have : aux_sym_5201 ((K : ℂ) • Ω) y = (K : ℂ) • aux_sym_5201 Ω (y.1, (K : ℝ)⁻¹ • y.2) := by
      simp [aux_sym_5201, complex_eq_lem_32, smul_mulVec, smul_smul, aux_sym_5336]
    simp only [hG, f₂, this, inv_smul_smul₀ aux_sym_5336, dotProduct_smul, smul_eq_mul, ofReal_one, one_mul,
      ofReal_natCast]
  refine ⟨s', fun b => (aux_sym_5281 s' e g (fun l => ?_) b).imp fun c hc => ⟨hc, fun ne => funext fun i => ?_⟩⟩
  · convert t ((K : ℤ) • l.1, l.2) using 2
    ext <;> simp [aux_sym_5846]
  have p := t (Pi.single i 2, 0)
  rw [smul_zero] at p
  have q : aux_sym_79 1 (aux_sym_5846 (Pi.single i 2, 0)) (P b G) = P b G := by
    rw [P, aux_lem_25693]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [S, aux_eq_lem_401, aux_eq_lem_401, aux_eq_lem_2848, p, aux_eq_lem_5543, ofReal_intCast, aux_eq_lem_6007, one_smul]
  have p' := t (Pi.single i 1, 0)
  rw [smul_zero] at p'
  have q' : aux_sym_79 1 (aux_sym_5846 (Pi.single i 1, 0)) (P b G) = P b G := by
    rw [P, aux_lem_25693]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [S, aux_eq_lem_401, aux_eq_lem_401, aux_eq_lem_2848, p', aux_eq_lem_5543, ofReal_intCast, aux_eq_lem_6007, one_smul]
  conv_lhs at q' => rw [hc, aux_eq_lem_401, aux_eq_lem_2848, s'.complex_eq_lem_402, dotProduct_zero, zpow_zero, one_smul,
    smul_comm, ← hc]
  obtain ⟨j, hj⟩ := eq_of_complex_lem_481 (r := sym (aux_sym_283 b) (aux_sym_5846 (Pi.single i 1, 0))) (by
    push_cast
    exact smul_left_injective ℂ ne (q'.trans (one_smul _ _).symm))
  rw [aux_eq_lem_1092] at hj
  simp only [sym, aux_sym_283, dotProduct_zero, dotProduct_single, mul_one, zero_sub] at hj
  have : ((b.2 i : ℕ) : ℤ) = K * -j := by
    field_simp at hj
    exact_mod_cast (by push_cast; linear_combination -hj : ((b.2 i : ℕ) : ℝ) = K * (-j : ℤ))
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, this⟩) (b.2 i).2)

theorem aux_ne_zero_lem_1178 (s : aux_sym_4990 Ω) (k : ℕ) : ∃ F, aux_sym_8435 Ω (2 * k : ℕ) F ∧
    (∀ l, aux_sym_79 (2 * k : ℕ) (aux_sym_5846 l) F = F) ∧ F 0 ≠ 0 := by
  obtain ⟨u, hu⟩ := Function.ne_iff.1 s.aux_ne_zero_lem_255
  induction k with
  | zero => exact ⟨1, ⟨1, differentiable_const _, by simp [aux_eq_lem_5043]⟩,
      fun l => funext fun a => by simp [aux_sym_79, aux_eq_lem_5043], one_ne_zero⟩
  | succ k ih =>
    obtain ⟨F, a, b, c⟩ := ih
    refine ⟨F * (aux_sym_79 1 u (aux_sym_4578 Ω) * aux_sym_79 1 (-u) (aux_sym_4578 Ω)), ?_, fun l => funext fun y => ?_, ?_⟩
    · convert aux_lem_5129 a (aux_lem_5129 (s.aux_sym_5811.aux_sym_79 s u) (s.aux_sym_5811.aux_sym_79 s (-u))) using 1
      push_cast
      ring
    · have e₁ := congrFun (aux_eq_lem_2848 (aux_sym_5846 l) u (aux_sym_4578 Ω)) y
      have e₂ := congrFun (aux_eq_lem_2848 (aux_sym_5846 l) (-u) (aux_sym_4578 Ω)) y
      have e₃ := congrFun (b l) y
      rw [s.complex_eq_lem_402, aux_eq_lem_401, smul_smul, Pi.smul_apply, smul_eq_mul, aux_sym_79] at e₁ e₂
      rw [aux_sym_79] at e₃
      have e₄ : ex (2 * sym u (aux_sym_5846 l)) * ex (2 * sym (-u) (aux_sym_5846 l)) = 1 := by
        rw [← aux_lem_32162, aux_eq_lem_16444, ← aux_eq_lem_5043]
        congr 1
        push_cast
        ring
      rw [aux_sym_79, show (((2 * (k + 1) : ℕ) : ℝ) : ℂ) * sym (aux_sym_5846 l) y = ((2 * k : ℕ) : ℝ) * sym (aux_sym_5846 l) y +
        (((1 : ℝ) : ℂ) * sym (aux_sym_5846 l) y + (1 : ℝ) * sym (aux_sym_5846 l) y) by push_cast; ring, aux_lem_32162, aux_lem_32162]
      simp only [Pi.mul_apply]
      rw [mul_mul_mul_comm, mul_mul_mul_comm (ex _) (ex _), e₁, e₂, e₃, mul_mul_mul_comm,
        mul_mul_mul_comm (ex _), e₄, complex_eq_lem_363, one_mul, one_mul]
    · simpa [aux_sym_79, c, aux_ne_zero_lem_866, aux_eq_lem_15567] using hu

theorem eq_zero_of_complex_lem_123 (s : aux_sym_4990 Ω) {k m : ℕ} (h₀ : m ≠ 0) (h₁ : 2 * k ∣ m) {F : V ν → ℂ}
    (h₂ : aux_sym_8435 Ω (2 * k : ℕ) F) (h₃ : ∀ l, aux_sym_79 (2 * k : ℕ) (aux_sym_5846 l) F = F)
    (h₄ : ∀ a, aux_sym_83 m a → F a = 0) : F = 0 := by
  obtain ⟨H, a₁, a₂, a₃⟩ := aux_ne_zero_lem_1178 s k
  obtain ⟨d, rfl⟩ := h₁
  have e := even_two_mul k
  generalize 2 * k = K at *
  have K0 := left_ne_zero_of_mul h₀
  have := NeZero.mk K0
  have aux_sym_5270 : (K : ℝ) ≠ 0 := NeZero.ne _
  have c0 : (Fintype.card (aux_sym_6119 ν K) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  by_contra ne
  obtain ⟨G, hG⟩ : ∃ G, G = fun y : V ν => F (y.1, (K : ℝ)⁻¹ • y.2) := ⟨_, rfl⟩
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((complex_card_eq_lem_9 (m := K) (F := G)).trans_ne (smul_ne_zero c0 fun z => ne (funext fun y => by
      simpa [hG, aux_sym_5270] using congrFun z (y.1, (K : ℝ) • y.2))))
  obtain ⟨c, p, q⟩ := (aux_lem_5485 s K0 e h₂ h₃ hG).2 b
  have z : ∀ b' : aux_sym_6119 ν K, (b'.2 = fun _ => ⟨0, K0.bot_lt⟩) → aux_sym_4578 ((K : ℂ) • Ω) (aux_sym_283 b') = 0 :=
    fun b' q' => by
      have := congrFun p (aux_sym_283 b' - aux_sym_283 b)
      rw [P, Finset.sum_apply, Finset.sum_eq_zero fun x _ => by
        rw [Pi.smul_apply, S, Pi.smul_apply, aux_sym_79, hG]
        beta_reduce
        rw [h₄ _ ⟨h₀, (fun i => d * ((b'.1 i : ℕ) - (b.1 i : ℕ) + K * (x.1 i : ℕ)),
          fun i => d * (x.2 i : ℕ)), by
            ext i <;> simp [aux_sym_283, aux_sym_5846, up, q', q hb] <;> field_simp⟩]
        simp, Pi.smul_apply, aux_sym_79, sub_add_cancel, smul_eq_mul, eq_comm] at this
      simpa [aux_ne_zero_lem_866, show c ≠ 0 from fun z => hb (by rw [p, z, zero_smul])] using this
  have := congrFun (complex_card_eq_lem_9 (m := K) (F := fun y : V ν => H (y.1, (K : ℝ)⁻¹ • y.2))) 0
  rw [Finset.sum_apply, Finset.sum_eq_zero fun b' _ => by
    obtain ⟨c', p', q'⟩ := (aux_lem_5485 s K0 e a₁ a₂ rfl).2 b'
    by_contra n
    exact n (by rw [p', Pi.smul_apply, aux_sym_79, zero_add, z b' (q' fun w => n (congrFun w 0))]; simp)] at this
  exact mul_ne_zero c0 a₃ (by simpa using! this.symm)

theorem complex_lem_372 (s : aux_sym_4990 Ω) : AnalyticOnNhd ℂ (aux_sym_7047 2 Ω) Set.univ :=
  complex_of_matrix_deriv_lem_6 (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ => differentiableOn_const _)
    differentiableOn_id (fun _ _ => s) 2

theorem complex_ne_zero_lem_36 (s : aux_sym_4990 Ω) (a : V ν) : ∃ c : ℂ, c ≠ 0 ∧ aux_sym_7047 2 Ω (aux_sym_5201 Ω a) = c • aux_sym_317 2 Ω a :=
  ⟨_, inv_ne_zero (aux_ne_zero_lem_866 _), by rw [s.aux_eq_lem_3278, inv_smul_smul₀ (aux_ne_zero_lem_866 _)]⟩

theorem aux_ne_zero_lem_239 (s : aux_sym_4990 Ω) (z) : aux_sym_7047 2 Ω z ≠ 0 := by
  obtain ⟨P, hP⟩ := s.aux_lem_29120
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨c, p, q⟩ := complex_ne_zero_lem_36 s a
  rw [hP, q]
  exact smul_ne_zero p (s.aux_ne_zero_lem_1108 even_two two_ne_zero a)

theorem aux_iff_lem_2089 (s : aux_sym_4990 Ω) {z w} :
    (∃ c : ℂ, aux_sym_7047 2 Ω z = c • aux_sym_7047 2 Ω w) ↔ ∃ l, z = w + aux_sym_5201 Ω (aux_sym_5846 l) := by
  obtain ⟨P, hP⟩ := s.aux_lem_29120
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨b, rfl⟩ := P.surjective w
  obtain ⟨c, p, q⟩ := complex_ne_zero_lem_36 s a
  obtain ⟨c', p', q'⟩ := complex_ne_zero_lem_36 s b
  rw [hP, q, q']
  refine ⟨fun ⟨x, e⟩ => (s.aux_lem_494 (c := c⁻¹ * (x * c')) (by
    rw [mul_smul, mul_smul, ← e, inv_smul_smul₀ p])).imp fun l e => by rw [e, aux_eq_lem_8190],
    fun ⟨l, e⟩ => ?_⟩
  rw [← aux_eq_lem_8190, ← hP] at e
  exact ⟨_, by rw [P.injective e, s.aux_eq_lem_8871 even_two, smul_smul, smul_smul, inv_mul_cancel_right₀ p']⟩

theorem compact_eq_lem_2 (s : aux_sym_4990 Ω) : ∃ K, IsCompact K ∧ ∀ z, ∃ x ∈ K, ∃ l, z = x + aux_sym_5201 Ω (aux_sym_5846 l) := by
  obtain ⟨P, hP⟩ := s.aux_lem_29120
  refine ⟨P '' Metric.closedBall 0 1, (isCompact_closedBall _ _).image P.continuous, fun z => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  have k : ∀ x : ℝ, ‖Int.fract x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (Int.fract_nonneg x)]; exact (Int.fract_lt_one x).le
  refine ⟨_, ⟨(fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ?_, rfl⟩,
    (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), ?_⟩
  · rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _,
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _⟩
  · rw [← hP, ← map_add]
    congr 1
    ext i <;> simp [aux_sym_5846]

theorem mvpoly_eval_of_complex_lem_7 (s : aux_sym_4990 Ω) {d : ℕ} {Q : MvPolynomial (aux_sym_6119 ν 2) ℂ} (h : Q.IsHomogeneous d) :
    aux_sym_8435 Ω (2 * (2 * d) : ℕ) (fun a => MvPolynomial.eval (aux_sym_317 2 Ω a) Q) ∧ ∀ l,
      aux_sym_79 (2 * (2 * d) : ℕ) (aux_sym_5846 l) (fun a => MvPolynomial.eval (aux_sym_317 2 Ω a) Q) =
        fun a => MvPolynomial.eval (aux_sym_317 2 Ω a) Q := by
  have p : ∀ t : ℂ, ex t ^ d = ex (d * t) := fun t => by rw [ex, ex, ← exp_nat_mul, mul_left_comm]
  refine ⟨⟨fun z => MvPolynomial.eval (aux_sym_7047 2 Ω z) Q, fun z => ?_, fun a => ?_⟩,
    fun l => funext fun a => ?_⟩
  · exact (AnalyticAt.aeval_mvPolynomial (fun i => analyticAt_pi_iff.1 (complex_lem_372 s z trivial) i)
      Q).differentiableAt
  · beta_reduce
    rw [s.aux_eq_lem_3278, aux_sym_4990.eval_lem h, p]
    congr 2
    push_cast
    ring
  · rw [aux_sym_79, s.aux_eq_lem_8871 even_two, aux_sym_4990.eval_lem h, p, ← mul_assoc, ← aux_lem_32162, aux_eq_lem_2536 a]
    convert one_mul _
    rw [← aux_eq_lem_5043]
    congr 1
    push_cast
    ring

end aux_sym_4191.H
