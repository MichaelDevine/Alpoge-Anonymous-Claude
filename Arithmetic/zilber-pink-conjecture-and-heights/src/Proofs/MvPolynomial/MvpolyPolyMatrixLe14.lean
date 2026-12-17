import Proofs.Matrix.MatrixDetSubmodule59
set_option autoImplicit false
noncomputable section

namespace aux_sym_6671.aux_sym_6966.Q
open Matrix Complex aux_sym_6671.Z.AuxNs34 Asymptotics
open aux_sym_7836 (AuxNs5604 aux_sym_10647 Eqv AuxNs57 aux_sym_3395)
open W (aux_sym_816 aux_sym_8415 AuxNs188 aux_sym_1830 AuxNs173 AuxStruct121)
open E (AuxStruct297 AuxNs181)
open aux_sym_2639 (aux_sym_3340)
variable {D₀ D : AuxStruct54} {p p' E N M q : ℕ} {g g' : aux_sym_5046 D₀.n ℚ} {α : aux_sym_3340 D₀ D}

theorem aux_sym_8257 (f : Polynomial ℕ) : ∃ e : ℕ, ∀ X : ℝ, 2 ≤ X → Polynomial.aeval X f ≤ X ^ e := by
  induction f using Polynomial.induction_on' with
  | add f g a b =>
    obtain ⟨⟨e, a⟩, e', b⟩ := And.intro a b
    refine ⟨e + e' + 1, fun X h => ?_⟩
    have l := one_le_two.trans h
    rw [map_add, pow_succ]
    linarith [(a X h).trans (pow_le_pow_right₀ l (e.le_add_right e')), (b X h).trans (pow_le_pow_right₀ l (e'.le_add_left e)),
      mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ X ^ (e + e'))]
  | monomial n a => exact ⟨a + n, fun X h => by
      rw [Polynomial.aeval_monomial, pow_add, eq_natCast]
      exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans (aux_sym_1023 h a)) (by positivity)⟩
theorem aux_eq_lem_8987 {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : aux_sym_3583 c ℝ) :
    aux_sym_816 (α * β) y = aux_sym_816 α (aux_sym_816 β y) :=
  (congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem aux_eq_lem_5900 (γ : aux_sym_5527 D.n) (y : aux_sym_3583 D.n ℝ) : aux_sym_816 (aux_sym_3395 γ.1) y = aux_sym_47 γ y := aux_eq_lem_7574 γ y
theorem aux_eq_lem_7136 {n : ℕ} (γ δ : aux_sym_5527 n) : aux_sym_3395 (γ * δ).1 = aux_sym_3395 γ.1 * aux_sym_3395 δ.1 := map_mul (aux_sym_7081 n) _ _
theorem aux_eq_lem_12538 {n : ℕ} (γ : aux_sym_5527 n) : aux_sym_3395 γ⁻¹.1 * aux_sym_3395 γ.1 = 1 := mul_eq_one_comm.1 (aux_eq_lem_11171 γ)
theorem aux_iff_lem_1642 {x : ℚ} (h : 0 < q) : x.den ∣ q ↔ (q : ℚ) * x ∈ (Int.castRingHom ℚ).range := ⟨fun ⟨c, e⟩ => ⟨c * x.num, by
    rw [e, eq_intCast]; push_cast; rw [← Rat.mul_den_eq_num]; ring⟩, fun ⟨z, e⟩ => by
  have : x = Rat.divInt z q := by
    rw [Rat.divInt_eq_div, eq_div_iff (by positivity), mul_comm]; exact e.symm
  exact Int.natCast_dvd_natCast.1 (this ▸ Rat.den_dvd z q)⟩
theorem aux_lem_16920 {Y : ℕ} (h : aux_sym_8415 D₀ D α M Y) (M0 : 0 < M) (d : ∀ i j, (α i j).den ∣ M) (i : D₀.AuxNs199 D₀ g) (e : aux_sym_10647 q g) :
    aux_sym_8415 D₀ D (α * g) (M * q) Y ∧ ∀ i j, ((α * g) i j).den ∣ M * q := by
  have p := mul_pos M0 e.1
  have k : ∀ i j, ((α * g) i j).den ∣ M * q := fun i j => (aux_iff_lem_1642 p).2 (by
    rw [mul_apply, Finset.mul_sum, Nat.cast_mul]
    exact sum_mem fun l _ => mul_mul_mul_comm (M : ℚ) _ _ _ ▸ mul_mem ((aux_iff_lem_1642 M0).1 (d i l))
      ((aux_iff_lem_1642 e.1).1 (aux_lem_13046 e.1 (aux_iff_lem_142.1 e).2.2.1 l j)))
  exact ⟨⟨⟨_, p, le_rfl, k⟩, (rank_mul_eq_left_of_isUnit_det g α (det_lem_54 i)).trans h.2.1, fun x => by
    rw [Matrix.mul_assoc, i.2.2.1, ← Matrix.mul_assoc, h.2.2.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y m => aux_eq_lem_8987 α g y ▸ h.2.2.2.1 _ (i.2.2.2 y m), h.2.2.2.2.1, h.2.2.2.2.2.trans (Submodule.span_mono
      fun v ⟨ω, x, a, b⟩ => ⟨ω, g⁻¹ *ᵥ x, a, by
        rw [b, mulVec_mulVec x (α * g), Matrix.mul_nonsing_inv_cancel_right _ _ (det_lem_54 i)]⟩)⟩, k⟩
theorem aux_lem_10156 (h : 0 < E) : (1 : aux_sym_5046 D.n ℚ) ∈ aux_sym_995 D p E N := ⟨aux_lem_20394.2.2, ⟨0, (pow_zero p).trans_le h, aux_iff_lem_142.2 ⟨by simp, by simp,
  nsmul_mem (one_mem _) _, by rw [inv_one]; exact nsmul_mem (one_mem _) _⟩⟩, aux_iff_lem_1045.2 ⟨0, 0, zero_mem _, by simp⟩⟩
theorem aux_sym_5657 (h : g ∈ aux_sym_995 D₀ p E N) (h' : g' ∈ aux_sym_995 D₀ p' E N) : ∃ a b, p ^ a ≤ E ∧ p' ^ b ≤ E ∧ D₀.Hom D₀ (g * g') ∧
    aux_sym_10647 (p ^ a * p' ^ b) (g * g') ∧ Eqv (p * p') N (g * g') 1 := by
  have i := aux_lem_28435 (aux_lem_15139 h) (aux_lem_15139 h')
  obtain ⟨-, ⟨a, l, d⟩, e⟩ := h
  obtain ⟨-, ⟨b, l', d'⟩, e'⟩ := h'
  obtain ⟨p0, -, d1, d2⟩ := aux_iff_lem_142.1 d
  obtain ⟨p1, -, d3, aux_sym_5663⟩ := aux_iff_lem_142.1 d'
  obtain ⟨m, S, s, e⟩ := aux_iff_lem_1045.1 e
  obtain ⟨m', S', s', e'⟩ := aux_iff_lem_1045.1 e'
  refine ⟨a, b, l, l', i.2.2, aux_iff_lem_142.2 ⟨mul_pos p0 p1, (det_lem_54 i).ne_zero, smul_mul_smul_comm (p ^ a) g _ g' ▸ mul_mem d1 d3, by
    rw [Matrix.mul_inv_rev, mul_comm, ← smul_mul_smul_comm]; exact mul_mem aux_sym_5663 d2⟩, aux_iff_lem_1045.2 ⟨m + b + m', _, add_mem
      (nsmul_mem (mul_mem s d3) (p ^ (b + m') * p' ^ (m + m'))) (nsmul_mem s' (p ^ (m + b + m') * p' ^ (m + b))), ?_⟩⟩
  rw [smul_add, smul_comm N, smul_comm N _ S', ← smul_mul_assoc N, ← e, ← e', smul_mul_smul_comm, smul_smul, smul_smul,
    show p ^ (b + m') * p' ^ (m + m') * (p ^ m * p' ^ b) = (p * p') ^ (m + b + m') by ring,
    show p ^ (m + b + m') * p' ^ (m + b) * p' ^ m' = (p * p') ^ (m + b + m') by ring, ← smul_add, sub_mul, one_mul,
    sub_add_sub_cancel]
theorem aux_lt_lem_1317 {C : D.AuxNs171} {v : AuxNs5604 p} {x y} (h : AuxNs57 C v E N x y) : 0 < E :=
  let ⟨_, j, _, l, _⟩ := h 0 0 0 ⟨(aux_sym_10665.P.aux_sym_10006 D).zero_mem, fun _ _ => by simp, fun _ _ _ _ _ _ => by simp⟩ (isBigO_zero _ _)
  (pow_pos v.hp.1.pos j).trans_le l
theorem aux_mem_lem_1651 {n : ℕ} (p : 0 < N) (𝒢 : Submonoid (aux_sym_5046 n (ZMod N))) {u u' u₀ γ : aux_sym_5046 n ℤ} (i : aux_sym_2711 N (u' * u) 1) (e : aux_sym_2711 N (u * γ) u₀)
    (a : u.map (Int.cast : ℤ → ZMod N) ∈ 𝒢) (b : u₀.map (Int.cast : ℤ → ZMod N) ∈ 𝒢) : γ.map (Int.cast : ℤ → ZMod N) ∈ 𝒢 := by
  haveI : NeZero N := ⟨p.ne'⟩
  let f := (Int.castRingHom (ZMod N)).mapMatrix (m := Fin n)
  obtain ⟨m, m0, z⟩ := (isOfFinOrder_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse
    ((map_mul f _ _).symm.trans ((aux_sym_2902.aux_lem_1067.1 i).trans (map_one f)))))).exists_pow_eq_one
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 m0
  have := mul_mem (pow_mem (show f u ∈ 𝒢 from a) m) (show f u₀ ∈ 𝒢 from b)
  rwa [← show f u * f γ = f u₀ from (map_mul f _ _).symm.trans (aux_sym_2902.aux_lem_1067.1 e), ← mul_assoc, ← pow_succ, z, one_mul] at this
theorem aux_lem_29198 {C : D.AuxNs171} {k : AuxStruct297} {y η} (m : y ∈ D.X) (h : C.AuxNs211 k y η) : AuxNs173 η (C.θ 3 y) :=
  ⟨(aux_sym_5404 C).model.ne y m, h.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).2⟩⟩
open MvPolynomial in
theorem mem_of_complex_lem_187 {r : ℕ} {z : aux_sym_3583 D.n ℝ → Fin r → ℂ} {Ξ B s 𝔇} (h : AuxStruct121 D z Ξ B s 𝔇) : (∀ i, AuxNs188 D.X (B + 2 * r) 1 (s · i) z) ∧
    ∀ y ∈ D.X, ∀ η, AuxNs173 η (z y) → AuxNs173 (B + 2 * r + η) (s y) := by
  obtain ⟨⟨A, a, e⟩, ⟨d, d0, -, b⟩, -⟩ := h
  have k : ∀ i, AuxNs188 D.X (B + 2 * r) 1 (s · i) z := fun i => W.AuxNs6544.aux_lem_1528 _ _ (r * Real.exp B) 1 1 _ _ {()} (fun _ => 0)
    (fun _ => -∑ j, C (A i j : ℂ) * X j) (fun _ _ => one_pos) (fun _ _ => ⟨(IsHomogeneous.sum _ _ _ fun _ _ =>
      isHomogeneous_C_mul_X _ _).neg, neg_mem (sum_mem fun j _ => mul_mem (W.AuxNs6544.mem_of_complex_lem_129 (isIntegral_intCast _)) (W.AuxNs6544.aux_lem_24385 j))⟩)
    (fun y _ => by simp [e y, mulVec, dotProduct]) (by positivity) (fun σ x _ _ => by
      simp only [map_neg, norm_neg, map_sum, map_mul, map_intCast, eval₂Hom_X', Nat.sub_zero, pow_one]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (Real.exp B * ‖x‖) fun j _ => ?_).trans_eq (by
        rw [Finset.card_fin, nsmul_eq_mul, mul_assoc]))
      rw [norm_mul, norm_intCast]
      exact mul_le_mul (a i j) (norm_le_pi_norm x j) (norm_nonneg _) (Real.exp_pos _).le) (by
      rw [Finset.card_singleton, Nat.cast_one, one_add_one_eq_two, ← mul_assoc, Real.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (Real.exp_pos _).le)
  refine ⟨k, fun y m η ⟨n, t, t0, q⟩ => ⟨fun o => n (_root_.funext fun i => ?_), t, t0, fun i => by
    simpa only [pow_one, Nat.cast_one, one_mul] using aux_lem_2106 (of_complex_lem_918 (k i) m) q⟩⟩
  have := (of_complex_lem_918 (b i) m).2 (.refl ℂ)
  rw [o, show (RingEquiv.refl ℂ) ∘ (0 : Fin (aux_sym_3558 D.L D.y₀ + 1) → ℂ) = 0 from rfl, norm_zero, pow_one, mul_zero] at this
  exact (mul_eq_zero.1 (norm_le_zero_iff.1 this)).resolve_left d0
theorem log_le_lem_196 {X : ℝ} {A E a n₁ n₂ n : ℕ} (h : 2 ≤ X) (hA : Real.log A ≤ X) (hE : (E : ℝ) ≤ X) (h₁ : n₁ ≤ E ^ a) (h₂ : n₂ ≤ E ^ a)
    (l : n ≤ A + A * (1 * n₁) + A * (n₁ * n₂)) : Real.log (1 + n) ≤ (2 * a + 3 : ℕ) * X := by
  have e := Real.add_one_le_exp X
  have a1 := Real.le_exp_of_log_le hA
  have k : ∀ {m : ℕ}, m ≤ E ^ a → (m : ℝ) ≤ Real.exp X ^ a := fun q => (Nat.cast_le.2 q).trans ((Nat.cast_pow _ _).trans_le
    (pow_le_pow_left₀ E.cast_nonneg (by linarith) a))
  have a2 := k h₁
  have a3 := k h₂
  have aux_sym_6438 := one_le_pow₀ (n := a) (show 1 ≤ Real.exp X by linarith)
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_nat_mul]
  have l' : (n : ℝ) ≤ A * (1 * 1) + A * (1 * n₁) + A * (n₁ * n₂) := by exact_mod_cast l.trans_eq (by ring)
  generalize Real.exp X = T at e a1 a2 a3 aux_sym_6438 ⊢
  have T1 : 1 ≤ T := by linarith
  calc (1 : ℝ) + n ≤ 1 * (1 * 1) + (A * (1 * 1) + A * (1 * n₁) + A * (n₁ * n₂)) := by linarith
    _ ≤ T * (T ^ a * T ^ a) + (T * (T ^ a * T ^ a) + T * (T ^ a * T ^ a) + T * (T ^ a * T ^ a)) := by gcongr
    _ = T ^ (2 * a + 1) * 4 := by ring
    _ ≤ T ^ (2 * a + 1) * T ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = _ := by ring

end aux_sym_6671.aux_sym_6966.Q
