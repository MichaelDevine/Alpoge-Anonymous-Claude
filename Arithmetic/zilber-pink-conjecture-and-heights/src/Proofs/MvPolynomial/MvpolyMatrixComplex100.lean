import Proofs.Matrix.MatrixLinearMapComplex21
set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.aux_sym_10572
open Matrix Complex Filter Topology aux_sym_9078 aux_sym_9078.AuxNs6879 aux_sym_9078.aux_sym_6091
open MvPolynomial (aeval X C)
open Real (posLog)
variable {g M : ℕ}

section
variable {R S H κ : Type} [CommRing R] [CommRing S] [Fintype H] [DecidableEq κ]
def aux_sym_378 (w : H → R) (i j : H → κ) (y : κ → R) (b : κ) : R :=
  ∑ η, w η * ((if i η = b then y (j η) else 0) + if j η = b then y (i η) else 0)
theorem aux_eq_lem_1133 {F : Type} [FunLike F R S] [RingHomClass F R S] (f : F) (w : H → R) (i j : H → κ) (y : κ → R) (b : κ) :
    f (aux_sym_378 w i j y b) = aux_sym_378 (fun η => f (w η)) i j (fun e => f (y e)) b := by simp [aux_sym_378, apply_ite f]
theorem deriv_sum_of_complex_lem_4 [Fintype κ] (w : H → ℂ) (i j : H → κ) {Y : ℂ → κ → ℂ} {ω : κ → ℂ} {s : ℂ} (h : ∀ e, HasDerivAt (Y · e) (ω e) s) :
    HasDerivAt (fun t => ∑ η, w η * (Y t (i η) * Y t (j η))) (∑ b, aux_sym_378 w i j (Y s) b * ω b) s := by
  refine (HasDerivAt.fun_sum fun η _ => ((h (i η)).fun_mul (h (j η))).const_mul (w η)).congr_deriv (Eq.symm ?_)
  simp only [aux_sym_378, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp [mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib, mul_comm (ω (i η))]
end
theorem aux_sym_243 {R P Q : ℂ → ℂ} {κ κ' R' P' Q' : ℂ} (hR : HasDerivAt R R' 0) (hP : HasDerivAt P P' 0) (hQ : HasDerivAt Q Q' 0)
    (e : ∀ᶠ s in 𝓝 0, κ' * P s = κ * (R s * Q s)) : κ * (R' * Q 0 + R 0 * Q') = κ' * P' :=
  (((hR.fun_mul hQ).const_mul κ).congr_of_eventuallyEq e).unique (hP.const_mul κ')
theorem mvpoly_lem_128 {σ : Type} (D : σ → MvPolynomial σ ℚ) {x : ℂ → σ → ℂ} {s : ℂ} (h : ∀ j, HasDerivAt (x · j) (aeval (x s) (D j)) s)
    (F : MvPolynomial σ ℚ) : HasDerivAt (fun t => aeval (x t) F) (aeval (x s) (MvPolynomial.mkDerivation ℚ D F)) s := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const s _
  | add p q a b => simpa using a.fun_add b
  | mul_X p j a => simpa [MvPolynomial.mkDerivation_X, add_comm, mul_comm] using a.fun_mul (h j)
theorem aux_sym_5382 {f b Q aux_sym_4884 : ℂ → ℂ} {κ aux_sym_6486 : ℂ} (hf : Differentiable ℂ f) (hb : Differentiable ℂ b) (aux_sym_1305 : f 0 ≠ 0) (aux_sym_3389 : b 0 ≠ 0)
    (h_step_15108 : κ ≠ 0) (e : Q = fun s => κ * (f s * f (-s)) / b s ^ 2) (h1 : ∀ᶠ s in 𝓝 0, HasDerivAt Q (aux_sym_4884 s) s) (h2 : HasDerivAt aux_sym_4884 aux_sym_6486 0) :
    2 * (deriv (logDeriv f) 0 - deriv (logDeriv b) 0) = (aux_sym_6486 * Q 0 - aux_sym_4884 0 * aux_sym_4884 0) / Q 0 ^ 2 := by
  have L : ∀ {f : ℂ → ℂ}, Differentiable ℂ f → f 0 ≠ 0 → HasDerivAt (logDeriv f) (deriv (logDeriv f) 0) 0 := fun h h0 =>
    ((h.analyticAt 0).deriv.differentiableAt.div (h 0) h0).hasDerivAt
  have a := ((L hf aux_sym_1305).fun_sub ((L hf aux_sym_1305).comp_of_eq 0 (hasDerivAt_neg 0) neg_zero.symm)).fun_sub ((L hb aux_sym_3389).const_mul 2)
  refine Eq.trans (by ring) ((a.congr_of_eventuallyEq ?_).unique (h2.fun_div h1.self_of_nhds (by simp [e, aux_sym_1305, aux_sym_3389, h_step_15108])))
  filter_upwards [h1, hf.continuous.continuousAt.eventually_ne aux_sym_1305, hb.continuous.continuousAt.eventually_ne aux_sym_3389,
    (hf.continuous.comp continuous_neg).continuousAt.eventually_ne (show (f ∘ Neg.neg) 0 ≠ 0 by simpa using aux_sym_1305)] with s hs u v w
  subst e
  rw [hs.unique ((((hf s).hasDerivAt.fun_mul ((hf (-s)).hasDerivAt.comp s (hasDerivAt_neg s))).const_mul κ).fun_div
    ((hb s).hasDerivAt.fun_pow 2) (pow_ne_zero 2 v))]
  simp only [logDeriv_apply, Function.comp] at w ⊢
  field_simp
  ring

abbrev aux_sym_2003 (M : ℕ) (τ : aux_sym_3628 g) (c : aux_sym_6119 g M) : (Fin g → ℂ) → ℂ := aux_sym_2576 M τ (aux_sym_2291 c)
def aux_sym_10281 (M : ℕ) (τ : aux_sym_3628 g) (c₁ : aux_sym_6119 g M) (z v : Fin g → ℂ) (c : aux_sym_6119 g M) : ℂ :=
  deriv (fun s : ℂ => aux_sym_2003 M τ c (z + s • v) / aux_sym_2003 M τ c₁ (z + s • v)) 0
def aux_sym_9885 (M : ℕ) (τ : aux_sym_3628 g) (c₀ : aux_sym_6119 g M) (p q : aux_sym_6119 g M → ℂ) : Option (Fin 4 × aux_sym_6119 g M) → ℂ :=
  fun o => o.elim (ex (1 / (8 * M ^ 2))) fun i => ![aux_sym_177 M c₀ τ, fun c => (aux_sym_177 M c₀ τ c)⁻¹, p, q] i.1 i.2
section
variable {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) {c₁ : aux_sym_6119 g M} {z : Fin g → ℂ} (v : Fin g → ℂ)
include h
theorem complex_deriv_lem_172 {s : ℂ} (h0 : aux_sym_2003 M τ c₁ (z + s • v) ≠ 0) (e : aux_sym_6119 g M) :
    HasDerivAt (fun s : ℂ => aux_sym_2003 M τ e (z + s • v) / aux_sym_2003 M τ c₁ (z + s • v)) (aux_sym_10281 M τ c₁ (z + s • v) v e) s := by
  refine ((complex_deriv_lem_167 h _ z v s).fun_div (complex_deriv_lem_167 h _ z v s) h0).hasDerivAt.congr_deriv (Eq.symm ?_)
  simp only [aux_sym_10281, add_assoc, ← add_smul]
  exact (deriv_comp_const_add (fun s : ℂ => aux_sym_2003 M τ e (z + s • v) / aux_sym_2003 M τ c₁ (z + s • v)) s 0).trans (by rw [add_zero]; rfl)
theorem complex_deriv_lem_207 (h0 : aux_sym_2003 M τ c₁ z ≠ 0) (e : aux_sym_6119 g M) :
    HasDerivAt (fun s : ℂ => aux_sym_2003 M τ e (z + s • v) / aux_sym_2003 M τ c₁ (z + s • v)) (aux_sym_10281 M τ c₁ z v e) 0 := by
  simpa only [zero_smul, add_zero] using complex_deriv_lem_172 h v (s := 0) (z := z) (by rwa [zero_smul, add_zero]) e
theorem aux_lem_19921 (h0 : aux_sym_2003 M τ c₁ z ≠ 0) : ∀ᶠ s in 𝓝 (0 : ℂ), aux_sym_2003 M τ c₁ (z + s • v) ≠ 0 :=
  (complex_deriv_lem_167 h _ z v).continuous.continuousAt.eventually_ne (by rwa [zero_smul, add_zero])
end

theorem aux_sym_7227 (h2 : 2 ∣ M) (h : 0 < M) (a b c d : aux_sym_6119 g M) (e : ∀ i, 2 ∣ (aux_sym_2291 a + aux_sym_2291 b + aux_sym_2291 d) i + aux_sym_2291 c i) :
    ∃ (n : (aux_sym_6975 g → Fin 2) → ℕ) (p : (aux_sym_6975 g → Fin 2) → Fin 4 → aux_sym_6119 g M), ∀ τ ∈ aux_sym_5808 g, ∀ z w,
      2 ^ g * (aux_sym_2003 M τ a (z + w) * aux_sym_2003 M τ b (z - w) * aux_sym_9136 M τ c * aux_sym_9136 M τ d) = ∑ η, ex (1 / (8 * M ^ 2)) ^ n η *
        (aux_sym_2003 M τ (p η 0) z * aux_sym_2003 M τ (p η 1) z * aux_sym_2003 M τ (p η 2) w * aux_sym_2003 M τ (p η 3) w) := by
  choose s hs using e
  obtain ⟨n, p, H⟩ := aux_lem_16822 h2 h (a := aux_sym_2291 a) (b := aux_sym_2291 b) (c := aux_sym_2291 c) (d := aux_sym_2291 d) (s := s) (funext fun i => by
    have := hs i; simp only [Pi.add_apply] at this ⊢; omega)
  refine ⟨n, p, fun τ hτ z w => ?_⟩
  have := H τ hτ (z + w) (z - w) 0 0 (-z) (by ring)
  rwa [aux_eq_lem_12928, aux_eq_lem_12928, zero_add, neg_neg, add_neg_cancel_comm, show -(z - w + -z) = w by ring] at this
theorem aux_sym_5847 (h4 : 4 ∣ M) (h : 0 < M) (a b c d : aux_sym_6119 g M) (e : ∀ i, 2 ∣ (aux_sym_2291 a + aux_sym_2291 b + aux_sym_2291 d) i + aux_sym_2291 c i) :
    ∃ (n : (aux_sym_6975 g → Fin 2) → ℕ) (p : (aux_sym_6975 g → Fin 2) → Fin 4 → aux_sym_6119 g M), ∀ τ ∈ aux_sym_5808 g, ∀ z w A B,
      ∑ η, ex (1 / (8 * M ^ 2)) ^ n η * (aux_sym_2003 M τ (p η 0) z / A * (aux_sym_2003 M τ (p η 1) z / A)) *
        (aux_sym_2003 M τ (p η 2) w / B * (aux_sym_2003 M τ (p η 3) w / B)) =
      2 ^ g * (aux_sym_2003 M τ a (z + w) * aux_sym_2003 M τ b (z - w) * aux_sym_9136 M τ c * aux_sym_9136 M τ d) / (A ^ 2 * B ^ 2) :=
  (aux_sym_7227 (.trans ⟨2, rfl⟩ h4) h a b c d e).imp fun n => .imp fun p H τ hτ z w A B => by
    rw [H τ hτ, Finset.sum_div]; exact Finset.sum_congr rfl fun η _ => by ring
theorem aux_sym_187 (a b : aux_sym_6119 g M) (i : aux_sym_6975 g) : 2 ∣ (aux_sym_2291 a + aux_sym_2291 a + aux_sym_2291 b) i + aux_sym_2291 b i := by simp only [Pi.add_apply]; omega

theorem aux_decl_770 (h4 : 4 ∣ M) (h : 0 < M) (Z : Set (aux_sym_6119 g M)) (c₀ c₁ : aux_sym_6119 g M) :
    ∃ 𝒟 : aux_sym_6119 g M → aux_sym_6119 g M → MvPolynomial (Option (Fin 4 × aux_sym_6119 g M)) ℚ, ∀ τ ∈ aux_sym_5808 g, {c | aux_sym_9136 M τ c = 0} = Z → c₀ ∉ Z →
      ∀ z v y, aux_sym_2003 M τ c₁ z ≠ 0 → ∀ c, aux_sym_10281 M τ c₁ z v c =
        ∑ b, aeval (aux_sym_9885 M τ c₀ y fun e => aux_sym_2003 M τ e z / aux_sym_2003 M τ c₁ z) (𝒟 c b) * aux_sym_10281 M τ c₀ 0 v b := by
  by_cases! aux_sym_5944 : ∀ τ ∈ aux_sym_5808 g, {c | aux_sym_9136 M τ c = 0} ≠ Z
  · exact ⟨0, fun τ a b => (aux_sym_5944 τ a b).elim⟩
  obtain ⟨τ₀, h₀, rfl⟩ := aux_sym_5944
  choose q aux_sym_1323 aux_sym_1492 using fun c => aux_sym_205 h4 h h₀ (aux_sym_2291 c + aux_sym_2291 c₁ + aux_sym_2291 c₀)
  choose n p H using fun c => aux_sym_5847 h4 h c c₁ (q c) c₀ (aux_sym_1492 c)
  obtain ⟨n', p', H'⟩ := aux_sym_5847 h4 h c₁ c₁ c₀ c₀ (aux_sym_187 _ _)
  let L : _ → _ → aux_sym_6119 g M → MvPolynomial (Option (Fin 4 × aux_sym_6119 g M)) ℚ := fun (n : (aux_sym_6975 g → Fin 2) → ℕ) (p : _ → Fin 4 → aux_sym_6119 g M) =>
    aux_sym_378 (fun η => X none ^ n η * (X (some (3, p η 0)) * X (some (3, p η 1)))) (p · 2) (p · 3) fun e => X (some (0, e))
  refine ⟨fun c b => C (2 ^ g)⁻¹ * (X (some (1, q c)) * L (n c) (p c) b - X (some (3, c)) * L n' p' b),
    fun τ hτ e z0 z v y aux_sym_7014 c => ?_⟩
  rw [← e] at z0
  replace z0 : aux_sym_9136 M τ c₀ ≠ 0 := z0
  have aux_sym_619 : aux_sym_9136 M τ (q c) ≠ 0 := fun x => aux_sym_1323 c (e.le x)
  have aux_sym_2634 := (aux_eq_lem_12928 τ c₀).trans_ne z0
  have := aux_sym_243 (κ := aux_sym_177 M c₀ τ (q c)) (κ' := 1) (complex_deriv_lem_207 hτ v aux_sym_7014 c) (deriv_sum_of_complex_lem_4 _ (p c · 2) (p c · 3) (complex_deriv_lem_207 hτ v aux_sym_2634))
    (deriv_sum_of_complex_lem_4 _ (p' · 2) (p' · 3) (complex_deriv_lem_207 hτ v aux_sym_2634)) (by
      filter_upwards [aux_lem_19921 hτ v aux_sym_7014, aux_lem_19921 hτ v aux_sym_2634] with s a b
      rw [H c τ hτ z _ (aux_sym_2003 M τ c₁ z), H' τ hτ z _ (aux_sym_2003 M τ c₁ z), zero_add, aux_sym_177]
      rw [zero_add] at b
      field_simp)
  rw [H' τ hτ] at this
  simp only [zero_smul, add_zero, sub_zero, aux_eq_lem_12928] at this
  simp only [L, map_mul, map_sub, aux_eq_lem_1133, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, mul_assoc, sub_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib, map_inv₀, map_ofNat]
  refine Eq.trans ?_ (congrArg (fun t => ((2 : ℂ) ^ g)⁻¹ * ((aux_sym_177 M c₀ τ (q c))⁻¹ * t - _)) (this.trans (one_mul _)))
  rw [inv_mul_cancel_left₀ (show aux_sym_177 M c₀ τ (q c) ≠ 0 from div_ne_zero aux_sym_619 z0)]
  erw [add_sub_cancel_right]
  field_simp

theorem aux_lem_30336 (h4 : 4 ∣ M) (h : 0 < M) (Z : Set (aux_sym_6119 g M)) (c₀ c₁ : aux_sym_6119 g M) :
    ∃ W : MvPolynomial (Option (Fin 4 × aux_sym_6119 g M)) ℚ, ∀ τ ∈ aux_sym_5808 g, {c | aux_sym_9136 M τ c = 0} = Z → c₀ ∉ Z → ∀ z v, aux_sym_2003 M τ c₁ z ≠ 0 →
      deriv (logDeriv fun s : ℂ => aux_sym_2003 M τ c₁ (z + s • v)) 0 - deriv (logDeriv fun s : ℂ => aux_sym_2003 M τ c₀ (0 + s • v)) 0 =
        aeval (aux_sym_9885 M τ c₀ (aux_sym_10281 M τ c₀ 0 v) fun e => aux_sym_2003 M τ e z / aux_sym_2003 M τ c₁ z) W := by
  obtain ⟨𝒟, hD⟩ := aux_decl_770 h4 h Z c₀ c₀
  obtain ⟨n, p, H⟩ := aux_sym_5847 h4 h c₁ c₁ c₀ c₀ (aux_sym_187 _ _)
  let D : Option (Fin 4 × aux_sym_6119 g M) → MvPolynomial (Option (Fin 4 × aux_sym_6119 g M)) ℚ := fun o =>
    o.elim 0 fun i => ![0, 0, 0, ∑ b, 𝒟 i.2 b * X (some (2, b))] i.1
  let δ := MvPolynomial.mkDerivation ℚ D
  let F : _ → MvPolynomial (Option (Fin 4 × aux_sym_6119 g M)) ℚ := fun η => X (some (3, p η 2)) * X (some (3, p η 3))
  let ρ : Option (Fin 4 × aux_sym_6119 g M) → Option (Fin 4 × aux_sym_6119 g M) := Option.map (Prod.map ![0, 1, 2, 0] id)
  let S : (_ → _) → MvPolynomial (Option (Fin 4 × aux_sym_6119 g M)) ℚ := fun G =>
    ∑ η, X none ^ n η * (X (some (3, p η 0)) * X (some (3, p η 1))) * MvPolynomial.rename ρ (G η)
  refine ⟨C (2 * (2 ^ g) ^ 2)⁻¹ * (S (fun η => δ (δ (F η))) * 2 ^ g - S (fun η => δ (F η)) * S fun η => δ (F η)),
    fun τ hτ e z0 z v aux_sym_7014 => ?_⟩
  have aux_sym_619 : aux_sym_9136 M τ c₀ ≠ 0 := fun x => z0 (e.le x)
  have aux_sym_2634 := (aux_eq_lem_12928 τ c₀).trans_ne aux_sym_619
  let ξ : ℂ → _ := fun s => aux_sym_9885 M τ c₀ (aux_sym_10281 M τ c₀ 0 v) fun e => aux_sym_2003 M τ e (0 + s • v) / aux_sym_2003 M τ c₀ (0 + s • v)
  let Q : (_ → MvPolynomial _ ℚ) → ℂ → ℂ := fun G s => ∑ η, ex (1 / (8 * M ^ 2)) ^ n η *
    (aux_sym_2003 M τ (p η 0) z / aux_sym_2003 M τ c₁ z * (aux_sym_2003 M τ (p η 1) z / aux_sym_2003 M τ c₁ z)) * aeval (ξ s) (G η)
  have d : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ G, HasDerivAt (Q G) (Q (fun η => δ (G η)) s) s := (aux_lem_19921 hτ v aux_sym_2634).mono fun s a G =>
    HasDerivAt.fun_sum fun η _ => (mvpoly_lem_128 D (by
      rintro (_ | ⟨i, c⟩)
      · exact (hasDerivAt_const s _).congr_deriv (map_zero _).symm
      fin_cases i
      iterate 3 exact (hasDerivAt_const s _).congr_deriv (map_zero _).symm
      refine (complex_deriv_lem_172 hτ v a c).congr_deriv ((hD τ hτ e z0 _ v (aux_sym_10281 M τ c₀ 0 v) a c).trans (Eq.trans ?_ (map_sum _ _ _).symm))
      exact Finset.sum_congr rfl fun b _ => by rw [map_mul, MvPolynomial.aeval_X]; rfl) _).const_mul _
  have q : Q F = fun s => 2 ^ g * aux_sym_9136 M τ c₀ ^ 2 / aux_sym_2003 M τ c₁ z ^ 2 * (aux_sym_2003 M τ c₁ (z + s • v) * aux_sym_2003 M τ c₁ (z + -s • v)) /
      aux_sym_2003 M τ c₀ (0 + s • v) ^ 2 := funext fun s => by
    simp only [Q, F, map_mul, MvPolynomial.aeval_X]
    refine (H τ hτ z (0 + s • v) _ (aux_sym_2003 M τ c₀ (0 + s • v))).trans ?_
    rw [zero_add, neg_smul, sub_eq_add_neg]; ring
  have := aux_sym_5382 (complex_deriv_lem_167 hτ _ z v) (complex_deriv_lem_167 hτ _ 0 v) (aux_lem_19921 hτ v aux_sym_7014).self_of_nhds (aux_lem_19921 hτ v aux_sym_2634).self_of_nhds
    (by simp [aux_sym_7014, aux_sym_619]) q (d.mono fun s a => a F) (d.self_of_nhds _)
  have q0 : Q F 0 = 2 ^ g := by simp only [q, neg_zero, zero_smul, add_zero, aux_eq_lem_12928]; field_simp
  have r : ∀ G, aeval (aux_sym_9885 M τ c₀ (aux_sym_10281 M τ c₀ 0 v) fun e => aux_sym_2003 M τ e z / aux_sym_2003 M τ c₁ z) (S G) = Q G 0 := fun G => by
    simp only [S, Q, map_sum, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_rename]
    refine Finset.sum_congr rfl fun η _ => congrArg (fun x => _ * aeval x (G η)) (funext ?_)
    simp only [ξ, zero_smul, add_zero, aux_eq_lem_12928]
    rintro (_ | ⟨i, c⟩)
    · rfl
    fin_cases i <;> rfl
  rw [q0] at this
  simp only [map_mul, map_sub, map_pow, r, MvPolynomial.aeval_C, map_inv₀, map_ofNat]
  refine mul_left_cancel₀ two_ne_zero (this.trans ?_)
  field_simp

end aux_sym_2832.aux_sym_10572
