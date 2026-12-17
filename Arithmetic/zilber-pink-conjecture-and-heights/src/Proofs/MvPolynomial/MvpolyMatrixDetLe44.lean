import Proofs.MvPolynomial.MvpolyAlgHomComplex13
import Proofs.Matrix.MatrixAlgHomComplexEq2
import Proofs.Matrix.MatrixDetFinrankLe7
import Proofs.General.CardOptionLe
set_option autoImplicit false
noncomputable section
section
namespace aux_sym_2832.aux_sym_10572
open Matrix Complex Filter Topology aux_sym_9078 aux_sym_9078.AuxNs6879 aux_sym_9078.aux_sym_6091
open MvPolynomial (aeval X C)
open Real (posLog)
variable {g M : ℕ}
open AuxNs893.H (aux_sym_6415)
theorem sum_le_lem_109 (h4 : 4 ∣ M) (h : 0 < M) (a b c d : aux_sym_6119 g M) (e : ∀ i, 2 ∣ (aux_sym_2291 a + aux_sym_2291 b + aux_sym_2291 d) i + aux_sym_2291 c i) :
    ∃ (n : (aux_sym_6975 g → Fin 2) → ℕ) (p : (aux_sym_6975 g → Fin 2) → Fin 4 → aux_sym_6119 g M), (∀ η, n η ≤ 8 * M ^ 2) ∧ ∀ τ ∈ aux_sym_5808 g, ∀ z w A B,
      ∑ η, ex (1 / (8 * M ^ 2)) ^ n η * (aux_sym_2003 M τ (p η 0) z / A * (aux_sym_2003 M τ (p η 1) z / A)) *
        (aux_sym_2003 M τ (p η 2) w / B * (aux_sym_2003 M τ (p η 3) w / B)) =
      2 ^ g * (aux_sym_2003 M τ a (z + w) * aux_sym_2003 M τ b (z - w) * aux_sym_9136 M τ c * aux_sym_9136 M τ d) / (A ^ 2 * B ^ 2) := by
  obtain ⟨n, p, H⟩ := aux_sym_5847 h4 h a b c d e
  have aux_sym_2850 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  have z : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
    rw [eq_of_complex_lem_637]; exact (congrArg ex (by push_cast; field_simp)).trans (aux_lem_5761 1)
  exact ⟨fun η => n η % (8 * M ^ 2), p, fun η => (Nat.mod_lt _ (by positivity)).le, by
    simpa only [← pow_eq_pow_mod _ z] using H⟩
theorem mvpoly_lem_97 {σ : Type} {n N : ℕ} (h : n ≤ N) (a b c : σ) : aux_sym_6415 (N + 2) (X a ^ n * (X b * X c) : MvPolynomial σ ℚ) :=
  (((aux_sym_6415.aux_sym_353 a).pow n).mul ((aux_sym_6415.aux_sym_353 b).mul (aux_sym_6415.aux_sym_353 c))).mono (by omega)
theorem aux_lem_23579 {σ H κ : Type} [Fintype H] [DecidableEq κ] {a : ℕ} {w : H → MvPolynomial σ ℚ} (hw : ∀ η, aux_sym_6415 a (w η))
    (i j : H → κ) (y : κ → σ) (c : κ) : aux_sym_6415 (a + 2 + Fintype.card H) (aux_sym_378 w i j (fun e => X (y e)) c) :=
  have t : ∀ (p : Prop) [Decidable p] e, aux_sym_6415 1 (if p then X (y e) else 0 : MvPolynomial σ ℚ) := fun p _ e => by
    split_ifs; exacts [aux_sym_6415.aux_sym_353 _, aux_sym_6415.aux_sym_256]
  aux_sym_6415.aux_sym_39 fun η _ => (hw η).mul ((t _ _).add (t _ _))
theorem mvpoly_option_ne_zero_of_card_lem_2 (h4 : 4 ∣ M) (h : 0 < M) {N : ℕ} (hN : 9 ≤ N) (hg : g ≤ N) (hM : 8 * M ^ 2 ≤ N) (hI : Fintype.card (aux_sym_6119 g M) ≤ N)
    (hH : Fintype.card (aux_sym_6975 g → Fin 2) ≤ N) (Z : Set (aux_sym_6119 g M)) (c₀ c₁ : aux_sym_6119 g M) :
    ∃ 𝒟 : aux_sym_6119 g M → aux_sym_6119 g M → MvPolynomial (Option (Fin 4 × aux_sym_6119 g M)) ℚ, (∀ a b, aux_sym_6415 (4 * N) (𝒟 a b)) ∧ ∀ τ ∈ aux_sym_5808 g, {c | aux_sym_9136 M τ c = 0} = Z → c₀ ∉ Z →
      ∀ z v y, aux_sym_2003 M τ c₁ z ≠ 0 → ∀ c, aux_sym_10281 M τ c₁ z v c =
        ∑ b, aeval (aux_sym_9885 M τ c₀ y fun e => aux_sym_2003 M τ e z / aux_sym_2003 M τ c₁ z) (𝒟 c b) * aux_sym_10281 M τ c₀ 0 v b := by
  by_cases! aux_sym_5944 : ∀ τ ∈ aux_sym_5808 g, {c | aux_sym_9136 M τ c = 0} ≠ Z
  · exact ⟨0, fun _ _ => aux_sym_6415.aux_sym_256, fun τ a b => (aux_sym_5944 τ a b).elim⟩
  obtain ⟨τ₀, h₀, rfl⟩ := aux_sym_5944
  choose q aux_sym_1323 aux_sym_1492 using fun c => aux_sym_205 h4 h h₀ (aux_sym_2291 c + aux_sym_2291 c₁ + aux_sym_2291 c₀)
  choose n p aux_sym_8874 H using fun c => sum_le_lem_109 h4 h c c₁ (q c) c₀ (aux_sym_1492 c)
  obtain ⟨n', p', h_step_55509, H'⟩ := sum_le_lem_109 h4 h c₁ c₁ c₀ c₀ (aux_sym_187 _ _)
  let L : _ → _ → aux_sym_6119 g M → MvPolynomial (Option (Fin 4 × aux_sym_6119 g M)) ℚ := fun (n : (aux_sym_6975 g → Fin 2) → ℕ) (p : _ → Fin 4 → aux_sym_6119 g M) =>
    aux_sym_378 (fun η => X none ^ n η * (X (some (3, p η 0)) * X (some (3, p η 1)))) (p · 2) (p · 3) fun e => X (some (0, e))
  refine ⟨fun c b => C (2 ^ g)⁻¹ * (X (some (1, q c)) * L (n c) (p c) b - X (some (3, c)) * L n' p' b),
    fun c b => ((aux_sym_6415.aux_sym_8482 g).mul (((aux_sym_6415.aux_sym_353 _).mul (aux_lem_23579 (fun η => mvpoly_lem_97 ((aux_sym_8874 c η).trans hM) _ _ _) _ _ _ b)).aux_sym_60
      ((aux_sym_6415.aux_sym_353 _).mul (aux_lem_23579 (fun η => mvpoly_lem_97 ((h_step_55509 η).trans hM) _ _ _) _ _ _ b)))).mono (by omega),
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
theorem mvpoly_complex_ne_zero_of_card_lem_2 (h4 : 4 ∣ M) (h : 0 < M) {N : ℕ} (hN : 9 ≤ N) (hg : g ≤ N) (hM : 8 * M ^ 2 ≤ N) (hI : Fintype.card (aux_sym_6119 g M) ≤ N)
    (hH : Fintype.card (aux_sym_6975 g → Fin 2) ≤ N) (Z : Set (aux_sym_6119 g M)) (c₀ c₁ : aux_sym_6119 g M) :
    ∃ W : MvPolynomial (Option (Fin 4 × aux_sym_6119 g M)) ℚ, aux_sym_6415 (80 * N) W ∧ ∀ τ ∈ aux_sym_5808 g, {c | aux_sym_9136 M τ c = 0} = Z → c₀ ∉ Z → ∀ z v, aux_sym_2003 M τ c₁ z ≠ 0 →
      deriv (logDeriv fun s : ℂ => aux_sym_2003 M τ c₁ (z + s • v)) 0 - deriv (logDeriv fun s : ℂ => aux_sym_2003 M τ c₀ (0 + s • v)) 0 =
        aeval (aux_sym_9885 M τ c₀ (aux_sym_10281 M τ c₀ 0 v) fun e => aux_sym_2003 M τ e z / aux_sym_2003 M τ c₁ z) W := by
  obtain ⟨𝒟, aux_sym_879, hD⟩ := mvpoly_option_ne_zero_of_card_lem_2 h4 h hN hg hM hI hH Z c₀ c₀
  obtain ⟨n, p, aux_sym_8874, H⟩ := sum_le_lem_109 h4 h c₁ c₁ c₀ c₀ (aux_sym_187 _ _)
  let D : Option (Fin 4 × aux_sym_6119 g M) → MvPolynomial (Option (Fin 4 × aux_sym_6119 g M)) ℚ := fun o =>
    o.elim 0 fun i => ![0, 0, 0, ∑ b, 𝒟 i.2 b * X (some (2, b))] i.1
  let δ := MvPolynomial.mkDerivation ℚ D
  let F : _ → MvPolynomial (Option (Fin 4 × aux_sym_6119 g M)) ℚ := fun η => X (some (3, p η 2)) * X (some (3, p η 3))
  let ρ : Option (Fin 4 × aux_sym_6119 g M) → Option (Fin 4 × aux_sym_6119 g M) := Option.map (Prod.map ![0, 1, 2, 0] id)
  let S : (_ → _) → MvPolynomial (Option (Fin 4 × aux_sym_6119 g M)) ℚ := fun G =>
    ∑ η, X none ^ n η * (X (some (3, p η 0)) * X (some (3, p η 1))) * MvPolynomial.rename ρ (G η)
  have c1 : Fintype.card (Option (Fin 4 × aux_sym_6119 g M)) ≤ 5 * N := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; omega
  have s1 : ∀ o, aux_sym_6415 (6 * N) (D o) := by
    rintro (_ | ⟨i, c⟩)
    · exact aux_sym_6415.aux_sym_256
    fin_cases i
    iterate 3 exact aux_sym_6415.aux_sym_256
    exact (aux_sym_6415.aux_sym_39 fun b _ => (aux_sym_879 c b).mul (aux_sym_6415.aux_sym_353 _)).mono (by rw [Finset.card_univ]; omega)
  have s2 : ∀ η, aux_sym_6415 (12 * N) (δ (F η)) := fun η => (((aux_sym_6415.aux_sym_353 _).mul (aux_sym_6415.aux_sym_353 _)).aux_sym_1508 s1).mono (by omega)
  have aux_sym_7098 : ∀ G, (∀ η, aux_sym_6415 (35 * N) (G η)) → aux_sym_6415 (38 * N) (S G) := fun G x =>
    (aux_sym_6415.aux_sym_39 fun η _ => (mvpoly_lem_97 ((aux_sym_8874 η).trans hM) _ _ _).mul ((x η).aux_sym_9758 ρ)).mono (by rw [Finset.card_univ]; omega)
  have aux_sym_9858 := aux_sym_7098 _ fun η => (s2 η).mono (by omega)
  have aux_sym_4813 : aux_sym_6415 2 (2 : MvPolynomial (Option (Fin 4 × aux_sym_6119 g M)) ℚ) := by simpa using aux_sym_6415.int (n := 2) le_rfl
  have aux_sym_2697 := aux_sym_6415.aux_sym_8482 (σ := Option (Fin 4 × aux_sym_6119 g M)) (g * 2 + 1)
  rw [pow_succ', pow_mul] at aux_sym_2697
  refine ⟨C (2 * (2 ^ g) ^ 2)⁻¹ * (S (fun η => δ (δ (F η))) * 2 ^ g - S (fun η => δ (F η)) * S fun η => δ (F η)),
    (aux_sym_2697.mul ((((aux_sym_7098 _ fun η => ((s2 η).aux_sym_1508 s1).mono (by omega)).mul (aux_sym_4813.pow g)).mono (by omega)).aux_sym_60 (aux_sym_9858.mul aux_sym_9858))).mono
      (by omega),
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
end
section
namespace aux_sym_2832.aux_sym_10572
open Matrix Complex Filter Topology aux_sym_9078 aux_sym_9078.AuxNs6879 aux_sym_9078.aux_sym_6091
open Real (posLog)
variable {g M : ℕ}
theorem aux_lem_25593 (h4 : 4 ∣ M) (h : 0 < M) : ∀ τ ∈ aux_sym_5808 g, ∀ (k : Type) [Field k] (φ : k →+* ℂ) (c₀ c₁ : aux_sym_6119 g M) z
    (u x : aux_sym_6119 g M → k) (v : AbsoluteValue k ℝ) (E : ℝ) (ζ : k), φ ζ = ex (1 / (8 * M ^ 2)) → aux_sym_9136 M τ c₀ ≠ 0 → aux_sym_2003 M τ c₁ z ≠ 0 →
    (∀ c, φ (u c) = aux_sym_177 M c₀ τ c ∧ φ (x c) = aux_sym_2003 M τ c z / aux_sym_2003 M τ c₁ z ∧ v (x c) ≤ 1 ∧ v (u c) ≤ E ∧ v (u c)⁻¹ ≤ E) →
    1 ≤ E → (∀ p q, v (p + q) ≤ E * max (v p) (v q)) → v 2⁻¹ ≤ E → ∃ A : Matrix (aux_sym_6119 g M) (aux_sym_6119 g M) k,
      (∀ b c, v (A b c) ≤ E ^ (g + g + 7 + 2 * Fintype.card (aux_sym_6975 g → Fin 2))) ∧
      ∀ w b, aux_sym_10281 M τ c₀ 0 w b = ∑ c, φ (A b c) * aux_sym_10281 M τ c₁ z w c := by
  intro τ hτ k _ φ c₀ c₁ z u x v E ζ hζ z0 aux_sym_7014 hx h1 hA aux_sym_6691
  choose hu hx aux_sym_3409 bu bi using hx
  replace aux_sym_6691 : aux_sym_8252 v E 1 2⁻¹ := aux_sym_6691.trans (pow_one E).ge
  replace bu : ∀ e, aux_sym_8252 v E 1 (u e) := fun e => (bu e).trans (pow_one E).ge
  replace bi : ∀ e, aux_sym_8252 v E 1 (u e)⁻¹ := fun e => (bi e).trans (pow_one E).ge
  replace aux_sym_3409 : ∀ c, aux_sym_8252 v E 0 (x c) := fun c => (aux_sym_3409 c).trans (pow_zero E).ge
  have aux_sym_2850 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  have aux_sym_490 : ∀ n : ℕ, aux_sym_8252 v E 0 (ζ ^ n) := fun n => by
    rw [aux_sym_8252, map_pow, (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (n := 8 * M ^ 2) (by positivity)).1 (by
      rw [← map_pow, φ.injective (a₁ := ζ ^ _) (a₂ := 1) (by
        rw [map_pow, hζ, eq_of_complex_lem_637, map_one]; exact (congrArg ex (by push_cast; field_simp)).trans (aux_lem_5761 1)), map_one]),
      one_pow, pow_zero]
  choose q aux_sym_1323 aux_sym_1492 using fun a b => aux_sym_205 h4 h hτ (aux_sym_2291 a + aux_sym_2291 b + aux_sym_2291 c₀)
  choose n p H using fun a b => aux_sym_5847 h4 h a b (q a b) c₀ (aux_sym_1492 a b)
  replace H := fun a b t => (Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _).trans
    (H a b τ hτ t z (aux_sym_2003 M τ c₁ t) (aux_sym_2003 M τ c₁ z))
  obtain ⟨y, hy⟩ : ∃ y : aux_sym_6119 g M → k, ∀ a, φ (y a) = 2 ^ g * aux_sym_2003 M τ a (z + z) * aux_sym_9136 M τ c₀ ^ 3 / aux_sym_2003 M τ c₁ z ^ 4 :=
    ⟨fun a => (u (q a c₀))⁻¹ * ∑ η, ζ ^ n a c₀ η * (x (p a c₀ η 2) * x (p a c₀ η 3)) * (x (p a c₀ η 0) * x (p a c₀ η 1)),
      fun a => by
        have := aux_sym_1323 a c₀
        simp only [map_mul, map_inv₀, map_sum, map_pow, hu, hx, hζ, H, sub_self, aux_eq_lem_12928, aux_sym_177]
        field_simp⟩
  obtain ⟨n', p', D⟩ := aux_lem_16822 (.trans ⟨2, rfl⟩ h4) h (a := aux_sym_2291 c₁) (b := aux_sym_2291 c₁) (c := aux_sym_2291 c₁) (d := -aux_sym_2291 c₁) (s := aux_sym_2291 c₁)
    (add_neg_cancel_right _ _)
  replace D := D τ hτ z z z (-z) (-z) (by ring)
  simp only [eq_of_complex_lem_1107, add_neg_cancel, neg_zero, aux_eq_lem_12928, ← neg_add, neg_neg] at D
  replace D : ∑ η, 2⁻¹ ^ (g + g) * ζ ^ n' η * u (p' η 0) * u (p' η 2) * u (p' η 3) * y (p' η 1) = 1 := φ.injective (by
    rw [map_one, ← div_self (mul_ne_zero (pow_ne_zero g two_ne_zero) (mul_ne_zero (mul_ne_zero (mul_ne_zero aux_sym_7014 aux_sym_7014) aux_sym_7014) aux_sym_7014)),
      map_sum, eq_comm, div_eq_iff (by simpa using aux_sym_7014), Finset.sum_mul]
    refine D.trans (Finset.sum_congr rfl fun η _ => ?_)
    simp only [map_mul, map_inv₀, map_pow, map_ofNat, hu, hy, hζ, aux_sym_177, inv_pow, pow_add]
    field_simp)
  have : Nonempty (aux_sym_6119 g M) := ⟨c₀⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => v (y a)
  have aux_sym_3129 : y a ≠ 0 := fun e => by
    simp [fun b => v.nonpos_iff.1 ((ha b).trans (congrArg v e).le |>.trans v.map_zero.le)] at D
  have bi' : aux_sym_8252 v E (1 * (g + g) + 3 + Fintype.card (aux_sym_6975 g → Fin 2)) (y a)⁻¹ := by
    rw [← one_div, ← D, Finset.sum_div]
    simp only [mul_div_assoc]
    exact aux_sym_8252.aux_sym_39 h1 hA (fun η => (((((aux_sym_6691.pow _).mul (aux_sym_490 _)).mul (bu _)).mul (bu _)).mul (bu _)).mul (m := 0)
      ((map_div₀ v _ _).trans_le ((div_le_one_of_le₀ (ha _) (v.nonneg _)).trans (pow_zero E).ge))) _
  let L : aux_sym_6119 g M → aux_sym_6119 g M → k := fun b =>
    aux_sym_378 (fun η => ζ ^ n a b η * (x (p a b η 2) * x (p a b η 3))) (p a b · 0) (p a b · 1) x
  have bL : ∀ b c, aux_sym_8252 v E (1 + Fintype.card (aux_sym_6975 g → Fin 2)) (L b c) := fun b => aux_sym_8252.aux_sym_378 h1 hA (fun η => (aux_sym_490 _).mul ((aux_sym_3409 _).mul (aux_sym_3409 _))) aux_sym_3409 _ _
  refine ⟨of fun b c => (y a)⁻¹ * ((u (q a b))⁻¹ * L b c + -((u (q a c₀))⁻¹ * u b * L c₀ c)), fun b c =>
    aux_sym_8252.mono h1 (bi'.mul (aux_sym_8252.add h1 hA (aux_sym_8252.mono h1 ((bi _).mul (bL b c)) (by omega)) (((bi _).mul (bu b)).mul (bL c₀ c)).aux_sym_191))
      (by omega), fun w b => ?_⟩
  have aux_sym_2634 := (aux_eq_lem_12928 τ c₀).trans_ne z0
  have := aux_sym_243 (κ := aux_sym_177 M c₀ τ (q a b)) (κ' := aux_sym_177 M c₀ τ (q a c₀)) (complex_deriv_lem_207 hτ w aux_sym_2634 b)
    (deriv_sum_of_complex_lem_4 _ (p a b · 0) (p a b · 1) (complex_deriv_lem_207 hτ w aux_sym_7014)) (deriv_sum_of_complex_lem_4 _ (p a c₀ · 0) (p a c₀ · 1) (complex_deriv_lem_207 hτ w aux_sym_7014)) (by
      filter_upwards [aux_lem_19921 hτ w aux_sym_7014, aux_lem_19921 hτ w aux_sym_2634] with s c d
      rw [H a b, H a c₀, add_sub_cancel_left, zero_add, aux_sym_177, aux_sym_177]
      rw [zero_add] at d
      field_simp)
  rw [H a c₀] at this
  simp only [zero_smul, add_zero, sub_self, aux_eq_lem_12928, aux_sym_177] at this
  have aux_sym_2778 := (map_ne_zero φ).2 aux_sym_3129
  have e : 2 ^ g * (aux_sym_2003 M τ a (z + z) * aux_sym_9136 M τ c₀ * aux_sym_9136 M τ (q a c₀) * aux_sym_9136 M τ c₀) / (aux_sym_2003 M τ c₁ z ^ 2 * aux_sym_2003 M τ c₁ z ^ 2) =
      φ (y a) * (aux_sym_9136 M τ (q a c₀) / aux_sym_9136 M τ c₀) := by rw [hy]; field_simp
  rw [e] at this
  simp only [L, of_apply, map_mul, map_add, map_neg, map_inv₀, aux_eq_lem_1133, map_pow, hu, hx, hζ, mul_assoc, add_mul, neg_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib, aux_sym_177]
  rw [← (inv_mul_eq_iff_eq_mul₀ (div_ne_zero (aux_sym_1323 a c₀) z0)).2 this]
  have := aux_sym_1323 a b
  have := aux_sym_1323 a c₀
  field_simp
  ring
end aux_sym_2832.aux_sym_10572
end
section
namespace aux_sym_2832.aux_sym_10074
open Matrix Module Submodule
theorem aux_sym_5818 : AuxNs893.H.auxDef_7142 := by
  intro F _ k₀ ρ a α β _ _ Ω l h_step_54887 aux_sym_3246 hρ aux_sym_8683
  classical
  have h_step_42989 : finrank F (span F (Set.range Ω)) = a := by
    have h := rank_eq_finrank_span_row (Matrix.of Ω)
    rw [h_step_54887] at h
    exact h.symm
  have h_step_42911 : finrank F (span F (Set.range (Sum.elim Ω l))) = ρ := by
    have h := rank_eq_finrank_span_row (Matrix.of (Sum.elim Ω l))
    rw [aux_sym_3246] at h
    exact h.symm
  have h_step_46942 : a ≤ ρ := by
    rw [← h_step_54887]
    exact (Matrix.rank_le_card_width (Matrix.of Ω)).trans_eq (Fintype.card_fin ρ)
  obtain ⟨I₁, hI₁, -, h_step_36652⟩ := finrank_lin_indep_le_lem (Sum.elim Ω l) (Set.range Sum.inl) 0
    (Fin.elim0 : Fin 0 → α ⊕ β) linearIndependent_empty_type a (by
      have h : Set.range (Sum.elim Ω l ∘ (Fin.elim0 : Fin 0 → α ⊕ β)) ∪ Sum.elim Ω l '' Set.range Sum.inl
          = Set.range Ω := by
        rw [Set.range_eq_empty, Set.empty_union, ← Set.range_comp, Sum.elim_comp_inl]
      rw [h, h_step_42989]
      omega)
  have h_step_10496 : span F (Set.range (Sum.elim Ω l ∘ I₁)) = span F (Set.range Ω) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨b, hb⟩ := h_step_36652 j (Nat.zero_le _)
      exact subset_span ⟨b, by simp [← hb]⟩
    · rw [finrank_span_eq_card hI₁, Fintype.card_fin, h_step_42989]
      omega
  obtain ⟨I₂, hI₂, h_step_10454, h_step_15148⟩ := finrank_lin_indep_le_lem (Sum.elim Ω l) (Set.range Sum.inr) (0 + a) I₁ hI₁ (ρ - a) (by
      have hle : span F (Set.range (Sum.elim Ω l)) ≤
          span F (Set.range (Sum.elim Ω l ∘ I₁) ∪ Sum.elim Ω l '' Set.range Sum.inr) := by
        rw [Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        cases x with
        | inl b =>
          have hb : Ω b ∈ span F (Set.range (Sum.elim Ω l ∘ I₁)) := by
            rw [h_step_10496]
            exact subset_span ⟨b, rfl⟩
          exact span_mono Set.subset_union_left hb
        | inr b => exact subset_span (Or.inr ⟨Sum.inr b, ⟨b, rfl⟩, rfl⟩)
      have h := Submodule.finrank_mono hle
      rw [h_step_42911] at h
      omega)
  have hc : ρ = 0 + a + (ρ - a) := by omega
  obtain ⟨I, hI⟩ : ∃ I : Fin ρ → α ⊕ β, ∀ j, I j = I₂ (Fin.cast hc j) := ⟨fun j => I₂ (Fin.cast hc j), fun _ => rfl⟩
  have hcc : ∀ x : Fin (0 + a + (ρ - a)), Fin.cast hc (Fin.cast hc.symm x) = x := fun x => Fin.ext rfl
  have hpat : ∀ j : Fin ρ, ((I j).isLeft = true ↔ (j : ℕ) < a) := by
    intro j
    by_cases hj : (j : ℕ) < a
    · have h : Fin.cast hc j = Fin.castAdd (ρ - a) (⟨j, by omega⟩ : Fin (0 + a)) := Fin.ext rfl
      obtain ⟨b, hb⟩ := h_step_36652 ⟨j, by omega⟩ (Nat.zero_le _)
      rw [hI, h, h_step_10454, ← hb]
      simp [hj]
    · obtain ⟨b, hb⟩ := h_step_15148 (Fin.cast hc j) (by simp; omega)
      rw [hI, ← hb]
      simp [hj]
  obtain ⟨M, h_step_20107⟩ : ∃ M : Matrix (Fin ρ) (Fin ρ) F, M = Matrix.of fun j => Sum.elim Ω l (I j) := ⟨_, rfl⟩
  have aux_sym_10077 : ∀ j, M j = Sum.elim Ω l (I j) := by
    intro j
    rw [h_step_20107]
    rfl
  have aux_sym_6395 : M.det ≠ 0 := by
    have hind : LinearIndependent F (fun j => M j) := by
      have h : (fun j => M j) = (Sum.elim Ω l ∘ I₂) ∘ Fin.cast hc := by
        funext j
        simp [aux_sym_10077, hI]
      rw [h]
      exact hI₂.comp _ (fun x y hxy => by simpa using hxy)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit).mp hind)).ne_zero
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr aux_sym_6395
  rcases Nat.lt_or_ge a ρ with hlt | aux_sym_1561
  · left
    let a₀ : Fin ρ := ⟨a, hlt⟩
    have h_step_388 : M *ᵥ (M⁻¹ *ᵥ Pi.single a₀ 1) = Pi.single a₀ 1 := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    refine ⟨M⁻¹ *ᵥ Pi.single a₀ 1, ?_, ?_, ?_⟩
    · intro h0
      rw [h0, mulVec_zero] at h_step_388
      have h := congrFun h_step_388 a₀
      simp at h
    · intro b
      have hmem : Ω b ∈ span F (Set.range (Sum.elim Ω l ∘ I₁)) := by
        rw [h_step_10496]
        exact subset_span ⟨b, rfl⟩
      refine Submodule.span_induction (p := fun w _ => w ⬝ᵥ (M⁻¹ *ᵥ Pi.single a₀ 1) = 0) ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨j, rfl⟩
        have hj : (Sum.elim Ω l ∘ I₁) j = M (Fin.cast hc.symm (Fin.castAdd (ρ - a) j)) := by
          rw [aux_sym_10077, hI, hcc, h_step_10454]
          rfl
        rw [hj]
        show (M *ᵥ (M⁻¹ *ᵥ Pi.single a₀ 1)) (Fin.cast hc.symm (Fin.castAdd (ρ - a) j)) = 0
        rw [h_step_388]
        apply Pi.single_eq_of_ne
        intro h
        have h' := congrArg Fin.val h
        simp [a₀] at h'
        have := j.2
        omega
      · simp
      · intro x y _ _ hx hy
        rw [add_dotProduct, hx, hy, add_zero]
      · intro c x _ hx
        rw [smul_dotProduct, hx, smul_zero]
    · intro b
      rw [dotProduct_mulVec, dotProduct_single, mul_one, det_eq_of_matrix_lem_37 M aux_sym_6395]
      have aux_sym_10764 : M.updateRow a₀ (l b) = Matrix.of fun j => Sum.elim Ω l (Function.update I a₀ (Sum.inr b) j) := by
        ext j c
        by_cases h : j = a₀
        · subst h
          simp
        · simp [Matrix.updateRow_apply, Function.update_apply, h, aux_sym_10077]
      rw [aux_sym_10764, h_step_20107]
      apply aux_sym_8683
      intro j
      refine ⟨?_, hpat j⟩
      by_cases h : j = a₀
      · subst h
        simp [a₀]
      · rw [Function.update_of_ne h]
        exact hpat j
  · right
    have hL : ∀ j, ∃ b, I j = Sum.inl b := by
      intro j
      have h := (hpat j).mpr (by omega)
      rcases h_step_14577 : I j with b | b
      · exact ⟨b, rfl⟩
      · rw [h_step_14577] at h
        simp at h
    choose I' hI' using hL
    have hM' : Matrix.of (fun j => Ω (I' j)) = M := by
      ext j c
      rw [aux_sym_10077, hI']
      rfl
    refine ⟨M⁻¹, I', ?_, ?_⟩
    · rw [hM']
      exact mul_nonsing_inv _ hu
    · intro b j
      show (Ω b ᵥ* M⁻¹) j ∈ k₀
      rw [det_eq_of_matrix_lem_37 M aux_sym_6395]
      have aux_sym_10764 : M.updateRow j (Ω b) = Matrix.of fun j' => Sum.elim Ω l (Function.update I j (Sum.inl b) j') := by
        ext j' c
        by_cases h : j' = j
        · subst h
          simp
        · simp [Matrix.updateRow_apply, Function.update_apply, h, aux_sym_10077]
      rw [aux_sym_10764, h_step_20107]
      apply aux_sym_8683
      intro j'
      refine ⟨?_, hpat j'⟩
      have : (j' : ℕ) < a := by have := j'.2; omega
      simp only [this, iff_true]
      by_cases h : j' = j
      · subst h
        simp
      · rw [Function.update_of_ne h]
        exact (hpat j').mpr this
end aux_sym_2832.aux_sym_10074
end
namespace AuxNs893.H
open aux_sym_9078 aux_sym_2832 aux_sym_2832.aux_sym_7288 aux_sym_2832.aux_sym_10572
open aux_sym_3620 (aux_sym_6058 aux_sym_8248 Le)
theorem aux_decl_373 {g M R : ℕ} (hR : aux_sym_6058 R) (hg : g ≤ R) (hM : M ≤ R) : 80 ≤ aux_sym_8248 3 R ∧ g ≤ aux_sym_8248 3 R ∧ 8 * M ^ 2 ≤ aux_sym_8248 3 R ∧
    Fintype.card (aux_sym_6119 g M) ≤ aux_sym_8248 3 R ∧ Fintype.card (aux_sym_6975 g → Fin 2) ≤ aux_sym_8248 3 R ∧ 80 * aux_sym_8248 3 R ≤ aux_sym_8248 5 R :=
  have a : 80 ≤ aux_sym_8248 3 R := le_trans (by norm_num) (hR.aux_sym_8248 3)
  have i : Le 1 R (Fintype.card (aux_sym_6975 g)) := (Le.aux_decl_256 hg).card_lem_99.card_lem_42 (Le.aux_decl_256 hg).card_lem_99
  ⟨a, hg.trans (aux_sym_3620.aux_le_lem_8309 3 R), (Le.mul Le.aux_sym_373 ((Le.aux_decl_256 hM).pow Le.aux_sym_373) : Le 3 R _) hR, i.card_lem_54 (Le.aux_decl_256 hM).card_lem_99 hR,
    i.card_lem_54 (Le.card_lem_99 Le.aux_sym_373) hR, (Nat.mul_le_mul_right _ a).trans ((aux_sym_3620.aux_le_lem_4 (hR.aux_sym_8248 3)).trans (aux_sym_3620.aux_le_lem_2757 (a := 4) (by norm_num) R))⟩
theorem aux_lem_9449 : auxDef_6556 := fun g M R h4 h hR hg hM Z c₀ => by
  obtain ⟨a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩ := aux_decl_373 hR hg hM
  choose D s a using mvpoly_option_ne_zero_of_card_lem_2 h4 h (le_trans (by norm_num) a1) a2 a3 aux_sym_6438 aux_sym_6135 Z c₀
  choose W t b using mvpoly_complex_ne_zero_of_card_lem_2 h4 h (le_trans (by norm_num) a1) a2 a3 aux_sym_6438 aux_sym_6135 Z c₀
  refine ⟨D, W, fun c => ⟨(t c).mono aux_sym_1912, fun x y => (s c x y).mono (by omega)⟩, fun τ p q u => ?_⟩
  unfold aux_sym_2880.aux_sym_7179 aux_decl_452 aux_decl_328
  rw [aux_eq_lem_539]
  exact fun c z v w => ⟨a c τ p q u z v 0 w, b c τ p q u z v w⟩
theorem aux_lem_25593 : complexSumDef_58 := fun g M R h4 h hR hg hM τ hτ k c₀ c₁ z u x v E hζ => by
  obtain ⟨a1, a2, -, -, aux_sym_6135, aux_sym_1912⟩ := aux_decl_373 hR hg hM
  unfold aux_decl_452
  rw [aux_eq_lem_539]
  exact fun p q U h2 y => (aux_sym_10572.aux_lem_25593 h4 h τ hτ k (algebraMap k ℂ) c₀ c₁ z u x v E ⟨_, hζ⟩ rfl p q y U.1 U.2 h2).imp fun A w =>
    ⟨fun b c => (w.1 b c).trans (pow_le_pow_right₀ U.1 (by omega)), w.2⟩
end AuxNs893.H
