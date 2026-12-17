import Mathlib

noncomputable section

open MvPolynomial

namespace aux_sym_7646.AuxNs5845
variable {E : Type} [Field E] [Algebra ℂ E] {p m : ℕ} {A : Subalgebra ℂ E}

theorem aeval_eq_lem_38 (y : Fin m → A) (P : MvPolynomial (Fin m) ℂ) : ((aeval y P : A) : E) = aeval (fun i => (y i : E)) P := comp_aeval_apply y A.val P

theorem aux_lem_245 {y : Fin m → A} (h : A = Algebra.adjoin ℂ (Set.range fun i => (y i : E))) (a : A) : ∃ P : MvPolynomial (Fin m) ℂ, aeval y P = a := by
  have : (a : E) ∈ (aeval (R := ℂ) fun i => (y i : E)).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact h.le a.2
  obtain ⟨P, hP⟩ := this
  exact ⟨P, Subtype.ext ((aeval_eq_lem_38 y P).trans hP)⟩

theorem aux_sym_4111 (A : Subalgebra ℂ E) [IsFractionRing A E] (s : E) : ∃ a b : A, b ≠ 0 ∧ (a : E) = b * s := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A s
  have aux_sym_3389 := nonZeroDivisors.ne_zero hb
  exact ⟨a, b, aux_sym_3389, (mul_div_cancel₀ _ fun h => aux_sym_3389 (Subtype.ext h)).symm⟩

theorem aux_sym_53 [IsFractionRing A E] {y : Fin m → A} (h : A = Algebra.adjoin ℂ (Set.range fun i => (y i : E))) (s : E) :
    ∃ a b : MvPolynomial (Fin m) ℂ, aeval (fun i => (y i : E)) b ≠ 0 ∧ aeval (fun i => (y i : E)) a = aeval (fun i => (y i : E)) b * s := by
  obtain ⟨a, b, aux_sym_3389, e⟩ := aux_sym_4111 A s
  obtain ⟨a, rfl⟩ := aux_lem_245 h a
  obtain ⟨b, rfl⟩ := aux_lem_245 h b
  exact ⟨a, b, fun z => aux_sym_3389 (Subtype.ext ((aeval_eq_lem_38 y b).trans z)), by rwa [aeval_eq_lem_38, aeval_eq_lem_38] at e⟩

theorem transfer (τ : Fin p → A) {t : E} {a b : A} (e : (a : E) = b * t) (φ : A →ₐ[ℂ] ℂ) (hb : φ b ≠ 0) (S : Polynomial (MvPolynomial (Fin p) ℂ)) (x : A)
    (h : S.eval₂ (aeval fun i => (τ i : E) : _ →ₐ[ℂ] E).toRingHom t = x) : S.eval₂ (eval fun i => φ (τ i)) (φ a / φ b) = φ x := by
  obtain ⟨k, w, p, q⟩ : ∃ (k : ℕ) (w : A), (w : E) = b ^ k * S.eval₂ (aeval fun i => (τ i : E) : _ →ₐ[ℂ] E).toRingHom t ∧
      φ w = φ b ^ k * S.eval₂ (eval fun i => φ (τ i)) (φ a / φ b) := by
    clear h
    induction S using Polynomial.induction_on' with
    | add S S' u v =>
      obtain ⟨k, w, p, q⟩ := u
      obtain ⟨k', w', p', q'⟩ := v
      refine ⟨k + k', w * b ^ k' + w' * b ^ k, ?_, ?_⟩
      · push_cast
        rw [p, p', Polynomial.eval₂_add]
        ring
      · simp only [map_add, map_mul, map_pow, q, q', Polynomial.eval₂_add]
        ring
    | monomial n c =>
      refine ⟨n, aeval τ c * a ^ n, ?_, ?_⟩
      · rw [Subalgebra.coe_mul, Subalgebra.coe_pow, aeval_eq_lem_38, e, Polynomial.eval₂_monomial, mul_pow, mul_left_comm]
        rfl
      · rw [map_mul, map_pow, comp_aeval_apply, Polynomial.eval₂_monomial, mul_left_comm, ← mul_pow, mul_div_cancel₀ _ hb]
        rfl
  have : w = b ^ k * x := Subtype.ext (by rw [p, h]; simp)
  rw [this, map_mul, map_pow] at q
  exact (mul_left_cancel₀ (pow_ne_zero k hb) q).symm

theorem aux_sym_216 [IsFractionRing A E] {τ : Fin p → A} {y : Fin m → A} (gen : A = Algebra.adjoin ℂ (Set.range fun i => (y i : E))) {t : E} {Δ : MvPolynomial (Fin p) ℂ}
    {P : Polynomial (MvPolynomial (Fin p) ℂ)} {W : Set ((Fin p → ℂ) × ℂ)} (hW : ∀ q, q ∈ W ↔ P.eval₂ (eval q.1) q.2 = 0 ∧ eval q.1 Δ ≠ 0)
    (h_step_1397 : aeval (fun i => (τ i : E)) Δ ≠ 0) (P0 : P.eval₂ (aeval fun i => (τ i : E) : _ →ₐ[ℂ] E).toRingHom t = 0) {R : Subalgebra ℂ E} (h : A ≤ R)
    (ev : (Fin p → ℂ) × ℂ → R →ₐ[ℂ] ℂ) (aux_sym_398 : ∀ S : Polynomial (MvPolynomial (Fin p) ℂ), ∃ hS : S.eval₂ (aeval fun i => (τ i : E) : _ →ₐ[ℂ] E).toRingHom t ∈ R,
      ∀ q ∈ W, ev q ⟨_, hS⟩ = S.eval₂ (eval q.1) q.2) (S : Fin m → Polynomial (MvPolynomial (Fin p) ℂ))
    (hS : ∀ i, (S i).eval₂ (aeval fun i => (τ i : E) : _ →ₐ[ℂ] E).toRingHom t = aeval (fun i => (τ i : E)) Δ * y i) {g₀ : A} (aux_sym_6713 : g₀ ≠ 0) (gi : (g₀ : E)⁻¹ ∈ R) :
    ∃ e : (Fin p → ℂ) × ℂ → A →ₐ[ℂ] ℂ, (∀ q a, e q a = ev q (Subalgebra.inclusion h a)) ∧
      (∀ q ∈ W, e q g₀ ≠ 0 ∧ (∀ i, e q (τ i) = q.1 i) ∧ ∀ i, e q (y i) * eval q.1 Δ = (S i).eval₂ (eval q.1) q.2) ∧
      (∃ g₁ : A, g₁ ≠ 0 ∧ ∀ φ : A →ₐ[ℂ] ℂ, φ g₁ ≠ 0 → ∃ q ∈ W, e q = φ) ∧ ∀ T : Polynomial (MvPolynomial (Fin p) ℂ), ∃ f g : A, g ≠ 0 ∧
        (∀ q ∈ W, e q f = e q g * T.eval₂ (eval q.1) q.2) ∧ (f = 0 → ∀ q ∈ W, T.eval₂ (eval q.1) q.2 = 0) := by
  obtain ⟨e, he⟩ : ∃ e : (Fin p → ℂ) × ℂ → A →ₐ[ℂ] ℂ, ∀ q a, e q a = ev q (Subalgebra.inclusion h a) := ⟨fun q => (ev q).comp (Subalgebra.inclusion h), fun _ _ => rfl⟩
  have key : ∀ (T : Polynomial (MvPolynomial (Fin p) ℂ)) (x : A), T.eval₂ (aeval fun i => (τ i : E) : _ →ₐ[ℂ] E).toRingHom t = x → ∀ q ∈ W,
      e q x = T.eval₂ (eval q.1) q.2 := fun T x a q hq => by
    obtain ⟨b, c⟩ := aux_sym_398 T
    rw [he, ← c q hq]
    exact congrArg (ev q) (Subtype.ext a.symm)
  have aux_sym_5336 : ∀ q ∈ W, ∀ i, e q (τ i) = q.1 i := fun q hq i => by simpa using key (Polynomial.C (X i)) (τ i) (by simp) q hq
  have hS' : ∀ i, (S i).eval₂ (aeval fun i => (τ i : E) : _ →ₐ[ℂ] E).toRingHom t = (y i * aeval τ Δ : A) := fun i => by
    rw [hS, Subalgebra.coe_mul, aeval_eq_lem_38, mul_comm]
  have dl : ∀ φ : A →ₐ[ℂ] ℂ, φ (aeval τ Δ) = eval (fun i => φ (τ i)) Δ := fun φ => comp_aeval_apply τ φ Δ
  have aux_sym_5555 : ∀ q ∈ W, ∀ i, e q (y i) * eval q.1 Δ = (S i).eval₂ (eval q.1) q.2 := fun q hq i => by
    rw [← key _ _ (hS' i) q hq, map_mul, dl, funext (aux_sym_5336 q hq)]
  refine ⟨e, he, fun q hq => ⟨?_, aux_sym_5336 q hq, aux_sym_5555 q hq⟩, ?_, fun T => ?_⟩
  · have : Subalgebra.inclusion h g₀ * ⟨_, gi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ fun z => aux_sym_6713 (Subtype.ext z))
    rw [he]
    exact left_ne_zero_of_mul_eq_one (by rw [← map_mul, this, map_one])
  · obtain ⟨a, b, aux_sym_3389, aux_sym_1303⟩ := aux_sym_4111 A t
    refine ⟨b * aeval τ Δ, mul_ne_zero aux_sym_3389 fun z => h_step_1397 (by rw [← aeval_eq_lem_38, z]; rfl), fun φ hφ => ?_⟩
    rw [map_mul, mul_ne_zero_iff, dl] at hφ
    have hq := (hW (fun i => φ (τ i), φ a / φ b)).2 ⟨(transfer τ aux_sym_1303 φ hφ.1 P 0 P0).trans (map_zero φ), hφ.2⟩
    refine ⟨_, hq, AlgHom.ext fun x => ?_⟩
    obtain ⟨x, rfl⟩ := aux_lem_245 gen x
    rw [comp_aeval_apply, comp_aeval_apply]
    congr 2
    funext i
    exact mul_right_cancel₀ hφ.2 ((aux_sym_5555 _ hq i).trans ((transfer τ aux_sym_1303 φ hφ.1 _ _ (hS' i)).trans (by rw [map_mul, dl])))
  · obtain ⟨b, c⟩ := aux_sym_398 T
    obtain ⟨f, g, aux_sym_6713, fg⟩ := aux_sym_4111 A (T.eval₂ (aeval fun i => (τ i : E) : _ →ₐ[ℂ] E).toRingHom t)
    refine ⟨f, g, aux_sym_6713, fun q hq => ?_, fun z q hq => ?_⟩
    · rw [he, he, ← c q hq, ← map_mul]
      exact congrArg (ev q) (Subtype.ext fg)
    · rw [z] at fg
      exact (key T 0 ((mul_eq_zero.1 fg.symm).resolve_left fun z => aux_sym_6713 (Subtype.ext z)) q hq).symm.trans (map_zero _)

theorem norm_le_of_complex_lem_86 (ξ : Fin p → ℂ) (j : Fin p) : ‖ξ j‖ ≤ 1 + ∑ i, ‖ξ i‖ ^ 2 := by
  have := Finset.single_le_sum (f := fun i => ‖ξ i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  nlinarith [sq_nonneg (‖ξ j‖ - 1)]

end aux_sym_7646.AuxNs5845
