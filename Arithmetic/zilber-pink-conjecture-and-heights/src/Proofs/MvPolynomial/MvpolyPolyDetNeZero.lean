import Proofs.MvPolynomial.MvpolyPolyRingHomLe11
import Proofs.MvPolynomial.MvpolyComplexFinset10

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7188.H.AuxNs1994
open MvPolynomial W V K
open MvpolyPolyNs67 (aux_sym_924)
open aux_sym_9078.F (aux_sym_4014)
variable {D : AuxStruct54} {M w r Δ : ℕ} {z : aux_sym_3583 D.n ℝ → Fin r → ℂ} {y : aux_sym_3583 D.n ℝ} {β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ}
  {cd : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D) → ℂ} {A : Fin (aux_decl_190 D + 1) → Fin r → ℂ} {lam d₁ d₂ : ℂ} {i : Fin r}
theorem ne_zero_of_option_lem (a : ∀ j i, A j i ∈ aux_sym_4014) (h₁ : d₁ ∈ aux_sym_4014) (h₂ : d₂ ∈ aux_sym_4014)
    (h : AuxNs2107 D.X (fun x (o : Option _) => o.elim (lam * aux_decl_357 D β (aux_sym_10768 z A) x ^ w) (z x)) y) (h0 : aux_sym_10768 z A y 0 ≠ 0) :
    AuxNs2107 {x ∈ D.X | aux_sym_10768 z A x 0 ≠ 0} (aux_sym_5163 w z β A lam d₁ d₂ i) y := by
  let l : Fin (aux_decl_190 D + 1) → MvPolynomial (Option (Fin r)) aux_sym_4014 := fun j => ∑ k, C ⟨A j k, a j k⟩ * X (some k)
  have e : ∀ (G : ℂ) x j, aeval (fun o : Option _ => o.elim G (z x)) (l j) = aux_sym_10768 z A x j := fun G x j => by
    simp only [l, map_sum, map_mul, aeval_C, aeval_X]; rfl
  refine h.aux_decl_448 (l 0) (fun o => o.elim (C ⟨d₂, h₂⟩ * X none) (·.elim (C ⟨d₁, h₁⟩ * X (some i)) (l ·.succ)))
    (·.elim (w * (aux_decl_190 D + 1) + 1) fun _ => 1) (by rwa [e]) ⟨h.1, h0⟩ fun x m => ⟨m.1, by rw [e]; exact m.2, ?_⟩
  rintro (_ | _ | j) <;> simp only [Option.elim_none, Option.elim_some, e, map_mul, aeval_C, aeval_X, pow_one] <;> rfl

theorem aux_sym_5581 {τ : Type} [Fintype τ] {x : τ → ℂ} {a : ℂ} {B : ℝ} {Q : ℕ} (h : aux_sym_9090 B Q a x) :
    ∃ R : Polynomial (MvPolynomial τ aux_sym_4014), R ≠ 0 ∧ R.eval₂ (eval₂Hom aux_sym_4014.subtype x) a = 0 := by
  obtain ⟨P, a, b, -⟩ := h
  let ι : aux_sym_924 →+* aux_sym_4014 := aux_sym_924.subtype.codRestrict aux_sym_4014 complex_mem_lem_37
  refine ⟨_, (a.map (map ι)).ne_zero, ?_⟩
  rw [Polynomial.eval₂_map, ← b]
  exact congrArg (P.eval₂ · _) (ringHom_ext (fun r => by simp [ι]) fun k => by simp)

theorem aux_sym_5950 (bs : auxDef_369) (aux_sym_9054 : mvpolyIdealComplexDef_3) (pr : aux_sym_10278.compactDef_4) (aux_sym_5420 : complexNormDef_34) (c : AuxStruct245 D β cd) (E : AuxNs79 D M w z Δ) (aux_sym_4494 : aux_sym_929 z A)
    {𝒰 : Set (Fin (aux_decl_190 D + 1) → ℂ)} (aux_sym_5928 : IsCoveringMapOn (fun p : D.X × ℂˣ => (p.2 : ℂ) • aux_sym_10768 z A p.1) 𝒰)
    (aux_sym_6643 : ∀ y ∈ D.X, ∀ l : ℂ, l • aux_sym_10768 z A y ∈ 𝒰 → aux_decl_357 D β (aux_sym_10768 z A) y ≠ 0) {q : Fin (aux_decl_190 D) → MvPolynomial (Fin (aux_decl_190 D)) aux_sym_924} {C : ℝ}
    (aux_sym_8248 : ∀ x, (∀ j, aux_sym_3994 x (q j) ≠ 0) → ∃ f, ∃ ψ : (Fin (aux_decl_190 D) → ℂ) → Fin (aux_decl_190 D) → ℂ, aux_decl_474 q x f ∧ ψ 0 = x ∧
      DifferentiableOn ℂ ψ (Metric.ball 0 1) ∧ (∀ v ∈ Metric.ball 0 1, Fin.cons 1 (ψ v) ∈ 𝒰) ∧
        ‖∏ j, f j‖ ≤ C * ‖(fderiv ℂ ψ 0).det‖)
    (h : AuxNs2107 {x ∈ D.X | aux_sym_10768 z A x 0 ≠ 0} (aux_sym_5163 w z β A lam d₁ d₂ i) y) (aux_sym_6713 : aux_sym_5163 w z β A lam d₁ d₂ i y none ≠ 0) {B : ℝ} {Q : ℕ}
    (al : ∀ o, aux_sym_9090 B Q (aux_sym_5163 w z β A lam d₁ d₂ i y o) (aux_sym_10778 (aux_sym_10768 z A y))) :
    ∃ m m' : ℕ, ∀ N₀, ∃ N ≥ N₀, ∃ K ≥ 0, ∀ v ∈ aux_sym_9593 (aux_sym_5163 w z β A lam d₁ d₂ i y), v none ≠ 0 →
      (∀ k, aux_sym_3994 (v ∘ some ∘ some) (q k) ≠ 0) → ∃ f, aux_decl_474 q (v ∘ some ∘ some) f ∧
        ‖v (some none) / v none * (∏ k, f k) ^ w‖ ^ N * ‖∏ k, f k‖ ^ m ≤ K * ‖v none‖ ^ m' := by
  refine ⟨w * (aux_decl_190 D + 1) + 1, aux_decl_190 D + 1, fun N => ⟨N * (aux_decl_190 D + 1), Nat.le_mul_of_pos_right N (Nat.succ_pos _), ?_⟩⟩
  obtain ⟨K, K0, k⟩ := aux_sym_5420 D M w β (aux_sym_10768 z A) (z · i) 𝒰 N E.pos.2.1 E.pos.2.2.1 c.bs (of_complex_lem_505 E A) (E.aux_sym_4243 i) aux_sym_5928 aux_sym_6643
  refine ⟨(‖d₁‖ / ‖d₂ * lam‖) ^ (N * (aux_decl_190 D + 1)) * |C| ^ (w * (N + 1) * (aux_decl_190 D + 1) + 1) * K / ‖d₂ * lam‖ ^ (aux_decl_190 D + 1),
    div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) _)
      (pow_nonneg (abs_nonneg _) _)) K0) (pow_nonneg (norm_nonneg _) _), fun v m v0 q0 => ?_⟩
  have id := c.aux_sym_294 (fun j => (of_complex_lem_505 E A j).1.1) h.1.1 ((pow_ne_zero_iff E.pos.2.2.2.1.ne').1
    (right_ne_zero_of_mul (right_ne_zero_of_mul (div_ne_zero_iff.1 aux_sym_6713).1)))
  obtain ⟨x, a, s0, rfl⟩ := ne_zero_of_eval_lem_7 (lam := lam) (d₁ := d₁) (d₂ := d₂) (i := i) bs aux_sym_9054 pr c E aux_sym_4494 (fun P k => aux_sym_7754.1 (h.aux_decl_142 (some ∘ some)
    (fun F k => aux_lem_7927 id F fun x a b => k x ⟨a, b⟩) (fun o => aux_sym_5581 (al o)) P fun x a => k x a.1 a.2) v m) v0
  obtain ⟨f, ψ, r1, r2, aux_sym_1252, aux_sym_8663, aux_sym_1726⟩ := aux_sym_8248 _ q0
  have b := k x a ψ s0 r2 aux_sym_1252 aux_sym_8663
  replace v0 : d₂ * lam * aux_decl_357 D β (aux_sym_10768 z A) x ^ w ≠ 0 := (mul_assoc d₂ lam _).trans_ne (div_ne_zero_iff.1 v0).1
  rw [norm_mul, norm_pow] at b
  refine ⟨f, r1, ?_⟩
  have := aux_sym_373 (norm_nonneg _) (norm_pos_iff.2 s0) (norm_pos_iff.2 ((pow_ne_zero_iff E.pos.2.2.2.1.ne').1 (right_ne_zero_of_mul v0)))
    (norm_nonneg _) (norm_nonneg d₁) (norm_pos_iff.2 (left_ne_zero_of_mul v0)) (abs_nonneg C)
    (aux_sym_1726.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))) b
  simpa only [aux_sym_5163, aux_sym_165, Option.elim_none, Option.elim_some, norm_mul, norm_div, norm_pow, mul_assoc] using this

end aux_sym_6671.aux_sym_7188.H.AuxNs1994
