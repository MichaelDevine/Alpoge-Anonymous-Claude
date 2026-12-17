import Mathlib
import Proofs.Derivation.DerivationMvpolyPoly28
import Proofs.Derivation.DerivationMvpolyMatrixEq29
import Proofs.Topology.ComplexFilterDistLt

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.I.AuxNs1702

open MvPolynomial Filter Topology
open scoped MatrixGroups

noncomputable section

theorem aux_eq_lem_10630 (g : SL(2, ℤ)) :
    (g 0 0 : ℂ) * (g 1 1 : ℂ) - (g 0 1 : ℂ) * (g 1 0 : ℂ) = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

theorem complex_ne_zero_lem_59 (g : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h
  have aux_sym_6739 : ((g 1 0 : ℤ) : ℝ) * z.im = 0 := by
    have h2 := congrArg Complex.im h
    simpa using h2
  have hc : (g 1 0 : ℂ) = 0 := by
    rcases mul_eq_zero.1 aux_sym_6739 with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hz.ne'
  have hd : (g 1 1 : ℂ) = 0 := by
    rw [hc, zero_mul, zero_add] at h
    exact h
  have h3 := aux_eq_lem_10630 g
  rw [hc, hd] at h3
  simp at h3

theorem complex_eval_of_mvpoly_lem_11 {n : ℕ} {S0 : Finset (Fin n)} (Q : MvPolynomial S0 ℂ) :
    Differentiable ℂ (fun z : Fin n → ℂ => eval (fun k : S0 => z k) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have h_step_55675 : (fun z : Fin n → ℂ => eval (fun k : S0 => z k) (p + q)) =
        fun z => eval (fun k : S0 => z k) p + eval (fun k : S0 => z k) q := by
      funext z; simp
    rw [h_step_55675]
    exact hp.add hq
  | mul_X p k hp =>
    have h_step_55675 : (fun z : Fin n → ℂ => eval (fun k : S0 => z k) (p * X k)) =
        fun z => eval (fun k : S0 => z k) p * z k := by
      funext z; simp
    rw [h_step_55675]
    exact hp.mul (differentiable_apply (k : Fin n))

theorem aux_lem_13569 {n : ℕ} {α0 : aux_sym_1422.AuxStruct203 n} {α : ℂ → Fin n → ℂ} (hg : aux_sym_1422.I.aux_sym_8606 α0 α)
    {S0 : Finset (Fin n)} (Q : MvPolynomial S0 ℂ) :
    (∀ u ∈ aux_sym_1422.AuxNs14, eval (fun k : S0 => α u k) Q = 0) ↔ Q ∈ aux_sym_1422.I.mvpolyComplexFinsetDef_8 α0 S0 :=
  hg _ (complex_eval_of_mvpoly_lem_11 Q).differentiableOn

theorem poly_complex_ne_zero_of_mvpoly_lem_3 {σ : Type} (Nf aux_sym_7622 : σ → Polynomial ℂ) (Q : MvPolynomial σ ℂ) :
    ∃ P E : Polynomial ℂ, ∀ s : ℂ, (∀ k, (aux_sym_7622 k).eval s ≠ 0) →
      E.eval s ≠ 0 ∧ eval (fun k => (Nf k).eval s / (aux_sym_7622 k).eval s) Q * E.eval s = P.eval s := by
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a, 1, fun s _ => ⟨by simp, by simp⟩⟩
  | add p q hp hq =>
    obtain ⟨aux_sym_918, aux_sym_10280, h1⟩ := hp
    obtain ⟨aux_sym_3199, E2, h2⟩ := hq
    refine ⟨aux_sym_918 * E2 + aux_sym_3199 * aux_sym_10280, aux_sym_10280 * E2, fun s hs => ?_⟩
    obtain ⟨e1, f1⟩ := h1 s hs
    obtain ⟨e2, f2⟩ := h2 s hs
    refine ⟨by simp [e1, e2], ?_⟩
    simp only [map_add, Polynomial.eval_add, Polynomial.eval_mul, ← f1, ← f2]
    ring
  | mul_X p k hp =>
    obtain ⟨P, E, h⟩ := hp
    refine ⟨P * Nf k, E * aux_sym_7622 k, fun s hs => ?_⟩
    obtain ⟨e, f⟩ := h s hs
    refine ⟨by simp [e, hs k], ?_⟩
    simp only [map_mul, eval_X, Polynomial.eval_mul, ← f]
    field_simp
    rw [mul_div_assoc, div_self (hs k), mul_one]

theorem mvpoly_complex_lem_7 {σ : Type} (w : σ → MvPolynomial σ ℂ) (x : ℂ → σ → ℂ) (v : σ → ℂ)
    (s0 : ℂ) (hx : ∀ k, HasDerivAt (fun s => x s k) (v k) s0)
    (hw : ∀ k, eval (x s0) (w k) = v k) (Q : MvPolynomial σ ℂ) :
    HasDerivAt (fun s => eval (x s) Q) (eval (x s0) (MvPolynomial.mkDerivation ℂ w Q)) s0 := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.derivation_C] using hasDerivAt_const s0 a
  | add p q hp hq =>
    have h_step_55675 : (fun s => eval (x s) (p + q)) = fun s => eval (x s) p + eval (x s) q := by
      funext s; simp
    rw [h_step_55675]
    exact (hp.add hq).congr_deriv (by simp [map_add])
  | mul_X p k hp =>
    have h_step_55675 : (fun s => eval (x s) (p * X k)) = fun s => eval (x s) p * x s k := by
      funext s; simp
    rw [h_step_55675]
    refine (hp.mul (hx k)).congr_deriv ?_
    rw [Derivation.leibniz, MvPolynomial.mkDerivation_X]
    simp only [map_mul, eval_X, smul_eq_mul, map_add, hw k]
    ring

theorem complex_eq_lem_262 {n : ℕ} (P : aux_sym_1422.AuxStruct203 n) (u : ℂ) (k : Fin n) (m : ℕ) :
    P.β (u + m) k = P.β u k + (m : ℂ) * (P.e k : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := aux_sym_1422.AuxStruct203.eq_of_complex_lem_184 P (u + m) k
    push_cast
    rw [← add_assoc, h, ih]
    ring

end

end aux_sym_1422.I.AuxNs1702

namespace aux_sym_1422.I

open MvPolynomial Filter Topology
open scoped MatrixGroups

theorem aux_lem_16478 : aux_sym_1422.I.auxDef_2050 := by
  intro n X γ P h_step_12233 h_step_52168 Q hQ
  have hQa := (AuxNs1702.aux_lem_13569 h_step_52168 Q).2 hQ
  apply (AuxNs1702.aux_lem_13569 h_step_52168 _).1
  intro u hu
  have h_step_54447 : ∀ k : Fin n, 0 < (P.β u k).im := fun k => aux_sym_1422.P.AuxNs1651.mem_of_complex_lem_175 P hu k
  let Nf : X.S0 → Polynomial ℂ := fun k => Polynomial.C ((γ k 0 0 : ℤ) : ℂ) *
    (Polynomial.C (P.β u k) + Polynomial.X * Polynomial.C (P.e k : ℂ)) + Polynomial.C ((γ k 0 1 : ℤ) : ℂ)
  let aux_sym_7622 : X.S0 → Polynomial ℂ := fun k => Polynomial.C ((γ k 1 0 : ℤ) : ℂ) *
    (Polynomial.C (P.β u k) + Polynomial.X * Polynomial.C (P.e k : ℂ)) + Polynomial.C ((γ k 1 1 : ℤ) : ℂ)
  have hN : ∀ k s, (Nf k).eval s = (γ k 0 0 : ℂ) * (P.β u k + s * (P.e k : ℂ)) + (γ k 0 1 : ℂ) := by
    intro k s; simp [Nf]
  have hD : ∀ k s, (aux_sym_7622 k).eval s = (γ k 1 0 : ℂ) * (P.β u k + s * (P.e k : ℂ)) + (γ k 1 1 : ℂ) := by
    intro k s; simp [aux_sym_7622]
  have h_step_31870 : ∀ (m : ℕ) k, (aux_sym_7622 k).eval (m : ℂ) ≠ 0 := by
    intro m k
    rw [hD]
    apply AuxNs1702.complex_ne_zero_lem_59
    simpa using h_step_54447 k
  obtain ⟨aux_sym_8204, E, h_step_36498⟩ := AuxNs1702.poly_complex_ne_zero_of_mvpoly_lem_3 Nf aux_sym_7622 Q
  have h_step_1237 : ∀ m : ℕ, aux_sym_8204.eval (m : ℂ) = 0 := by
    intro m
    have hum : u + m ∈ aux_sym_1422.AuxNs14 := by
      have hu' : 0 < u.im := hu
      show 0 < (u + m).im
      simpa using hu'
    have h0 := hQa (u + m) hum
    obtain ⟨_, h1⟩ := h_step_36498 m (h_step_31870 m)
    rw [← h1]
    have h_step_55675 : (fun k : X.S0 => (Nf k).eval (m : ℂ) / (aux_sym_7622 k).eval (m : ℂ)) =
        fun k : X.S0 => aux_sym_1422.I.complexDef_44 γ P (u + m) k := by
      funext k
      simp only [aux_sym_1422.I.complexDef_44, aux_sym_1422.aux_sym_47, aux_sym_1422.aux_sym_1354, AuxNs1702.complex_eq_lem_262, hN, hD]
    rw [h_step_55675, h0, zero_mul]
  have hP0 : aux_sym_8204 = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m : ℂ)) Nat.cast_injective
    intro m
    exact h_step_1237 m
  have aux_sym_398 : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ k, (aux_sym_7622 k).eval s ≠ 0 := by
    rw [Filter.eventually_all]
    intro k
    exact (Polynomial.continuous (aux_sym_7622 k)).continuousAt.eventually_ne (by simpa using h_step_31870 0 k)
  let x : ℂ → X.S0 → ℂ := fun s k => (Nf k).eval s / (aux_sym_7622 k).eval s
  have aux_sym_706 : (fun s => eval (x s) Q) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    filter_upwards [aux_sym_398] with s hs
    obtain ⟨hE, h1⟩ := h_step_36498 s hs
    rw [hP0, Polynomial.eval_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_right hE
  let v : X.S0 → ℂ := fun k => (P.e k : ℂ) / ((γ k 1 0 : ℂ) * P.β u k + (γ k 1 1 : ℂ)) ^ 2
  have hx : ∀ k, HasDerivAt (fun s => x s k) (v k) 0 := by
    intro k
    have hD0 := h_step_31870 0 k
    have h := (Polynomial.hasDerivAt (Nf k) 0).div (Polynomial.hasDerivAt (aux_sym_7622 k) 0) (by simpa using hD0)
    refine h.congr_deriv ?_
    have aux_sym_6395 := AuxNs1702.aux_eq_lem_10630 (γ k)
    rw [hD] at hD0
    simp only [Nat.cast_zero, zero_mul, add_zero] at hD0
    simp only [v, Nf, aux_sym_7622, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_zero, zero_mul, add_zero, zero_add, one_mul]
    field_simp
    linear_combination (P.e k : ℂ) * aux_sym_6395
  have hw : ∀ k, eval (x 0) (aux_sym_1422.I.complexDef_439 (aux_sym_1422.I.finsetDef_92 γ P X.S0 k) k) = v k := by
    intro k
    have hD0 := h_step_31870 0 k
    have aux_sym_6395 := AuxNs1702.aux_eq_lem_10630 (γ k)
    rw [hD] at hD0
    simp only [Nat.cast_zero, zero_mul, add_zero] at hD0
    simp only [x, v, hN, hD, aux_sym_1422.I.complexDef_439, aux_sym_1422.I.finsetDef_92, aux_sym_1422.I.aux_sym_273, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, eval_add, eval_mul, eval_C, eval_X, eval_pow, zero_mul, add_zero]
    push_cast
    field_simp
    linear_combination (P.e k : ℂ) * ((γ k 0 0 : ℂ) * (γ k 1 1 : ℂ) - (γ k 0 1 : ℂ) * (γ k 1 0 : ℂ) + 1) * aux_sym_6395
  have aux_sym_2511 := AuxNs1702.mvpoly_complex_lem_7 _ x v 0 hx hw Q
  have h_step_44196 : HasDerivAt (fun s => eval (x s) Q) 0 0 :=
    (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq aux_sym_706
  have aux_sym_1515 := aux_sym_2511.unique h_step_44196
  have hx0 : x 0 = fun k : X.S0 => aux_sym_1422.I.complexDef_44 γ P u k := by
    funext k
    simp [x, hN, hD, aux_sym_1422.I.complexDef_44, aux_sym_1422.aux_sym_47, aux_sym_1422.aux_sym_1354]
  rw [hx0] at aux_sym_1515
  exact aux_sym_1515

end aux_sym_1422.I
