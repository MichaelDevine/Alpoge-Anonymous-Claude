import Proofs.MvPolynomial.MvpolyMatrixLinearMap12

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7188.H.AuxNs1994
open MvPolynomial W W.AuxNs3346 A K

def aux_sym_165 {e : ℕ} (s : Fin (e + 1) → ℂ) (a G : ℂ) (m : ℕ) (o : Option (Option (Fin e))) : ℂ :=
  o.elim (G / s 0 ^ m) (·.elim (a / s 0) fun j => s j.succ / s 0)

theorem aux_lem_7927 {α : Type} {Y : Set α} {e : ℕ} {s : α → Fin (e + 1) → ℂ} (h : AuxNs292 Y s) (F : MvPolynomial (Fin e) ℂ)
    (k : ∀ x ∈ Y, s x 0 ≠ 0 → eval (fun j => s x j.succ / s x 0) F = 0) : F = 0 := by
  obtain ⟨N, R, a, b⟩ : ∃ N, ∃ R : MvPolynomial (Fin (e + 1)) ℂ, R.IsHomogeneous N ∧ ∀ x : Fin (e + 1) → ℂ, x 0 ≠ 0 →
      eval x R = x 0 ^ N * eval (fun j => x j.succ / x 0) F := by
    clear k
    induction F using MvPolynomial.induction_on with
    | C a => exact ⟨0, C a, isHomogeneous_C _ a, by simp⟩
    | add _ _ p q =>
      obtain ⟨N, R, a, b⟩ := p
      obtain ⟨N', R', a', b'⟩ := q
      exact ⟨N + N', _, (a.mul (isHomogeneous_X_pow 0 N')).add ((isHomogeneous_X_pow 0 N).mul a'), fun x u => by
        simp only [map_add, map_mul, map_pow, eval_X, b x u, b' x u]; ring⟩
    | mul_X _ j p =>
      obtain ⟨N, R, a, b⟩ := p
      exact ⟨N + 1, _, a.mul (isHomogeneous_X ℂ j.succ), fun x u => by simp only [map_mul, eval_X, b x u]; field_simp; ring⟩
  have := h _ _ (a.mul (isHomogeneous_X ℂ 0)) fun x m => by
    rw [map_mul, eval_X]
    exact mul_eq_zero.2 ((ne_or_eq _ 0).imp_left fun u => by rw [b _ u, k x m u, mul_zero])
  obtain rfl := (mul_eq_zero.1 this).resolve_right (X_ne_zero _)
  exact MvPolynomial.funext fun p => by simpa using (b (Fin.cons 1 p) one_ne_zero).symm

theorem of_complex_eval_lem_2 {α : Type} {Y : Set α} {e r n : ℕ} {u : α → Option (Fin r) → ℂ} {A : Fin (e + 1) → Fin r → ℂ} {s : α → Fin (e + 1) → ℂ}
    (hs : ∀ x j, ∑ k, A j k * u x (some k) = s x j) (fa : ∀ T, aux_sym_995 T → (∀ j, aux_sym_3475 Y (aux_sym_8840 n) u (aux_decl_292 some (A j)) ∈ T) → ∀ x, x ∈ T)
    (aux_sym_2072 : ∀ t ∈ aux_sym_1100 Y (aux_sym_8840 n) u, t none ≠ 0 → t ∈ aux_sym_10149 Y (aux_sym_8840 n) u) {d₁ d₂ : ℂ} {i : Fin r} {v : Option (Option (Fin e)) → ℂ}
    (ld : ∀ P, (∀ x ∈ Y, s x 0 ≠ 0 → eval (aux_sym_165 (s x) (d₁ * u x (some i)) (d₂ * u x none) n) P = 0) → eval v P = 0) (v0 : v none ≠ 0) :
    ∃ x ∈ Y, s x 0 ≠ 0 ∧ v = aux_sym_165 (s x) (d₁ * u x (some i)) (d₂ * u x none) n := by
  have lc : ∀ (l : ℂ) x j, eval (fun o => l ^ aux_sym_8840 n o * u x o) (aux_decl_292 some (A j)) = l * s x j := fun l x j => by
    rw [eval_eq_lem_35, ← hs, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [aux_sym_8840, Option.elim_some]; ring
  let g : Option (Option (Option (Fin e))) → MvPolynomial (Option (Fin r)) ℂ := fun o =>
    o.elim (aux_decl_292 some (A 0)) (·.elim (C d₂ * X none) (·.elim (C d₁ * X (some i)) fun j => aux_decl_292 some (A j.succ)))
  have ge : ∀ x o, eval (fun o => (s x 0)⁻¹ ^ aux_sym_8840 n o * u x o) (g (some o)) = aux_sym_165 (s x) (d₁ * u x (some i)) (d₂ * u x none) n o := by
    rintro x (_ | _ | j)
    · simp only [g, aux_sym_165, aux_sym_8840, Option.elim_none, Option.elim_some, map_mul, eval_C, eval_X]; ring
    · simp only [g, aux_sym_165, aux_sym_8840, Option.elim_none, Option.elim_some, map_mul, eval_C, eval_X]; ring
    · exact (lc _ x _).trans (inv_mul_eq_div _ _)
  obtain ⟨t, a, b⟩ := up g (fun T k s => fa T k (Fin.cases (s none) fun j => s (some (some (some j))))) (·.elim 1 v) fun F k => by
    have e : ∀ v : Option (Option (Fin e)) → ℂ, eval v (aeval (fun o : Option _ => o.elim 1 X) F) = eval (·.elim 1 v) F :=
      fun v => (aeval_eq_lem_122 _ _ _).trans (congrArg (eval · F) (_root_.funext fun o => by cases o <;> simp))
    rw [← e]
    refine ld _ fun x a s0 => ?_
    rw [e, ← aux_iff_lem_883.1 k _ ⟨x, a, (s x 0)⁻¹, rfl⟩, aeval_eq_lem_122]
    exact congrArg (eval · F) (_root_.funext fun o => o.casesOn ((lc _ x 0).trans (inv_mul_cancel₀ s0)).symm fun o => (ge x o).symm)
  obtain ⟨x, a', l, rfl⟩ := aux_sym_2072 t a fun q => v0 ((b (some none)).symm.trans (by simp [g, q]))
  have k : l * s x 0 = 1 := (lc l x 0).symm.trans (b none)
  obtain rfl := eq_inv_of_mul_eq_one_left k
  exact ⟨x, a', right_ne_zero_of_mul_eq_one k, _root_.funext fun o => (b (some o)).symm.trans (ge x o)⟩

theorem aux_sym_373 {a s W δ F K C u t : ℝ} {n w e : ℕ} (a0 : 0 ≤ a) (s0 : 0 < s) (aux_sym_5737 : 0 < W) (aux_sym_849 : 0 ≤ F) (u0 : 0 ≤ u) (t0 : 0 < t)
    (C0 : 0 ≤ C) (l : F ≤ C * δ) (h : a ^ (n * e) * (s ^ e * δ) ^ (w * (n + 1) * e + 1) ≤ K * W ^ (w * (n + 1) * e)) :
    (u * a / s / (t * W ^ w / s ^ (w * e + 1)) * F ^ w) ^ (n * e) * F ^ (w * e + 1) ≤
      (u / t) ^ (n * e) * C ^ (w * (n + 1) * e + 1) * K / t ^ e * (t * W ^ w / s ^ (w * e + 1)) ^ e :=
  calc _ = (u / t) ^ (n * e) * (a ^ (n * e) * (s ^ e * F) ^ (w * (n + 1) * e + 1)) / (W ^ (w * n * e) * s ^ ((w * e + 1) * e)) := by
        simp only [mul_pow, div_pow, ← pow_mul]; field_simp; ring
    _ ≤ (u / t) ^ (n * e) * (a ^ (n * e) * (s ^ e * (C * δ)) ^ (w * (n + 1) * e + 1)) / (W ^ (w * n * e) * s ^ ((w * e + 1) * e)) := by
        gcongr
    _ = (u / t) ^ (n * e) * (C ^ (w * (n + 1) * e + 1) * (a ^ (n * e) * (s ^ e * δ) ^ (w * (n + 1) * e + 1))) /
          (W ^ (w * n * e) * s ^ ((w * e + 1) * e)) := by rw [mul_left_comm (s ^ e), mul_pow C, mul_left_comm (a ^ _)]
    _ ≤ (u / t) ^ (n * e) * (C ^ (w * (n + 1) * e + 1) * (K * W ^ (w * (n + 1) * e))) /
          (W ^ (w * n * e) * s ^ ((w * e + 1) * e)) := by gcongr
    _ = _ := by simp only [mul_pow, div_pow, ← pow_mul]; field_simp; ring

variable {D : AuxStruct54} {M w r Δ : ℕ} {z : aux_sym_3583 D.n ℝ → Fin r → ℂ} {y : aux_sym_3583 D.n ℝ} {β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ}
  {cd : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D) → ℂ} {A : Fin (aux_decl_190 D + 1) → Fin r → ℂ} {lam d₁ d₂ : ℂ} {i : Fin r}
variable (w z β A lam d₁ d₂ i) in
abbrev aux_sym_5163 (x : aux_sym_3583 D.n ℝ) : Option (Option (Fin (aux_decl_190 D))) → ℂ :=
  aux_sym_165 (aux_sym_10768 z A x) (d₁ * z x i) (d₂ * (lam * aux_decl_357 D β (aux_sym_10768 z A) x ^ w)) (w * (aux_decl_190 D + 1) + 1)

theorem ne_zero_of_eval_lem_7 (bs : auxDef_369) (aux_sym_9054 : mvpolyIdealComplexDef_3) (pr : aux_sym_10278.compactDef_4) (c : AuxStruct245 D β cd) (E : AuxNs79 D M w z Δ) (aux_sym_4494 : aux_sym_929 z A) {v}
    (ld : ∀ P, (∀ x ∈ D.X, aux_sym_10768 z A x 0 ≠ 0 → eval (aux_sym_5163 w z β A lam d₁ d₂ i x) P = 0) → eval v P = 0) (v0 : v none ≠ 0) :
    ∃ x ∈ D.X, aux_sym_10768 z A x 0 ≠ 0 ∧ v = aux_sym_5163 w z β A lam d₁ d₂ i x :=
  have S : aux_sym_9860 M w z (aux_sym_8840 (w * (aux_decl_190 D + 1) + 1)) (fun x o => o.elim (lam * aux_decl_357 D β (aux_sym_10768 z A) x ^ w) (z x)) some :=
    ⟨fun o => o.casesOn (of_complex_lem_757 lam (aux_sym_7250 (of_complex_lem_468 pr E c.bs A) w)) fun k => (mul_one w).symm ▸ E.aux_sym_4243 k, fun _ => rfl, fun _ _ => rfl⟩
  of_complex_eval_lem_2 (s := aux_sym_10768 z A) (fun _ _ => rfl) (mem_of_subalgebra_complex_lem E E.pos.2.1 S aux_sym_4494) (fun t a b => c.aux_sym_8914 bs aux_sym_9054 E S (isWeightedHomogeneous_X ℂ _ none)
    (by simp only [eval_X]; exact c.sum_of_complex_lem_10 E A lam) a (by rwa [eval_X])) ld v0

end aux_sym_6671.aux_sym_7188.H.AuxNs1994
