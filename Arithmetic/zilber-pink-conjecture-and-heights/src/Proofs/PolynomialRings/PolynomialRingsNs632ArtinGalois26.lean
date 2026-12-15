import Proofs.WittSubspace.KMvpolyPoly42

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs1568.H.PolynomialRingsNs632
open MvPolynomial W W.PolynomialRingsNs1122 A K

def artinGaloisDef_26 {e : ℕ} (s : Fin (e + 1) → ℂ) (a G : ℂ) (m : ℕ) (o : Option (Option (Fin e))) : ℂ :=
  o.elim (G / s 0 ^ m) (·.elim (a / s 0) fun j => s j.succ / s 0)

theorem polynomial_rings_frequently_of_mvpoly_poly_lem {α : Type} {Y : Set α} {e : ℕ} {s : α → Fin (e + 1) → ℂ} (h : CoreArithmeticNs146 Y s) (F : MvPolynomial (Fin e) ℂ)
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

theorem witt_subspace_mem_of_mvpoly_poly_lem_92 {α : Type} {Y : Set α} {e r n : ℕ} {u : α → Option (Fin r) → ℂ} {A : Fin (e + 1) → Fin r → ℂ} {s : α → Fin (e + 1) → ℂ}
    (hs : ∀ x j, ∑ k, A j k * u x (some k) = s x j) (fa : ∀ T, ConvexMeasureGenNs T → (∀ j, ConvexMeasureNs736 Y (core_arithmetic_eq_lem_20546 n) u (mvpolyPolyDef_42 some (A j)) ∈ T) → ∀ x, x ∈ T)
    (core_arithmetic_eq_lem_4396 : ∀ t ∈ MatrixLinearNs332 Y (core_arithmetic_eq_lem_20546 n) u, t none ≠ 0 → t ∈ ArtinGaloisNs2926 Y (core_arithmetic_eq_lem_20546 n) u) {d₁ d₂ : ℂ} {i : Fin r} {v : Option (Option (Fin e)) → ℂ}
    (ld : ∀ P, (∀ x ∈ Y, s x 0 ≠ 0 → eval (artinGaloisDef_26 (s x) (d₁ * u x (some i)) (d₂ * u x none) n) P = 0) → eval v P = 0) (v0 : v none ≠ 0) :
    ∃ x ∈ Y, s x 0 ≠ 0 ∧ v = artinGaloisDef_26 (s x) (d₁ * u x (some i)) (d₂ * u x none) n := by
  have lc : ∀ (l : ℂ) x j, eval (fun o => l ^ core_arithmetic_eq_lem_20546 n o * u x o) (mvpolyPolyDef_42 some (A j)) = l * s x j := fun l x j => by
    rw [sum_exists_lem_62, ← hs, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [core_arithmetic_eq_lem_20546, Option.elim_some]; ring
  let g : Option (Option (Option (Fin e))) → MvPolynomial (Option (Fin r)) ℂ := fun o =>
    o.elim (mvpolyPolyDef_42 some (A 0)) (·.elim (C d₂ * X none) (·.elim (C d₁ * X (some i)) fun j => mvpolyPolyDef_42 some (A j.succ)))
  have ge : ∀ x o, eval (fun o => (s x 0)⁻¹ ^ core_arithmetic_eq_lem_20546 n o * u x o) (g (some o)) = artinGaloisDef_26 (s x) (d₁ * u x (some i)) (d₂ * u x none) n o := by
    rintro x (_ | _ | j)
    · simp only [g, artinGaloisDef_26, core_arithmetic_eq_lem_20546, Option.elim_none, Option.elim_some, map_mul, eval_C, eval_X]; ring
    · simp only [g, artinGaloisDef_26, core_arithmetic_eq_lem_20546, Option.elim_none, Option.elim_some, map_mul, eval_C, eval_X]; ring
    · exact (lc _ x _).trans (inv_mul_eq_div _ _)
  obtain ⟨t, a, b⟩ := up g (fun T k s => fa T k (Fin.cases (s none) fun j => s (some (some (some j))))) (·.elim 1 v) fun F k => by
    have e : ∀ v : Option (Option (Fin e)) → ℂ, eval v (aeval (fun o : Option _ => o.elim 1 X) F) = eval (·.elim 1 v) F :=
      fun v => (sum_exists_of_mvpoly_poly_lem_4 _ _ _).trans (congrArg (eval · F) (_root_.funext fun o => by cases o <;> simp))
    rw [← e]
    refine ld _ fun x a s0 => ?_
    rw [e, ← cont_iff_lem.1 k _ ⟨x, a, (s x 0)⁻¹, rfl⟩, sum_exists_of_mvpoly_poly_lem_4]
    exact congrArg (eval · F) (_root_.funext fun o => o.casesOn ((lc _ x 0).trans (inv_mul_cancel₀ s0)).symm fun o => (ge x o).symm)
  obtain ⟨x, a', l, rfl⟩ := core_arithmetic_eq_lem_4396 t a fun q => v0 ((b (some none)).symm.trans (by simp [g, q]))
  have k : l * s x 0 = 1 := (lc l x 0).symm.trans (b none)
  obtain rfl := eq_inv_of_mul_eq_one_left k
  exact ⟨x, a', right_ne_zero_of_mul_eq_one k, _root_.funext fun o => (b (some o)).symm.trans (ge x o)⟩

theorem abelian_heights_le_lem_14 {a s W δ F K C u t : ℝ} {n w e : ℕ} (a0 : 0 ≤ a) (s0 : 0 < s) (CoreArithmeticNs2152 : 0 < W) (artinGaloisDef_144 : 0 ≤ F) (u0 : 0 ≤ u) (t0 : 0 < t)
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

variable {D : PolynomialRingsNs280} {M w r Δ : ℕ} {z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ}
  {cd : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D) → ℂ} {A : Fin (deriv_eq_zero_lem D + 1) → Fin r → ℂ} {lam d₁ d₂ : ℂ} {i : Fin r}
variable (w z β A lam d₁ d₂ i) in
abbrev coreArithmeticDef_1360 (x : IsPolynomialRingsEqPred490 D.n ℝ) : Option (Option (Fin (deriv_eq_zero_lem D))) → ℂ :=
  artinGaloisDef_26 (coreArithmeticDef_2880 z A x) (d₁ * z x i) (d₂ * (lam * deriv_dvd_lem D β (coreArithmeticDef_2880 z A) x ^ w)) (w * (deriv_eq_zero_lem D + 1) + 1)

theorem polynomial_rings_exists_lem_812 (bs : IsConvexMeasureEqPred2) (deriv_norm_integral_le_lem_2 : MvpolyPolyIdealStruct6) (pr : CoreArithmeticNs3740.IsCompactEventuallyPred) (c : MatrixLinearNs1998 D β cd) (E : CoreArithmeticNs40 D M w z Δ) (artin_galois_mem_lem_526 : IsNcardAbsEqZeroPred z A) {v}
    (ld : ∀ P, (∀ x ∈ D.X, coreArithmeticDef_2880 z A x 0 ≠ 0 → eval (coreArithmeticDef_1360 w z β A lam d₁ d₂ i x) P = 0) → eval v P = 0) (v0 : v none ≠ 0) :
    ∃ x ∈ D.X, coreArithmeticDef_2880 z A x 0 ≠ 0 ∧ v = coreArithmeticDef_1360 w z β A lam d₁ d₂ i x :=
  have S : PolynomialRingsNs2078 M w z (core_arithmetic_eq_lem_20546 (w * (deriv_eq_zero_lem D + 1) + 1)) (fun x o => o.elim (lam * deriv_dvd_lem D β (coreArithmeticDef_2880 z A) x ^ w) (z x)) some :=
    ⟨fun o => o.casesOn (sum_mem_lem_1720 lam (mvpoly_poly_weighted_homog_eq_lem_16 (witt_subspace_prop_lem_530 pr E c.bs A) w)) fun k => (mul_one w).symm ▸ E.polynomial_rings_iff_lem_218 k, fun _ => rfl, fun _ _ => rfl⟩
  witt_subspace_mem_of_mvpoly_poly_lem_92 (s := coreArithmeticDef_2880 z A) (fun _ _ => rfl) (witt_subspace_mem_lem_432 E E.pos.2.1 S artin_galois_mem_lem_526) (fun t a b => c.val_iff_lem_392 bs deriv_norm_integral_le_lem_2 E S (isWeightedHomogeneous_X ℂ _ none)
    (by simp only [eval_X]; exact c.sum_eq_lem_982 E A lam) a (by rwa [eval_X])) ld v0

end PureShimura.PolynomialRingsNs1568.H.PolynomialRingsNs632
