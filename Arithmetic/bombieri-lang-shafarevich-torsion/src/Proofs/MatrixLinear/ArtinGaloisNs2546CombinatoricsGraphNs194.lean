import Proofs.ConvexMeasure.CoreArithmeticNs3214CoreArithmeticNs1920

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Complex
namespace ProjectiveVarieties.CoreArithmeticNs3214.ArtinGaloisNs2546
variable {F V ι : Type} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (e : F →L[ℂ] V →L[ℂ] V) (deg_prod_eq_lem : V)
def CombinatoricsGraphNs194 : Prop := ∀ W : Submodule ℂ V, deg_prod_eq_lem ∈ W → (∀ ξ, ∀ u ∈ W, e ξ u ∈ W) → W = ⊤
def MatrixLinearNs1358 (D : V →L[ℂ] V) (φ : F → F) : Prop := D deg_prod_eq_lem = 0 ∧ ∀ ξ, D * e ξ - e ξ * D = e (φ ξ)
def MatrixLinearNs2314 (K : V →L[ℂ] V) (l : F → ℂ) : Prop := K deg_prod_eq_lem = 0 ∧ ∀ ξ, e ξ * K + K * e ξ = l ξ • 1
variable {e deg_prod_eq_lem} {D D' K K' Γ : V →L[ℂ] V} {φ φ' : F → F} {l l' : F → ℂ}

theorem cont_eq_zero_lem (c : CombinatoricsGraphNs194 e deg_prod_eq_lem) {Z : V →L[ℂ] V} (h0 : Z deg_prod_eq_lem = 0) (h : ∀ ξ, ∃ Y : V →L[ℂ] V, Z * e ξ = Y * Z) : Z = 0 :=
  ContinuousLinearMap.ext fun u => (c Z.ker h0 fun ξ u m => by
    obtain ⟨Y, a⟩ := h ξ
    exact (DFunLike.congr_fun a u).trans ((congrArg Y m).trans (map_zero Y))).ge Submodule.mem_top
theorem polynomial_rings_eq_of_mvpoly_poly_lem_4 (c : CombinatoricsGraphNs194 e deg_prod_eq_lem) (a : MatrixLinearNs1358 e deg_prod_eq_lem D φ) (b : MatrixLinearNs1358 e deg_prod_eq_lem D' φ') {ψ : F → F} (matrixLinearDef_936 : Γ deg_prod_eq_lem = deg_prod_eq_lem) (g : ∀ ξ, Γ * e ξ = e (ψ ξ) * Γ)
    (h : ∀ ξ, ψ (φ ξ) = φ' (ψ ξ)) : Γ * D = D' * Γ := sub_eq_zero.1 <| cont_eq_zero_lem c (by simp [a.1, b.1, matrixLinearDef_936]) fun ξ => ⟨e (ψ ξ), by
  have := g (φ ξ)
  rw [h] at this
  linear_combination (norm := skip) Γ * a.2 ξ - b.2 (ψ ξ) * Γ + this + g ξ * D - D' * g ξ
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
  abel⟩
theorem MatrixLinearNs1358.ext (c : CombinatoricsGraphNs194 e deg_prod_eq_lem) (a : MatrixLinearNs1358 e deg_prod_eq_lem D φ) (b : MatrixLinearNs1358 e deg_prod_eq_lem D' φ') (h : ∀ ξ, φ ξ = φ' ξ) : D = D' := by
  simpa using polynomial_rings_eq_of_mvpoly_poly_lem_4 (Γ := 1) (ψ := id) c a b rfl (fun _ => rfl) h
theorem MatrixLinearNs1358.congr (a : MatrixLinearNs1358 e deg_prod_eq_lem D φ) (h : ∀ ξ, φ ξ = φ' ξ) : MatrixLinearNs1358 e deg_prod_eq_lem D φ' := funext h ▸ a
theorem MatrixLinearNs1358.add (a : MatrixLinearNs1358 e deg_prod_eq_lem D φ) (b : MatrixLinearNs1358 e deg_prod_eq_lem D' φ') : MatrixLinearNs1358 e deg_prod_eq_lem (D + D') fun ξ => φ ξ + φ' ξ :=
  ⟨by simp [a.1, b.1], fun ξ => by rw [map_add, ← a.2, ← b.2]; noncomm_ring⟩
theorem MatrixLinearNs1358.smul (a : MatrixLinearNs1358 e deg_prod_eq_lem D φ) (c : ℂ) : MatrixLinearNs1358 e deg_prod_eq_lem (c • D) fun ξ => c • φ ξ :=
  ⟨by simp [a.1], fun ξ => by rw [map_smul, ← a.2, smul_sub, smul_mul_assoc, mul_smul_comm]⟩
theorem MatrixLinearNs1358.mvpoly_poly_eq_lem_14 (a : MatrixLinearNs1358 e deg_prod_eq_lem D φ) : MatrixLinearNs1358 e deg_prod_eq_lem (-D) fun ξ => -φ ξ := by simpa using a.smul (-1)
theorem MatrixLinearNs1358.sum_eq_lem_6 (a : MatrixLinearNs1358 e deg_prod_eq_lem D φ) (b : MatrixLinearNs1358 e deg_prod_eq_lem D' φ') : MatrixLinearNs1358 e deg_prod_eq_lem (D * D' - D' * D) fun ξ => φ (φ' ξ) - φ' (φ ξ) :=
  ⟨by simp [a.1, b.1], fun ξ => by rw [map_sub, ← a.2, ← b.2, ← b.2, ← a.2]; noncomm_ring⟩
theorem MatrixLinearNs1358.core_arithmetic_prop_lem_8 [Fintype ι] {D : ι → V →L[ℂ] V} {φ : ι → F → F} (a : ∀ j, MatrixLinearNs1358 e deg_prod_eq_lem (D j) (φ j)) : MatrixLinearNs1358 e deg_prod_eq_lem (∑ j, D j) fun ξ => ∑ j, φ j ξ :=
  ⟨by simp [fun j => (a j).1], fun ξ => by simp only [map_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, fun j => (a j).2 ξ]⟩
theorem MatrixLinearNs2314.mul (complexAnalyticDef_42 : ∀ ξ ζ, e ξ * e ζ + e ζ * e ξ = 0) (a : MatrixLinearNs2314 e deg_prod_eq_lem K l) (ζ : F) : MatrixLinearNs1358 e deg_prod_eq_lem (e ζ * K) fun ξ => l ξ • ζ :=
  ⟨by simp [a.1], fun ξ => by
    rw [map_smul]
    linear_combination (norm := skip) e ζ * a.2 ξ - complexAnalyticDef_42 ξ ζ * K
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
    abel⟩
theorem MatrixLinearNs2314.ext (c : CombinatoricsGraphNs194 e deg_prod_eq_lem) (a : MatrixLinearNs2314 e deg_prod_eq_lem K l) (b : MatrixLinearNs2314 e deg_prod_eq_lem K' l') (h : ∀ ξ, l ξ = l' ξ) : K = K' :=
  sub_eq_zero.1 <| cont_eq_zero_lem c (by simp [a.1, b.1]) fun ξ => ⟨-e ξ, by
    linear_combination (norm := skip) a.2 ξ - b.2 ξ
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
    rw [h]
    abel⟩
theorem MatrixLinearNs2314.polynomial_rings_mem_lem_2 (a : MatrixLinearNs2314 e deg_prod_eq_lem K l) (b : MatrixLinearNs2314 e deg_prod_eq_lem K' l') (s t : ℂ) : MatrixLinearNs2314 e deg_prod_eq_lem (s • (K + t • K')) fun ξ => s * (l ξ + t * l' ξ) :=
  ⟨by simp [a.1, b.1], fun ξ => by
    linear_combination (norm := skip) s • a.2 ξ + (s * t) • b.2 ξ
    simp only [mul_add (e ξ), add_mul _ _ (e ξ), smul_mul_assoc, mul_smul_comm]
    module⟩
theorem MatrixLinearNs2314.core_arithmetic_prop_lem_8 [Fintype ι] {K : ι → V →L[ℂ] V} {l : ι → F → ℂ} (a : ∀ j, MatrixLinearNs2314 e deg_prod_eq_lem (K j) (l j)) (w : ι → ℂ) :
    MatrixLinearNs2314 e deg_prod_eq_lem (∑ j, w j • K j) fun ξ => ∑ j, l j ξ * w j :=
  ⟨by simp [fun j => (a j).1], fun ξ => by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, smul_mul_assoc, mul_smul_comm, ← smul_add, fun j => (a j).2 ξ,
      Finset.sum_smul, smul_smul, mul_comm]⟩
theorem MatrixLinearNs2314.wt (c : CombinatoricsGraphNs194 e deg_prod_eq_lem) (b : MatrixLinearNs2314 e deg_prod_eq_lem K l) (a : MatrixLinearNs1358 e deg_prod_eq_lem D φ) (s : ℂ) (h : ∀ ξ, l (φ ξ) = -s * l ξ) : D * K - K * D = s • K :=
  sub_eq_zero.1 <| cont_eq_zero_lem c (by simp [a.1, b.1]) fun ξ => ⟨-e ξ, by
    have := b.2 (φ ξ)
    rw [h, ← a.2] at this
    linear_combination (norm := skip) D * b.2 ξ - b.2 ξ * D - this - s • b.2 ξ
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
    module⟩
theorem mvpolyPolyDef_12 {X : V →L[ℂ] V} {c : ℂ} (a : D * X - X * D = c • X) (s : ℂ) : (D - s • 1) * X - X * (D - s • 1) = c • X := by
  rw [← a]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
  abel
theorem ac {x x' y y' : V →L[ℂ] V} (a : x * y + y * x = 0) (b : x * y' + y' * x = 0) (c : x' * y + y * x' = 0) (d : x' * y' + y' * x' = 0)
    (r s t u : ℂ) : r • (x + s • x') * t • (y + u • y') + t • (y + u • y') * r • (x + s • x') = 0 := by
  linear_combination (norm := skip) (r * t) • a + (r * t * u) • b + (r * t * s) • c + (r * t * s * u) • d
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
  module
theorem matrix_linear_eq_zero_of_det_lem {x y : V →L[ℂ] V} (a : x * y + y * x = 0) {u : V} (b : y u = 0) : y (x u) = 0 := by simpa [b] using DFunLike.congr_fun a u
theorem self {x : V →L[ℂ] V} (a : x * x + x * x = 0) (u : V) : x (x u) = 0 := by
  simpa [← two_smul ℂ] using DFunLike.congr_fun a u
theorem convexMeasureDef_42 (h0 : D deg_prod_eq_lem = 0) (L : List (V →L[ℂ] V)) (h : ∀ x ∈ L, D * x - x * D = x) : D (L.prod deg_prod_eq_lem) = (L.length : ℂ) • L.prod deg_prod_eq_lem := by
  induction L with
  | nil => simpa using h0
  | cons x L ih =>
    have a := DFunLike.congr_fun (h x List.mem_cons_self) (L.prod deg_prod_eq_lem)
    simp only [_root_.sub_apply, mul_apply_eq_comp, ih fun y m => h y (List.mem_cons_of_mem _ m), map_smul] at a
    simp only [List.prod_cons, mul_apply_eq_comp, List.length_cons, Nat.cast_succ, add_smul, one_smul]
    exact sub_eq_iff_eq_add'.1 a
theorem abs_exists_lem_148 (L : List (V →L[ℂ] V)) (h : ∀ x ∈ L, x * K + K * x = 0) (h0 : K deg_prod_eq_lem = 0 ∨ K ∈ L) : K (L.prod deg_prod_eq_lem) = 0 := by
  induction L with
  | nil => simpa using h0
  | cons x L ih =>
    by_cases a : K = x
    · subst a
      exact self (h K List.mem_cons_self) _
    · exact matrix_linear_eq_zero_of_det_lem (h x List.mem_cons_self) (ih (fun y m => h y (List.mem_cons_of_mem _ m)) (h0.imp_right fun m => (List.mem_cons.1 m).resolve_left a))
theorem matrix_linear_exists_lem_482 (c : CombinatoricsGraphNs194 e deg_prod_eq_lem) (a : MatrixLinearNs1358 e deg_prod_eq_lem D id) {v : V} (h : D v = 0) : ∃ s : ℂ, v = s • deg_prod_eq_lem := by
  obtain ⟨H, hH⟩ : ∃ H : Module.End ℂ V, ∀ u, H u = D u := ⟨D, fun _ => rfl⟩
  have key : ∀ ξ (k : ℕ), H.eigenspace k ≤ (⨆ k : ℕ, H.eigenspace (k + 1 : ℕ)).comap (e ξ : V →ₗ[ℂ] V) := fun ξ k u m => by
    refine Submodule.mem_iSup_of_mem k ?_
    rw [Module.End.mem_eigenspace_iff, hH] at *
    have := DFunLike.congr_fun (a.2 ξ) u
    simp only [_root_.sub_apply, mul_apply_eq_comp, m, map_smul, id] at this
    rw [Nat.cast_succ, add_smul, one_smul]
    exact sub_eq_iff_eq_add'.1 this
  have top := c ((ℂ ∙ deg_prod_eq_lem) ⊔ ⨆ k : ℕ, H.eigenspace (k + 1 : ℕ)) (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) fun ξ u m =>
    Submodule.mem_sup_right (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (key ξ 0 (by simp [hH, a.1]))) (iSup_le fun k => key ξ _) m)
  obtain ⟨_, m, w, m', rfl⟩ := Submodule.mem_sup.1 (top.ge (Submodule.mem_top (x := v)))
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 m
  refine ⟨s, add_eq_left.2 (Submodule.disjoint_def.1 (H.eigenspaces_iSupIndep 0) w (by simpa [hH, a.1] using h) ?_)⟩
  exact (iSup_le fun k => le_iSup₂_of_le (f := fun μ (_ : μ ≠ 0) => H.eigenspace μ) ((k + 1 : ℕ) : ℂ) (Nat.cast_ne_zero.2 k.succ_ne_zero) le_rfl : _ ≤ _) m'
theorem poly_eq_lem_2 {a a' b' : ι → V →L[ℂ] V} (v : ∀ u, (∀ j, a' j u = 0) → (∀ j, b' j u = 0) → ∃ s : ℂ, u = s • deg_prod_eq_lem) (h1 : ∀ j, a j * a' j + a' j * a j = 1)
    (h2 : ∀ j k, j ≠ k → a' j * a k + a k * a' j = 0) (h3 : ∀ j k, a' j * a' k + a' k * a' j = 0) (h4 : ∀ j k, a' j * b' k + b' k * a' j = 0)
    (L : List ι) (n : L.Nodup) : ∀ u, (∀ j ∈ L, a j u = 0) → (∀ j ∉ L, a' j u = 0) → (∀ j, b' j u = 0) → ∃ s : ℂ, u = s • (L.map a).prod deg_prod_eq_lem := by
  induction L with
  | nil => exact fun u _ x y => v u (fun j => x j List.not_mem_nil) y
  | cons j L ih =>
    intro u x y z
    obtain ⟨n1, polynomial_rings_not_lem_24⟩ := List.nodup_cons.1 n
    obtain ⟨s, hs⟩ := ih polynomial_rings_not_lem_24 (a' j u) (fun k m => matrix_linear_eq_zero_of_det_lem (h2 j k fun q => n1 (q ▸ m)) (x k (List.mem_cons_of_mem _ m))) (fun k m => by
      by_cases q : k = j
      · exact q ▸ self (h3 k k) u
      · exact matrix_linear_eq_zero_of_det_lem (h3 j k) (y k fun r => (List.mem_cons.1 r).elim q m)) fun k => matrix_linear_eq_zero_of_det_lem (h4 j k) (z k)
    exact ⟨s, by simpa [x j List.mem_cons_self, hs] using (DFunLike.congr_fun (h1 j) u).symm⟩

def MatrixLinearNs2008 (q : V →L⋆[ℂ] V →L[ℂ] ℂ) (X Y : V →L[ℂ] V) : Prop := ∀ u v, q (X u) v = q u (Y v)
variable {q : V →L⋆[ℂ] V →L[ℂ] ℂ} {X X' Y Y' : V →L[ℂ] V}
theorem MatrixLinearNs2008.mul (a : MatrixLinearNs2008 q X Y) (b : MatrixLinearNs2008 q X' Y') : MatrixLinearNs2008 q (X * X') (Y' * Y) := fun u v => (a _ v).trans (b u _)
theorem MatrixLinearNs2008.core_arithmetic_prop_lem_12 (a : MatrixLinearNs2008 q X Y) (b : MatrixLinearNs2008 q X' Y') : MatrixLinearNs2008 q (X - X') (Y - Y') := fun u v => by simp [a u v, b u v]
theorem MatrixLinearNs2008.core_arithmetic_prop_lem_8 [Fintype ι] {X Y : ι → V →L[ℂ] V} (a : ∀ j, MatrixLinearNs2008 q (X j) (Y j)) : MatrixLinearNs2008 q (∑ j, X j) (∑ j, Y j) := fun u v => by simp [fun j => a j u v]
theorem MatrixLinearNs2008.det_eq_lem_278 (a : MatrixLinearNs2008 q X X) (b : MatrixLinearNs2008 q Y Y) : MatrixLinearNs2008 q ((1 / 2 : ℂ) • (X - I • Y)) ((1 / 2 : ℂ) • (X + I • Y)) ∧
    MatrixLinearNs2008 q ((1 / 2 : ℂ) • (X + I • Y)) ((1 / 2 : ℂ) • (X - I • Y)) := by
  constructor <;> intro u v <;> simp [a u v, b u v, map_ofNat, sub_eq_add_neg]

variable {n : ℕ} (ξ : (Fin n → ℂ) →L[ℝ] ℂ) (w : Fin n → ℂ)
def CombinatoricsGraphNs812 (s : ℂ) : (Fin n → ℂ) →L[ℝ] ℂ := (1 / 2 : ℂ) • (ξ + s • ξ ∘L (I • ContinuousLinearMap.id ℝ _))
theorem matrix_linear_eq_lem_1990 (s : ℂ) : CombinatoricsGraphNs812 ξ s w = 1 / 2 * (ξ w + s * ξ (I • w)) := rfl
theorem matrix_linear_eq_lem_80 : I • I • w = -w := by rw [smul_smul, I_mul_I, neg_one_smul]
theorem matrix_linear_le_lem_2338 (c : ℂ) : ξ (c • w) = c.re * ξ w + c.im * ξ (I • w) := by
  have : c • w = c.re • w + c.im • I • w := funext fun j => by
    simp only [Pi.add_apply, Pi.smul_apply, real_smul, smul_eq_mul]
    linear_combination -(re_add_im c) * w j
  rw [this, map_add, map_smul, map_smul, real_smul, real_smul]
theorem sum_lt_lem_10 : CombinatoricsGraphNs812 ξ (-I) (I • w) = I * CombinatoricsGraphNs812 ξ (-I) w ∧ CombinatoricsGraphNs812 ξ I (I • w) = -I * CombinatoricsGraphNs812 ξ I w := by
  simp only [matrix_linear_eq_lem_1990, matrix_linear_eq_lem_80, map_neg]
  constructor <;> linear_combination 1 / 2 * ξ (I • w) * I_mul_I
theorem matrix_linear_exists_lem_22 : ∑ j, CombinatoricsGraphNs812 ξ (-I) (Pi.single j 1) * w j = CombinatoricsGraphNs812 ξ (-I) w ∧ ∑ j, CombinatoricsGraphNs812 ξ I (Pi.single j 1) * starRingEnd ℂ (w j) = CombinatoricsGraphNs812 ξ I w := by
  constructor <;> conv_rhs => rw [pi_eq_sum_univ' w, map_sum]
  all_goals refine Finset.sum_congr rfl fun j _ => ?_
  · rw [matrix_linear_le_lem_2338, (sum_lt_lem_10 _ _).1]
    linear_combination -(re_add_im (w j)) * CombinatoricsGraphNs812 ξ (-I) (Pi.single j 1)
  · rw [matrix_linear_le_lem_2338, (sum_lt_lem_10 _ _).2, ← re_add_im (starRingEnd ℂ (w j)), conj_re, conj_im, ofReal_neg]
    ring

theorem matrix_linear_eq_lem_2906 (j : Fin n) : mvpoly_poly_tot_deg_le_lem_236 j w = w j := rfl
theorem matrix_linear_eq_lem_2560 : val_lt_lem_128 ξ w = starRingEnd ℂ (ξ w) := rfl
theorem matrix_linear_eq_zero_lem_356 (X : E n →L[ℝ] E n) : norm_sum_le_lem X (I • w) = -(I • norm_sum_le_lem X w) := by
  show (1 / 2 : ℝ) • (X (I • w) + I • X (I • I • w)) = -(I • (1 / 2 : ℝ) • (X w + I • X (I • w)))
  rw [matrix_linear_eq_lem_80, map_neg, smul_comm I, smul_add I, matrix_linear_eq_lem_80, ← smul_neg, smul_neg I]
  congr 1
  abel
theorem coreArithmeticDef_584 (j : Fin n) : CombinatoricsGraphNs812 (mvpoly_poly_tot_deg_le_lem_236 j) (-I) w = w j ∧ CombinatoricsGraphNs812 (mvpoly_poly_tot_deg_le_lem_236 j) I w = 0 ∧ CombinatoricsGraphNs812 (val_lt_lem_128 (mvpoly_poly_tot_deg_le_lem_236 j)) (-I) w = 0 ∧ CombinatoricsGraphNs812 (val_lt_lem_128 (mvpoly_poly_tot_deg_le_lem_236 j)) I w = starRingEnd ℂ (w j) := by
  simp only [matrix_linear_eq_lem_1990, matrix_linear_eq_lem_2560, matrix_linear_eq_lem_2906, Pi.smul_apply, smul_eq_mul, map_mul, conj_I]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination -1 / 2 * w j * I_mul_I
  · linear_combination 1 / 2 * w j * I_mul_I
  · linear_combination 1 / 2 * starRingEnd ℂ (w j) * I_mul_I
  · linear_combination -1 / 2 * starRingEnd ℂ (w j) * I_mul_I
variable (G : ConvexMeasureNs1070 n V) (X : E n →L[ℝ] E n)
theorem matrix_linear_eq_lem_3564 : G.core_arithmetic_iff_lem_206 w = (1 / 2 : ℂ) • (G.i w + -I • G.i (I • w)) := by rw [ConvexMeasureNs1070.core_arithmetic_iff_lem_206, neg_smul, sub_eq_add_neg]
theorem matrix_linear_eq_lem_7212 : MatrixLinearNs2314 G.e G.deg_prod_eq_lem (G.i w) fun ξ => ξ w := ⟨G.prop_fld_1552 w, fun ξ => G.matrixLinearDef_166 ξ w⟩
theorem convexMeasureDef_372 : MatrixLinearNs2314 G.e G.deg_prod_eq_lem (G.core_arithmetic_iff_lem_206 w) fun ξ => CombinatoricsGraphNs812 ξ (-I) w := matrix_linear_eq_lem_3564 w G ▸ (matrix_linear_eq_lem_7212 w G).polynomial_rings_mem_lem_2 (matrix_linear_eq_lem_7212 _ G) _ _
theorem sum_eq_lem_2310 : MatrixLinearNs2314 G.e G.deg_prod_eq_lem (G.convexMeasureDef_82 w) fun ξ => CombinatoricsGraphNs812 ξ I w := (matrix_linear_eq_lem_7212 w G).polynomial_rings_mem_lem_2 (matrix_linear_eq_lem_7212 _ G) _ _
theorem artin_galois_eq_lem_276 : MatrixLinearNs1358 G.e G.deg_prod_eq_lem (∑ j, G.e (mvpoly_poly_tot_deg_le_lem_236 j ∘L X) * G.a' j) fun ξ => CombinatoricsGraphNs812 ξ (-I) ∘L X :=
  (MatrixLinearNs1358.core_arithmetic_prop_lem_8 fun j => (convexMeasureDef_372 _ G).mul G.complexAnalyticDef_42 _).congr fun ξ => ContinuousLinearMap.ext fun y => by
    rw [_root_.sum_apply]
    exact (matrix_linear_exists_lem_22 ξ (X y)).1
theorem cont_sum_eq_lem_2 : MatrixLinearNs1358 G.e G.deg_prod_eq_lem (∑ j, G.e (val_lt_lem_128 (mvpoly_poly_tot_deg_le_lem_236 j) ∘L X) * G.b' j) fun ξ => CombinatoricsGraphNs812 ξ I ∘L X :=
  (MatrixLinearNs1358.core_arithmetic_prop_lem_8 fun j => (sum_eq_lem_2310 _ G).mul G.complexAnalyticDef_42 _).congr fun ξ => ContinuousLinearMap.ext fun y => by
    rw [_root_.sum_apply]
    exact (matrix_linear_exists_lem_22 ξ (X y)).2
theorem mvpoly_poly_det_exists_lem_2 : MatrixLinearNs1358 G.e G.deg_prod_eq_lem (G.deriv_sum_eq_of_coeff_lem X) fun ξ => ξ ∘L X := by
  rw [ConvexMeasureNs1070.deriv_sum_eq_of_coeff_lem, Finset.sum_add_distrib]
  refine ((artin_galois_eq_lem_276 G X).add (cont_sum_eq_lem_2 G X)).congr fun ξ => ContinuousLinearMap.ext fun y => ?_
  show CombinatoricsGraphNs812 ξ (-I) (X y) + CombinatoricsGraphNs812 ξ I (X y) = ξ (X y)
  simp only [matrix_linear_eq_lem_1990]
  ring
theorem cont_eq_lem_108 : MatrixLinearNs1358 G.e G.deg_prod_eq_lem G.N fun ξ => -I • ξ ∘L MatrixLinearNs1444 n := by
  rw [ConvexMeasureNs1070.N, Finset.sum_sub_distrib, sub_eq_add_neg]
  refine ((artin_galois_eq_lem_276 G (.id ℝ _)).add (cont_sum_eq_lem_2 G (.id ℝ _)).mvpoly_poly_eq_lem_14).congr fun ξ => ContinuousLinearMap.ext fun y => ?_
  show CombinatoricsGraphNs812 ξ (-I) y + -CombinatoricsGraphNs812 ξ I y = -I * ξ (I • y)
  simp only [matrix_linear_eq_lem_1990]
  ring
theorem matrix_linear_eq_lem_1198 : CombinatoricsGraphNs812 (-I • ξ ∘L MatrixLinearNs1444 n) (-I) w = CombinatoricsGraphNs812 ξ (-I) w ∧ CombinatoricsGraphNs812 (-I • ξ ∘L MatrixLinearNs1444 n) I w = -CombinatoricsGraphNs812 ξ I w := by
  have : ∀ y, (-I • ξ ∘L MatrixLinearNs1444 n) y = -I * ξ (I • y) := fun _ => rfl
  simp only [matrix_linear_eq_lem_1990, this, matrix_linear_eq_lem_80, map_neg]
  constructor
  · linear_combination -1 / 2 * ξ w * I_mul_I
  · linear_combination 1 / 2 * ξ w * I_mul_I
theorem convex_measure_eq_lem_26 : G.h = G.deriv_sum_eq_of_coeff_lem (.id ℝ _) - (n : ℂ) • 1 := by
  rw [ConvexMeasureNs1070.h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, Nat.cast_smul_eq_nsmul]
  rfl
theorem cont_eq_lem_28 (j : Fin n) : G.N * G.a j - G.a j * G.N = G.a j := ((cont_eq_lem_108 G).2 _).trans (congrArg G.e (ContinuousLinearMap.ext fun y => by
  show -I * (I * y j) = y j
  linear_combination -y j * I_mul_I))
theorem CoreArithmeticNs1070 (j : Fin n) : G.N * G.b j - G.b j * G.N = (-1 : ℂ) • G.b j := ((cont_eq_lem_108 G).2 _).trans ((congrArg G.e (ContinuousLinearMap.ext fun y => by
  show -I * starRingEnd ℂ (I * y j) = -1 * starRingEnd ℂ (y j)
  rw [map_mul, conj_I]
  linear_combination starRingEnd ℂ (y j) * I_mul_I)).trans (map_smul _ _ _))
theorem matrix_linear_eq_lem_2192 (j : Fin n) : G.a j * G.a' j + G.a' j * G.a j = 1 := ((convexMeasureDef_372 _ G).2 _).trans (by simp [(coreArithmeticDef_584 _ j).1])
theorem matrix_det_ne_zero_of_lin_indep_lem_4 (j : Fin n) : G.b j * G.b' j + G.b' j * G.b j = 1 := ((sum_eq_lem_2310 _ G).2 _).trans (by simp [(coreArithmeticDef_584 _ j).2.2.2])
theorem matrix_linear_eq_lem_11738 : MatrixLinearNs2008 G.q (G.core_arithmetic_iff_lem_206 w) (G.convexMeasureDef_82 w) ∧ MatrixLinearNs2008 G.q (G.convexMeasureDef_82 w) (G.core_arithmetic_iff_lem_206 w) := MatrixLinearNs2008.det_eq_lem_278 (G.sumDef_142 _) (G.sumDef_142 _)
end ProjectiveVarieties.CoreArithmeticNs3214.ArtinGaloisNs2546

namespace ProjectiveVarieties.CoreArithmeticNs3214
open ArtinGaloisNs2546
theorem matrix_linear_eq_lem_6770 : IsDetNormNeZeroPred → IsContDetNormEqPred → IsSumEqZeroPred20 := by
  intro matrix_linear_eq_lem_6526 _ n V _ _ _ G
  have c : CombinatoricsGraphNs194 G.e G.deg_prod_eq_lem := G.cyc
  have d1 := mvpoly_poly_det_exists_lem_2 G (.id ℝ _)
  have mem : ∀ {p : (V →L[ℂ] V) → Prop}, (∀ j, p (G.a j)) → ∀ x ∈ List.ofFn fun j => G.e (mvpoly_poly_tot_deg_le_lem_236 j), p x := fun h => List.forall_mem_ofFn_iff.2 h
  refine ⟨fun ξ w => ⟨((convexMeasureDef_372 w G).2 ξ).trans (by simp only [matrix_linear_eq_lem_1990, neg_mul, ← sub_eq_add_neg]), (sum_eq_lem_2310 w G).2 ξ, (matrix_linear_eq_lem_11738 w G).1,
      (convexMeasureDef_372 w G).ext c (MatrixLinearNs2314.core_arithmetic_prop_lem_8 (fun j => convexMeasureDef_372 _ G) w) fun ξ => (matrix_linear_exists_lem_22 ξ w).1.symm⟩, fun X => (mvpoly_poly_det_exists_lem_2 G X).2, fun X => (mvpoly_poly_det_exists_lem_2 G X).1,
    fun A X X' h => ⟨polynomial_rings_eq_of_mvpoly_poly_lem_4 c (mvpoly_poly_det_exists_lem_2 G X) (mvpoly_poly_det_exists_lem_2 G X') (G.prop_fld_1386 A) (G.prop_fld_206 A) fun ξ => congrArg (ξ ∘L ·) h, fun l => ?_⟩,
    (cont_eq_lem_108 G).ext c ((mvpoly_poly_det_exists_lem_2 G _).smul _) fun _ => rfl, convex_measure_eq_lem_26 G, fun j => ?_, ?_, ?_, ?_,
    fun j => ⟨abs_exists_lem_148 _ (mem fun k => G.complexAnalyticDef_42 _ _) (.inr (List.mem_ofFn.2 ⟨j, rfl⟩)), abs_exists_lem_148 _ (mem fun k => ((sum_eq_lem_2310 _ G).2 _).trans (by simp [(coreArithmeticDef_584 _ k).2.1])) (.inl (sum_eq_lem_2310 _ G).1)⟩,
    fun u h => ?_, fun X => ⟨((cont_eq_lem_108 G).sum_eq_lem_6 (artin_galois_eq_lem_276 G _)).ext c ((artin_galois_eq_lem_276 G _).smul _) fun ξ => ContinuousLinearMap.ext fun y => ?_, ?_,
      ((mvpoly_poly_det_exists_lem_2 G _).smul _).ext c (((artin_galois_eq_lem_276 G _).add (cont_sum_eq_lem_2 G _).mvpoly_poly_eq_lem_14).smul _) fun ξ => ContinuousLinearMap.ext fun y => ?_⟩⟩
  · have a : ∀ y, norm_sum_le_lem X (A y) = A (norm_sum_le_lem X' y) := DFunLike.congr_fun
      ((((matrix_linear_eq_lem_6526 n).1 A l).2.2.2.1 X).2.symm.trans ((congrArg norm_sum_le_lem h).trans (((matrix_linear_eq_lem_6526 n).1 A l).2.2.2.1 X').1))
    have b : ∀ (ξ : E n →L[ℝ] ℂ) s, (CombinatoricsGraphNs812 ξ s ∘L norm_sum_le_lem X) ∘L A = CombinatoricsGraphNs812 (ξ ∘L A) s ∘L norm_sum_le_lem X' := fun ξ s => ContinuousLinearMap.ext fun y => by
      simp only [ContinuousLinearMap.comp_apply, matrix_linear_eq_lem_1990, a, l (norm_sum_le_lem X' y)]
    exact ⟨polynomial_rings_eq_of_mvpoly_poly_lem_4 c (artin_galois_eq_lem_276 G _) (artin_galois_eq_lem_276 G _) (G.prop_fld_1386 A) (G.prop_fld_206 A) fun ξ => b ξ _,
      polynomial_rings_eq_of_mvpoly_poly_lem_4 c (cont_sum_eq_lem_2 G _).mvpoly_poly_eq_lem_14 (cont_sum_eq_lem_2 G _).mvpoly_poly_eq_lem_14 (G.prop_fld_1386 A) (G.prop_fld_206 A) fun ξ => (ContinuousLinearMap.neg_comp _ _).trans (congrArg Neg.neg (b ξ I))⟩
  · rw [convex_measure_eq_lem_26]
    exact ⟨(cont_eq_lem_28 G j).trans (one_smul _ _).symm, CoreArithmeticNs1070 G j, (convexMeasureDef_372 _ G).wt c (cont_eq_lem_108 G) _ fun ξ => by simp [(matrix_linear_eq_lem_1198 ξ _).1, -neg_smul],
      (sum_eq_lem_2310 _ G).wt c (cont_eq_lem_108 G) _ fun ξ => by simp [(matrix_linear_eq_lem_1198 ξ _).2, -neg_smul], mvpolyPolyDef_12 ((d1.2 _).trans (one_smul _ _).symm) _, mvpolyPolyDef_12 ((d1.2 _).trans (one_smul _ _).symm) _,
      mvpolyPolyDef_12 ((convexMeasureDef_372 _ G).wt c d1 _ fun ξ => by simp) _, mvpolyPolyDef_12 ((sum_eq_lem_2310 _ G).wt c d1 _ fun ξ => by simp) _⟩
  · refine MatrixLinearNs2008.core_arithmetic_prop_lem_8 fun j => ?_
    have e : G.a j * G.a' j - G.b j * G.b' j = G.b' j * G.b j - G.a' j * G.e (val_lt_lem_128 (val_lt_lem_128 (mvpoly_poly_tot_deg_le_lem_236 j))) := by
      rw [show val_lt_lem_128 (val_lt_lem_128 (mvpoly_poly_tot_deg_le_lem_236 j)) = mvpoly_poly_tot_deg_le_lem_236 j from ContinuousLinearMap.ext fun y => conj_conj _, eq_sub_of_add_eq (matrix_linear_eq_lem_2192 G j), eq_sub_of_add_eq (matrix_det_ne_zero_of_lin_indep_lem_4 G j)]
      exact sub_sub_sub_cancel_left _ _ _
    have := (MatrixLinearNs2008.mul (G.polynomial_rings_eq_lem_5644 (mvpoly_poly_tot_deg_le_lem_236 j)) (matrix_linear_eq_lem_11738 (Pi.single j 1) G).1).core_arithmetic_prop_lem_12 (MatrixLinearNs2008.mul (G.polynomial_rings_eq_lem_5644 (val_lt_lem_128 (mvpoly_poly_tot_deg_le_lem_236 j))) (matrix_linear_eq_lem_11738 (Pi.single j 1) G).2)
    exact fun u v => (this u v).trans (congrArg (fun Z : V →L[ℂ] V => G.q u (Z v)) e.symm)
  · exact (convexMeasureDef_42 (cont_eq_lem_108 G).1 _ (mem (cont_eq_lem_28 G))).trans (by rw [List.length_ofFn]; rfl)
  · rw [convex_measure_eq_lem_26]
    exact sub_eq_zero.2 ((convexMeasureDef_42 d1.1 _ (mem fun j => d1.2 _)).trans (by rw [List.length_ofFn]; rfl))
  · rw [ConvexMeasureNs1070.top, List.ofFn_eq_map]
    refine poly_eq_lem_2 (a := G.a) (a' := G.a') (b' := G.b') (fun u x y => matrix_linear_exists_lem_482 c d1 (by simp [ConvexMeasureNs1070.deriv_sum_eq_of_coeff_lem, x, y])) (matrix_linear_eq_lem_2192 G)
      (fun j k m => (add_comm _ _).trans (((convexMeasureDef_372 _ G).2 _).trans (by simp [(coreArithmeticDef_584 _ k).1, m.symm]))) (fun j k => ?_) (fun j k => ?_) _ (List.nodup_finRange n) u
      (fun j _ => (h j).1) (fun j m => (m (List.mem_finRange j)).elim) fun j => (h j).2
    all_goals
      simp only [ConvexMeasureNs1070.a', matrix_linear_eq_lem_3564]
      exact ac (G.ii _ _) (G.ii _ _) (G.ii _ _) (G.ii _ _) _ _ _ _
  · show -I * CombinatoricsGraphNs812 ξ (-I) (norm_sum_le_lem X (I • y)) - CombinatoricsGraphNs812 (-I • ξ ∘L MatrixLinearNs1444 n) (-I) (norm_sum_le_lem X y) = -2 * CombinatoricsGraphNs812 ξ (-I) (norm_sum_le_lem X y)
    rw [matrix_linear_eq_zero_lem_356, map_neg, (sum_lt_lem_10 _ _).1, (matrix_linear_eq_lem_1198 _ _).1]
    linear_combination CombinatoricsGraphNs812 ξ (-I) (norm_sum_le_lem X y) * I_mul_I
  · rw [ConvexMeasureNs1070.sumDef_116, ← Finset.sum_neg_distrib]
    refine MatrixLinearNs2008.core_arithmetic_prop_lem_8 fun j => ?_
    have e : G.b' j * G.e (val_lt_lem_128 (mvpoly_poly_tot_deg_le_lem_236 j) ∘L norm_sum_le_lem X) = -(G.e (val_lt_lem_128 (mvpoly_poly_tot_deg_le_lem_236 j) ∘L norm_sum_le_lem X) * G.b' j) := eq_neg_of_add_eq_zero_right (((sum_eq_lem_2310 _ G).2 _).trans (by
      have := (coreArithmeticDef_584 (norm_sum_le_lem X (Pi.single j 1)) j).2.2.1
      simp only [matrix_linear_eq_lem_1990, ContinuousLinearMap.comp_apply, matrix_linear_eq_zero_lem_356, map_neg, mul_neg, neg_mul] at this ⊢
      rw [this, zero_smul]))
    exact e ▸ MatrixLinearNs2008.mul (G.polynomial_rings_eq_lem_5644 (mvpoly_poly_tot_deg_le_lem_236 j ∘L norm_sum_le_lem X)) (matrix_linear_eq_lem_11738 (Pi.single j 1) G).1
  · show -I * ξ (I • X y - X (I • y)) = 2 * (CombinatoricsGraphNs812 ξ (-I) (norm_sum_le_lem X y) + -CombinatoricsGraphNs812 ξ I (norm_sum_le_lem X y))
    have : I • norm_sum_le_lem X y = (1 / 2 : ℝ) • (I • X y - X (I • y)) := by
      show I • (1 / 2 : ℝ) • (X y + I • X (I • y)) = _
      rw [smul_comm, smul_add, matrix_linear_eq_lem_80, sub_eq_add_neg]
    simp only [matrix_linear_eq_lem_1990, this, map_smul, real_smul]
    push_cast
    ring
end ProjectiveVarieties.CoreArithmeticNs3214
