import Proofs.PolynomialRings.ArtinGaloisNs2080MatrixLinearNs1698
import Proofs.ArtinGalois.MatrixLinearNs1030ArtinGaloisNs818

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs2080.PolynomialRingsNs1260
open Matrix PureShimura.H PureShimura.N PureShimura.N.MatrixLinearNs1030
open MatrixLinearNs2372.CurveReduction (PolynomialRingsNs1260)
variable {A : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} (R : MatrixLinearNs1698 A N)

def matrix_det_prod_ne_zero_lem : List (Fin N) → A →ₗ[ℂ] ℂ
  | [] => R.ev.toLinearMap
  | a :: w => matrix_det_prod_ne_zero_lem w ∘ₗ (R.d a : A →ₗ[ℂ] A)
theorem exp_norm_sum_eq_lem : ∀ w f, R.mvpoly_poly_ideal_eq_zero_lem_10 w f = matrix_det_prod_ne_zero_lem R w f
  | [], _ => rfl
  | _ :: w, _ => exp_norm_sum_eq_lem w _
theorem matrix_le_lem_232 (a : Fin N) (w : List (Fin N)) (f g : A) :
    R.mvpoly_poly_ideal_eq_zero_lem_10 (a :: w) (f * g) = R.mvpoly_poly_ideal_eq_zero_lem_10 w (f * R.d a g) + R.mvpoly_poly_ideal_eq_zero_lem_10 w (R.d a f * g) := by
  rw [MatrixLinearNs1698.mvpoly_poly_ideal_eq_zero_lem_10, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g, exp_norm_sum_eq_lem, map_add, exp_norm_sum_eq_lem, exp_norm_sum_eq_lem]
variable {R}
theorem combinatorics_graph_eq_lem_798 {M : ℕ} {f : A} (h : R.Flat M f) (g : A) : R.Flat M (f * g) := fun w l => by
  replace h : R.Flat w.length f := fun v k => h v (k.trans l)
  clear l
  induction w generalizing f g with
  | nil => exact (map_mul R.ev f g).trans (mul_eq_zero_of_left (h [] le_rfl) _)
  | cons a w ih => rw [matrix_le_lem_232, ih _ fun v k => h v (k.trans (Nat.le_succ _)), ih _ fun v k => h (a :: v) (Nat.succ_le_succ k),
      add_zero]

variable (R) in
def CombinatoricsGraphNs80 (K : AlgClosureLoc10) (M D : ℕ) (f : A) : Prop := ∀ w : List (Fin N), w.length ≤ M → ArtinGaloisNs818 K D (R.mvpoly_poly_ideal_eq_zero_lem_10 w f)
variable {K : AlgClosureLoc10} {M M' D D' E a b : ℕ} {f g : A}
theorem CombinatoricsGraphNs80.lo (h : CombinatoricsGraphNs80 R K M D f) (l : M' ≤ M) : CombinatoricsGraphNs80 R K M' D f := fun w k => h w (k.trans l)
theorem CombinatoricsGraphNs80.deriv_sum_eq_of_coeff_lem (h : CombinatoricsGraphNs80 R K (M + 1) D f) (i : Fin N) : CombinatoricsGraphNs80 R K M D (R.d i f) := fun w k => h (i :: w) (Nat.succ_le_succ k)
theorem CombinatoricsGraphNs80.up (h : CombinatoricsGraphNs80 R K M D f) (d : D ∣ D') (p : 0 < D') : CombinatoricsGraphNs80 R K M D' f := fun w k => (h w k).up d p
theorem CombinatoricsGraphNs80.le (h : CombinatoricsGraphNs80 R K M (E ^ a) f) (p : 0 < E) (l : a ≤ b) : CombinatoricsGraphNs80 R K M (E ^ b) f := fun w k => (h w k).le p l
theorem combinatorics_graph_prop_of_abs_lem_32 {c : ℂ} (h : ArtinGaloisNs818 K D c) : CombinatoricsGraphNs80 R K M D (algebraMap ℂ A c)
  | [], _ => by rw [MatrixLinearNs1698.mvpoly_poly_ideal_eq_zero_lem_10, R.ev.commutes]; exact h
  | i :: w, _ => by rw [MatrixLinearNs1698.mvpoly_poly_ideal_eq_zero_lem_10, Derivation.map_algebraMap, exp_norm_sum_eq_lem, map_zero]; exact artin_galois_lt_lem_540
theorem combinatorics_graph_eq_lem_5128 : CombinatoricsGraphNs80 R K M (E ^ 0) (1 : A) := by
  rw [← map_one (algebraMap ℂ A)]; exact combinatorics_graph_prop_of_abs_lem_32 (artin_galois_lt_lem_42 one_pos)
theorem combinatorics_graph_prop_lem_1314 (w : List (Fin N)) : ∀ {f g : A}, CombinatoricsGraphNs80 R K w.length D f → CombinatoricsGraphNs80 R K w.length D' g →
    ArtinGaloisNs818 K (D * D' * 2 ^ w.length) (R.mvpoly_poly_ideal_eq_zero_lem_10 w (f * g)) := by
  induction w with
  | nil =>
      intro f g h h'
      rw [List.length_nil, pow_zero, mul_one, MatrixLinearNs1698.mvpoly_poly_ideal_eq_zero_lem_10, map_mul]; exact (h [] le_rfl).mul (h' [] le_rfl)
  | cons i w ih =>
      intro f g h h'
      rw [matrix_le_lem_232, List.length_cons, pow_succ, ← mul_assoc]
      exact (ih (h.lo (Nat.le_succ _)) (h'.deriv_sum_eq_of_coeff_lem i)).add (ih (h.deriv_sum_eq_of_coeff_lem i) (h'.lo (Nat.le_succ _))) le_rfl
theorem sum_mem_of_card_lem_6 {ι : Type} {s : Finset ι} {F : ι → A} (h : ∀ i ∈ s, CombinatoricsGraphNs80 R K M (E ^ a) (F i)) (c : s.card ≤ E) :
    CombinatoricsGraphNs80 R K M (E ^ (a + 1)) (∑ i ∈ s, F i) := fun w k => by
  rw [exp_norm_sum_eq_lem, map_sum]
  exact sum_mem_of_card_lem_14 (fun i m => by rw [← exp_norm_sum_eq_lem]; exact h i m w k) c
theorem combinatorics_graph_prop_lem_1038 {ψ : A →ₐ[ℂ] A} {T : CoreArithmeticNs1920 N ℂ} (s : R.Sub ψ T) (t : ∀ i j, ArtinGaloisNs818 K E (T i j)) (n : N ≤ E) (w : List (Fin N)) :
    ∀ {f : A}, CombinatoricsGraphNs80 R K w.length E f → ArtinGaloisNs818 K (E ^ (2 * w.length + 1)) (R.mvpoly_poly_ideal_eq_zero_lem_10 w (ψ f)) := by
  induction w with
  | nil =>
      intro f h
      rw [List.length_nil, mul_zero, zero_add, pow_one, MatrixLinearNs1698.mvpoly_poly_ideal_eq_zero_lem_10, (s _).1]; exact h [] le_rfl
  | cons i w ih =>
      intro f h
      rw [MatrixLinearNs1698.mvpoly_poly_ideal_eq_zero_lem_10, (s _).2, exp_norm_sum_eq_lem, map_sum, show E ^ (2 * (i :: w).length + 1) = E * E ^ (2 * w.length + 1) * E by
        rw [List.length_cons]; ring]
      exact sum_mem_of_card_lem_14 (fun j _ => by rw [_root_.map_smul, ← exp_norm_sum_eq_lem]; exact (t j i).mul (ih (h.deriv_sum_eq_of_coeff_lem j))) (by simpa using n)

section
variable (p : 0 < E) (d : 2 ^ M ∣ E)
include p d
theorem card_prod_mem_lem_62 (h : CombinatoricsGraphNs80 R K M (E ^ a) f) (h' : CombinatoricsGraphNs80 R K M (E ^ b) g) : CombinatoricsGraphNs80 R K M (E ^ (a + b + 1)) (f * g) := fun w k =>
  (combinatorics_graph_prop_lem_1314 w (h.lo k) (h'.lo k)).up (by
    rw [pow_succ, pow_add]; exact mul_dvd_mul_left _ ((pow_dvd_pow 2 k).trans d)) (pow_pos p _)
theorem card_prod_mem_lem_52 {ι : Type} (s : Finset ι) {F : ι → A} (h : ∀ i, CombinatoricsGraphNs80 R K M (E ^ a) (F i)) :
    CombinatoricsGraphNs80 R K M (E ^ ((a + 1) * s.card)) (∏ i ∈ s, F i) := by
  induction s using Finset.cons_induction with
  | empty => exact combinatorics_graph_eq_lem_5128
  | cons i s m ih => rw [Finset.prod_cons, Finset.card_cons, mul_comm (F i)]; exact card_prod_mem_lem_62 p d ih (h i)
theorem matrix_det_le_lem_4 (h : CombinatoricsGraphNs80 R K M (E ^ a) f) (k : ℕ) : CombinatoricsGraphNs80 R K M (E ^ ((a + 1) * k)) (f ^ k) := by
  simpa using card_prod_mem_lem_52 p d (Finset.range k) fun _ => h
theorem det_prop_of_matrix_lem_30 {n : ℕ} {X : Matrix (Fin n) (Fin n) A} (c : n.factorial ≤ E) (h : ∀ i j, CombinatoricsGraphNs80 R K M (E ^ a) (X i j)) :
    CombinatoricsGraphNs80 R K M (E ^ ((a + 1) * n + 1)) X.det := by
  rw [det_apply]
  refine sum_mem_of_card_lem_6 (fun σ _ w k => ?_) (by simpa [Fintype.card_perm] using c)
  have := card_prod_mem_lem_52 p d Finset.univ (fun i => h (σ i) i) w k
  rw [Finset.card_univ, Fintype.card_fin] at this
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul, exp_norm_sum_eq_lem, map_neg, ← exp_norm_sum_eq_lem]
    exact this.mvpoly_poly_eq_lem_14
end

theorem combinatorics_graph_eq_lem_6062 : IsDetAbsExistsPred := fun K N k => by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, a = fun W => ((2 * N + 1 + 1) * k + (2 * W + 1) + 1 + 1) * (N + 1) + 1 := ⟨_, rfl⟩
  have pa : PolynomialRingsNs1260 a := by
    rw [ha]
    repeat' first | exact .polynomial_rings_eq_lem_6 | exact .const _ | apply PolynomialRingsNs1260.add | apply PolynomialRingsNs1260.mul
  obtain ⟨c, hc⟩ : PolynomialRingsNs1260 fun W => (2 * W + (W + (N + 1).factorial)) * (1 + (a W + (a W + 1) * (k - 1) + 1) + 1) := by
    repeat' first | exact pa | exact .polynomial_rings_eq_lem_6 | exact .const _ | apply PolynomialRingsNs1260.add | apply PolynomialRingsNs1260.mul
  refine ⟨c, fun A _ _ R κ ι φ ψ T z M H s h => ?_⟩
  obtain ⟨D, CoreArithmeticNs646, D1, hD⟩ := artin_galois_exists_lem_714 h
  obtain ⟨E, p, e1, d, e2, matrix_linear_eq_lem_9940⟩ : ∃ E, 0 < E ∧ D ∣ E ^ 1 ∧ 2 ^ (M + 1) ∣ E ∧ (N + 1).factorial ≤ E ∧
      E ≤ 2 ^ (2 * (M + H + 2) + (M + H + 2 + (N + 1).factorial)) :=
    ⟨D * (2 ^ (M + 1) * (N + 1).factorial), by positivity, by rw [pow_one]; exact dvd_mul_right _ _,
      (dvd_mul_right _ _).mul_left _, (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_left _ CoreArithmeticNs646), by
      rw [pow_add 2 (2 * _), pow_add 2 (M + H + 2)]
      exact Nat.mul_le_mul (D1.trans (Nat.pow_le_pow_right two_pos (by omega)))
        (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega)) Nat.lt_two_pow_self.le)⟩
  replace hD := fun a m => (hD a m).up e1 (pow_pos p 1)
  have d' := (pow_dvd_pow 2 M.le_succ).trans d
  have f1 : ∀ i, CombinatoricsGraphNs80 R K (M + 1) (E ^ 1) (φ i) := fun i w l => hD _ (.inl ⟨i, w, l, rfl⟩)
  have t1 := fun g i j => hD (T g i j) (.inr (.inr ⟨g, i, j, rfl⟩))
  have matrix_linear_ne_zero_lem_760 : ∀ F : Fin (N + 1) → A, (∀ i, CombinatoricsGraphNs80 R K (M + 1) (E ^ ((2 * N + 1 + 1) * k + (2 * (M + H + 2) + 1) + 1)) (F i)) →
      CombinatoricsGraphNs80 R K M (E ^ a (M + H + 2)) (R.matrix_linear_ne_zero_lem_760 F).det := fun F h => by
    rw [ha]
    refine det_prop_of_matrix_lem_30 p d' e2 fun i j => ?_
    cases j using Fin.cases
    exacts [(h i).lo M.le_succ, (h i).deriv_sum_eq_of_coeff_lem _]
  refine artin_galois_le_lem_1964 (pow_pos p _) ((Nat.pow_le_pow_left matrix_linear_eq_lem_9940 _).trans ((pow_mul _ _ _).symm.trans_le
    (Nat.pow_le_pow_right two_pos (hc _ (by omega))))) ?_
  rintro _ (⟨i, w, l, rfl⟩ | ⟨⟨g, I, i, j⟩, w, l, rfl⟩)
  · exact (f1 i w (l.trans M.le_succ)).le p (by omega)
  beta_reduce
  rw [Algebra.smul_def]
  refine card_prod_mem_lem_62 p d' (combinatorics_graph_prop_of_abs_lem_32 (hD z (.inr (.inl rfl)))) (card_prod_mem_lem_62 p d' (matrix_linear_ne_zero_lem_760 _ fun i' => ?_)
    (matrix_det_le_lem_4 p d' (matrix_linear_ne_zero_lem_760 _ fun i => (f1 _).le p (by omega)) _)) w l
  rw [Function.update_apply]
  split_ifs
  · rw [Algebra.smul_def, map_pow, RingHom.map_det]
    exact card_prod_mem_lem_62 p d (matrix_det_le_lem_4 p d (det_prop_of_matrix_lem_30 p d ((Nat.factorial_le N.le_succ).trans e2) fun i j => combinatorics_graph_prop_of_abs_lem_32 (t1 g i j)) k)
      fun w l => (combinatorics_graph_prop_lem_1038 (s g) (fun i j => by simpa only [pow_one] using t1 g i j) (N.le_succ.trans ((Nat.self_le_factorial _).trans e2)) w
        (by simpa only [pow_one] using (f1 j).lo l)).le p (by omega)
  · exact (f1 _).le p (by omega)

end PureShimura.ArtinGaloisNs2080.PolynomialRingsNs1260
