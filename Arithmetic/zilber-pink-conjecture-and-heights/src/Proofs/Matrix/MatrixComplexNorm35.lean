import Proofs.MvPolynomial.MvpolyMatrixComplex74
import Proofs.Matrix.MatrixLinearMapRingHom4
import Proofs.Matrix.MatrixComplexFinsetEqZero
import Proofs.Matrix.MatrixComplexExpLt2

set_option autoImplicit false
noncomputable section
namespace AuxNs893.C.AuxNs3054
open aux_sym_9078 Matrix Complex aux_sym_9078.AuxNs6879 aux_sym_3620.P
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_7103)
open aux_sym_3620.P.M (aux_sym_3836 aux_sym_10153 aux_sym_274 aux_eq_lem_14665 exp_sum_of_complex_lem_2 aux_sym_6532)
open Fin (last)
variable {g : ℕ}

def aux_sym_7584 {α : Type} (n : Fin g → α) (k : α) : Fin (g + 1) → α := Fin.snoc (α := fun _ => α) n k
theorem aux_eq_lem_11137 {α : Type} (n : Fin g → α) (k : α) : aux_sym_7584 n k (last g) = k := Fin.snoc_last ..
theorem aux_eq_lem_12878 {α : Type} (n : Fin g → α) (k : α) (i : Fin g) : aux_sym_7584 n k i.castSucc = n i := Fin.snoc_castSucc ..

theorem of_complex_lem_545 (aux_sym_7063 : AuxNs3713) (τ : complexDef_360 g) (z : aux_sym_2711 g) (w : ℂ) (u : aux_sym_2711 (g + 1)) : u ⬝ᵥ sym (aux_sym_4565 τ z w) *ᵥ u =
    (fun i => u i.castSucc) ⬝ᵥ sym τ *ᵥ (fun i => u i.castSucc) + 2 * u (last g) * ((fun i => u i.castSucc) ⬝ᵥ z) +
      u (last g) ^ 2 * w := by
  obtain ⟨e1, e2⟩ := (aux_sym_7063 g τ z w 0).1
  have aux_sym_5336 : ∑ i, u i.castSucc * (z i * u (last g)) = u (last g) * ∑ i, u i.castSucc * z i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have aux_sym_5555 : ∑ i, z i * u i.castSucc = ∑ i, u i.castSucc * z i := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, e1, e2, mul_add, Finset.sum_add_distrib]
  rw [aux_sym_5336, aux_sym_5555]; ring

theorem eq_of_complex_lem_558 (Λ : ℕ) (a : Fin g → ℝ) {b b' : Fin g → ℝ} {w : aux_sym_2711 g}
    (h : ∀ j, 2 * Real.pi * I * b' j = 2 * Real.pi * I * b j + w j) (F : aux_sym_2711 g → ℂ) (v : complexDef_360 g) :
    aux_sym_10448 Λ a b' F v = aux_sym_10448 Λ a b (fun u => F u * aux_sym_3994 w u) v := by
  rw [exp_sum_of_complex_lem_2, exp_sum_of_complex_lem_2]
  refine tsum_congr fun n => ?_
  generalize aux_sym_3836 (aux_sym_10153 Λ a n) = u
  rw [mul_assoc (F u) (aux_sym_3994 w u), aux_sym_3994, ex, ex, ← exp_add]
  congr 3
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by linear_combination u j * h j

def aux_sym_4775 (Λ : ℕ) (k : ℤ) (n : Fin (g + 1) → ℤ) : ℕ := ((Λ : ℤ) ^ 2 * (n (last g) ^ 2 - k ^ 2)).toNat
def AuxNs30 (Λ : ℕ) (A B : Fin (g + 1) → ℝ) (G : aux_sym_2711 (g + 1) → ℂ) (k : ℤ) (p : complexDef_360 (g + 1) × ℂ) : ℂ :=
  ∑' n, G (aux_sym_3836 (aux_sym_10153 Λ A n)) * ex (aux_sym_3836 (aux_sym_10153 Λ A n) ⬝ᵥ aux_sym_3836 B) * exp (aux_sym_274 (aux_sym_3836 (aux_sym_10153 Λ A n)) p.1) * p.2 ^ aux_sym_4775 Λ k n

section
variable (aux_sym_7063 : AuxNs3713) {Λ : ℕ} {A : Fin (g + 1) → ℝ} (hA : A (last g) = 0)
include hA
theorem aux_eq_lem_16533 (n : Fin (g + 1) → ℤ) : aux_sym_3836 (aux_sym_10153 Λ A n) (last g) = Λ * n (last g) := by simp [aux_sym_3836, aux_sym_10153, hA]
include aux_sym_7063
theorem term {k : ℤ} {n : Fin (g + 1) → ℤ} (h : n (last g) = k ∨ k ^ 2 < n (last g) ^ 2) (τ : complexDef_360 g) (z : aux_sym_2711 g) (w : ℂ) (l : ℝ) :
    exp (aux_sym_274 (aux_sym_3836 (aux_sym_10153 Λ A n)) (aux_sym_4565 τ z w)) * (Real.exp (-(Real.pi * l)) : ℂ) ^ aux_sym_4775 Λ k n =
      Real.exp (Real.pi * l * (Λ * k) ^ 2) * exp (aux_sym_274 (aux_sym_3836 (aux_sym_10153 Λ A n)) (aux_sym_4565 τ z (w + l * I))) := by
  have e : ((aux_sym_4775 Λ k n : ℕ) : ℤ) = (Λ : ℤ) ^ 2 * (n (last g) ^ 2 - k ^ 2) :=
    Int.toNat_of_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.2 (h.elim (fun e => by rw [e]) le_of_lt)))
  have e' : ((aux_sym_4775 Λ k n : ℕ) : ℂ) = (Λ : ℂ) ^ 2 * (n (last g) ^ 2 - k ^ 2) := by exact_mod_cast e
  rw [ofReal_exp, ofReal_exp, ← exp_nat_mul, ← exp_add, ← exp_add, aux_eq_lem_14665, aux_eq_lem_14665, of_complex_lem_545 aux_sym_7063, of_complex_lem_545 aux_sym_7063, aux_eq_lem_16533 hA, e']
  congr 1
  generalize (fun i : Fin g => aux_sym_3836 (aux_sym_10153 Λ A n) i.castSucc) = u
  push_cast
  linear_combination (-(Real.pi * l * Λ ^ 2 * n (last g) ^ 2) : ℂ) * I_sq
variable (B : Fin (g + 1) → ℝ) {G : aux_sym_2711 (g + 1) → ℂ} {k : ℤ}
  (hG : ∀ n, G (aux_sym_3836 (aux_sym_10153 Λ A n)) ≠ 0 → n (last g) = k ∨ k ^ 2 < n (last g) ^ 2) (τ : complexDef_360 g) (z : aux_sym_2711 g) (w : ℂ)
include hG
theorem aux_lem_21553 (l : ℝ) : AuxNs30 Λ A B G k (aux_sym_4565 τ z w, Real.exp (-(Real.pi * l))) =
    Real.exp (Real.pi * l * (Λ * k) ^ 2) * aux_sym_10448 Λ A B G (aux_sym_4565 τ z (w + l * I)) := by
  rw [AuxNs30, exp_sum_of_complex_lem_2, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  by_cases h : G (aux_sym_3836 (aux_sym_10153 Λ A n)) = 0
  · simp only [h, zero_mul, mul_zero]
  · rw [mul_assoc, term aux_sym_7063 hA (hG n h), mul_left_comm]
theorem complex_lem_103 (qs : aux_sym_5635) (hΛ : 0 < Λ) (t : AuxNs790 G) {l : ℝ} (aux_sym_6589 : aux_sym_4565 τ z (w + l * I) ∈ aux_sym_7103 (g + 1)) :
    ContDiffAt ℂ 1 (AuxNs30 Λ A B G k) (aux_sym_4565 τ z w, 0) := by
  obtain ⟨r, hr, s⟩ := aux_sym_6532 A B hΛ t aux_sym_6589
  refine qs _ _ _ _ _ _ r _ hr (Real.exp_pos (-(Real.pi * l)))
    ((s.mul_left (Real.exp (Real.pi * l * (Λ * k) ^ 2))).congr fun n => ?_)
  by_cases h : G (aux_sym_3836 (aux_sym_10153 Λ A n)) = 0
  · simp only [h, zero_mul, mul_zero, norm_zero]
  · have e := congrArg norm (term aux_sym_7063 (Λ := Λ) hA (hG n h) τ z w l)
    rw [norm_mul, norm_mul, norm_pow, norm_exp, norm_exp, norm_real, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le] at e
    rw [Real.exp_add, Real.exp_add]
    linear_combination (-(‖G (aux_sym_3836 (aux_sym_10153 Λ A n)) * ex (aux_sym_3836 (aux_sym_10153 Λ A n) ⬝ᵥ aux_sym_3836 B)‖ * Real.exp (r * ‖aux_sym_274 (aux_sym_3836 (aux_sym_10153 Λ A n))‖))) * e
theorem aux_lem_18550 (hΛ : 0 < Λ) (hB : B (last g) = 0) {a b : Fin g → ℝ} (ha : ∀ i, A i.castSucc = a i)
    (hb : ∀ i, B i.castSucc = b i) {F : aux_sym_2711 g → ℂ} (hF : ∀ u : aux_sym_2711 (g + 1), u (last g) = Λ * k → G u = F fun i => u i.castSucc) :
    AuxNs30 Λ A B G k (aux_sym_4565 τ z w, 0) =
      ex ((Λ * k) ^ 2 * w / 2) * aux_sym_10448 Λ a b (fun u => F u * aux_sym_3994 ((2 * Real.pi * I * (Λ * k)) • z) u) τ := by
  have inj : Function.Injective fun n : Fin g → ℤ => aux_sym_7584 n k := fun n n' h => funext fun i => by
    simpa only [aux_eq_lem_12878] using congrFun h i.castSucc
  rw [AuxNs30, exp_sum_of_complex_lem_2, ← tsum_mul_left]
  refine (inj.tsum_eq fun n hn => ?_).symm.trans (tsum_congr fun n => ?_)
  · have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hn))
    have h2 := right_ne_zero_of_mul hn
    refine (hG n h1).elim (fun e => ⟨fun i => n i.castSucc, funext fun i => ?_⟩) fun e => (h2 (zero_pow ?_)).elim
    · induction i using Fin.lastCases <;> simp only [aux_eq_lem_11137, aux_eq_lem_12878, e]
    · exact fun e' => (mul_pos (by positivity) (sub_pos.2 e)).not_ge (Int.toNat_eq_zero.1 e')
  · have e1 : aux_sym_3836 (aux_sym_10153 Λ A (aux_sym_7584 n k)) (last g) = Λ * k := by rw [aux_eq_lem_16533 hA, aux_eq_lem_11137]
    have e2 : (fun i : Fin g => aux_sym_3836 (aux_sym_10153 Λ A (aux_sym_7584 n k)) i.castSucc) = aux_sym_3836 (aux_sym_10153 Λ a n) := funext fun i => by
      simp only [aux_sym_3836, aux_sym_10153, ha, aux_eq_lem_12878]
    have aux_sym_7858 : aux_sym_3836 (aux_sym_10153 Λ A (aux_sym_7584 n k)) ⬝ᵥ aux_sym_3836 B = aux_sym_3836 (aux_sym_10153 Λ a n) ⬝ᵥ aux_sym_3836 b := by
      rw [← e2]
      simp only [dotProduct, Fin.sum_univ_castSucc, aux_sym_3836, hB,          hb, ofReal_zero, mul_zero, add_zero]
    have aux_sym_755 : aux_sym_4775 Λ k (aux_sym_7584 n k) = 0 := by rw [aux_sym_4775, aux_eq_lem_11137, sub_self, mul_zero, Int.toNat_zero]
    beta_reduce
    rw [aux_sym_755, pow_zero, mul_one, hF _ e1, aux_sym_7858, aux_eq_lem_14665, of_complex_lem_545    aux_sym_7063, e1, e2, aux_eq_lem_14665, aux_sym_3994, dotProduct_smul, smul_eq_mul]
    generalize aux_sym_3836 (aux_sym_10153 Λ a n) = u
    have aux_sym_6595 : exp (Real.pi * I * (u ⬝ᵥ sym τ *ᵥ u + 2 * (Λ           * k) * (u ⬝ᵥ z) + (Λ * k) ^ 2 * w)) = ex ((Λ * k) ^ 2 * w / 2) *
        exp (2 * Real.pi * I * (Λ * k) * (u ⬝ᵥ z)) * exp (Real.pi         * I * (u ⬝ᵥ sym τ *ᵥ u)) := by
      rw [ex, ← exp_add, ← exp_add]; congr 1; ring
    rw [aux_sym_6595]; ring
end

theorem of_option_lem_39 (aux_sym_7527 : convexComplexExpDef) (i : Option (Fin g)) : AuxNs790 (aux_sym_6281 i) := by
  cases i
  exacts [of_complex_lem_737 aux_sym_7527 1, aux_lem_2488 aux_sym_7527 _]
theorem aux_eq_lem_11206 (i : Option (Fin g)) (u : aux_sym_2711 (g + 1)) : aux_sym_6281 (i.map Fin.castSucc) u = aux_sym_6281 i fun i => u i.castSucc := by
  cases i <;> rfl
theorem aux_sym_10411 {M K : ℕ} (h : 2 * K < M) {m : ℤ} (d : (M : ℤ) ∣ m - K) : m = K ∨ (K : ℤ) ^ 2 < m ^ 2 := by
  refine (eq_or_ne (m - K) 0).imp sub_eq_zero.1 fun e => sq_lt_sq.2 ?_
  have := Int.le_of_dvd (abs_pos.2 e) ((dvd_abs _ _).2 d)
  have := abs_sub m K
  rw [Nat.abs_cast] at *
  omega

theorem aux_lem_25235 (qs : aux_sym_5635) (aux_sym_7063 : AuxNs3713) (aux_sym_7527 : convexComplexExpDef) (aux_sym_4847 : auxDef_13114) : AuxNs3054 := by
  intro g M K hM hK a
  have M0 : 0 < M := by omega
  have aux_sym_1090 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have M2 : 0 < M / 2 := by have := Nat.le_of_dvd M0 hM.2; omega
  have hg : aux_sym_5128 g M := ⟨(aux_sym_3620.aux_lem_19385 3 (by omega)).trans hM.1, hM.2⟩
  let D : Fin M → aux_sym_6119 (g + 1) M := fun β => Sum.elim (aux_sym_7584 (fun j => a.1 (.inl j)) β) (aux_sym_7584 (fun j => a.1 (.inr j)) ⟨0, M0⟩)
  let A : Fin (g + 1) → ℝ := fun j => -(((aux_sym_7584 (fun j => a.1 (.inr j)) ⟨0, M0⟩ j : Fin M) : ℕ) : ℝ) / M
  let B : Fin (g + 1) → ℝ := fun j => (((aux_sym_7584 (fun j => a.1 (.inl j)) ⟨0, M0⟩ j : Fin M) : ℕ) : ℝ) / M
  let W : Fin M → aux_sym_2711 (g + 1) := fun β => Pi.single (last g) (2 * Real.pi * I * ((β : ℕ) / M))
  let y : Fin M → ℂ := fun β => ex (-(K * ((β : ℕ) / M))) / M
  let F : aux_sym_2711 (g + 1) → ℂ := fun u => aux_sym_6281 (a.2.1.map Fin.castSucc) u * aux_sym_6281 (a.2.2.map Fin.castSucc) u * aux_sym_3994 0 u
  let G : aux_sym_2711 (g + 1) → ℂ := fun u => ∑ β, y β * (F u * aux_sym_3994 (W β) u)
  have aux_sym_410 : ∀ β, AuxNs790 fun u => F u * aux_sym_3994 (W β) u := fun β =>
    aux_lem_23421 aux_sym_7527 (aux_lem_23421 aux_sym_7527 (aux_lem_23421 aux_sym_7527 (of_option_lem_39 aux_sym_7527 _) (of_option_lem_39 aux_sym_7527 _)) (aux_lem_20040 aux_sym_7527 _)) (aux_lem_20040 aux_sym_7527 _)
  have aux_sym_987 : AuxNs790 G := sum_mem_of_complex_finset_lem_16 aux_sym_7527 _ fun β => aux_lem_23421 aux_sym_7527 (of_complex_lem_737 aux_sym_7527 _) (aux_sym_410 β)
  have hA : A (last g) = 0 := by simp only [A, aux_eq_lem_11137, Nat.cast_zero, neg_zero, zero_div]
  have hB : B (last g) = 0 := by simp only [B, aux_eq_lem_11137, Nat.cast_zero, zero_div]
  have hT : ∀ β, ∃ p, ∀ v, aux_sym_3296 M (D β) F v = ex p * aux_sym_10448 1 A B (fun u => F u * aux_sym_3994 (W β) u) v := fun β =>
    ⟨_, fun v => congrArg _ (eq_of_complex_lem_558 1 A (fun j => by
      induction j using Fin.lastCases
      · simp [D, B, W, aux_eq_lem_11137]
      · simp [D, B, W, aux_eq_lem_12878]) F v)⟩
  choose p hp using hT
  let a₀ : Fin g → ℝ := fun j => -((a.1 (.inr j) : ℕ) : ℝ) / M
  let b₀ : Fin g → ℝ := fun j => ((a.1 (.inl j) : ℕ) : ℝ) / M
  have ha : ∀ i, A i.castSucc = a₀ i := fun i => by simp only [A, a₀, aux_eq_lem_12878]
  have hb : ∀ i, B i.castSucc = b₀ i := fun i => by simp only [B, b₀, aux_eq_lem_12878]
  obtain ⟨κ, hκ⟩ : ∃ κ, ∀ F v, aux_sym_3296 M a.1 F v = κ * aux_sym_10448 1 a₀ b₀ F v := ⟨_, fun _ _ => rfl⟩
  obtain ⟨c, -, hc⟩ := aux_lem_307 (κ := aux_sym_5412 (g + 1) M) (fun β => (D β, a.2.1.map Fin.castSucc, a.2.2.map Fin.castSucc))
    fun β => κ * y β * ex (-p β)
  have ch : ∀ (u : aux_sym_2711 (g + 1)) (m : ℤ), u (last g) = (1 : ℕ) * m →
      G u = F u * ((∑ β : Fin M, ex ((m - K : ℤ) * ((β : ℕ) / M))) / M) := fun u m h => by
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [y, W, aux_sym_3994, ex, dotProduct_single, h]
    rw [mul_left_comm, div_mul_eq_mul_div, ← exp_add]
    congr 3
    push_cast; ring
  have hG : ∀ n, G (aux_sym_3836 (aux_sym_10153 1 A n)) ≠ 0 → n (last g) = K ∨ (K : ℤ) ^ 2 < n (last g) ^ 2 := fun n h =>
    aux_sym_10411 hK (by_contra fun d => h (by rw [ch _ _ (aux_eq_lem_16533 hA n), sum_lem_140 M0 d, zero_div, mul_zero]))
  have hF : ∀ u : aux_sym_2711 (g + 1), u (last g) = (1 : ℕ) * (K : ℤ) →
      G u = (fun u => aux_sym_6281 a.2.1 u * aux_sym_6281 a.2.2 u) fun i => u i.castSucc := fun u h => by
    rw [ch u K h]
    simp [F, aux_eq_lem_11206, aux_sym_3994, aux_eq_lem_5043, M0.ne']
  have h0 : ∀ {g} (v : complexDef_360 g), aux_sym_8380 M v = aux_sym_10448 (M / 2) 0 0 1 v := fun v => by
    rw [aux_sym_3620.P.aux_sym_8380, aux_sym_4578]; congr 1 <;> funext j <;> simp
  have h_step_41509 : ∀ n, (1 : aux_sym_2711 (g + 1) → ℂ) (aux_sym_3836 (aux_sym_10153 (M / 2) 0 n)) ≠ 0 → n (last g) = 0 ∨ (0 : ℤ) ^ 2 < n (last g) ^ 2 :=
    fun n _ => (eq_or_ne _ 0).imp_right fun e => by rw [zero_pow two_ne_zero]; positivity
  refine ⟨fun q => κ * AuxNs30 1 A B G K (q.1, q.2) / AuxNs30 (M / 2) 0 0 1 0 (q.1, q.2), c, fun τ z w => ⟨?_, fun l hl => ?_⟩⟩
  · rintro hτ ⟨l, hl⟩
    have d0 : AuxNs30 (M / 2) 0 0 1 0 (aux_sym_4565 τ z w, 0) = aux_sym_8380 M τ := by
      rw [aux_lem_18550 aux_sym_7063 rfl 0 h_step_41509 τ z w M2 rfl (a := 0) (b := 0) (fun _ => rfl) (fun _ => rfl) (F := 1) fun _ _ => rfl, h0]
      simp only [Int.cast_zero, mul_zero, zero_smul, zero_pow two_ne_zero, zero_mul, zero_div, aux_eq_lem_5043, one_mul, aux_sym_3994,
        dotProduct_zero, exp_zero, mul_one]
    have cd : ContDiffAt ℂ 1 (fun q => κ * AuxNs30 1 A B G K q / AuxNs30 (M / 2) 0 0 1 0 q) (aux_sym_4565 τ z w, 0) :=
      (contDiffAt_const.mul (complex_lem_103 aux_sym_7063 hA B hG τ z w qs one_pos aux_sym_987 hl)).div
        (complex_lem_103 aux_sym_7063 rfl 0 h_step_41509 τ z w qs M2 (complex_lem_246 aux_sym_7527) hl) (d0 ▸ aux_ne_zero_lem_332 aux_sym_4847 hg hτ 0)
    refine ⟨ContDiffAt.comp (f := fun q : complexDef_360 (g + 1) × ℝ => (q.1, (q.2 : ℂ))) (aux_sym_4565 τ z w, 0) (cd.restrict_scalars ℝ)
      (contDiff_fst.prodMk (ofRealCLM.contDiff.comp contDiff_snd)).contDiffAt, ?_⟩
    simp only [ofReal_zero]
    rw [d0, aux_lem_18550 aux_sym_7063 hA B hG τ z w one_pos hB ha hb (F := fun u => aux_sym_6281 a.2.1 u * aux_sym_6281 a.2.2 u) hF, aux_sym_1403, hκ]
    simp only [Nat.cast_one, one_mul, Int.cast_natCast]
    ring
  · beta_reduce
    rw [aux_lem_21553 aux_sym_7063 hA B hG, aux_lem_21553 aux_sym_7063 rfl 0 h_step_41509, ← h0, hc,
      AuxNs1027.aux_sym_39 aux_sym_7527 ((aux_sym_7527 (g + 1)).2.2.2.2.2.2.1 1 A B one_pos) hl Finset.univ y aux_sym_410]
    simp only [Int.cast_zero, mul_zero, zero_pow two_ne_zero, Real.exp_zero, ofReal_one, Nat.cast_one, one_mul,
      Int.cast_natCast, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun β _ => ?_
    have e : ex (-p β) * ex (p β) = 1 := by rw [← aux_lem_32162, neg_add_cancel, aux_eq_lem_5043]
    rw [aux_sym_1403, show aux_sym_3296 M _ _ _ = _ from hp β _]
    linear_combination (-(Real.exp (Real.pi * l * K ^ 2) * κ * y β *
      aux_sym_10448 1 A B (fun u => F u * aux_sym_3994 (W β) u) (aux_sym_4565 τ z (w + l * I)) / aux_sym_8380 M (aux_sym_4565 τ z (w + l * I))) : ℂ) * e

end AuxNs893.C.AuxNs3054
