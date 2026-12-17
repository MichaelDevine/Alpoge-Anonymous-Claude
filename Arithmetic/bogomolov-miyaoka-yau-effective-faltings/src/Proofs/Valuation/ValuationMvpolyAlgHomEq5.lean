import Proofs.Derivation.DerivationSubalgebraComplex
import Proofs.Galois.GaloisMvpolyRingHom2

noncomputable section

open Metric Set

namespace aux_sym_5167.aux_sym_7962.Cone
open aux_sym_279
open AuxNs5459 (AuxStruct22 aux_sym_1914)

section Values
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {R : Subalgebra k K}

private lemma aux_sym_6400 {s : K} (hs : s ∈ R) (φ : aux_sym_7939 R) : φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ := by
  simp [aux_sym_7939.val, hs]

private lemma aux_lem_585 {s t : K} (hs : s ∈ R) (ht : t ∈ R) (φ : aux_sym_7939 R) :
    φ.val (s * t) = φ.val s * φ.val t := by
  rw [aux_sym_6400 hs, aux_sym_6400 ht, aux_sym_6400 (R.mul_mem hs ht)]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma aux_lem_531 {s : K} (hs : s ∈ R) (e : ℕ) (φ : aux_sym_7939 R) : φ.val (s ^ e) = φ.val s ^ e := by
  rw [aux_sym_6400 hs, aux_sym_6400 (R.pow_mem hs e)]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ e

private lemma aux_lem_319 (φ : aux_sym_7939 R) : φ.val (1 : K) = 1 := by
  rw [aux_sym_6400 R.one_mem]
  exact map_one (show R →ₐ[k] ℂ from φ)

private lemma aux_lem_253 {s : K} (hs : s ∈ R) (hi : s⁻¹ ∈ R) (aux_sym_8036 : s ≠ 0) (φ : aux_sym_7939 R) : φ.val s ≠ 0 := by
  intro h0
  have h1 := aux_lem_585 hs hi φ
  rw [mul_inv_cancel₀ aux_sym_8036, aux_lem_319, h0, zero_mul] at h1
  exact one_ne_zero h1

end Values

section Growth
variable {n : ℕ}

private lemma le_of_complex_lem_64 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ aux_sym_1914 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma norm_eval_le_lem (P : MvPolynomial (Fin n) ℂ) :
    ∃ C : ℝ, ∀ ξ : AuxStruct22 n, ‖MvPolynomial.eval ξ P‖ ≤ C * (1 + aux_sym_1914 ξ) ^ P.totalDegree := by
  refine ⟨∑ s ∈ P.support, ‖P.coeff s‖, fun ξ => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + aux_sym_1914 ξ := le_add_of_nonneg_right (le_of_complex_lem_64 ξ)
  have hξ : ∀ i, ‖ξ i‖ ≤ 1 + aux_sym_1914 ξ := by
    intro i
    have h2 : ‖ξ i‖ ^ 2 ≤ aux_sym_1914 ξ :=
      Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [sq_nonneg (‖ξ i‖ - 1), norm_nonneg (ξ i)]
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖ξ i ^ s i‖ ≤ ∏ i, (1 + aux_sym_1914 ξ) ^ s i := by
        gcongr with i
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hξ i) _
    _ = (1 + aux_sym_1914 ξ) ^ (∑ i, s i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + aux_sym_1914 ξ) ^ P.totalDegree := by
        refine pow_le_pow_right₀ h1 ?_
        have := MvPolynomial.le_totalDegree hs
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

private lemma of_complex_norm_lem_17 {X ι : Type} [TopologicalSpace X] [Fintype ι] (U : aux_sym_2191 X n)
    (g : ι → X → ℂ) (f : X → ℂ) (m : ℕ) (C : ℝ) (hg : ∀ i, U.AuxNs3221 (g i)) (hf : U.aux_sym_8435 f)
    (h : ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * aux_sym_1914 (fun i => g i x) ^ m) : U.AuxNs3221 f := by
  refine ⟨hf, ?_⟩
  obtain ⟨K, hK⟩ := norm_eval_le_lem U.Δ
  choose a C' hC' using fun i => (hg i).2
  set D := U.Δ.totalDegree
  set A := ∑ i, a i
  have hP : ∀ x : X, (1 : ℝ) ≤ 1 + aux_sym_1914 (U.p x) := fun x => le_add_of_nonneg_right (le_of_complex_lem_64 _)
  have h_step_11414 : ∀ i, ∀ x ∈ U.Ω, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖g i x‖ ≤
      (max K 0 ^ (A - a i) * max (C' i) 0) * (1 + aux_sym_1914 (U.p x)) ^ (A * (D + 1)) := by
    intro i x hx
    have hai : a i ≤ A := Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
    have hQ : (0 : ℝ) ≤ 1 + aux_sym_1914 (U.p x) := zero_le_one.trans (hP x)
    have hΔ : ‖MvPolynomial.eval (U.p x) U.Δ‖ ≤ max K 0 * (1 + aux_sym_1914 (U.p x)) ^ (D + 1) :=
      calc _ ≤ K * (1 + aux_sym_1914 (U.p x)) ^ D := hK _
        _ ≤ max K 0 * (1 + aux_sym_1914 (U.p x)) ^ D := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hQ _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hP x) (Nat.le_succ _)) (le_max_right _ _)
    have hgi : ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a i * ‖g i x‖ ≤
        max (C' i) 0 * (1 + aux_sym_1914 (U.p x)) ^ (a i * (D + 1)) :=
      (hC' i x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hQ _))
    calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖g i x‖
        = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (A - a i) * (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a i * ‖g i x‖) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hai]
      _ ≤ (max K 0 * (1 + aux_sym_1914 (U.p x)) ^ (D + 1)) ^ (A - a i) *
            (max (C' i) 0 * (1 + aux_sym_1914 (U.p x)) ^ (a i * (D + 1))) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hΔ _) hgi (by positivity)
            (pow_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg hQ _)) _)
      _ = _ := by
          rw [mul_pow, ← pow_mul, mul_mul_mul_comm, ← pow_add]
          congr 2
          rw [mul_comm (D + 1), ← add_mul, Nat.sub_add_cancel hai]
  set S := ∑ i, (max K 0 ^ (A - a i) * max (C' i) 0) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum : ∀ x ∈ U.Ω, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A) * aux_sym_1914 (fun i => g i x) ≤
      S * (1 + aux_sym_1914 (U.p x)) ^ (2 * (A * (D + 1))) := by
    intro x hx
    rw [show aux_sym_1914 (fun i => g i x) = ∑ i, ‖g i x‖ ^ 2 from rfl, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A) * ‖g i x‖ ^ 2
        = (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖g i x‖) ^ 2 := by ring
      _ ≤ ((max K 0 ^ (A - a i) * max (C' i) 0) * (1 + aux_sym_1914 (U.p x)) ^ (A * (D + 1))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (h_step_11414 i x hx) 2
      _ = _ := by ring
  refine ⟨A * m, Real.sqrt (max C 0 * S ^ m), fun x hx => ?_⟩
  have hQ : (0 : ℝ) ≤ 1 + aux_sym_1914 (U.p x) := zero_le_one.trans (hP x)
  have hM : 0 ≤ max C 0 * S ^ m := mul_nonneg (le_max_right _ _) (pow_nonneg hS _)
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]
  calc (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (A * m) * ‖f x‖) ^ 2
      = (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A)) ^ m * ‖f x‖ ^ 2 := by ring
    _ ≤ (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A)) ^ m * (max C 0 * aux_sym_1914 (fun i => g i x) ^ m) :=
        mul_le_mul_of_nonneg_left ((h x hx).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (le_of_complex_lem_64 _) _))) (by positivity)
    _ = max C 0 * (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A) * aux_sym_1914 (fun i => g i x)) ^ m := by ring
    _ ≤ max C 0 * (S * (1 + aux_sym_1914 (U.p x)) ^ (2 * (A * (D + 1)))) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by positivity) (le_of_complex_lem_64 _))
          (hsum x hx) m) (le_max_right _ _)
    _ = _ := by rw [mul_pow (Real.sqrt _), Real.sq_sqrt hM]; ring

end Growth

private lemma card_sum_le_lem_35 {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (m : ℕ) : (∑ i, x i) ^ m ≤ (Fintype.card ι : ℝ) ^ m * ∑ i, x i ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [pow_zero, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast Fintype.card_pos
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hm
  rw [zero_add]
  have h1 := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (fun i _ => hx i) j
  rw [Finset.card_univ] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => pow_nonneg (hx i) _))
  exact pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos) (Nat.le_succ j)

private lemma eq_of_complex_lem_554 {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → ℂ) (b : κ → ℂ) :
    aux_sym_1914 (fun p : ι × κ => a p.1 * b p.2) = aux_sym_1914 a * aux_sym_1914 b := by
  simp only [aux_sym_1914, Fintype.sum_prod_type, norm_mul, mul_pow, Finset.sum_mul_sum]

private lemma eq_of_complex_lem_898 {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → ℂ) (b : κ → ℂ)
    (d : μ → ℂ) : aux_sym_1914 (fun p : ι × κ × μ => a p.1 * (b p.2.1 * d p.2.2)) = aux_sym_1914 a * (aux_sym_1914 b * aux_sym_1914 d) := by
  have h := eq_of_complex_lem_554 a (fun q : κ × μ => b q.1 * d q.2)
  rw [eq_of_complex_lem_554 b d] at h
  exact h

private lemma exp_log_eq_lem_14 {V X₀ X₁ X₄ Q : ℝ} (hV : 0 < V) (h₀ : 0 < X₀) (h₁ : 0 < X₁) (h₄ : 0 < X₄)
    (hQ : 0 < Q) (c M j e r : ℕ) :
    Real.exp ((M : ℝ) * (Real.log V - c * Real.log Q) - j * (Real.log X₀ - Real.log X₁) - e * Real.log X₄ +
      r * Real.log (1 + X₄)) * (X₀ ^ j * X₄ ^ e * Q ^ (c * M)) = V ^ M * X₁ ^ j * (1 + X₄) ^ r := by
  have h_step_24143 : 0 < 1 + X₄ := by linarith
  have key : (M : ℝ) * (Real.log V - c * Real.log Q) - j * (Real.log X₀ - Real.log X₁) - e * Real.log X₄ +
      r * Real.log (1 + X₄) =
        Real.log (V ^ M * X₁ ^ j * (1 + X₄) ^ r) - Real.log (X₀ ^ j * X₄ ^ e * Q ^ (c * M)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]
    push_cast
    ring
  rw [key, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  exact div_mul_cancel₀ _ (by positivity)

section Values
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {R : Subalgebra k K}

private lemma aux_lt_lem_411 {ι : Type} [Fintype ι] (g : ι → K) (i : ι) (hg : g i ∈ R) (hi : (g i)⁻¹ ∈ R)
    (aux_sym_8036 : g i ≠ 0) (φ : aux_sym_7939 R) : 0 < aux_sym_1914 (φ.aux_sym_317 g) := by
  have h1 := Finset.single_le_sum (f := fun j => ‖φ.aux_sym_317 g j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  refine lt_of_lt_of_le ?_ h1
  have := aux_lem_253 hg hi aux_sym_8036 φ
  simp only [aux_sym_7939.aux_sym_317]
  positivity

private lemma norm_le_lem_151 {ι : Type} [Fintype ι] (g : ι → K) (i : ι) (φ : aux_sym_7939 R) :
    ‖φ.val (g i)‖ ^ 2 ≤ aux_sym_1914 (φ.aux_sym_317 g) :=
  Finset.single_le_sum (f := fun j => ‖φ.aux_sym_317 g j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

end Values

theorem aux_lem_13369 : auxDef_4255 := by
  intro _ _ k K _ _ _ _ n c P A a aux_sym_4565 R U h_step_34073 h_step_3722 h_step_45800 _ h_step_17833 h_step_25227 h_step_38824 _ M j e r hex
  obtain ⟨h, ⟨h_step_52819, aux_sym_6647, C, hC⟩, aux_sym_8036⟩ := hex
  have hw : ∀ i, A.w i ∈ R := h_step_17833.1
  have hσ : ∀ b, A.σ b ∈ R := fun b => hw _
  have h_step_35653 : ∀ b, A.ring b ≤ R := fun b => Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    show A.w i / A.σ b ∈ R
    rw [div_eq_mul_inv]
    exact R.mul_mem (hw i) (h_step_17833.2.2 b).1)
  have hz : ∀ b i, A.z b i ∈ R := fun b i => h_step_35653 b ((A.aux_sym_7565 b).2.mem i).1
  have h_step_7725 : ∀ b, AuxNs225 (a b) (A.z b) ∈ R ∧ (AuxNs225 (a b) (A.z b))⁻¹ ∈ R := by
    intro b
    refine ⟨R.prod_mem fun i _ => hz b i, ?_⟩
    rw [AuxNs225, ← Finset.prod_inv_distrib]
    exact R.prod_mem fun i _ => (h_step_17833.2.2 b).2.2.2 i
  have hL : ∀ b, auxDef_8304 A a b ∈ R ∧ (auxDef_8304 A a b)⁻¹ ∈ R := by
    intro b
    have h1 := h_step_17833.2.2 b
    refine ⟨?_, ?_⟩
    · show A.aux_sym_10069 b / AuxNs225 (a b) (A.z b) ∈ R
      rw [div_eq_mul_inv]
      exact R.mul_mem h1.2.1 (h_step_7725 b).2
    · show (A.aux_sym_10069 b / AuxNs225 (a b) (A.z b))⁻¹ ∈ R
      rw [inv_div, div_eq_mul_inv]
      exact R.mul_mem (h_step_7725 b).1 h1.2.2.1
  set V : Fin A.N → K := fun b => A.σ b ^ c * auxDef_8304 A a b with h_step_49860
  have hS : ∀ b, V b ∈ R ∧ (V b)⁻¹ ∈ R ∧ V b ≠ 0 := by
    intro b
    refine ⟨R.mul_mem (R.pow_mem (hσ b) c) (hL b).1, ?_, mul_ne_zero (pow_ne_zero _ (A.ne b)) (h_step_45800 b).1⟩
    show (A.σ b ^ c * auxDef_8304 A a b)⁻¹ ∈ R
    rw [mul_inv, ← inv_pow]
    exact R.mul_mem (R.pow_mem (h_step_17833.2.2 b).1 c) (hL b).2
  set W : Fin (P.len + 1) → K := Fin.cons 1 (P.w 4) with h_step_33335
  have aux_sym_7253 : ∀ p, W p ∈ R := by
    intro p
    rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨p, rfl⟩
    · simp [W]
    · simpa [W] using (h_step_25227 4 p).1
  obtain ⟨b₀, -⟩ := h_step_3722.1 ⊤ (fun _ => ValuationSubring.mem_top _)
  have hN : Nonempty (Fin A.N) := ⟨b₀⟩
  have hlen : Nonempty (Fin P.len) := ⟨aux_sym_4565 b₀ 0⟩
  have hu : ∀ φ : aux_sym_7939 R, aux_sym_1914 (φ.aux_sym_317 (A.w ∘ A.o)) = 1 + aux_sym_1914 (U.p φ) := by
    intro φ
    rw [h_step_38824.proj]
    simp only [aux_sym_1914, aux_sym_7939.aux_sym_317, Fin.sum_univ_succ, Function.comp_apply, A.one, aux_lem_319, norm_one, one_pow]
    rfl
  have hP : ∀ φ : aux_sym_7939 R, 0 < 1 + aux_sym_1914 (U.p φ) := fun φ =>
    add_pos_of_pos_of_nonneg one_pos (le_of_complex_lem_64 _)
  have hW : ∀ φ : aux_sym_7939 R, aux_sym_1914 (φ.aux_sym_317 W) = 1 + aux_sym_1914 (φ.aux_sym_317 (P.w 4)) := by
    intro φ
    simp only [aux_sym_1914, aux_sym_7939.aux_sym_317, W, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, aux_lem_319, norm_one, one_pow]
  have hV : ∀ φ : aux_sym_7939 R, 0 < aux_sym_1914 (φ.aux_sym_317 V) := fun φ => aux_lt_lem_411 V b₀ (hS b₀).1 (hS b₀).2.1 (hS b₀).2.2 φ
  have hpos : ∀ i (φ : aux_sym_7939 R), 0 < aux_sym_1914 (φ.aux_sym_317 (P.w i)) := fun i φ =>
    aux_lt_lem_411 _ (aux_sym_4565 b₀ i) (h_step_25227 i _).1 (h_step_25227 i _).2 ((h_step_34073 b₀).1 i).1 φ
  obtain ⟨h_step_6600, h_step_12573, h_step_23448⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ (φ : aux_sym_7939 R) b,
      ‖φ.val (A.σ b)‖ ^ 2 ≤ B * (1 + aux_sym_1914 (U.p φ)) := by
    have := fun b => h_step_38824.aux_sym_5639 (Fin (n + 1)) (A.w ∘ A.o) (A.σ b) (fun i => hw _) (hσ b) (A.dom (A.s b)).1
    choose B hB using this
    refine ⟨∑ b, max (B b) 0, Finset.sum_nonneg fun _ _ => le_max_right _ _, fun φ b => ?_⟩
    have hP0 := (hP φ).le
    calc ‖φ.val (A.σ b)‖ ^ 2 ≤ B b * (1 + aux_sym_1914 (U.p φ)) := by rw [← hu]; exact hB b φ
      _ ≤ max (B b) 0 * (1 + aux_sym_1914 (U.p φ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hP0
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun b => max (B b) 0) (fun  b _ => le_max_right (B b) 0)
            (Finset.mem_univ b)) hP0
  have aux_sym_4200 : ∀ φ : aux_sym_7939 R, Real.exp (target A P a U c M j e r φ) *
      (aux_sym_1914 (φ.aux_sym_317 (P.w 0)) ^ j * aux_sym_1914 (φ.aux_sym_317 (P.w 4)) ^ e * (1 + aux_sym_1914 (U.p φ)) ^ (c * M)) =
        aux_sym_1914 (φ.aux_sym_317 V) ^ M * aux_sym_1914 (φ.aux_sym_317 (P.w 1)) ^ j * (1 + aux_sym_1914 (φ.aux_sym_317 (P.w 4))) ^ r := by
    intro φ
    have := exp_log_eq_lem_14 (hV φ) (hpos 0 φ) (hpos 1 φ) (hpos 4 φ) (hP φ) c M j e r
    simp only [target, aux_decl_386, AuxNs28.aux_decl_202, AuxNs28.aux_sym_7269, aux_sym_2191.α, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at this ⊢
    exact this
  have h_step_7688 : ∀ φ ∈ U.Ω, ‖h φ‖ ^ 2 *
      (aux_sym_1914 (φ.aux_sym_317 (P.w 0)) ^ j * aux_sym_1914 (φ.aux_sym_317 (P.w 4)) ^ e * (1 + aux_sym_1914 (U.p φ)) ^ (c * M)) ≤
        max C 0 * (aux_sym_1914 (φ.aux_sym_317 V) ^ M * aux_sym_1914 (φ.aux_sym_317 (P.w 1)) ^ j * (1 + aux_sym_1914 (φ.aux_sym_317 (P.w 4))) ^ r) := by
    intro φ hφ
    rw [← aux_sym_4200 φ, ← mul_assoc (max C 0)]
    refine mul_le_mul_of_nonneg_right ((hC φ hφ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) ?_
    exact mul_nonneg (mul_nonneg (pow_nonneg (hpos 0 φ).le _) (pow_nonneg (hpos 4 φ).le _))
      (pow_nonneg (hP φ).le _)
  set u : K := P.w 0 (aux_sym_4565 b₀ 0) ^ j * P.w 4 (aux_sym_4565 b₀ 4) ^ e with h_step_37092
  have h_step_1129 : u ∈ R := R.mul_mem (R.pow_mem (h_step_25227 0 _).1 _) (R.pow_mem (h_step_25227 4 _).1 _)
  have h_step_2779 : u⁻¹ ∈ R := by
    rw [h_step_37092, mul_inv, ← inv_pow, ← inv_pow]
    exact R.mul_mem (R.pow_mem (h_step_25227 0 _).2 _) (R.pow_mem (h_step_25227 4 _).2 _)
  have hu0 : u ≠ 0 := mul_ne_zero (pow_ne_zero _ ((h_step_34073 b₀).1 0).1) (pow_ne_zero _ ((h_step_34073 b₀).1 4).1)
  set G : Fin A.N ⊕ Fin P.len ⊕ Fin (P.len + 1) ⊕ Unit → K :=
    Sum.elim V (Sum.elim (P.w 1) (Sum.elim W fun _ => u⁻¹)) with h_step_15761
  have h_step_54421 : ∀ i, G i ∈ R := by
    rintro (b | p | p | -)
    · exact (hS b).1
    · exact (h_step_25227 1 p).1
    · exact aux_sym_7253 p
    · exact h_step_2779
  have h_step_26399 : ∀ φ : aux_sym_7939 R, aux_sym_1914 (fun i => φ.val (G i)) =
      aux_sym_1914 (φ.aux_sym_317 V) + (aux_sym_1914 (φ.aux_sym_317 (P.w 1)) + (aux_sym_1914 (φ.aux_sym_317 W) + ‖φ.val u⁻¹‖ ^ 2)) := by
    intro φ
    simp only [aux_sym_1914, Fintype.sum_sum_type, G, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton, aux_sym_7939.aux_sym_317]
  have h_step_41776 : U.AuxNs3221 h := by
    refine of_complex_norm_lem_17 U (fun i φ => φ.val (G i)) h (M + j + r + 1) (max C 0)
      (fun i => h_step_38824.aux_sym_11016 _ (h_step_54421 i)) h_step_52819 (fun φ hφ => ?_)
    set S := aux_sym_1914 (fun i => φ.val (G i))
    have hS0 : 0 ≤ S := le_of_complex_lem_64 _
    have hn1 := le_of_complex_lem_64 (φ.aux_sym_317 V)
    have hn2 := le_of_complex_lem_64 (φ.aux_sym_317 (P.w 1))
    have hn3 := le_of_complex_lem_64 (φ.aux_sym_317 W)
    have h_step_29335 : 0 ≤ ‖φ.val u⁻¹‖ ^ 2 := sq_nonneg _
    have hsum := h_step_26399 φ
    have h_step_20369 : aux_sym_1914 (φ.aux_sym_317 V) ≤ S := by linarith
    have h_step_46688 : aux_sym_1914 (φ.aux_sym_317 (P.w 1)) ≤ S := by linarith
    have h_step_18403 : 1 + aux_sym_1914 (φ.aux_sym_317 (P.w 4)) ≤ S := by rw [← hW φ]; linarith
    have hiS : ‖φ.val u⁻¹‖ ^ 2 ≤ S := by linarith
    have h_step_22072 : ‖φ.val u‖ ^ 2 * ‖φ.val u⁻¹‖ ^ 2 = 1 := by
      rw [← mul_pow, ← norm_mul, ← aux_lem_585 h_step_1129 h_step_2779, mul_inv_cancel₀ hu0, aux_lem_319, norm_one, one_pow]
    have h_step_21538 : ‖h φ‖ ^ 2 * ‖φ.val u‖ ^ 2 ≤
        max C 0 * (aux_sym_1914 (φ.aux_sym_317 V) ^ M * aux_sym_1914 (φ.aux_sym_317 (P.w 1)) ^ j * (1 + aux_sym_1914 (φ.aux_sym_317 (P.w 4))) ^ r) := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (h_step_7688 φ hφ)
      have aux_sym_1515 : ‖φ.val u‖ ^ 2 = (‖φ.val (P.w 0 (aux_sym_4565 b₀ 0))‖ ^ 2) ^ j * (‖φ.val (P.w 4 (aux_sym_4565 b₀ 4))‖ ^ 2) ^ e := by
        rw [h_step_37092, aux_lem_585 (R.pow_mem (h_step_25227 0 _).1 _) (R.pow_mem (h_step_25227 4 _).1 _), aux_lem_531 (h_step_25227 0 _).1,
          aux_lem_531 (h_step_25227 4 _).1, norm_mul, norm_pow, norm_pow]
        ring
      rw [aux_sym_1515]
      calc (‖φ.val (P.w 0 (aux_sym_4565 b₀ 0))‖ ^ 2) ^ j * (‖φ.val (P.w 4 (aux_sym_4565 b₀ 4))‖ ^ 2) ^ e
          ≤ aux_sym_1914 (φ.aux_sym_317 (P.w 0)) ^ j * aux_sym_1914 (φ.aux_sym_317 (P.w 4)) ^ e :=
            mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (norm_le_lem_151 _ _ φ) _)
              (pow_le_pow_left₀ (sq_nonneg _) (norm_le_lem_151 _ _ φ) _) (pow_nonneg (sq_nonneg _) _)
              (pow_nonneg (hpos 0 φ).le _)
        _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (pow_nonneg (hpos 0 φ).le _) (pow_nonneg (hpos 4 φ).le _))
            (one_le_pow₀ (le_add_of_nonneg_right (le_of_complex_lem_64 _)))
    calc ‖h φ‖ ^ 2 = ‖h φ‖ ^ 2 * ‖φ.val u‖ ^ 2 * ‖φ.val u⁻¹‖ ^ 2 := by rw [mul_assoc, h_step_22072, mul_one]
      _ ≤ max C 0 * (aux_sym_1914 (φ.aux_sym_317 V) ^ M * aux_sym_1914 (φ.aux_sym_317 (P.w 1)) ^ j * (1 + aux_sym_1914 (φ.aux_sym_317 (P.w 4))) ^ r) *
          ‖φ.val u⁻¹‖ ^ 2 := mul_le_mul_of_nonneg_right h_step_21538 h_step_29335
      _ ≤ max C 0 * (S ^ M * S ^ j * S ^ r) * S := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul
            (pow_le_pow_left₀ hn1 h_step_20369 _) (pow_le_pow_left₀ hn2 h_step_46688 _) (pow_nonneg hn2 _) (pow_nonneg hS0 _))
            (pow_le_pow_left₀ (by linarith [le_of_complex_lem_64 (φ.aux_sym_317          (P.w 4))]) h_step_18403 _)
            (pow_nonneg (by linarith [le_of_complex_lem_64 (φ.aux_sym_317 (P.w           4))]) _)
            (mul_nonneg (pow_nonneg hS0 _) (pow_nonneg hS0 _))) (le_max_right _ _)) hiS h_step_29335
            (mul_nonneg (le_max_right _ _) (by positivity))
      _ = max C 0 * S ^ (M + j + r + 1) := by ring
  have h_step_34586 : ∃ φ ∈ U.Ω, h φ ≠ 0 := by
    obtain ⟨φ, hφ⟩ : ∃ φ, h φ ≠ 0 := by
      by_contra H
      push Not at H
      exact aux_sym_8036 (funext H)
    exact ⟨φ, by_contra fun h' => hφ (aux_sym_6647 φ h'), hφ⟩
  obtain ⟨f, aux_sym_706, hf⟩ := h_step_38824.aux_sym_9318 h h_step_41776 h_step_34586
  refine ⟨f, aux_sym_706, fun O b hO B hB aux_sym_5852 l p => ?_⟩
  have hdom := hf (Fin A.N × Fin P.len × Fin (P.len + 1))
    (fun q => V q.1 ^ M * (P.w 1 q.2.1 ^ j * W q.2.2 ^ r)) (P.w 0 l ^ j * P.w 4 p ^ e * A.σ b ^ (c * M))
    (h_step_6600 ^ (c * M) * (max C 0 * (((Fintype.card (Fin A.N) : ℝ) ^ M) * (((Fintype.card (Fin P.len) : ℝ) ^ j) *
      ((Fintype.card (Fin (P.len + 1)) : ℝ) ^ r)))))
    (fun q => R.mul_mem (R.pow_mem (hS q.1).1 _) (R.mul_mem (R.pow_mem (h_step_25227 1 _).1 _) (R.pow_mem (aux_sym_7253 _) _)))
    (R.mul_mem (R.mul_mem (R.pow_mem (h_step_25227 0 l).1 _) (R.pow_mem (h_step_25227 4 p).1 _)) (R.pow_mem (hσ b) _))
    (fun φ hφ => ?_)
  · obtain ⟨⟨b', l', p'⟩, hi⟩ := hdom O (fun x => hO _ ((A.ring b).algebraMap_mem x))
    refine ⟨l', ?_⟩
    set v := O.valuation
    have h_step_19508 : v (A.σ b) ^ (c * M) ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 (A.ne b))
    have h_step_2030 : v (V b') ≤ v (V b) := by
      have ht := (O.valuation_le_one_iff _).2 (hO _ ((h_step_45800 b').2 b))
      have heq : V b' = (A.σ b' / A.σ b) ^ c * (auxDef_8304 A a b' / auxDef_8304 A a b) * V b := by
        have h_step_14704 := (h_step_45800 b).1
        have h_step_41279 : A.σ b ≠ 0 := A.ne b
        simp only [V, div_pow]
        field_simp
      rw [heq, map_mul]
      exact mul_le_of_le_one_left' ht
    have h_step_7449 : v (W p') ≤ B := by
      rcases Fin.eq_zero_or_eq_succ p' with rfl | ⟨p'', rfl⟩
      · simpa [W] using hB
      · simpa [W] using aux_sym_5852 p''
    have h2 : v (A.σ b) ^ (c * M) * v (P.w 0 l ^ j * P.w 4 p ^ e * f) ≤
        v (A.σ b) ^ (c * M) * (v (P.w 1 l') ^ j * B ^ r * v (auxDef_8304 A a b) ^ M) := by
      calc _ = v (f * (P.w 0 l ^ j * P.w 4 p ^ e * A.σ b ^ (c * M))) := by
            simp only [map_mul, map_pow]; ac_rfl
        _ ≤ _ := hi
        _ = v (V b') ^ M * (v (P.w 1 l') ^ j * v (W p') ^ r) := by simp only [map_mul, map_pow]
        _ ≤ v (V b) ^ M * (v (P.w 1 l') ^ j * B ^ r) :=
            mul_le_mul' (pow_le_pow_left' h_step_2030 M) (mul_le_mul' le_rfl (pow_le_pow_left' h_step_7449 r))
        _ = _ := by
            simp only [V, map_mul, map_pow]
            rw [mul_pow, ← pow_mul, mul_comm c M]
            simp only [mul_comm, mul_left_comm, mul_assoc]
    calc _ = (v (A.σ b) ^ (c * M))⁻¹ * (v (A.σ b) ^ (c * M) * v (P.w 0 l ^ j * P.w 4 p ^ e * f)) :=
          (inv_mul_cancel_left₀ h_step_19508 _).symm
      _ ≤ (v (A.σ b) ^ (c * M))⁻¹ * (v (A.σ b) ^ (c * M) * (v (P.w 1 l') ^ j * B ^ r * v (auxDef_8304 A a b) ^ M)) :=
          mul_le_mul' le_rfl h2
      _ = _ := inv_mul_cancel_left₀ h_step_19508 _
  have hg : aux_sym_1914 (φ.aux_sym_317 fun q : Fin A.N × Fin P.len × Fin (P.len + 1) => V q.1 ^ M * (P.w 1 q.2.1 ^ j * W q.2.2 ^ r)) =
      (∑ b, (‖φ.val (V b)‖ ^ 2) ^ M) * ((∑ l, (‖φ.val (P.w 1 l)‖ ^ 2) ^ j) * ∑ p, (‖φ.val (W p)‖ ^ 2) ^ r) := by
    have ev : (φ.aux_sym_317 fun q : Fin A.N × Fin P.len × Fin (P.len + 1) => V q.1 ^ M * (P.w 1 q.2.1 ^ j * W q.2.2 ^ r)) =
        fun q => φ.val (V q.1) ^ M * (φ.val (P.w 1 q.2.1) ^ j * φ.val (W q.2.2) ^ r) := by
      funext q
      simp only [aux_sym_7939.aux_sym_317]
      rw [aux_lem_585 (R.pow_mem (hS q.1).1 _) (R.mul_mem (R.pow_mem (h_step_25227 1 _).1 _) (R.pow_mem (aux_sym_7253 _) _)),
        aux_lem_585 (R.pow_mem (h_step_25227 1 _).1 _) (R.pow_mem (aux_sym_7253 _) _), aux_lem_531 (hS q.1).1, aux_lem_531 (h_step_25227 1 _).1,
        aux_lem_531 (aux_sym_7253 _)]
    rw [ev, eq_of_complex_lem_898 (fun b => φ.val (V b) ^ M) (fun l => φ.val (P.w 1 l) ^ j) (fun p => φ.val (W p) ^ r)]
    simp only [aux_sym_1914, norm_pow]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have hV1 := card_sum_le_lem_35 (fun b : Fin A.N => ‖φ.val (V b)‖ ^ 2) (fun _ => sq_nonneg _) M
  have aux_sym_6200 := card_sum_le_lem_35 (fun l : Fin P.len => ‖φ.val (P.w 1 l)‖ ^ 2) (fun _ => sq_nonneg _) j
  have h_step_698 := card_sum_le_lem_35 (fun p : Fin (P.len + 1) => ‖φ.val (W p)‖ ^ 2) (fun _ => sq_nonneg _) r
  have aux_sym_10544 : aux_sym_1914 (φ.aux_sym_317 V) = ∑ b, ‖φ.val (V b)‖ ^ 2 := rfl
  have e1 : aux_sym_1914 (φ.aux_sym_317 (P.w 1)) = ∑ l, ‖φ.val (P.w 1 l)‖ ^ 2 := rfl
  have h_step_35953 : 1 + aux_sym_1914 (φ.aux_sym_317 (P.w 4)) = ∑ p, ‖φ.val (W p)‖ ^ 2 := (hW φ).symm
  have h_step_8519 : 0 ≤ ‖h φ‖ ^ 2 := sq_nonneg _
  have hs : ‖h φ * φ.val (P.w 0 l ^ j * P.w 4 p ^ e * A.σ b ^ (c * M))‖ ^ 2 =
      ‖h φ‖ ^ 2 * ((‖φ.val (P.w 0 l)‖ ^ 2) ^ j * (‖φ.val (P.w 4 p)‖ ^ 2) ^ e * (‖φ.val (A.σ b)‖ ^ 2) ^ (c * M)) := by
    rw [aux_lem_585 (R.mul_mem (R.pow_mem (h_step_25227 0 l).1 _) (R.pow_mem (h_step_25227 4 p).1 _)) (R.pow_mem (hσ b) _),
      aux_lem_585 (R.pow_mem (h_step_25227 0 l).1 _) (R.pow_mem (h_step_25227 4 p).1 _), aux_lem_531 (h_step_25227 0 l).1, aux_lem_531 (h_step_25227 4 p).1,
      aux_lem_531 (hσ b)]
    simp only [norm_mul, norm_pow]
    ring
  rw [hs, hg]
  have aux_sym_1930 := (hpos 0 φ).le
  have h_step_29335 := (hpos 4 φ).le
  calc ‖h φ‖ ^ 2 * ((‖φ.val (P.w 0 l)‖ ^ 2) ^ j * (‖φ.val (P.w 4 p)‖ ^ 2) ^ e * (‖φ.val (A.σ b)‖ ^ 2) ^ (c * M))
      ≤ ‖h φ‖ ^ 2 * (aux_sym_1914 (φ.aux_sym_317 (P.w 0)) ^ j * aux_sym_1914 (φ.aux_sym_317 (P.w 4)) ^ e * (h_step_6600 * (1 + aux_sym_1914 (U.p φ))) ^ (c * M)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul
          (pow_le_pow_left₀ (sq_nonneg _) (norm_le_lem_151 _ _ φ) _)
          (pow_le_pow_left₀ (sq_nonneg _) (norm_le_lem_151 _ _ φ) _) (pow_nonneg (sq_nonneg _) _)
          (pow_nonneg aux_sym_1930 _)) (pow_le_pow_left₀ (sq_nonneg _) (h_step_23448 φ b) _) (pow_nonneg (sq_nonneg _) _)
          (mul_nonneg (pow_nonneg aux_sym_1930 _) (pow_nonneg h_step_29335 _))) h_step_8519
    _ = h_step_6600 ^ (c * M) * (‖h φ‖ ^ 2 *
          (aux_sym_1914 (φ.aux_sym_317 (P.w 0)) ^ j * aux_sym_1914 (φ.aux_sym_317 (P.w 4)) ^ e * (1 + aux_sym_1914 (U.p φ)) ^ (c * M))) := by
        rw [mul_pow]; ring
    _ ≤ h_step_6600 ^ (c * M) * (max C 0 *
          (aux_sym_1914 (φ.aux_sym_317 V) ^ M * aux_sym_1914 (φ.aux_sym_317 (P.w 1)) ^ j * (1 + aux_sym_1914 (φ.aux_sym_317 (P.w 4))) ^ r)) :=
        mul_le_mul_of_nonneg_left (h_step_7688 φ hφ) (pow_nonneg h_step_12573 _)
    _ ≤ h_step_6600 ^ (c * M) * (max C 0 * (((Fintype.card (Fin A.N) : ℝ) ^ M * ∑ b, (‖φ.val (V b)‖ ^ 2) ^ M) *
          ((Fintype.card (Fin P.len) : ℝ) ^ j * ∑ l, (‖φ.val (P.w 1 l)‖ ^ 2) ^ j) *
          ((Fintype.card (Fin (P.len + 1)) : ℝ) ^ r * ∑ p, (‖φ.val (W p)‖ ^ 2) ^ r))) := by
        rw [aux_sym_10544, e1, h_step_35953]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)) (pow_nonneg h_step_12573 _)
        have hA : 0 ≤ ∑ b, ‖φ.val (V b)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hB' : 0 ≤ ∑ l, ‖φ.val (P.w 1 l)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hC' : 0 ≤ ∑ p, ‖φ.val (W p)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        exact mul_le_mul (mul_le_mul hV1 aux_sym_6200 (pow_nonneg hB' _) (le_trans (pow_nonneg hA _) hV1)) h_step_698
          (pow_nonneg hC' _) (mul_nonneg (le_trans (pow_nonneg hA _) hV1) (le_trans (pow_nonneg hB' _) aux_sym_6200))
    _ = _ := by ring

end aux_sym_5167.aux_sym_7962.Cone
