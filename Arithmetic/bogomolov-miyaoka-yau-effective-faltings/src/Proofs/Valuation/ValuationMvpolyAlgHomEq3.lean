import Proofs.General.AuxLemmas941

noncomputable section

open Metric Set

namespace aux_sym_5167.aux_sym_7962.aux_sym_279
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

private lemma card_sum_le_lem_35 {ι : Type} [Fintype ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) {m : ℕ}
    (hm : 0 < m) : (∑ i, x i) ^ m ≤ (Fintype.card ι : ℝ) ^ m * ∑ i, x i ^ m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hm
  rw [zero_add]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have h1 := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (fun i _ => hx i) j
  rw [Finset.card_univ] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => pow_nonneg (hx i) _))
  exact pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos) (Nat.le_succ j)

private lemma eq_of_complex_lem_554 {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → ℂ) (b : κ → ℂ) :
    aux_sym_1914 (fun p : ι × κ => a p.1 * b p.2) = aux_sym_1914 a * aux_sym_1914 b := by
  simp only [aux_sym_1914, Fintype.sum_prod_type, norm_mul, mul_pow, Finset.sum_mul_sum]

theorem aux_lem_2252 : auxDef_9441 := by
  intro _ _ _ _ k K _ _ _ _ n d c y A R U _ _ hy1 h_step_3722 h_step_17833 h_step_38824 q hq h_step_20461
  obtain ⟨k₀, hk₀, h, ⟨h_step_52819, aux_sym_6647, C, hC⟩, aux_sym_8036⟩ := h_step_20461
  set m := k₀ * q with hm
  have hm0 : 0 < m := Nat.mul_pos hk₀ hq
  have hw : ∀ i, A.w i ∈ R := h_step_17833.1
  have hyR : ∀ j, y j ∈ R := fun j => (h_step_17833.2.1 j).1
  have hσ : ∀ b, A.σ b ∈ R := fun b => hw _
  have h_step_35653 : ∀ b, A.ring b ≤ R := fun b => Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    show A.w i / A.σ b ∈ R
    rw [div_eq_mul_inv]
    exact R.mul_mem (hw i) (h_step_17833.2.2 b).1)
  have hz : ∀ b i, A.z b i ∈ R ∧ A.z b i ≠ 0 := fun b i =>
    ⟨h_step_35653 b ((A.aux_sym_7565 b).2.mem i).1, ((A.aux_sym_7565 b).2.mem i).2⟩
  have h_step_7725 : ∀ b, AuxNs225 (A.a b) (A.z b) ∈ R ∧ (AuxNs225 (A.a b) (A.z b))⁻¹ ∈ R ∧
      AuxNs225 (A.a b) (A.z b) ≠ 0 := by
    intro b
    refine ⟨R.prod_mem fun i _ => (hz b i).1, ?_, Finset.prod_ne_zero_iff.2 fun i _ => (hz b i).2⟩
    rw [AuxNs225, ← Finset.prod_inv_distrib]
    exact R.prod_mem fun i _ => (h_step_17833.2.2 b).2.2.2 i
  have hL : ∀ b, A.auxDef_8304 b ∈ R ∧ (A.auxDef_8304 b)⁻¹ ∈ R ∧ A.auxDef_8304 b ≠ 0 := by
    intro b
    have h1 := h_step_17833.2.2 b
    refine ⟨?_, ?_, div_ne_zero (h_step_3722.2 b).1 (h_step_7725 b).2.2⟩
    · show A.aux_sym_10069 b / AuxNs225 (A.a b) (A.z b) ∈ R
      rw [div_eq_mul_inv]
      exact R.mul_mem h1.2.1 (h_step_7725 b).2.1
    · show (A.aux_sym_10069 b / AuxNs225 (A.a b) (A.z b))⁻¹ ∈ R
      rw [inv_div, div_eq_mul_inv]
      exact R.mul_mem (h_step_7725 b).1 h1.2.2.1
  have hS : ∀ b, A.σ b ^ c * A.auxDef_8304 b ∈ R ∧ (A.σ b ^ c * A.auxDef_8304 b)⁻¹ ∈ R ∧
      A.σ b ^ c * A.auxDef_8304 b ≠ 0 := by
    intro b
    refine ⟨R.mul_mem (R.pow_mem (hσ b) c) (hL b).1, ?_, mul_ne_zero (pow_ne_zero _ (A.ne b)) (hL b).2.2⟩
    rw [mul_inv, ← inv_pow]
    exact R.mul_mem (R.pow_mem (h_step_17833.2.2 b).1 c) (hL b).2.1
  have hN : 0 < A.N := by
    obtain ⟨b, -⟩ := h_step_3722.1 ⊤ (fun _ => ValuationSubring.mem_top _)
    exact Fin.pos b
  have hu : ∀ φ : aux_sym_7939 R, aux_sym_1914 (φ.aux_sym_317 (A.w ∘ A.o)) = 1 + aux_sym_1914 (U.p φ) := by
    intro φ
    rw [h_step_38824.proj]
    simp only [aux_sym_1914, aux_sym_7939.aux_sym_317, Fin.sum_univ_succ, Function.comp_apply, A.one, aux_lem_319, norm_one, one_pow]
    rfl
  have hP : ∀ φ : aux_sym_7939 R, 1 ≤ 1 + aux_sym_1914 (U.p φ) := fun φ =>
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hY : ∀ φ : aux_sym_7939 R, 1 ≤ aux_sym_1914 (φ.aux_sym_317 y) := by
    intro φ
    have := Finset.single_le_sum (f := fun j => ‖φ.aux_sym_317 y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ 1)
    unfold aux_sym_1914
    simpa [aux_sym_7939.aux_sym_317, hy1, aux_lem_319] using this
  have hV : ∀ φ : aux_sym_7939 R, 0 < aux_sym_1914 (φ.aux_sym_317 fun b => A.σ b ^ c * A.auxDef_8304 b) := by
    intro φ
    have := Finset.single_le_sum (f := fun b => ‖φ.aux_sym_317 (fun b => A.σ b ^ c * A.auxDef_8304 b) b‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ ⟨0, hN⟩)
    refine lt_of_lt_of_le ?_ this
    have := aux_lem_253 (hS ⟨0, hN⟩).1 (hS ⟨0, hN⟩).2.1 (hS ⟨0, hN⟩).2.2 φ
    simp only [aux_sym_7939.aux_sym_317]
    positivity
  obtain ⟨h_step_6600, h_step_12573, h_step_23448⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ (φ : aux_sym_7939 R) b,
      ‖φ.val (A.σ b)‖ ^ 2 ≤ B * (1 + aux_sym_1914 (U.p φ)) := by
    have := fun b => h_step_38824.aux_sym_5639 (Fin (n + 1)) (A.w ∘ A.o) (A.σ b) (fun i => hw _) (hσ b) (A.dom (A.s b)).1
    choose B hB using this
    refine ⟨∑ b, max (B b) 0, Finset.sum_nonneg fun _ _ => le_max_right _ _, fun φ b => ?_⟩
    have hP : 0 ≤ 1 + aux_sym_1914 (U.p φ) := by rw [← hu]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc ‖φ.val (A.σ b)‖ ^ 2 ≤ B b * (1 + aux_sym_1914 (U.p φ)) := by rw [← hu]; exact hB b φ
      _ ≤ max (B b) 0 * (1 + aux_sym_1914 (U.p φ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hP
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun b => max (B b) 0) (fun  b _ => le_max_right (B b) 0)
            (Finset.mem_univ b)) hP
  have aux_sym_4200 : ∀ φ : aux_sym_7939 R, Real.exp (((k₀ : ℝ) • (A.aux_sym_257 U c - aux_sym_18 (aux_sym_7939.aux_sym_317 y) + (q : ℝ)⁻¹ • U.α) : aux_sym_7939 R → ℝ) φ) ^ q *
      (aux_sym_1914 (φ.aux_sym_317 y) ^ m * (1 + aux_sym_1914 (U.p φ)) ^ (c * m)) =
        aux_sym_1914 (φ.aux_sym_317 fun b => A.σ b ^ c * A.auxDef_8304 b) ^ m * (1 + aux_sym_1914 (U.p φ)) ^ k₀ := by
    intro φ
    have hP0 : 0 < 1 + aux_sym_1914 (U.p φ) := one_pos.trans_le (hP φ)
    have h_step_33655 : 0 < aux_sym_1914 (φ.aux_sym_317 y) := lt_of_lt_of_le one_pos (hY φ)
    rw [← Real.exp_log (hV φ), ← Real.exp_log h_step_33655, ← Real.exp_log hP0, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add]
    congr 1
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, AuxStruct20.aux_sym_257, aux_sym_18, aux_sym_2191.α, hm]
    have aux_sym_2439 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    push_cast
    field_simp
    ring
  have h_step_7688 : ∀ φ ∈ U.Ω, ‖h φ ^ q‖ ^ 2 * (aux_sym_1914 (φ.aux_sym_317 y) ^ m * (1 + aux_sym_1914 (U.p φ)) ^ (c * m)) ≤
      max C 0 ^ q * (aux_sym_1914 (φ.aux_sym_317 fun b => A.σ b ^ c * A.auxDef_8304 b) ^ m * (1 + aux_sym_1914 (U.p φ)) ^ k₀) := by
    intro φ hφ
    rw [← aux_sym_4200, ← mul_assoc (max C 0 ^ q), ← mul_pow]
    refine mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (pow_nonneg (zero_le_one.trans (hY φ)) _) (pow_nonneg (zero_le_one.trans (hP φ)) _))
    rw [norm_pow, ← pow_mul, mul_comm q 2, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) ((hC φ hφ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) q
  have h_step_41776 : U.AuxNs3221 fun φ => h φ ^ q := by
    refine of_complex_norm_lem_17 U
      (fun (p : Fin A.N × Fin (n + 1)) φ => φ.val (A.σ p.1 ^ c * A.auxDef_8304 p.1 * A.w (A.o p.2)))
      _ m (max C 0 ^ q) (fun p => h_step_38824.aux_sym_11016 _ (R.mul_mem (hS p.1).1 (hw _)))
      (fun O σ hσ' => (h_step_52819 O σ hσ').pow q) (fun φ hφ => ?_)
    have h_step_36865 : aux_sym_1914 (fun p : Fin A.N × Fin (n + 1) => φ.val (A.σ p.1 ^ c * A.auxDef_8304 p.1 * A.w (A.o p.2))) =
        aux_sym_1914 (φ.aux_sym_317 fun b => A.σ b ^ c * A.auxDef_8304 b) * (1 + aux_sym_1914 (U.p φ)) := by
      rw [← hu, ← eq_of_complex_lem_554]
      congr 1
      funext p
      exact aux_lem_585 (hS p.1).1 (hw _) φ
    rw [h_step_36865, mul_pow]
    calc ‖h φ ^ q‖ ^ 2 ≤ ‖h φ ^ q‖ ^ 2 * (aux_sym_1914 (φ.aux_sym_317 y) ^ m * (1 + aux_sym_1914 (U.p φ)) ^ (c * m)) :=
          le_mul_of_one_le_right (sq_nonneg _)
            (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (hY φ)) (one_le_pow₀ (hP φ)))
      _ ≤ _ := h_step_7688 φ hφ
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (hP φ) (by rw [hm]; exact Nat.le_mul_of_pos_right k₀ hq))
          (pow_nonneg (hV φ).le _)) (pow_nonneg (le_max_right _ _) _)
  have h_step_34586 : ∃ φ ∈ U.Ω, h φ ^ q ≠ 0 := by
    obtain ⟨φ, hφ⟩ : ∃ φ, h φ ≠ 0 := by
      by_contra H
      push Not at H
      exact aux_sym_8036 (funext H)
    exact ⟨φ, by_contra fun h' => hφ (aux_sym_6647 φ h'), pow_ne_zero _ hφ⟩
  obtain ⟨f, aux_sym_706, hf⟩ := h_step_38824.aux_sym_9318 _ h_step_41776 h_step_34586
  refine ⟨k₀, f, hk₀, aux_sym_706, fun O b hO j => ?_⟩
  have : Nonempty (Fin A.N) := ⟨⟨0, hN⟩⟩
  have hdom := hf (Fin A.N × Fin (n + 1))
    (fun p => (A.σ p.1 ^ c * A.auxDef_8304 p.1) ^ m * A.w (A.o p.2) ^ k₀) (y j ^ m * A.σ b ^ (c * m))
    (h_step_6600 ^ (c * m) * (max C 0 ^ q * ((A.N : ℝ) ^ m * ((n : ℝ) + 1) ^ k₀)))
    (fun p => R.mul_mem (R.pow_mem (hS p.1).1 _) (R.pow_mem (hw _) _))
    (R.mul_mem (R.pow_mem (hyR j) _) (R.pow_mem (hσ b) _)) (fun φ hφ => ?_)
  · obtain ⟨⟨b', i⟩, hi⟩ := hdom O (fun a => hO _ ((A.ring b).algebraMap_mem a))
    refine ⟨i, ?_⟩
    set v := O.valuation
    have h_step_41279 : A.σ b ≠ 0 := A.ne b
    have h_step_19508 : v (A.σ b) ^ (c * m) ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 h_step_41279)
    have h_step_2030 : v (A.σ b' ^ c * A.auxDef_8304 b') ≤ v (A.σ b ^ c * A.auxDef_8304 b) := by
      have ht := (O.valuation_le_one_iff _).2 (hO _ ((h_step_3722.2 b').2.2.2 b).2.2)
      have heq : A.σ b' ^ c * A.auxDef_8304 b' =
          (A.σ b' / A.σ b) ^ c * (A.auxDef_8304 b' / A.auxDef_8304 b) * (A.σ b ^ c * A.auxDef_8304 b) := by
        have h_step_14704 := (hL b).2.2
        rw [div_pow]
        field_simp
      rw [heq, map_mul]
      exact mul_le_of_le_one_left' ht
    have h2 : v (A.σ b) ^ (c * m) * v (y j ^ m * f) ≤
        v (A.σ b) ^ (c * m) * (v (A.auxDef_8304 b) ^ m * v (A.w (A.o i)) ^ k₀) := by
      calc _ = v (f * (y j ^ m * A.σ b ^ (c * m))) := by simp only [map_mul, map_pow]; ac_rfl
        _ ≤ _ := hi
        _ = v (A.σ b' ^ c * A.auxDef_8304 b') ^ m * v (A.w (A.o i)) ^ k₀ := by simp only [map_mul, map_pow]
        _ ≤ v (A.σ b ^ c * A.auxDef_8304 b) ^ m * v (A.w (A.o i)) ^ k₀ :=
          mul_le_mul' (pow_le_pow_left' h_step_2030 m) le_rfl
        _ = _ := by simp only [map_mul, map_pow]; rw [mul_pow, ← pow_mul, mul_assoc]
    calc _ = (v (A.σ b) ^ (c * m))⁻¹ * (v (A.σ b) ^ (c * m) * v (y j ^ m * f)) :=
          (inv_mul_cancel_left₀ h_step_19508 _).symm
      _ ≤ (v (A.σ b) ^ (c * m))⁻¹ * (v (A.σ b) ^ (c * m) * (v (A.auxDef_8304 b) ^ m * v (A.w (A.o i)) ^ k₀)) :=
          mul_le_mul' le_rfl h2
      _ = _ := inv_mul_cancel_left₀ h_step_19508 _
  have hg : aux_sym_1914 (φ.aux_sym_317 fun p : Fin A.N × Fin (n + 1) => (A.σ p.1 ^ c * A.auxDef_8304 p.1) ^ m * A.w (A.o p.2) ^ k₀) =
      (∑ b, (‖φ.val (A.σ b ^ c * A.auxDef_8304 b)‖ ^ 2) ^ m) * ∑ i, (‖φ.val (A.w (A.o i))‖ ^ 2) ^ k₀ := by
    have e : (φ.aux_sym_317 fun p : Fin A.N × Fin (n + 1) => (A.σ p.1 ^ c * A.auxDef_8304 p.1) ^ m * A.w (A.o p.2) ^ k₀) =
        fun p => φ.val (A.σ p.1 ^ c * A.auxDef_8304 p.1) ^ m * φ.val (A.w (A.o p.2)) ^ k₀ := by
      funext p
      simp only [aux_sym_7939.aux_sym_317]
      rw [aux_lem_585 (R.pow_mem (hS p.1).1 _) (R.pow_mem (hw _) _), aux_lem_531 (hS p.1).1, aux_lem_531 (hw _)]
    rw [e, eq_of_complex_lem_554 (fun b => φ.val (A.σ b ^ c * A.auxDef_8304 b) ^ m) (fun i => φ.val (A.w (A.o i)) ^ k₀)]
    simp only [aux_sym_1914, norm_pow]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have h_step_52459 : ‖φ.val (y j)‖ ^ 2 ≤ aux_sym_1914 (φ.aux_sym_317 y) :=
    Finset.single_le_sum (f := fun j => ‖φ.aux_sym_317 y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j)
  have hVs : aux_sym_1914 (φ.aux_sym_317 fun b => A.σ b ^ c * A.auxDef_8304 b) ^ m ≤
      (A.N : ℝ) ^ m * ∑ b, (‖φ.val (A.σ b ^ c * A.auxDef_8304 b)‖ ^ 2) ^ m := by
    have := card_sum_le_lem_35 (fun b : Fin A.N => ‖φ.val (A.σ b ^ c * A.auxDef_8304 b)‖ ^ 2)
      (fun _ => sq_nonneg _) hm0
    simpa [aux_sym_1914, aux_sym_7939.aux_sym_317] using this
  have hus : (1 + aux_sym_1914 (U.p φ)) ^ k₀ ≤ ((n : ℝ) + 1) ^ k₀ * ∑ i, (‖φ.val (A.w (A.o i))‖ ^ 2) ^ k₀ := by
    have := card_sum_le_lem_35 (fun i : Fin (n + 1) => ‖φ.val (A.w (A.o i))‖ ^ 2)
      (fun _ => sq_nonneg _) hk₀
    rw [← hu]
    simpa [aux_sym_1914, aux_sym_7939.aux_sym_317] using this
  have h_step_8519 : 0 ≤ ‖h φ ^ q‖ ^ 2 := sq_nonneg _
  show ‖h φ ^ q * φ.val (y j ^ m * A.σ b ^ (c * m))‖ ^ 2 ≤ _
  rw [aux_lem_585 (R.pow_mem (hyR j) _) (R.pow_mem (hσ b) _), aux_lem_531 (hyR j), aux_lem_531 (hσ b), hg]
  calc ‖h φ ^ q * (φ.val (y j) ^ m * φ.val (A.σ b) ^ (c * m))‖ ^ 2
      = ‖h φ ^ q‖ ^ 2 * ((‖φ.val (y j)‖ ^ 2) ^ m * (‖φ.val (A.σ b)‖ ^ 2) ^ (c * m)) := by
        simp only [norm_mul, norm_pow]; ring
    _ ≤ ‖h φ ^ q‖ ^ 2 * (aux_sym_1914 (φ.aux_sym_317 y) ^ m * (h_step_6600 * (1 + aux_sym_1914 (U.p φ))) ^ (c * m)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) h_step_52459 m)
          (pow_le_pow_left₀ (sq_nonneg _) (h_step_23448 φ b) _) (pow_nonneg (sq_nonneg _) _)
          (pow_nonneg (zero_le_one.trans (hY φ)) _)) h_step_8519
    _ = h_step_6600 ^ (c * m) * (‖h φ ^ q‖ ^ 2 * (aux_sym_1914 (φ.aux_sym_317 y) ^ m * (1 + aux_sym_1914 (U.p φ)) ^ (c * m))) := by
        rw [mul_pow]; ring
    _ ≤ h_step_6600 ^ (c * m) * (max C 0 ^ q * (aux_sym_1914 (φ.aux_sym_317 fun b => A.σ b ^ c * A.auxDef_8304 b) ^ m *
          (1 + aux_sym_1914 (U.p φ)) ^ k₀)) := mul_le_mul_of_nonneg_left (h_step_7688 φ hφ) (pow_nonneg h_step_12573 _)
    _ ≤ h_step_6600 ^ (c * m) * (max C 0 ^ q * (((A.N : ℝ) ^ m * ∑ b, (‖φ.val (A.σ b ^ c * A.auxDef_8304 b)‖ ^ 2) ^ m) *
          (((n : ℝ) + 1) ^ k₀ * ∑ i, (‖φ.val (A.w (A.o i))‖ ^ 2) ^ k₀))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul hVs hus
          (pow_nonneg (zero_le_one.trans (hP φ)) _) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
            (Finset.sum_nonneg fun _ _ => pow_nonneg (sq_nonneg _) _))) (pow_nonneg (le_max_right _ _) _))
          (pow_nonneg h_step_12573 _)
    _ = _ := by ring

end aux_sym_5167.aux_sym_7962.aux_sym_279
