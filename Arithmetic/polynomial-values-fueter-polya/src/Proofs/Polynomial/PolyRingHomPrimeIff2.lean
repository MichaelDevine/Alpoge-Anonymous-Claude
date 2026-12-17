module

public import Proofs.Complex.ComplexFinsetIff
public import Proofs.PowerSeries.PowerSeriesComplexAnalytic
public import Proofs.Complex.AlgHomComplex7
import Proofs.Polynomial.PolyFinsetCard6
import Proofs.Complex.AlgHomComplexExp

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace aux_sym_3002

variable {l : ℕ}

private lemma iff_of_complex_lem_64 {N a : ℕ} {c : ℕ → ℂ} {f : ℍ → ℂ} :
    AuxNs5314 N a c f ↔ ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam N τ ^ n)
      (Function.Periodic.qParam N τ ^ a * f τ) := by
  simp only [AuxNs5314, Algebra.algebraMap_self, RingHom.id_apply]

private lemma norm_of_complex_lem_7 {N a : ℕ} {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hN : 0 < N) (h : AuxNs5314 N a c f) (τ : ℍ) :
    Summable fun n ↦ ‖c n * Function.Periodic.qParam N τ ^ n‖ := by
  rw [iff_of_complex_lem_64] at h
  let σ : ℍ := ⟨((τ.im / 2 : ℝ) : ℂ) * Complex.I, by simpa using τ.im_pos⟩
  set w := Function.Periodic.qParam N σ
  set z := Function.Periodic.qParam N τ
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hzw : ‖z‖ < ‖w‖ := by
    simp only [z, w, Function.Periodic.norm_qParam, Real.exp_lt_exp]
    have hσ : (σ : ℂ).im = τ.im / 2 := by simp [σ]
    rw [hσ, coe_im]
    have := τ.im_pos
    apply div_lt_div_of_pos_right _ hN'
    nlinarith [Real.pi_pos]
  obtain ⟨C, hC⟩ := exists_norm_le_of_cauchySeq (h σ).tendsto_sum_nat.cauchySeq
  have hw : 0 < ‖w‖ := (norm_nonneg z).trans_lt hzw
  refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hw).mpr hzw)).mul_left C)
  calc ‖c n * z ^ n‖ = ‖c n * w ^ n‖ * (‖z‖ / ‖w‖) ^ n := by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, div_pow]
        field_simp
    _ ≤ C * (‖z‖ / ‖w‖) ^ n := by gcongr; exact hC n

private lemma le_of_complex_lem_9 {N a b : ℕ} {c : ℕ → ℂ} {f : ℍ → ℂ}
    (h : AuxNs5314 N a c f) (hab : a ≤ b) :
    AuxNs5314 N b (fun n ↦ if b - a ≤ n then c (n - (b - a)) else 0) f := by
  rw [iff_of_complex_lem_64] at h ⊢
  intro τ
  set z := Function.Periodic.qParam N τ
  refine ((add_left_injective (b - a)).hasSum_iff fun n hn ↦ ?_).mp ?_
  · have hn' : n < b - a := by
      by_contra hnk
      exact hn ⟨n - (b - a), by simp only; omega⟩
    simp [show ¬b - a ≤ n by omega]
  · have hb : b = (b - a) + a := by omega
    convert (h τ).mul_left (z ^ (b - a)) using 1
    · ext n
      simp only [Function.comp_apply, le_add_iff_nonneg_left, zero_le, ite_true,
        Nat.add_sub_cancel, pow_add]
      ring
    · rw [hb, pow_add, Nat.add_sub_cancel]
      ring

private lemma of_complex_lem_74 {N a : ℕ} {c d : ℕ → ℂ} {f g : ℍ → ℂ}
    (hf : AuxNs5314 N a c f) (hg : AuxNs5314 N a d g) :
    AuxNs5314 N a (fun n ↦ c n - d n) fun τ ↦ f τ - g τ := by
  rw [iff_of_complex_lem_64] at hf hg ⊢
  intro τ
  convert (hf τ).sub (hg τ) using 1
  · ext n
    ring
  · ring

private lemma finset_sum_mem_of_complex_lem_13 {N a b : ℕ} {c d : ℕ → ℂ} {f g : ℍ → ℂ} (hN : 0 < N)
    (hf : AuxNs5314 N a c f) (hg : AuxNs5314 N b d g) :
    AuxNs5314 N (a + b) (fun n ↦ ∑ p ∈ Finset.antidiagonal n, c p.1 * d p.2)
      fun τ ↦ f τ * g τ := by
  have sf := norm_of_complex_lem_7 hN hf
  have sg := norm_of_complex_lem_7 hN hg
  rw [iff_of_complex_lem_64] at hf hg ⊢
  intro τ
  have h_step_12789 := sf τ
  have h_step_20458 := sg τ
  set z := Function.Periodic.qParam N τ
  have h_step_12338 : ∀ n, ∑ p ∈ Finset.antidiagonal n, c p.1 * z ^ p.1 * (d p.2 * z ^ p.2) =
      (∑ p ∈ Finset.antidiagonal n, c p.1 * d p.2) * z ^ n := by
    intro n
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [← hp, pow_add]
    ring
  have key : Summable fun n ↦ ‖(∑ p ∈ Finset.antidiagonal n, c p.1 * d p.2) * z ^ n‖ := by
    simpa only [h_step_12338] using summable_norm_sum_mul_antidiagonal_of_summable_norm h_step_12789 h_step_20458
  have e : (z ^ a * f τ) * (z ^ b * g τ) =
      ∑' n, (∑ p ∈ Finset.antidiagonal n, c p.1 * d p.2) * z ^ n := by
    rw [← (hf τ).tsum_eq, ← (hg τ).tsum_eq]
    simpa only [h_step_12338] using tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h_step_12789 h_step_20458
  convert key.of_norm.hasSum using 1
  rw [← e, pow_add]
  ring

private lemma complex_eq_zero_lem_2 (N : ℕ) :
    AuxNs5314 N 0 (fun n ↦ if n = 0 then (1 : ℂ) else 0) fun _ ↦ 1 := by
  rw [iff_of_complex_lem_64]
  intro τ
  convert hasSum_ite_eq 0 (1 : ℂ) using 1
  · ext n
    split_ifs <;> simp [*]
  · simp

private lemma complex_sum_eq_of_finset_lem {ι : Type*} {N : ℕ} (hN : 0 < N) (s : Finset ι)
    (a : ι → ℕ) (u : ι → ℂ) (F : ι → ℍ → ℂ)
    (h : ∀ i ∈ s, ∃ c : ℕ → ℂ, c 0 = u i ∧ AuxNs5314 N (a i) c (F i)) :
    ∃ c : ℕ → ℂ, c 0 = ∏ i ∈ s, u i ∧
      AuxNs5314 N (∑ i ∈ s, a i) c fun τ ↦ ∏ i ∈ s, F i τ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun n ↦ if n = 0 then (1 : ℂ) else 0, by simp, by simpa using complex_eq_zero_lem_2 N⟩
  | insert i s hi ih =>
    obtain ⟨c, hc0, hc⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨d, aux_sym_6653, hd⟩ := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    refine ⟨fun n ↦ ∑ p ∈ Finset.antidiagonal n, c p.1 * d p.2, ?_, ?_⟩
    rotate_left
    · simpa only [Finset.prod_insert hi, Finset.sum_insert hi] using
        finset_sum_mem_of_complex_lem_13 hN hc hd
    · simp [Finset.prod_insert hi, hc0, aux_sym_6653]

private lemma complex_eq_lem_493 {N k : ℕ} (hk : 0 < k) (w : ℍ → ℍ)
    (u : ℂ) (hu : u ≠ 0)
    (hw : ∀ τ : ℍ, Function.Periodic.qParam 1 (w τ) = u * Function.Periodic.qParam N τ ^ k) :
    ∃ c : ℕ → ℂ, c 0 = u⁻¹ ∧ AuxNs5314 N k c fun τ ↦ aux_sym_7873 (w τ) := by
  obtain ⟨e, he0, -, he⟩ := complex_eq_lem_59
  refine ⟨fun n ↦ if k ∣ n then u⁻¹ * ((e (n / k) : ℂ) * u ^ (n / k)) else 0, by simp [he0], ?_⟩
  rw [iff_of_complex_lem_64]
  intro τ
  set z := Function.Periodic.qParam N τ
  refine ((mul_right_injective₀ hk.ne').hasSum_iff fun n hn ↦ ?_).mp ?_
  · have : ¬k ∣ n := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩
    simp [this]
  · have := (he (w τ)).mul_left u⁻¹
    rw [hw τ] at this
    convert this using 1
    · ext n
      simp only [Function.comp_apply, dvd_mul_right, ite_true, Nat.mul_div_cancel_left n hk]
      rw [mul_pow, ← pow_mul]
      ring
    · rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]

private lemma aux_sym_7497 (hl : l ≠ 0) (z : ℂ) :
    Function.Periodic.qParam 1 z = Function.Periodic.qParam l z ^ l := by
  have : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma eq_of_complex_lem_334 (hl : l ≠ 0) (z : ℂ) :
    Function.Periodic.qParam 1 (l * z) = Function.Periodic.qParam l z ^ (l * l) := by
  have : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma of_complex_lem_296 (hl : l ≠ 0) (b : ℕ) (z : ℂ) :
    Function.Periodic.qParam 1 ((z + b) / l) =
      Function.Periodic.qParam l b * Function.Periodic.qParam l z ^ 1 := by
  have : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  simp only [Function.Periodic.qParam, pow_one, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

private lemma complex_eq_lem_587 (hl : 0 < l) (τ : ℍ) :
    (aux_sym_5569 (l, 0, 1) τ : ℂ) = l * τ := by
  have h : ((l : ℂ) * τ + ((0 : ℕ) : ℂ)) / ((1 : ℕ) : ℂ) = l * τ := by simp
  have aux_sym_6739 : 0 < ((l : ℂ) * τ).im := by
    simpa using mul_pos (Nat.cast_pos.mpr hl : (0 : ℝ) < l) τ.im_pos
  simp only [aux_sym_5569]
  rw [h, ofComplex_apply_of_im_pos aux_sym_6739]

private lemma complex_eq_lem_704 (hl : 0 < l) (b : ℕ) (τ : ℍ) :
    (aux_sym_5569 (1, b, l) τ : ℂ) = (τ + b) / l := by
  have h : (((1 : ℕ) : ℂ) * τ + (b : ℂ)) / (l : ℂ) = (τ + b) / l := by simp
  have aux_sym_6739 : 0 < (((τ : ℂ) + b) / l).im := by
    have : (0 : ℝ) < l := Nat.cast_pos.mpr hl
    have hτ := τ.im_pos
    simp only [Complex.div_natCast_im, Complex.add_im, coe_im, Complex.natCast_im, add_zero]
    positivity
  simp only [aux_sym_5569]
  rw [h, ofComplex_apply_of_im_pos aux_sym_6739]

private lemma finset_eq_of_prime_lem_2 (hl : l.Prime) :
    aux_sym_6642 l = insert (l, 0, 1) ((Finset.range l).image fun b ↦ (1, b, l)) := by
  ext ⟨a, b, d⟩
  simp only [aux_sym_6642, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range,
    Nat.mem_divisorsAntidiagonal, Finset.mem_insert, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨a', d', ⟨aux_sym_5150, -⟩, x, hx, rfl, rfl, rfl⟩
    rcases hl.eq_one_or_self_of_dvd a' ⟨d', aux_sym_5150.symm⟩ with rfl | rfl
    · exact Or.inr ⟨x, by omega, rfl, rfl, by omega⟩
    · have : d' = 1 := Nat.eq_of_mul_eq_mul_left hl.pos (aux_sym_5150.trans (mul_one a').symm)
      subst this
      exact Or.inl ⟨rfl, by omega, rfl⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨x, hx, rfl, rfl, rfl⟩)
    · exact ⟨_, _, ⟨mul_one _, hl.ne_zero⟩, 0, one_pos, rfl, rfl, rfl⟩
    · exact ⟨_, _, ⟨one_mul _, hl.ne_zero⟩, x, hx, rfl, rfl, rfl⟩

private lemma complex_eq_lem_682 (hl : 1 < l) :
    ∃ c : ℕ → ℂ, c 0 = -1 ∧ AuxNs5314 l (l * l) c
      fun τ ↦ aux_sym_7873 τ - aux_sym_7873 (aux_sym_5569 (l, 0, 1) τ) := by
  have h_step_17229 : 0 < l := by omega
  obtain ⟨c, -, hc⟩ := complex_eq_lem_493 (N := l) h_step_17229 (fun τ ↦ τ) 1
    one_ne_zero fun τ ↦ by rw [one_mul, aux_sym_7497 h_step_17229.ne']
  obtain ⟨d, aux_sym_6653, hd⟩ := complex_eq_lem_493 (N := l) (k := l * l)
    (Nat.mul_pos h_step_17229 h_step_17229) (aux_sym_5569 (l, 0, 1)) 1 one_ne_zero fun τ ↦ by
      rw [one_mul, complex_eq_lem_587 h_step_17229, eq_of_complex_lem_334 h_step_17229.ne']
  have hlt : l < l * l := Nat.lt_mul_self_iff.mpr hl
  refine ⟨_, ?_, of_complex_lem_74 (le_of_complex_lem_9 hc (Nat.le_mul_self l)) hd⟩
  simp [Nat.sub_ne_zero_of_lt hlt, aux_sym_6653]

private lemma aux_sym_7537 (hl : 1 < l) (b : ℕ) :
    ∃ c : ℕ → ℂ, c 0 = 1 ∧ AuxNs5314 l l c
      fun τ ↦ aux_sym_7873 τ - aux_sym_7873 (aux_sym_5569 (1, b, l) τ) := by
  have h_step_17229 : 0 < l := by omega
  obtain ⟨c, hc0, hc⟩ := complex_eq_lem_493 (N := l) h_step_17229 (fun τ ↦ τ) 1
    one_ne_zero fun τ ↦ by rw [one_mul, aux_sym_7497 h_step_17229.ne']
  obtain ⟨d, -, hd⟩ := complex_eq_lem_493 (N := l) (k := 1) one_pos
    (aux_sym_5569 (1, b, l)) _ (Function.Periodic.qParam_ne_zero _) fun τ ↦ by
      rw [complex_eq_lem_704 h_step_17229, of_complex_lem_296 h_step_17229.ne']
  refine ⟨_, ?_, of_complex_lem_74 hc (le_of_complex_lem_9 hd h_step_17229)⟩
  simp [show l - 1 ≠ 0 by omega, hc0]

theorem complex_prod_eq_of_prime_lem (hl : l.Prime) :
    ∃ c : ℕ → ℂ, c 0 = -1 ∧ AuxNs5314 1 (2 * l) c
      fun τ ↦ ∏ x ∈ aux_sym_6642 l, (aux_sym_7873 τ - aux_sym_7873 (aux_sym_5569 x τ)) := by
  have h_step_17229 : 0 < l := hl.pos
  have aux_sym_2961 : 1 < l := hl.one_lt
  set F : ℍ → ℂ := fun τ ↦ ∏ x ∈ aux_sym_6642 l, (aux_sym_7873 τ - aux_sym_7873 (aux_sym_5569 x τ))
  obtain ⟨e, he0, he⟩ : ∃ e : ℕ → ℂ, e 0 = -1 ∧ AuxNs5314 l (l * (2 * l)) e F := by
    have hnot : (l, 0, 1) ∉ (Finset.range l).image fun b ↦ (1, b, l) := by
      simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq, not_exists, not_and]
      intro b _ h
      omega
    have hinj : Function.Injective fun b : ℕ ↦ (1, b, l) := fun b b' h ↦ by
      simpa using h
    have hF : F = fun τ ↦ (aux_sym_7873 τ - aux_sym_7873 (aux_sym_5569 (l, 0, 1) τ)) *
        ∏ b ∈ Finset.range l, (aux_sym_7873 τ - aux_sym_7873 (aux_sym_5569 (1, b, l) τ)) := by
      ext τ
      simp only [F, finset_eq_of_prime_lem_2 hl, Finset.prod_insert hnot, Finset.prod_image
        fun b _ b' _ h ↦ hinj h]
    obtain ⟨c, hc0, hc⟩ := complex_eq_lem_682 aux_sym_2961
    obtain ⟨d, aux_sym_6653, hd⟩ := complex_sum_eq_of_finset_lem h_step_17229 (Finset.range l) (fun _ ↦ l)
      (fun _ ↦ 1) (fun b τ ↦ aux_sym_7873 τ - aux_sym_7873 (aux_sym_5569 (1, b, l) τ))
      fun b _ ↦ aux_sym_7537 aux_sym_2961 b
    have h_step_52772 : l * l + ∑ _b ∈ Finset.range l, l = l * (2 * l) := by
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      ring
    rw [hF, ← h_step_52772]
    refine ⟨_, ?_, finset_sum_mem_of_complex_lem_13 h_step_17229 hc hd⟩
    simp [hc0, aux_sym_6653]
  have hT : ∀ τ, F (ModularGroup.T • τ) = F τ := by
    have hP : ∀ τ, F τ = (aux_sym_9751 l τ).eval (aux_sym_7873 τ) := fun τ ↦ by
      simp [F, aux_sym_9751, Polynomial.eval_prod]
    intro τ
    rw [hP, hP, aux_eq_lem_3365, aux_sym_3420]
  have hq := he.aux_sym_188 h_step_17229 hT
  rw [Nat.mul_div_cancel_left _ h_step_17229] at hq
  exact ⟨_, by simp [he0], hq⟩

end aux_sym_3002
