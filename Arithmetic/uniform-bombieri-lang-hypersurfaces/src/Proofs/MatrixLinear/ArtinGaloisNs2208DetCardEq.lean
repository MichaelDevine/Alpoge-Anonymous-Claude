import Mathlib

set_option autoImplicit false
namespace UniformBounds.ArtinGaloisNs2208
open Submodule Matrix MvPolynomial
variable {k Ω R τ κ ι : Type} [Field k] [Field Ω] [Field R] [Algebra Ω R] [Algebra k R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]

theorem det_card_eq_of_matrix_lem_2 (W : Matrix (Option κ) (Option κ) R) (c : R) (A : Matrix κ κ R) (B u : κ → R) (h1 : W none none = c) (h2 : ∀ b, W none (some b) = c * u b)
    (h3 : ∀ a, W (some a) none = B a) (h4 : ∀ a b, W (some a) (some b) = c * A a b + B a * u b) : W.det = c ^ (Fintype.card κ + 1) * A.det := by
  have e : W.submatrix (Equiv.optionEquivSumPUnit.{0} κ).symm (Equiv.optionEquivSumPUnit.{0} κ).symm =
      fromBlocks (c • 1) (of fun a _ => B a) 0 (c • 1) * fromBlocks A 0 (of fun _ b => u b) 1 := by
    rw [fromBlocks_multiply]
    ext (a | a) (b | b) <;> simp [h1, h2, h3, h4, mul_apply, one_apply]
  rw [← det_submatrix_equiv_self (Equiv.optionEquivSumPUnit.{0} κ).symm W, e, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂]
  simp [pow_succ]

theorem det_card_eq_lem_16 (D : κ → Derivation k R R) (f : Option κ → R) (h : f none ≠ 0) :
    (of fun a b : Option κ => a.elim (f b) fun a => D a (f b)).det = f none ^ (Fintype.card κ + 1) * (of fun a b => D a (f (some b) / f none)).det := by
  refine det_card_eq_of_matrix_lem_2 _ _ _ (fun a => D a (f none)) (fun b => f (some b) / f none) rfl (fun b => ?_) (fun _ => rfl) fun a b => ?_
  · exact (mul_div_cancel₀ _ h).symm
  · have := (D a).leibniz (f none) (f (some b) / f none)
    rw [mul_div_cancel₀ _ h, smul_eq_mul, smul_eq_mul, mul_comm (_ / _)] at this
    exact this

theorem matrix_det_ne_zero_lem_12 (D : κ → Derivation k R R) (f : Option κ → R) (h : (of fun a b : Option κ => a.elim (f b) fun a => D a (f b)).det ≠ 0) : f none ≠ 0 :=
  fun e => h (det_eq_zero_of_column_eq_zero none fun a => by cases a <;> simp [e])

theorem det_eq_of_matrix_lem_80 (W : Matrix (τ ⊕ κ) (τ ⊕ κ) R) (h : ∀ a b, W a (.inl b) = if a = .inl b then 1 else 0) : W.det = (of fun a b => W (.inr a) (.inr b)).det := by
  have e : W = fromBlocks 1 (of fun a b => W (.inl a) (.inr b)) 0 (of fun a b => W (.inr a) (.inr b)) := by
    ext (a | a) (b | b) <;> simp [h, one_apply]
  rw [congrArg det e, det_fromBlocks_zero₂₁, det_one, one_mul]

theorem tow {T W V : Submodule Ω R} {N c e : ℕ} (h : T * V ^ (N + c) ≤ W ^ e * V ^ N) (s : ℕ) : ∀ n, N ≤ n → T ^ s * V ^ (n + s * c) ≤ W ^ (e * s) * V ^ n := by
  induction s with
  | zero => simp
  | succ s ih =>
    intro n l
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le l
    calc T ^ (s + 1) * V ^ (N + r + (s + 1) * c) = T * (T ^ s * V ^ (N + r + c + s * c)) := by ring
      _ ≤ T * (W ^ (e * s) * V ^ (N + r + c)) := mul_le_mul' le_rfl (ih _ (by omega))
      _ = W ^ (e * s) * V ^ r * (T * V ^ (N + c)) := by ring
      _ ≤ W ^ (e * s) * V ^ r * (W ^ e * V ^ N) := mul_le_mul' le_rfl h
      _ = _ := by ring

theorem pm {V : Submodule Ω R} (s : Finset ι) (g : ι → R) (n : ι → ℕ) (h : ∀ i, g i ∈ V) : ∏ i ∈ s, g i ^ n i ∈ V ^ ∑ i ∈ s, n i := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty, pow_zero]; exact one_le.1 le_rfl
  | cons a s m ih => rw [Finset.prod_cons, Finset.sum_cons, pow_add]; exact mul_mem_mul (pow_mem_pow _ (h _) _) ih

theorem convex_measure_mem_lem_12 {W V : Submodule Ω R} {θ w v : R} {N c e s J : ℕ} (h : span Ω {θ} * V ^ (N + c) ≤ W ^ e * V ^ N) (matrix_eq_zero_lem_168 : J = e * s + 1) (l : N ≤ J) (hw : w ∈ W)
    (core_arithmetic_eq_lem_15176 : v ∈ V ^ (J + s * c)) (η : R) : η ^ J * (w * (θ ^ s * v)) ∈ (span Ω {η} * W * V) ^ J := by
  have e : (span Ω {η} * W * V) ^ J = span Ω {η} ^ J * (W * (W ^ (e * s) * V ^ J)) := by
    rw [mul_pow, mul_pow, show W ^ J = W * W ^ (e * s) by rw [matrix_eq_zero_lem_168]; ring]; ring
  rw [e]
  exact mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self _) _) (mul_mem_mul hw (tow h s J l
    (mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self _) _) core_arithmetic_eq_lem_15176)))

theorem abs_sum_ne_zero_lem {P : MvPolynomial ι Ω} [Fintype ι] {n : ℕ} (h : P.IsHomogeneous n) {β : ι →₀ ℕ} (m : β ∈ P.support) : ∑ i, β i = n := by
  have := h (mem_support_iff.1 m)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
  simpa using this

theorem card_sum_eq_lem_42 [Fintype ι] {β : ι → ℕ} {n q : ℕ} (h : ∑ i, β i = n) (l : n < q + 1) : ∑ i, (q - β i) + n = Fintype.card ι * q := by
  rw [← h, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel
    ((Finset.single_le_sum (f := β) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (by omega))]
  simp

variable {q : ℕ} {C : R →+ R} (lin : ∀ a b, C (a ^ (q + 1) * b) = a * C b)
include lin
theorem lead {Θ : Submodule Ω R} {Y : R} {s : Set R} (H : ∀ h ∈ s, ∃ g ∈ Θ, ∀ c : Ω, C (c • g) = C (c • Y) * h) :
    ∀ h ∈ span Ω s, ∃ g ∈ Θ, ∀ c : Ω, C (c • g) = C (c • Y) * h := fun h m => by
  induction m using span_induction with
  | mem h m => exact H h m
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨g, m, a⟩ := a
    obtain ⟨g', m', b⟩ := b
    exact ⟨g + g', add_mem m m', fun c => by rw [smul_add, map_add, a, b, mul_add]⟩
  | smul b h _ a =>
    obtain ⟨g, m, a⟩ := a
    refine ⟨b ^ (q + 1) • g, smul_mem _ _ m, fun c => ?_⟩
    rw [smul_comm, Algebra.smul_def (b ^ _), map_pow, lin, a, Algebra.smul_def b, mul_left_comm]

variable {u : κ → R} {φ : Ω → R} (coreArithmeticDef_1216 : ∀ (c : Ω) (α : κ → Fin (q + 1)), C (c • ∏ i, u i ^ (α i).1) = if ∀ i, (α i).1 + 1 = q + 1 then φ c else 0)
include coreArithmeticDef_1216
omit [DecidableEq κ] in
theorem IsTensorLiouvilleLtPred (c : Ω) (n : κ → ℕ) (b : κ) (h : n b % (q + 1) ≠ q) : C (c • ∏ i, u i ^ n i) = 0 := by
  have e : ∏ i, u i ^ n i = (∏ i, u i ^ (n i / (q + 1))) ^ (q + 1) * ∏ i, u i ^ (n i % (q + 1)) := by
    simp only [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← pow_mul, ← pow_add, Nat.div_add_mod']
  have := coreArithmeticDef_1216 c fun i => ⟨n i % (q + 1), Nat.mod_lt _ q.succ_pos⟩
  rw [ite_eq_right fun a => h (Nat.succ_injective (a b))] at this
  rw [e, ← mul_smul_comm, lin, this, mul_zero]

omit lin [DecidableEq κ] in
theorem top (c : Ω) : C (c • ∏ i, u i ^ q) = φ c := (coreArithmeticDef_1216 c fun _ => Fin.last q).trans (ite_eq_left fun _ => rfl)

omit [DecidableEq κ] in
theorem mvpoly_poly_eq_lem {f : Option κ → R} (hf : ∀ b, f (some b) = f none * u b) {P : MvPolynomial (Option κ) Ω} {n : ℕ} (h : P.IsHomogeneous n) (l : n < q + 1)
    {β : Option κ →₀ ℕ} (m : β ∈ P.support) (c : Ω) :
    C (c • (aeval f P * (∏ b, f b ^ (q - β b)) * f none ^ (Fintype.card κ + 1))) = f none ^ (Fintype.card κ + 1) * φ (c * P.coeff β) := by
  have le : ∀ γ ∈ P.support, ∀ i, γ i ≤ q := fun γ m i =>
    (Finset.single_le_sum (f := γ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (by rw [abs_sum_ne_zero_lem h m]; omega)
  have e : ∀ γ ∈ P.support, C (c • (algebraMap Ω R (P.coeff γ) * (∏ b, f b ^ γ b) * (∏ b, f b ^ (q - β b)) * f none ^ (Fintype.card κ + 1))) =
      f none ^ (Fintype.card κ + 1) * C ((c * P.coeff γ) • ∏ b, u b ^ (γ (some b) + (q - β (some b)))) := fun γ m' => by
    have s : (Fintype.card κ + 1) * (q + 1) = γ none + ∑ b, γ (some b) + (q - β none + ∑ b, (q - β (some b))) + (Fintype.card κ + 1) := by
      have a := card_sum_eq_lem_42 (abs_sum_ne_zero_lem h m) l
      have b := abs_sum_ne_zero_lem h m'
      rw [Fintype.sum_option] at a b
      rw [Fintype.card_option] at a
      rw [mul_add_one, ← a, b]; omega
    rw [← lin, ← pow_mul, s]
    congr 1
    simp only [Fintype.prod_option, hf, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_add, Algebra.smul_def, map_mul]
    ring
  rw [aeval_def, eval₂_eq', Finset.sum_mul, Finset.sum_mul, Finset.smul_sum, map_sum, Finset.sum_congr rfl e, Finset.sum_eq_single_of_mem β m fun γ m' ne => ?_]
  · rw [← top coreArithmeticDef_1216]
    congr 3
    exact Finset.prod_congr rfl fun b _ => by rw [Nat.add_sub_cancel' (le β m _)]
  · obtain ⟨b, hb⟩ : ∃ b, γ (some b) ≠ β (some b) := by
      by_contra! a
      have s := (abs_sum_ne_zero_lem h m').trans (abs_sum_ne_zero_lem h m).symm
      simp only [Fintype.sum_option, a, Nat.add_right_cancel_iff] at s
      exact ne (Finsupp.ext fun i => by cases i; exacts [s, a _])
    rw [IsTensorLiouvilleLtPred lin coreArithmeticDef_1216 _ _ b, mul_zero]
    have a := le γ m' (some b)
    have a' := le β m (some b)
    rcases lt_or_gt_of_ne hb with r | r
    · rw [Nat.mod_eq_of_lt] <;> omega
    · rw [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt] <;> omega

omit [DecidableEq κ] in
theorem matrix_linear_prop_of_matrix_lem {C₁ : R →+ R} (h_step_hyp_41974 : ∀ a b, C₁ (a ^ (q + 1) * b) = a * C₁ b) {Y ω : R} (submoduleDef_184 : ∀ c : Ω, C₁ (c • Y) = φ c) (polynomialRingsDef_244 : ∀ g, C₁ (g * ω) = C g * ω)
    {W V : Submodule Ω R} {θ w v d d' : R} {e N a m l l' j J : ℕ} (cert : span Ω {θ} * V ^ (N + (e * (Fintype.card κ + 1) + 1)) ≤ W ^ e * V ^ N)
    (ha : a = Fintype.card κ + 2) (hm : m = e * a + 1) (hq : q = m * j) (matrix_eq_zero_lem_168 : J + e * l = e * a * j + 1) (hN : N ≤ J) (hl : l ≤ a * j)
    {f : Option κ → R} (hf : ∀ b, f (some b) = f none * u b) (supp_coeff_eq_lem_2 : ∀ b, f b ∈ V) (mv : v ∈ V) (submodule_eq_lem_196 : w ∈ W) (primeSpectrumIdealPrimeSpectrumDef_10 : w = f none ^ (Fintype.card κ + 1) * ω)
    (lt : m * l + l' < q + 1) (finrankDef_12 : d' ∈ V ^ l') {P : MvPolynomial (Option κ) Ω} (P0 : P ≠ 0) (hP : P.IsHomogeneous (m * l + l')) (coreArithmeticDef_660 : d * d' = aeval f P) :
    ∃ g ∈ (span Ω {θ ^ a} * W * V) ^ J * span Ω {θ ^ (m * l) * d}, ∀ c : Ω, C₁ (c • g) = C₁ (c • Y) * (θ ^ a * w * v) := by
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hl
  have h_step_hyp_43616 : J = e * s + 1 := by
    rw [mul_assoc, hs, mul_add] at matrix_eq_zero_lem_168; omega
  obtain ⟨β, coreArithmeticDef_504⟩ := support_nonempty.2 P0
  have dg : J + s * (e * (Fintype.card κ + 1) + 1) = l' + (q + 1) + ∑ b, (q - β b) := by
    have c := card_sum_eq_lem_42 (abs_sum_ne_zero_lem hP coreArithmeticDef_504) lt
    rw [Fintype.card_option] at c
    have c' : m * (l + s) = (Fintype.card κ + 1) * q + q := by rw [← hs, hq, ha]; ring
    have c'' : m * (l + s) = m * l + (e * s + s * (e * (Fintype.card κ + 1) + 1)) := by rw [mul_add, add_right_inj, hm, ha]; ring
    omega
  have prop_fld_2294 : (θ ^ a) ^ (q + 1) = (θ ^ a) ^ J * θ ^ s * θ ^ (m * l) := by
    have : a * q = m * (l + s) := by rw [← hs, hq]; ring
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, mul_add_one, this, h_step_hyp_43616, hm]
    congr 1
    ring
  have h_step_hyp_63414 : d' * v ^ (q + 1) * ∏ b, f b ^ (q - β b) ∈ V ^ (J + s * (e * (Fintype.card κ + 1) + 1)) := by
    rw [dg, pow_add _ (l' + _), pow_add _ l']
    exact mul_mem_mul (mul_mem_mul finrankDef_12 (pow_mem_pow _ mv _)) (pm _ _ _ supp_coeff_eq_lem_2)
  refine ⟨_, smul_mem _ (P.coeff β)⁻¹ (mul_mem_mul (convex_measure_mem_lem_12 cert h_step_hyp_43616 hN submodule_eq_lem_196 h_step_hyp_63414 (θ ^ a)) (mem_span_singleton_self _)), fun c => ?_⟩
  have o := mvpoly_poly_eq_lem lin coreArithmeticDef_1216 hf hP lt coreArithmeticDef_504 (c * (P.coeff β)⁻¹)
  rw [inv_mul_cancel_right₀ (mem_support_iff.1 coreArithmeticDef_504), ← coreArithmeticDef_660] at o
  have o' := h_step_hyp_41974 (θ ^ a * v) ((c * (P.coeff β)⁻¹) • (d * d' * (∏ b, f b ^ (q - β b)) * f none ^ (Fintype.card κ + 1)) * ω)
  rw [polynomialRingsDef_244, o, mul_pow, prop_fld_2294] at o'
  rw [submoduleDef_184, primeSpectrumIdealPrimeSpectrumDef_10]
  generalize (θ ^ a) ^ J = A, θ ^ s = B, θ ^ (m * l) = B', f none ^ (Fintype.card κ + 1) = F, v ^ (q + 1) = G, ∏ b, f b ^ (q - β b) = H, (P.coeff β)⁻¹ = c' at o' ⊢
  refine Eq.trans (congrArg C₁ ?_) (o'.trans (by ring))
  simp only [Algebra.smul_def, map_mul]
  ring
end UniformBounds.ArtinGaloisNs2208
