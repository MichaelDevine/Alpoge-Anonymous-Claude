import Proofs.WittVector.WittMvpolyLocalization2
import Proofs.WittVector.WittMvpolySubmoduleMem22

open scoped BigOperators
noncomputable section

namespace aux_sym_4781.AuxNs5543

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section auxDef_10763

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem aux_le_lem_2825 {ι κ : Type} (r : aux_sym_3628 p κ (aux_sym_8528.auxDef_4972 K n ι)) (w w' :
    ℝ) :
    aux_decl_745 p K n w r * aux_decl_745 p K n w' r ≤ aux_decl_745 p K n (w + w') r := by
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨X, hX, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨X * Y, aux_mem_lem_745 hX hY, (ev K _ r).map_mul X Y⟩

private theorem aux_mem_lem_1799 {ι κ : Type} (r : aux_sym_3628 p κ (aux_sym_8528.auxDef_4972 K n ι)) :
    (1 : aux_sym_8528.auxDef_4972 K n ι) ∈ aux_decl_745 p K n 0 r := by
  refine Submodule.mem_map.2 ⟨1, aux_iff_lem_956.2 fun a ha => ?_, (ev K _ r).map_one⟩
  rw [support_one, Finset.mem_singleton] at ha
  rw [ha, aux_eq_zero_lem_948]

private theorem aux_mem_lem_2076 {ι κ : Type} (r : aux_sym_3628 p κ (aux_sym_8528.auxDef_4972 K n
    ι)) (a : ℝ)
    {w w' : ℝ} {x y : aux_sym_8528.auxDef_4972 K n ι} (hx : x ∈ aux_decl_745 p K n w r * submoduleDef_45 p _ K 1
        (a * w))
    (hy : y ∈ aux_decl_745 p K n w' r * submoduleDef_45 p _ K 1 (a * w')) :
    x * y ∈ aux_decl_745 p K n (w + w') r * submoduleDef_45 p _ K 1 (a * (w + w')) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_mul_mul_comm] at h
  rw [mul_add]
  exact mul_le_mul' (aux_le_lem_2825 r w w')
    (Submodule.mul_le.2 fun _ hx _ hy => aux_sym_3570 hx hy) h

private theorem mem_of_coeff_lem_8 {ι κ σ : Type} (r : aux_sym_3628 p κ
    (aux_sym_8528.auxDef_4972 K n ι))
    (z : aux_sym_3628 p σ (aux_sym_8528.auxDef_4972 K n ι)) (a : ℝ)
    (hz : ∀ v : aux_sym_384 fun _ : σ => n,
      (z v.1.1).coeff v.1.2 ∈ aux_decl_745 p K n (aux_sym_3308 p v) r * submoduleDef_45 p _ K 1 (a * aux_sym_3308 p v))
    (I : aux_sym_87 fun _ : σ => n) :
    ev K _ z (monomial I 1) ∈ aux_decl_745 p K n (aux_sym_377 p 1 I) r * submoduleDef_45 p _ K 1 (a * aux_sym_377 p 1 I) := by
  classical
  have h1 : (1 : aux_sym_8528.auxDef_4972 K n ι) ∈ aux_decl_745 p K n 0 r * submoduleDef_45 p _ K 1 (a * 0) := by
    rw [← mul_one (1 : aux_sym_8528.auxDef_4972 K n ι), mul_zero]
    exact Submodule.mul_mem_mul (aux_mem_lem_1799 r) (aux_mem_lem_2416 le_rfl)
  have aux_sym_5406 (v : aux_sym_384 fun _ : σ => n) (k : ℕ) : (z v.1.1).coeff v.1.2 ^ k ∈
      aux_decl_745 p K n (k * aux_sym_3308 p v) r * submoduleDef_45 p _ K 1 (a * (k * aux_sym_3308 p v)) := by
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_one_mul]
      exact aux_mem_lem_2076 r a ih (hz v)
  have key (s : Finset (aux_sym_384 fun _ : σ => n)) : (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      aux_decl_745 p K n (∑ v ∈ s, (I v : ℝ) * aux_sym_3308 p v) r *
        submoduleDef_45 p _ K 1 (a * ∑ v ∈ s, (I v : ℝ) * aux_sym_3308 p v) := by
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | insert v s aux_sym_6589 ih =>
      rw [Finset.prod_insert aux_sym_6589, Finset.sum_insert aux_sym_6589]
      exact aux_mem_lem_2076 r a (aux_sym_5406 v (I v)) ih
  have e : aux_sym_377 p 1 I = ∑ v ∈ I.support, (I v : ℝ) * aux_sym_3308 p v := by
    simp [aux_sym_377, Finsupp.weight_apply, Finsupp.sum]
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

private theorem aux_lem_33354 {ι κ : Type} {a : ℝ} {Q : aux_sym_8528.auxDef_4972 K n ι}
    (hn : 0 < n)
    {I : aux_sym_87 fun _ : κ => n} {x : ℕ} (hI : aux_sym_377 p 1 I ≤ x)
    (hQ : Q ∈ submoduleDef_45 p _ K 1 (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n))) :
    Q ^ (n * (p ^ (n - 1) * x - aux_sym_8158 p I)) ∈ submoduleDef_45 p _ K 1 (n * a * (x - aux_sym_377 p 1 I)) := by
  have hL := aux_le_lem_6004 hn hI
  have hp : (p : ℝ) ^ (n - 1) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
    rw [← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn,
      div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
  refine aux_sym_6652 (le_of_eq ?_) (aux_mem_lem_1507 hQ _)
  push_cast [hL, aux_eq_lem_8795, zero_add, pow_one]
  linear_combination (n * a * x : ℝ) * hp

end auxDef_10763

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  [Finite α] [Finite β] (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

theorem mem_of_mvpoly_lem_20 {c t : ℕ} (hn : 0 < n) (ht : 0 < t)
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c)
    (h_step_36098 : aux_sym_8528.coeffDef_10 p K n (β := β) den ≠ 0) {b : ℕ} {A : aux_sym_8528.auxDef_4972 K n
        (α ⊕ β)} (aux_sym_8993 : t ≤ b)
    (hA : A ∈ submoduleDef_45 p _ K 1 b) (hV : aux_sym_8528.coeffDef_44 p K n den num A) :
    aux_sym_8528.coeffDef_10 p K n (β := β) den ^ (n * (b - t)) * linearMapCoeffSumDef p K n den num
        t A ∈
      aux_sym_8528.submoduleDef_73 p K n t b (aux_sym_8528.auxDef_402 p K n den num) * submoduleDef_45 p _ K 1 (b + n *
          c * b : ℕ) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hd₀ : (wittDef_5 p K n (β := β) den).coeff 0 ∈
      submoduleDef_45 p _ K 1 (c * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    simpa only [one_mul] using coeff_mem_of_witt_mvpoly_lem_2 (τ := 1) (t₀ := 1) den hden
      zero_le_one (fun _ => ⟨zero_le_one, le_rfl⟩) hn
  set f : aux_sym_87 (fun _ : α ⊕ β => n) → aux_sym_8528.auxDef_4972 K n (α ⊕ β) := fun I => D p K I A *
    ((wittDef_5 p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - aux_sym_8158 p I)) *
      ev K _ (auxDef_224 p K n den num) (monomial I 1)) with hf
  have aux_sym_8976 : aux_sym_8528.coeffDef_10 p K n (β := β) den ^ (n * (b - t)) * linearMapCoeffSumDef p K
      n den num t A =
      ∑ I ∈ primeFinsetDef_9 p (fun _ : α ⊕ β => n) t, f I := by
    rw [coeff_sum_mem_lem_5, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hL := aux_le_lem_6004 hn (aux_iff_lem_1590.1 hI).le
    have h_step_47151 := hL.trans (Nat.mul_le_mul_left (p ^ (n - 1)) aux_sym_8993)
    have e : p ^ (n - 1) * (n * (b - t)) + n * (p ^ (n - 1) * t - aux_sym_8158 p I) =
        n * (p ^ (n - 1) * b - aux_sym_8158 p I) := by
      zify [aux_sym_8993, hL, h_step_47151]
      ring
    simp only [hf, aux_sym_8528.coeffDef_10, wittDef_5]
    rw [← e, pow_add, pow_mul]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not (primeFinsetDef_4 p (fun _ : α ⊕ β => n) b)
    (fun I => aux_sym_377 p 1 I < t) f
  have h_step_44008 : (primeFinsetDef_4 p (fun _ : α ⊕ β => n) b).filter (fun I => aux_sym_377 p 1 I < t) =
      primeFinsetDef_9 p _ t := by
    ext I
    rw [Finset.mem_filter, aux_iff_lem_1524, aux_iff_lem_1590]
    exact ⟨And.right, fun h => ⟨h.le.trans (by exact_mod_cast aux_sym_8993), h⟩⟩
  rw [h_step_44008, coeff_sum_eq_zero_of_witt_lem_2 den num hn h_step_36098 hA hV] at hsplit
  rw [aux_sym_8976, eq_neg_of_add_eq_zero_left hsplit]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun I hI => ?_)
  rw [Finset.mem_filter, aux_iff_lem_1524, not_lt] at hI
  obtain ⟨h_step_7938, h_step_55217⟩ := hI
  have hm := mem_of_coeff_lem_8 (aux_sym_8528.auxDef_402 p K n den num)
      (auxDef_224 p K n den num)
    (((n : ℝ) - 1) * c) (fun v => by
      rcases h : v.1.1 with a | l
      · simp [auxDef_224]
      · simpa [aux_sym_3308, h, mul_assoc] using
          coeff_mem_of_witt_mvpoly_lem_3 den num hden hnum l v.2) I
  have h_step_9111 : aux_decl_745 p K n (aux_sym_377 p 1 I) (aux_sym_8528.auxDef_402 p K n den num) ≤
      aux_sym_8528.submoduleDef_73 p K n t b (aux_sym_8528.auxDef_402 p K n den num) :=
    Submodule.map_mono fun Q hQ => ⟨aux_iff_lem_1923.2 fun a ha => (aux_iff_lem_956.1 hQ a ha).symm ▸ h_step_55217,
      aux_sym_6919.2 fun a ha => (aux_iff_lem_956.1 hQ a ha).symm ▸ h_step_7938⟩
  have hy := aux_sym_3570 (aux_mem_lem_2196 I hA) (aux_lem_33354 hn h_step_7938 hd₀)
  have hx := Submodule.mul_mem_mul (mul_le_mul' h_step_9111 le_rfl hm) hy
  rw [mul_assoc] at hx
  have hd := aux_le_lem_931 (p := p) (fun _ => zero_le_one) I
  have hle : ((n : ℝ) - 1) * c * aux_sym_377 p 1 I + ((b : ℝ) - aux_sym_377 p 1 I + n * c * (b - aux_sym_377 p 1 I)) ≤
      ((b + n * c * b : ℕ) : ℝ) := by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg c : (0 : ℝ) ≤ c) hd]
  have hfI : f I = ev K _ (auxDef_224 p K n den num) (monomial I 1) * (D p K I A *
      (wittDef_5 p K n (β := β) den).coeff 0 ^
        (n * (p ^ (n - 1) * b - aux_sym_8158 p I))) := by
    simp only [hf]
    ring
  rw [hfI]
  exact mul_le_mul' le_rfl
    (Submodule.mul_le.2 fun _ hx _ hy => aux_sym_6652 hle (aux_sym_3570 hx hy)) hx

end aux_sym_4781.AuxNs5543
