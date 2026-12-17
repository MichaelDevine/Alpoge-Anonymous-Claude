import Proofs.WittVector.WittMvpolySubmodule29

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs3678

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
theorem aux_eq_lem_6118 {v : aux_sym_384 dep} {k : ℕ} {a : aux_sym_87 dep} (ha : a ∈ ((X v ^ k : AuxStruct4 K dep)).support) :
    aux_sym_377 p 1 a = k * aux_sym_3308 p v := by
  classical
  rw [X_pow_eq_monomial] at ha
  have := support_monomial_subset ha
  rw [Finset.mem_singleton] at this
  subst this
  simp [aux_sym_377, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem aux_sym_6652 {γ γ' : ℝ} (h : γ ≤ γ') {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K 1 γ) : Q ∈ submoduleDef_45 p dep K 1 γ' :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

def aux_sym_1010 {n : ℕ} (hn : 0 < n) (l : ι) : aux_sym_384 fun _ : ι => n := ⟨(l, 0), hn⟩

theorem aux_eq_lem_870 {n : ℕ} (hn : 0 < n) (l : ι) :
    ((p ^ (n - 1) : ℕ) : ℝ) * aux_sym_3308 p (aux_sym_1010 hn l) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ]; congr 1; omega
  simp only [aux_sym_3308, aux_sym_1010, Nat.cast_pow, hpn, zero_add, pow_one]
  field_simp

theorem aux_eq_lem_2219 {n : ℕ} (hn : 0 < n) (l : ι) (t : ℕ) {a : aux_sym_87 fun _ : ι => n}
    (ha : a ∈ ((X (aux_sym_1010 hn l) ^ (p ^ (n - 1) * t) : AuxStruct4 K fun _ : ι => n)).support) : aux_sym_377 p 1 a = t := by
  rw [aux_eq_lem_6118 ha, Nat.cast_mul, mul_comm ((p ^ (n - 1) : ℕ) : ℝ), mul_assoc, aux_eq_lem_870, mul_one]

theorem aux_mem_lem_2626 {n : ℕ} (hn : 0 < n) (l : ι) :
    (X (aux_sym_1010 hn l) ^ p ^ (n - 1) : AuxStruct4 K fun _ : ι => n) ∈ submoduleDef_45 p (fun _ : ι => n) K 1 1 := by
  refine aux_sym_6919.2 fun a ha => ?_
  rw [← mul_one (p ^ (n - 1))] at ha
  rw [aux_eq_lem_2219 hn l 1 ha, Nat.cast_one]
end degrees

variable {p : ℕ} [Fact p.Prime] {ν κ : Type} {n : ℕ}

theorem aux_lem_25201 (hn : 0 < n) (l : ν) :
    aux_sym_2528 p (fun _ : ν => n) (aux_sym_1256.aux_sym_7932 p) (X l) = X (aux_sym_1010 hn l) ^ p ^ (n - 1) := by
  simp [aux_sym_2528, aux_sym_3790, aux_sym_1010, hn]

theorem coeff_eval_lem_5 (hn : 0 < n) (m : AuxNs265 p) (a b c : ν) :
    (eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : ν => n) (aux_sym_1256.aux_sym_7932 p)) (C m * X a - X b * X c)).coeff 0 =
      C (m.coeff 0) * X (aux_sym_1010 hn a) - X (aux_sym_1010 hn b) * X (aux_sym_1010 hn c) := by
  change WittVector.constantCoeff _ = _
  simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, map_sub, map_mul]
  simp [WittVector.map_coeff, aux_sym_3790, aux_sym_1010, hn]

theorem aux_mem_lem_1420 {γ : ℝ} (N : ℕ) {Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ν => n}
    (hQ : Q ∈ submoduleDef_45 p (fun _ : ν => n) (aux_sym_1256.aux_sym_7932 p) 1 γ) :
    (N : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ν => n) * Q ∈ submoduleDef_45 p (fun _ : ν => n) (aux_sym_1256.aux_sym_7932 p) 1 γ := by
  rw [← nsmul_eq_mul]
  exact nsmul_mem hQ N

theorem coeff_mem_lem_29 (hn : 0 < n) (r : aux_sym_3628 p κ (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ν => n)) (i : κ) {t k' : ℕ}
    (ht : 1 ≤ t) (aux_sym_3163 : t ≤ k') : ((r i).coeff 0 ^ p ^ (n - 1)) ^ t ∈ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k' r := by
  rw [← pow_mul, aux_sym_8787]
  refine ⟨X (aux_sym_1010 hn i) ^ (p ^ (n - 1) * t), ⟨aux_iff_lem_1923.2 fun a ha => ?_, aux_sym_6919.2 fun a ha => ?_⟩, ?_⟩
  · rw [aux_eq_lem_2219 hn i t ha]; exact_mod_cast ht
  · rw [aux_eq_lem_2219 hn i t ha]; exact_mod_cast aux_sym_3163
  · change ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n) r (X (aux_sym_1010 hn i) ^ _) = _
    rw [map_pow, ev, aeval_X]
    rfl

end AuxNs3678

open AuxNs3678 in
theorem aux_lem_18723 : AuxNs3678 := by
  intro p _ ν κ n k k' g r i m a b c hn hm hgk hk hr
  rw [aux_lem_25201 hn a, aux_lem_25201 hn b]
  have hR : (r i).coeff 0 = C (m.coeff 0) * X (aux_sym_1010 hn a) - X (aux_sym_1010 hn b) * X (aux_sym_1010 hn c) := by
    rw [hr, coeff_eval_lem_5 hn]
  have hm0 : m.coeff 0 ≠ 0 := (hm.map WittVector.constantCoeff).ne_zero
  have hc0 : m.coeff 0 ^ p ^ (n - 1) ≠ 0 := pow_ne_zero _ hm0
  have h_step_34589 : (r i).coeff 0 ^ p ^ (n - 1) = C (m.coeff 0 ^ p ^ (n - 1)) * X (aux_sym_1010 hn a) ^ p ^ (n - 1) -
      X (aux_sym_1010 hn b) ^ p ^ (n - 1) * X (aux_sym_1010 hn c) ^ p ^ (n - 1) := by
    rw [hR, sub_pow_char_pow, mul_pow, mul_pow, map_pow]
  have hA : X (aux_sym_1010 hn a) ^ p ^ (n - 1) = C (m.coeff 0 ^ p ^ (n - 1))⁻¹ *
      ((r i).coeff 0 ^ p ^ (n - 1) + X (aux_sym_1010 hn b) ^ p ^ (n - 1) * X (aux_sym_1010 hn c) ^ p ^ (n - 1)) := by
    rw [h_step_34589, sub_add_cancel, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]
  rw [Submodule.mul_le]
  intro x hx y hy
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [smul_mul_assoc]
  refine Submodule.smul_mem _ s ?_
  rw [hA, mul_pow, ← map_pow, mul_assoc, ← smul_eq_C_mul, add_pow, Finset.sum_mul]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t ht => ?_)
  have aux_sym_1552 : t ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
  have hb := aux_mem_lem_2626 (p := p) (K := aux_sym_1256.aux_sym_7932 p) hn b
  have hc := aux_mem_lem_2626 (p := p) (K := aux_sym_1256.aux_sym_7932 p) hn c
  rcases Nat.eq_zero_or_pos t with rfl | aux_sym_9449
  · rw [pow_zero, one_mul, Nat.sub_zero, mul_pow, show ∀ u v w z : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
    refine aux_sym_6652 ?_ (aux_sym_3570 (aux_mem_lem_1420 _ (aux_mem_lem_1507 hc g)) hy)
    have : g + k ≤ k' := by omega
    have : ((g + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast at this
    linarith
  · rw [show ∀ u v w z : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_right (coeff_mem_lem_29 hn r i aux_sym_9449 (k' := k') (by omega))) ?_
    refine aux_sym_6652 ?_ (aux_sym_3570 (aux_mem_lem_1420 _ (aux_mem_lem_1507 (aux_sym_3570 hb hc) (g - t))) hy)
    have : (g - t) * 2 + k ≤ k' := by omega
    have : (((g - t) * 2 + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast [Nat.cast_sub aux_sym_1552] at this ⊢
    linarith
end aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
