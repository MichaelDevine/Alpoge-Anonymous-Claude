import Proofs.WittVector.WittMvpolyPoly60
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapEq14

noncomputable section
namespace aux_sym_4781.AuxNs6255
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem aux_sym_3449 {ω : ι → ℝ} {x y : ℝ} {Q : AuxStruct4 K dep} (h : Q ∈ submoduleDef_45 p dep K ω x)
    (hxy : x ≤ y) : Q ∈ submoduleDef_45 p dep K ω y :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h a ha).trans hxy

private theorem aux_mem_lem_2473 (ω : ι → ℝ) (c : K) : (C c : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω 0 := by
  classical
  refine aux_sym_6919.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · simp [← h, aux_sym_377]
  · exact absurd rfl ha

private theorem aux_mem_lem_566 (v : aux_sym_384 dep) (e : ℕ) :
    (X v ^ e : AuxStruct4 K dep) ∈ submoduleDef_85 p dep K 1 (e * aux_sym_3308 p v) := by
  refine aux_iff_lem_956.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), aux_sym_377,
    Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul]

private theorem aeval_mem_lem_6 {σ : Type} (f : σ → AuxStruct4 K dep) {γ : ℝ}
    (hf : ∀ i, f i ∈ submoduleDef_45 p dep K 1 γ) {F : MvPolynomial σ K} {d : ℕ} (hF : F.IsHomogeneous d) :
    aeval f F ∈ submoduleDef_45 p dep K 1 (d * γ) := by
  classical
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ ?_
  have hd : (d : ℝ) = ∑ i ∈ s.support, (s i : ℝ) := by
    rw [← hF (mem_support_iff.1 hs)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [Finsupp.prod, hd, Finset.sum_mul]
  induction s.support using Finset.induction_on with
  | empty => simpa using aux_mem_lem_2473 (p := p) (dep := dep) 1 (1 : K)
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact aux_sym_3570 (aux_mem_lem_1507 (hf i) _) ih

end degrees

section aux_sym_5969
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem aux_mem_lem_1266 (l : Fin 5) :
    (X (auxDef_1419 l 0) : AuxStruct4 K auxDef_7375) ∈ submoduleDef_45 p auxDef_7375 K 1 (1 / p) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := aux_mem_lem_566 (p := p) (K := K) (auxDef_1419 l 0) 1
  refine aux_sym_6919.2 fun a ha => (aux_iff_lem_956.1 (by simpa using h) a ha).le.trans_eq ?_
  simp only [aux_sym_3308, auxDef_1419, auxDef_7375, Fin.val_zero, zero_add, pow_one]
  field_simp

private theorem aux_eq_lem_15945 (x : ℕ) : ((p * x : ℕ) : ℝ) * (1 / p) = x := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  field_simp

omit [Fact p.Prime] in
private theorem aux_eq_lem_13528 :
    aux_sym_2528 p auxDef_7375 K (X 0) = X (auxDef_1419 0 0) ^ p := by
  simp [aux_sym_2528, aux_sym_3790, auxDef_1419, WittVector.coeff_mk]

private theorem coeff_mem_of_witt_lem_21 (r : Fin 2 → WittVector p (AuxStruct4 K auxDef_7375)) {k : ℕ} (hk : 1 ≤ k)
    (q : Fin 2) :
    (r q).coeff 0 ^ p ∈ aux_sym_5167.aux_sym_8787 p K 2 k r ∧ (r q).coeff 1 ∈ aux_sym_5167.aux_sym_8787 p K 2 k r :=
        by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have key : ∀ (v : aux_sym_384 (fun _ : Fin 2 => 2)) (e : ℕ), (e : ℝ) * aux_sym_3308 p v = 1 →
      (r v.1.1).coeff v.1.2 ^ e ∈ aux_sym_5167.aux_sym_8787 p K 2 k r := by
    intro v e he
    have h := aux_mem_lem_566 (p := p) (K := K) v e
    rw [he] at h
    rw [aux_sym_5167.aux_sym_8787, Submodule.mem_map]
    refine ⟨X v ^ e, Submodule.mem_inf.2 ⟨aux_iff_lem_1923.2 fun a ha => (aux_iff_lem_956.1 h a ha).ge,
      aux_sym_6919.2 fun a ha => (aux_iff_lem_956.1 h a ha).trans_le (by exact_mod_cast hk)⟩, ?_⟩
    simp [ev]
  refine ⟨key ⟨(q, 0), by norm_num⟩ p ?_, ?_⟩
  · simp only [aux_sym_3308, zero_add, pow_one]
    field_simp
  · simpa using key ⟨(q, 1), by norm_num⟩ 1 (by simp [aux_sym_3308, hp0])

private theorem aeval_mem_of_mvpoly_eval_lem {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ}
    (hΔ : Δ.IsHomogeneous δ) (aux_sym_3145 : eval ![0, 1] Δ ≠ 0) {i j : ℕ}
    (hij : i + j = p * (T * δ + n + 1)) :
    ∃ a b : AuxStruct4 K auxDef_7375, X (auxDef_1419 0 0) ^ i * X (auxDef_1419 2 0) ^ j =
      a * aeval ![X (auxDef_1419 0 0), X (auxDef_1419 2 0)] Δ ^ (p * T) +
        b * aux_sym_2528 p auxDef_7375 K (X 0) ^ (n + 1) ∧
      a ∈ submoduleDef_45 p auxDef_7375 K 1 ((n + 1 : ℕ) : ℝ) ∧ b ∈ submoduleDef_45 p auxDef_7375 K 1 ((T * δ : ℕ) : ℝ) := by
  have h1 : 1 ≤ p * (n + 1) := Nat.mul_pos (Fact.out : p.Prime).pos n.succ_pos
  have hF : (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) K).IsHomogeneous (p * (T * δ + n + 1)) :=
    hij ▸ (isHomogeneous_X_pow 0 i).mul (isHomogeneous_X_pow 1 j)
  obtain ⟨A, B, hAB, hA, hB⟩ := aux_sym_4781.mvpoly_eq_of_eval_lem (T := p * T)
    (n := p * (n + 1) - 1) hΔ aux_sym_3145 ((Nat.add_le_add_left (Nat.sub_le _ 1) _).trans_eq (by ring)) hF
  rw [Nat.sub_add_cancel h1] at hAB hB
  have eA : p * (T * δ + n + 1) - p * T * δ = p * (n + 1) := Nat.sub_eq_of_eq_add (by ring)
  have eB : p * (T * δ + n + 1) - p * (n + 1) = p * (T * δ) := Nat.sub_eq_of_eq_add (by ring)
  rw [eA] at hA
  rw [eB] at hB
  have hf : ∀ l, (![X (auxDef_1419 0 0), X (auxDef_1419 2 0)] : Fin 2 → AuxStruct4 K auxDef_7375) l ∈
      submoduleDef_45 p auxDef_7375 K 1 (1 / p) := by
    intro l
    fin_cases l <;> exact aux_mem_lem_1266 _
  refine ⟨aeval ![X (auxDef_1419 0 0), X (auxDef_1419 2 0)] A,
    aeval ![X (auxDef_1419 0 0), X (auxDef_1419 2 0)] B, ?_, ?_, ?_⟩
  · have := congrArg (aeval ![X (auxDef_1419 0 0), X (auxDef_1419 2 0)] :
      MvPolynomial (Fin 2) K →ₐ[K] AuxStruct4 K auxDef_7375) hAB
    simp only [map_mul, map_pow, map_add, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one] at this
    rw [this, aux_eq_lem_13528, ← pow_mul]
  · exact aux_eq_lem_15945 (p := p) (n + 1) ▸ aeval_mem_lem_6 _ hf hA
  · exact aux_eq_lem_15945 (p := p) (T * δ) ▸ aeval_mem_lem_6 _ hf hB

private theorem aeval_mem_of_mvpoly_eval_lem_2 {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ}
    (hΔ : Δ.IsHomogeneous δ) (aux_sym_3145 : eval ![0, 1] Δ ≠ 0) :
    ∃ a b : AuxStruct4 K auxDef_7375, (X (auxDef_1419 3 0) * X (auxDef_1419 0 0) +
        X (auxDef_1419 4 0) * X (auxDef_1419 2 0)) ^ (p * (T * δ + n + 1)) =
      a * aeval ![X (auxDef_1419 0 0), X (auxDef_1419 2 0)] Δ ^ (p * T) +
        b * aux_sym_2528 p auxDef_7375 K (X 0) ^ (n + 1) ∧
      a ∈ submoduleDef_45 p auxDef_7375 K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ submoduleDef_45 p auxDef_7375 K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ)) := by
  rw [add_pow]
  refine Finset.sum_induction _ (fun y => ∃ a b : AuxStruct4 K auxDef_7375,
      y = a * aeval ![X (auxDef_1419 0 0), X (auxDef_1419 2 0)] Δ ^ (p * T) +
        b * aux_sym_2528 p auxDef_7375 K (X 0) ^ (n + 1) ∧
      a ∈ submoduleDef_45 p auxDef_7375 K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ submoduleDef_45 p auxDef_7375 K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ))) ?_ ?_ ?_
  · rintro _ _ ⟨a, b, rfl, ha, hb⟩ ⟨a', b', rfl, ha', hb'⟩
    exact ⟨a + a', b + b', by ring, add_mem ha ha', add_mem hb hb'⟩
  · exact ⟨0, 0, by ring, zero_mem _, zero_mem _⟩
  · intro i hi
    have hi' : i ≤ p * (T * δ + n + 1) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    obtain ⟨a, b, hab, ha, hb⟩ := aeval_mem_of_mvpoly_eval_lem (p := p) hΔ aux_sym_3145 (Nat.add_sub_of_le hi')
    have hch : (((p * (T * δ + n + 1)).choose i : ℕ) : AuxStruct4 K auxDef_7375) ∈ submoduleDef_45 p auxDef_7375 K 1 0 := by
      rw [← map_natCast (C : K →+* AuxStruct4 K auxDef_7375)]
      exact aux_mem_lem_2473 1 _
    have hc := aux_sym_3570 (aux_sym_3570 hch (aux_mem_lem_1507 (aux_mem_lem_1266 (p := p) (K := K) 3) i))
      (aux_mem_lem_1507 (aux_mem_lem_1266 (p := p) (K := K) 4) (p * (T * δ + n + 1) - i))
    rw [zero_add, ← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hi', aux_eq_lem_15945] at hc
    refine ⟨_ * a, _ * b, ?_, aux_sym_3570 hc ha, aux_sym_3570 hc hb⟩
    linear_combination ((((p * (T * δ + n + 1)).choose i : ℕ) : AuxStruct4 K auxDef_7375) *
      X (auxDef_1419 3 0) ^ i * X (auxDef_1419 4 0) ^ (p * (T * δ + n + 1) - i)) * hab

private theorem finset_sum_mem_lem_23 (m : K) (L : ℕ) :
    ∑ i ∈ Finset.range L, ((C m : AuxStruct4 K auxDef_7375) ^ p) ^ i *
      ((X (auxDef_1419 3 0) * X (auxDef_1419 0 0) +
        X (auxDef_1419 4 0) * X (auxDef_1419 2 0)) ^ p) ^ (L - 1 - i) ∈
      submoduleDef_45 p auxDef_7375 K 1 (2 * (L : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hη : (X (auxDef_1419 3 0) * X (auxDef_1419 0 0) +
      X (auxDef_1419 4 0) * X (auxDef_1419 2 0) : AuxStruct4 K auxDef_7375) ∈
      submoduleDef_45 p auxDef_7375 K 1 (1 / p + 1 / p) :=
    add_mem (aux_sym_3570 (aux_mem_lem_1266 3) (aux_mem_lem_1266 0))
      (aux_sym_3570 (aux_mem_lem_1266 4) (aux_mem_lem_1266 2))
  refine Submodule.sum_mem _ fun i hi => ?_
  have hm : ((C m : AuxStruct4 K auxDef_7375) ^ p) ^ i ∈ submoduleDef_45 p auxDef_7375 K 1 0 := by
    rw [← map_pow, ← map_pow]
    exact aux_mem_lem_2473 1 _
  refine aux_sym_3449 (aux_sym_3570 hm (aux_mem_lem_1507 (aux_mem_lem_1507 hη p) (L - 1 - i))) ?_
  have : ((L - 1 - i : ℕ) : ℝ) ≤ L := Nat.cast_le.2 (by omega)
  have h2 : (p : ℝ) * (1 / p + 1 / p) = 2 := by field_simp; ring
  rw [h2]
  linarith

end aux_sym_5969

theorem mvpoly_submodule_mem_of_witt_lem {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    {r : Fin 2 → WittVector p (AuxStruct4 K auxDef_7375)} {m : K} {Δ : MvPolynomial (Fin 2) K}
    {P A aux_sym_5432 aux_sym_10280 : AuxStruct4 K auxDef_7375} {δ T n c k : ℕ} (hm : m ≠ 0)
    (hr : (r 1).coeff 0 = MvPolynomial.C m - (MvPolynomial.X (auxDef_1419 3 0) *
      MvPolynomial.X (auxDef_1419 0 0) + MvPolynomial.X (auxDef_1419 4 0) *
        MvPolynomial.X (auxDef_1419 2 0)))
    (hΔ : Δ.IsHomogeneous δ) (aux_sym_3145 : MvPolynomial.eval ![0, 1] Δ ≠ 0)
    (hP : P ∈ submoduleDef_45 p auxDef_7375 K 1 n) (hA : A ∈ submoduleDef_45 p auxDef_7375 K 1 c)
    (h_step_4308 : aux_sym_5432 ∈ submoduleDef_45 p auxDef_7375 K 1 c) (aux_sym_4735 : aux_sym_10280 ∈ submoduleDef_45 p auxDef_7375 K 1 c)
    (heq : MvPolynomial.aeval ![MvPolynomial.X (auxDef_1419 0 0),
        MvPolynomial.X (auxDef_1419 2 0)] Δ ^ (p * T) * P =
      A * aux_sym_2528 p auxDef_7375 K (MvPolynomial.X 0) ^ (n + 1) + aux_sym_5432 * (r 0).coeff 0 ^ p +
        aux_sym_10280 * (r 0).coeff 1)
    (hk : 1 ≤ k) (aux_sym_11025 : 2 * T * δ + 3 * n + 2 + c ≤ k) :
    P ∈ (Submodule.span K {aux_sym_2528 p auxDef_7375 K (MvPolynomial.X 0) ^ (n + 1)} ⊔ aux_sym_5167.aux_sym_8787 p K 2
        k r) *
      submoduleDef_45 p auxDef_7375 K 1 k := by
  obtain ⟨a, b, hη, ha, hb⟩ := aeval_mem_of_mvpoly_eval_lem_2 (p := p) (K := K) (T := T) (n := n) hΔ aux_sym_3145
  have hg := finset_sum_mem_lem_23 (p := p) m (T * δ + n + 1)
  set η : AuxStruct4 K auxDef_7375 := X (auxDef_1419 3 0) * X (auxDef_1419 0 0) +
    X (auxDef_1419 4 0) * X (auxDef_1419 2 0)
  set g := ∑ i ∈ Finset.range (T * δ + n + 1), ((C m : AuxStruct4 K auxDef_7375) ^ p) ^ i *
    (η ^ p) ^ (T * δ + n + 1 - 1 - i)
  have aux_sym_4200 : (C m : AuxStruct4 K auxDef_7375) ^ (p * (T * δ + n + 1)) =
      η ^ (p * (T * δ + n + 1)) + (r 1).coeff 0 ^ p * g := by
    rw [pow_mul, pow_mul, hr, sub_pow_char]
    linear_combination -geom_sum₂_mul ((C m : AuxStruct4 K auxDef_7375) ^ p) (η ^ p) (T * δ + n + 1)
  have aux_sym_8526 : (C m : AuxStruct4 K auxDef_7375) ^ (p * (T * δ + n + 1)) * P =
      aux_sym_2528 p auxDef_7375 K (X 0) ^ (n + 1) * (a * A + b * P) + (r 0).coeff 0 ^ p * (a * aux_sym_5432) +
        (r 0).coeff 1 * (a * aux_sym_10280) + (r 1).coeff 0 ^ p * (g * P) := by
    linear_combination P * aux_sym_4200 + P * hη + a * heq
  have hk' : 2 * ((T * δ : ℕ) : ℝ) + 3 * n + 2 + c ≤ k := by
    rw [mul_assoc] at aux_sym_11025
    exact_mod_cast aux_sym_11025
  have : (0 : ℝ) ≤ ((T * δ : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast at ha hb hg hk' this
  obtain ⟨hw0, hw1⟩ := coeff_mem_of_witt_lem_21 r hk 0
  have hmem : (C m : AuxStruct4 K auxDef_7375) ^ (p * (T * δ + n + 1)) * P ∈
      (Submodule.span K {aux_sym_2528 p auxDef_7375 K (X 0) ^ (n + 1)} ⊔ aux_sym_5167.aux_sym_8787 p K 2 k r) *
        submoduleDef_45 p auxDef_7375 K 1 k := by
    rw [aux_sym_8526]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
        (add_mem (aux_sym_3449 (aux_sym_3570 ha hA) ?_) (aux_sym_3449 (aux_sym_3570 hb hP) ?_)) <;>
      linarith
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw0)
        (aux_sym_3449 (aux_sym_3570 ha h_step_4308) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw1)
        (aux_sym_3449 (aux_sym_3570 ha aux_sym_4735) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right (coeff_mem_of_witt_lem_21 r hk 1).1)
        (aux_sym_3449 (aux_sym_3570 hg hP) (by linarith))
  have hu : (m ^ (p * (T * δ + n + 1)))⁻¹ • ((C m : AuxStruct4 K auxDef_7375) ^ (p * (T * δ + n + 1)) * P) =
      P := by
    rw [← C_mul', ← mul_assoc, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hm), map_one,
      one_mul]
  exact hu ▸ Submodule.smul_mem _ _ hmem

end aux_sym_4781.AuxNs6255
