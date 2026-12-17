import Proofs.WittVector.WittMvpolyPoly19

noncomputable section
namespace aux_sym_5167.D
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem aux_sym_3449 {ω : ι → ℝ} {x y : ℝ} {Q : AuxStruct4 K dep} (h : Q ∈ submoduleDef_45 p dep K ω x) (hxy : x ≤ y) :
    Q ∈ submoduleDef_45 p dep K ω y :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h a ha).trans hxy

theorem aux_mem_lem_2473 (ω : ι → ℝ) (c : K) : (C c : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω 0 := by
  classical
  refine aux_sym_6919.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · subst h
    simp [aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_377]
  · exact absurd rfl ha

theorem aux_mem_lem_566 (v : aux_sym_384 dep) (e : ℕ) : (X v ^ e : AuxStruct4 K dep) ∈ submoduleDef_85 p dep K 1 (e * aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3308 p v) := by
  classical
  refine aux_iff_lem_956.2 fun a ha => ?_
  simp only [X_pow_eq_monomial, support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at ha
  subst ha
  rw [aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_377, Finsupp.weight_single, nsmul_eq_mul]
  simp

theorem aux_mem_lem_803 (v : aux_sym_384 dep) : (X v : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K 1 (aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3308 p v) := by
  have h := aux_mem_lem_566 (p := p) (K := K) v 1
  rw [pow_one, Nat.cast_one, one_mul] at h
  exact aux_sym_6919.2 fun a ha => (aux_iff_lem_956.1 h a ha).le

theorem sum_prod_mem_of_finset_lem_17 {σ : Type} (f : σ → AuxStruct4 K dep) {γ : ℝ} (hf : ∀ i, f i ∈ submoduleDef_45 p dep K 1 γ)
    (S : Finset σ) (e : σ → ℕ) : ∏ i ∈ S, f i ^ e i ∈ submoduleDef_45 p dep K 1 (∑ i ∈ S, (e i : ℝ) * γ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact aux_mem_lem_2473 1 1
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact aux_sym_3570 (aux_mem_lem_1507 (hf i) _) ih

theorem aeval_mem_lem_6 {σ : Type} (f : σ → AuxStruct4 K dep) {γ : ℝ} (hf : ∀ i, f i ∈ submoduleDef_45 p dep K 1 γ)
    {F : MvPolynomial σ K} {d : ℕ} (hF : F.IsHomogeneous d) : aeval f F ∈ submoduleDef_45 p dep K 1 (d * γ) := by
  classical
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ ?_
  have hd : (d : ℝ) = ∑ i ∈ s.support, (s i : ℝ) := by
    rw [← hF (mem_support_iff.1 hs)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [Finsupp.prod, hd, Finset.sum_mul]
  exact sum_prod_mem_of_finset_lem_17 f hf s.support s

end degrees


section aux_sym_1155
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem aux_eq_lem_15945 (x : ℕ) : ((p * x : ℕ) : ℝ) * (1 / p) = x := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_mul, mul_comm, ← mul_assoc, one_div_mul_cancel hp0, one_mul]

theorem aux_mem_lem_947 (l : Fin 5) : (X (aux_sym_1184 l 0) : AuxStruct4 K aux_decl_560) ∈ submoduleDef_45 p aux_decl_560 K 1 (1 / p) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := aux_mem_lem_803 (p := p) (K := K) (aux_sym_1184 l 0)
  have aux_sym_6589 : aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3308 p (aux_sym_1184 l 0) = 1 / p := by
    simp only [aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3308, aux_sym_1184, aux_decl_560, Fin.val_zero, zero_add, pow_one]
    rw [div_eq_div_iff (pow_ne_zero 2 hp0) hp0]
    ring
  rwa [aux_sym_6589] at h

omit [Fact p.Prime] in
theorem aux_eq_lem_5580 : aux_sym_2528 p aux_decl_560 K (X 0) = X (aux_sym_1184 0 0) ^ p := by
  rw [aux_sym_2528, aeval_X]
  simp [aux_sym_3790, aux_sym_1184, WittVector.coeff_mk]

theorem coeff_mem_of_witt_lem_20 (r : Fin 2 → WittVector p (AuxStruct4 K aux_decl_560)) {k : ℕ} (hk : 1 ≤ k)
    (v : aux_sym_384 (fun _ : Fin 2 => 2)) (e : ℕ) (he : (e : ℝ) * aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3308 p v = 1) :
    (r v.1.1).coeff v.1.2 ^ e ∈ aux_sym_8787 p K 2 k r := by
  have h := aux_mem_lem_566 (p := p) (K := K) v e
  rw [he] at h
  rw [aux_sym_8787, Submodule.mem_map]
  refine ⟨X v ^ e, Submodule.mem_inf.2 ⟨aux_iff_lem_1923.2 fun a ha => (aux_iff_lem_956.1 h a ha).ge,
    aux_sym_6919.2 fun a ha => (aux_iff_lem_956.1 h a ha).trans_le (by exact_mod_cast hk)⟩, ?_⟩
  simp [ev]

theorem coeff_mem_of_witt_lem_16 (r : Fin 2 → WittVector p (AuxStruct4 K aux_decl_560)) {k : ℕ} (hk : 1 ≤ k) (q : Fin 2) :
    (r q).coeff 0 ^ p ∈ aux_sym_8787 p K 2 k r ∧ (r q).coeff 1 ∈ aux_sym_8787 p K 2 k r := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨coeff_mem_of_witt_lem_20 r hk ⟨(q, 0), by norm_num⟩ p ?_, ?_⟩
  · simp only [aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3308, zero_add, pow_one]
    rw [sq, mul_div_assoc', div_self (mul_ne_zero hp0 hp0)]
  · have := coeff_mem_of_witt_lem_20 r hk ⟨(q, 1), by norm_num⟩ 1 (by
      simp only [aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3308, Nat.cast_one, one_mul]
      exact div_self (pow_ne_zero _ hp0))
    simpa using this


theorem aux_lem_30946 (hS : mvpolyEvalDef_10) {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ} (hΔ : Δ.IsHomogeneous δ)
    (aux_sym_3145 : MvPolynomial.eval ![0, 1] Δ ≠ 0) {i j : ℕ} (hij : i + j = p * (T * δ + n + 1)) :
    ∃ a b : AuxStruct4 K aux_decl_560, X (aux_sym_1184 0 0) ^ i * X (aux_sym_1184 2 0) ^ j =
      a * aeval ![X (aux_sym_1184 0 0), X (aux_sym_1184 2 0)] Δ ^ (p * T) + b * aux_sym_2528 p aux_decl_560 K (X 0) ^ (n + 1) ∧
      a ∈ submoduleDef_45 p aux_decl_560 K 1 ((n + 1 : ℕ) : ℝ) ∧ b ∈ submoduleDef_45 p aux_decl_560 K 1 ((T * δ : ℕ) : ℝ) := by
  have hp := (Fact.out : p.Prime)
  have h1 : 1 ≤ p * (n + 1) := Nat.mul_pos hp.pos n.succ_pos
  have hle : p * T * δ + (p * (n + 1) - 1) ≤ p * (T * δ + n + 1) :=
    calc p * T * δ + (p * (n + 1) - 1) ≤ p * T * δ + p * (n + 1) := Nat.add_le_add_left (Nat.sub_le _ _) _
      _ = p * (T * δ + n + 1) := by ring
  have hF : (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) K).IsHomogeneous (p * (T * δ + n + 1)) := by
    rw [← hij]
    exact (isHomogeneous_X_pow 0 i).mul (isHomogeneous_X_pow 1 j)
  obtain ⟨A, B, hAB, hA, hB⟩ := hS K Δ δ (p * T) (p * (n + 1) - 1) (p * (T * δ + n + 1)) hΔ aux_sym_3145 hle _ hF
  rw [Nat.sub_add_cancel h1] at hAB hB
  have eA : p * (T * δ + n + 1) - p * T * δ = p * (n + 1) := Nat.sub_eq_of_eq_add (by ring)
  have eB : p * (T * δ + n + 1) - p * (n + 1) = p * (T * δ) := Nat.sub_eq_of_eq_add (by ring)
  rw [eA] at hA
  rw [eB] at hB
  have hf : ∀ l, (![X (aux_sym_1184 0 0), X (aux_sym_1184 2 0)] : Fin 2 → AuxStruct4 K aux_decl_560) l ∈ submoduleDef_45 p aux_decl_560 K 1 (1 / p) := by
    intro l
    fin_cases l
    · simpa using aux_mem_lem_947 (p := p) (K := K) 0
    · simpa using aux_mem_lem_947 (p := p) (K := K) 2
  refine ⟨aeval ![X (aux_sym_1184 0 0), X (aux_sym_1184 2 0)] A, aeval ![X (aux_sym_1184 0 0), X (aux_sym_1184 2 0)] B, ?_, ?_, ?_⟩
  · have := congrArg (aeval ![X (aux_sym_1184 0 0), X (aux_sym_1184 2 0)] : MvPolynomial (Fin 2) K →ₐ[K] AuxStruct4 K aux_decl_560) hAB
    simp only [map_mul, map_pow, map_add, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [this, aux_eq_lem_5580, ← pow_mul]
  · have := aeval_mem_lem_6 _ hf hA
    rwa [aux_eq_lem_15945] at this
  · have := aeval_mem_lem_6 _ hf hB
    rwa [aux_eq_lem_15945] at this


theorem aeval_mem_of_mvpoly_eval_lem_3 (hS : mvpolyEvalDef_10) {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ} (hΔ : Δ.IsHomogeneous δ)
    (aux_sym_3145 : MvPolynomial.eval ![0, 1] Δ ≠ 0) :
    ∃ a b : AuxStruct4 K aux_decl_560, (X (aux_sym_1184 3 0) * X (aux_sym_1184 0 0) + X (aux_sym_1184 4 0) * X (aux_sym_1184 2 0)) ^ (p * (T * δ + n + 1)) =
      a * aeval ![X (aux_sym_1184 0 0), X (aux_sym_1184 2 0)] Δ ^ (p * T) + b * aux_sym_2528 p aux_decl_560 K (X 0) ^ (n + 1) ∧
      a ∈ submoduleDef_45 p aux_decl_560 K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ submoduleDef_45 p aux_decl_560 K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ)) := by
  rw [add_pow]
  refine Finset.sum_induction _ (fun y => ∃ a b : AuxStruct4 K aux_decl_560,
      y = a * aeval ![X (aux_sym_1184 0 0), X (aux_sym_1184 2 0)] Δ ^ (p * T) + b * aux_sym_2528 p aux_decl_560 K (X 0) ^ (n + 1) ∧
      a ∈ submoduleDef_45 p aux_decl_560 K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ submoduleDef_45 p aux_decl_560 K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ))) ?_ ?_ ?_
  · rintro _ _ ⟨a, b, rfl, ha, hb⟩ ⟨a', b', rfl, ha', hb'⟩
    exact ⟨a + a', b + b', by ring, add_mem ha ha', add_mem hb hb'⟩
  · exact ⟨0, 0, by ring, zero_mem _, zero_mem _⟩
  · intro i hi
    have hi' : i ≤ p * (T * δ + n + 1) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    obtain ⟨a, b, hab, ha, hb⟩ := aux_lem_30946 (p := p) hS hΔ aux_sym_3145 (Nat.add_sub_of_le hi')
    have hch : (((p * (T * δ + n + 1)).choose i : ℕ) : AuxStruct4 K aux_decl_560) ∈ submoduleDef_45 p aux_decl_560 K 1 0 := by
      rw [← map_natCast (C : K →+* AuxStruct4 K aux_decl_560)]
      exact aux_mem_lem_2473 1 _
    have hc := aux_sym_3570 (aux_sym_3570 hch (aux_mem_lem_1507 (aux_mem_lem_947 (p := p) (K := K) 3) i))
      (aux_mem_lem_1507 (aux_mem_lem_947 (p := p) (K := K) 4) (p * (T * δ + n + 1) - i))
    rw [zero_add, ← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hi', aux_eq_lem_15945] at hc
    refine ⟨_ * a, _ * b, ?_, aux_sym_3570 hc ha, aux_sym_3570 hc hb⟩
    linear_combination ((((p * (T * δ + n + 1)).choose i : ℕ) : AuxStruct4 K aux_decl_560) * X (aux_sym_1184 3 0) ^ i *
      X (aux_sym_1184 4 0) ^ (p * (T * δ + n + 1) - i)) * hab

theorem finset_sum_mem_lem_80 (m : K) (L : ℕ) :
    ∑ i ∈ Finset.range L, ((C m : AuxStruct4 K aux_decl_560) ^ p) ^ i *
      ((X (aux_sym_1184 3 0) * X (aux_sym_1184 0 0) + X (aux_sym_1184 4 0) * X (aux_sym_1184 2 0)) ^ p) ^ (L - 1 - i) ∈
      submoduleDef_45 p aux_decl_560 K 1 (2 * (L : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hη : (X (aux_sym_1184 3 0) * X (aux_sym_1184 0 0) + X (aux_sym_1184 4 0) * X (aux_sym_1184 2 0) : AuxStruct4 K aux_decl_560) ∈
      submoduleDef_45 p aux_decl_560 K 1 (1 / p + 1 / p) :=
    add_mem (aux_sym_3570 (aux_mem_lem_947 3) (aux_mem_lem_947 0))
      (aux_sym_3570 (aux_mem_lem_947 4) (aux_mem_lem_947 2))
  have h2 : (p : ℝ) * (1 / p + 1 / p) = 2 := by
    rw [mul_add, mul_one_div_cancel hp0]
    norm_num
  refine Submodule.sum_mem _ fun i hi => ?_
  have hm : ((C m : AuxStruct4 K aux_decl_560) ^ p) ^ i ∈ submoduleDef_45 p aux_decl_560 K 1 0 := by
    rw [← map_pow, ← map_pow]
    exact aux_mem_lem_2473 1 _
  have h := aux_sym_3570 hm (aux_mem_lem_1507 (aux_mem_lem_1507 hη p) (L - 1 - i))
  rw [h2] at h
  refine aux_sym_3449 h ?_
  have : ((L - 1 - i : ℕ) : ℝ) ≤ L := Nat.cast_le.2 (by omega)
  linarith

theorem aux_eq_lem_1823 {R : Type} [CommRing R] {M H P A E₀ E₁ D x w₀ w₁ e g a b : R} (hM : M = H + e * g)
    (hH : H = a * D + b * x) (hP : D * P = A * x + E₀ * w₀ + E₁ * w₁) :
    M * P = x * (a * A + b * P) + w₀ * (a * E₀) + w₁ * (a * E₁) + e * (g * P) := by
  linear_combination P * hM + P * hH + a * hP

end aux_sym_1155

theorem aux_lem_8824 : wittMvpolySubmoduleDef_29 := by
  intro p hp K hK h_step_19372 r m Δ P A aux_sym_5432 aux_sym_10280 δ T n c k hS hm hr1 hΔ aux_sym_3145 hP hA h_step_4308 aux_sym_4735 hrel aux_sym_6640 hk
  have hL := aeval_mem_of_mvpoly_eval_lem_3 (p := p) (K := K) hS hΔ aux_sym_3145 (T := T) (n := n)
  obtain ⟨a, b, hη, ha, hb⟩ := hL
  have hg := finset_sum_mem_lem_80 (p := p) m (T * δ + n + 1)
  have h1 : (C m : AuxStruct4 K aux_decl_560) ^ p - (X (aux_sym_1184 3 0) * X (aux_sym_1184 0 0) + X (aux_sym_1184 4 0) * X (aux_sym_1184 2 0)) ^ p =
      (r 1).coeff 0 ^ p := by
    rw [hr1, sub_pow_char]
  have h2 := geom_sum₂_mul ((C m : AuxStruct4 K aux_decl_560) ^ p)
    ((X (aux_sym_1184 3 0) * X (aux_sym_1184 0 0) + X (aux_sym_1184 4 0) * X (aux_sym_1184 2 0)) ^ p) (T * δ + n + 1)
  have aux_sym_4200 : (C m : AuxStruct4 K aux_decl_560) ^ (p * (T * δ + n + 1)) =
      (X (aux_sym_1184 3 0) * X (aux_sym_1184 0 0) + X (aux_sym_1184 4 0) * X (aux_sym_1184 2 0)) ^ (p * (T * δ + n + 1)) +
      (r 1).coeff 0 ^ p * ∑ i ∈ Finset.range (T * δ + n + 1), ((C m : AuxStruct4 K aux_decl_560) ^ p) ^ i *
        ((X (aux_sym_1184 3 0) * X (aux_sym_1184 0 0) + X (aux_sym_1184 4 0) * X (aux_sym_1184 2 0)) ^ p) ^ (T * δ + n + 1 - 1 - i) := by
    rw [pow_mul, pow_mul]
    linear_combination (-1 : AuxStruct4 K aux_decl_560) * h2 + (∑ i ∈ Finset.range (T * δ + n + 1), ((C m : AuxStruct4 K aux_decl_560) ^ p) ^ i *
      ((X (aux_sym_1184 3 0) * X (aux_sym_1184 0 0) + X (aux_sym_1184 4 0) * X (aux_sym_1184 2 0)) ^ p) ^ (T * δ + n + 1 - 1 - i)) * h1
  have aux_sym_8526 := aux_eq_lem_1823 aux_sym_4200 hη hrel
  have hk' : 2 * ((T * δ : ℕ) : ℝ) + 3 * n + 2 + c ≤ k := by
    have := hk
    rw [mul_assoc] at this
    exact_mod_cast this
  have hLr : ((T * δ + n + 1 : ℕ) : ℝ) = ((T * δ : ℕ) : ℝ) + n + 1 := by push_cast; ring
  have aux_sym_3331 : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
  have ht : (0 : ℝ) ≤ ((T * δ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  obtain ⟨hw0, hw1⟩ := coeff_mem_of_witt_lem_16 r aux_sym_6640 0
  have he := (coeff_mem_of_witt_lem_16 r aux_sym_6640 1).1
  have hmem : (C m : AuxStruct4 K aux_decl_560) ^ (p * (T * δ + n + 1)) * P ∈
      (Submodule.span K {aux_sym_2528 p aux_decl_560 K (X 0) ^ (n + 1)} ⊔ aux_sym_8787 p K 2 k r) * submoduleDef_45 p aux_decl_560 K 1 k := by
    rw [aux_sym_8526]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
      refine add_mem (aux_sym_3449 (aux_sym_3570 ha hA) ?_) (aux_sym_3449 (aux_sym_3570 hb hP) ?_) <;> linarith
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw0) (aux_sym_3449 (aux_sym_3570 ha h_step_4308) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw1) (aux_sym_3449 (aux_sym_3570 ha aux_sym_4735) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right he) (aux_sym_3449 (aux_sym_3570 hg hP) (by linarith))
  have hu : (m ^ (p * (T * δ + n + 1)))⁻¹ • ((C m : AuxStruct4 K aux_decl_560) ^ (p * (T * δ + n + 1)) * P) = P := by
    rw [← C_mul', ← mul_assoc, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hm), map_one, one_mul]
  rw [← hu]
  exact Submodule.smul_mem _ _ hmem

end aux_sym_5167.D
