import Proofs.Weierstrass.WeierstrassNumberFieldPoly2

namespace aux_sym_5167.AuxNs919

open NumberField IsDedekindDomain Module Polynomial Real aux_sym_4157

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  {S : Finset (HeightOneSpectrum (𝓞 F))} {ε : ℝ} {A m n : ℕ} {f : F[X]}

open Height in
private theorem place_ring_hom_eq_lem_5 (x : Fin 2 → F) :
    ∏ v : InfinitePlace F, (⨆ i, v (x i)) ^ v.mult = ∏ φ : F →+* ℂ, ⨆ i, ‖φ (x i)‖ := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← InfinitePlace.card_filter_mk_eq, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun φ hφ => ?_
  rw [← (Finset.mem_filter.mp hφ).2]
  rfl

private theorem finrank_ring_hom_eq_lem (g : (F →+* ℂ) → ℝ) :
    ∏ φ : K →+* ℂ, g (φ.comp (algebraMap F K)) = (∏ ψ : F →+* ℂ, g ψ) ^ finrank F K := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ fun φ : K →+* ℂ => φ.comp (algebraMap F K),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun ψ _ => ?_
  rw [Finset.prod_congr rfl fun φ hφ => congrArg g (Finset.mem_filter.mp hφ).2, Finset.prod_const]
  congr 1
  let _ : Algebra F ℂ := ψ.toAlgebra
  rw [← AlgHom.card F K ℂ, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  simp only [← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun φ => { φ.1 with commutes' := fun r => DFunLike.congr_fun φ.2 r }
      invFun := fun φ => ⟨φ.toRingHom, RingHom.ext φ.commutes⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

open Height in
private theorem ideal_i_sup_lem {x : Fin 2 → 𝓞 F} (hx : x ≠ 0) :
    mulHeight (fun i => (x i : F)) * (Ideal.span (Set.range x)).absNorm =
      ∏ φ : F →+* ℂ, ⨆ i, ‖φ (x i)‖ := by
  have hx' : (fun i => (x i : F)) ≠ 0 := fun h => hx (funext fun i => by
    simpa using congrFun h i)
  rw [NumberField.mulHeight_eq hx', place_ring_hom_eq_lem_5, mul_assoc, mul_comm _ (_ : ℝ),
    mul_comm (finprod _), absNorm_mul_finprod_finitePlace_eq_one hx, one_mul]

open Height in
private theorem finrank_alg_hom_eq_lem_18 (z : F) :
    mulHeight₁ (algebraMap F K z) = mulHeight₁ z ^ finrank F K := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) z
  have aux_sym_3389 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  let x : Fin 2 → 𝓞 F := ![a, b]
  have hx : x ≠ 0 := fun h => aux_sym_3389 (congrFun h 1)
  let y : Fin 2 → 𝓞 K := fun i => algebraMap (𝓞 F) (𝓞 K) (x i)
  have hy : y ≠ 0 := fun h => aux_sym_3389 (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 K)
    ((congrFun h 1).trans (map_zero _).symm))
  have h1 := ideal_i_sup_lem hx
  have h2 := ideal_i_sup_lem hy
  have e : Ideal.span (Set.range y) = (Ideal.span (Set.range x)).map (algebraMap (𝓞 F) (𝓞 K)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [e, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K] at h2
  have h3 := finrank_ring_hom_eq_lem (K := K) fun ψ : F →+* ℂ => ⨆ i, ‖ψ (x i)‖
  have n0 : ((Ideal.span (Set.range x)).absNorm : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_eq_bot]
    exact fun h => aux_sym_3389 (h _ ⟨1, rfl⟩)
  rw [map_div₀, mulHeight₁_div_eq_mulHeight, mulHeight₁_div_eq_mulHeight]
  have ex : ![algebraMap (𝓞 F) F a, algebraMap (𝓞 F) F b] = fun i => (x i : F) := by
    ext i; fin_cases i <;> rfl
  have aux_sym_5223 : ![algebraMap F K (algebraMap (𝓞 F) F a), algebraMap F K (algebraMap (𝓞 F) F b)] =
      fun i => (y i : K) := by
    ext i; fin_cases i <;> rfl
  rw [ex, aux_sym_5223]
  refine mul_right_cancel₀ (pow_ne_zero (finrank F K) n0) ?_
  rw [← mul_pow, h1, ← h3, ← Nat.cast_pow, h2]
  rfl

private theorem finrank_lt_lem_9 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos

theorem aux_sym_6339 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) finrank_lt_lem_9.le

omit [Algebra F K] in
theorem aux_eq_lem_6672 (φ : F →+* K) (x : F) : ht (φ x) = ht x := by
  let _ : Algebra F K := φ.toAlgebra
  have h : Height.mulHeight₁ (φ x) = _ := finrank_alg_hom_eq_lem_18 (K := K) x
  have hF : (0 : ℝ) < finrank ℚ F := finrank_lt_lem_9
  have hK : (0 : ℝ) < finrank ℚ K := finrank_lt_lem_9
  have e : (finrank ℚ F : ℝ) * finrank F K = finrank ℚ K := by
    exact_mod_cast finrank_mul_finrank ℚ F K
  rw [ht, ht, Height.logHeight₁_eq_log_mulHeight₁, Height.logHeight₁_eq_log_mulHeight₁, h, log_pow,
    div_eq_div_iff hK.ne' hF.ne', ← e]
  ring

theorem aux_sym_1665 (x : F) : ht (-x) = ht x := by
  rw [ht, ht, Height.logHeight₁_neg]

theorem aux_lem_7544 (x : F) : ht x⁻¹ = ht x := by
  rw [ht, ht, Height.logHeight₁_inv]

theorem aux_eq_lem_12976 (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  rw [ht, ht, Height.logHeight₁_pow, mul_div_assoc]

private theorem aux_sym_2091 : ht (0 : F) = 0 := by simp [ht]

private theorem aux_sym_7452 : ht (1 : F) = 0 := by simp [ht]

private theorem log_card_le_of_finset_lem_16 {ι : Type} (s : Finset ι) (x : ι → F) :
    ht (∑ i ∈ s, x i) ≤ log s.card + ∑ i ∈ s, ht (x i) := by
  have h := Height.logHeight₁_sum_le s x
  have hF : (0 : ℝ) < finrank ℚ F := finrank_lt_lem_9
  rw [totalWeight_eq_finrank] at h
  simp only [ht]
  rw [← Finset.sum_div, div_le_iff₀ hF, add_mul, div_mul_cancel₀ _ hF.ne', mul_comm]
  exact h

private theorem log_le_lem_657 (x y : F) : ht (x - y) ≤ log 2 + ht x + ht y := by
  have h := log_card_le_of_finset_lem_16 Finset.univ ![x, -y]
  simpa [sub_eq_add_neg, aux_sym_1665, add_assoc] using h

theorem aux_lem_21960 (n : ℕ) : ht (n : F) ≤ n := by
  have h := log_card_le_of_finset_lem_16 (Finset.range n) fun _ => (1 : F)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, aux_sym_7452, mul_zero, add_zero] at h
  exact h.trans (log_le_self n.cast_nonneg)

theorem aux_sym_8418 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) finrank_lt_lem_9.le

theorem sum_le_of_finset_lem_83 {ι : Type} (s : Finset ι) {x : ι → F} {B : ℝ} (h : ∀ i ∈ s, ht (x i) ≤ B) :
    ht (∑ i ∈ s, x i) ≤ s.card * (B + 1) := by
  have h1 := Finset.sum_le_card_nsmul s _ B h
  have h2 : log (s.card : ℝ) ≤ s.card := log_le_self s.card.cast_nonneg
  rw [nsmul_eq_mul] at h1
  linarith [log_card_le_of_finset_lem_16 s x]

theorem log_le_of_ring_hom_complex_lem_2 {x : F} (hx : IsIntegral ℤ x) {B : ℝ} (hB : 1 ≤ B) (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) :
    ht x ≤ log B := by
  let y : Fin 2 → 𝓞 F := ![⟨x, hx⟩, 1]
  have hy : y ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  have h1 := ideal_i_sup_lem hy
  have e : Ideal.span (Set.range y) = ⊤ := (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨1, rfl⟩)
  have aux_sym_5223 : (fun i => (y i : F)) = ![x, 1] := by
    ext i; fin_cases i <;> rfl
  rw [e, Ideal.absNorm_top, Nat.cast_one, mul_one, aux_sym_5223, ← Height.mulHeight₁_eq_mulHeight] at h1
  have h2 : Height.mulHeight₁ x ≤ B ^ finrank ℚ F := by
    rw [h1, ← Embeddings.card F ℂ, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun φ _ => Real.iSup_nonneg fun _ => norm_nonneg _) fun φ _ =>
      ciSup_le fun i => ?_
    fin_cases i
    · exact h φ
    · simpa [y] using hB
  rw [ht, div_le_iff₀ finrank_lt_lem_9, mul_comm, ← log_pow]
  exact log_le_log (Height.mulHeight₁_pos x) h2

private theorem card_coeff_le_of_multiset_lem {B : ℝ} (hB : 0 ≤ B) (s : Multiset F) (h : ∀ x ∈ s, ht x ≤ B) (i : ℕ) :
    ht ((s.map fun a => X - C a).prod.coeff i) ≤ 2 ^ s.card * (s.card * B + 1) - 1 := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
    rcases i with _ | i <;> simp [aux_sym_2091, aux_sym_7452, coeff_one]
  | cons a s ih =>
    have ih := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have ha := h a (Multiset.mem_cons_self a s)
    have h2 : log 2 ≤ 1 := by linarith [log_two_lt_d9]
    have h3 : (1 : ℝ) ≤ 2 ^ s.card := one_le_pow₀ one_le_two
    have h4 : B ≤ 2 ^ s.card * B := le_mul_of_one_le_left hB h3
    have h5 : ht ((X * (s.map fun a => X - C a).prod).coeff i) ≤ 2 ^ s.card * (s.card * B + 1) - 1 := by
      rcases i with _ | i
      · rw [coeff_X_mul_zero, aux_sym_2091]
        exact (aux_sym_6339 _).trans (ih 0)
      · rw [coeff_X_mul]
        exact ih i
    rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, coeff_sub, coeff_C_mul, Multiset.card_cons]
    refine (log_le_lem_657 _ _).trans ?_
    have aux_sym_10106 := aux_sym_8418 a ((s.map fun a => X - C a).prod.coeff i)
    have h7 := ih i
    push_cast
    rw [pow_succ]
    nlinarith

theorem coeff_le_lem_3 (hf : f.Monic) (hs : (f.map (algebraMap F K)).Splits) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x : K, aeval x f = 0 → ht x ≤ B) (i : ℕ) :
    ht (f.coeff i) ≤ 2 ^ f.natDegree * (f.natDegree * B + 1) := by
  have hm := hf.map (algebraMap F K)
  have h1 := card_coeff_le_of_multiset_lem hB (f.map (algebraMap F K)).roots (fun x hx => h x (by
    simpa [IsRoot.def, eval_map_algebraMap] using (mem_roots'.1 hx).2)) i
  rw [← hs.eq_prod_roots_of_monic hm, ← hs.natDegree_eq_card_roots, coeff_map, aux_eq_lem_6672,
    hf.natDegree_map] at h1
  linarith

theorem aux_le_lem_591 (x : F) : ht (256 * (x ^ 2 - x + 1) ^ 3 / (x ^ 2 * (x - 1) ^ 2)) ≤ 6 * ht x + 10 := by
  have hx := aux_sym_6339 x
  rcases eq_or_ne (x * (1 - x)) 0 with h0 | h0
  · rw [show x ^ 2 * (x - 1) ^ 2 = (x * (1 - x)) ^ 2 by ring, h0, zero_pow two_ne_zero, div_zero, aux_sym_2091]
    linarith
  have e : 256 * (x ^ 2 - x + 1) ^ 3 / (x ^ 2 * (x - 1) ^ 2) =
      (1 - -1) ^ 8 * ((1 - x * (1 - x)) * ((x * (1 - x))⁻¹ - 1) ^ 2) := by
    rw [show x ^ 2 * (x - 1) ^ 2 = (x * (1 - x)) ^ 2 by ring, show x ^ 2 - x + 1 = 1 - x * (1 - x) by ring]
    generalize x * (1 - x) = u at h0
    field_simp
    ring
  have h1 := log_le_lem_657 1 x
  have h2 := aux_sym_8418 x (1 - x)
  generalize x * (1 - x) = u at e h2
  have h3 := log_le_lem_657 1 u
  have h4 := log_le_lem_657 u⁻¹ 1
  have h5 := log_le_lem_657 (1 : F) (-1)
  have aux_sym_10106 := aux_sym_8418 (1 - u) ((u⁻¹ - 1) ^ 2)
  have h7 := aux_sym_8418 ((1 - -1) ^ 8) ((1 - u) * (u⁻¹ - 1) ^ 2)
  simp only [aux_eq_lem_12976, aux_lem_7544, aux_sym_1665, aux_sym_7452, Nat.cast_ofNat] at h1 h3 h4 h5 aux_sym_10106 h7
  have h_step_21241 : log 2 ≤ 7 / 10 := by linarith [log_two_lt_d9]
  rw [e]
  generalize u⁻¹ = w at h4 aux_sym_10106 h7 ⊢
  generalize (1 : F) - -1 = t at h5 h7 ⊢
  linarith

end aux_sym_5167.AuxNs919
