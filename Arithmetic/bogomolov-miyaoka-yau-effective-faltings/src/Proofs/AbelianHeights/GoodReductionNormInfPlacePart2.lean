import Proofs.AbelianHeights.AbcStatementNaturalRadical

namespace Arithmetic2.GoodReduction

open NumberField IsDedekindDomain Module Polynomial Real AbcStatement

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  {S : Finset (HeightOneSpectrum (𝓞 F))} {ε : ℝ} {A m n : ℕ} {f : F[X]}

open Height in
private theorem norm_prop_of_inf_place_prod_lem_4 (x : Fin 2 → F) :
    ∏ v : InfinitePlace F, (⨆ i, v (x i)) ^ v.mult = ∏ φ : F →+* ℂ, ⨆ i, ‖φ (x i)‖ := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← InfinitePlace.card_filter_mk_eq, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun φ hφ => ?_
  rw [← (Finset.mem_filter.mp hφ).2]
  rfl

private theorem finrank_prop_of_prod_lem (g : (F →+* ℂ) → ℝ) :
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
private theorem inf_place_prop_of_ideal_prod_lem {x : Fin 2 → 𝓞 F} (hx : x ≠ 0) :
    mulHeight (fun i => (x i : F)) * (Ideal.span (Set.range x)).absNorm =
      ∏ φ : F →+* ℂ, ⨆ i, ‖φ (x i)‖ := by
  have hx' : (fun i => (x i : F)) ≠ 0 := fun h => hx (funext fun i => by
    simpa using congrFun h i)
  rw [NumberField.mulHeight_eq hx', norm_prop_of_inf_place_prod_lem_4, mul_assoc, mul_comm _ (_ : ℝ),
    mul_comm (finprod _), absNorm_mul_finprod_finitePlace_eq_one hx, one_mul]

open Height in
private theorem finrank_eq_lem_314 (z : F) :
    mulHeight₁ (algebraMap F K z) = mulHeight₁ z ^ finrank F K := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) z
  have matrix_linear_eq_lem_4104 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  let x : Fin 2 → 𝓞 F := ![a, b]
  have hx : x ≠ 0 := fun h => matrix_linear_eq_lem_4104 (congrFun h 1)
  let y : Fin 2 → 𝓞 K := fun i => algebraMap (𝓞 F) (𝓞 K) (x i)
  have hy : y ≠ 0 := fun h => matrix_linear_eq_lem_4104 (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 K)
    ((congrFun h 1).trans (map_zero _).symm))
  have h1 := inf_place_prop_of_ideal_prod_lem hx
  have h2 := inf_place_prop_of_ideal_prod_lem hy
  have e : Ideal.span (Set.range y) = (Ideal.span (Set.range x)).map (algebraMap (𝓞 F) (𝓞 K)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [e, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K] at h2
  have h3 := finrank_prop_of_prod_lem (K := K) fun ψ : F →+* ℂ => ⨆ i, ‖ψ (x i)‖
  have n0 : ((Ideal.span (Set.range x)).absNorm : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_eq_bot]
    exact fun h => matrix_linear_eq_lem_4104 (h _ ⟨1, rfl⟩)
  rw [map_div₀, mulHeight₁_div_eq_mulHeight, mulHeight₁_div_eq_mulHeight]
  have ex : ![algebraMap (𝓞 F) F a, algebraMap (𝓞 F) F b] = fun i => (x i : F) := by
    ext i; fin_cases i <;> rfl
  have mvpolyPolyMvpolyDef_202 : ![algebraMap F K (algebraMap (𝓞 F) F a), algebraMap F K (algebraMap (𝓞 F) F b)] =
      fun i => (y i : K) := by
    ext i; fin_cases i <;> rfl
  rw [ex, mvpolyPolyMvpolyDef_202]
  refine mul_right_cancel₀ (pow_ne_zero (finrank F K) n0) ?_
  rw [← mul_pow, h1, ← h3, ← Nat.cast_pow, h2]
  rfl

private theorem finrank_le_lem_224 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos

omit [Algebra F K] in
theorem linear_recurrence_eq_lem_410 (φ : F →+* K) (x : F) : ht (φ x) = ht x := by
  let _ : Algebra F K := φ.toAlgebra
  have h : Height.mulHeight₁ (φ x) = _ := finrank_eq_lem_314 (K := K) x
  have hF : (0 : ℝ) < finrank ℚ F := finrank_le_lem_224
  have hK : (0 : ℝ) < finrank ℚ K := finrank_le_lem_224
  have e : (finrank ℚ F : ℝ) * finrank F K = finrank ℚ K := by
    exact_mod_cast finrank_mul_finrank ℚ F K
  rw [ht, ht, Height.logHeight₁_eq_log_mulHeight₁, Height.logHeight₁_eq_log_mulHeight₁, h, log_pow,
    div_eq_div_iff hK.ne' hF.ne', ← e]
  ring

private theorem log_height_log_eq_zero_lem_2 : ht (1 : F) = 0 := by simp [ht]

private theorem card_sum_le_lem_122 {ι : Type} (s : Finset ι) (x : ι → F) :
    ht (∑ i ∈ s, x i) ≤ log s.card + ∑ i ∈ s, ht (x i) := by
  have h := Height.logHeight₁_sum_le s x
  have hF : (0 : ℝ) < finrank ℚ F := finrank_le_lem_224
  rw [totalWeight_eq_finrank] at h
  simp only [ht]
  rw [← Finset.sum_div, div_le_iff₀ hF, add_mul, div_mul_cancel₀ _ hF.ne', mul_comm]
  exact h

theorem log_abs_le_lem_140 (n : ℕ) : ht (n : F) ≤ n := by
  have h := card_sum_le_lem_122 (Finset.range n) fun _ => (1 : F)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, log_height_log_eq_zero_lem_2, mul_zero,
    add_zero] at h
  exact h.trans (log_le_self n.cast_nonneg)

theorem abelian_heights_le_of_norm_lem_6 {x : F} (hx : IsIntegral ℤ x) {B : ℝ} (hB : 1 ≤ B) (h : ∀ φ : F →+* ℂ,
    ‖φ x‖ ≤ B) :
    ht x ≤ log B := by
  let y : Fin 2 → 𝓞 F := ![⟨x, hx⟩, 1]
  have hy : y ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  have h1 := inf_place_prop_of_ideal_prod_lem hy
  have e : Ideal.span (Set.range y) = ⊤ := (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨1, rfl⟩)
  have mvpolyPolyMvpolyDef_202 : (fun i => (y i : F)) = ![x, 1] := by
    ext i; fin_cases i <;> rfl
  rw [e, Ideal.absNorm_top, Nat.cast_one, mul_one, mvpolyPolyMvpolyDef_202, ← Height.mulHeight₁_eq_mulHeight] at h1
  have h2 : Height.mulHeight₁ x ≤ B ^ finrank ℚ F := by
    rw [h1, ← Embeddings.card F ℂ, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun φ _ => Real.iSup_nonneg fun _ => norm_nonneg _) fun φ _ =>
      ciSup_le fun i => ?_
    fin_cases i
    · exact h φ
    · simpa [y] using hB
  rw [ht, div_le_iff₀ finrank_le_lem_224, mul_comm, ← log_pow]
  exact log_le_log (Height.mulHeight₁_pos x) h2

end Arithmetic2.GoodReduction
