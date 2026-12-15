module
public import Proofs.ArtinGalois.ExplicitConstantsFormArtinGaloisLe

@[expose] public section

open NumberField Module Height

namespace Corollaries.SumProduct.ExplicitConstantsForm

private def submoduleProdDef_2 {K : Type*} [Mul K] [One K] {k : ℕ} (v : Fin k → K) : ℕ → Set K
  | 0 => {1}
  | n + 1 => submoduleProdDef_2 v n ∪ ⋃ i, (fun x => v i * x) '' submoduleProdDef_2 v n

variable {K : Type*} [Field K] [NumberField K]

private lemma norm_le_lem_184 (σ : K →+* ℂ) (x : K) : ‖σ x‖ ≤ mulHeight₁ x := by
  classical
  set w := InfinitePlace.mk σ
  have h1 : ∀ v : InfinitePlace K, 1 ≤ max (v x) 1 ^ v.mult := fun v => one_le_pow₀ (le_max_right _ _)
  have hw : ‖σ x‖ ≤ max (w x) 1 ^ w.mult := by
    rw [← InfinitePlace.apply σ x]
    exact (le_max_left _ _).trans (le_self_pow₀ (le_max_right _ _) w.mult_ne_zero)
  rw [NumberField.mulHeight₁_eq]
  calc ‖σ x‖ ≤ max (w x) 1 ^ w.mult := hw
    _ ≤ ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
        exact le_mul_of_one_le_right (zero_le_one.trans (h1 w)) (Finset.one_le_prod₀ fun v _ => h1 v)
    _ ≤ _ := le_mul_of_one_le_right (zero_le_one.trans (Finset.one_le_prod₀ fun v _ => h1 v))
        (one_le_finprod fun v => le_max_right _ _)

private lemma discr_abs_le_lem {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K)
    (hb : ∀ i, IsIntegral ℤ (b i)) : |(discr K : ℚ)| ≤ |Algebra.discr ℚ b| := by
  classical
  let e' := (integralBasis K).reindex ((integralBasis K).indexEquiv b)
  have hP : ∀ i j, IsIntegral ℤ (e'.toMatrix b i j) := by
    intro i j
    rw [Basis.toMatrix_apply]
    obtain ⟨x, hx⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).mp (hb j)
    rw [← hx, Basis.repr_reindex, Finsupp.equivMapDomain_apply, integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.det fun i j => hP i j)
  have key : Algebra.discr ℚ b = (z : ℚ) ^ 2 * (discr K : ℚ) := by
    conv_lhs => rw [← e'.toMatrix_map_vecMul b]
    rw [Algebra.discr_of_matrix_vecMul, ← hz, coe_discr]
    simp [e', Basis.coe_reindex, Algebra.discr_reindex]
  have h_step_hyp_21172 : z ≠ 0 := by
    rintro rfl
    exact Algebra.discr_not_zero_of_basis ℚ b (by simpa using key)
  have matrix_linear_eq_lem_13028 : (1 : ℚ) ≤ (z : ℚ) ^ 2 := by
    have : (1 : ℤ) ≤ z ^ 2 := by
      have := sq_pos_of_ne_zero h_step_hyp_21172
      omega
    exact_mod_cast this
  rw [key, abs_mul, abs_of_nonneg (sq_nonneg (z : ℚ))]
  exact le_mul_of_one_le_left (abs_nonneg _) matrix_linear_eq_lem_13028

private lemma discr_finrank_le_of_norm_lem {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K)
    (hb : ∀ i, IsIntegral ℤ (b i)) {M : ℝ} (hM : ∀ i (σ : K →+* ℂ), ‖σ (b i)‖ ≤ M) :
    |(discr K : ℝ)| ≤ ((finrank ℚ K).factorial * M ^ finrank ℚ K) ^ 2 := by
  classical
  have hcard : Fintype.card ι = finrank ℚ K := (finrank_eq_card_basis b).symm
  let eq : ι ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by rw [AlgHom.card, hcard])
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ (⇑b) eq
  have diff_det_eq_of_matrix_lem_6 : ‖(Algebra.embeddingsMatrixReindex ℚ ℂ (⇑b) eq).det‖ ≤
      (finrank ℚ K).factorial * M ^ finrank ℚ K := by
    have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ)
      (A := Algebra.embeddingsMatrixReindex ℚ ℂ (⇑b) eq) (x := M) ?_
    · simpa [hcard] using this
    · intro i j
      simpa [Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix] using hM i (eq j).toRingHom
  have h2 : |(Algebra.discr ℚ b : ℝ)| = ‖(Algebra.embeddingsMatrixReindex ℚ ℂ (⇑b) eq).det‖ ^ 2 := by
    rw [← norm_pow, ← h]
    simp
  have h1 := discr_abs_le_lem b hb
  calc |(discr K : ℝ)| = ((|(discr K : ℚ)| : ℚ) : ℝ) := by push_cast; rfl
    _ ≤ |(Algebra.discr ℚ b : ℝ)| := by exact_mod_cast h1
    _ = _ := h2
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) diff_det_eq_of_matrix_lem_6 2

omit [NumberField K] in
private lemma matrix_linear_subset_lem_22 {k : ℕ} (v : Fin k → K) {m n : ℕ} (h : m ≤ n) :
    submoduleProdDef_2 v m ⊆ submoduleProdDef_2 v n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans Set.subset_union_left

omit [NumberField K] in
private lemma matrix_linear_prop_lem_1450 {k : ℕ} {v : Fin k → K} (core_arithmetic_eq_lem_15176 : ∀ i, IsIntegral ℤ (v i))
    {n : ℕ} {x : K} (hx : x ∈ submoduleProdDef_2 v n) : IsIntegral ℤ x := by
  induction n generalizing x with
  | zero =>
    rw [submoduleProdDef_2, Set.mem_singleton_iff] at hx
    exact hx ▸ isIntegral_one
  | succ n ih =>
    rcases hx with hx | hx
    · exact ih hx
    · obtain ⟨i, y, hy, rfl⟩ := by simpa using hx
      exact (core_arithmetic_eq_lem_15176 i).mul (ih hy)

omit [NumberField K] in
private lemma norm_le_lem_98 {k : ℕ} {v : Fin k → K} {R : ℝ} (hR : 1 ≤ R) (σ : K →+* ℂ)
    (core_arithmetic_eq_lem_15176 : ∀ i, ‖σ (v i)‖ ≤ R) {n : ℕ} {x : K} (hx : x ∈ submoduleProdDef_2 v n) : ‖σ x‖ ≤ R ^ n := by
  induction n generalizing x with
  | zero =>
    rw [submoduleProdDef_2, Set.mem_singleton_iff] at hx
    simp [hx]
  | succ n ih =>
    rcases hx with hx | hx
    · exact (ih hx).trans (pow_le_pow_right₀ hR n.le_succ)
    · obtain ⟨i, y, hy, rfl⟩ := by simpa using hx
      rw [map_mul, norm_mul, pow_succ']
      exact mul_le_mul (core_arithmetic_eq_lem_15176 i) (ih hy) (norm_nonneg _) (zero_le_one.trans hR)

private lemma submodule_mem_lem_136 {k : ℕ} (v : Fin k → K) (i : Fin k) {n : ℕ} {x : K}
    (hx : x ∈ Submodule.span ℚ (submoduleProdDef_2 v n)) :
    v i * x ∈ Submodule.span ℚ (submoduleProdDef_2 v (n + 1)) := by
  have hle : Submodule.map (LinearMap.mulLeft ℚ (v i)) (Submodule.span ℚ (submoduleProdDef_2 v n)) ≤
      Submodule.span ℚ (submoduleProdDef_2 v (n + 1)) := by
    rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨y, hy, rfl⟩
    exact Or.inr (Set.mem_iUnion.2 ⟨i, y, hy, rfl⟩)
  exact hle (Submodule.mem_map_of_mem hx)

private lemma submodule_eq_lem_284 {k : ℕ} {v : Fin k → K}
    (core_arithmetic_eq_lem_15176 : Algebra.adjoin ℚ (Set.range v) = ⊤) {n : ℕ}
    (h : Submodule.span ℚ (submoduleProdDef_2 v (n + 1)) = Submodule.span ℚ (submoduleProdDef_2 v n)) :
    Submodule.span ℚ (submoduleProdDef_2 v n) = ⊤ := by
  have key : ∀ y ∈ Algebra.adjoin ℚ (Set.range v), ∀ m ∈ Submodule.span ℚ (submoduleProdDef_2 v n),
      y * m ∈ Submodule.span ℚ (submoduleProdDef_2 v n) := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro m hm
      rw [← h]
      exact submodule_mem_lem_136 v i hm
    | algebraMap q =>
      intro m hm
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ q hm
    | add x y _ _ hx hy =>
      intro m hm
      rw [add_mul]
      exact Submodule.add_mem _ (hx m hm) (hy m hm)
    | mul x y _ _ hx hy =>
      intro m hm
      rw [mul_assoc]
      exact hx _ (hy m hm)
  have one_mem : (1 : K) ∈ Submodule.span ℚ (submoduleProdDef_2 v n) :=
    Submodule.subset_span (matrix_linear_subset_lem_22 v (Nat.zero_le n) (show (1 : K) ∈ submoduleProdDef_2 v 0 from rfl))
  rw [eq_top_iff]
  intro y _
  simpa using key y (core_arithmetic_eq_lem_15176 ▸ Algebra.mem_top) 1 one_mem

private lemma finrank_submodule_eq_lem_52 {k : ℕ} (v : Fin k → K) (core_arithmetic_eq_lem_15176 : Algebra.adjoin ℚ (Set.range v) = ⊤) :
    Submodule.span ℚ (submoduleProdDef_2 v (finrank ℚ K - 1)) = ⊤ := by
  have step : ∀ n, Submodule.span ℚ (submoduleProdDef_2 v n) = ⊤ ∨
      n + 1 ≤ finrank ℚ (Submodule.span ℚ (submoduleProdDef_2 v n)) := by
    intro n
    induction n with
    | zero =>
      right
      rw [show submoduleProdDef_2 v 0 = {1} from rfl, finrank_span_singleton one_ne_zero]
    | succ n ih =>
      by_cases htop : Submodule.span ℚ (submoduleProdDef_2 v (n + 1)) = ⊤
      · exact Or.inl htop
      right
      have hmono := Submodule.span_mono (R := ℚ) (matrix_linear_subset_lem_22 v n.le_succ)
      have coeff_ne_zero_of_val_lem : Submodule.span ℚ (submoduleProdDef_2 v n) ≠ ⊤ := fun h' =>
        htop (eq_top_iff.2 (h' ▸ hmono))
      rcases ih with ih | ih
      · exact absurd ih coeff_ne_zero_of_val_lem
      have hlt : Submodule.span ℚ (submoduleProdDef_2 v n) < Submodule.span ℚ (submoduleProdDef_2 v (n + 1)) :=
        lt_of_le_of_ne hmono fun h' => coeff_ne_zero_of_val_lem (submodule_eq_lem_284 core_arithmetic_eq_lem_15176 h'.symm)
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
  rcases step (finrank ℚ K - 1) with h | h
  · exact h
  apply Submodule.eq_top_of_finrank_eq
  have := Submodule.finrank_le (Submodule.span ℚ (submoduleProdDef_2 v (finrank ℚ K - 1)))
  have : 0 < finrank ℚ K := finrank_pos
  omega

private theorem finrank_sum_le_of_prime_spectrum_ideal_lem_2 (r : ℕ) (K : Type) [Field K] [NumberField K] (k : ℕ) (u : Fin k → K) (T : ℝ)
    (hr : finrank ℚ K ≤ r) (hT : 0 ≤ T) (hu : IntermediateField.adjoin ℚ (Set.range u) = ⊤)
    (hT' : ∀ j, affineHeight (u j) ≤ T) :
    Real.log |(discr K : ℝ)| ≤ finrank ℚ K * (4 * r ^ 2 * T + 2 * Real.log r.factorial) := by
  classical
  set d := finrank ℚ K with hd
  have core_arithmetic_exists_lem_828 : 0 < d := finrank_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast core_arithmetic_exists_lem_828
  choose n core_arithmetic_le_lem_1142 hnle h_step_hyp_38534 using fun j => exists_nat_le_mulHeight₁ (u j)
  set v : Fin k → K := fun j => (n j : K) * u j with h_step_hyp_52626
  have hH : ∀ j, mulHeight₁ (u j) ≤ Real.exp (d * T) := by
    intro j
    have h := hT' j
    rw [affineHeight, div_le_iff₀ hdR] at h
    rw [← Real.exp_log (mulHeight₁_pos (u j))]
    exact Real.exp_le_exp.2 (by rw [← logHeight₁_eq_log_mulHeight₁]; linarith)
  set R := Real.exp (2 * d * T) with h_eq_hyp_7114
  have hR : 1 ≤ R := Real.one_le_exp (by positivity)
  have core_arithmetic_eq_lem_15176 : ∀ (σ : K →+* ℂ) j, ‖σ (v j)‖ ≤ R := by
    intro σ j
    have h1 := norm_le_lem_184 σ (u j)
    simp only [v, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    calc (n j : ℝ) * ‖σ (u j)‖ ≤ mulHeight₁ (u j) * mulHeight₁ (u j) :=
          mul_le_mul (hnle j) h1 (norm_nonneg _) (mulHeight₁_pos _).le
      _ ≤ Real.exp (d * T) * Real.exp (d * T) :=
          mul_le_mul (hH j) (hH j) (mulHeight₁_pos _).le (Real.exp_pos _).le
      _ = R := by rw [← Real.exp_add, h_eq_hyp_7114]; ring_nf
  have hadj : Algebra.adjoin ℚ (Set.range v) = ⊤ := by
    have htop : Algebra.adjoin ℚ (Set.range u) = ⊤ := by
      rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        (fun x _ => Algebra.IsAlgebraic.isAlgebraic x), hu]
      rfl
    rw [eq_top_iff, ← htop]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨j, rfl⟩
    have hnj : (n j : K) ≠ 0 := by exact_mod_cast core_arithmetic_le_lem_1142 j
    have : u j = ((n j : ℚ)⁻¹ : ℚ) • v j := by
      rw [Algebra.smul_def, h_step_hyp_52626]
      simp only [map_inv₀, map_natCast]
      field_simp
    rw [this]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self j)) _
  obtain ⟨t, primeSpectrumIdealPrimeDef, h_mem_hyp_2074, hli⟩ := exists_linearIndependent ℚ (submoduleProdDef_2 v (d - 1))
  have h_eq_hyp_4730 : ⊤ ≤ Submodule.span ℚ (Set.range ((↑) : t → K)) := by
    rw [Subtype.range_coe, h_mem_hyp_2074, finrank_submodule_eq_lem_52 v hadj]
  let b := Basis.mk hli h_eq_hyp_4730
  have : Finite t := Module.Finite.finite_basis b
  let : Fintype t := Fintype.ofFinite t
  have h_integral_eq_hyp : ∀ i, IsIntegral ℤ (b i) := fun i => by
    rw [Basis.mk_apply]
    exact matrix_linear_prop_lem_1450 (fun j => h_step_hyp_38534 j) (primeSpectrumIdealPrimeDef i.2)
  have h_step_hyp_60170 : ∀ i (σ : K →+* ℂ), ‖σ (b i)‖ ≤ R ^ d := fun i σ => by
    rw [Basis.mk_apply]
    exact (norm_le_lem_98 hR σ (core_arithmetic_eq_lem_15176 σ) (primeSpectrumIdealPrimeDef i.2)).trans (pow_le_pow_right₀ hR (Nat.sub_le d 1))
  have hdisc := discr_finrank_le_of_norm_lem b h_integral_eq_hyp h_step_hyp_60170
  have hpos : 0 < |(discr K : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero K)
  have diff_on_diff_exists_lem_8 := Real.log_le_log hpos hdisc
  have e1 : Real.log (((d.factorial : ℝ) * (R ^ d) ^ d) ^ 2) =
      2 * (Real.log d.factorial + d * d * (2 * d * T)) := by
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      h_eq_hyp_7114, Real.log_exp]
    push_cast
    ring
  rw [e1] at diff_on_diff_exists_lem_8
  have hdr : (d : ℝ) ≤ r := by exact_mod_cast hr
  have hfac : Real.log d.factorial ≤ Real.log r.factorial :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le hr)
  have h_le_hyp_11566 : 0 ≤ Real.log r.factorial :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero r))
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by exact_mod_cast core_arithmetic_exists_lem_828
  have hsq : (d : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := pow_le_pow_left₀ hdR.le hdr 2
  have hA : 4 * d * T * (d : ℝ) ^ 2 ≤ 4 * d * T * (r : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have hB : 0 ≤ ((d : ℝ) - 1) * Real.log r.factorial := mul_nonneg (by linarith) h_le_hyp_11566
  calc Real.log |(discr K : ℝ)| ≤ 2 * (Real.log d.factorial + d * d * (2 * d * T)) := diff_on_diff_exists_lem_8
    _ ≤ d * (4 * r ^ 2 * T + 2 * Real.log r.factorial) := by nlinarith

private theorem log_le_lem_592 (r : ℕ) : Real.log r.factorial ≤ (r : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp
  · have hr : (0 : ℝ) < r := by exact_mod_cast hr0
    calc Real.log r.factorial ≤ Real.log ((r : ℝ) ^ r) :=
          Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow r)
      _ = r * Real.log r := Real.log_pow _ _
      _ ≤ r * r := mul_le_mul_of_nonneg_left (by have := Real.log_le_sub_one_of_pos hr; linarith) hr.le
      _ = (r : ℝ) ^ 2 := by ring

theorem matrix_linear_eq_lem_1030 : IsDiscrFinrankLogLePred6 := by
  intro r K _ _ k u T hr hT hu hT'
  refine (finrank_sum_le_of_prime_spectrum_ideal_lem_2 r K k u T hr hT hu hT').trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  linarith [log_le_lem_592 r]

end Corollaries.SumProduct.ExplicitConstantsForm
