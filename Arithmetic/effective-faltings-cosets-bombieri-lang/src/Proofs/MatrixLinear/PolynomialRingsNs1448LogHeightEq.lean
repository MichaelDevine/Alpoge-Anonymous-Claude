module
public import Proofs.AbelianHeights.LogCotangentCoeffHeight
public import Proofs.MatrixLinear.MatrixLinearNs1978MvpolyPolySupp
public import Proofs.CombinatoricsGraph.PolynomialRingsNs496CombinatoricsGraphProd
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Order.Antidiag.Finsupp

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs1448
open NumberField Height Module MvPolynomial

private lemma log_height_eq_zero_lem_16 {K ι : Type} [Field K] [AdmissibleAbsValues K] [Finite ι]
    (x : ι → K) (hx : x ^ 3 = x) : logHeight x = 0 := by
  have h := mulHeight_pow x 3
  rw [hx] at h
  have h1 := one_le_mulHeight x
  have : mulHeight x = 1 := by nlinarith [mul_le_mul h1 h1 zero_le_one (by linarith)]
  simp [logHeight_eq_log_mulHeight, this]

private lemma log_height_matrix_det_le_lem {K : Type} [Field K] [AdmissibleAbsValues K] {s : ℕ} {β : Type} [Fintype β]
    (r : Fin s → β → K) (hr : ∀ i, r i ≠ 0) (c₀ c₁ : Fin s → β) :
    logHeight ![(Matrix.of fun i k => r i (c₀ k)).det, (Matrix.of fun i k => r i (c₁ k)).det] ≤
      totalWeight K * Real.log (s.factorial * 2) + ∑ i, logHeight (r i) := by
  classical
  let cs : Fin 2 → Fin s → β := ![c₀, c₁]
  let T : (Fin s → β) → K := fun I => ∏ i, r i (I i)
  let x : Equiv.Perm (Fin s) × Fin 2 → K := fun p => T (cs p.2 ∘ p.1)
  let A : Fin 2 × (Equiv.Perm (Fin s) × Fin 2) → K :=
    fun q => if q.1 = q.2.2 then ((Equiv.Perm.sign q.2.1 : ℤ) : K) else 0
  have diff_det_eq_of_matrix_lem_6 : ∀ j, (Matrix.of fun i k => r i (cs j k)).det = ∑ p, A (j, p) * x p := by
    intro j
    rw [← Matrix.det_transpose, Matrix.det_apply', Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [A, x, T, ite_mul]
  have abelianHeightsDef_556 : ![(Matrix.of fun i k => r i (c₀ k)).det, (Matrix.of fun i k => r i (c₁ k)).det] =
      fun j => ∑ p, A (j, p) * x p := by
    funext j
    fin_cases j
    · simpa [cs] using diff_det_eq_of_matrix_lem_6 0
    · simpa [cs] using diff_det_eq_of_matrix_lem_6 1
  have hA : logHeight A = 0 := by
    refine log_height_eq_zero_lem_16 A (funext fun q => ?_)
    simp only [Pi.pow_apply, A]
    split_ifs
    · rcases Int.units_eq_one_or (Equiv.Perm.sign q.2.1) with h | h <;> simp [h] <;> norm_num
    · simp
  have hx : logHeight x ≤ ∑ i, logHeight (r i) := by
    have h1 : logHeight x ≤ logHeight T := logHeight_comp_le (fun p : Equiv.Perm (Fin s) × Fin 2 => cs p.2 ∘ p.1) T
    have h2 : logHeight T = ∑ i, logHeight (r i) := logHeight_fun_prod_eq (ι := fun _ => β) hr
    linarith
  have hcard : Nat.card (Equiv.Perm (Fin s) × Fin 2) = s.factorial * 2 := by
    simp [Nat.card_eq_fintype_card, Fintype.card_perm]
  rw [abelianHeightsDef_556]
  have := logHeight_linearMap_apply_le A x
  rw [hcard, hA] at this
  push_cast at this
  linarith

private lemma log_le_lem_1254 {s : ℕ} (hs : 1 ≤ s) : Real.log (s.factorial * 2) ≤ s ^ 2 := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h1 : (s.factorial : ℝ) * 2 ≤ 2 * (s : ℝ) ^ s := by
    have := Nat.factorial_le_pow s
    have : (s.factorial : ℝ) ≤ (s : ℝ) ^ s := by exact_mod_cast this
    linarith
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num); linarith
  have h_step_hyp_59286 : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (by linarith)
  calc Real.log (s.factorial * 2) ≤ Real.log (2 * (s : ℝ) ^ s) :=
        Real.log_le_log (by positivity) h1
    _ = Real.log 2 + s * Real.log s := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    _ ≤ 1 + s * (s - 1) := by gcongr
    _ ≤ s ^ 2 := by nlinarith

private lemma matrix_det_ne_zero_of_lin_indep_lem_14 {L β : Type} [Field L] [Fintype β] {s : ℕ} (r : Fin s → β → L)
    (hr : LinearIndependent L r) :
    ∃ c : Fin s → β, Function.Injective c ∧ (Matrix.of fun i k => r i (c k)).det ≠ 0 := by
  classical
  let A : Matrix (Fin s) β L := Matrix.of r
  have hrank : A.rank = s := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact (finrank_span_eq_card hr).trans (Fintype.card_fin s)
  have htop : Submodule.span L (Set.range A.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_cols, hrank, Module.finrank_fin_fun]
  obtain ⟨κ, a, ha, mvpoly_poly_submodule_exists_lem_6, hli⟩ := exists_linearIndependent' L A.col
  rw [htop] at mvpoly_poly_submodule_exists_lem_6
  let bs : Basis κ L (Fin s → L) := Basis.mk hli (by rw [mvpoly_poly_submodule_exists_lem_6])
  let e : κ ≃ Fin s := bs.indexEquiv (Pi.basisFun L (Fin s))
  refine ⟨a ∘ e.symm, ha.comp e.symm.injective, ?_⟩
  have hcol : LinearIndependent L (Matrix.of fun i k => r i ((a ∘ e.symm) k)).col := by
    have hc : (Matrix.of fun i k => r i ((a ∘ e.symm) k)).col = (A.col ∘ a) ∘ e.symm := by
      ext k i
      rfl
    rw [hc]
    exact hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hcol)).ne_zero

private lemma card_le_lem_110 {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) :
    (Finset.finsuppAntidiag (Finset.univ : Finset ι) d).card ≤ (d + 1) ^ Fintype.card ι := by
  classical
  have hle : ∀ α ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) d, ∀ i, α i < d + 1 := by
    intro α hα i
    have h : ∑ j, α j = d := (Finset.mem_finsuppAntidiag.1 hα).1
    have := Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)
    omega
  calc (Finset.finsuppAntidiag (Finset.univ : Finset ι) d).card
      ≤ (Finset.univ : Finset (ι → Fin (d + 1))).card := by
        refine Finset.card_le_card_of_injOn
          (fun α => if h : ∀ i, α i < d + 1 then fun i => ⟨α i, h i⟩ else fun _ => 0)
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
        intro α hα α' hα' h
        simp only [dif_pos (hle α hα), dif_pos (hle α' hα')] at h
        ext i
        exact congrArg Fin.val (congrFun h i)
    _ = (d + 1) ^ Fintype.card ι := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

private lemma log_height_coeff_le_of_mvpoly_poly_lem_2 {ι κ : Type} [Fintype κ] [DecidableEq ι] [DecidableEq κ] {F : Type} [Field F] [NumberField F] {s : ℕ}
    (g : Fin s → κ × (ι →₀ ℕ)) (hg : Function.Injective g) (x : κ → MvPolynomial ι F) (μ : ι →₀ ℕ) :
    ∑ i, logHeight₁ (if (g i).2 ≤ μ then (x (g i).1).coeff (μ - (g i).2) else 0) ≤
      ∑ k, coeffHeight (x k) := by
  let T := Finset.univ.filter fun i => (g i).2 ≤ μ
  let φ : Fin s → κ × (ι →₀ ℕ) := fun i => ((g i).1, μ - (g i).2)
  let H : κ × (ι →₀ ℕ) → ℝ := fun p => logHeight₁ ((x p.1).coeff p.2)
  let U : Finset (ι →₀ ℕ) := Finset.univ.biUnion fun k => (x k).support
  have hφ : Set.InjOn φ T := by
    intro i hi j hj h
    have hi' := (Finset.mem_filter.1 hi).2
    have hj' := (Finset.mem_filter.1 hj).2
    simp only [φ, Prod.mk.injEq] at h
    exact hg (Prod.ext h.1 ((tsub_right_inj hi' hj').1 h.2))
  have h1 : ∑ i, logHeight₁ (if (g i).2 ≤ μ then (x (g i).1).coeff (μ - (g i).2) else 0) =
      ∑ i ∈ T, H (φ i) := by
    have hz : ∀ i ∈ (Finset.univ : Finset (Fin s)), i ∉ T →
        logHeight₁ (if (g i).2 ≤ μ then (x (g i).1).coeff (μ - (g i).2) else 0) = 0 := by
      intro i _ hi
      have hn : ¬ (g i).2 ≤ μ := fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      rw [if_neg hn, logHeight₁_zero]
    rw [← Finset.sum_subset (Finset.subset_univ T) hz]
    exact Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_filter.1 hi).2]
  have h2 : ∑ i ∈ T, H (φ i) = ∑ p ∈ T.image φ, H p := (Finset.sum_image hφ).symm
  have h3 : ∑ p ∈ T.image φ, H p ≤ ∑ p ∈ (Finset.univ : Finset κ) ×ˢ U, H p := by
    classical
    have hH : ∀ p, 0 ≤ H p := fun p => zero_le_logHeight₁ _
    calc ∑ p ∈ T.image φ, H p
        = ∑ p ∈ (T.image φ).filter (fun p => (x p.1).coeff p.2 ≠ 0), H p := by
          refine (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_).symm
          have : (x p.1).coeff p.2 = 0 := by
            by_contra coeff_ne_zero_of_val_lem
            exact hp (Finset.mem_filter.2 ⟨by assumption, coeff_ne_zero_of_val_lem⟩)
          simp only [H, this, logHeight₁_zero]
      _ ≤ ∑ p ∈ (Finset.univ : Finset κ) ×ˢ U, H p := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => hH p
          have hp' := (Finset.mem_filter.1 hp).2
          exact Finset.mem_product.2 ⟨Finset.mem_univ _,
            Finset.mem_biUnion.2 ⟨p.1, Finset.mem_univ _, mem_support_iff.2 hp'⟩⟩
  have h4 : ∑ p ∈ (Finset.univ : Finset κ) ×ˢ U, H p = ∑ k, coeffHeight (x k) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine (Finset.sum_subset (fun α hα => Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hα⟩) ?_).symm
    intro α _ hα
    simp only [H, notMem_support_iff.1 hα, logHeight₁_zero]
  rw [h1, h2, ← h4]
  exact h3

open Matrix in
theorem mvpoly_poly_finrank_le_lem {F ι κ : Type} [Field F] [NumberField F] [Fintype ι] [Fintype κ]
    (f : κ → MvPolynomial ι F) {m N : ℕ} (hf : ∀ k, (f k).IsHomogeneous m) (hmN : m ≤ N) (b : ι)
    (hmem : X b ^ N ∈ Ideal.span (Set.range f)) :
    ∃ a : κ → MvPolynomial ι F, ∑ k, a k * f k = X b ^ N ∧ ∀ k, (a k).IsHomogeneous (N - m) ∧
      coeffHeight (a k) ≤ ((Fintype.card κ * (N + 1) ^ Fintype.card ι + 1) ^ 3 : ℕ) *
        (∑ j, coeffHeight (f j) + finrank ℚ F) := by
  classical
  set S : ℝ := ∑ j, coeffHeight (f j) with h_step_hyp_43226
  set polynomial_rings_eq_lem_3844 : ℝ := (finrank ℚ F : ℝ) with h_eq_hyp_4166
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have h_le_hyp_1812 : 0 ≤ polynomial_rings_eq_lem_3844 := Nat.cast_nonneg _
  let ArtinGaloisNs818 : Finset (ι →₀ ℕ) := Finset.finsuppAntidiag Finset.univ (N - m)
  let CoreArithmeticNs1732 : Finset (ι →₀ ℕ) := Finset.finsuppAntidiag Finset.univ N
  have h_step_hyp_15526 : ∀ ν : ι →₀ ℕ, ν.degree = N - m → ν ∈ ArtinGaloisNs818 := fun ν h =>
    Finset.mem_finsuppAntidiag.2 ⟨(Finsupp.degree_eq_sum ν).symm.trans h, Finset.subset_univ _⟩
  have h_step_hyp_41248 : ∀ ν : ι →₀ ℕ, ν.degree = N → ν ∈ CoreArithmeticNs1732 := fun ν h =>
    Finset.mem_finsuppAntidiag.2 ⟨(Finsupp.degree_eq_sum ν).symm.trans h, Finset.subset_univ _⟩
  have h_deg_mem_hyp : ∀ ν ∈ ArtinGaloisNs818, ν.degree = N - m := fun ν h =>
    (Finsupp.degree_eq_sum ν).trans (Finset.mem_finsuppAntidiag.1 h).1
  let col : κ × ArtinGaloisNs818 → MvPolynomial ι F := fun j => monomial (j.2 : ι →₀ ℕ) 1 * f j.1
  have h_step_hyp_50518 : ∀ j, (col j).IsHomogeneous N := fun j => by
    have := (isHomogeneous_monomial (1 : F) (h_deg_mem_hyp _ j.2.2)).mul (hf j.1)
    rwa [Nat.sub_add_cancel hmN] at this
  have h_step_hyp_25070 : (X b ^ N : MvPolynomial ι F).IsHomogeneous N := by
    simpa using (isHomogeneous_X F b).pow N
  have h_mem_hyp_2074 : (X b ^ N : MvPolynomial ι F) ∈ Submodule.span F (Set.range col) := by
    obtain ⟨a, ha⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hmem
    have h1 : (X b ^ N : MvPolynomial ι F) = ∑ k, homogeneousComponent (N - m) (a k) * f k := by
      rw [← Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.MatrixLinearNs1978.sum_eq_of_mvpoly_poly_lem_64 a f hf hmN, ha,
        homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 h_step_hyp_25070), if_pos rfl]
    rw [h1]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [(homogeneousComponent (N - m) (a k)).as_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun ν hν => ?_
    have h_mem_hyp_3106 : ν.degree = N - m := by
      by_contra h
      exact (mem_support_iff.1 hν) ((homogeneousComponent_isHomogeneous (N - m) (a k)).coeff_eq_zero h)
    have heq : monomial ν ((homogeneousComponent (N - m) (a k)).coeff ν) * f k =
        (homogeneousComponent (N - m) (a k)).coeff ν • col (k, ⟨ν, h_step_hyp_15526 ν h_mem_hyp_3106⟩) := by
      simp only [col, ← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  let π : MvPolynomial ι F →ₗ[F] (CoreArithmeticNs1732 → F) := LinearMap.pi fun μ => lcoeff (R := F) (μ : ι →₀ ℕ)
  have hπ : ∀ p (μ : CoreArithmeticNs1732), π p μ = p.coeff (μ : ι →₀ ℕ) := fun _ _ => rfl
  let c : κ × ArtinGaloisNs818 → CoreArithmeticNs1732 → F := fun j => π (col j)
  let e : CoreArithmeticNs1732 → F := π (X b ^ N)
  have he : e ∈ Submodule.span F (Set.range c) := by
    have := Submodule.mem_map_of_mem (f := π) h_mem_hyp_2074
    rwa [Submodule.map_span, ← Set.range_comp] at this
  obtain ⟨κ', a', ha', mvpoly_poly_submodule_exists_lem_6, hli⟩ := exists_linearIndependent' F c
  haveI : Finite κ' := Finite.of_injective a' ha'
  set s := Nat.card κ' with hs
  let eq' : κ' ≃ Fin s := Finite.equivFin κ'
  let J : Fin s → κ × ArtinGaloisNs818 := a' ∘ eq'.symm
  have matrix_eq_zero_lem_168 : Function.Injective J := ha'.comp eq'.symm.injective
  let r : Fin s → CoreArithmeticNs1732 → F := fun i => c (J i)
  have h_lin_indep_hyp_124 : LinearIndependent F r := hli.comp eq'.symm eq'.symm.injective
  have h_submodule_hyp : Submodule.span F (Set.range r) = Submodule.span F (Set.range c) := by
    rw [← mvpoly_poly_submodule_exists_lem_6]
    congr 1
    ext y
    simp only [Set.mem_range, Function.comp_apply, r, J]
    exact ⟨fun ⟨i, hi⟩ => ⟨eq'.symm i, hi⟩, fun ⟨k, hk⟩ => ⟨eq' k, by simpa using hk⟩⟩
  obtain ⟨ρ, -, diff_det_eq_of_matrix_lem_6⟩ := matrix_det_ne_zero_of_lin_indep_lem_14 r h_lin_indep_hyp_124
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (h_submodule_hyp ▸ he)
  let A : Matrix (Fin s) (Fin s) F := Matrix.of fun k i => r i (ρ k)
  have hA : A.det ≠ 0 := by
    have h := diff_det_eq_of_matrix_lem_6
    rw [← Matrix.det_transpose] at h
    exact h
  have h_not_hyp_8 : A *ᵥ u = fun k => e (ρ k) := by
    funext k
    have := congrFun hu (ρ k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hdU : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have hinj : Function.Injective A.mulVec := by
    intro x y hxy
    calc x = A⁻¹ *ᵥ (A *ᵥ x) := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdU, Matrix.one_mulVec]
      _ = A⁻¹ *ᵥ (A *ᵥ y) := by rw [hxy]
      _ = y := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdU, Matrix.one_mulVec]
  have h_step_hyp_18702 : ∀ i, u i = (A.updateCol i fun k => e (ρ k)).det / A.det := by
    have hu' : u = A.det⁻¹ • Matrix.cramer A (fun k => e (ρ k)) := by
      apply hinj
      rw [h_not_hyp_8, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hA, one_smul]
    intro i
    rw [hu', Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, div_eq_inv_mul]
  have hP : ∑ i, u i • col (J i) = X b ^ N := by
    have h_step_hyp_40060 : (∑ i, u i • col (J i)) ∈ homogeneousSubmodule ι F N :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).2 (h_step_hyp_50518 _))
    have h_ideal_norm_ideal_eq_hyp_4 : π (∑ i, u i • col (J i)) = e := by
      rw [map_sum]
      simp only [map_smul]
      exact hu
    ext μ
    by_cases hμ : μ.degree = N
    · exact congrFun h_ideal_norm_ideal_eq_hyp_4 ⟨μ, h_step_hyp_41248 μ hμ⟩
    · rw [((mem_homogeneousSubmodule _ _).1 h_step_hyp_40060).coeff_eq_zero hμ, h_step_hyp_25070.coeff_eq_zero hμ]
  have artin_galois_le_lem_3434 : ∀ IsCoreArithmeticLePred110 : Fin s, ∑ i, logHeight₁ (r i (ρ IsCoreArithmeticLePred110)) ≤ S := by
    intro IsCoreArithmeticLePred110
    have hg : Function.Injective fun i => ((J i).1, ((J i).2 : ι →₀ ℕ)) := by
      intro i j h
      simp only [Prod.mk.injEq] at h
      exact matrix_eq_zero_lem_168 (Prod.ext h.1 (Subtype.ext h.2))
    refine (Finset.sum_congr rfl fun i _ => ?_).trans_le (log_height_coeff_le_of_mvpoly_poly_lem_2 _ hg f (ρ IsCoreArithmeticLePred110 : ι →₀ ℕ))
    simp only [r, c, hπ, col, coeff_monomial_mul', one_mul]
  let w : Fin s → Option (Fin s) → F := fun IsCoreArithmeticLePred110 o => o.elim (e (ρ IsCoreArithmeticLePred110)) fun i => r i (ρ IsCoreArithmeticLePred110)
  have hw0 : ∀ IsCoreArithmeticLePred110, w IsCoreArithmeticLePred110 ≠ 0 := by
    intro IsCoreArithmeticLePred110 h_le_hyp_916
    apply hA
    exact Matrix.det_eq_zero_of_row_eq_zero IsCoreArithmeticLePred110 fun i => congrFun h_le_hyp_916 (some i)
  have h_step_hyp_18508 : ∀ IsCoreArithmeticLePred110, logHeight (w IsCoreArithmeticLePred110) ≤ S := by
    intro IsCoreArithmeticLePred110
    rw [← logHeight_comp_equiv (finSuccEquiv s) (w IsCoreArithmeticLePred110)]
    refine (Arithmetic2.V.PolynomialRingsNs496.log_height_sum_le_lem_16 _).trans ?_
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp (finSuccEquiv s) (fun o => logHeight₁ (w IsCoreArithmeticLePred110 o)), Fintype.sum_option]
    have he0 : logHeight₁ (w IsCoreArithmeticLePred110 none) = 0 := by
      simp only [w, Option.elim, e, hπ, X_pow_eq_monomial, coeff_monomial]
      split_ifs <;> simp [logHeight₁_one, logHeight₁_zero]
    rw [he0, zero_add]
    exact artin_galois_le_lem_3434 IsCoreArithmeticLePred110
  have h_le_hyp_10496 : ∀ t : ℕ, 0 ≤ polynomial_rings_eq_lem_3844 * (t : ℝ) ^ 2 + t * S := fun t =>
    add_nonneg (mul_nonneg h_le_hyp_1812 (by positivity)) (mul_nonneg (Nat.cast_nonneg _) hS0)
  have combinatoricsGraphDef_132 : ∀ i, logHeight₁ (u i) ≤ polynomial_rings_eq_lem_3844 * (s : ℝ) ^ 2 + s * S := by
    intro i
    have hs1 : 1 ≤ s := Fin.pos i
    have hA' : (A.updateCol i fun k => e (ρ k)) =
        Matrix.of fun IsCoreArithmeticLePred110 i' => w IsCoreArithmeticLePred110 (Function.update (some : Fin s → Option (Fin s)) i none i') := by
      ext IsCoreArithmeticLePred110 i'
      simp only [Matrix.updateCol_apply, Matrix.of_apply, Function.update_apply, A, w]
      split_ifs <;> rfl
    have h_ne_zero_hyp_1368 : A = Matrix.of fun IsCoreArithmeticLePred110 i' => w IsCoreArithmeticLePred110 (some i') := Matrix.ext fun _ _ => rfl
    rw [h_step_hyp_18702 i, logHeight₁_div_eq_logHeight, hA', h_ne_zero_hyp_1368]
    refine (log_height_matrix_det_le_lem w hw0 _ _).trans ?_
    have hsum : ∑ IsCoreArithmeticLePred110, logHeight (w IsCoreArithmeticLePred110) ≤ s * S := by
      calc ∑ IsCoreArithmeticLePred110, logHeight (w IsCoreArithmeticLePred110) ≤ ∑ h_step_hyp_8492 : Fin s, S := Finset.sum_le_sum fun IsCoreArithmeticLePred110 _ => h_step_hyp_18508 IsCoreArithmeticLePred110
        _ = s * S := by simp
    have diff_on_diff_exists_lem_8 := log_le_lem_1254 hs1
    rw [totalWeight_eq_finrank]
    have : (finrank ℚ F : ℝ) * Real.log (s.factorial * 2) ≤ finrank ℚ F * s ^ 2 :=
      mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (Nat.cast_nonneg _)
    linarith
  let a : κ → MvPolynomial ι F := fun k =>
    ∑ i, if (J i).1 = k then monomial ((J i).2 : ι →₀ ℕ) (u i) else 0
  have h_mem_hyp_4096 : ∀ k, (a k).IsHomogeneous (N - m) := fun k => by
    refine (mem_homogeneousSubmodule _ _).1 (Submodule.sum_mem _ fun i _ => ?_)
    split_ifs
    · exact (mem_homogeneousSubmodule _ _).2 (isHomogeneous_monomial _ (h_deg_mem_hyp _ (J i).2.2))
    · exact Submodule.zero_mem _
  have hsS : s ≤ Fintype.card κ * ArtinGaloisNs818.card := by
    have := Nat.card_le_card_of_injective a' ha'
    simpa [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_coe] using this
  refine ⟨a, ?_, fun k => ⟨h_mem_hyp_4096 k, ?_⟩⟩
  · rw [← hP]
    simp only [a, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [col, Finset.sum_ite_eq, Finset.sum_ite_eq', ← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  ·
    have h_step_hyp_40776 : ∀ α, logHeight₁ ((a k).coeff α) ≤ polynomial_rings_eq_lem_3844 * (s : ℝ) ^ 2 + s * S := by
      intro α
      have hc : (a k).coeff α =
          ∑ i ∈ Finset.univ.filter (fun i => (J i).1 = k ∧ ((J i).2 : ι →₀ ℕ) = α), u i := by
        simp only [a, coeff_sum]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with h1 h2 h2 <;> simp_all [coeff_monomial]
      rw [hc]
      rcases (Finset.univ.filter (fun i => (J i).1 = k ∧ ((J i).2 : ι →₀ ℕ) = α)).eq_empty_or_nonempty with
        hT | ⟨i₀, hi₀⟩
      · rw [hT, Finset.sum_empty, logHeight₁_zero]
        exact h_le_hyp_10496 s
      · have hT : Finset.univ.filter (fun i => (J i).1 = k ∧ ((J i).2 : ι →₀ ℕ) = α) = {i₀} := by
          refine Finset.eq_singleton_iff_unique_mem.2 ⟨hi₀, fun j hj => ?_⟩
          have h1 := (Finset.mem_filter.1 hj).2
          have h2 := (Finset.mem_filter.1 hi₀).2
          exact matrix_eq_zero_lem_168 (Prod.ext (h1.1.trans h2.1.symm) (Subtype.ext (h1.2.trans h2.2.symm)))
        rw [hT, Finset.sum_singleton]
        exact combinatoricsGraphDef_132 i₀
    have hsupp : (a k).support ⊆ ArtinGaloisNs818 := fun α hα => h_step_hyp_15526 α (by
      by_contra h
      exact (mem_support_iff.1 hα) ((h_mem_hyp_4096 k).coeff_eq_zero h))
    have hcard := card_le_lem_110 (ι := ι) (N - m)
    have hκ : 0 < Fintype.card κ := Fintype.card_pos_iff.2 ⟨k⟩
    set Q : ℕ := Fintype.card κ * (N + 1) ^ Fintype.card ι with hQ
    have hP1 : (N - m + 1) ^ Fintype.card ι ≤ (N + 1) ^ Fintype.card ι := Nat.pow_le_pow_left (by omega) _
    have h_card_le_hyp_16 : ArtinGaloisNs818.card ≤ Q := hcard.trans (hP1.trans (Nat.le_mul_of_pos_left _ hκ))
    have h_le_hyp_532 : s ≤ Q := hsS.trans (Nat.mul_le_mul_left _ (hcard.trans hP1))
    have h1 : coeffHeight (a k) ≤ (a k).support.card * (polynomial_rings_eq_lem_3844 * (s : ℝ) ^ 2 + s * S) := by
      unfold coeffHeight
      have := Finset.sum_le_card_nsmul (a k).support _ _ fun α _ => h_step_hyp_40776 α
      rw [nsmul_eq_mul] at this
      exact this
    have h_card_supp_le_hyp_4 : ((a k).support.card : ℝ) ≤ Q := by exact_mod_cast (Finset.card_le_card hsupp).trans h_card_le_hyp_16
    have h_le_hyp_12456 : (s : ℝ) ≤ Q := by exact_mod_cast h_le_hyp_532
    have h_ne_zero_hyp_604 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    have det_eq_lem_132 : (s : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := by gcongr
    have h2 : polynomial_rings_eq_lem_3844 * (s : ℝ) ^ 2 + s * S ≤ polynomial_rings_eq_lem_3844 * (Q : ℝ) ^ 2 + Q * S := by
      nlinarith [mul_le_mul_of_nonneg_left det_eq_lem_132 h_le_hyp_1812, mul_le_mul_of_nonneg_right h_le_hyp_12456 hS0]
    have h3 : ((a k).support.card : ℝ) * (polynomial_rings_eq_lem_3844 * (s : ℝ) ^ 2 + s * S) ≤ Q * (polynomial_rings_eq_lem_3844 * (Q : ℝ) ^ 2 + Q * S) :=
      mul_le_mul h_card_supp_le_hyp_4 h2 (h_le_hyp_10496 s) h_ne_zero_hyp_604
    have h4 : (Q : ℝ) * (polynomial_rings_eq_lem_3844 * (Q : ℝ) ^ 2 + Q * S) ≤ ((Q : ℝ) + 1) ^ 3 * (S + polynomial_rings_eq_lem_3844) := by
      have hq3 : (Q : ℝ) ^ 3 ≤ ((Q : ℝ) + 1) ^ 3 := by gcongr; linarith
      have norm_le_lem_540 : (Q : ℝ) ^ 2 ≤ ((Q : ℝ) + 1) ^ 3 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hq3 h_le_hyp_1812, mul_le_mul_of_nonneg_right norm_le_lem_540 hS0]
    calc coeffHeight (a k) ≤ _ := h1
      _ ≤ _ := h3
      _ ≤ _ := h4
      _ = _ := by push_cast; ring

end Corollaries.LogCotangent.PolynomialRingsNs1448
