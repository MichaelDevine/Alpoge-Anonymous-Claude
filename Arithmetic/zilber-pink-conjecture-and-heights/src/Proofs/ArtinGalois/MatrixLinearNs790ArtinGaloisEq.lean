import Mathlib
import Proofs.ArtinGalois.MatrixLinearNs790CombinatoricsGraphNs6
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs790
open Matrix Complex

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma artin_galois_eq_lem_1710 (z : ℤ) : complexAnalyticDef_42 z = 1 := by
  rw [complexAnalyticDef_42, show 2 * (Real.pi : ℂ) * I * ((z : ℝ) : ℂ) = z * (2 * Real.pi * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I z

private lemma combinatorics_graph_eq_of_matrix_lem_136 (t : ℝ) (q : ℕ) : complexAnalyticDef_42 t ^ q = complexAnalyticDef_42 (q * t) := by
  rw [complexAnalyticDef_42, complexAnalyticDef_42, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma exp_norm_eq_lem_42 (t : ℝ) : ‖complexAnalyticDef_42 t‖ = 1 := by
  rw [complexAnalyticDef_42, show 2 * (Real.pi : ℂ) * I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

omit [DecidableEq ι] in
private lemma norm_le_lem_182 (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    matrixNormSumDef E J (c • x) = c ^ 2 * matrixNormSumDef E J x := by
  simp only [matrixNormSumDef, artinGaloisDef_26, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

omit [DecidableEq ι] in
private lemma artin_galois_eq_of_matrix_lem_56 (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) {N : ℕ} (hN : 0 < N) (a b : ι → ℤ) :
    ∃ ζ : ℂ, ζ ^ (2 * N ^ 2) = 1 ∧ SchemesCurvesNs116 E (matrix_linear_exists_lem N a) θ (matrix_linear_exists_lem N b) = ζ * θ (matrix_linear_exists_lem N (a + b)) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hfr : ∀ c : ι → ℤ, matrix_linear_exists_lem N c = (1 / (N : ℝ)) • artinGaloisDef_98 c := by
    intro c; funext i; simp only [matrix_linear_exists_lem, artinGaloisDef_98, Pi.smul_apply, smul_eq_mul]; ring
  have hint : artinGaloisDef_98 a ⬝ᵥ (E.map (Int.cast : ℤ → ℝ)) *ᵥ artinGaloisDef_98 b = ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) := by
    simp [artinGaloisDef_98, dotProduct, mulVec, Int.cast_sum, Int.cast_mul]
  have hom : artinGaloisDef_26 E (matrix_linear_exists_lem N a) (matrix_linear_exists_lem N b) = (1 / (N : ℝ)) ^ 2 * ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) := by
    rw [artinGaloisDef_26, hfr, hfr, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, hint, smul_eq_mul,
      smul_eq_mul]
    ring
  refine ⟨complexAnalyticDef_42 (artinGaloisDef_26 E (matrix_linear_exists_lem N a) (matrix_linear_exists_lem N b) / 2), ?_, ?_⟩
  · rw [combinatorics_graph_eq_of_matrix_lem_136, hom, show ((2 * N ^ 2 : ℕ) : ℝ) * ((1 / (N : ℝ)) ^ 2 * ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) / 2) =
      ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) by push_cast; field_simp, artin_galois_eq_lem_1710]
  · rw [SchemesCurvesNs116, add_comm (matrix_linear_exists_lem N b)]
    congr 2
    funext i
    simp only [matrix_linear_exists_lem, Pi.add_apply]
    push_cast
    ring

omit [DecidableEq ι] in
private lemma exp_norm_le_of_matrix_lem {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ} {η : ℝ}
    (hD : CombinatoricsGraphNs12 k θ η) (y x : ι → ℝ) : ‖SchemesCurvesNs116 E y θ x‖ ≤ Real.exp η := by
  rw [SchemesCurvesNs116, norm_mul, exp_norm_eq_lem_42, one_mul]
  exact hD.sup _

omit [DecidableEq ι] in
private lemma artin_galois_prop_of_matrix_lem_6 {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ}
    {η : ℝ} (hD : CombinatoricsGraphNs12 k θ η) {N : ℕ} (hN : 0 < N) (a b : ι → ℤ) :
    IsIntegral ℤ (SchemesCurvesNs116 E (matrix_linear_exists_lem N a) θ (matrix_linear_exists_lem N b)) := by
  obtain ⟨ζ, hζ, he⟩ := artin_galois_eq_of_matrix_lem_56 E θ hN a b
  rw [he]
  refine IsIntegral.mul (IsIntegral.of_pow (n := 2 * N ^ 2) (by positivity) ?_) (hD.int N _ hN)
  rw [hζ]
  exact isIntegral_one

omit [DecidableEq ι] in
private lemma exp_norm_le_of_matrix_lem_38 {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ}
    {η : ℝ} (hD : CombinatoricsGraphNs12 k θ η) {N : ℕ} (hN : 0 < N) (σ : ℂ ≃+* ℂ) (a b : ι → ℤ) :
    ‖σ (SchemesCurvesNs116 E (matrix_linear_exists_lem N a) θ (matrix_linear_exists_lem N b))‖ ≤ Real.exp η := by
  obtain ⟨ζ, hζ, he⟩ := artin_galois_eq_of_matrix_lem_56 E θ hN a b
  have h1 : ‖σ ζ‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hζ, map_one]) (by positivity)
  rw [he, map_mul, norm_mul, h1, one_mul]
  exact hD.conj σ N _ hN

private lemma finrank_card_le_of_galois_lem_2 (k K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    [IsGalois ℚ K] (h_le_hyp_14978 : k ≤ K) (H : Subgroup (K ≃ₐ[ℚ] K))
    (hH : ∀ σ : K ≃ₐ[ℚ] K, (∀ x : K, (x : ℂ) ∈ k → σ x = x) → σ ∈ H) :
    Module.finrank ℚ K ≤ Module.finrank ℚ k * Nat.card H := by
  have := AlgEquiv.fintype ℚ K
  set k' : IntermediateField ℚ K := IntermediateField.restrict h_le_hyp_14978
  have hk' : Module.finrank ℚ k' = Module.finrank ℚ k :=
    (IntermediateField.restrictAlgEquiv h_le_hyp_14978).toLinearEquiv.finrank_eq.symm
  have hfix : k'.fixingSubgroup ≤ H := fun σ hσ =>
    hH σ fun x hx => hσ ⟨x, (IntermediateField.mem_restrict h_le_hyp_14978 x).mpr hx⟩
  rw [← Module.finrank_mul_finrank ℚ k' K, hk', ← IsGalois.card_fixingSubgroup_eq_finrank k']
  exact Nat.mul_le_mul_left _ (Subgroup.card_le_of_le hfix)

private lemma exp_norm_le_of_matrix_lem_22 (hA1 : CombinatoricsGraphNs6) (val_fld_2980 : MatrixLinearNs2338) {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ} {η : ℝ} (h_eq_hyp_1070 : CoreArithmeticNs1748 E J θ) (hD : CombinatoricsGraphNs12 k θ η)
    {r : ℕ} (Y : Fin r → ι → ℝ) (ξ : Fin r → ℂ) (p w : ι → ℝ) (hw : 0 < matrixNormSumDef E J w)
    (h0 : ∀ j : ℤ, ∑ i, ξ i * SchemesCurvesNs116 E (Y i) θ (p + (j : ℝ) • w) = 0) (t : ℝ) :
    ‖∑ i, ξ i * SchemesCurvesNs116 E (Y i) θ (p + t • w)‖ ≤
      3 * Real.exp (-1 / (90 * matrixNormSumDef E J w)) * (Real.exp η * ∑ i, ‖ξ i‖) := by
  obtain ⟨-, h_le_hyp_5486, hsum⟩ := hA1 ι E J
  have hf : ComplexAnalyticNs154 E J fun x => ∑ i, ξ i * SchemesCurvesNs116 E (Y i) θ x :=
    hsum r ξ (fun i => SchemesCurvesNs116 E (Y i) θ) fun i => h_le_hyp_5486 (Y i) θ h_eq_hyp_1070.artin_galois_prop_lem_1672
  have hβ : ∀ x, ‖∑ i, ξ i * SchemesCurvesNs116 E (Y i) θ x‖ ≤ Real.exp η * ∑ i, ‖ξ i‖ := by
    intro x
    calc ‖∑ i, ξ i * SchemesCurvesNs116 E (Y i) θ x‖ ≤ ∑ i, ‖ξ i * SchemesCurvesNs116 E (Y i) θ x‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖ξ i‖ * Real.exp η := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (exp_norm_le_of_matrix_lem hD _ _) (norm_nonneg _)
      _ = Real.exp η * ∑ i, ‖ξ i‖ := by rw [Finset.mul_sum]; simp_rw [mul_comm]
  calc ‖∑ i, ξ i * SchemesCurvesNs116 E (Y i) θ (p + t • w)‖
      ≤ 3 * (Real.exp η * ∑ i, ‖ξ i‖) * Real.exp (-1 / (90 * matrixNormSumDef E J w)) :=
        val_fld_2980 ι E J (fun x => ∑ i, ξ i * SchemesCurvesNs116 E (Y i) θ x) _ p w hf hβ hw h0 t
    _ = _ := by ring

omit [Fintype ι] [DecidableEq ι] in
private lemma zmod_le_lem_42 (N : ℕ) (a b : ι → ℤ) : zmodZmodDef N (a + b) = zmodZmodDef N a + zmodZmodDef N b := by
  funext i; simp [zmodZmodDef]

omit [Fintype ι] [DecidableEq ι] in
private lemma artin_galois_eq_lem_9712 (N : ℕ) (z : ℤ) (a : ι → ℤ) : zmodZmodDef N (z • a) = z • zmodZmodDef N a := by
  funext i; simp [zmodZmodDef]

omit [Fintype ι] [DecidableEq ι] in
private lemma zmod_eq_lem_266 (N c : ℕ) (a : ι → ℤ) : zmodZmodDef N (c • a) = c • zmodZmodDef N a := by
  funext i; simp [zmodZmodDef]

omit [Fintype ι] [DecidableEq ι] in
private lemma artin_galois_eq_of_zmod_lem_24 (N : ℕ) [NeZero (2 * N ^ 2)] (q : ι → ZMod (2 * N ^ 2)) :
    zmodZmodDef N (fun i => ((q i).val : ℤ)) = q := by
  funext i; simp [zmodZmodDef]

theorem matrix_linear_mem_lem_802 : CombinatoricsGraphNs6 → MatrixLinearNs2338 → MatrixLinearNs1630 → SchemesCurvesNs34 → MatrixStruct112 → MatrixZmodStruct → CardZmodStruct → ArtinGaloisNs674 := by
  intro hA1 val_fld_2980 val_fld_2448 val_fld_5610 val_fld_4204 val_fld_6038 val_fld_5548 ι _ _ E J θ k _ η L N' M ω y h_eq_hyp_1070 hD hN' hL hω h_step_hyp_2520 h_eq_hyp_8870 hM
    hy hineq n
  obtain ⟨h_le_hyp_4844, hshift, h_sum_hyp_218⟩ := val_fld_4204 ι E J θ h_eq_hyp_1070
  obtain ⟨N, h_step_hyp_57466⟩ : ∃ N : ℕ, N = 2 ^ (n + 1) * M * N' := ⟨_, rfl⟩
  have hN : 0 < N := by rw [h_step_hyp_57466]; positivity
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  obtain ⟨m, h_step_hyp_22828⟩ : ∃ m : ℕ, m = 2 ^ (n + 1) * N' := ⟨_, rfl⟩
  have h_step_hyp_59382 : Even N := ⟨2 ^ n * M * N', by rw [h_step_hyp_57466]; ring⟩
  have h_le_hyp_11796 : (N : ℝ) = 2 ^ (n + 1) * M * N' := by rw [h_step_hyp_57466]; push_cast; ring
  have h_abs_hyp_162 : (m : ℝ) = 2 ^ (n + 1) * N' := by rw [h_step_hyp_22828]; push_cast; ring
  have h_lt_hyp_276 : (0 : ℝ) < M := by exact_mod_cast hM
  have h_lt_hyp_2294 : (0 : ℝ) < N' := by exact_mod_cast hN'
  set V : Set ℂ := Set.range (fun matrixLinearDef_184 : (ι → ZMod (2 * N ^ 2)) × (ι → ZMod (2 * N ^ 2)) =>
    MatrixLinearNs1182 E θ N matrixLinearDef_184.1 matrixLinearDef_184.2) ∪ {complexAnalyticDef_42 (1 / (2 * N ^ 2))} with hV
  have h_finite_hyp_68 : V.Finite := (Set.finite_range _).union (Set.finite_singleton _)
  have h_mem_hyp_1980 : ∀ x ∈ V, IsIntegral ℚ x := by
    rintro x (⟨⟨a, b⟩, rfl⟩ | hx)
    · exact (artin_galois_prop_of_matrix_lem_6 (E := E) hD hN _ _).tower_top
    · rw [Set.mem_singleton_iff.mp hx]
      refine IsIntegral.of_pow (n := 2 * N ^ 2) (by positivity) ?_
      have h1 : ((2 * N ^ 2 : ℕ) : ℝ) * (1 / (2 * (N : ℝ) ^ 2)) = ((1 : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [combinatorics_graph_eq_of_matrix_lem_136, h1, artin_galois_eq_lem_1710]
      exact isIntegral_one
  obtain ⟨K, h_step_hyp_48334, h_step_hyp_46830, h_le_hyp_14978, hVK, schemes_curves_eq_lem_3492⟩ := val_fld_5610 k V h_finite_hyp_68 h_mem_hyp_1980
  have := h_step_hyp_48334
  have := h_step_hyp_46830
  have h_eq_hyp_8304 : ∀ a b, MatrixLinearNs1182 E θ N a b ∈ K := fun a b => hVK (Or.inl ⟨(a, b), rfl⟩)
  have h_step_hyp_52690 : complexAnalyticDef_42 (1 / (2 * N ^ 2)) ∈ K := hVK (Or.inr rfl)
  obtain ⟨𝒢, h_step_hyp_2836, h𝒢⟩ := val_fld_6038 ι E J θ k K η N m L h_eq_hyp_8304 h_eq_hyp_1070 hD hN h_step_hyp_59382 h_le_hyp_14978 h_step_hyp_52690 schemes_curves_eq_lem_3492 h_eq_hyp_8870
  let _ : DistribMulAction ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)))
      (ι → ZMod (2 * N ^ 2)) := LinearEquiv.applyDistribMulAction
  let _ : DistribMulAction 𝒢 (ι → ZMod (2 * N ^ 2)) :=
    DistribMulAction.compHom _ ((MonoidHom.snd _ _).comp 𝒢.subtype)
  let artin_galois_eq_lem_5626 : (ι → ℤ) →+ (ι → ZMod (2 * N ^ 2)) :=
    { toFun := fun a => zmodZmodDef N (m • a)
      map_zero' := by funext i; simp [zmodZmodDef]
      map_add' := fun a b => by rw [smul_add, zmod_le_lem_42] }
  let S₀ : AddSubgroup (ι → ZMod (2 * N ^ 2)) := L.map artin_galois_eq_lem_5626
  let w : ι → ZMod (2 * N ^ 2) := zmodZmodDef N ((2 * N') • ω)
  let Φ : (ι → ZMod (2 * N ^ 2)) → (ι → ZMod (2 * N ^ 2)) → K := fun a b => ⟨MatrixLinearNs1182 E θ N a b, h_eq_hyp_8304 a b⟩
  have hΦ : ∀ a c : ι → ℤ, (Φ (zmodZmodDef N a) (zmodZmodDef N c) : ℂ) = SchemesCurvesNs116 E (matrix_linear_exists_lem N a) θ (matrix_linear_exists_lem N c) :=
    fun a c => h_le_hyp_4844 N hN a c
  choose b hb using fun i => h_sum_hyp_218 L N' (y i) hN' hL (hy i)
  let y' : Fin (2 * M ^ Fintype.card ι + 1) → ι → ZMod (2 * N ^ 2) :=
    fun i => zmodZmodDef N ((2 ^ (n + 1) * M) • b i)
  have hy' : ∀ i c, (Φ (y' i) (zmodZmodDef N c) : ℂ) = SchemesCurvesNs116 E (y i) θ (matrix_linear_exists_lem N c) := by
    intro i c
    rw [hΦ, hb i]
    congr 1
    funext l
    simp only [matrix_linear_exists_lem, Pi.smul_apply, nsmul_eq_mul]
    rw [h_le_hyp_11796]; push_cast; field_simp
  let ω' : ι → ℝ := (1 / M : ℝ) • artinGaloisDef_98 ω
  have h_step_hyp_25444 : 0 < matrixNormSumDef E J ω' := by
    rw [norm_le_lem_182]
    refine mul_pos (by positivity) (h_eq_hyp_1070.matrix_linear_eq_of_mvpoly_poly_lem_274.pos _ fun h => h_step_hyp_2520 ?_)
    funext l; simpa [artinGaloisDef_98] using congr_fun h l
  let ε : ℝ := 3 * Real.exp (-1 / (90 * matrixNormSumDef E J ω'))
  have hstab : ∀ γ : 𝒢, ∀ x ∈ S₀, γ • x ∈ S₀ := by
    rintro γ x ⟨a, ha, rfl⟩
    obtain ⟨a', ha', he⟩ := (h𝒢 γ γ.2).1 a ha
    exact ⟨a', ha', he.symm⟩
  have hw : 2 ^ n • w ∈ S₀ := by
    refine ⟨ω, hω, ?_⟩
    show zmodZmodDef N (m • ω) = 2 ^ n • zmodZmodDef N ((2 * N') • ω)
    rw [zmod_eq_lem_266, zmod_eq_lem_266, smul_smul, h_step_hyp_22828]
    congr 1; ring
  have IsPolyCoeffNatDegLePred6 : Module.finrank ℚ K ≤
      Module.finrank ℚ k * Nat.card ((MonoidHom.fst _ _).comp 𝒢.subtype).range := by
    refine finrank_card_le_of_galois_lem_2 k K h_le_hyp_14978 _ fun σ hσ => ?_
    obtain ⟨u, hu⟩ := h_step_hyp_2836 σ hσ
    exact ⟨⟨(σ, u), hu⟩, rfl⟩
  have hint : ∀ a b, IsIntegral ℤ (Φ a b) := by
    intro a b
    have h := artin_galois_prop_of_matrix_lem_6 (E := E) hD hN (fun l => ((a l).val : ℤ)) (fun l => ((b l).val : ℤ))
    exact (isIntegral_algHom_iff (K.val.restrictScalars ℤ) Subtype.val_injective).mp h
  have hconj : ∀ (σ : K ≃ₐ[ℚ] K) a b, ‖(σ (Φ a b) : ℂ)‖ ≤ Real.exp η := by
    intro σ a b
    obtain ⟨σ', hσ'⟩ := schemes_curves_eq_lem_3492 σ
    rw [← hσ']
    exact exp_norm_le_of_matrix_lem_38 hD hN σ' _ _
  have h_step_hyp_49662 : ∀ (γ : 𝒢) a, ∃ (a' : ι → ZMod (2 * N ^ 2)) (c : ℂ), ‖c‖ = 1 ∧
      ∀ b, (((MonoidHom.fst _ _).comp 𝒢.subtype) γ (Φ a b) : ℂ) = c * Φ a' (γ • b) :=
    fun γ a => (h𝒢 γ γ.2).2 a
  have witt_subspace_eq_zero_lem_174 : ∀ (a : Fin (2 * M ^ Fintype.card ι + 1) → ι → ZMod (2 * N ^ 2))
      (ξ : Fin (2 * M ^ Fintype.card ι + 1) → ℂ) (q : ι → ZMod (2 * N ^ 2)) (j : ℤ),
      (∀ x ∈ S₀, ∑ i, ξ i * Φ (a i) (q + x) = 0) →
        ‖∑ i, ξ i * Φ (a i) (q + j • w)‖ ≤ ε * (Real.exp η * ∑ i, ‖ξ i‖) := by
    intro a ξ q j h
    have key : ∀ c : ι → ℤ, ∑ i, ξ i * (Φ (a i) (q + zmodZmodDef N c) : ℂ) =
        ∑ i, ξ i * SchemesCurvesNs116 E (matrix_linear_exists_lem N fun l => ((a i l).val : ℤ)) θ (matrix_linear_exists_lem N ((fun l => ((q l).val : ℤ)) + c)) := by
      intro c
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hΦ, zmod_le_lem_42, artin_galois_eq_of_zmod_lem_24, artin_galois_eq_of_zmod_lem_24]
    have h0 : ∀ j' : ℤ, ∑ i, ξ i * SchemesCurvesNs116 E (matrix_linear_exists_lem N fun l => ((a i l).val : ℤ)) θ
        (matrix_linear_exists_lem N (fun l => ((q l).val : ℤ)) + (j' : ℝ) • ω') = 0 := by
      intro j'
      have := h (zmodZmodDef N (m • (j' • ω))) ⟨j' • ω, zsmul_mem hω j', rfl⟩
      rw [key] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      funext l
      simp only [matrix_linear_exists_lem, artinGaloisDef_98, ω', Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
      push_cast; simp only [h_le_hyp_11796, h_abs_hyp_162]; field_simp
    have hbound := exp_norm_le_of_matrix_lem_22 hA1 val_fld_2980 h_eq_hyp_1070 hD (fun i => matrix_linear_exists_lem N fun l => ((a i l).val : ℤ)) ξ
      (matrix_linear_exists_lem N fun l => ((q l).val : ℤ)) ω' h_step_hyp_25444 h0 ((j : ℝ) / 2 ^ n)
    have hq : q + j • w = q + zmodZmodDef N ((j * (2 * N' : ℕ)) • ω) := by
      show q + j • zmodZmodDef N ((2 * N') • ω) = _
      rw [artin_galois_eq_lem_9712, zmod_eq_lem_266, ← natCast_zsmul, ← mul_smul]
    have matrix_linear_exists_lem_288 : matrix_linear_exists_lem N ((fun l => ((q l).val : ℤ)) + (j * (2 * N' : ℕ)) • ω) =
        matrix_linear_exists_lem N (fun l => ((q l).val : ℤ)) + ((j : ℝ) / 2 ^ n) • ω' := by
      funext l
      simp only [matrix_linear_exists_lem, artinGaloisDef_98, ω', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; simp only [h_le_hyp_11796]; field_simp; ring
    rw [hq, key, matrix_linear_exists_lem_288]
    exact hbound
  have hP : ∃ P : Finset (ι → ZMod (2 * N ^ 2)), P.card ≤ M ^ Fintype.card ι ∧ ∀ x ∈ S₀,
      ∃ p ∈ P, ∃ c : ℂ, ∀ i, (Φ (y' i) x : ℂ) = c * Φ (y' i) p := by
    obtain ⟨P₀, h_step_hyp_4860, hP₀⟩ := (val_fld_5548 ι).1 L M hM
    refine ⟨P₀.image artin_galois_eq_lem_5626, Finset.card_image_le.trans h_step_hyp_4860, ?_⟩
    rintro x ⟨a, ha, rfl⟩
    obtain ⟨p, hp, b', hb', rfl⟩ := hP₀ a ha
    obtain ⟨c, hc⟩ := hshift L (matrix_linear_exists_lem N (m • p)) b' hb'
    refine ⟨artin_galois_eq_lem_5626 p, Finset.mem_image_of_mem _ hp, c, fun i => ?_⟩
    show (Φ (y' i) (zmodZmodDef N (m • (p + M • b'))) : ℂ) = c * Φ (y' i) (zmodZmodDef N (m • p))
    rw [hy', hy', ← hc (y i) (hy i)]
    congr 1
    funext l
    simp only [matrix_linear_exists_lem, artinGaloisDef_98, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    push_cast; simp only [h_le_hyp_11796, h_abs_hyp_162]; field_simp
  have diff_on_diff_exists_lem_8 : 2 * ((2 ^ Fintype.card ι : ℕ) : ℝ) * (Module.finrank ℚ k : ℝ) *
      Real.log ((2 * ((M ^ Fintype.card ι : ℕ) : ℝ) + 1) * Real.exp η) < -Real.log ε := by
    have hs : 0 < matrixNormSumDef E J (artinGaloisDef_98 ω) := by
      have h := h_step_hyp_25444
      rw [norm_le_lem_182] at h
      exact pos_of_mul_pos_right h (by positivity)
    have e1 : Real.log ((2 * ((M ^ Fintype.card ι : ℕ) : ℝ) + 1) * Real.exp η) =
        Real.log (2 * (M : ℝ) ^ Fintype.card ι + 1) + η := by
      rw [Real.log_mul (by positivity) (Real.exp_pos η).ne', Real.log_exp]
      push_cast
      ring
    have e2 : -Real.log ε = (M : ℝ) ^ 2 / (90 * matrixNormSumDef E J (artinGaloisDef_98 ω)) - Real.log 3 := by
      show -Real.log (3 * Real.exp (-1 / (90 * matrixNormSumDef E J ((1 / M : ℝ) • artinGaloisDef_98 ω)))) = _
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, norm_le_lem_182]
      field_simp
      ring
    rw [e1, e2]
    push_cast
    linarith
  have : Finite (K ≃ₐ[ℚ] K) := by
    have := AlgEquiv.fintype ℚ K
    infer_instance
  have : Finite ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2))) :=
    Finite.of_injective (fun e => (e : (ι → ZMod (2 * N ^ 2)) → ι → ZMod (2 * N ^ 2)))
      fun _ _ h => LinearEquiv.ext (congr_fun h)
  obtain ⟨ξ, h_ne_zero_hyp_416, hξ⟩ := val_fld_2448 K (ι → ZMod (2 * N ^ 2)) 𝒢 (ι → ZMod (2 * N ^ 2))
    ((MonoidHom.fst _ _).comp 𝒢.subtype) S₀ w n (2 ^ Fintype.card ι) (Module.finrank ℚ k)
    (M ^ Fintype.card ι) Φ (Real.exp η) ε y' hstab hw ((val_fld_5548 ι).2 N hN) IsPolyCoeffNatDegLePred6
    (Real.one_le_exp hD.nonneg) (by positivity) hint hconj h_step_hyp_49662 witt_subspace_eq_zero_lem_174 hP diff_on_diff_exists_lem_8
  refine ⟨ξ, h_ne_zero_hyp_416, fun j a ha => ?_⟩
  have h := hξ (artin_galois_eq_lem_5626 (M • a)) ⟨M • a, nsmul_mem ha M, rfl⟩ (j * M)
  have hx : artin_galois_eq_lem_5626 (M • a) + (j * M) • w = zmodZmodDef N (m • M • a + (j * M * (2 * N' : ℕ)) • ω) := by
    show zmodZmodDef N (m • M • a) + (j * M) • zmodZmodDef N ((2 * N') • ω) = _
    rw [zmod_le_lem_42]
    congr 1
    rw [artin_galois_eq_lem_9712, zmod_eq_lem_266, ← natCast_zsmul, ← mul_smul]
  rw [hx] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hy']
  congr 2
  funext l
  simp only [matrix_linear_exists_lem, artinGaloisDef_98, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
  push_cast; simp only [h_le_hyp_11796, h_abs_hyp_162]; field_simp; ring

end MatrixLinearNs790
