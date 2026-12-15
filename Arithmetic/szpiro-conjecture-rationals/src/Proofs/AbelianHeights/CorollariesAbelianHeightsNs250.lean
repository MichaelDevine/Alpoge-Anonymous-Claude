module
public import Proofs.WittSubspace.CorollariesWittSubspaceExistsPart2

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold

private def AbelianHeightsNs250 (F : ℍ → ℂ) : Prop :=
  Function.Periodic (F ∘ ofComplex) 1 ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ IsBoundedAtImInfty F

private lemma AbelianHeightsNs250.add {F G : ℍ → ℂ} (hF : AbelianHeightsNs250 F) (hG : AbelianHeightsNs250 G) :
    AbelianHeightsNs250 (F + G) :=
  ⟨hF.1.add hG.1, hF.2.1.add hG.2.1, hF.2.2.add hG.2.2⟩

private lemma AbelianHeightsNs250.matrix_linear_eq_of_det_zmod_lem {F : ℍ → ℂ} (c : ℂ) (hF : AbelianHeightsNs250 F) :
    AbelianHeightsNs250 (c • F) := by
  refine ⟨fun z ↦ ?_, hF.2.1.const_smul c, hF.2.2.const_smul_left c⟩
  simpa using congrArg (c * ·) (hF.1 z)

private lemma AbelianHeightsNs250.core_arithmetic_prop_lem_8 {ι : Type*} (s : Finset ι) {F : ι → ℍ → ℂ}
    (hF : ∀ i ∈ s, AbelianHeightsNs250 (F i)) : AbelianHeightsNs250 (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ ↦ rfl, mdifferentiable_const, zero_form_isBoundedAtImInfty⟩
  | insert i t hi IH =>
    rw [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i t)).add
      (IH fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

private lemma AbelianHeightsNs250.has_sum_coeff_eq_of_has_prod_norm_lem {F : ℍ → ℂ} (hF : AbelianHeightsNs250 F) (τ : ℍ) :
    HasSum (fun n ↦ (qExpansion 1 F).coeff n * Function.Periodic.qParam 1 τ ^ n) (F τ) := by
  simpa [smul_eq_mul] using τ.hasSum_qExpansion one_pos hF.1 hF.2.1 hF.2.2

private lemma AbelianHeightsNs250.coeff_eq_of_mvpoly_poly_lem_10 {F : ℍ → ℂ} {c : ℕ → ℂ} (hF : AbelianHeightsNs250 F)
    (hc : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (F τ)) (n : ℕ) :
    (qExpansion 1 F).coeff n = c n := by
  let G : C(ℍ, ℂ) := ⟨F, hF.2.1.continuous⟩
  exact (UpperHalfPlane.qExpansion_coeff_unique (f := G) one_pos
    (analyticAt_cuspFunction_zero one_pos hF.1 hF.2.1 hF.2.2)
    (fun τ ↦ by simpa [G, smul_eq_mul] using hc τ) n).symm

private lemma AbelianHeightsNs250.ext {F G : ℍ → ℂ} (hF : AbelianHeightsNs250 F) (hG : AbelianHeightsNs250 G)
    (h : ∀ n, (qExpansion 1 F).coeff n = (qExpansion 1 G).coeff n) : F = G := by
  funext τ
  exact (hF.has_sum_coeff_eq_of_has_prod_norm_lem τ).unique (by simpa [h] using hG.has_sum_coeff_eq_of_has_prod_norm_lem τ)

private lemma AbelianHeightsNs250.witt_subspace_lt_of_poly_coeff_lem {ι : Type*} (s : Finset ι) (w : ι → ℂ) {F : ι → ℍ → ℂ}
    (hF : ∀ i ∈ s, AbelianHeightsNs250 (F i)) (n : ℕ) :
    (qExpansion 1 (∑ i ∈ s, w i • F i)).coeff n = ∑ i ∈ s, w i * (qExpansion 1 (F i)).coeff n := by
  refine AbelianHeightsNs250.coeff_eq_of_mvpoly_poly_lem_10 (c := fun n ↦ ∑ i ∈ s, w i * (qExpansion 1 (F i)).coeff n)
    (AbelianHeightsNs250.core_arithmetic_prop_lem_8 s fun i hi ↦ (hF i hi).matrix_linear_eq_of_det_zmod_lem (w i)) (fun τ ↦ ?_) n
  have := hasSum_sum fun i hi ↦ ((hF i hi).has_sum_coeff_eq_of_has_prod_norm_lem τ).mul_left (w i)
  simpa [Finset.sum_apply, Finset.sum_mul, mul_assoc] using this

private lemma abelian_heights_mem_lem_46 {M : ℕ} (f : CuspForm (Gamma0 M) 2) : AbelianHeightsNs250 f := by
  have h1 : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  exact ⟨SlashInvariantFormClass.periodic_comp_ofComplex f h1, ModularFormClass.holo f,
    ModularFormClass.bdd_at_infty f⟩

private lemma has_sum_zmod_eq_lem_2 {M h : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hf : CoreArithmeticNs2810 f a) (x : ZMod h) (τ : ℍ) :
    HasSum (fun n : ℕ ↦ (if (n : ZMod h) = x then (a n : ℂ) else 0) *
      Function.Periodic.qParam 1 τ ^ n) (sumZmodZmodDef_30 a h x τ) := by
  have hs : Summable fun n : ℕ ↦ (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n := by
    have hc : ∀ n, (qExpansion 1 f).coeff n = a n := hf
    simpa [hc] using ((abelian_heights_mem_lem_46 f).has_sum_coeff_eq_of_has_prod_norm_lem τ).summable
  have hi := hs.indicator {n : ℕ | (n : ZMod h) = x}
  have he : ({n : ℕ | (n : ZMod h) = x}.indicator fun n : ℕ ↦
      (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) = fun n : ℕ ↦
      (if (n : ZMod h) = x then (a n : ℂ) else 0) * Function.Periodic.qParam 1 τ ^ n := by
    funext n
    by_cases hn : (n : ZMod h) = x <;> simp [Set.indicator, hn]
  rw [he] at hi
  convert hi.hasSum using 1
  unfold sumZmodZmodDef_30
  congr 1
  funext n
  split_ifs <;> simp

private lemma matrix_abs_exists_lem_8 (c k : ℕ) : matrixDetDef_74 c ^ k = matrixDetDef_74 (k * c) := by
  induction k with
  | zero => rw [pow_zero]; ext i j; fin_cases i <;> fin_cases j <;> simp [matrixDetDef_74]
  | succ k ih =>
    rw [pow_succ, ih]
    refine Subtype.ext ?_
    rw [Matrix.SpecialLinearGroup.coe_mul]
    simp only [matrixDetDef_74, Matrix.SpecialLinearGroup.coe_mk]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_mul]

private lemma matrix_eq_lem_1342 (γ : SL(2, ℤ)) (i j : Fin 2) :
    (Matrix.SpecialLinearGroup.mapGL ℝ γ : Matrix (Fin 2) (Fin 2) ℝ) i j =
      (((γ : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ℝ) :=
  rfl

private lemma abelian_heights_dvd_of_matrix_lem {M : ℕ} (f : CuspForm (Gamma0 M) 2) (g X : GL (Fin 2) ℝ)
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 M)
    (h : Matrix.SpecialLinearGroup.mapGL ℝ γ * g = g * X) :
    (f : ℍ → ℂ) ∣[(2 : ℤ)] (g * X) = (f : ℍ → ℂ) ∣[(2 : ℤ)] g := by
  rw [← h, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ)]

private lemma matrix_eq_lem_1520 (a b c d : ℤ) (h : a * d - b * c = 1) :
    ∃ γ : SL(2, ℤ), (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![a, b; c, d] :=
  ⟨⟨!![a, b; c, d], by simp [Matrix.det_fin_two, h]⟩, rfl⟩

private lemma matrix_eq_lem_2866 (c : ℕ) :
    (matrixDetDef_74 c : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (c : ℤ), 1] :=
  rfl

open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup in
private lemma abelian_heights_exists_lem_106 (h m k i : ℕ) (hh : h ≠ 0) :
    ∃ γ ∈ Gamma0 (h ^ 3 * m), mapGL ℝ γ *
      (upperRightHom ((i : ℝ) / h) * mapGL ℝ (matrixDetDef_74 (k * (h ^ 2 * m)))) =
      (upperRightHom ((i : ℝ) / h) * mapGL ℝ (matrixDetDef_74 (k * (h ^ 2 * m)))) *
        upperRightHom 1 := by
  obtain ⟨γ, hγ⟩ := matrix_eq_lem_1520
    (1 - (k * (h ^ 2 * m) : ℤ) - (k * (h ^ 2 * m) : ℤ) * (i * k * h * m))
    ((1 + (i * k * h * m : ℤ)) ^ 2) (-(k * (h ^ 2 * m) : ℤ) ^ 2)
    (1 + (k * (h ^ 2 * m) : ℤ) + (k * (h ^ 2 * m) : ℤ) * (i * k * h * m)) (by ring)
  refine ⟨γ, Gamma0_mem.mpr ((CharP.intCast_eq_zero_iff (ZMod _) _ _).mpr ?_), ?_⟩
  · rw [hγ]
    exact ⟨-(k ^ 2 * h * m : ℤ), by simp; ring⟩
  · have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh
    refine Units.ext ?_
    ext a b
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, matrix_eq_lem_1342, hγ,
      matrix_eq_lem_2866, upperRightHom_apply]
    fin_cases a <;> fin_cases b <;> simp <;> field_simp <;> ring

open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup in
private lemma abelian_heights_exists_lem_124 (h m i : ℕ) (hh : h ≠ 0) :
    ∃ γ ∈ Gamma0 (h ^ 3 * m), mapGL ℝ γ * upperRightHom ((i : ℝ) / h) =
      upperRightHom ((i : ℝ) / h) * mapGL ℝ (matrixDetDef_74 (h ^ 3 * m)) := by
  obtain ⟨γ, hγ⟩ := matrix_eq_lem_1520 (1 + (i * h ^ 2 * m : ℤ)) (-(i ^ 2 * h * m : ℤ))
    (h ^ 3 * m : ℤ) (1 - (i * h ^ 2 * m : ℤ)) (by ring)
  refine ⟨γ, Gamma0_mem.mpr ((CharP.intCast_eq_zero_iff (ZMod _) _ _).mpr ?_), ?_⟩
  · rw [hγ]
    exact ⟨1, by simp⟩
  · have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh
    refine Units.ext ?_
    ext a b
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, matrix_eq_lem_1342, hγ,
      matrix_eq_lem_2866, upperRightHom_apply]
    fin_cases a <;> fin_cases b <;> simp <;> field_simp <;> ring

private lemma matrix_dvd_lem_22 (F : ℍ → ℂ) (γ : SL(2, ℤ)) :
    F ∣[(2 : ℤ)] γ = F ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ :=
  rfl

private lemma matrix_dvd_lem_18 (F : ℍ → ℂ) (s : ℝ) (τ : ℍ) :
    (F ∣[(2 : ℤ)] Matrix.GeneralLinearGroup.upperRightHom s) τ = F (s +ᵥ τ) := by
  have : Matrix.GeneralLinearGroup.upperRightHom s • τ = s +ᵥ τ := by
    ext
    simp [σ, num, denom, coe_vadd, UpperHalfPlane.coe_smul, add_comm]
  rw [ModularForm.slash_apply, this]
  simp [σ, denom, Matrix.GeneralLinearGroup.val_det_apply]

open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup in
private lemma abelian_heights_prop_lem_376 (N : ℕ) [NeZero N] (r : ℚ) (γ : SL(2, ℤ)) :
    IsCusp ((upperRightHom (r : ℝ) * mapGL ℝ γ) • OnePoint.infty)
      (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := by
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff]
  refine ⟨(upperRightHom r * mapGL ℚ γ) • OnePoint.infty, ?_⟩
  rw [← Rat.coe_castHom, OnePoint.map_smul, OnePoint.map_infty, map_mul]
  congr 2
  · refine Units.ext ?_
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  · rw [← (Rat.castHom ℝ).algebraMap_toAlgebra, map_mapGL]

open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup in
private lemma abelian_heights_dvd_lem_188 {h m : ℕ} (hh : h ≠ 0) (hm : m ≠ 0)
    (f : CuspForm (Gamma0 (h ^ 3 * m)) 2) (k i : ℕ) :
    AbelianHeightsNs250 ((f : ℍ → ℂ) ∣[(2 : ℤ)]
      (upperRightHom ((i : ℝ) / h) * mapGL ℝ (matrixDetDef_74 (k * (h ^ 2 * m))))) := by
  have : NeZero (h ^ 3 * m) := ⟨by positivity⟩
  refine ⟨UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_,
    (ModularFormClass.holo f).slash 2 _, ?_⟩
  · obtain ⟨γ, hγ, hconj⟩ := abelian_heights_exists_lem_106 h m k i hh
    refine (matrix_dvd_lem_18 _ 1 τ).symm.trans ?_
    rw [← SlashAction.slash_mul, abelian_heights_dvd_of_matrix_lem f _ _ γ hγ hconj]
  · have hc := abelian_heights_prop_lem_376 (h ^ 3 * m) ((i : ℚ) / h) (matrixDetDef_74 (k * (h ^ 2 * m)))
    push_cast at hc
    exact ((CuspFormClass.zero_at_cusps f hc) _ rfl).isBoundedAtImInfty

private lemma zmod_eq_lem_302 {h : ℕ} [NeZero h] (j : ZMod h) (τ : ℍ) (n : ℕ) :
    Function.Periodic.qParam 1 (((j.val : ℝ) / h +ᵥ τ : ℍ) : ℂ) ^ n =
      Function.Periodic.qParam 1 τ ^ n * ZMod.stdAddChar ((n : ZMod h) * j) := by
  have hj : ((n : ZMod h) * j) = (((n * j.val : ℕ) : ℤ) : ZMod h) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hh : (h : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne h
  rw [hj, ZMod.stdAddChar_coe, Function.Periodic.qParam, Function.Periodic.qParam,
    UpperHalfPlane.coe_vadd, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

private lemma matrix_zmod_dvd_of_sum_lem {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hf : CoreArithmeticNs2810 f a) (x : ZMod h) :
    sumZmodZmodDef_30 a h x = (h : ℂ)⁻¹ • ∑ j : ZMod h, ZMod.stdAddChar (-(x * j)) •
      ((f : ℍ → ℂ) ∣[(2 : ℤ)] Matrix.GeneralLinearGroup.upperRightHom ((j.val : ℝ) / h)) := by
  funext τ
  have hh : (h : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne h
  refine (has_sum_zmod_eq_lem_2 hf x τ).unique ?_
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, matrix_dvd_lem_18]
  have H : ∀ j : ZMod h, HasSum (fun n : ℕ ↦ ZMod.stdAddChar (-(x * j)) *
      ((a n : ℂ) * Function.Periodic.qParam 1 τ ^ n * ZMod.stdAddChar ((n : ZMod h) * j)))
      (ZMod.stdAddChar (-(x * j)) * f ((j.val : ℝ) / h +ᵥ τ)) := by
    intro j
    refine HasSum.mul_left _ ?_
    convert (abelian_heights_mem_lem_46 f).has_sum_coeff_eq_of_has_prod_norm_lem ((j.val : ℝ) / h +ᵥ τ) using 1
    funext n
    rw [hf n, zmod_eq_lem_302, mul_assoc]
  convert (hasSum_sum fun j _ ↦ H j).mul_left (h : ℂ)⁻¹ using 1
  funext n
  have key : ∑ j : ZMod h, ZMod.stdAddChar (-(x * j)) *
      ((a n : ℂ) * Function.Periodic.qParam 1 τ ^ n * ZMod.stdAddChar ((n : ZMod h) * j)) =
      (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n *
        ∑ j : ZMod h, ZMod.stdAddChar (j * ((n : ZMod h) - x)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show j * ((n : ZMod h) - x) = -(x * j) + (n : ZMod h) * j by ring,
      AddChar.map_add_eq_mul]
    ring
  rw [key, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar h), ZMod.card]
  by_cases hn : (n : ZMod h) = x
  · simp [hn]
    field_simp
  · simp [hn, sub_eq_zero]

private lemma zmod_le_lem_20 {h : ℕ} (m : ℕ) (hh : h ≠ 0) : h ^ 3 * m / h = h ^ 2 * m := by
  rw [show h ^ 3 * m = h * (h ^ 2 * m) by ring, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hh)]

private lemma abelian_heights_dvd_of_zmod_lem {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hh : h ^ 3 ∣ M) (hf : CoreArithmeticNs2810 f a) (x : ZMod h) (k : ℕ) :
    AbelianHeightsNs250 (sumZmodZmodDef_30 a h x ∣[(2 : ℤ)] (matrixDetDef_74 (M / h) ^ k)) := by
  obtain ⟨m, rfl⟩ := hh
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := NeZero.ne h
  have hm : m ≠ 0 := by rintro rfl; simp at hM
  rw [zmod_le_lem_20 m infPlaceFinPlaceDiscrDef, matrix_abs_exists_lem_8, matrix_zmod_dvd_of_sum_lem hf, ModularForm.SL_smul_slash,
    SlashAction.sum_slash]
  refine AbelianHeightsNs250.matrix_linear_eq_of_det_zmod_lem _ (AbelianHeightsNs250.core_arithmetic_prop_lem_8 _ fun j _ ↦ ?_)
  rw [ModularForm.SL_smul_slash, matrix_dvd_lem_22, ← SlashAction.slash_mul]
  exact AbelianHeightsNs250.matrix_linear_eq_of_det_zmod_lem _ (abelian_heights_dvd_lem_188 infPlaceFinPlaceDiscrDef hm f k j.val)

private lemma abelian_heights_dvd_of_zmod_lem_8 {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hh : h ^ 3 ∣ M) (hf : CoreArithmeticNs2810 f a) (x : ZMod h) :
    sumZmodZmodDef_30 a h x ∣[(2 : ℤ)] (matrixDetDef_74 (M / h) ^ h) = sumZmodZmodDef_30 a h x := by
  obtain ⟨m, rfl⟩ := hh
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := NeZero.ne h
  rw [zmod_le_lem_20 m infPlaceFinPlaceDiscrDef, matrix_abs_exists_lem_8, matrix_zmod_dvd_of_sum_lem hf, ModularForm.SL_smul_slash,
    SlashAction.sum_slash]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ModularForm.SL_smul_slash, matrix_dvd_lem_22, ← SlashAction.slash_mul]
  obtain ⟨γ, hγ, hconj⟩ := abelian_heights_exists_lem_124 h m j.val infPlaceFinPlaceDiscrDef
  rw [show h * (h ^ 2 * m) = h ^ 3 * m by ring, abelian_heights_dvd_of_matrix_lem f _ _ γ hγ hconj]

private lemma abelian_heights_eq_zero_of_prime_lem (h_step_hyp_58940 : IsPrimeDvdPred14) (hsq : IsPrimeNeZeroPred8)
    {W : WeierstrassCurve ℤ} {a : ℕ → ℤ} {M p : ℕ} (hE : IsPrimeEqZeroPred6 W a)
    (hL : IsPrimeLePred100 a M) (hp : p.Prime) (hp2 : p ^ 2 ∣ M) (n : ℕ) : a (p * n) = 0 := by
  obtain ⟨-, -, h_step_hyp_57612⟩ := hE
  by_cases hΔ : (p : ℤ) ∣ W.Δ
  · have hrel : ∀ n, a (p * n) = cardZmodDef W p * a n := fun n ↦ by
      rw [h_step_hyp_57612 p n hp]; simp [abelianHeightsDef_278, hΔ]
    by_cases he : cardZmodDef W p = 0
    · rw [hrel, he, zero_mul]
    · exact absurd hp2 (hsq a M p (cardZmodDef W p) hp hL he hrel)
  · have hrel : ∀ n, a (p * n) = cardZmodDef W p * a n -
        if p ∣ n then (p : ℤ) * a (n / p) else 0 := fun n ↦ by
      rw [h_step_hyp_57612 p n hp]; simp [abelianHeightsDef_278, hΔ]
    exact absurd (dvd_trans (dvd_pow_self p two_ne_zero) hp2)
      (h_step_hyp_58940 a M p (cardZmodDef W p) hp hL hrel)

private lemma abelian_heights_dvd_of_prime_lem_30 (h_step_hyp_58940 : IsPrimeDvdPred14) (hdvd : IsPrimeNeZeroPred34)
    {W : WeierstrassCurve ℤ} {a : ℕ → ℤ} {M : ℕ} (hE : IsPrimeEqZeroPred6 W a)
    (hL : IsPrimeLePred100 a M) (l : ℕ) (hl : l.Prime) (n : ℕ) :
    a (l * n) = cardZmodDef W l * a n - if l ∣ n ∧ ¬ l ∣ M then (l : ℤ) * a (n / l) else 0 := by
  obtain ⟨-, polynomial_rings_lt_lem_106, h_step_hyp_57612⟩ := hE
  obtain ⟨f, hf⟩ := hL.2.1
  by_cases hΔ : (l : ℤ) ∣ W.Δ
  · have h_log_le_hyp_124 : l ∣ M := hdvd M l f a (cardZmodDef W l) hl hf (by rw [polynomial_rings_lt_lem_106]; exact one_ne_zero)
      fun n ↦ by rw [h_step_hyp_57612 l n hl]; simp [abelianHeightsDef_278, hΔ]
    rw [h_step_hyp_57612 l n hl]; simp [abelianHeightsDef_278, hΔ, h_log_le_hyp_124]
  · have h_log_le_hyp_124 : ¬ l ∣ M := h_step_hyp_58940 a M l (cardZmodDef W l) hl hL
      fun n ↦ by rw [h_step_hyp_57612 l n hl]; simp [abelianHeightsDef_278, hΔ]
    rw [h_step_hyp_57612 l n hl]; simp [abelianHeightsDef_278, hΔ, h_log_le_hyp_124]

private lemma abelian_heights_eq_of_prime_lem_10 {p M : ℕ} (hp : p.Prime) (e : ℕ → ℤ) {b d : ℕ → ℂ}
    (polynomial_rings_eq_lem_496 : b 0 = 0) (core_arithmetic_exists_lem_828 : d 0 = 0) (abelian_heights_eq_lem_1782 : ∀ n, b (p * n) = 0) (core_arithmetic_prop_of_abs_lem_6 : ∀ n, d (p * n) = 0)
    (hb : ∀ l, l.Prime → l ≠ p → ∀ n,
      b (l * n) = e l * b n - if l ∣ n ∧ ¬ l ∣ M then (l : ℂ) * b (n / l) else 0)
    (hd : ∀ l, l.Prime → l ≠ p → ∀ n,
      d (l * n) = e l * d n - if l ∣ n ∧ ¬ l ∣ M then (l : ℂ) * d (n / l) else 0)
    (h1 : b 1 = d 1) : b = d := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · rw [polynomial_rings_eq_lem_496, core_arithmetic_exists_lem_828]
      · exact h1
    · by_cases hpn : p ∣ n
      · obtain ⟨m, rfl⟩ := hpn
        rw [abelian_heights_eq_lem_1782, core_arithmetic_prop_of_abs_lem_6]
      · obtain ⟨l, hl, hln⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
        have combinatorics_graph_ne_zero_lem_98 : l ≠ p := by rintro rfl; exact hpn hln
        obtain ⟨m, rfl⟩ := hln
        have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
        have hml : m < l * m := by have := hl.two_le; nlinarith
        rw [hb l hl combinatorics_graph_ne_zero_lem_98 m, hd l hl combinatorics_graph_ne_zero_lem_98 m, ih m hml]
        split_ifs
        · rw [ih (m / l) (lt_of_le_of_lt (Nat.div_le_self _ _) hml)]
        · rfl

private noncomputable def sumZmodZmodDef_24 (a : ℕ → ℤ) (M h : ℕ) [NeZero h] (x y : ZMod h) : ℍ → ℂ :=
  ∑ k : ZMod h, ((h : ℂ)⁻¹ * ZMod.stdAddChar (-(y * k))) •
    sumZmodZmodDef_30 a h x ∣[(2 : ℤ)] (matrixDetDef_74 (M / h) ^ k.val)

private lemma zmod_eq_of_sum_lem_8 (a : ℕ → ℤ) (M h : ℕ) [NeZero h] (x : ZMod h) :
    ∑ y : ZMod h, sumZmodZmodDef_24 a M h x y = sumZmodZmodDef_30 a h x := by
  have hc (k : ZMod h) := AddChar.sum_mulShift (-k) (ZMod.isPrimitive_stdAddChar h)
  simp only [sumZmodZmodDef_24, mul_neg, neg_eq_zero, ZMod.card] at hc ⊢
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Finset.mul_sum, hc]
  rw [Finset.sum_eq_single (0 : ZMod h) (fun k _ hk ↦ by simp [hk]) (by simp)]
  simp [Nat.cast_ne_zero.mpr (NeZero.ne h)]

private lemma abelian_heights_dvd_of_zmod_lem_6 {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hh : h ^ 3 ∣ M) (hf : CoreArithmeticNs2810 f a) (x : ZMod h) (j : ℕ) :
    sumZmodZmodDef_30 a h x ∣[(2 : ℤ)] (matrixDetDef_74 (M / h) ^ j) =
      sumZmodZmodDef_30 a h x ∣[(2 : ℤ)] (matrixDetDef_74 (M / h) ^ (j % h)) := by
  conv_lhs => rw [← Nat.div_add_mod j h, pow_add, pow_mul, SlashAction.slash_mul]
  congr 1
  induction j / h with
  | zero => simp
  | succ n ih => rw [pow_succ, SlashAction.slash_mul, ih, abelian_heights_dvd_of_zmod_lem_8 hM hh hf]

private lemma zmod_dvd_lem_8 {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hh : h ^ 3 ∣ M) (hf : CoreArithmeticNs2810 f a) (x y : ZMod h) :
    sumZmodZmodDef_24 a M h x y ∣[(2 : ℤ)] matrixDetDef_74 (M / h) =
      ZMod.stdAddChar y • sumZmodZmodDef_24 a M h x y := by
  have zmodDef_48 (k : ZMod h) : (sumZmodZmodDef_30 a h x ∣[(2 : ℤ)] (matrixDetDef_74 (M / h) ^ k.val)) ∣[(2 : ℤ)]
      matrixDetDef_74 (M / h) = sumZmodZmodDef_30 a h x ∣[(2 : ℤ)] (matrixDetDef_74 (M / h) ^ (k + 1).val) := by
    rw [← SlashAction.slash_mul, ← pow_succ, abelian_heights_dvd_of_zmod_lem_6 hM hh hf x (k.val + 1),
      ← ZMod.val_natCast]
    push_cast
    rw [ZMod.natCast_zmod_val]
  simp only [sumZmodZmodDef_24, SlashAction.sum_slash, ModularForm.SL_smul_slash, zmodDef_48, Finset.smul_sum,
    smul_smul]
  conv_lhs => rw [← (Equiv.subRight (1 : ZMod h)).sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Equiv.subRight_apply, sub_add_cancel]
  rw [show -(y * (j - 1)) = y + -(y * j) by ring, AddChar.map_add_eq_mul, mul_left_comm]

private lemma zmod_prop_of_prime_lem_16 {p α n : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n) :
    IsUnit (n : ZMod (p ^ α)) :=
  (ZMod.isUnit_iff_coprime _ _).mpr
    (Nat.Coprime.pow_right α (Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr hn)))

private lemma zmod_not_of_prime_lem {p α n : ℕ} (hp : p.Prime) (hα : 1 ≤ α) (hn : p ∣ n) :
    ¬ IsUnit (n : ZMod (p ^ α)) := fun hu ↦ by
  have hc : Nat.Coprime n p :=
    ((ZMod.isUnit_iff_coprime _ _).mp hu).coprime_dvd_right (dvd_pow_self p (by omega))
  exact hp.ne_one (Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hn dvd_rfl))

private lemma abelian_heights_eq_zero_of_prime_zmod_lem_2 {a : ℕ → ℤ} {p α : ℕ} (hp : p.Prime)
    (ha : ∀ n, a (p * n) = 0) {x : ZMod (p ^ α)} (hx : ¬ IsUnit x) :
    sumZmodZmodDef_30 a (p ^ α) x = 0 := by
  funext τ
  simp only [sumZmodZmodDef_30, Pi.zero_apply]
  refine (tsum_congr fun n ↦ ?_).trans tsum_zero
  split_ifs with hn
  · obtain ⟨m, rfl⟩ : p ∣ n := not_not.mp fun hpn ↦ hx (hn ▸ zmod_prop_of_prime_lem_16 hp hpn)
    simp [ha m]
  · rfl

private lemma zmod_eq_of_sum_lem_14 {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hf : CoreArithmeticNs2810 f a) : ∑ x : ZMod h, sumZmodZmodDef_30 a h x = (f : ℍ → ℂ) := by
  funext τ
  rw [Finset.sum_apply]
  refine (hasSum_sum fun x _ ↦ has_sum_zmod_eq_lem_2 hf x τ).unique ?_
  have hc : ∀ n, (qExpansion 1 f).coeff n = a n := hf
  convert (abelian_heights_mem_lem_46 f).has_sum_coeff_eq_of_has_prod_norm_lem τ using 2 with n
  rw [← Finset.sum_mul, Finset.sum_ite_eq, hc]
  simp

private lemma abelian_heights_dvd_lem_66 {F : ℍ → ℂ} {γ : SL(2, ℤ)} {z : ℂ}
    (h : F ∣[(2 : ℤ)] γ = z • F) (n : ℕ) : F ∣[(2 : ℤ)] (γ ^ n) = z ^ n • F := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, SlashAction.slash_mul, ih, ModularForm.SL_smul_slash, h, smul_smul, pow_succ]

theorem abelian_heights_dvd_lem_74 : IsWittSubspaceEqPred1558 := by
  intro h_step_hyp_2936 h_step_hyp_25604 h_step_hyp_58940 hsq hdvd h_step_hyp_61020 h_step_hyp_57512 W a M p α _ _ hE hL hp hα hh
  have hpq : p ∣ p ^ α := dvd_pow_self p (by omega)
  have h_dvd_hyp_212 : p ^ α ∣ M := dvd_trans (dvd_pow_self _ three_ne_zero) hh
  have h_not_hyp_164 : p ∣ M := dvd_trans hpq h_dvd_hyp_212
  have hM : 1 ≤ M := hL.1
  obtain ⟨f, hf⟩ := hL.2.1
  have hap : ∀ n, a (p * n) = 0 := abelian_heights_eq_zero_of_prime_lem h_step_hyp_58940 hsq hE hL hp
    (dvd_trans (pow_dvd_pow_of_dvd hpq 2) (dvd_trans (pow_dvd_pow _ (by norm_num)) hh))
  have hR := abelian_heights_dvd_of_zmod_lem hM hh hf
  have h_step_hyp_14068 (x : ZMod (p ^ α)) : AbelianHeightsNs250 (sumZmodZmodDef_30 a (p ^ α) x) := by simpa using hR x 0
  have hS (x y : ZMod (p ^ α)) : AbelianHeightsNs250 (sumZmodZmodDef_24 a M (p ^ α) x y) :=
    AbelianHeightsNs250.core_arithmetic_prop_lem_8 _ fun k _ ↦ (hR x k.val).matrix_linear_eq_of_det_zmod_lem _
  obtain ⟨hsupp, -⟩ := h_step_hyp_2936 a M (p ^ α) hM hh ⟨f, hf⟩
  have h_nonempty_hyp_44 (x y : ZMod (p ^ α)) (n : ℕ) (hn : (n : ZMod (p ^ α)) ≠ x) :
      (qExpansion 1 (sumZmodZmodDef_24 a M (p ^ α) x y)).coeff n = 0 := by
    rw [sumZmodZmodDef_24, AbelianHeightsNs250.witt_subspace_lt_of_poly_coeff_lem _ _ fun k _ ↦ hR x k.val]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hsupp x k.val n hn, mul_zero]
  have hT (t : ZMod (p ^ α)) (n : ℕ) : (qExpansion 1 (sumZmodZmodDef_8 a M (p ^ α) t)).coeff n =
      ∑ x : (ZMod (p ^ α))ˣ, (qExpansion 1 (sumZmodZmodDef_24 a M (p ^ α) x
        (t * ((x⁻¹ : (ZMod (p ^ α))ˣ) : ZMod _)))).coeff n := by
    have := AbelianHeightsNs250.witt_subspace_lt_of_poly_coeff_lem Finset.univ (fun _ ↦ (1 : ℂ)) (F := fun x : (ZMod (p ^ α))ˣ ↦
      sumZmodZmodDef_24 a M (p ^ α) x (t * ((x⁻¹ : (ZMod (p ^ α))ˣ) : ZMod _))) (fun x _ ↦ hS _ _) n
    simp only [one_smul, one_mul] at this
    rw [← this]
    simp only [sumZmodZmodDef_8, sumZmodZmodDef_24, mul_assoc]
  have h_step_hyp_98 (t : ZMod (p ^ α)) (n : ℕ) (hn : ¬ IsUnit (n : ZMod (p ^ α))) :
      (qExpansion 1 (sumZmodZmodDef_8 a M (p ^ α) t)).coeff n = 0 := by
    rw [hT]
    exact Finset.sum_eq_zero fun x _ ↦ h_nonempty_hyp_44 _ _ n fun h ↦ hn (h ▸ x.isUnit)
  have hmul (t : ZMod (p ^ α)) (n : ℕ) : (qExpansion 1 (sumZmodZmodDef_8 a M (p ^ α) t)).coeff n =
      (qExpansion 1 (sumZmodZmodDef_8 a M (p ^ α) t)).coeff 1 * a n := by
    refine congrFun (abelian_heights_eq_of_prime_lem_10 (M := M) hp (fun l ↦ cardZmodDef W l)
      (b := fun n ↦ (qExpansion 1 (sumZmodZmodDef_8 a M (p ^ α) t)).coeff n)
      (d := fun n ↦ (qExpansion 1 (sumZmodZmodDef_8 a M (p ^ α) t)).coeff 1 * a n)
      (h_step_hyp_98 t 0 (zmod_not_of_prime_lem hp hα (dvd_zero p))) (by simp [hE.1])
      (fun n ↦ h_step_hyp_98 t _ (zmod_not_of_prime_lem hp hα (dvd_mul_right p n))) (fun n ↦ by simp [hap n])
      (fun l hl combinatorics_graph_ne_zero_lem_98 n ↦ h_step_hyp_25604 a M (p ^ α) l (cardZmodDef W l) t hM hh ⟨f, hf⟩ hl
        (fun hd ↦ combinatorics_graph_ne_zero_lem_98 ((Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow hd)))
        (abelian_heights_dvd_of_prime_lem_30 h_step_hyp_58940 hdvd hE hL l hl) n)
      (fun l hl _ n ↦ ?_) (by simp [hE.2.1])) n
    rw [abelian_heights_dvd_of_prime_lem_30 h_step_hyp_58940 hdvd hE hL l hl n]
    split_ifs <;> push_cast <;> ring
  set c : ZMod (p ^ α) → ℂ := fun t ↦ (qExpansion 1 (sumZmodZmodDef_8 a M (p ^ α) t)).coeff 1
  have h_eq_hyp_322 (x : (ZMod (p ^ α))ˣ) (y : ZMod (p ^ α)) :
      sumZmodZmodDef_24 a M (p ^ α) x y = c (y * x) • sumZmodZmodDef_30 a (p ^ α) x := by
    refine AbelianHeightsNs250.ext (hS _ _) ((h_step_hyp_14068 _).matrix_linear_eq_of_det_zmod_lem _) fun n ↦ ?_
    rw [AbelianHeightsNs250.coeff_eq_of_mvpoly_poly_lem_10 ((h_step_hyp_14068 _).matrix_linear_eq_of_det_zmod_lem (c (y * x)))
      (c := fun n ↦ c (y * x) * ((if (n : ZMod (p ^ α)) = x then (a n : ℂ) else 0))) (fun τ ↦ by
        simpa [mul_assoc] using (has_sum_zmod_eq_lem_2 hf (x : ZMod (p ^ α)) τ).mul_left (c (y * x)))]
    by_cases hn : (n : ZMod (p ^ α)) = x
    · have := hT (y * x) n
      rw [Finset.sum_eq_single x
        (fun z _ hzx ↦ h_nonempty_hyp_44 _ _ n fun h ↦ hzx (Units.ext (h.symm.trans hn))) (by simp),
        Units.mul_inv_cancel_right] at this
      rw [← this, hmul, ite_eq_left_of_eq_true _ _ (eq_true hn)]
    · rw [h_nonempty_hyp_44 _ _ n hn, ite_eq_right_of_eq_false _ _ (eq_false hn), mul_zero]
  have h_le_hyp_352 (x : (ZMod (p ^ α))ˣ) (t : ZMod (p ^ α)) (ht : c t ≠ 0) :
      sumZmodZmodDef_30 a (p ^ α) x ∣[(2 : ℤ)] matrixDetDef_74 (M / p ^ α) =
        ZMod.stdAddChar (t * ((x⁻¹ : (ZMod (p ^ α))ˣ) : ZMod _)) • sumZmodZmodDef_30 a (p ^ α) x := by
    have h1 := zmod_dvd_lem_8 hM hh hf (x : ZMod (p ^ α)) (t * ((x⁻¹ : (ZMod (p ^ α))ˣ) : ZMod _))
    rw [h_eq_hyp_322 x, Units.inv_mul_cancel_right, ModularForm.SL_smul_slash, smul_comm] at h1
    exact smul_right_injective _ ht h1
  have hR1 : sumZmodZmodDef_30 a (p ^ α) 1 ≠ 0 := fun h0 ↦ by
    have e1 := AbelianHeightsNs250.coeff_eq_of_mvpoly_poly_lem_10 (h_step_hyp_14068 1) (fun τ ↦ has_sum_zmod_eq_lem_2 hf 1 τ) 1
    rw [AbelianHeightsNs250.coeff_eq_of_mvpoly_poly_lem_10 (h_step_hyp_14068 1) (c := fun _ ↦ 0) (fun τ ↦ by simp [h0, hasSum_zero]) 1] at e1
    simp [hE.2.1] at e1
  have hsum : ∑ y, c y = 1 := by
    have h1 := zmod_eq_of_sum_lem_8 a M (p ^ α) 1
    simp only [fun y ↦ (by simpa using h_eq_hyp_322 1 y : sumZmodZmodDef_24 a M (p ^ α) 1 y =
      c y • sumZmodZmodDef_30 a (p    ^ α) 1), ← Finset.sum_smul] at h1
    have h3 : ((∑ y, c y) - 1) • sumZmodZmodDef_30 a (p ^ α) 1 = 0 := by
      rw [sub_smul, h1, one_smul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hR1)
  obtain ⟨t0, -, matrix_linear_exists_lem_1318⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; exact one_ne_zero)
  by_cases hu : IsUnit t0
  · exact ⟨hu.unit, by simpa using h_le_hyp_352 1 t0 matrix_linear_exists_lem_1318⟩
  exfalso
  obtain ⟨w, hw⟩ : p ∣ t0.val := not_not.mp fun hpn ↦
    hu (ZMod.natCast_zmod_val t0 ▸ zmod_prop_of_prime_lem_16 hp hpn)
  have hz : ((p ^ α / p : ℕ) : ZMod (p ^ α)) * t0 = 0 := by
    rw [← ZMod.natCast_zmod_val t0, hw, ← Nat.cast_mul, ← mul_assoc,
      Nat.div_mul_cancel hpq, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hfix (x : ZMod (p ^ α)) :
      sumZmodZmodDef_30 a (p ^ α) x ∣[(2 : ℤ)] (matrixDetDef_74 (M / p ^ α) ^ (p ^ α / p)) =
        sumZmodZmodDef_30 a (p ^ α) x := by
    by_cases hx : IsUnit x
    · obtain ⟨u, rfl⟩ := hx
      rw [abelian_heights_dvd_lem_66 (h_le_hyp_352 u t0 matrix_linear_exists_lem_1318), ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
        ← mul_assoc, hz, zero_mul, AddChar.map_zero_eq_one, one_smul]
    · simp [abelian_heights_eq_zero_of_prime_zmod_lem_2 hp hap hx]
  have deriv_coeff_nat_deg_le_lem_6 : matrixDetDef_74 (M / p ^ α) ^ (p ^ α / p) = matrixDetDef_74 (M / p) := by
    rw [matrix_abs_exists_lem_8]
    congr 1
    obtain ⟨m, hm⟩ := h_dvd_hyp_212
    obtain ⟨r, hr⟩ := hpq
    rw [hm, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne _)), hr,
      Nat.mul_div_cancel_left _ hp.pos, mul_assoc, Nat.mul_div_cancel_left _ hp.pos, mul_comm]
  have hfv : (f : ℍ → ℂ) ∣[(2 : ℤ)] matrixDetDef_74 (M / p) = f := by
    rw [← zmod_eq_of_sum_lem_14 (h := p ^ α) hf, ← deriv_coeff_nat_deg_le_lem_6, SlashAction.sum_slash]
    exact Finset.sum_congr rfl fun x _ ↦ hfix x
  let S : Subgroup SL(2, ℤ) :=
    { carrier := {γ | (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f}
      mul_mem' := fun {x y} hx hy ↦ by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [SlashAction.slash_mul, hx, hy]
      one_mem' := SlashAction.slash_one _ _
      inv_mem' := fun {x} hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        conv_lhs => rw [← hx]
        rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one] }
  have hle : Gamma0 (M / p) ≤ S := by
    rw [← h_step_hyp_57512 (M / p) p hp, Nat.mul_div_cancel' h_not_hyp_164]
    refine sup_le (fun γ hγ ↦ ?_) (Subgroup.zpowers_le.mpr hfv)
    change (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f
    rw [ModularForm.SL_slash]
    exact SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)
  exact hL.2.2 p hp h_not_hyp_164 (h_step_hyp_61020 M (M / p) f a hM (Nat.div_pos (Nat.le_of_dvd hM h_not_hyp_164) hp.pos) hf
    fun γ hγ ↦ hle hγ)

end Corollaries
