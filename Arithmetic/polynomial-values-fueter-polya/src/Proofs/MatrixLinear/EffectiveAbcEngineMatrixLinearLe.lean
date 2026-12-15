import Proofs.PolynomialRings.EffectiveAbcEnginePrimeZmodExists

open MvPolynomial

namespace Arithmetic2.EffectiveAbcEngine

open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (CoreArithmeticNs2718)

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem matrix_linear_le_lem_2358 {n : ℕ} (hn : ∀ l, dep l ≤ n) (v : ConvexMeasureNs106 dep) :
    1 / (p : ℝ) ^ n ≤ val_iff_lem_160 p v := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  have h0 : (0 : ℝ) < (p : ℝ) ^ dep v.1.1 := pow_pos (by linarith) _
  rw [val_iff_lem_160]
  calc 1 / (p : ℝ) ^ n ≤ 1 / (p : ℝ) ^ dep v.1.1 :=
        one_div_le_one_div_of_le h0 (pow_le_pow_right₀ hp (hn _))
    _ ≤ (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1 :=
        div_le_div_of_nonneg_right (one_le_pow₀ hp) h0.le

private theorem matrix_linear_le_lem_192 {n : ℕ} (hn : ∀ l, dep l ≤ n) {a : CombinatoricsGraphNs4 dep} (ha : a ≠ 0) :
    1 / (p : ℝ) ^ n ≤ deg_ne_lem p 1 a := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v, a v ≠ 0 := by simpa using Finsupp.ne_iff.1 ha
  have hsum : deg_ne_lem p 1 a = ∑ u ∈ a.support, (a u : ℝ) * val_iff_lem_160 p u := by
    simp [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  have h1 : (1 : ℝ) ≤ a v := Nat.one_le_cast.2 (Nat.pos_of_ne_zero core_arithmetic_eq_lem_15176)
  rw [hsum]
  calc 1 / (p : ℝ) ^ n ≤ val_iff_lem_160 p v := matrix_linear_le_lem_2358 hn v
    _ ≤ (a v : ℝ) * val_iff_lem_160 p v := le_mul_of_one_le_left (witt_subspace_le_lem_354 v).le h1
    _ ≤ ∑ u ∈ a.support, (a u : ℝ) * val_iff_lem_160 p u :=
        Finset.single_le_sum (f := fun u => (a u : ℝ) * val_iff_lem_160 p u)
          (fun u _ => mul_nonneg (Nat.cast_nonneg _) (witt_subspace_le_lem_354 u).le) (Finsupp.mem_support_iff.2 core_arithmetic_eq_lem_15176)

variable {K : Type} [Field K]

private theorem matrix_linear_mem_lem_968 [Finite ι] (y : ArtinGaloisNs1088 p ι K) {Q : CoreArithmeticNs16 K dep} {γ : ℝ}
    (h : Q ∈ IsSubmoduleAbsLePred p dep K 1 γ) : mvpoly_poly_eq_lem_4 dep K y Q ∈ IsSubmoduleAbsLePred p dep K 1 γ := by
  classical
  have := Fintype.ofFinite ι
  refine supp_iff_lem_50.2 fun a ha => le_of_forall_pos_lt_add fun ε hε => ?_
  have hQ : Q ∈ IsSubmoduleAbsLtPred2 p dep K 1 (γ + ε) :=
    supp_iff_lem_40.2 fun b hb => (supp_iff_lem_50.1 h b hb).trans_lt (lt_add_of_pos_right γ hε)
  exact supp_iff_lem_40.1 (witt_subspace_mem_lem_660 (fun _ => zero_le_one) y hQ) a ha

private theorem matrix_linear_lt_lem_150 (y : ArtinGaloisNs1088 p ι K) (Q : CoreArithmeticNs16 K dep) : mvpoly_poly_eq_lem_4 dep K y (mvpoly_poly_eq_lem_4 dep K (-y) Q) = Q := by
  rw [← artin_galois_eq_zero_lem_142, add_neg_cancel, matrix_linear_eq_zero_lem_934, AlgHom.id_apply]

private theorem matrix_linear_mem_lem_886 {Q : CoreArithmeticNs16 K dep} {θ γ : ℝ} (hθ : θ < γ)
    (h : Q ∈ IsSubmoduleAbsLePred4 p dep K 1 γ) : Q ∈ IsSubmoduleAbsLtPred6 p dep K 1 θ :=
  supp_iff_lem_16.2 fun a ha => hθ.trans_le (supp_iff_lem_72.1 h a ha)

private theorem matrix_linear_mem_lem_2182 (Q : CoreArithmeticNs16 K dep) : Q ∈ IsSubmoduleAbsLePred4 p dep K 1 0 :=
  supp_iff_lem_72.2 fun a _ => witt_subspace_le_lem_98 (fun _ => zero_le_one) a

theorem matrix_linear_eq_lem_13610 : IsPrimeExistsPred222 := by
  intro p _ ι _ _ dep z F G x hF
  classical
  have matrix_linear_le_lem_796 : wittSubspaceDef_564 (Finset.univ : Finset ι) = 1 := funext fun l => by simp [wittSubspaceDef_564]
  rw [matrix_linear_le_lem_796]
  generalize wittDef_82 p (CoreArithmeticNs2718 p) z = y at hF ⊢
  obtain ⟨F', hF'⟩ : ∃ F', F' = mvpoly_poly_eq_lem_4 dep (CoreArithmeticNs2718 p) y F := ⟨_, rfl⟩
  obtain ⟨G', hG'⟩ : ∃ G', G' = mvpoly_poly_eq_lem_4 dep (CoreArithmeticNs2718 p) y G := ⟨_, rfl⟩
  have hcF : constantCoeff F' = ev (CoreArithmeticNs2718 p) dep y F := by
    rw [hF', constantCoeff_eq, coeff_eq_lem_68, witt_subspace_eq_lem_1384, Module.End.one_apply]
  generalize ev (CoreArithmeticNs2718 p) dep y F = c at hF hcF
  obtain ⟨u, hu⟩ : ∃ u : CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep, u = 1 - C c⁻¹ * F' := ⟨_, rfl⟩
  have hu0 : constantCoeff u = 0 := by
    rw [hu, map_sub, map_one, map_mul, constantCoeff_C, hcF, inv_mul_cancel₀ hF, sub_self]
  obtain ⟨n, hn⟩ : ∃ n, ∀ l, dep l ≤ n :=
    ⟨Finset.univ.sup dep, fun l => Finset.le_sup (Finset.mem_univ l)⟩
  obtain ⟨δ, h_step_hyp_59250⟩ : ∃ δ : ℝ, δ = 1 / (p : ℝ) ^ n := ⟨_, rfl⟩
  have hδ : 0 < δ := h_step_hyp_59250 ▸ one_div_pos.2 (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n)
  have h_mem_hyp_4244 : u ∈ IsSubmoduleAbsLePred4 p dep (CoreArithmeticNs2718 p) 1 δ := supp_iff_lem_72.2 fun a ha => h_step_hyp_59250 ▸ matrix_linear_le_lem_192 hn (by
    rintro rfl
    exact (mem_support_iff.1 ha) (by rw [← constantCoeff_eq, hu0]))
  obtain ⟨k, hk⟩ := exists_nat_gt (x / δ)
  have hxk : x < k * δ := (div_lt_iff₀ hδ).1 hk
  obtain ⟨ArtinGaloisNs2100, h_le_hyp_4384⟩ : ∃ ArtinGaloisNs2100 : CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep, ArtinGaloisNs2100 = C c⁻¹ * (∑ i ∈ Finset.range k, u ^ i) * G' :=
    ⟨_, rfl⟩
  have hcc : C c * C c⁻¹ = (1 : CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep) := by rw [← C_mul, mul_inv_cancel₀ hF, C_1]
  have h_mem_hyp_2596 : F' = C c * (1 - u) := by
    rw [hu, sub_sub_cancel, ← mul_assoc, hcc, one_mul]
  have key : F' * ArtinGaloisNs2100 = (1 - u ^ k) * G' := by
    linear_combination (C c⁻¹ * (∑ i ∈ Finset.range k, u ^ i) * G') * h_mem_hyp_2596 +
      ((1 - u) * (∑ i ∈ Finset.range k, u ^ i) * G') * hcc + G' * mul_neg_geom_sum u k +
      F' * h_le_hyp_4384
  obtain ⟨H', h_step_hyp_9856⟩ : ∃ H' : CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep,
      H' = ∑ a ∈ ArtinGaloisNs2100.support.filter (fun a => deg_ne_lem p 1 a ≤ x), monomial a (ArtinGaloisNs2100.coeff a) := ⟨_, rfl⟩
  obtain ⟨IsCombinatoricsGraphLtPred14, h_step_hyp_54656⟩ : ∃ IsCombinatoricsGraphLtPred14 : CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep,
      IsCombinatoricsGraphLtPred14 = ∑ a ∈ ArtinGaloisNs2100.support.filter (fun a => ¬deg_ne_lem p 1 a ≤ x), monomial a (ArtinGaloisNs2100.coeff a) :=
    ⟨_, rfl⟩
  have hsplit : ArtinGaloisNs2100 = H' + IsCombinatoricsGraphLtPred14 := by
    rw [h_step_hyp_9856, h_step_hyp_54656, Finset.sum_filter_add_sum_filter_not]
    exact ArtinGaloisNs2100.as_sum
  have h_lt_hyp_1960 : H' ∈ IsSubmoduleAbsLePred p dep (CoreArithmeticNs2718 p) 1 x := h_step_hyp_9856 ▸ Submodule.sum_mem _ fun a ha =>
    supp_iff_lem_50.2 fun b hb => by
      rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
      exact (Finset.mem_filter.1 ha).2
  have h_prod_mem_hyp_4 : IsCombinatoricsGraphLtPred14 ∈ IsSubmoduleAbsLtPred6 p dep (CoreArithmeticNs2718 p) 1 x := h_step_hyp_54656 ▸ Submodule.sum_mem _ fun a ha =>
    supp_iff_lem_16.2 fun b hb => by
      rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
      exact not_le.1 (Finset.mem_filter.1 ha).2
  have e : G' - F' * H' = u ^ k * G' + IsCombinatoricsGraphLtPred14 * F' := by
    linear_combination (-1 : CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep) * key + F' * hsplit
  refine ⟨mvpoly_poly_eq_lem_4 dep (CoreArithmeticNs2718 p) (-y) H', matrix_linear_mem_lem_968 (-y) h_lt_hyp_1960, ?_⟩
  refine Submodule.mem_comap.2 ?_
  rw [AlgHom.toLinearMap_apply, map_sub, map_mul, matrix_linear_lt_lem_150, ← hF', ← hG', e]
  refine Submodule.add_mem _ (matrix_linear_mem_lem_886 (hxk.trans_eq (add_zero _).symm)
    (witt_subspace_mem_lem_158 (abs_mem_lem_22 h_mem_hyp_4244 k) (matrix_linear_mem_lem_2182 G'))) ?_
  simpa using witt_subspace_mem_lem_364 h_prod_mem_hyp_4 (matrix_linear_mem_lem_2182 F')

end Arithmetic2.EffectiveAbcEngine
