import Proofs.MatrixLinear.MatrixLinearNs496AbelianHeights240

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50
namespace MatrixLinearNs496
open ArtinGaloisNs1868.V Module IsLocalRing IntermediateField
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem matrix_linear_prop_of_sum_lem_82 {M : Type} [AddCommMonoid M] [Fintype ↥(tot_deg_sum_prod_exists_lem W f)] (g : Comp2 L W → M) :
    ∑ᶠ V ∈ tot_deg_sum_prod_exists_lem W f, g V = ∑ V : ↥(tot_deg_sum_prod_exists_lem W f), g V.1 := by
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]

theorem finrank_sum_eq_lem_4 {k ι : Type} [Field k] [Fintype ι] (M : ι → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module k (M i)] (h : ∀ i, FiniteDimensional k (M i)) :
    finrank k (∀ i, M i) = ∑ i, finrank k (M i) := Module.finrank_pi_fintype k

def IsLinIndepMemPred2 (c : MatrixLinearNs1722 W f) : abelianHeightsDef_240 c →ₗ[ResidueField W] ((V : ↥(tot_deg_sum_prod_exists_lem W f)) → V.1.PolynomialRingsStruct14) :=
  LinearMap.pi fun V => (matrixDef_200 (c.E V.1)).subtype.comp (LinearMap.proj V)

variable [IsAlgClosed (ResidueField W)] [∀ V : Comp2 L W, CoreArithmeticNs2252 (ResidueField W) V.PolynomialRingsStruct14]

theorem finrank_le_of_lin_indep_lem (c : MatrixLinearNs1722 W f) (N : Finset (MatrixLinearNs118 L W)) (hN : ∀ b ∈ N, b.1 ∈ tot_deg_sum_prod_exists_lem W f)
    [Fintype ↥(tot_deg_sum_prod_exists_lem W f)] {n : ℕ} (y : Fin n → ∀ V : Comp2 L W, V.PolynomialRingsStruct14) (hy : ∀ i, c.IsPolynomialRingsExistsPred340 (y i))
    (hi : LinearIndependent (ResidueField W) fun i (V : tot_deg_sum_prod_exists_lem W f) => y i V.1) :
    n ≤ finrank (ResidueField W) ((ConvexMeasureGenNs f N).comap (matrixLinearDef_226 c N hN)) := by
  let z : Fin n → abelianHeightsDef_240 c := fun i V => ⟨y i V.1, (hy i).1 V.1 V.2⟩
  have hz : ∀ i, z i ∈ (ConvexMeasureGenNs f N).comap (matrixLinearDef_226 c N hN) := fun i b b' e => by
    rw [matrix_linear_eq_lem_1798, matrix_linear_eq_lem_1798]
    exact (hy i).2 b.1 b'.1 (hN _ b.2) (hN _ b'.2) e
  have h1 : LinearIndependent (ResidueField W) z := LinearIndependent.of_comp (IsLinIndepMemPred2 c) hi
  have h2 : LinearIndependent (ResidueField W)
      fun i => (⟨z i, hz i⟩ : ↥((ConvexMeasureGenNs f N).comap (matrixLinearDef_226 c N hN))) :=
    LinearIndependent.of_comp ((ConvexMeasureGenNs f N).comap (matrixLinearDef_226 c N hN)).subtype h1
  simpa using h2.fintype_card_le_finrank

variable [CharZero (ResidueField W)]

theorem val_iff_lem_42 (matrix_eq_zero_lem_168 : ConvexMeasureNs280) (c : MatrixLinearNs1722 W f) (N : Finset (MatrixLinearNs118 L W)) (hN : ∀ b ∈ N, b.1 ∈ tot_deg_sum_prod_exists_lem W f)
    [Fintype ↥(tot_deg_sum_prod_exists_lem W f)] (hd : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, 2 * V.g - 1 + (N.card : ℤ) ≤ (c.E V).degree) :
    (finrank (ResidueField W) ((ConvexMeasureGenNs f N).comap (matrixLinearDef_226 c N hN)) : ℤ) + ∑ V : ↥(tot_deg_sum_prod_exists_lem W f), (V.1.g - 1) + N.card ≤
      ∑ V : ↥(tot_deg_sum_prod_exists_lem W f), (c.E V.1).degree + (N.image fun b => b.core_arithmetic_eq_lem_236 f).card := by
  have hr : LinearMap.range (matrixLinearDef_226 c N hN) ⊔ ConvexMeasureGenNs f N = ⊤ := by
    refine eq_top_iff.2 fun v _ => Submodule.mem_sup_left ?_
    refine inj_mem_lem_8 matrix_eq_zero_lem_168 c N hN Set.univ (fun V hV _ => ?_) v fun b hb => absurd (Set.mem_univ _) hb
    have h1 := hd V hV
    have h2 := Finset.card_filter_le N fun b => b.1 = V
    omega
  have h1 := count_2 (matrixLinearDef_226 c N hN) (ConvexMeasureGenNs f N) hr
  have h2 := finrank_card_le_lem_28 f N
  have h3 : finrank (ResidueField W) (↥N → ResidueField W) = N.card := by simp
  have h4 : finrank (ResidueField W) (abelianHeightsDef_240 c) = ∑ V : ↥(tot_deg_sum_prod_exists_lem W f), tensorLiouvilleDef_12 (c.E V.1) :=
    finrank_sum_eq_lem_4 (fun V : ↥(tot_deg_sum_prod_exists_lem W f) => ↥(matrixDef_200 (c.E V.1))) fun _ => inferInstance
  have h5 : ((∑ V : ↥(tot_deg_sum_prod_exists_lem W f), tensorLiouvilleDef_12 (c.E V.1) : ℕ) : ℤ) + ∑ V : ↥(tot_deg_sum_prod_exists_lem W f), (V.1.g - 1) =
      ∑ V : ↥(tot_deg_sum_prod_exists_lem W f), (c.E V.1).degree := by
    rw [Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun V _ => ?_
    have a := hd V.1 V.2
    have e : V.1.g = genus (ResidueField W) V.1.PolynomialRingsStruct14 := rfl
    have := (matrix_eq_zero_lem_168 (ResidueField W) V.1.PolynomialRingsStruct14).1 (c.E V.1) (by omega)
    omega
  omega

end MatrixLinearNs496
open MatrixLinearNs496 ArtinGaloisNs1868.V Module IsLocalRing IntermediateField
open scoped Classical

theorem matrix_linear_eq_lem_2920 (h : CoreArithmeticStruct382) : IsSchemesCurvesLePred42 := by
  intro K L _ _ _ _ _ _ W hW f hf c N hN
  obtain ⟨hA, hC, hV, -⟩ := h.basic K L W hW
  have := fun V : Comp2 L W => (hV V).1
  have : Fintype ↥(tot_deg_sum_prod_exists_lem W f) := (h.closure K L W hW f hf).1.fintype
  obtain ⟨hS, ⟨p, -, coeffDef_22, pE⟩, hT⟩ := h.sections K L W hW f hf
  have hF := (h.frame K L W hW f hf).1
  have tr : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, Transcendental (ResidueField W) (V.zmodZmodDef f) := fun V hm => ((hV V).2.2.1 f).1 hm
  have pd : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, (p.E V).degree = finrank (ResidueField W)⟮V.zmodZmodDef f⟯ V.PolynomialRingsStruct14 := fun V hm => by
    rw [pE V hm, finrank_deg_eq_lem_2 (tr V hm)]
  have p1 : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, 1 ≤ (p.E V).degree := fun V hm => by
    rw [pd V hm]
    have := separable_exists_lem_6 (tr V hm)
    exact_mod_cast finrank_pos
  have mvpolyPolyIdealDef_138 : ∑ V : ↥(tot_deg_sum_prod_exists_lem W f), (p.E V.1).degree = p.D.degree := by
    rw [coeffDef_22, finrank_deg_eq_lem_2 hf, ← hF, matrix_linear_prop_of_sum_lem_82, Nat.cast_sum]
    exact Finset.sum_congr rfl fun V _ => pd V.1 V.2
  obtain ⟨n, n0, hn⟩ : ∃ n : ℤ, 0 ≤ n ∧ ∀ V ∈ tot_deg_sum_prod_exists_lem W f, 2 * V.g - 1 + (N.card : ℤ) - (c.E V).degree ≤ n := by
    obtain ⟨m, hm⟩ := (Set.finite_range fun V : ↥(tot_deg_sum_prod_exists_lem W f) =>
      2 * V.1.g - 1 + (N.card : ℤ) - (c.E V.1).degree).bddAbove
    exact ⟨max m 0, le_max_right _ _, fun V hm' => (hm ⟨⟨V, hm'⟩, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨d, -, core_arithmetic_lt_lem_528, IsConvexMeasureEqPred148⟩ := hT c p n
  have de : ∀ V, (d.E V).degree = (c.E V).degree + n * (p.E V).degree := fun V => by
    rw [IsConvexMeasureEqPred148, map_add, map_zsmul, smul_eq_mul]
  have mvpoly_poly_det_exists_lem_2 : d.D.degree = c.D.degree + n * p.D.degree := by rw [core_arithmetic_lt_lem_528, map_add, map_zsmul, smul_eq_mul]
  have h1 := val_iff_lem_42 h.IsAbsExistsPred204 d N hN fun V hm => by
    have a := hn V hm
    have b := mul_le_mul_of_nonneg_left (p1 V hm) n0
    rw [de]
    linarith
  obtain ⟨e, -, -, matrixLinearDef_166, sum_eq_lem_1098⟩ := h.lattice K L W hW f hf (matrixDef_200 d.D) inferInstance
  have he : ∀ i, ArtinGaloisNs544 W.toSubring e (e i) := fun i =>
    ⟨Pi.single i 1, fun j => by
      by_cases hj : j = i
      · rw [hj, Pi.single_eq_same]; exact one_mem _
      · rw [Pi.single_eq_of_ne hj]; exact zero_mem _, by simp [Pi.single_apply]⟩
  have h2 := finrank_le_of_lin_indep_lem d N hN (fun i V => V.zmodZmodDef (e i))
    (fun i => ((hS d).2 (e i) ((sum_eq_lem_1098 _).1 (he i)).1 ((sum_eq_lem_1098 _).1 (he i)).2).2) matrixLinearDef_166
  have h3 := schemes_curves_prop_lem_330 d.D
  have h4 : ∑ V : ↥(tot_deg_sum_prod_exists_lem W f), (d.E V.1).degree =
      ∑ V : ↥(tot_deg_sum_prod_exists_lem W f), (c.E V.1).degree + n * p.D.degree := by
    rw [← mvpolyPolyIdealDef_138, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun V _ => de V.1
  have h5 : (tensorLiouvilleDef_12 d.D : ℤ) ≤ finrank (ResidueField W) ((ConvexMeasureGenNs f N).comap (matrixLinearDef_226 d N hN)) := by exact_mod_cast h2
  rw [matrix_linear_prop_of_sum_lem_82, matrix_linear_prop_of_sum_lem_82]
  linarith

end Arithmetic2.CoreArithmeticNs50
