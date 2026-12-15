module
public import Proofs.PolynomialRings.PolynomialRingsNs1904PolynomialRingsEq
public import Proofs.MatrixLinear.PolynomialRingsNs1904MatrixLinearEq
public import Proofs.PolynomialRings.PolynomialRingsNs1904PolynomialRingsEqPart2
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Arithmetic2.MatrixLinearNs88 Fintype
open scoped Nat

variable {g M : ℕ}
private theorem polynomial_rings_prop_of_inj_lem_48 {τ τ' K : Type} [CommRing K] {e : τ' → τ} (he : Function.Injective e) {y : τ → K}
    {x : K} {a b : ℕ} (hab : a ≤ b) (h : AlgOfSize a (fun i => y (e i)) x) : AlgOfSize b y x := by
  classical
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_55882⟩ := h
  have hinj : Function.Injective (Option.map e) := Option.map_injective he
  refine ⟨rename (Option.map e) H, ?_, ⟨?_, ?_⟩, ?_⟩
  · exact fun h0 => h_ne_zero_hyp_280 (rename_injective _ hinj (h0.trans (map_zero _).symm))
  · exact (totalDegree_rename_le _ H).trans (h_step_hyp_60686.1.trans hab)
  · rw [support_rename_of_injective hinj,
      Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hinj h]
    simp only [coeff_rename_mapDomain _ hinj]
    exact h_step_hyp_60686.2.trans (Nat.pow_le_pow_right two_pos hab)
  · rw [aeval_rename]
    have hy : ((fun o : Option τ => o.elim x y) ∘ Option.map e) = fun o => o.elim x fun i => y (e i) := by
      funext o
      cases o <;> rfl
    rw [hy]
    exact h_step_hyp_55882

private theorem polynomial_rings_prop_lem_1944 {τ : Type} (y : τ → CoreArithmeticStruct348 g) (hM : 0 < M) {b : ℕ} (hb : 8 * M ^ 2 ≤ b) :
    AlgOfSize b y (wittSubspaceDef_970 g M (.inl none)) := by
  classical
  set k := 8 * M ^ 2 with hk
  have core_arithmetic_exists_lem_758 : k ≠ 0 := by positivity
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : matrixLinearDef_1310 M ^ k = 1 := by
    have h := (Complex.isPrimitiveRoot_exp k core_arithmetic_exists_lem_758).pow_eq_one
    rw [matrixLinearDef_1310]
    push_cast [hk] at h ⊢
    exact h
  have coeff_ne_zero_of_val_lem : (Finsupp.single (none : Option τ) k) ≠ 0 := Finsupp.single_ne_zero.2 core_arithmetic_exists_lem_758
  have hsupp : (X none ^ k - 1 : MvPolynomial (Option τ) ℤ).support = {Finsupp.single none k, 0} := by
    ext m
    simp only [mem_support_iff, coeff_sub, coeff_X_pow, coeff_one, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : Finsupp.single none k = m
    · subst h1
      simp [coeff_ne_zero_of_val_lem, coeff_ne_zero_of_val_lem.symm]
    · by_cases h2 : (0 : Option τ →₀ ℕ) = m
      · subst h2
        simp [h1]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  refine ⟨X none ^ k - 1, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro h0
    have := congrArg (fun P : MvPolynomial (Option τ) ℤ => P.support) h0
    simp only [hsupp, support_zero] at this
    exact Finset.insert_ne_empty _ _ this
  · refine (totalDegree_sub _ _).trans ?_
    simp only [totalDegree_X_pow, totalDegree_one]
    omega
  · rw [hsupp, Finset.sum_pair coeff_ne_zero_of_val_lem]
    calc _ = 2 := by simp [coeff_X_pow, coeff_one, coeff_ne_zero_of_val_lem, coeff_ne_zero_of_val_lem.symm]
      _ ≤ 2 ^ b := Nat.le_self_pow (by omega) 2
  · simp only [map_sub, map_pow, aeval_X, map_one, Option.elim, wittSubspaceDef_970, Sum.elim_inl]
    rw [AlgHom.commutes, ← map_pow, witt_subspace_prop_of_mvpoly_poly_lem_138, map_one, sub_self]

theorem polynomial_rings_ne_zero_lem_230 (h : IsIdealMatrixExistsPred g M) :
    (∃ f : Frame g M, combinatoricsGraphDef_520 M f ≠ 0) ∧ ∃ E : Fin g → CoreArithmeticNs3768 g M, matrixDetDef_70 M E ≠ 0 := by
  obtain ⟨t, ht⟩ := abs_eq_lem_376 (g := g)
  obtain ⟨x₀, h_step_hyp_45024, h_step_hyp_42354⟩ := combinatorics_graph_eq_of_matrix_lem_146 (g := g) ht 1
  obtain ⟨σ, hσ, hστ⟩ := h.2 _ ht
  let ev : IsAbsMemPred30 g M →+* ℂ :=
    (Arithmetic2.PolynomialRingsNs260.MatrixLinearNs2920.value_2 x₀).toRingHom.comp (IsAbsMemPred30 g M).val.toRingHom
  have h_step_hyp_28460 : ev (IsProdIffPred4 M σ) ≠ 0 := by
    change Arithmetic2.PolynomialRingsNs260.MatrixLinearNs2920.value_2 x₀ (IsProdIffPred4 M σ).1 ≠ 0
    rw [IsProdIffPred4, SubmonoidClass.coe_finsetProd, map_prod]
    rw [prodMatrixDef_2] at hστ
    convert hστ using 1
    refine Finset.prod_congr rfl fun s _ => ?_
    change (matrixSumMatrixDef_10 M (σ s)).1 x₀ = _
    rw [combinatorics_graph_eq_lem_210, h_step_hyp_42354, h_step_hyp_45024, one_mul]
  have key : ∀ {ι : Type} (v : ι → IsAbsMemPred30 g M),
      IsProdIffPred4 M σ ∈ (Ideal.span (Set.range v)).radical → ∃ i, (v i : combinatoricsGraphDef_64 g) ≠ 0 := by
    intro ι v hx
    by_contra core_arithmetic_eq_lem_15176
    push Not at core_arithmetic_eq_lem_15176
    have hle : Ideal.span (Set.range v) ≤ RingHom.ker ev :=
      Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; simp [ev, core_arithmetic_eq_lem_15176 i])
    exact h_step_hyp_28460 ((RingHom.ker_isPrime ev).radical_le_iff.2 hle hx)
  exact ⟨key _ (h.1 σ hσ).1, key _ (h.1 σ hσ).2⟩

theorem polynomial_rings_eq_lem_3082 : IsWittSubspaceEqPred522 := by
  intro G G' hL g M s h_step_hyp_58940 hs hR
  obtain ⟨hg2, hM, -, -, -, -, -, hTR, -⟩ := h_step_hyp_58940
  have hG : CoreArithmeticNs3170 G := hL.1
  obtain ⟨⟨f, hf⟩, ⟨E, hE⟩⟩ := polynomial_rings_ne_zero_lem_230 hTR
  obtain ⟨c, hy⟩ := matrix_linear_eq_lem_10808 hM hf hE
  have hMs : M ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
  have hgs : g ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
  have h2s : 2 ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
  have h1 : 1 ≤ G^[1] s := hG.up (i := 0) (by simp only [Function.iterate_zero, id]; omega) (by norm_num)
  have hMg : M ^ g ≤ G^[1] s := hG.artin_galois_le_of_nat_deg_lem hMs hgs
  have hgg : g * g ≤ G^[1] s := hG.tensor_liouville_le_lem_8 hgs hgs
  have h_card_hyp_78 : Fintype.card (CoreArithmeticNs3768 g M) ≤ G^[2] s := by
    have : Fintype.card (CoreArithmeticNs3768 g M) = M ^ g * M ^ g := by simp [CoreArithmeticNs3768]
    rw [this]
    exact hG.tensor_liouville_le_lem_8 hMg hMg
  have h_card_hyp_122 : Fintype.card (matrixDef_580 g) ≤ g * g :=
    (Fintype.card_subtype_le _).trans (by simp)
  have hBI : Fintype.card (matrixDef_596 g) ≤ G^[2] s := by
    rw [Fintype.card_option]
    exact hG.log_le_lem_14 (h_card_hyp_122.trans hgg) h1
  have h_step_hyp_39358 : Fintype.card (Frame g M) ≤ G^[3] s := by
    rw [Fintype.card_fun]
    exact hG.artin_galois_le_of_nat_deg_lem h_card_hyp_78 hBI
  have h_mem_hyp_3442 : Fintype.card (Fin g → CoreArithmeticNs3768 g M) ≤ G^[3] s := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hG.artin_galois_le_of_nat_deg_lem h_card_hyp_78 (hG.up hgs (by norm_num))
  have h_card_hyp_36 : Fintype.card (CoreArithmeticNs3768 g M) ≤ G^[3] s := hG.up h_card_hyp_78 (by norm_num)
  have hτ : Fintype.card (matrixDef_596 g ⊕ Fin (g + 1)) ≤ G^[3] s := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact hG.log_le_lem_14 hBI (hG.log_le_lem_14 (hG.up hgs (by norm_num)) (hG.up h1 (by norm_num)))
  have hι : Fintype.card (Option (CoreArithmeticNs3768 g M ⊕ Frame g M ⊕ (Fin g → CoreArithmeticNs3768 g M)) ⊕
      CoreArithmeticNs3768 g M) ≤ G^[7] s := by
    simp only [Fintype.card_sum, Fintype.card_option]
    have h4 := hG.log_le_lem_14 h_step_hyp_39358 h_mem_hyp_3442
    have h5 := hG.log_le_lem_14 (hG.up h_card_hyp_36 (by norm_num)) h4
    have core_arithmetic_eq_lem_23628 := hG.log_le_lem_14 h5 (hG.up h1 (by norm_num))
    exact hG.log_le_lem_14 core_arithmetic_eq_lem_23628 (hG.up h_card_hyp_36 (by norm_num))
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : 8 * M ^ 2 ≤ G^[3] s :=
    hG.tensor_liouville_le_lem_8 ((by norm_num : 8 ≤ 1000).trans (hG.core_arithmetic_le_lem_2840 s)) (hG.up (hG.artin_galois_le_of_nat_deg_lem hMs h2s) (by norm_num))
  have hsG : s ≤ G' s := hL.le (i := 0) (by simp) (by norm_num)
  refine ⟨matrixDef_596 g ⊕ Fin (g + 1), inferInstance, _, hy, hL.le hτ (by norm_num), hL.le hι (by norm_num), ?_⟩
  rintro ((_ | o) | a)
  · exact polynomial_rings_prop_lem_1944 _ hM (hL.le witt_subspace_prop_of_mvpoly_poly_lem_138 (by norm_num))
  · exact polynomial_rings_prop_of_inj_lem_48 Sum.inl_injective hsG (polynomial_rings_eq_lem_5164 hR f o)
  · exact polynomial_rings_prop_of_inj_lem_48 Function.injective_id hsG (polynomial_rings_eq_lem_1506 hR f c a)

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
