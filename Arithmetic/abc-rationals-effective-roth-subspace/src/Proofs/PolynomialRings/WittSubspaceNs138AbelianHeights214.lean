import Proofs.AbelianHeights.CoreArithmeticNs1128PointMatrixLinearEqPart2
import Proofs.CombinatoricsGraph.PolynomialRingsNs54MvpolyPolySupp

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open Arithmetic2 Arithmetic2.V MvPolynomial NumberField _root_.AbcStatement Arithmetic2.V.EffectiveForm
  PolynomialRingsNs1930.CoreArithmeticNs1128 PolynomialRingsNs1930.CoreArithmeticNs1128.AbelianHeightsPointNs
open Fintype (card)

theorem abelian_heights_prop_lem_214 (generic : CoreArithmeticNs1128.IsMvpolyPolyExistsPred240) (relation : CoreArithmeticNs1128.IsMvpolyPolySumNeZeroPred4)
    (model : CoreArithmeticNs1128.IsPolynomialRingsEqPred378) :
    IsPolynomialRingsEqPred744 := by
  intro hlift h_supp_mem_hyp_54 hcover a G G' core_arithmetic_exists_lem_630 hquot h_step_hyp_29918 hgen hinv g s F γ ι Ψ _ _ _ _ _ c e ρ num den x
      hs hι h_step_hyp_44942 hρ
    het hx0 hnd
  obtain ⟨h_le_hyp_5482, h_eq_hyp_32⟩ := core_arithmetic_exists_lem_630
  obtain ⟨K, _, _, x', z, hloc, hF, hx, h_step_hyp_53846, hind⟩ := generic hlift F γ ι s c e ρ x het
  have h_eq_hyp_7332 := CoreArithmeticNs1128.AbelianHeightsPointNs.abelian_heights_eq_of_mvpoly_poly_lem_18 _ c ρ x' h_step_hyp_53846
  obtain ⟨γ', _, c', j, θ, W, B, A, h_le_hyp_810, hθ, hW, hB, hA, h_step_hyp_18768, h_prod_mem_hyp_4⟩ :=
    hgen g s F K γ ι c e ρ x' hι (by omega) hρ h_eq_hyp_7332 hind
  dsimp only at h_prod_mem_hyp_4
  obtain ⟨h_step_hyp_4764, artin_galois_exists_of_submodule_matrix_lem, h_step_hyp_16014, hBA⟩ := h_prod_mem_hyp_4
  have hxA : ∀ l, x' l ∈ z.A := fun l => (hx l).1
  have hvx : z.val ∘ x' = x := funext fun l => (hx l).2
  have h_step_hyp_57218 : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  have hspec : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, mvpolyPolyDef_56 (algebraMap F K ∘ c) x' P ∈ z.A ∧
      z.val (mvpolyPolyDef_56 (algebraMap F K ∘ c) x' P) = mvpolyPolyDef_56 c x P := by
    intro P
    have h := CoreArithmeticNs1128.AbelianHeightsPointNs.abelian_heights_mem_of_mvpoly_poly_lem_14 z hF c x' hxA P
    rwa [hvx] at h
  have h_eq_hyp_9790 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ,
      mvpolyPolyDef_56 (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) =
          mvpolyPolyDef_56 (algebraMap F K ∘ c) x' P := by
    intro P
    rw [CoreArithmeticNs1128.AbelianHeightsPointNs.abelian_heights_eq_of_mvpoly_poly_lem_44, Function.comp_assoc, h_le_hyp_810.1]
  have coeff_ne_zero_of_val_lem : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, mvpolyPolyDef_56 c x P ≠ 0 →
      mvpolyPolyDef_56 (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) ≠ 0 := by
    intro P hP h0
    rw [h_eq_hyp_9790] at h0
    apply hP
    rw [← (hspec P).2, h0, CoreArithmeticNs1128.AbelianHeightsPointNs.artin_galois_eq_zero_lem_6]
  have h_log_height_le_hyp_4 : ∀ l, x' l ≠ 0 :=
      fun l h0 => hx0 l (by rw [← (hx l).2, h0, CoreArithmeticNs1128.AbelianHeightsPointNs.artin_galois_eq_zero_lem_6])
  set g₁ := G g + a + g with hg₁
  have h_le_hyp_724 := CoreArithmeticNs1128.AbelianHeightsPointNs.abelian_heights_le_lem_8 h_le_hyp_5482 g
  have h_le_hyp_8934 : g₁ ≤ G^[2] g := by
    have h := CoreArithmeticNs1128.AbelianHeightsPointNs.abelian_heights_le_lem_360 h_le_hyp_5482 (G g)
    have h2 : 2 ≤ a + G g + 2 := by omega
    have h3 : 2 * (a + G g + 2) ≤ (a + G g + 2) ^ 3 := by
      rw [pow_succ, pow_two]
      exact Nat.mul_le_mul_right _ (le_trans h2 (Nat.le_mul_of_pos_right _ (by omega)))
    rw [show G^[2] g = G (G g) from rfl]
    omega
  have hcard : card γ' + card ι + card Ψ ≤ g₁ := by
    have := h_le_hyp_810.2.1
    omega
  obtain ⟨Φ, _, 𝓜, polynomial_rings_eq_of_inj_prod_lem, co, sym, h_step_hyp_52616, -, matrix_linear_exists_lem_288, h_step_hyp_31436, huniv⟩ :=
      model h_supp_mem_hyp_54 hcover a G h_le_hyp_5482 hinv g₁ s F K γ' ι Ψ
    c' e x' θ W B A (fun f => rename (Sum.map j id) (num f))
        (fun f => rename (Sum.map j id) (den f)) hs hcard
    (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190
        (by omega) hθ) (CoreArithmeticNs1128.AbelianHeightsPointNs.witt_subspace_prop_of_mvpoly_poly_lem_18 (by omega) hW)
            (CoreArithmeticNs1128.AbelianHeightsPointNs.witt_subspace_prop_of_mvpoly_poly_lem_18 (by omega) hB)
    (fun l => CoreArithmeticNs1128.AbelianHeightsPointNs.witt_subspace_prop_of_mvpoly_poly_lem_18 (by omega) (hA l)) h_step_hyp_18768 hind h_log_height_le_hyp_4
    (fun f => ⟨MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega)
        (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hnd f).1 _),
      MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190
          (by omega) (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hnd f).2.1 _),
              coeff_ne_zero_of_val_lem _ (hnd f).2.2.1,
          coeff_ne_zero_of_val_lem _ (hnd f).2.2.2⟩)
    h_step_hyp_4764 artin_galois_exists_of_submodule_matrix_lem h_step_hyp_16014 hBA
  set N := G^[4] g₁ with hN
  have h_le_hyp_9180 : N ≤ G^[6] g := by
    rw [hN, show G^[6] g = G^[4] (G^[2] g) from (Function.iterate_add_apply G 4 2 g)]
    exact CoreArithmeticNs1128.AbelianHeightsPointNs.combinatorics_graph_le_lem_1586 h_le_hyp_5482 le_rfl h_le_hyp_8934
  have core_arithmetic_le_of_exp_norm_lem : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi =>
      (CoreArithmeticNs1128.AbelianHeightsPointNs.combinatorics_graph_le_lem_1586 h_le_hyp_5482 hi le_rfl).trans (h_eq_hyp_32 g)
  have h_log_le_hyp_542 : G g ≤ N := by
    have h := CoreArithmeticNs1128.AbelianHeightsPointNs.combinatorics_graph_le_lem_1586 h_le_hyp_5482 (i := 1) (j := 4)
        (by norm_num) (show g ≤ g₁ by omega)
    rw [Function.iterate_one] at h
    exact h
  have val_fld_4214 : G (G^[6] g) ≤ G' g := by
    rw [← Function.iterate_succ_apply' G 6 g]
    exact core_arithmetic_le_of_exp_norm_lem 7 (by omega)
  have hS : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg
      fun k _ => CoreArithmeticNs1128.AbelianHeightsPointNs.log_height_le_lem_74 (c k)
  have hC : ∑ k, ht (c' k) ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) := by
    calc ∑ k, ht (c' k) ≤ ∑ _k : γ', (G g : ℝ) * (1 + ∑ k, ht (c k)) :=
          Finset.sum_le_sum fun k _ => h_le_hyp_810.2.2 k
      _ = card γ' * ((G g : ℝ) * (1 + ∑ k, ht (c k))) := by simp [Finset.card_univ]
      _ ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_810.2.1) (by positivity)
  by_cases h_discr_eq_hyp_4 : mvpolyPolyDef_56 c' (x ∘ e) 𝓜.dl = 0
  · left
    have hsub : MatrixLinearNs1236.PolynomialRingsNs14.subst c' 𝓜.dl ≠ 0 := by
      intro h0
      apply matrix_linear_exists_lem_288.1.ne_zero
      rw [← CoreArithmeticNs1128.AbelianHeightsPointNs.polynomial_rings_eq_of_mvpoly_poly_lem_232, h0, map_zero]
    have h_mem_hyp_1406 : aeval (x ∘ e) (MatrixLinearNs1236.PolynomialRingsNs14.subst c' 𝓜.dl) = 0 := by
      rw [CoreArithmeticNs1128.AbelianHeightsPointNs.abelian_heights_eq_of_mvpoly_poly_lem_72]
      exact h_discr_eq_hyp_4
    have hrel := relation N s F γ' c' 𝓜.dl (x ∘ e) h_step_hyp_52616.2.2.2.1 hsub h_mem_hyp_1406
    have hM : (N + 1) * (1 + G g * G g) ≤ G' g :=
      (CoreArithmeticNs1128.AbelianHeightsPointNs.abelian_heights_le_lem_634 h_le_hyp_5482 (by omega) (h_log_le_hyp_542.trans h_le_hyp_9180)).trans val_fld_4214
    refine CoreArithmeticNs1128.AbelianHeightsPointNs.abelian_heights_prop_lem_492 hrel (h_le_hyp_9180.trans (core_arithmetic_le_of_exp_norm_lem 6 (by omega))) ?_
    have := CoreArithmeticNs1128.AbelianHeightsPointNs.abelian_heights_le_lem_952 (Y := 0) hS le_rfl hC hM
    simpa using this
  have h_le_hyp_2648 : G g ≤ G' g := by
    have h := core_arithmetic_le_of_exp_norm_lem 1 (by omega)
    rwa [Function.iterate_one] at h
  by_cases h_exists_hyp_62 : ∃ h : MvPolynomial (γ ⊕ ι) ℤ, Bounded2 g h ∧ mvpolyPolyDef_56 c x h = 0 ∧
      mvpolyPolyDef_56 (algebraMap F K ∘ c) x' h ≠ 0
  · left
    obtain ⟨h, hh, infPlaceFinPlaceDiscrDef, hh'⟩ := h_exists_hyp_62
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    obtain ⟨P, hP, hP0, h_step_hyp_39192⟩ := h_step_hyp_29918 g F K γ ι c (Finset.univ.map e) ρ h x'
        (by omega) hρ hh h_eq_hyp_7332
    rw [CoreArithmeticNs1128.AbelianHeightsPointNs.polynomial_rings_eq_of_mvpoly_poly_lem_232 c x' h] at h_step_hyp_39192
    have hrel := CoreArithmeticNs1128.AbelianHeightsPointNs.abelian_heights_prop_of_mvpoly_poly_lem_68 relation z hF e c P hP hP0 x' x hx
        (hspec h).1 hh'
      (by rw [(hspec h).2, infPlaceFinPlaceDiscrDef]) h_step_hyp_39192
    have h2 : G g + 1 ≤ G' g := le_trans
        (show G g + 1 ≤ G (G g) by have := CoreArithmeticNs1128.AbelianHeightsPointNs.abelian_heights_le_lem_8 h_le_hyp_5482 (G g); omega)
      (core_arithmetic_le_of_exp_norm_lem 2 (by omega))
    refine CoreArithmeticNs1128.AbelianHeightsPointNs.abelian_heights_prop_lem_492 hrel h_le_hyp_2648 (mul_le_mul_of_nonneg_right
        (by exact_mod_cast h2)
        (by positivity))
  · right
    push Not at h_exists_hyp_62
    obtain ⟨h_submodule_mem_hyp_80, h_step_hyp_46538⟩ := CoreArithmeticNs1128.AbelianHeightsPointNs.abelian_heights_mem_of_mvpoly_poly_lem_14 z hF c' (x' ∘ e)
        (fun i => hxA _) 𝓜.dl
    rw [h_step_hyp_57218] at h_step_hyp_46538
    obtain ⟨h_step_hyp_16134, h_step_hyp_12032⟩ := CoreArithmeticNs1128.AbelianHeightsPointNs.abelian_heights_mem_of_mvpoly_poly_lem_14 z hF c' x' hxA θ
    rw [hvx] at h_step_hyp_12032
    have h_step_hyp_11082 : ∀ f, polynomial_rings_eq_of_inj_prod_lem f ∈ z.A ∧
        mvpolyPolyDef_56 c' (x ∘ e) 𝓜.dl * z.val (polynomial_rings_eq_of_inj_prod_lem f) = mvpolyPolyDef_1012 c' (x ∘ e)
            (mvpolyPolyDef_56 c' x θ) (𝓜.el f) := by
      intro f
      obtain ⟨h_mem_hyp_2436, h_step_hyp_38680⟩ := CoreArithmeticNs1128.AbelianHeightsPointNs.abelian_heights_mem_of_mvpoly_poly_lem_12 z hF c' (x' ∘ e)
          (fun i => hxA _) h_step_hyp_16134 (𝓜.el f)
      rw [h_step_hyp_57218, h_step_hyp_12032] at h_step_hyp_38680
      have hinv : (mvpolyPolyDef_56 (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ ∈ z.A :=
        hloc _ h_submodule_mem_hyp_80 (by rw [h_step_hyp_46538]; exact h_discr_eq_hyp_4)
      have hmem : polynomial_rings_eq_of_inj_prod_lem f ∈ z.A := by
        have h := matrix_linear_exists_lem_288.2.2 f
        have hq : polynomial_rings_eq_of_inj_prod_lem f = (mvpolyPolyDef_56 (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ *
            mvpolyPolyDef_1012 (algebraMap F K ∘ c') (x' ∘ e) (mvpolyPolyDef_56 (algebraMap F K ∘ c')
                x' θ)
                (𝓜.el f) := by
          rw [← h, inv_mul_cancel_left₀ matrix_linear_exists_lem_288.1.ne_zero]
        rw [hq]
        exact z.A.mul_mem hinv h_mem_hyp_2436
      refine ⟨hmem, ?_⟩
      rw [← h_step_hyp_46538, ← CoreArithmeticNs1128.AbelianHeightsPointNs.artin_galois_mem_lem_24 z h_submodule_mem_hyp_80 hmem, matrix_linear_exists_lem_288.2.2 f, h_step_hyp_38680]
    have hWx : mvpolyPolyDef_1012 c' (x ∘ e) (mvpolyPolyDef_56 c' x θ) 𝓜.W = 0 := by
      obtain ⟨-, h_step_hyp_33888⟩ := CoreArithmeticNs1128.AbelianHeightsPointNs.abelian_heights_mem_of_mvpoly_poly_lem_12 z hF c' (x' ∘ e)
          (fun i => hxA _) h_step_hyp_16134 𝓜.W
      rw [h_step_hyp_57218, h_step_hyp_12032, matrix_linear_exists_lem_288.2.1, CoreArithmeticNs1128.AbelianHeightsPointNs.artin_galois_eq_zero_lem_6] at h_step_hyp_33888
      exact h_step_hyp_33888.symm
    refine ⟨γ', Φ, inferInstance, inferInstance, 𝓜, c', j, mvpolyPolyDef_56 c' x θ,
        fun f => z.val (polynomial_rings_eq_of_inj_prod_lem f),
      co, sym, ⟨h_le_hyp_810.1, h_le_hyp_810.2.1.trans h_le_hyp_2648, fun k => (h_le_hyp_810.2.2 k).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_2648) (by positivity))⟩,
      CoreArithmeticNs1128.AbelianHeightsPointNs.artin_galois_prop_of_mvpoly_poly_lem_312 (h_le_hyp_9180.trans (core_arithmetic_le_of_exp_norm_lem 6 (by omega))) h_step_hyp_52616,
          ⟨isUnit_iff_ne_zero.mpr h_discr_eq_hyp_4, hWx, fun f => (h_step_hyp_11082 f).2⟩,
      ?_, ?_, ?_⟩
    · funext l
      simp only [Function.comp_apply]
      rw [show polynomial_rings_eq_of_inj_prod_lem (co l) = x' l from congrFun h_step_hyp_31436 l, (hx l).2]
    · intro f
      have hq := CoreArithmeticNs1128.AbelianHeightsPointNs.abelian_heights_prop_of_mvpoly_poly_lem_30 c' x e θ (𝓜.el f) 𝓜.dl
          (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 h_log_le_hyp_542 hθ)
          (h_step_hyp_52616.2.2.2.2.2.1 f)
        h_step_hyp_52616.2.2.2.1 h_discr_eq_hyp_4 (h_step_hyp_11082 f).2
      have h_eq_hyp_7622 := hquot ((N + 1) ^ 2) F (γ' ⊕ ι) (Sum.elim c' x) _ hq
      rw [Fintype.sum_sum_type] at h_eq_hyp_7622
      simp only [Sum.elim_inl, Sum.elim_inr] at h_eq_hyp_7622
      have hsq : (N + 1) ^ 2 ≤ G N := by
        refine le_trans ?_ (CoreArithmeticNs1128.AbelianHeightsPointNs.abelian_heights_le_lem_360 h_le_hyp_5482 N)
        calc (N + 1) ^ 2 ≤ (a + N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ (a + N + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have hY : G ((N + 1) ^ 2) ≤ G^[8] g := by
        have h := CoreArithmeticNs1128.AbelianHeightsPointNs.combinatorics_graph_le_lem_1586 h_le_hyp_5482 (i := 2) (j := 2) le_rfl h_le_hyp_9180
        rw [← Function.iterate_add_apply] at h
        exact le_trans (h_le_hyp_5482.1 hsq) h
      have val_fld_650 : G g ≤ G^[8] g := by
        have h := CoreArithmeticNs1128.AbelianHeightsPointNs.combinatorics_graph_le_lem_1586 h_le_hyp_5482 (i := 1) (j := 8)
            (by norm_num) (le_refl g)
        rwa [Function.iterate_one] at h
      have val_fld_5206 : G (G^[8] g) ≤ G' g := by
        rw [← Function.iterate_succ_apply' G 8 g]
        exact h_eq_hyp_32 g
      have hM : G ((N + 1) ^ 2) * (1 + G g * G g) ≤ G' g :=
        (CoreArithmeticNs1128.AbelianHeightsPointNs.abelian_heights_le_lem_634 h_le_hyp_5482 (by omega) val_fld_650).trans val_fld_5206
      have hX : 0 ≤ ∑ l, ht (x l) := Finset.sum_nonneg
          fun l _ => CoreArithmeticNs1128.AbelianHeightsPointNs.log_height_le_lem_74 _
      rw [← add_assoc] at h_eq_hyp_7622
      exact h_eq_hyp_7622.trans (CoreArithmeticNs1128.AbelianHeightsPointNs.abelian_heights_le_lem_952 hS hX hC hM)
    · intro S _ c'' T Θ v' h_exists_hyp_278 h_step_hyp_36812
      obtain ⟨h1, h2, h3⟩ := huniv S c'' T Θ v' h_exists_hyp_278 h_step_hyp_36812
      refine ⟨h1, fun f => ?_, fun h hh infPlaceFinPlaceDiscrDef => ?_⟩
      · simpa only [CoreArithmeticNs1128.AbelianHeightsPointNs.abelian_heights_eq_of_mvpoly_poly_lem_44] using h2 f
      · have h4 := h3 (rename (Sum.map j id) h) (by rw [h_eq_hyp_9790]; exact h_exists_hyp_62 h hh infPlaceFinPlaceDiscrDef)
        rwa [CoreArithmeticNs1128.AbelianHeightsPointNs.abelian_heights_eq_of_mvpoly_poly_lem_44] at h4

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
