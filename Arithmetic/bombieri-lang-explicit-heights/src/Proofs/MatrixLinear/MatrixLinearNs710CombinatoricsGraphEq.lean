module
public import Proofs.WittSubspace.TensorLiouvilleTellNsFinrankCoeffStruct
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.SchemesCurves.SchemesCurvesNs486SchemesCurvesEq
public import Proofs.AbelianHeights.CoreArithmeticNs3310PointCombinatoricsGraphLe
public import Proofs.PolynomialRings.PolynomialRingsNs10ArtinGalois3028
public import Proofs.MatrixLinear.PolynomialRingsNs10LinIndepSubmodulePart2
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart4

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs.MatrixLinearNs710
open AbcStatement NumberField MvPolynomial Module Arithmetic2.V.EffectiveForm
open Fintype (card)

theorem combinatorics_graph_eq_of_mvpoly_poly_lem_88 {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (y : τ → K)
    (H : MvPolynomial τ ℤ) : aeval (fun i => f (y i)) H = f (aeval y H) := by
  rw [map_aeval, RingHom.ext_int (f.comp (algebraMap ℤ K)) (algebraMap ℤ L)]
  rfl

theorem artin_galois_eq_lem_8608 {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) {y : τ → K} {x : K} {g : ℕ}
    (h : AlgOfSize g y x) : AlgOfSize g (fun i => f (y i)) (f x) := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have : (fun o : Option τ => o.elim (f x) fun i => f (y i)) = fun o => f (o.elim x y) := by
    funext o
    cases o <;> rfl
  rw [this, combinatorics_graph_eq_of_mvpoly_poly_lem_88, he, map_zero]

theorem combinatorics_graph_prop_of_inj_lem_4 {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (hf : Function.Injective f)
    {y : τ → K} {x : K} {g : ℕ} (h : AlgOfSize g (fun i => f (y i)) (f x)) : AlgOfSize g y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, hf ?_⟩
  have : (fun o : Option τ => o.elim (f x) fun i => f (y i)) = fun o => f (o.elim x y) := by
    funext o
    cases o <;> rfl
  rw [this, combinatorics_graph_eq_of_mvpoly_poly_lem_88] at he
  rw [he, map_zero]

theorem matrix_linear_prop_of_inj_lem_38 {ρ τ K : Type} [CommRing K] {y' : ρ → K} {y : τ → K} (e : ρ → τ)
    (he : Function.Injective e) (hy : ∀ j, y (e j) = y' j) {x : K} {g : ℕ} (h : AlgOfSize g y' x) :
    AlgOfSize g y x := by
  obtain ⟨H, hH, hb, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h
  refine ⟨rename (Option.map e) H, ?_, ?_, ?_⟩
  · exact fun h0 => hH (rename_injective _ (Option.map_injective he) (h0.trans (map_zero _).symm))
  · exact Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.AbelianHeightsPointNs4.polynomial_rings_prop_of_mvpoly_poly_lem_1020 (Option.map_injective he) hb
  · have hc : ((fun o : Option τ => o.elim x y) ∘ Option.map e) = fun o => o.elim x y' := by
      funext o
      cases o
      · rfl
      · exact hy _
    rw [aeval_rename, hc]
    exact matrix_linear_eq_of_mvpoly_poly_lem_12

theorem mvpoly_poly_ne_lem_8 {τ K : Type} [CommRing K] (y : τ → K) (i : τ) : AlgOfSize 2 y (y i) := by
  refine ⟨X none + -X (some i), fun h => ?_, CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1126 (CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 _)
    (CombinatoricsGraphNs518.mvpoly_poly_tot_deg_eq_lem_20 (CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 _)), by simp⟩
  have := congrArg (MvPolynomial.eval fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) h
  simp at this

theorem polynomial_rings_prop_lem_778 {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize 2 y 1 := by
  refine ⟨X none + C (-1), fun h => ?_, CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1126 (CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 _)
    (CombinatoricsGraphNs518.mvpoly_poly_tot_deg_le_lem_60 (by norm_num)), by simp⟩
  have := congrArg (MvPolynomial.eval fun _ : Option τ => (0 : ℤ)) h
  simp at this

theorem matrix_linear_ne_zero_lem_130 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {d : ι → Derivation ℚ K K} {u : ι → K} (h : abelianHeightsDef_608 d u ≠ 0) (i : ι) : u i ≠ 0 := by
  intro h0
  apply h
  unfold abelianHeightsDef_608
  exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0]

theorem sum_eq_lem_2004 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (h_mem_hyp_2498 : PolynomialRingsNs10.CoreArithmeticNs1630 G) (hR : PolynomialRingsNs10.WittSubspaceNs60 G) (E : ArtinGaloisNs758)
    (g : ℕ) {μ ι : Type} [Fintype ι] (A : μ → ι → E.K) (b : μ → E.K) (hι : card ι ≤ g)
    (hA : ∀ m j, AlgOfSize g E.y (A m j)) (hb : ∀ m, AlgOfSize g E.y (b m))
    (h_exists_hyp_20 : ∃ c : ι → E.K, ∀ m, ∑ j, A m j * c j = b m) :
    ∃ c : ι → E.K, (∀ j, AlgOfSize (G (G (G g))) E.y (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m := by
  classical
  obtain ⟨c', hc'⟩ := h_exists_hyp_20
  obtain ⟨r, f, e, diff_det_eq_of_matrix_lem_6, h_mem_hyp_2074⟩ := PolynomialRingsNs10.MatrixLinearNs724.matrix_det_ne_zero_lem_44 A
  set M : Matrix (Fin r) (Fin r) E.K := Matrix.of fun k k' => A (f k) (e k')
  have he : Function.Injective e := by
    intro k k' h_le_hyp_916
    by_contra coeff_ne_zero_of_val_lem
    exact diff_det_eq_of_matrix_lem_6 (Matrix.det_zero_of_column_eq coeff_ne_zero_of_val_lem fun i => by simp [M, h_le_hyp_916])
  let c0 : Fin r → E.K := M.det⁻¹ • M.cramer (b ∘ f)
  let c : ι → E.K := Function.extend e c0 0
  have hsum : ∀ v : ι → E.K, ∑ j, v j * c j = ∑ k, v (e k) * c0 k := by
    intro v
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨e, he⟩)), Finset.sum_map]
    · simp [c, he.extend_apply]
    · intro j _ hj
      have hj' : ¬∃ k, e k = j := by
        rintro ⟨k, rfl⟩
        exact hj (by simp)
      simp [c, Function.extend_apply' _ _ _ hj']
  have artin_galois_le_lem_3434 : ∀ k, ∑ j, A (f k) j * c j = b (f k) := by
    intro k
    have hmul : M.mulVec c0 = b ∘ f := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ diff_det_eq_of_matrix_lem_6]
    have hk := congrFun hmul k
    rw [hsum]
    simpa [M, Matrix.mulVec, dotProduct] using hk
  refine ⟨c, fun j => ?_, fun m => ?_⟩
  · by_cases hj : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := hj
      have hcard : Fintype.card (Fin r) ≤ g := (Fintype.card_le_of_injective e he).trans hι
      have h_mem_hyp_3456 : ∀ k₁ k₂, AlgOfSize g E.y (M k₁ k₂) := fun k₁ k₂ => hA (f k₁) (e k₂)
      have hentry : ∀ k₁ k₂, AlgOfSize g E.y (M.updateCol k (b ∘ f) k₁ k₂) := by
        intro k₁ k₂
        rw [Matrix.updateCol_apply]
        split_ifs
        · exact hb (f k₁)
        · exact h_mem_hyp_3456 k₁ k₂
      have zmodDef_48 : c (e k) = M.det⁻¹ * (M.updateCol k (b ∘ f)).det := by
        simp [c, he.extend_apply, c0, Matrix.cramer_apply]
      rw [zmodDef_48]
      have hd := (hR E g (Fin r)).2 M hcard h_mem_hyp_3456
      have hn := (hR E g (Fin r)).2 _ hcard hentry
      have hinv := (h_mem_hyp_2498 E (G g) _ _ hd hd).2.2.2.1
      have hn' := PolynomialRingsNs10.MatrixLinearNs724.artin_galois_prop_lem_3028 (PolynomialRingsNs10.MatrixLinearNs724.abelian_heights_le_lem_8 hG (G g)) hn
      exact (h_mem_hyp_2498 E (G (G g)) _ _ hinv hn').2.1
    · have hc : c j = 0 := by
        simp [c, Function.extend_apply' _ _ _ hj]
      rw [hc]
      exact PolynomialRingsNs10.MatrixLinearNs724.matrix_linear_le_lem_1434 _ (by have := hG.witt_subspace_le_lem_236 (G (G g)); omega)
  · obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun E.K).mp (h_mem_hyp_2074 m)
    have matrixLinearDef_1242 : ∀ v : ι → E.K, ∑ j, A m j * v j = ∑ k, l k * ∑ j, A (f k) j * v j := by
      intro v
      rw [← hl]
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [matrixLinearDef_1242, ← hc', matrixLinearDef_1242]
    simp only [artin_galois_le_lem_3434, hc']

theorem matrix_linear_prop_lem_652 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hD : PolynomialRingsNs10.WittSubspaceStruct6 G) {K τ ρ : Type} [Field K] [CharZero K]
    [Fintype τ] [Fintype ρ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {y' : ρ → K}
    (hy' : AlgebraicIndependent ℚ y') {g : ℕ} (hcard : card τ + card ρ + 1 ≤ g)
    (hsize : ∀ j, AlgOfSize g y (y' j)) {f : K} (hf : AlgOfSize (G g) y' f) : AlgOfSize (G (G g)) y f := by
  classical
  set t : Set K := Set.range y' ∪ Set.range y with ht
  have h_mem_hyp_1984 : ∀ v ∈ t, AlgOfSize g y v := by
    rintro v (⟨j, rfl⟩ | ⟨i, rfl⟩)
    · exact hsize j
    · exact PolynomialRingsNs10.ArtinGaloisNs748.artin_galois_prop_lem_3028 (by have := Fintype.card_pos_iff.mpr ⟨i⟩; omega) (mvpoly_poly_ne_lem_8 y i)
  obtain ⟨u, artin_galois_eq_lem_9628, hu⟩ := exists_maximal_algebraicIndependent (R := ℚ) (Set.range y') t Set.subset_union_left
    hy'.to_subtype_range
  have hut : u ⊆ t := hu.prop.2
  have hind : AlgebraicIndependent ℚ ((↑) : u → K) := hu.prop.1
  have hfin : u.Finite := ((Set.finite_range y').union (Set.finite_range y)).subset hut
  let _ : Fintype u := hfin.fintype
  have halg : ∀ v ∈ t, IsAlgebraic (Algebra.adjoin ℚ (Set.range ((↑) : u → K))) v := by
    intro v core_arithmetic_eq_lem_15176
    rw [Subtype.range_coe]
    by_contra h
    have hvu : v ∉ u := fun hvu => h (isAlgebraic_algebraMap
      (⟨v, Algebra.subset_adjoin hvu⟩ : Algebra.adjoin ℚ u))
    have h_mem_hyp_2722 : AlgebraicIndepOn ℚ id (insert v u) := AlgebraicIndepOn.insert hu.prop.1 (by rw [Set.image_id]; exact h)
    exact hvu (hu.2 ⟨h_mem_hyp_2722, Set.insert_subset core_arithmetic_eq_lem_15176 hut⟩ (Set.subset_insert v u) (Set.mem_insert v u))
  have hcu : card u ≤ card τ := PolynomialRingsNs10.ArtinGaloisNs748.card_le_lem_794 hy hind fun v =>
    PolynomialRingsNs10.ArtinGaloisNs748.artin_galois_prop_lem_1890 hy (h_mem_hyp_1984 v (hut v.2))
  let IsCoreArithmeticExistsPred460 : ArtinGaloisNs758 := { K := K, τ := τ, y := y, indep := hy }
  let core_arithmetic_eq_lem_20154 : ArtinGaloisNs758 := { K := K, τ := u, y := ((↑) : u → K), indep := hind }
  have h_step_hyp_306 : ∀ i, AlgOfSize (G g) ((↑) : u → K) (y i) := by
    intro i
    refine hD IsCoreArithmeticExistsPred460 g (Option u) (fun o => o.elim (y i) (↑)) ⟨show card τ ≤ g by omega,
      by rw [Fintype.card_option]; omega, ?_⟩ fun hi => ?_
    · rintro (_ | v)
      · exact h_mem_hyp_1984 _ (Set.mem_union_right _ ⟨i, rfl⟩)
      · exact h_mem_hyp_1984 _ (hut v.2)
    · exact (hind.option_iff_transcendental (y i)).mp hi (halg _ (Set.mem_union_right _ ⟨i, rfl⟩))
  have hfu : AlgOfSize (G g) ((↑) : u → K) f :=
    matrix_linear_prop_of_inj_lem_38 (y' := y') (y := ((↑) : u → K)) (fun j => ⟨y' j, artin_galois_eq_lem_9628 ⟨j, rfl⟩⟩)
          (fun j j' h => hy'.injective (congrArg Subtype.val h))
      (fun _ => rfl) hf
  have h_le_hyp_13138 : g ≤ G g := by have := hG.witt_subspace_le_lem_236 g; omega
  refine hD core_arithmetic_eq_lem_20154 (G g) (Option τ) (fun o => o.elim f y) ⟨show card u ≤ G g by omega,
    by rw [Fintype.card_option]; omega, ?_⟩ fun hi => ?_
  · rintro (_ | i)
    · exact hfu
    · exact h_step_hyp_306 i
  · have hle := PolynomialRingsNs10.ArtinGaloisNs748.card_le_lem_794 hind hi fun o => by
      cases o with
      | none => exact PolynomialRingsNs10.ArtinGaloisNs748.artin_galois_prop_lem_1890 hind hfu
      | some i => exact PolynomialRingsNs10.ArtinGaloisNs748.artin_galois_prop_lem_1890 hind (h_step_hyp_306 i)
    rw [Fintype.card_option] at hle
    change card τ + 1 ≤ card u at hle
    omega

end Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs.MatrixLinearNs710

namespace Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs
open AbcStatement NumberField Module MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs1664.TensorLiouvilleTellNs MatrixLinearNs710
open Arithmetic2.V.MatrixLinearNs1664.TensorLiouvilleTellNs.SchemesCurvesNs486 (deriv_sum_eq_of_mvpoly_poly_lem_106 lin_indep_eq_of_matrix_det_lem convex_measure_prop_lem_20 matrix_linear_prop_lem_1590
  schemesCurvesDef_730 schemes_curves_eq_lem_2748)
open Fintype (card)

theorem schemes_curves_eq_lem_874 : SchemesCurvesNs486 := by
  intro dual ext compare G G' hL h_eq_hyp_9320 hquot hcon X g K₁ _ _ _ 𝒯 K₀ μ _ _ _ ι x n deriv_sum_eq_of_coeff_lem B _ u hX val_fld_1804 hgen hcard
    hxs hus hjs
  classical
  obtain ⟨h_mem_hyp_2498, hR, h_step_hyp_33998, -, h_step_hyp_23118, -, -, h_step_hyp_12012, -, -, -, -⟩ := h_eq_hyp_9320
  have hG : CoreArithmeticNs3170 G := hL.1
  have h_val_hyp_138 : ∀ b, b ≤ G b := fun b => by have := hG.witt_subspace_le_lem_236 b; omega
  have h4 : ∀ b, 4 * b + 2 ≤ G b := fun b => by
    have h1 := hG.2 b
    have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have h_step_hyp_41426 : ∀ {v : ℕ} (i : ℕ), v ≤ G^[i] g → i ≤ 99 → v ≤ G' g := fun i core_arithmetic_eq_lem_15176 hi => hL.le core_arithmetic_eq_lem_15176 hi
  have hXs : Sized2 g X.toPolynomialRingsNs44 X.y X.c X.w := hX
  have h_card_eq_hyp_22 := hXs.card_le
  set IsPolynomialRingsExistsPred146 : Fin X.m ⊕ Fin X.s → K₁ := algebraMap X.K K₁ ∘ X.y with h_mem_hyp_2608
  have h_step_hyp_22300 : AlgebraicIndependent ℚ IsPolynomialRingsExistsPred146 :=
    hXs.indep.map' (f := IsScalarTower.toAlgHom ℚ X.K K₁) (algebraMap X.K K₁).injective
  let IsArtinGaloisExistsPred496 : ArtinGaloisNs758 := { K := K₁, τ := Fin X.m ⊕ Fin X.s, y := IsPolynomialRingsExistsPred146, indep := h_step_hyp_22300 }
  have hcs : ∀ k, AlgOfSize g IsPolynomialRingsExistsPred146 (algebraMap X.K K₁ (X.c k)) := fun k =>
    artin_galois_eq_lem_8608 (algebraMap X.K K₁) (hXs.size.1 k)
  let M : IntermediateField ℚ K₁ := IntermediateField.adjoin ℚ
    (Set.range (fun k => algebraMap X.K K₁ (X.c k)) ∪ Set.range fun l => ι (x l))
  let abelianHeightsDef_244 : X.γ → M := fun k => ⟨algebraMap X.K K₁ (X.c k), IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨k, rfl⟩)⟩
  let h_step_hyp_28614 : μ → M := fun l => ⟨ι (x l), IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨l, rfl⟩)⟩
  have h_step_hyp_57602 : IntermediateField.adjoin ℚ (Set.range (Sum.elim abelianHeightsDef_244 h_step_hyp_28614)) = ⊤ := by
    have mvpoly_poly_coeff_eq_lem_106 : (IntermediateField.adjoin ℚ (Set.range (Sum.elim abelianHeightsDef_244 h_step_hyp_28614))).map M.val = M := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp, Sum.comp_elim, Set.Sum.elim_range]
      rfl
    rw [eq_top_iff]
    intro v _
    have core_arithmetic_eq_lem_15176 : (v : K₁) ∈ (IntermediateField.adjoin ℚ (Set.range (Sum.elim abelianHeightsDef_244 h_step_hyp_28614))).map M.val := by
      rw [mvpoly_poly_coeff_eq_lem_106]
      exact v.2
    obtain ⟨w, hw, hwv⟩ := (IntermediateField.mem_map _).mp core_arithmetic_eq_lem_15176
    rwa [show w = v from Subtype.ext hwv] at hw
  let h_step_hyp_22096 : IntermediateField ℚ M := IntermediateField.adjoin ℚ (Set.range abelianHeightsDef_244)
  have h_step_hyp_31838 : IntermediateField.adjoin h_step_hyp_22096 (Set.range h_step_hyp_28614) = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := ℚ), IntermediateField.adjoin_adjoin_left,
      ← Set.Sum.elim_range, h_step_hyp_57602]
  have : Algebra.IsAlgebraic (Algebra.adjoin h_step_hyp_22096 (Set.range h_step_hyp_28614)) M := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, h_step_hyp_31838, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨coeffSumDef_6, htS, h_le_hyp_6578⟩ := exists_isTranscendenceBasis_subset (R := h_step_hyp_22096) (Set.range h_step_hyp_28614)
  have : Finite coeffSumDef_6 := ((Set.finite_range h_step_hyp_28614).subset htS).to_subtype
  let n' := Nat.card coeffSumDef_6
  let coreArithmeticDef_1410 : Fin n' ≃ coeffSumDef_6 := (Finite.equivFin coeffSumDef_6).symm
  have hpre : ∀ k, ∃ l, h_step_hyp_28614 l = (coreArithmeticDef_1410 k : M) := fun k => htS (coreArithmeticDef_1410 k).2
  choose t abs_exists_of_submodule_lem_2 using hpre
  let YT : Fin n' → M := fun k => h_step_hyp_28614 (t k)
  have h_eq_hyp_4784 : IsTranscendenceBasis h_step_hyp_22096 YT := by
    have h := h_le_hyp_6578.comp_equiv coreArithmeticDef_1410
    convert h using 1
    funext k
    exact abs_exists_of_submodule_lem_2 k
  have h_le_hyp_262 : n' ≤ card μ := by
    have hinj : Function.Injective t := fun a b h => h_eq_hyp_4784.1.injective (by simp only [YT, h])
    simpa using Fintype.card_le_of_injective t hinj
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range (Sum.elim abelianHeightsDef_244 h_step_hyp_28614))) M := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, h_step_hyp_57602, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨artinGaloisDef_682, htY, h_eq_hyp_922⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range (Sum.elim abelianHeightsDef_244 h_step_hyp_28614))
  have h_finite_hyp_224 : artinGaloisDef_682.Finite := (Set.finite_range _).subset htY
  let _ : Fintype artinGaloisDef_682 := h_finite_hyp_224.fintype
  have h_card_hyp_50 : card artinGaloisDef_682 ≤ card X.γ + card μ := by
    have h_step_hyp_43808 : ∀ v : artinGaloisDef_682, ∃ q, Sum.elim abelianHeightsDef_244 h_step_hyp_28614 q = v := fun v => htY v.2
    choose σ hσ using h_step_hyp_43808
    have hinj : Function.Injective σ := fun a b h => Subtype.ext ((hσ a).symm.trans ((congrArg _ h).trans (hσ b)))
    simpa using Fintype.card_le_of_injective σ hinj
  have h_mem_hyp_1008 : ∀ v ∈ Set.range (Sum.elim abelianHeightsDef_244 h_step_hyp_28614), AlgOfSize g IsPolynomialRingsExistsPred146 (v : K₁) := by
    rintro _ ⟨(k | l), rfl⟩
    · exact hcs k
    · exact hxs l
  let h_step_hyp_7730 : artinGaloisDef_682 → K₁ := fun v => ((v : M) : K₁)
  have h_step_hyp_11256 : AlgebraicIndependent ℚ h_step_hyp_7730 := h_eq_hyp_922.1.map' (f := M.val) Subtype.val_injective
  have hA1 := h_val_hyp_138 g
  have hA2 := h_val_hyp_138 (G g)
  have hB1 := h4 g
  have val_fld_2436 := h4 (G g)
  have h_step_hyp_46252 : ∀ v : M, AlgOfSize (G g) IsPolynomialRingsExistsPred146 (v : K₁) → AlgOfSize (G (G g)) ((↑) : artinGaloisDef_682 → M) v := by
    intro v core_arithmetic_eq_lem_15176
    refine combinatorics_graph_prop_of_inj_lem_4 (algebraMap M K₁) (algebraMap M K₁).injective ?_
    refine h_step_hyp_33998 IsArtinGaloisExistsPred496 (G g) (Option artinGaloisDef_682) (fun o => o.elim (v : K₁) h_step_hyp_7730)
      ⟨show card (Fin X.m ⊕ Fin X.s) ≤ G g by omega, by rw [Fintype.card_option]; omega, ?_⟩ fun hi => ?_
    · rintro (_ | w)
      · exact core_arithmetic_eq_lem_15176
      · exact PolynomialRingsNs10.ArtinGaloisNs748.artin_galois_prop_lem_3028 hA1 (h_mem_hyp_1008 _ (htY w.2))
    · have h' : AlgebraicIndependent ℚ (fun o : Option artinGaloisDef_682 => o.elim v (↑)) :=
        AlgebraicIndependent.of_comp M.val (by convert hi using 1; funext o; cases o <;> rfl)
      have := h_eq_hyp_922.isAlgebraic
      exact (h_eq_hyp_922.1.option_iff_transcendental v).mp h' (Algebra.IsAlgebraic.isAlgebraic v)
  obtain ⟨PolynomialRingsNs2250, h_step_hyp_30728, h_step_hyp_55956⟩ := dual M h_step_hyp_22096 n' YT h_eq_hyp_4784
  let Y : PolynomialRingsNs44 :=
    { K := M, κ := h_step_hyp_22096, val_fld_5326 := IntermediateField.fg_adjoin_of_finite (Set.finite_range abelianHeightsDef_244)
      fg := ⟨Finset.univ.image h_step_hyp_28614, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact h_step_hyp_31838⟩
      s := n', T := YT, basis := h_eq_hyp_4784, D := PolynomialRingsNs2250, vertical := h_step_hyp_30728, dual := h_step_hyp_55956 }
  have h_step_hyp_25892 : Sized2 (G (G g)) Y ((↑) : artinGaloisDef_682 → M) abelianHeightsDef_244 h_step_hyp_28614 :=
    { indep := h_eq_hyp_922.1
      base := rfl
      top := h_step_hyp_57602
      card_le := by show card artinGaloisDef_682 + card X.γ + card μ + n' ≤ G (G g); omega
      size := ⟨fun k => h_step_hyp_46252 _ (PolynomialRingsNs10.ArtinGaloisNs748.artin_galois_prop_lem_3028 hA1 (hcs k)),
        fun l => h_step_hyp_46252 _ (PolynomialRingsNs10.ArtinGaloisNs748.artin_galois_prop_lem_3028 hA1 (hxs l)),
        fun k => h_step_hyp_46252 _ (PolynomialRingsNs10.ArtinGaloisNs748.artin_galois_prop_lem_3028 hA1 (hxs (t k)))⟩ }
  have h_step_hyp_62016 : ∀ p : K₀, ι p ∈ M := by
    have hle : IntermediateField.adjoin ℚ (Set.range x) ≤ M.comap ι.toRatAlgHom := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨l, rfl⟩
      exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨l, rfl⟩)
    intro p
    have hp : p ∈ IntermediateField.adjoin ℚ (Set.range x) := by
      rw [show IntermediateField.adjoin ℚ (Set.range x) = ⊤ from hgen]
      exact IntermediateField.mem_top
    exact hle hp
  obtain ⟨ι', hι'⟩ := convex_measure_prop_lem_20 (algebraMap M K₁) ι fun p => ⟨⟨ι p, h_step_hyp_62016 p⟩, rfl⟩
  have hfg : (⊤ : IntermediateField ℚ K₀).FG :=
    ⟨Finset.univ.image x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hgen⟩
  have hT : Y.T = ι' ∘ (x ∘ t) := funext fun k => Subtype.ext (hι' (x (t k))).symm
  have h_eq_hyp_7826 : ∀ a i, AlgOfSize (G (G g)) ((↑) : artinGaloisDef_682 → M) (ι' (u a i)) := fun a i =>
    h_step_hyp_46252 _ (by rw [show ((ι' (u a i) : M) : K₁) = ι (u a i) from hι' _]
                           exact PolynomialRingsNs10.ArtinGaloisNs748.artin_galois_prop_lem_3028 hA1 (hus a i))
  have h_eq_hyp_6412 : ∀ a, abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a) ≠ 0 ∧ AlgOfSize (G (G g)) ((↑) : artinGaloisDef_682 → M) (ι' (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a))) := fun a =>
    ⟨(hjs a).1, h_step_hyp_46252 _ (by rw [show ((ι' (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a)) : M) : K₁) = ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a)) from hι' _]
                                       exact PolynomialRingsNs10.ArtinGaloisNs748.artin_galois_prop_lem_3028 hA1 (hjs a).2)⟩
  obtain ⟨ψ, S, 𝒢, h𝒢, h_step_hyp_9288, h_step_hyp_37090, hC⟩ := hcon (G (G g)) Y artinGaloisDef_682 X.γ μ ((↑) : artinGaloisDef_682 → M) abelianHeightsDef_244 h_step_hyp_28614 h_step_hyp_25892 K₀ hfg ι' n deriv_sum_eq_of_coeff_lem
    (x ∘ t) hT B u (by omega) h_eq_hyp_7826 h_eq_hyp_6412
  have val_fld_2980 := h_val_hyp_138 (G (G g))
  have val_fld_5760 := h_val_hyp_138 (G (G (G g)))
  have val_fld_918 := h_val_hyp_138 (G (G (G (G g))))
  have h_mem_hyp_2800 : ∀ f ∈ 𝒢, AlgOfSize (G (G (G (G g)))) IsPolynomialRingsExistsPred146 (f : K₁) := by
    intro f hf
    have h1 : AlgOfSize (G (G (G g))) h_step_hyp_7730 (f : K₁) := artin_galois_eq_lem_8608 (algebraMap M K₁) (h𝒢.2 f hf)
    exact matrix_linear_prop_lem_652 hG h_step_hyp_33998 h_step_hyp_22300 h_step_hyp_11256 (g := G (G g)) (by omega)
      (fun v => PolynomialRingsNs10.ArtinGaloisNs748.artin_galois_prop_lem_3028 (by omega) (h_mem_hyp_1008 _ (htY v.2))) h1
  have h_step_hyp_35830 : h_step_hyp_22096.map M.val = 𝒯.κ.map (algebraMap X.K K₁).toRatAlgHom := by
    rw [val_fld_1804.1, hXs.base]
    simp only [h_step_hyp_22096, IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have h_exists_hyp_224 : ∀ c ∈ h_step_hyp_22096, ∃ c₀ ∈ 𝒯.κ, algebraMap X.K K₁ c₀ = (c : K₁) := by
    intro c hc
    have h : (c : K₁) ∈ h_step_hyp_22096.map M.val := (IntermediateField.mem_map _).mpr ⟨c, hc, rfl⟩
    rw [h_step_hyp_35830] at h
    exact (IntermediateField.mem_map _).mp h
  have h_mem_hyp_2132 : ∀ a, ∀ c ∈ h_step_hyp_22096, 𝒯.D a (algebraMap M K₁ c) = 0 := fun a c hc => by
    obtain ⟨c₀, hc₀, h⟩ := h_exists_hyp_224 c hc
    rw [show algebraMap M K₁ c = (c : K₁) from rfl, ← h]
    exact 𝒯.vertical a c₀ hc₀
  have hchain : ∀ a (v : M), 𝒯.D a (algebraMap M K₁ v) =
      ∑ l, 𝒯.D a (algebraMap M K₁ (YT l)) * algebraMap M K₁ (PolynomialRingsNs2250 l v) :=
    fun a v => deriv_sum_eq_of_mvpoly_poly_lem_106 ext (algebraMap M K₁) h_step_hyp_22096 YT h_eq_hyp_4784 PolynomialRingsNs2250 h_step_hyp_30728 h_step_hyp_55956 (𝒯.D a) (h_mem_hyp_2132 a) v
  have hrows : LinearIndependent K₁ (fun k a => 𝒯.D a (ι (x (t k)))) := by
    have hind := matrix_linear_prop_lem_1590 (algebraMap M K₁) h_step_hyp_22096 (𝒯.κ.map (algebraMap X.K K₁).toRatAlgHom)
      (fun c hc => by
        obtain ⟨c₀, hc₀, h⟩ := h_exists_hyp_224 c hc
        exact (IntermediateField.mem_map _).mpr ⟨c₀, hc₀, h⟩)
      (fun c hc => by
        rw [← h_step_hyp_35830] at hc
        exact (IntermediateField.mem_map _).mp hc) h_eq_hyp_4784.1
    have h_eq_hyp_9734 : (⇑(algebraMap M K₁) ∘ YT) = fun k => ι (x (t k)) := funext fun k => rfl
    rw [h_eq_hyp_9734] at hind
    exact lin_indep_eq_of_matrix_det_lem ext 𝒯 _ hind
  let B' := {p : B × (Fin n' → Fin n) // abelianHeightsDef_608 PolynomialRingsNs2250 (ι' ∘ u p.1 ∘ p.2) ≠ 0}
  let u'' : B' → Fin n' → K₁ := fun p k => ι (u p.1.1 (p.1.2 k))
  let MatrixLinearNs298 : B' → Matrix (Fin n') (Fin n') K₁ := fun p => Matrix.of fun l k =>
    algebraMap M K₁ (PolynomialRingsNs2250 l (ι' (u p.1.1 (p.1.2 k))) / ι' (u p.1.1 (p.1.2 k)))
  have diff_det_eq_of_matrix_lem_6 : ∀ p : B', (MatrixLinearNs298 p).det = algebraMap M K₁ (abelianHeightsDef_608 PolynomialRingsNs2250 (ι' ∘ u p.1.1 ∘ p.1.2)) := fun p => by
    rw [abelianHeightsDef_608, RingHom.map_det]
    rfl
  have h_step_hyp_57790 : ∀ (p : B') k a, 𝒯.D a (u'' p k) / u'' p k = ∑ l, 𝒯.D a (ι (x (t l))) * MatrixLinearNs298 p l k := by
    intro p k a
    have hu : u'' p k = algebraMap M K₁ (ι' (u p.1.1 (p.1.2 k))) := (hι' _).symm
    rw [hu, hchain a, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [MatrixLinearNs298, Matrix.of_apply, map_div₀, mul_div_assoc]
    rfl
  have h_step_hyp_13630 : ∀ a, IsArtinGaloisExistsPred496.ConvexMeasureNs1988 (G g) (fun i => 𝒯.D a (IsArtinGaloisExistsPred496.y i)) := by
    intro a
    refine ⟨show card (Fin X.m ⊕ Fin X.s) ≤ G g by omega, show card (Fin X.m ⊕ Fin X.s) ≤ G g by omega, ?_⟩
    rintro (j | b)
    · have hc : X.c (X.j j) ∈ 𝒯.κ := by
        rw [val_fld_1804.1, hXs.base]
        exact IntermediateField.subset_adjoin ℚ _ ⟨_, rfl⟩
      have h0 : 𝒯.D a (IsArtinGaloisExistsPred496.y (Sum.inl j)) = 0 := 𝒯.vertical a _ hc
      beta_reduce
      rw [h0]
      exact PolynomialRingsNs10.MatrixLinearNs724.matrix_linear_le_lem_1434 _ (by omega)
    · have h1 : 𝒯.D a (IsArtinGaloisExistsPred496.y (Sum.inr b)) = if a = b then 1 else 0 := by
        have h := 𝒯.dual a b
        rw [val_fld_1804.2] at h
        exact h
      beta_reduce
      rw [h1]
      split_ifs
      · exact PolynomialRingsNs10.ArtinGaloisNs748.artin_galois_prop_lem_3028 (by omega) (polynomial_rings_prop_lem_778 _)
      · exact PolynomialRingsNs10.MatrixLinearNs724.matrix_linear_le_lem_1434 _ (by omega)
  have hderiv : ∀ a v, AlgOfSize (G g) IsPolynomialRingsExistsPred146 v → AlgOfSize (G (G g)) IsPolynomialRingsExistsPred146 (𝒯.D a v) := fun a v core_arithmetic_eq_lem_15176 =>
    h_step_hyp_12012 IsArtinGaloisExistsPred496 (G g) (𝒯.D a) v (h_step_hyp_13630 a) core_arithmetic_eq_lem_15176
  have h_eq_hyp_5770 : ∀ (p : B') k l, AlgOfSize (G (G (G (G (G (G g)))))) IsPolynomialRingsExistsPred146 (MatrixLinearNs298 p l k) := by
    intro p k
    have hu0 : AlgOfSize g IsPolynomialRingsExistsPred146 (u'' p k) := hus _ _
    have hb : ∀ a, AlgOfSize (G (G (G g))) IsPolynomialRingsExistsPred146 (𝒯.D a (u'' p k) / u'' p k) := fun a => by
      rw [div_eq_mul_inv]
      have h1 := hderiv a _ (PolynomialRingsNs10.ArtinGaloisNs748.artin_galois_prop_lem_3028 hA1 hu0)
      have h2 := (h_mem_hyp_2498 IsArtinGaloisExistsPred496 g _ _ hu0 hu0).2.2.2.1
      exact (h_mem_hyp_2498 IsArtinGaloisExistsPred496 (G (G g)) _ _ h1 (PolynomialRingsNs10.ArtinGaloisNs748.artin_galois_prop_lem_3028 hA2 h2)).2.1
    have hN : ∀ a l, AlgOfSize (G (G (G g))) IsPolynomialRingsExistsPred146 (𝒯.D a (ι (x (t l)))) := fun a l =>
      PolynomialRingsNs10.ArtinGaloisNs748.artin_galois_prop_lem_3028 val_fld_2980 (hderiv a _ (PolynomialRingsNs10.ArtinGaloisNs748.artin_galois_prop_lem_3028 hA1 (hxs _)))
    obtain ⟨c, h_step_hyp_56686, h_step_hyp_41878⟩ := sum_eq_lem_2004 hG h_mem_hyp_2498 hR IsArtinGaloisExistsPred496 (G (G (G g)))
      (fun a l => 𝒯.D a (ι (x (t l)))) (fun a => 𝒯.D a (u'' p k) / u'' p k) (by simp; omega) hN hb
      ⟨fun l => MatrixLinearNs298 p l k, fun a => (h_step_hyp_57790 p k a).symm⟩
    have heq : ∀ l, MatrixLinearNs298 p l k = c l := by
      intro l
      have h0 := Fintype.linearIndependent_iff.mp hrows (fun l => MatrixLinearNs298 p l k - c l) (by
        funext a
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
          Finset.sum_sub_distrib]
        rw [sub_eq_zero]
        calc ∑ l, MatrixLinearNs298 p l k * 𝒯.D a (ι (x (t l))) = ∑ l, 𝒯.D a (ι (x (t l))) * MatrixLinearNs298 p l k :=
              Finset.sum_congr rfl fun _ _ => mul_comm _ _
          _ = ∑ l, 𝒯.D a (ι (x (t l))) * c l := (h_step_hyp_57790 p k a).symm.trans (h_step_hyp_41878 a).symm
          _ = ∑ l, c l * 𝒯.D a (ι (x (t l))) := Finset.sum_congr rfl fun _ _ => mul_comm _ _) l
      exact sub_eq_zero.mp h0
    intro l
    rw [heq l]
    exact h_step_hyp_56686 l
  refine ⟨n', B', inferInstance, t, u'', MatrixLinearNs298, h_le_hyp_262, hrows,
    fun p => ⟨?_, fun k => ⟨?_, hus _ _, fun l => ?_, fun a => h_step_hyp_57790 p k a⟩⟩, ?_⟩
  · rw [diff_det_eq_of_matrix_lem_6]
    exact (map_ne_zero _).mpr p.2
  · exact (map_ne_zero ι).mpr (matrix_linear_ne_zero_lem_130 (hjs p.1.1).1 _)
  · exact PolynomialRingsNs10.ArtinGaloisNs748.artin_galois_prop_lem_3028 (h_step_hyp_41426 6 le_rfl (by norm_num)) (h_eq_hyp_5770 p k l)
  intro F _ _ z hz a b
  have h_mem_hyp_1534 : ∀ v, AlgOfSize (G' g) IsPolynomialRingsExistsPred146 v → v ∈ z.A := fun v core_arithmetic_eq_lem_15176 => hz v core_arithmetic_eq_lem_15176
  have hnz : ∀ (k : ℕ) v, v ≠ 0 → AlgOfSize k IsPolynomialRingsExistsPred146 v → G k ≤ G' g → v ∈ z.A ∧ z.val v ≠ 0 := by
    intro k v abs_sum_le_lem_246 core_arithmetic_eq_lem_15176 hk
    have hinv := (h_mem_hyp_2498 IsArtinGaloisExistsPred496 k v v core_arithmetic_eq_lem_15176 core_arithmetic_eq_lem_15176).2.2.2.1
    have hmem := h_mem_hyp_1534 v (PolynomialRingsNs10.ArtinGaloisNs748.artin_galois_prop_lem_3028 ((h_val_hyp_138 k).trans hk) core_arithmetic_eq_lem_15176)
    exact ⟨hmem, (CoreArithmeticNs3310.AbelianHeightsPointNs4.abs_ne_zero_lem z hmem (h_mem_hyp_1534 _ (PolynomialRingsNs10.ArtinGaloisNs748.artin_galois_prop_lem_3028 hk hinv)) abs_sum_le_lem_246).1⟩
  have h_le_hyp_12558 : G g ≤ G' g := h_step_hyp_41426 1 le_rfl (by norm_num)
  let IsMatrixLinearExistsPred624 := schemesCurvesDef_730 (algebraMap M K₁) z
  have h_eq_hyp_1444 : ∀ v, IsMatrixLinearExistsPred624.val v = z.val (algebraMap M K₁ v) := schemes_curves_eq_lem_2748 _ z
  have h_mem_hyp_260 : ∀ f ∈ 𝒢, f ∈ IsMatrixLinearExistsPred624.A := fun f hf =>
    h_mem_hyp_1534 _ (PolynomialRingsNs10.ArtinGaloisNs748.artin_galois_prop_lem_3028 (h_step_hyp_41426 4 le_rfl (by norm_num)) (h_mem_hyp_2800 f hf))
  obtain ⟨hψ, h_eq_hyp_1326⟩ := hC F IsMatrixLinearExistsPred624 h_mem_hyp_260
  have hj : ∀ β, z.val (ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u β))) ≠ 0 := fun β =>
    (hnz g _ ((map_ne_zero ι).mpr (hjs β).1) (hjs β).2 h_le_hyp_12558).2
  have hu0 : ∀ β i, z.val (ι (u β i)) ≠ 0 := fun β i =>
    (hnz g _ ((map_ne_zero ι).mpr (matrix_linear_ne_zero_lem_130 (hjs β).1 i)) (hus β i) h_le_hyp_12558).2
  obtain ⟨a', b', hab⟩ := compare F B B' (Fin n) (Fin n') S (fun β => z.val (ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u β))))
    (fun β i => z.val (ι (u β i))) (fun β => z.val (MatrixLinearNs298 β).det) (fun β k => z.val (u'' β k))
    (fun c : S => z.val (algebraMap M K₁ c)) (IsMatrixLinearExistsPred624.val ψ) (G (G (G g))) hψ hj hu0 (by
      intro w m hm hy β
      have hS : ∀ c ∈ S, w (IsMatrixLinearExistsPred624.val c) ≤ m := fun c hc => by
        rw [h_eq_hyp_1444]
        exact hy ⟨c, hc⟩
      obtain ⟨e, he0, he1, matrix_linear_eq_lem_6442⟩ := h_eq_hyp_1326 w m hm hS β
      have coeff_ne_zero_of_val_lem : abelianHeightsDef_608 PolynomialRingsNs2250 (ι' ∘ u β ∘ e) ≠ 0 := fun h0 => he0 (by
        rw [h0]
        exact SchemesCurvesNs486.artin_galois_eq_zero_lem_6 IsMatrixLinearExistsPred624)
      have h_step_hyp_5298 : IsMatrixLinearExistsPred624.val (ι' (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u β))) = z.val (ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u β))) := by rw [h_eq_hyp_1444, hι']
      have hdet' : IsMatrixLinearExistsPred624.val (abelianHeightsDef_608 PolynomialRingsNs2250 (ι' ∘ u β ∘ e)) = z.val (MatrixLinearNs298 ⟨(β, e), coeff_ne_zero_of_val_lem⟩).det := by
        rw [h_eq_hyp_1444, diff_det_eq_of_matrix_lem_6]
      refine ⟨⟨(β, e), coeff_ne_zero_of_val_lem⟩, fun i' => ⟨e i', rfl⟩, ?_, fun hw => ?_⟩
      · rw [h_step_hyp_5298, hdet'] at he1
        exact he1
      · have h2 := matrix_linear_eq_lem_6442 hw
        rw [h_step_hyp_5298, hdet'] at h2
        exact h2) a b
  refine ⟨a', b', hab.trans ?_⟩
  set sc := ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k))) with mvpoly_poly_supp_mem_lem_114
  have h_ne_zero_hyp_1824 : 0 ≤ sc := Finset.sum_nonneg fun k _ => by
    unfold ht
    exact div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_mem_hyp_1790 : ∀ k, algebraMap X.K K₁ (X.c k) ∈ z.A := fun k =>
    h_mem_hyp_1534 _ (PolynomialRingsNs10.ArtinGaloisNs748.artin_galois_prop_lem_3028 (hA1.trans h_le_hyp_12558) (hcs k))
  have h_eq_hyp_7622 : ∀ c ∈ S, ht (z.val (algebraMap M K₁ c)) ≤ (G (G (G (G (G (G g))))) : ℝ) * (1 + sc) := by
    intro c hc
    have h_eq_hyp_5684 := h_mem_hyp_2800 c (h_step_hyp_37090 hc)
    have h_mem_hyp_3238 : (c : K₁) ∈ gen (fun k => algebraMap X.K K₁ (X.c k)) := by
      have h : (c : K₁) ∈ h_step_hyp_22096.map M.val := (IntermediateField.mem_map _).mpr ⟨c, h_step_hyp_9288 c hc, rfl⟩
      rwa [IntermediateField.adjoin_map, ← Set.range_comp] at h
    obtain ⟨p, q, hp, hq, polynomial_rings_eq_lem_1442, hpq⟩ := h_step_hyp_23118 IsArtinGaloisExistsPred496 (G (G (G (G g)))) X.γ (fun k => algebraMap X.K K₁ (X.c k))
      (c : K₁) ⟨show card (Fin X.m ⊕ Fin X.s) ≤ G (G (G (G g))) by omega, by omega,
        fun k => PolynomialRingsNs10.ArtinGaloisNs748.artin_galois_prop_lem_3028 (by omega) (hcs k)⟩ h_eq_hyp_5684 h_mem_hyp_3238
    have h_step_hyp_49942 : AlgOfSize (G (G (G (G (G (G g)))))) IsPolynomialRingsExistsPred146 (aeval (fun k => algebraMap X.K K₁ (X.c k)) q) :=
      (hR IsArtinGaloisExistsPred496 (G (G (G (G (G g))))) X.γ).1 _ _ (fun k => PolynomialRingsNs10.ArtinGaloisNs748.artin_galois_prop_lem_3028 (by omega) (hcs k))
        ⟨q, 1, hq, CoreArithmeticNs3310.AbelianHeightsPointNs4.mvpoly_poly_eq_lem_34 _, by simp, by simp⟩
    obtain ⟨h_mem_hyp_18, hqv⟩ := hnz _ _ polynomial_rings_eq_lem_1442 h_step_hyp_49942 (h_step_hyp_41426 7 le_rfl (by norm_num))
    have h_step_hyp_61688 : (c : K₁) ∈ z.A := h_mem_hyp_1534 _ (PolynomialRingsNs10.ArtinGaloisNs748.artin_galois_prop_lem_3028 (h_step_hyp_41426 4 le_rfl (by norm_num)) h_eq_hyp_5684)
    obtain ⟨-, h_mem_hyp_4166⟩ := CoreArithmeticNs3310.AbelianHeightsPointNs4.mvpoly_poly_mem_lem_304 z _ h_mem_hyp_1790 q
    obtain ⟨-, h_step_hyp_39714⟩ := CoreArithmeticNs3310.AbelianHeightsPointNs4.mvpoly_poly_mem_lem_304 z _ h_mem_hyp_1790 p
    have h_step_hyp_37404 : QuotOfSize (G (G (G (G (G g))))) (fun k => z.val (algebraMap X.K K₁ (X.c k)))
        (z.val (c : K₁)) := by
      refine ⟨p, q, hp, hq, by rw [← h_mem_hyp_4166]; exact hqv, ?_⟩
      rw [← h_mem_hyp_4166, ← h_step_hyp_39714, ← CoreArithmeticNs3310.AbelianHeightsPointNs4.artin_galois_mem_lem_24 z h_mem_hyp_18 h_step_hyp_61688, hpq]
    exact hquot _ F X.γ _ _ h_step_hyp_37404
  have h_step_hyp_35856 : (S.card : ℝ) ≤ G (G (G g)) := by exact_mod_cast (Finset.card_le_card h_step_hyp_37090).trans h𝒢.1
  have h_ne_zero_hyp_280 : (0 : ℝ) ≤ (G (G (G (G (G (G g))))) : ℝ) * (1 + sc) := by positivity
  have hsum : ∑ c : S, ht (z.val (algebraMap M K₁ c)) ≤
      S.card * ((G (G (G (G (G (G g))))) : ℝ) * (1 + sc)) := by
    rw [Finset.sum_coe_sort S (fun c => ht (z.val (algebraMap M K₁ c))), ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul S _ _ h_eq_hyp_7622
  have log_height_abs_le_lem : G (G (G g)) + G (G (G g)) * G (G (G (G (G (G g))))) ≤ G' g := by
    have core_arithmetic_eq_lem_23628 : G (G (G (G (G (G g))))) ≤ G^[6] g := le_rfl
    have h3 : G (G (G g)) ≤ G^[6] g := hG.up (show G (G (G g)) ≤ G^[3] g from le_rfl) (by norm_num)
    have hm := hG.tensor_liouville_le_lem_8 h3 core_arithmetic_eq_lem_23628
    exact h_step_hyp_41426 8 (hG.log_le_lem_14 (hG.up h3 (by norm_num)) hm) (by norm_num)
  have h_eq_hyp_322 : (G (G (G g)) : ℝ) + ∑ c : S, ht (z.val (algebraMap M K₁ c)) ≤ G' g * (1 + sc) := by
    calc (G (G (G g)) : ℝ) + ∑ c : S, ht (z.val (algebraMap M K₁ c))
        ≤ G (G (G g)) * (1 + sc) + G (G (G g)) * ((G (G (G (G (G (G g))))) : ℝ) * (1 + sc)) :=
          add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith))
            (hsum.trans (mul_le_mul_of_nonneg_right h_step_hyp_35856 h_ne_zero_hyp_280))
      _ = ((G (G (G g)) + G (G (G g)) * G (G (G (G (G (G g))))) : ℕ) : ℝ) * (1 + sc) := by
          push_cast
          ring
      _ ≤ G' g * (1 + sc) := mul_le_mul_of_nonneg_right (by exact_mod_cast log_height_abs_le_lem) (by linarith)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h_eq_hyp_322 (Nat.cast_nonneg _))

end Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs
