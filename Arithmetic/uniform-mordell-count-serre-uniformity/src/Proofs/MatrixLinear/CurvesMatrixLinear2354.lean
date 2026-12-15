module
public import Proofs.ArtinGalois.CurvesSchemesCurvesNs258
public import Proofs.MatrixLinear.CurvesHomogeneousMvpolyPolySupp
public import Proofs.MatrixLinear.CurvesWittSubspaceLe
public import Proofs.ArtinGalois.CurvesArtinGaloisMem

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128
open MatrixLinearNs1922 ArtinGaloisNs2878


private lemma matrix_linear_prop_lem_2354 (h_subset_hyp_122 : SchemesCurvesNs258) (h_mem_hyp_3848 : LinIndepSubmoduleBijStruct) (h_step_hyp_51434 : ArtinGaloisStruct368 matrix_linear_eq_lem_1754)
    {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : CombinatoricsGraphNs10 F K) (y : K) (H : ℝ)
    (q : 𝓑.WittSubspaceNs16 → points_2 F K) (M : Type) [DecidableEq M] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M))
    (j : 𝓑.WittSubspaceNs16 ↪ M) (o : M) (a₀ a₁ : 𝓑.WittSubspaceNs16) (x : M → points_2 F K) (z : CoreArithmeticNs62 P.L F) (i₀ : M)
    (hK : MatrixLinearNs232 F K) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : 𝓑.Smooth2) (hi₀ : i₀ ∉ insert o (Set.range j))
    (matrix_linear_eq_lem_8968 : ∀ i, WittSubspaceSystemNs 𝓑 y H (x i)) (hz : ArtinGaloisStruct94 P z (Sum.elim q x))
    (diff_det_eq_of_matrix_lem_6 : (Matrix.of fun b c => value_2 (x (j c)) (𝓑.s b)).det ≠ 0)
    (h_le_hyp_3500 : ∀ a, z.val (combinatoricsGraphDef_376 P j a o) ≠ 0)
    (h_step_hyp_58940 : ∀ i ∉ insert o (Set.range j),
      z.val (combinatoricsGraphDef_376 P j a₀ i) ≠ 0 ∧ z.val (MatrixLinearNs108 P j o a₀ a₁ i) ≠ 0) :
    ∃ (PolynomialRingsNs1066 : F[X][X]) (core_arithmetic_eq_lem_17954 artinGaloisDef_1116 : K) (e : ℕ) (eqv : Fin (genus F K) ≃ 𝓑.WittSubspaceNs16),
      e ≤ matrix_linear_eq_lem_1754 (genus F K) ∧
      IsModel PolynomialRingsNs1066 core_arithmetic_eq_lem_17954 artinGaloisDef_1116 ∧ DegreeLe PolynomialRingsNs1066 (matrix_linear_eq_lem_1754 (genus F K)) ∧ PolynomialRingsNs1066.IsPrimitive ∧
      ∀ i ∉ insert o (Set.range j), PolynomialRingsNs1066.evalEval (z.val (artin_galois_eq_lem_56 P j o a₀ a₁ i))
        (∑ a : Fin (genus F K), (e : F) ^ (a : ℕ) *
          (z.val (MatrixLinearNs108 P j o a₀ a₁ i₀) / z.val (MatrixLinearNs108 P j o a₀ a₁ i) *
            z.val (artin_galois_eq_lem_56 P j o a₀ (eqv a) i))) = 0 := by
  classical
  have hφ : ∀ i, ∃ φ : (x i).1 →+* F, (∀ f : (x i).1, φ f = value_2 (x i) f) ∧
      (∀ c : F, value_2 (x i) (algebraMap F K c) = c) ∧ ∀ f, value_2 (x i) f ≠ 0 → f⁻¹ ∈ (x i).1 :=
    fun i => (h_subset_hyp_122 F K).1 (x i)
  choose φ h_step_hyp_6570 hφc h_eq_hyp_890 using hφ
  obtain ⟨h_eq_hyp_9202, -, -, hgen, hbij⟩ := h_mem_hyp_3848 F K 𝓑
  have h_step_hyp_21130 : genus F K = Fintype.card 𝓑.WittSubspaceNs16 := hgen polynomial_rings_eq_of_mvpoly_poly_lem_560
  have h_step_hyp_2636 : ∀ g : K, KaehlerDifferential.D F K g = 𝓑.D g • KaehlerDifferential.D F K 𝓑.t :=
      fun g => by
    obtain ⟨h, hh⟩ := hbij.2 (KaehlerDifferential.D F K g)
    have := congrArg 𝓑.D.liftKaehlerDifferential hh
    simp only [map_smul, Derivation.liftKaehlerDifferential_comp_D, 𝓑.prop_fld_716, smul_eq_mul,
      mul_one] at this
    rw [← hh, this]
  have ht_mem : ∀ i, 𝓑.t ∈ (x i).1 := fun i => ((matrix_linear_eq_lem_8968 i).2.2 𝓑.t (Or.inl rfl)).1
  have hs_mem : ∀ i b, 𝓑.s b ∈ (x i).1 := fun i b =>
    mul_mem (pow_mem (ht_mem i) _) ((matrix_linear_eq_lem_8968 i).2.2 _ (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  have h_step_hyp_40758 : ∀ i b, 𝓑.D (𝓑.s b) ∈ (x i).1 := fun i b => (matrix_linear_eq_lem_8968 i).1 _ (hs_mem i b)
  have h_step_hyp_20844 : ∀ i (c : F), algebraMap F K c ∈ (x i).1 := fun i c => (x i).2.1 c
  have abelianHeightsDef_556 : ∀ i b, P.x (.inr i) (𝓑.s b) ∈ z.A ∧
      z.val (P.x (.inr i) (𝓑.s b)) = value_2 (x i) (𝓑.s b) :=
    fun i b => hz.mem (.inr i) _ (hs_mem i b)
  have h_step_hyp_25046 : ∀ i b, P.x (.inr i) (𝓑.D (𝓑.s b)) ∈ z.A ∧
      z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) = value_2 (x i) (𝓑.D (𝓑.s b)) :=
    fun i b => hz.mem (.inr i) _ (h_step_hyp_40758 i b)
  set V : Matrix 𝓑.WittSubspaceNs16 𝓑.WittSubspaceNs16 F := Matrix.of fun b c => value_2 (x (j c)) (𝓑.s b) with hV
  have hγ : ∀ a b, matrixDef_28 P j a b ∈ z.A ∧ z.val (matrixDef_28 P j a b) = V⁻¹ a b := by
    intro a b
    let CombinatoricsGraphStruct34 : Matrix 𝓑.WittSubspaceNs16 𝓑.WittSubspaceNs16 z.A := fun b' c => ⟨suppCoeffDef P (.inr (j c)) b', (abelianHeightsDef_556 (j c) b').1⟩
    have h2 : z.φ.mapMatrix CombinatoricsGraphStruct34 = V := by
      ext b' c
      change z.φ ⟨_, (abelianHeightsDef_556 (j c) b').1⟩ = value_2 (x (j c)) (𝓑.s b')
      rw [← artin_galois_mem_lem_1028 z (abelianHeightsDef_556 (j c) b').1]
      exact (abelianHeightsDef_556 (j c) b').2
    have h_step_hyp_42908 : z.val (CombinatoricsGraphStruct34.det : P.L) = V.det := by
      rw [artin_galois_mem_lem_1028 z CombinatoricsGraphStruct34.det.2, ← h2, ← RingHom.map_det]
    have hinv : (CombinatoricsGraphStruct34.det : P.L)⁻¹ ∈ z.A := hz.inv _ CombinatoricsGraphStruct34.det.2 (by rw [h_step_hyp_42908]; exact diff_det_eq_of_matrix_lem_6)
    have hdc : matrixDef_28 P j a b = (CombinatoricsGraphStruct34.det : P.L)⁻¹ * (CombinatoricsGraphStruct34.adjugate a b : P.L) := by
      have h1 : (Matrix.of fun b' c => suppCoeffDef P (.inr (j c)) b') = z.A.subtype.mapMatrix CombinatoricsGraphStruct34 := rfl
      simp only [matrixDef_28, h1, Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate,
        Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
      rfl
    rw [hdc]
    refine ⟨mul_mem hinv (CombinatoricsGraphStruct34.adjugate a b).2, ?_⟩
    rw [artin_galois_eq_lem_8820 z hinv (CombinatoricsGraphStruct34.adjugate a b).2,
      artin_galois_eq_lem_4040 z CombinatoricsGraphStruct34.det.2 hinv (by rw [h_step_hyp_42908]; exact diff_det_eq_of_matrix_lem_6), h_step_hyp_42908,
      artin_galois_mem_lem_1028 z (CombinatoricsGraphStruct34.adjugate a b).2, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
      smul_eq_mul, ← h2, ← RingHom.map_adjugate]
    rfl
  have h_mem_hyp_2414 : ∀ a i, combinatoricsGraphDef_376 P j a i ∈ z.A ∧
      z.val (combinatoricsGraphDef_376 P j a i) = ∑ b, V⁻¹ a b * value_2 (x i) (𝓑.s b) := by
    intro a i
    have h := sum_mem_lem_1662 z Finset.univ (fun b => matrixDef_28 P j a b * suppCoeffDef P (.inr i) b)
      (fun b _ => mul_mem (hγ a b).1 (abelianHeightsDef_556 i b).1)
    refine ⟨h.1, ?_⟩
    rw [combinatoricsGraphDef_376, h.2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [artin_galois_eq_lem_8820 z (b := suppCoeffDef P (.inr i) b) (hγ a b).1 (abelianHeightsDef_556 i b).1, (hγ a b).2]
    exact congrArg (V⁻¹ a b * ·) (abelianHeightsDef_556 i b).2
  have h_step_hyp_10952 : ∀ a, ∀ i ∉ Set.range j, P.pd (.inr i) (combinatoricsGraphDef_376 P j a i) ∈ z.A ∧
      z.val (P.pd (.inr i) (combinatoricsGraphDef_376 P j a i)) = ∑ b, V⁻¹ a b * value_2 (x i) (𝓑.D (𝓑.s b)) := by
    intro a i hi
    rw [MatrixLinearHomogeneousNs.sum_eq_lem_836 P j hi]
    have h := sum_mem_lem_1662 z Finset.univ (fun b => matrixDef_28 P j a b * P.x (.inr i) (𝓑.D (𝓑.s b)))
      (fun b _ => mul_mem (hγ a b).1 (h_step_hyp_25046 i b).1)
    refine ⟨h.1, h.2.trans (Finset.sum_congr rfl fun b _ => ?_)⟩
    rw [artin_galois_eq_lem_8820 z (hγ a b).1 (h_step_hyp_25046 i b).1, (hγ a b).2, (h_step_hyp_25046 i b).2]
  let l : 𝓑.WittSubspaceNs16 → K := fun a => ∑ b, algebraMap F K (V⁻¹ a b) * 𝓑.s b
  have hl : ∀ a i, l a ∈ (x i).1 ∧ value_2 (x i) (l a) = z.val (combinatoricsGraphDef_376 P j a i) := by
    intro a i
    have h := sum_mem_lem_798 (h_step_hyp_6570 i) Finset.univ (fun b => algebraMap F K (V⁻¹ a b) * 𝓑.s b)
      (fun b _ => mul_mem (h_step_hyp_20844 i _) (hs_mem i b))
    refine ⟨h.1, h.2.trans ?_⟩
    rw [(h_mem_hyp_2414 a i).2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [witt_subspace_eq_lem_1742 (h_step_hyp_6570 i) (h_step_hyp_20844 i _) (hs_mem i b), hφc]
  have h_step_hyp_34344 : ∀ a, 𝓑.D (l a) = ∑ b, algebraMap F K (V⁻¹ a b) * 𝓑.D (𝓑.s b) := by
    intro a
    simp only [l, map_sum, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, mul_zero,
      add_zero]
  have h_discr_eq_hyp_4 : ∀ a, ∀ i ∉ Set.range j, 𝓑.D (l a) ∈ (x i).1 ∧
      value_2 (x i) (𝓑.D (l a)) = z.val (P.pd (.inr i) (combinatoricsGraphDef_376 P j a i)) := by
    intro a i hi
    rw [h_step_hyp_34344]
    have h := sum_mem_lem_798 (h_step_hyp_6570 i) Finset.univ (fun b => algebraMap F K (V⁻¹ a b) * 𝓑.D (𝓑.s b))
      (fun b _ => mul_mem (h_step_hyp_20844 i _) (h_step_hyp_40758 i b))
    refine ⟨h.1, h.2.trans ?_⟩
    rw [(h_step_hyp_10952 a i hi).2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [witt_subspace_eq_lem_1742 (h_step_hyp_6570 i) (h_step_hyp_20844 i _) (h_step_hyp_40758 i b), hφc]
  have h_step_hyp_33690 : ∀ a i, z.val (combinatoricsGraphDef_376 P j a i) ≠ 0 → (combinatoricsGraphDef_376 P j a i)⁻¹ ∈ z.A ∧
      z.val (combinatoricsGraphDef_376 P j a i)⁻¹ = (z.val (combinatoricsGraphDef_376 P j a i))⁻¹ := fun a i h =>
    ⟨hz.inv _ (h_mem_hyp_2414 a i).1 h, artin_galois_eq_lem_4040 z (h_mem_hyp_2414 a i).1 (hz.inv _ (h_mem_hyp_2414 a i).1 h) h⟩
  have log_height_finrank_le_lem_62 : ∀ a i, z.val (combinatoricsGraphDef_376 P j a₀ i) ≠ 0 → artin_galois_eq_lem_56 P j o a₀ a i ∈ z.A ∧
      z.val (artin_galois_eq_lem_56 P j o a₀ a i) = z.val (combinatoricsGraphDef_376 P j a i) / z.val (combinatoricsGraphDef_376 P j a o) /
        (z.val (combinatoricsGraphDef_376 P j a₀ i) / z.val (combinatoricsGraphDef_376 P j a₀ o)) := by
    intro a i hi
    obtain ⟨m1, v1⟩ := h_step_hyp_33690 a o (h_le_hyp_3500 a)
    obtain ⟨log_sum_prod_exists_lem, v2⟩ := h_step_hyp_33690 a₀ o (h_le_hyp_3500 a₀)
    have abelian_heights_eq_lem_2914 : combinatoricsGraphDef_376 P j a₀ i * (combinatoricsGraphDef_376 P j a₀ o)⁻¹ ∈ z.A := mul_mem (h_mem_hyp_2414 a₀ i).1 log_sum_prod_exists_lem
    have v3 : z.val (combinatoricsGraphDef_376 P j a₀ i * (combinatoricsGraphDef_376 P j a₀ o)⁻¹) ≠ 0 := by
      rw [artin_galois_eq_lem_8820 z (h_mem_hyp_2414 a₀ i).1 log_sum_prod_exists_lem, v2]
      exact mul_ne_zero hi (inv_ne_zero (h_le_hyp_3500 a₀))
    have val_fld_1812 := hz.inv _ abelian_heights_eq_lem_2914 v3
    have e : artin_galois_eq_lem_56 P j o a₀ a i = combinatoricsGraphDef_376 P j a i * (combinatoricsGraphDef_376 P j a o)⁻¹ *
        (combinatoricsGraphDef_376 P j a₀ i * (combinatoricsGraphDef_376 P j a₀ o)⁻¹)⁻¹ := by
      simp only [artin_galois_eq_lem_56, div_eq_mul_inv]
    rw [e]
    refine ⟨mul_mem (mul_mem (h_mem_hyp_2414 a i).1 m1) val_fld_1812, ?_⟩
    rw [artin_galois_eq_lem_8820 z (mul_mem (h_mem_hyp_2414 a i).1 m1) val_fld_1812, artin_galois_eq_lem_8820 z (h_mem_hyp_2414 a i).1 m1, artin_galois_eq_lem_4040 z abelian_heights_eq_lem_2914 val_fld_1812 v3,
      artin_galois_eq_lem_8820 z (h_mem_hyp_2414 a₀ i).1 log_sum_prod_exists_lem, v1, v2]
    simp only [div_eq_mul_inv]
  have h_ne_zero_hyp_1554 : ∀ i, i ≠ o → i ∉ Set.range j → combinatoricsGraphDef_376 P j a₀ i ≠ 0 →
      combinatoricsGraphDef_376 P j a₁ o ≠ 0 → combinatoricsGraphDef_376 P j a₀ o ≠ 0 →
      MatrixLinearNs108 P j o a₀ a₁ i * combinatoricsGraphDef_376 P j a₀ i ^ 3 * combinatoricsGraphDef_376 P j a₁ o =
        combinatoricsGraphDef_376 P j a₀ o * (P.pd (.inr i) (combinatoricsGraphDef_376 P j a₁ i) * combinatoricsGraphDef_376 P j a₀ i -
          combinatoricsGraphDef_376 P j a₁ i * P.pd (.inr i) (combinatoricsGraphDef_376 P j a₀ i)) := by
    intro i h_le_hyp_2316 hi h0 h1 h2
    have hr : artin_galois_eq_lem_56 P j o a₀ a₁ i =
        combinatoricsGraphDef_376 P j a₀ o / combinatoricsGraphDef_376 P j a₁ o * combinatoricsGraphDef_376 P j a₁ i / combinatoricsGraphDef_376 P j a₀ i := by
      simp only [artin_galois_eq_lem_56, div_eq_mul_inv, mul_inv, inv_inv]
      ring
    have hκ : P.pd (.inr i) (combinatoricsGraphDef_376 P j a₀ o / combinatoricsGraphDef_376 P j a₁ o) = 0 := by
      simp [Derivation.leibniz_div, MatrixLinearHomogeneousNs.matrix_linear_eq_zero_lem_1512 P j hi h_le_hyp_2316]
    rw [MatrixLinearNs108, hr, Derivation.leibniz_div, Derivation.leibniz, hκ]
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp
  have h_step_hyp_57144 : ∀ i ∉ insert o (Set.range j), i ≠ o ∧ i ∉ Set.range j := fun i hi =>
    ⟨fun h => hi (h ▸ Set.mem_insert _ _), fun h => hi (Set.mem_insert_of_mem _ h)⟩
  have h_step_hyp_49996 : ∀ i ∉ insert o (Set.range j), MatrixLinearNs108 P j o a₀ a₁ i ∈ z.A ∧
      z.val (MatrixLinearNs108 P j o a₀ a₁ i) * z.val (combinatoricsGraphDef_376 P j a₀ i) ^ 3 * z.val (combinatoricsGraphDef_376 P j a₁ o) =
        z.val (combinatoricsGraphDef_376 P j a₀ o) * (z.val (P.pd (.inr i) (combinatoricsGraphDef_376 P j a₁ i)) *
          z.val (combinatoricsGraphDef_376 P j a₀ i) - z.val (combinatoricsGraphDef_376 P j a₁ i) *
            z.val (P.pd (.inr i) (combinatoricsGraphDef_376 P j a₀ i))) := by
    intro i hi
    obtain ⟨h_le_hyp_2316, hij⟩ := h_step_hyp_57144 i hi
    have h0 := (h_step_hyp_58940 i hi).1
    have artin_galois_iff_lem_86 := (log_height_finrank_le_lem_62 a₁ i h0).1
    have polynomial_rings_eq_lem := (h_step_hyp_33690 a₀ i h0).1
    have ms : MatrixLinearNs108 P j o a₀ a₁ i ∈ z.A := by
      rw [MatrixLinearNs108, div_eq_mul_inv]
      exact mul_mem (hz.schemes_curves_eq_lem_248 _ _ artin_galois_iff_lem_86) polynomial_rings_eq_lem
    refine ⟨ms, ?_⟩
    have e := congrArg z.val (h_ne_zero_hyp_1554 i h_le_hyp_2316 hij (artin_galois_ne_zero_lem_264 z h0)
      (artin_galois_ne_zero_lem_264 z (h_le_hyp_3500 a₁))
      (artin_galois_ne_zero_lem_264 z (h_le_hyp_3500 a₀)))
    have m0 := (h_mem_hyp_2414 a₀ i).1
    have m1 := (h_mem_hyp_2414 a₁ i).1
    have p0 := (h_step_hyp_10952 a₀ i hij).1
    have p1 := (h_step_hyp_10952 a₁ i hij).1
    rwa [artin_galois_eq_lem_8820 z (mul_mem ms (pow_mem m0 3)) (h_mem_hyp_2414 a₁ o).1, artin_galois_eq_lem_8820 z ms (pow_mem m0 3),
      abs_mem_lem_290 z m0, artin_galois_eq_lem_8820 z (h_mem_hyp_2414 a₀ o).1 (sub_mem (mul_mem p1 m0) (mul_mem m1 p0)),
      artin_galois_eq_lem_5870 z (mul_mem p1 m0) (mul_mem m1 p0), artin_galois_eq_lem_8820 z p1 m0, artin_galois_eq_lem_8820 z m1 p0] at e
  set κ : F := z.val (combinatoricsGraphDef_376 P j a₀ o) / z.val (combinatoricsGraphDef_376 P j a₁ o) with hκ
  set core_arithmetic_eq_lem_17954 : K := algebraMap F K κ * l a₁ / l a₀ with primeSpectrumIdealPrimeDef
  have h_ne_zero_hyp_608 : ∀ i ∉ insert o (Set.range j), value_2 (x i) (l a₀) ≠ 0 := fun i hi => by
    rw [(hl a₀ i).2]
    exact (h_step_hyp_58940 i hi).1
  have h_le_hyp_14200 : l a₀ ≠ 0 := artin_galois_ne_zero_lem_550 (h_step_hyp_6570 i₀) (h_ne_zero_hyp_608 i₀ hi₀)
  have h_step_hyp_13732 : ∀ i ∉ insert o (Set.range j), (l a₀)⁻¹ ∈ (x i).1 ∧
      value_2 (x i) (l a₀)⁻¹ = (value_2 (x i) (l a₀))⁻¹ := fun i hi =>
    ⟨h_eq_hyp_890 i _ (h_ne_zero_hyp_608 i hi), witt_subspace_eq_lem_964 (h_step_hyp_6570 i) (hl a₀ i).1 (h_eq_hyp_890 i _ (h_ne_zero_hyp_608 i hi)) (h_ne_zero_hyp_608 i hi)⟩
  have h_mem_hyp_2232 : ∀ i ∉ insert o (Set.range j), core_arithmetic_eq_lem_17954 ∈ (x i).1 ∧
      value_2 (x i) core_arithmetic_eq_lem_17954 = z.val (artin_galois_eq_lem_56 P j o a₀ a₁ i) := by
    intro i hi
    have e : core_arithmetic_eq_lem_17954 = algebraMap F K κ * l a₁ * (l a₀)⁻¹ := by rw [primeSpectrumIdealPrimeDef, div_eq_mul_inv]
    rw [e]
    have m := mul_mem (h_step_hyp_20844 i κ) (hl a₁ i).1
    refine ⟨mul_mem m (h_step_hyp_13732 i hi).1, ?_⟩
    rw [witt_subspace_eq_lem_1742 (h_step_hyp_6570 i) m (h_step_hyp_13732 i hi).1, witt_subspace_eq_lem_1742 (h_step_hyp_6570 i) (h_step_hyp_20844 i κ) (hl a₁ i).1, hφc,
      (h_step_hyp_13732 i hi).2, (hl a₁ i).2, (hl a₀ i).2, (log_height_finrank_le_lem_62 a₁ i (h_step_hyp_58940 i hi).1).2, hκ]
    have := h_le_hyp_3500 a₀
    have := h_le_hyp_3500 a₁
    have := (h_step_hyp_58940 i hi).1
    field_simp
  have h_step_hyp_10796 : 𝓑.D core_arithmetic_eq_lem_17954 * l a₀ ^ 2 =
      algebraMap F K κ * (𝓑.D (l a₁) * l a₀ - l a₁ * 𝓑.D (l a₀)) := by
    rw [primeSpectrumIdealPrimeDef, Derivation.leibniz_div, Derivation.leibniz, Derivation.map_algebraMap]
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp
  have h_step_hyp_21398 : ∀ i ∉ insert o (Set.range j), 𝓑.D core_arithmetic_eq_lem_17954 ∈ (x i).1 ∧
      value_2 (x i) (𝓑.D core_arithmetic_eq_lem_17954) = z.val (MatrixLinearNs108 P j o a₀ a₁ i) * z.val (combinatoricsGraphDef_376 P j a₀ i) := by
    intro i hi
    obtain ⟨h_le_hyp_2316, hij⟩ := h_step_hyp_57144 i hi
    have coreArithmeticDef_1244 := (matrix_linear_eq_lem_8968 i).1 _ (h_mem_hyp_2232 i hi).1
    refine ⟨coreArithmeticDef_1244, ?_⟩
    have e := congrArg (value_2 (x i)) h_step_hyp_10796
    obtain ⟨m0, v0⟩ := hl a₀ i
    obtain ⟨m1, v1⟩ := hl a₁ i
    obtain ⟨d0, polynomial_rings_lt_lem_158⟩ := h_discr_eq_hyp_4 a₀ i hij
    obtain ⟨d1, abelianHeightsDef_260⟩ := h_discr_eq_hyp_4 a₁ i hij
    rw [witt_subspace_eq_lem_1742 (h_step_hyp_6570 i) coreArithmeticDef_1244 (pow_mem m0 2), abs_eq_lem_1436 (h_step_hyp_6570 i) m0,
      witt_subspace_eq_lem_1742 (h_step_hyp_6570 i) (h_step_hyp_20844 i κ) (sub_mem (mul_mem d1 m0) (mul_mem m1 d0)), hφc,
      artin_galois_eq_lem_10058 (h_step_hyp_6570 i) (mul_mem d1 m0) (mul_mem m1 d0), witt_subspace_eq_lem_1742 (h_step_hyp_6570 i) d1 m0,
      witt_subspace_eq_lem_1742 (h_step_hyp_6570 i) m1 d0, v0, v1, polynomial_rings_lt_lem_158, abelianHeightsDef_260] at e
    have hs := (h_step_hyp_49996 i hi).2
    have h0 := (h_step_hyp_58940 i hi).1
    have h1 := h_le_hyp_3500 a₁
    have h2 := h_le_hyp_3500 a₀
    rw [hκ] at e
    have key : (value_2 (x i) (𝓑.D core_arithmetic_eq_lem_17954) - z.val (MatrixLinearNs108 P j o a₀ a₁ i) * z.val (combinatoricsGraphDef_376 P j a₀ i)) *
        (z.val (combinatoricsGraphDef_376 P j a₀ i) ^ 2 * z.val (combinatoricsGraphDef_376 P j a₁ o)) = 0 := by
      field_simp at e
      linear_combination e - hs
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right (mul_ne_zero (pow_ne_zero _ h0) h1))
  have h_ne_zero_hyp_1040 : 𝓑.D core_arithmetic_eq_lem_17954 ≠ 0 := artin_galois_ne_zero_lem_550 (h_step_hyp_6570 i₀) (by
    rw [(h_step_hyp_21398 i₀ hi₀).2]
    exact mul_ne_zero (h_step_hyp_58940 i₀ hi₀).2 (h_step_hyp_58940 i₀ hi₀).1)
  have matrix_linear_mem_lem_1702 : Transcendental F core_arithmetic_eq_lem_17954 := fun halg => by
    obtain ⟨c, hc⟩ := hK.2 _ halg
    exact h_ne_zero_hyp_1040 (by rw [← hc]; exact 𝓑.D.map_algebraMap c)
  have hreg : ∀ (c : F) (a : 𝓑.WittSubspaceNs16),
      (algebraMap F K c * l a) • KaehlerDifferential.D F K 𝓑.t ∈ core_arithmetic_eq_lem_2900 F K := by
    intro c a
    simp only [l, Finset.mul_sum, Finset.sum_smul]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [← mul_assoc, ← map_mul, mul_smul, algebraMap_smul]
    exact Submodule.smul_mem _ _ (polynomial_rings_eq_of_mvpoly_poly_lem_560 b)
  have h_step_hyp_22622 : ∀ (f : K) (c : F) (a : 𝓑.WittSubspaceNs16), f * 𝓑.D core_arithmetic_eq_lem_17954 = algebraMap F K c * l a →
      LinearRecurrenceNs F core_arithmetic_eq_lem_17954 f := fun f c a hf => by
    unfold LinearRecurrenceNs
    rw [h_step_hyp_2636 core_arithmetic_eq_lem_17954, smul_smul, hf]
    exact hreg c a
  set s : K := l a₀ / 𝓑.D core_arithmetic_eq_lem_17954 with h_step_hyp_21154
  have hs0 : s ≠ 0 := div_ne_zero h_le_hyp_14200 h_ne_zero_hyp_1040
  have h_eq_hyp_4742 : LinearRecurrenceNs F core_arithmetic_eq_lem_17954 s :=
    h_step_hyp_22622 s 1 a₀ (by rw [h_step_hyp_21154, div_mul_cancel₀ _ h_ne_zero_hyp_1040, map_one, one_mul])
  have h_step_hyp_53538 : LinearRecurrenceNs F core_arithmetic_eq_lem_17954 (core_arithmetic_eq_lem_17954 * s) := h_step_hyp_22622 _ κ a₁ (by
    rw [h_step_hyp_21154, mul_assoc, div_mul_cancel₀ _ h_ne_zero_hyp_1040, primeSpectrumIdealPrimeDef, div_mul_cancel₀ _ h_le_hyp_14200])
  set scale : 𝓑.WittSubspaceNs16 → F := fun a => z.val (MatrixLinearNs108 P j o a₀ a₁ i₀) * z.val (combinatoricsGraphDef_376 P j a₀ o) /
    z.val (combinatoricsGraphDef_376 P j a o) with h_step_hyp_234
  have nat_deg_eq_of_mvpoly_poly_lem_12 : ∀ a, scale a ≠ 0 := fun a =>
    div_ne_zero (mul_ne_zero (h_step_hyp_58940 i₀ hi₀).2 (h_le_hyp_3500 a₀)) (h_le_hyp_3500 a)
  set σ' : 𝓑.WittSubspaceNs16 → K := fun a => algebraMap F K (scale a) * l a / 𝓑.D core_arithmetic_eq_lem_17954 with h_step_hyp_62770
  have h_step_hyp_25258 : ∀ a, LinearRecurrenceNs F core_arithmetic_eq_lem_17954 (σ' a) := fun a => h_step_hyp_22622 _ (scale a) a (div_mul_cancel₀ _ h_ne_zero_hyp_1040)
  have h_lin_indep_hyp_8 : LinearIndependent F σ' := by
    rw [Fintype.linearIndependent_iff] at h_eq_hyp_9202 ⊢
    intro g hg a
    have h1 : ∀ a, g a • σ' a * 𝓑.D core_arithmetic_eq_lem_17954 = ∑ b, algebraMap F K (g a * scale a * V⁻¹ a b) * 𝓑.s b := by
      intro a
      rw [smul_mul_assoc, h_step_hyp_62770, div_mul_cancel₀ _ h_ne_zero_hyp_1040, Algebra.smul_def, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, map_mul]
      ring
    have h2 : ∑ b, (∑ a, g a * scale a * V⁻¹ a b) • 𝓑.s b = 0 := by
      have h3 : (∑ a, g a • σ' a) * 𝓑.D core_arithmetic_eq_lem_17954 = 0 := by rw [hg, zero_mul]
      rw [Finset.sum_mul] at h3
      simp only [h1] at h3
      rw [Finset.sum_comm] at h3
      rw [← h3]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun a _ => Algebra.smul_def _ _
    have h3 := h_eq_hyp_9202 _ h2
    have core_arithmetic_eq_lem_15176 : Matrix.vecMul (fun a => g a * scale a) V⁻¹ = 0 := funext fun b => by
      simpa [Matrix.vecMul, dotProduct] using h3 b
    have h4 : Matrix.vecMul (Matrix.vecMul (fun a => g a * scale a) V⁻¹) V = Matrix.vecMul 0 V := by
      rw [core_arithmetic_eq_lem_15176]
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr diff_det_eq_of_matrix_lem_6),
      Matrix.vecMul_one,
      Matrix.zero_vecMul] at h4
    exact (mul_eq_zero.mp (congrFun h4 a)).resolve_right (nat_deg_eq_of_mvpoly_poly_lem_12 a)
  let eqv : Fin (genus F K) ≃ 𝓑.WittSubspaceNs16 := (finCongr h_step_hyp_21130).trans (Fintype.equivFin _).symm
  obtain ⟨e, PolynomialRingsNs1066, he, h_le_hyp_6126, IsPolyCoeffNatDegLePred6, hprim⟩ := h_step_hyp_51434 F K hK core_arithmetic_eq_lem_17954 s matrix_linear_mem_lem_1702 hs0 h_eq_hyp_4742 h_step_hyp_53538 (σ' ∘ eqv)
    (h_lin_indep_hyp_8.comp _ eqv.injective) (fun a => h_step_hyp_25258 (eqv a))
  refine ⟨PolynomialRingsNs1066, core_arithmetic_eq_lem_17954, _, e, eqv, he, h_le_hyp_6126, IsPolyCoeffNatDegLePred6, hprim, fun i hi => ?_⟩
  obtain ⟨card_le_lem_176, h_step_hyp_19414⟩ := h_mem_hyp_2232 i hi
  obtain ⟨coreArithmeticDef_1244, zmodPrimeDef_10⟩ := h_step_hyp_21398 i hi
  have hD0 : value_2 (x i) (𝓑.D core_arithmetic_eq_lem_17954) ≠ 0 := by
    rw [zmodPrimeDef_10]
    exact mul_ne_zero (h_step_hyp_58940 i hi).2 (h_step_hyp_58940 i hi).1
  have h_mem_hyp_3006 : (𝓑.D core_arithmetic_eq_lem_17954)⁻¹ ∈ (x i).1 := h_eq_hyp_890 i _ hD0
  have h_eq_hyp_8220 := witt_subspace_eq_lem_964 (h_step_hyp_6570 i) coreArithmeticDef_1244 h_mem_hyp_3006 hD0
  have h_step_hyp_22064 : ∀ a, σ' a ∈ (x i).1 ∧ value_2 (x i) (σ' a) =
      z.val (MatrixLinearNs108 P j o a₀ a₁ i₀) / z.val (MatrixLinearNs108 P j o a₀ a₁ i) * z.val (artin_galois_eq_lem_56 P j o a₀ a i) := by
    intro a
    have e1 : σ' a = algebraMap F K (scale a) * l a * (𝓑.D core_arithmetic_eq_lem_17954)⁻¹ := div_eq_mul_inv _ _
    have m := mul_mem (h_step_hyp_20844 i (scale a)) (hl a i).1
    rw [e1]
    refine ⟨mul_mem m h_mem_hyp_3006, ?_⟩
    rw [witt_subspace_eq_lem_1742 (h_step_hyp_6570 i) m h_mem_hyp_3006, witt_subspace_eq_lem_1742 (h_step_hyp_6570 i) (h_step_hyp_20844 i _) (hl a i).1, hφc, h_eq_hyp_8220, zmodPrimeDef_10,
      (hl a i).2, (log_height_finrank_le_lem_62 a i (h_step_hyp_58940 i hi).1).2, h_step_hyp_234]
    have := h_le_hyp_3500 a
    have := h_le_hyp_3500 a₀
    have := (h_step_hyp_58940 i hi).1
    have := (h_step_hyp_58940 i hi).2
    field_simp
  have deriv_coeff_nat_deg_le_lem_6 : ∀ m : ℕ, (e : K) ^ m ∈ (x i).1 ∧ value_2 (x i) ((e : K) ^ m) = (e : F) ^ m := by
    intro m
    have h : (e : K) ^ m = algebraMap F K ((e : F) ^ m) := by simp
    rw [h]
    exact ⟨h_step_hyp_20844 i _, hφc i _⟩
  have core_arithmetic_eq_lem_9086 := sum_mem_lem_798 (h_step_hyp_6570 i) Finset.univ
    (fun a : Fin (genus F K) => (σ' ∘ eqv) a * (e : K) ^ a.val)
    (fun a _ => mul_mem (h_step_hyp_22064 (eqv a)).1 (deriv_coeff_nat_deg_le_lem_6 a.val).1)
  have h_eq_hyp_1326 := artin_galois_eq_zero_lem_520 (h_step_hyp_6570 i) (hφc i) PolynomialRingsNs1066 card_le_lem_176 core_arithmetic_eq_lem_9086.1 h_le_hyp_6126.root
  rw [h_step_hyp_19414, core_arithmetic_eq_lem_9086.2] at h_eq_hyp_1326
  convert h_eq_hyp_1326 using 2
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Function.comp_apply, witt_subspace_eq_lem_1742 (h_step_hyp_6570 i) (h_step_hyp_22064 (eqv a)).1 (deriv_coeff_nat_deg_le_lem_6 a.val).1, (deriv_coeff_nat_deg_le_lem_6 a.val).2,
    (h_step_hyp_22064 (eqv a)).2, mul_comm]

theorem matrix_linear_eq_lem_10006 : IsArtinGaloisEqPred846 := by
  intro h_subset_hyp_122 h_mem_hyp_3848 h_step_hyp_51434 G G' hL F K _ _ _ _ 𝓑 y H B q M _ _ P j o a₀ a₁ x z hK polynomial_rings_eq_of_mvpoly_poly_lem_560 _ hcard matrix_linear_eq_lem_8968 hz diff_det_eq_of_matrix_lem_6
    h_le_hyp_3500 h_step_hyp_58940
  classical
  obtain ⟨-, -, -, hgen, -⟩ := h_mem_hyp_3848 F K 𝓑
  have h_exists_hyp_126 : genus F K = Fintype.card 𝓑.WittSubspaceNs16 := hgen polynomial_rings_eq_of_mvpoly_poly_lem_560
  let good : Finset M := Finset.univ.filter fun i => i ∉ insert o (Set.range j)
  have h_step_hyp_11516 : 2 * matrix_linear_eq_lem_1754 (genus F K) ^ 2 + 1 ≤ good.card := by
    have h1 : (insert o (Finset.univ.map j)).card ≤ Fintype.card 𝓑.WittSubspaceNs16 + 1 :=
      (Finset.card_insert_le _ _).trans (by rw [Finset.card_map, Finset.card_univ])
    have h2 : Finset.univ \ insert o (Finset.univ.map j) ⊆ good := fun i hi => by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
        not_or, not_exists] at hi
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_insert_iff,
        Set.mem_range, not_or, not_exists]
      exact ⟨hi.1, fun x hx => hi.2 x (by simpa using hx)⟩
    have h3 := Finset.card_le_card_sdiff_add_card (s := (Finset.univ : Finset M))
      (t := insert o (Finset.univ.map j))
    have h4 := Finset.card_le_card h2
    rw [Finset.card_univ] at h3
    generalize matrix_linear_eq_lem_1754 (genus F K) ^ 2 = r at *
    omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < good.card)
  have hgd : ∀ {i}, i ∈ good → i ∉ insert o (Set.range j) := fun hi => (Finset.mem_filter.mp hi).2
  have hi₀' := hgd hi₀
  obtain ⟨PolynomialRingsNs1066, core_arithmetic_eq_lem_17954, artinGaloisDef_1116, e, eqv, he, hM, hD, hP, h_exists_hyp_20⟩ :=
    matrix_linear_prop_lem_2354 h_subset_hyp_122 h_mem_hyp_3848 h_step_hyp_51434 𝓑 y H q M P j o a₀ a₁ x z i₀ hK polynomial_rings_eq_of_mvpoly_poly_lem_560 hi₀' matrix_linear_eq_lem_8968 hz diff_det_eq_of_matrix_lem_6 h_le_hyp_3500
      (fun i hi => ⟨(h_step_hyp_58940 i hi).1, (h_step_hyp_58940 i hi).2.1⟩)
  have hconst := matrix_linear_le_lem_1246 hL (genus F K)
  generalize hn : matrix_linear_eq_lem_1754 (genus F K) = n at he hD h_step_hyp_11516 hconst ⊢
  obtain ⟨pt⟩ : Nonempty (Fin (2 * n ^ 2 + 1) ↪ good) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h_step_hyp_11516)
  let p : Fin (2 * n ^ 2 + 1) → F × F := fun m =>
    (z.val (artin_galois_eq_lem_56 P j o a₀ a₁ (pt m)), ∑ a : Fin (genus F K), (e : F) ^ (a : ℕ) *
      (z.val (MatrixLinearNs108 P j o a₀ a₁ i₀) / z.val (MatrixLinearNs108 P j o a₀ a₁ (pt m)) *
        z.val (artin_galois_eq_lem_56 P j o a₀ (eqv a) (pt m))))
  have hB : 0 ≤ B := (log_height_le_lem_50 _).trans ((h_step_hyp_58940 i₀ hi₀').2.2.1 a₀)
  have h_inj_hyp_126 : Function.Injective (Prod.fst ∘ p) := by
    intro m m' hmm
    by_contra coeff_ne_zero_of_val_lem
    have hne' : (pt m : M) ≠ pt m' := fun h => coeff_ne_zero_of_val_lem (pt.injective (Subtype.ext h))
    exact ((h_step_hyp_58940 _ (hgd (pt m).2)).2.2.2 _ (hgd (pt m').2)).1 hne' hmm
  obtain ⟨CombinatoricsGraphNs194, h_eq_hyp_934⟩ : ∃ CombinatoricsGraphNs194 : ℕ, CombinatoricsGraphNs194 = genus F K ^ 2 * n + 2 * genus F K + 1 := ⟨_, rfl⟩
  have h1 : (1 : ℝ) ≤ CombinatoricsGraphNs194 := by
    rw [h_eq_hyp_934]
    exact_mod_cast Nat.le_add_left 1 _
  have hh : ∀ m, ht (p m).1 ≤ CombinatoricsGraphNs194 * (1 + B) ∧ ht (p m).2 ≤ CombinatoricsGraphNs194 * (1 + B) := by
    intro m
    have hi := hgd (pt m).2
    have hy := sum_le_lem_108 (genus F K) n e he B hB
      (z.val (MatrixLinearNs108 P j o a₀ a₁ i₀) / z.val (MatrixLinearNs108 P j o a₀ a₁ (pt m)))
      (fun a => z.val (artin_galois_eq_lem_56 P j o a₀ (eqv a) (pt m))) ((h_step_hyp_58940 i₀ hi₀').2.2.2 _ hi).2
      (fun a => (h_step_hyp_58940 _ hi).2.2.1 _)
    rw [← h_eq_hyp_934] at hy
    refine ⟨?_, hy⟩
    calc ht (p m).1 ≤ B := (h_step_hyp_58940 _ hi).2.2.1 a₁
      _ ≤ CombinatoricsGraphNs194 * (1 + B) := by nlinarith
  obtain ⟨c, N, hc0, hN, h_eq_hyp_7622⟩ := matrix_linear_exists_of_inj_lem_2 PolynomialRingsNs1066 core_arithmetic_eq_lem_17954 artinGaloisDef_1116 n hM hP hD p h_inj_hyp_126
    (fun m => h_exists_hyp_20 _ (hgd (pt m).2)) (CombinatoricsGraphNs194 * (1 + B)) (by positivity) hh
  refine ⟨C (C c) * PolynomialRingsNs1066, core_arithmetic_eq_lem_17954, artinGaloisDef_1116, MatrixLinearHomogeneousNs.matrix_linear_prop_lem_2596 hM hc0,
    MatrixLinearHomogeneousNs.coeff_nat_deg_eq_lem_4 hD c, ?_⟩
  have hconst' : ((N * N ^ N * (N * (2 * n * CombinatoricsGraphNs194) + 1) : ℕ) : ℝ) ≤ G' (genus F K) := by
    rw [h_eq_hyp_934]
    exact_mod_cast hconst N hN
  have hdiff : ((N * N ^ N * (N * (2 * n * CombinatoricsGraphNs194) + 1) : ℕ) : ℝ) * (1 + B) -
      N * ((N : ℝ) ^ N * (N * (2 * n * (CombinatoricsGraphNs194 * (1 + B))) + 1)) = N * (N : ℝ) ^ N * B := by
    push_cast
    ring
  have hpos : 0 ≤ (N : ℝ) * (N : ℝ) ^ N * B := by positivity
  calc height_2 (C (C c) * PolynomialRingsNs1066) ≤ N * ((N : ℝ) ^ N * (N * (2 * n * (CombinatoricsGraphNs194 * (1 + B))) + 1)) := h_eq_hyp_7622
    _ ≤ ((N * N ^ N * (N * (2 * n * CombinatoricsGraphNs194) + 1) : ℕ) : ℝ) * (1 + B) := by linarith
    _ ≤ G' (genus F K) * (1 + B) := by gcongr

end Corollaries.Curves
