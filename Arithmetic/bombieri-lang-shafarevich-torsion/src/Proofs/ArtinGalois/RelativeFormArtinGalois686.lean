module
public import Proofs.ArtinGalois.ArtinGaloisNs2850ArtinGalois236
public import Proofs.ArtinGalois.ArtinGaloisNs2850ArtinGaloisIff
public import Proofs.ArtinGalois.ArtinGaloisNs2850ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs2850ArtinGalois2354

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.RelativeForm
open Arithmetic2.AbelianHeights.Neron Arithmetic2.AbelianHeights.Dual Arithmetic2.AbelianHeights.CoreArithmeticNs2408 NumberField Polynomial IntermediateField ArtinGaloisNs2850
open scoped NNReal ENNReal
theorem ArtinGaloisNs2850.artin_galois_prop_lem_686 (hk : CoreArithmeticStruct526) (h_step_hyp_12012 : PolynomialRingsNs1502) (h_step_hyp_10822 : WittSubspaceNs896) (InfPlacePrimeCardStruct : SchemesCurvesNs258)
    (h_step_hyp_56518 : IsArtinGaloisExistsPred318) (h_step_hyp_56208 : IsArtinGaloisEqPred1042) (h_step_hyp_12104 : IsArtinGaloisExistsPred534) (hAdd : IsArtinGaloisNeZeroPred26) [Algebra ArtinGaloisStruct462 ℂ]
    {K : Ground} [NumberField K] {A : AbelianVariety K} {L : Ground} [NumberField L] {W ι : Type} [AddCommGroup W]
    [Fintype ι] {G δ n : ℕ} (𝒞 : CombinatoricsGraphNs30 A L W ι G δ n) {g : ℕ} {φ : A.SchemesCurvesStruct8} {x : Fin g → A.SchemesCurvesStruct8}
    {F : Type} [Field F] [Algebra ArtinGaloisStruct462 F] {ψ : A.SchemesCurvesStruct8 →+* F} {s : ArtinGaloisDefsNs6}
    (hψ : SchemesCurvesNs520 (algebraMap K ArtinGaloisStruct462) ψ) (hx : LinearRecurrenceNs4 K x) (hT : IsArtinGaloisExistsPred164 A φ x) (w : Valuation ℂ ℝ≥0)
    (b : W) (χ : A.SchemesCurvesStruct8 →+* ℂ) (E : Fin G → Derivation ArtinGaloisStruct462 ℂ ℂ) (hb : 𝒞.p b (𝒞.f none) ≠ 0)
    (hu : AlgebraicIndependent ArtinGaloisStruct462 (ncard_supp_eq_zero_of_lin_indep_lem 𝒞.p 𝒞.f b)) (hχ : IsArtinGaloisPropPred76 (𝒞.down b) χ)
    (hw : ∀ c, w (algebraMap ArtinGaloisStruct462 ℂ c) = s.v c)
    (hwu : ∀ y, IsMvpolyPolyExistsPred264 (ncard_supp_eq_zero_of_lin_indep_lem 𝒞.p 𝒞.f b) y → ∃ c, w y = s.v c)
    (hn : ∀ i, s.v n * w (artin_galois_eq_lem_56 𝒞.p 𝒞.f b i) ≤ 1)
    (hE : ∀ i j, E i (ncard_supp_eq_zero_of_lin_indep_lem 𝒞.p 𝒞.f b j) = if i = j then 1 else 0)
    (v : Valuation F ℝ≥0) (t : ℝ≥0) (hN : IsArtinGaloisExistsPred332 s v (sum_eq_lem_32 ArtinGaloisStruct462 (ψ φ) (ψ ∘ x)) t) :
    s.v n ^ (4 * g) * t ≤ Finset.univ.sup fun I : Fin g → Fin G => w (value_2 φ x χ (E ∘ I)) := by
  classical
  set u := ncard_supp_eq_zero_of_lin_indep_lem 𝒞.p 𝒞.f b with h_step_hyp_27284
  obtain ⟨⟨T, ψ', h_mem_hyp_1064, sumDef_264, h_step_hyp_7030⟩, -⟩ := (hk.core_arithmetic_eq_lem_4258 F s v g).2 _ t hN
  have hbase : ∀ (M : IntermediateField ArtinGaloisStruct462 ℂ) e, ArtinGaloisStruct12 L e ∈ M := fun M e => M.algebraMap_mem _
  set matrixDetMatrixDef_18 : IntermediateField ArtinGaloisStruct462 ℂ := adjoin ArtinGaloisStruct462 (Set.range fun e : ι × ι => 𝒞.p b e.1 / 𝒞.p b e.2) with h_step_hyp_18248
  have h_step_hyp_42126 : Countable matrixDetMatrixDef_18 := artin_galois_prop_lem_2266 _
  have h_mem_hyp_3328 : ∀ y ∈ matrixDetMatrixDef_18, IsMvpolyPolyExistsPred264 u y := artin_galois_mem_lem_1210 𝒞 hb hu
  have h_mem_hyp_172 : ∀ i j, 𝒞.p b i / 𝒞.p b j ∈ matrixDetMatrixDef_18 := fun i j => subset_adjoin _ _ ⟨(i, j), rfl⟩
  have h_mem_hyp_3368 : ∀ i, u i ∈ matrixDetMatrixDef_18 := fun i => h_mem_hyp_172 _ _
  have h_mem_hyp_1426 : ∀ y, χ y ∈ matrixDetMatrixDef_18 := fun y =>
    ((h_step_hyp_56518 K A L W ι G δ n 𝒞).1 matrixDetMatrixDef_18.toSubfield h_step_hyp_42126 (fun e => hbase matrixDetMatrixDef_18 e)).1 b χ hχ (fun i j => h_mem_hyp_172 i j) y
  obtain ⟨a, w', h_step_hyp_25766, h_step_hyp_21632, h_eq_hyp_6678⟩ := h_step_hyp_12104 F s v g T matrixDetMatrixDef_18 w h_mem_hyp_1064 h_step_hyp_42126 hw fun y hy => hwu y (h_mem_hyp_3328 y hy)
  set h_step_hyp_36834 : A.SchemesCurvesStruct8 →+* ℂ := (a : F →+* ℂ).comp ψ with h_step_hyp_54714
  have h_step_hyp_36262 : h_step_hyp_36834.comp (algebraMap K A.SchemesCurvesStruct8) = ArtinGaloisStruct12 K := by
    rw [h_step_hyp_54714, RingHom.comp_assoc, hψ.1, ← RingHom.comp_assoc, AlgHom.comp_algebraMap]
  obtain ⟨ArtinGaloisNs1868, hPa, -⟩ := (hk.core_arithmetic_eq_lem_4442 K ℂ A (ArtinGaloisStruct12 K)).1 h_step_hyp_36834 h_step_hyp_36262
  set c := b - 𝒞.up ArtinGaloisNs1868 with hc
  have hdc : 𝒞.down c = 𝒞.down b - ArtinGaloisNs1868 := by rw [hc, map_sub, 𝒞.down_up]
  set MatrixLinearNs2072 : IntermediateField ArtinGaloisStruct462 ℂ := adjoin ArtinGaloisStruct462 (Set.range fun e : ι × ι => 𝒞.p c e.1 / 𝒞.p c e.2) with hBc
  have h_step_hyp_60846 : Countable MatrixLinearNs2072 := artin_galois_prop_lem_2266 _
  have h_mem_hyp_2084 : ∀ i j, 𝒞.p c i / 𝒞.p c j ∈ MatrixLinearNs2072 := fun i j => subset_adjoin _ _ ⟨(i, j), rfl⟩
  have h_step_hyp_63316 : ∀ y, IsMvpolyPolyExistsPred264 (a ∘ T) (h_step_hyp_36834 y) := fun y => artin_galois_prop_lem_1824 h_mem_hyp_1064.frame.basis a (ψ y)
  obtain ⟨h_step_hyp_14002, h_step_hyp_42842⟩ := artin_galois_prop_lem_1214 hx h_step_hyp_36834 h_step_hyp_36262
  have h_step_hyp_1102 : AlgebraicIndependent ArtinGaloisStruct462 (Sum.elim u (a ∘ T)) := artin_galois_prop_lem_226 hu matrixDetMatrixDef_18 h_mem_hyp_3368 h_step_hyp_25766
  have h_step_hyp_25182 : AlgebraicIndependent matrixDetMatrixDef_18 (h_step_hyp_36834 ∘ x) :=
    (h_step_hyp_10822 (Fin G) (Fin g) u (a ∘ T) matrixDetMatrixDef_18 h_step_hyp_1102).1 h_mem_hyp_3328 (Fin g) (h_step_hyp_36834 ∘ x) h_step_hyp_14002 fun j => h_step_hyp_63316 (x j)
  have h_step_hyp_948 : AlgebraicIndependent ArtinGaloisStruct462 (Sum.elim u (h_step_hyp_36834 ∘ x)) := artin_galois_prop_lem_226 hu matrixDetMatrixDef_18 h_mem_hyp_3368 h_step_hyp_25182
  have log_height_finrank_le_lem_62 : ∀ (t : Fin g → ℂ), (∀ y, IsMvpolyPolyExistsPred264 t (h_step_hyp_36834 y)) →
      ∀ i, IsAlgebraic (adjoin MatrixLinearNs2072 (Set.range t)) (u i) := by
    intro t ht i
    have h_eq_hyp_7730 := (h_step_hyp_56518 K A L W ι G δ n 𝒞).1 (IsArtinGaloisIffPred108 MatrixLinearNs2072 t) (artin_galois_prop_lem_1738 MatrixLinearNs2072 t)
      fun e => artin_galois_mem_lem_764 t (hbase MatrixLinearNs2072 e)
    have mvpoly_poly_ideal_exists_lem_42 : WittSubspaceNs60 𝒞.p (IsArtinGaloisIffPred108 MatrixLinearNs2072 t) (𝒞.up ArtinGaloisNs1868) :=
      h_eq_hyp_7730.2.1 ArtinGaloisNs1868 h_step_hyp_36834 hPa fun y => artin_galois_mem_lem_436 MatrixLinearNs2072 (ht y)
    have hcM : WittSubspaceNs60 𝒞.p (IsArtinGaloisIffPred108 MatrixLinearNs2072 t) c := fun i j => artin_galois_mem_lem_764 t (h_mem_hyp_2084 i j)
    have h_step_hyp_49306 : WittSubspaceNs60 𝒞.p (IsArtinGaloisIffPred108 MatrixLinearNs2072 t) b := by
      have h := h_eq_hyp_7730.2.2 _ _ mvpoly_poly_ideal_exists_lem_42 (h_eq_hyp_7730.2.2 _ _ (h_eq_hyp_7730.2.2 _ _ hcM hcM) hcM)
      rwa [show 𝒞.up ArtinGaloisNs1868 - ((c - c) - c) = b by rw [hc]; abel] at h
    exact artin_galois_iff_lem_164.1 (h_step_hyp_49306 _ _)
  have hdim : ∀ z : Option (Fin G) → MatrixLinearNs2072, ¬AlgebraicIndependent ArtinGaloisStruct462 z := h_step_hyp_56208 W ι 𝒞.p G c 𝒞.dependent
  have h_step_hyp_6746 : AlgebraicIndependent MatrixLinearNs2072 (a ∘ T) := (h_step_hyp_10822 (Fin G) (Fin g) u (a ∘ T) MatrixLinearNs2072 h_step_hyp_1102).2 hdim (log_height_finrank_le_lem_62 _ h_step_hyp_63316)
  have h_step_hyp_56426 : AlgebraicIndependent MatrixLinearNs2072 (h_step_hyp_36834 ∘ x) :=
    (h_step_hyp_10822 (Fin G) (Fin g) u (h_step_hyp_36834 ∘ x) MatrixLinearNs2072 h_step_hyp_948).2 hdim (log_height_finrank_le_lem_62 _ h_step_hyp_42842)
  have hD : ∀ k : Fin g, ∃ D : Derivation ArtinGaloisStruct462 ℂ ℂ, (∀ y ∈ MatrixLinearNs2072, D y = 0) ∧
      ∀ j, D ((a ∘ T) j) = if k = j then 1 else 0 := fun k => (h_step_hyp_12012 (Fin g) (a ∘ T)).1 MatrixLinearNs2072 _ h_step_hyp_6746
  choose D h_step_hyp_3686 h_step_hyp_27566 using hD
  obtain ⟨h_eq_hyp_1096, h_step_hyp_57550, h_step_hyp_39796⟩ := hT.1 ArtinGaloisNs1868 h_step_hyp_36834 hPa
  have h_step_hyp_23262 : h_eq_hyp_1096.comp (algebraMap K A.SchemesCurvesStruct8) = ArtinGaloisStruct12 K := ((hk.core_arithmetic_eq_lem_4442 K ℂ A (ArtinGaloisStruct12 K)).2.1 _ _ h_step_hyp_57550).1
  have h_step_hyp_3498 : ∀ y, IsMvpolyPolyExistsPred264 (a ∘ T) (h_eq_hyp_1096 y) := fun y => artin_galois_iff_lem_304.1 <|
    (adjoin_le_iff.2 (by rintro _ ⟨z, rfl⟩; exact artin_galois_iff_lem_304.2 (h_step_hyp_63316 z))) (h_step_hyp_39796 y)
  have h_step_hyp_61600 : AlgebraicIndependent matrixDetMatrixDef_18 (h_eq_hyp_1096 ∘ x) := (h_step_hyp_10822 (Fin G) (Fin g) u (a ∘ T) matrixDetMatrixDef_18 h_step_hyp_1102).1 h_mem_hyp_3328 (Fin g) (h_eq_hyp_1096 ∘ x)
    (artin_galois_prop_lem_1214 hx h_eq_hyp_1096 h_step_hyp_23262).1 fun j => h_step_hyp_3498 (x j)
  obtain ⟨h_step_hyp_43366, h_step_hyp_47580, -, -⟩ := hT.2 (-ArtinGaloisNs1868) (𝒞.down b) h_eq_hyp_1096 χ matrixDetMatrixDef_18 h_step_hyp_57550 hχ h_mem_hyp_1426 h_step_hyp_61600
  have h_step_hyp_54700 : IsArtinGaloisPropPred76 (𝒞.down c) h_step_hyp_43366 := by rw [hdc, sub_eq_neg_add]; exact h_step_hyp_47580
  have h_mem_hyp_348 : ∀ y, h_step_hyp_43366 y ∈ MatrixLinearNs2072 := fun y =>
    ((h_step_hyp_56518 K A L W ι G δ n 𝒞).1 MatrixLinearNs2072.toSubfield h_step_hyp_60846 (fun e => hbase MatrixLinearNs2072 e)).1 c h_step_hyp_43366 h_step_hyp_54700 (fun i j => h_mem_hyp_2084 i j) y
  obtain ⟨ζ, hζ, -, h_step_hyp_47382⟩ := hT.2 ArtinGaloisNs1868 (𝒞.down c) h_step_hyp_36834 h_step_hyp_43366 MatrixLinearNs2072 hPa h_step_hyp_54700 h_mem_hyp_348 h_step_hyp_56426
  have h_step_hyp_6234 : ζ = χ := by
    rw [show ArtinGaloisNs1868 + 𝒞.down c = 𝒞.down b by rw [hdc]; abel] at hζ
    exact ((hk.core_arithmetic_eq_lem_4442 K ℂ A (ArtinGaloisStruct12 K)).2.1 _ _ hχ).2 ζ hζ
  have h_step_hyp_63322 := h_step_hyp_47382 D fun k y => h_step_hyp_3686 k _ (h_mem_hyp_348 y)
  rw [h_step_hyp_6234] at h_step_hyp_63322
  have h_eq_hyp_5626 := ((InfPlacePrimeCardStruct ArtinGaloisStruct462 F g (ψ φ) (ψ ∘ x) (a : F →+* ℂ) D w' 1).1 fun k e => by simp).1 ψ' T sumDef_264
  have diff_det_eq_of_matrix_lem_6 : value_2 ψ' T (a : F →+* ℂ) D = a ψ' := by
    have h1 : (Matrix.of fun k j => D k (a (T j))) = 1 := by
      ext k j
      simpa [Matrix.one_apply] using h_step_hyp_27566 k j
    simp [value_2, h1]
  have h_step_hyp_45230 : w' (value_2 φ x χ D) = t := by
    have h : value_2 φ x h_step_hyp_36834 D = a ψ' := h_eq_hyp_5626.trans diff_det_eq_of_matrix_lem_6
    rcases h_step_hyp_63322 with h' | h' <;> rw [h', h] <;> simp [h_step_hyp_21632, h_step_hyp_7030]
  have artin_galois_eq_lem_4258 : s.v n ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 𝒞.ne)
  have h_step_hyp_46706 : w' (n : ℂ) = s.v n := by
    rw [← map_natCast (algebraMap ArtinGaloisStruct462 ℂ) n, h_eq_hyp_6678 _ (matrixDetMatrixDef_18.algebraMap_mem _), hw]
  have h3 : ∀ i, w' n * w' (𝒞.p b i) ≤ w' (𝒞.p b (𝒞.f none)) := by
    intro i
    have hr : 𝒞.p b i = artin_galois_eq_lem_56 𝒞.p 𝒞.f b i * 𝒞.p b (𝒞.f none) := (div_mul_cancel₀ _ hb).symm
    rw [hr, map_mul, ← mul_assoc, h_step_hyp_46706, h_eq_hyp_6678 (artin_galois_eq_lem_56 𝒞.p 𝒞.f b i) (h_mem_hyp_172 i _)]
    calc s.v n * w (artin_galois_eq_lem_56 𝒞.p 𝒞.f b i) * w' (𝒞.p b (𝒞.f none)) ≤ 1 * w' (𝒞.p b (𝒞.f none)) := by
          gcongr; exact hn i
      _ = _ := one_mul _
  set MatrixLinearNs1932 : Subfield ℂ := (a : F →+* ℂ).fieldRange ⊓ IsArtinGaloisIffPred108 matrixDetMatrixDef_18 (a ∘ T) with h_step_hyp_42998
  have h_step_hyp_54548 : Countable MatrixLinearNs1932 := by
    have := artin_galois_prop_lem_1738 matrixDetMatrixDef_18 (a ∘ T)
    exact Function.Injective.countable (f := fun z : MatrixLinearNs1932 => (⟨z.1, (Subfield.mem_inf.1 z.2).2⟩ : IsArtinGaloisIffPred108 matrixDetMatrixDef_18 (a ∘ T)))
      fun z z' h => Subtype.ext (by simpa using congrArg Subtype.val h)
  have h_eq_hyp_5066 := ((h_step_hyp_56518 K A L W ι G δ n 𝒞).1 MatrixLinearNs1932 h_step_hyp_54548 fun e => Subfield.mem_inf.2
    ⟨⟨algebraMap ArtinGaloisStruct462 F (algebraMap L ArtinGaloisStruct462 e), by simp⟩, artin_galois_mem_lem_764 _ (hbase matrixDetMatrixDef_18 e)⟩).2.1 ArtinGaloisNs1868 h_step_hyp_36834 hPa
    fun y => Subfield.mem_inf.2 ⟨⟨ψ y, rfl⟩, artin_galois_mem_lem_436 matrixDetMatrixDef_18 (h_step_hyp_63316 y)⟩
  have hsum : 𝒞.up ArtinGaloisNs1868 + c = b := by rw [hc]; abel
  have matrix_linear_le_lem_250 : ∀ k i, w' n ^ 4 * w' (D k (u i)) ≤ 1 := by
    intro k i
    have h := hAdd W ι 𝒞.p n (𝒞.up ArtinGaloisNs1868) c (𝒞.f none) w' (D k) 𝒞.schemes_curves_eq_lem_3618 𝒞.ne (𝒞.combinatorics_graph_ne_zero_lem_304 _) (𝒞.combinatorics_graph_ne_zero_lem_304 _)
      (fun i j hij => by
        obtain ⟨y, hy⟩ := (Subfield.mem_inf.1 (h_eq_hyp_5066 i j)).1
        rw [← hy] at hij ⊢
        refine artin_galois_le_lem_3804 h_mem_hyp_1064.frame a w' h_step_hyp_21632 (D k) (fun j => ?_) y (by simpa [h_step_hyp_21632] using hij)
        rw [show a (T j) = (a ∘ T) j from rfl, h_step_hyp_27566 k j]
        split_ifs <;> simp)
      (fun i j => h_step_hyp_3686 k _ (h_mem_hyp_2084 i j)) (by rw [hsum]; exact h3) (𝒞.f (some i))
    rw [hsum] at h
    exact h
  set β : ℝ≥0 := (s.v n ^ 4)⁻¹ with hβ
  have hcc : ∀ k i, w' (D k (u i)) ≤ β := by
    intro k i
    have h := matrix_linear_le_lem_250 k i
    rw [h_step_hyp_46706] at h
    rw [hβ, NNReal.le_inv_iff_mul_le (pow_ne_zero _ artin_galois_eq_lem_4258), mul_comm]
    exact h
  have hchain : ∀ k j, D k (χ (x j)) = ∑ i, D k (u i) * E i (χ (x j)) := by
    intro k j
    have h0 := ((h_step_hyp_12012 (Fin G) u).2 (D k - ∑ i, D k (u i) • E i) _ (h_mem_hyp_3328 _ (h_mem_hyp_1426 (x j)))).1 fun j' => by
      simp [hE, Finset.sum_ite_eq']
    simpa [sub_eq_zero] using h0
  have h_eq_hyp_4320 := (InfPlacePrimeCardStruct K A.SchemesCurvesStruct8 g φ x χ D w' β).2 G E (fun k i => D k (u i)) hcc hchain
  have h_step_hyp_5790 : ∀ i y, E i (χ y) ∈ matrixDetMatrixDef_18 := fun i y =>
    ((h_step_hyp_12012 (Fin G) u).2 (E i) (χ y) (h_mem_hyp_3328 _ (h_mem_hyp_1426 y))).2 matrixDetMatrixDef_18
      (fun j => ⟨h_mem_hyp_3368 j, by rw [hE]; split_ifs; exacts [one_mem _, zero_mem _]⟩) (h_mem_hyp_1426 y)
  have h_step_hyp_46702 : ∀ I : Fin g → Fin G, value_2 φ x χ (E ∘ I) ∈ matrixDetMatrixDef_18 := by
    intro I
    refine mul_mem (h_mem_hyp_1426 φ) ?_
    have h : (Matrix.of fun k j => (E ∘ I) k (χ (x j))) =
        (algebraMap matrixDetMatrixDef_18 ℂ).mapMatrix (Matrix.of fun k j => (⟨_, h_step_hyp_5790 (I k) (x j)⟩ : matrixDetMatrixDef_18)) := by
      ext; rfl
    rw [h, ← RingHom.map_det]
    exact SetLike.coe_mem _
  have hsup : (Finset.univ.sup fun I : Fin g → Fin G => w' (value_2 φ x χ (E ∘ I))) =
      Finset.univ.sup fun I : Fin g → Fin G => w (value_2 φ x χ (E ∘ I)) :=
    Finset.sup_congr rfl fun I _ => h_eq_hyp_6678 _ (h_step_hyp_46702 I)
  rw [h_step_hyp_45230, hsup] at h_eq_hyp_4320
  calc s.v n ^ (4 * g) * t ≤ s.v n ^ (4 * g) * (β ^ g * _) := by gcongr
    _ = _ := by rw [← mul_assoc, hβ, inv_pow, ← pow_mul, mul_inv_cancel₀ (pow_ne_zero _ artin_galois_eq_lem_4258), one_mul]

theorem artin_galois_prop_lem_2020 : CoreArithmeticStruct526 → PolynomialRingsNs1502 → WittSubspaceNs896 → SchemesCurvesNs258 → IsArtinGaloisExistsPred318 → IsArtinGaloisEqPred1042 → IsArtinGaloisExistsPred534 →
    IsArtinGaloisNeZeroPred26 → Tangent2 := by
  intro hk h_step_hyp_12012 h_step_hyp_10822 InfPlacePrimeCardStruct h_step_hyp_56518 h_step_hyp_56208 h_step_hyp_12104 hAdd
  unfold Tangent2 IsArtinGaloisPropPred16 IsArtinGaloisPropPred80
  intro _ K _ A L _ W ι _ _ G δ n 𝒞 g φ x F _ _ ψ s hψ hx hT w b χ E hb hu hχ hw hwu hn hE
  rw [artinGaloisDef_1520, ENNReal.mul_iSup]
  refine iSup_le fun v => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun t => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hN => ?_
  exact_mod_cast ArtinGaloisNs2850.artin_galois_prop_lem_686 hk h_step_hyp_12012 h_step_hyp_10822 InfPlacePrimeCardStruct h_step_hyp_56518 h_step_hyp_56208 h_step_hyp_12104 hAdd 𝒞 hψ hx hT w b χ E hb hu hχ hw hwu hn hE v t hN

end Arithmetic2.AbelianHeights.RelativeForm
