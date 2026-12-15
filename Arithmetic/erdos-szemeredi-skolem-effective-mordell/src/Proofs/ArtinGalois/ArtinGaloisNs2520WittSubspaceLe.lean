module
public import Proofs.ArtinGalois.CurvesArtinGaloisKernel
public import Proofs.ArtinGalois.CurvesCardStruct24
import Proofs.CoreArithmetic.CoreArithmeticNs3814CoreArithmeticEq

@[expose] public section

noncomputable section
namespace Corollaries.Curves.ArtinGaloisNs2520
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128 Corollaries.Curves Finset

def IsWittSubspaceLePred62 (I : ℕ) : ℕ := (I + 10) ^ 10

theorem mvpoly_poly_le_lem_70 (hB : CombinatoricsGraphNs518) {σ τ : Type} :
    (∀ {g g' : ℕ} {p : MvPolynomial σ ℤ}, g ≤ g' → Bounded2 g p → Bounded2 g' p) ∧
    (∀ {g : ℕ}, Bounded2 g (0 : MvPolynomial σ ℤ)) ∧ (∀ i : σ, Bounded2 1 (MvPolynomial.X i : MvPolynomial σ ℤ)) ∧
    (∀ {g : ℕ}, 1 ≤ g → Bounded2 g (1 : MvPolynomial σ ℤ)) ∧
    (∀ {g : ℕ} {p : MvPolynomial σ ℤ}, Bounded2 g p → Bounded2 g (-p)) ∧
    (∀ {g : ℕ} {p q : MvPolynomial σ ℤ}, Bounded2 g p → Bounded2 g q → Bounded2 (g + 1) (p + q)) ∧
    (∀ {g g' : ℕ} {p q : MvPolynomial σ ℤ}, Bounded2 g p → Bounded2 g' q → Bounded2 (g + g') (p * q)) ∧
    (∀ {g : ℕ} {p : MvPolynomial σ ℤ}, Bounded2 g p → ∀ f : σ → τ, Bounded2 g (MvPolynomial.rename f p)) := by
  refine ⟨fun hg h => (hB σ τ _ _ _ 0).1 hg h, (hB σ τ _ 0 0 0).2.1, (hB σ τ 0 0 0 0).2.2.1,
    fun hg => ?_, fun h => (hB σ τ _ 0 _ 0).2.2.2.2.1 h, fun hp hq => (hB σ τ _ 0 _ _).2.2.2.2.2.1 hp hq,
    fun hp hq => (hB σ τ _ _ _ _).2.2.2.2.2.2.1 hp hq, fun h f => (hB σ τ _ 0 _ 0).2.2.2.2.2.2.2.2.2.1 h f⟩
  rw [← MvPolynomial.C_1]
  exact (hB σ τ _ 0 0 0).2.2.2.1 1 (Nat.one_le_two_pow.trans (Nat.pow_le_pow_right (by norm_num) (Nat.zero_le _)))

theorem artin_galois_prop_of_mvpoly_poly_lem_220 {τ L : Type} [CommRing L] {g : ℕ} (w : τ → L) {u : L}
    (a b : MvPolynomial τ ℤ) (ha : Bounded2 g a) (hb : Bounded2 g b) (polynomial_rings_eq_lem_496 : MvPolynomial.aeval w b ≠ 0)
    (hab : MvPolynomial.aeval w b * u = MvPolynomial.aeval w a) : QuotOfSize g w u :=
  ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hab⟩

theorem artin_galois_prop_lem_1408 (hB : CombinatoricsGraphNs518) {τ τ' L : Type} [CommRing L] {g : ℕ} (w : τ → L)
    (w' : τ' → L) (f : τ' → τ) (hf : ∀ p, w' p = w (f p)) {u : L} (h : QuotOfSize g w' u) : QuotOfSize g w u := by
  obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hab⟩ := h
  have hw : w ∘ f = w' := funext fun p => (hf p).symm
  refine ⟨MvPolynomial.rename f a, MvPolynomial.rename f b, (mvpoly_poly_le_lem_70 hB (τ := τ)).2.2.2.2.2.2.2 ha f,
    (mvpoly_poly_le_lem_70 hB (τ := τ)).2.2.2.2.2.2.2 hb f, ?_, ?_⟩
  · rwa [MvPolynomial.aeval_rename, hw]
  · rwa [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename, hw]

theorem artin_galois_prop_lem_1126 (hB : CombinatoricsGraphNs518) {τ L : Type} [CommRing L] {g g' : ℕ} (hg : g ≤ g') (w : τ → L)
    {u : L} (h : QuotOfSize g w u) : QuotOfSize g' w u := by
  obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hab⟩ := h
  exact ⟨a, b, (mvpoly_poly_le_lem_70 hB (τ := τ)).1 hg ha, (mvpoly_poly_le_lem_70 hB (τ := τ)).1 hg hb, polynomial_rings_eq_lem_496, hab⟩

theorem artin_galois_prop_lem_2864 (hB : CombinatoricsGraphNs518) {τ L : Type} [CommRing L] [Nontrivial L] (w : τ → L)
    (p p' : τ) : QuotOfSize 2 w (w p) ∧ QuotOfSize 2 w (w p - w p') ∧ QuotOfSize 2 w 1 := by
  obtain ⟨hmono, -, hX, h1, hneg, matrix_linear_le_lem_250, -, -⟩ := mvpoly_poly_le_lem_70 hB (σ := τ) (τ := τ)
  have h12 : Bounded2 2 (1 : MvPolynomial τ ℤ) := h1 (by norm_num)
  have polynomial_rings_eq_lem_496 : MvPolynomial.aeval w (1 : MvPolynomial τ ℤ) ≠ 0 := by simp
  refine ⟨⟨MvPolynomial.X p, 1, hmono (by norm_num) (hX p), h12, polynomial_rings_eq_lem_496, by simp⟩,
    ⟨MvPolynomial.X p + -MvPolynomial.X p', 1, matrix_linear_le_lem_250 (hX p) (hneg (hX p')), h12, polynomial_rings_eq_lem_496, ?_⟩,
    ⟨1, 1, h12, h12, polynomial_rings_eq_lem_496, by simp⟩⟩
  simp [sub_eq_add_neg]

theorem artin_galois_prop_of_matrix_det_lem_12 (hB : CombinatoricsGraphNs518) {k K : Type} [Field k] [Field K] [Algebra k K]
    {𝓑 : CombinatoricsGraphNs10 k K} {M : Type} [DecidableEq M] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)) (j : 𝓑.WittSubspaceNs16 ↪ M) (o : M)
    (a₀ a₁ : 𝓑.WittSubspaceNs16) {n : ℕ} (Φ : Fin n → K) (schemesCurvesDef_504 h_step_hyp_31836 : 𝓑.WittSubspaceNs16 → Fin n) (hs : ∀ b, Φ (schemesCurvesDef_504 b) = 𝓑.s b)
    (hd : ∀ b, Φ (h_step_hyp_31836 b) = 𝓑.D (𝓑.s b)) (ho : o ∉ Set.range j)
    (diff_det_eq_of_matrix_lem_6 : (Matrix.of fun b c => suppCoeffDef P (.inr (j c)) b).det ≠ 0)
    (h_step_hyp_42908 : ∀ a, ∀ i ∉ Set.range j, combinatoricsGraphDef_376 P j a i ≠ 0) :
    QuotOfSize (IsWittSubspaceLePred62 (Fintype.card 𝓑.WittSubspaceNs16)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2))
        (Matrix.of fun b c => suppCoeffDef P (.inr (j c)) b).det ∧
      (∀ a, ∀ i ∉ Set.range j, QuotOfSize (IsWittSubspaceLePred62 (Fintype.card 𝓑.WittSubspaceNs16))
        (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) (combinatoricsGraphDef_376 P j a i)) ∧
      ∀ i ∉ insert o (Set.range j),
        QuotOfSize (IsWittSubspaceLePred62 (Fintype.card 𝓑.WittSubspaceNs16)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2))
          (artin_galois_eq_lem_56 P j o a₀ a₁ i) ∧
        QuotOfSize (IsWittSubspaceLePred62 (Fintype.card 𝓑.WittSubspaceNs16)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2))
          (P.pd (.inr i) (artin_galois_eq_lem_56 P j o a₀ a₁ i)) ∧
        QuotOfSize (IsWittSubspaceLePred62 (Fintype.card 𝓑.WittSubspaceNs16)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2))
          (MatrixLinearNs108 P j o a₀ a₁ i) := by
  classical
  set w : M × Fin n → P.L := fun p => P.x (.inr p.1) (Φ p.2) with hw
  obtain ⟨hmono, witt_subspace_eq_zero_lem_174, hX, h1, hneg, matrix_linear_le_lem_250, hmul, -⟩ := mvpoly_poly_le_lem_70 hB (σ := M × Fin n) (τ := M × Fin n)
  set I := Fintype.card 𝓑.WittSubspaceNs16 with hI
  let MX : Matrix 𝓑.WittSubspaceNs16 𝓑.WittSubspaceNs16 (MvPolynomial (M × Fin n) ℤ) :=
    Matrix.of fun b c => MvPolynomial.X (j c, schemesCurvesDef_504 b)
  set CombinatoricsGraphNs820 : Matrix 𝓑.WittSubspaceNs16 𝓑.WittSubspaceNs16 P.L := Matrix.of fun b c => suppCoeffDef P (.inr (j c)) b with h_step_hyp_61964
  let f : MvPolynomial (M × Fin n) ℤ →+* P.L := (MvPolynomial.aeval w).toRingHom
  have hfe : ∀ q, MvPolynomial.aeval w q = f q := fun q => rfl
  have hfX : ∀ p, f (MvPolynomial.X p) = w p := fun p => by simp [f]
  have hf : f.mapMatrix MX = CombinatoricsGraphNs820 := by
    ext b c
    simp [MX, CombinatoricsGraphNs820, hfX, hw, hs, suppCoeffDef]
  have h_det_hyp_14 : f MX.det = CombinatoricsGraphNs820.det := by rw [RingHom.map_det, hf]
  have h_step_hyp_1698 : ∀ a b, f (MX.adjugate a b) = CombinatoricsGraphNs820.adjugate a b := fun a b => by
    rw [← hf, ← RingHom.map_adjugate]
    rfl
  set D := CombinatoricsGraphNs820.det with hD
  have h_step_hyp_36800 : IsUnit D := isUnit_iff_ne_zero.2 diff_det_eq_of_matrix_lem_6
  have hdc : ∀ a b, D * matrixDef_28 P j a b = CombinatoricsGraphNs820.adjugate a b := by
    intro a b
    change D * CombinatoricsGraphNs820⁻¹ a b = _
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, Ring.mul_inverse_cancel _ h_step_hyp_36800, one_mul]
  let num : 𝓑.WittSubspaceNs16 → M → MvPolynomial (M × Fin n) ℤ :=
    fun a i => ∑ b, MX.adjugate a b * MvPolynomial.X (i, schemesCurvesDef_504 b)
  let h_mvpoly_poly_hyp_14 : 𝓑.WittSubspaceNs16 → M → MvPolynomial (M × Fin n) ℤ :=
    fun a i => ∑ b, MX.adjugate a b * MvPolynomial.X (i, h_step_hyp_31836 b)
  have hnum : ∀ a i, f (num a i) = D * combinatoricsGraphDef_376 P j a i := by
    intro a i
    simp only [num, map_sum, map_mul, h_step_hyp_1698, hfX, combinatoricsGraphDef_376, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_assoc, hdc]
    simp [hw, hs, suppCoeffDef]
  have h_step_hyp_47054 : ∀ a, ∀ i ∉ Set.range j, f (h_mvpoly_poly_hyp_14 a i) = D * P.pd (.inr i) (combinatoricsGraphDef_376 P j a i) := by
    intro a i hi
    rw [Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000.CoreArithmeticNs3814.sum_eq_lem_836 P j hi]
    simp only [h_mvpoly_poly_hyp_14, map_sum, map_mul, h_step_hyp_1698, hfX, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_assoc, hdc]
    simp [hw, hd]
  set A := I * (1 + I) with hA
  have hentry : ∀ b c, Bounded2 1 (MX b c) := fun b c => hX _
  have h_step_hyp_15946 : Bounded2 A MX.det := by
    have := (hB (M × Fin n) 𝓑.WittSubspaceNs16 1 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 MX hentry
    simpa [hA, hI, add_comm] using this
  have h_step_hyp_46524 : ∀ a b, Bounded2 A (MX.adjugate a b) := by
    intro a b
    rw [Matrix.adjugate_apply]
    have h_step_hyp_1538 : ∀ r c, Bounded2 1 ((MX.updateRow b (Pi.single a 1)) r c) := by
      intro r c
      rw [Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        · exact h1 le_rfl
        · exact witt_subspace_eq_zero_lem_174
      · exact hentry r c
    have := (hB (M × Fin n) 𝓑.WittSubspaceNs16 1 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ h_step_hyp_1538
    simpa [hA, hI, add_comm] using this
  set B := A + 1 + I with h_step_hyp_21066
  have h_sum_hyp_226 : ∀ (t : 𝓑.WittSubspaceNs16 → MvPolynomial (M × Fin n) ℤ), (∀ b, Bounded2 (A + 1) (t b)) →
      Bounded2 B (∑ b, t b) := by
    intro t ht
    have := ((hB (M × Fin n) 𝓑.WittSubspaceNs16 (A + 1) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ t
      fun b _ => ht b).1
    simpa [h_step_hyp_21066, hI] using this
  have h_step_hyp_42096 : ∀ a i, Bounded2 B (num a i) := fun a i => h_sum_hyp_226 _ fun b => hmul (h_step_hyp_46524 a b) (hX _)
  have h_step_hyp_3120 : ∀ a i, Bounded2 B (h_mvpoly_poly_hyp_14 a i) := fun a i => h_sum_hyp_226 _ fun b => hmul (h_step_hyp_46524 a b) (hX _)
  have h_det_hyp_80 : Bounded2 B MX.det := hmono (by omega) h_step_hyp_15946
  have hQ : 4 * B + 1 ≤ IsWittSubspaceLePred62 I := by
    have h3 : 4 * B + 1 ≤ (I + 10) ^ 3 := by
      simp only [h_step_hyp_21066, hA]
      ring_nf
      nlinarith [Nat.zero_le I]
    exact h3.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have mvpoly_poly_ideal_exists_lem_42 : ∀ {g : ℕ} {q : MvPolynomial (M × Fin n) ℤ}, g ≤ 4 * B + 1 → Bounded2 g q →
      Bounded2 (IsWittSubspaceLePred62 I) q := fun hg hq => hmono (hg.trans hQ) hq
  have h_eq_hyp_4486 : ∀ a, ∀ i ∉ Set.range j, f (num a i) ≠ 0 := fun a i hi => by
    rw [hnum]; exact mul_ne_zero diff_det_eq_of_matrix_lem_6 (h_step_hyp_42908 a i hi)
  refine ⟨artin_galois_prop_of_mvpoly_poly_lem_220 w MX.det 1 (mvpoly_poly_ideal_exists_lem_42 (by omega) h_det_hyp_80) (mvpoly_poly_ideal_exists_lem_42 (g := 1) (by omega) (h1 le_rfl))
      (by simp) (by simp only [hfe]; rw [h_det_hyp_14, map_one, one_mul]), fun a i hi => ?_, fun i hi => ?_⟩
  · exact artin_galois_prop_of_mvpoly_poly_lem_220 w (num a i) MX.det (mvpoly_poly_ideal_exists_lem_42 (by omega) (h_step_hyp_42096 a i)) (mvpoly_poly_ideal_exists_lem_42 (by omega) h_det_hyp_80)
      (by rw [hfe, h_det_hyp_14]; exact diff_det_eq_of_matrix_lem_6) (by simp only [hfe]; rw [h_det_hyp_14, hnum])
  have hij : i ∉ Set.range j := fun h => hi (Set.mem_insert_of_mem _ h)
  have h_le_hyp_2316 : o ≠ i := fun h => hi (h ▸ Set.mem_insert _ _)
  have h_eq_hyp_4516 := h_step_hyp_42908 a₀ i hij
  have h_eq_hyp_2006 := h_step_hyp_42908 a₁ i hij
  have h_eq_hyp_4172 := h_step_hyp_42908 a₀ o ho
  have h_eq_hyp_6984 := h_step_hyp_42908 a₁ o ho
  have polynomial_rings_eq_lem_5442 := Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000.CoreArithmeticNs3814.deriv_eq_of_mvpoly_poly_lem_192 P j a₀ a₁ hij h_le_hyp_2316 h_eq_hyp_4516 h_eq_hyp_4172 h_eq_hyp_6984
  have h_step_hyp_51458 : P.pd (.inr i) (artin_galois_eq_lem_56 P j o a₀ a₁ i) = MatrixLinearNs108 P j o a₀ a₁ i * combinatoricsGraphDef_376 P j a₀ i := by
    unfold Corollaries.Curves.MatrixLinearNs108
    rw [div_mul_cancel₀ _ h_eq_hyp_4516]
  set W := num a₀ i * h_mvpoly_poly_hyp_14 a₁ i + -(num a₁ i * h_mvpoly_poly_hyp_14 a₀ i) with hW
  have h_step_hyp_11080 : Bounded2 (B + B + 1) W := matrix_linear_le_lem_250 (hmul (h_step_hyp_42096 _ _) (h_step_hyp_3120 _ _)) (hneg (hmul (h_step_hyp_42096 _ _) (h_step_hyp_3120 _ _)))
  have h_eq_hyp_7034 : f W = D ^ 2 * (combinatoricsGraphDef_376 P j a₀ i * P.pd (.inr i) (combinatoricsGraphDef_376 P j a₁ i) -
      combinatoricsGraphDef_376 P j a₁ i * P.pd (.inr i) (combinatoricsGraphDef_376 P j a₀ i)) := by
    rw [hW, map_add, map_neg, map_mul, map_mul, hnum, hnum, h_step_hyp_47054 _ _ hij, h_step_hyp_47054 _ _ hij]
    ring
  have h_eq_hyp_490 := h_eq_hyp_4486 a₀ i hij
  have h_eq_hyp_6064 := h_eq_hyp_4486 a₁ o ho
  have h_eq_hyp_728 := h_eq_hyp_4486 a₁ i hij
  refine ⟨?_, ?_, ?_⟩
  · refine artin_galois_prop_of_mvpoly_poly_lem_220 w (num a₁ i * num a₀ o) (num a₁ o * num a₀ i)
      (mvpoly_poly_ideal_exists_lem_42 (by omega) (hmul (h_step_hyp_42096 _ _) (h_step_hyp_42096 _ _))) (mvpoly_poly_ideal_exists_lem_42 (by omega) (hmul (h_step_hyp_42096 _ _) (h_step_hyp_42096 _ _)))
      (by rw [hfe, map_mul]; exact mul_ne_zero h_eq_hyp_6064 h_eq_hyp_490) ?_
    simp only [hfe, map_mul, hnum]
    unfold artin_galois_eq_lem_56
    field_simp
  · refine artin_galois_prop_of_mvpoly_poly_lem_220 w (num a₀ o * W) (num a₁ o * (num a₀ i * num a₀ i))
      (mvpoly_poly_ideal_exists_lem_42 (by omega) (hmul (h_step_hyp_42096 _ _) h_step_hyp_11080))
      (mvpoly_poly_ideal_exists_lem_42 (by omega) (hmul (h_step_hyp_42096 _ _) (hmul (h_step_hyp_42096 _ _) (h_step_hyp_42096 _ _))))
      (by rw [hfe, map_mul, map_mul]; exact mul_ne_zero h_eq_hyp_6064 (mul_ne_zero h_eq_hyp_490 h_eq_hyp_490)) ?_
    simp only [hfe, map_mul, hnum, h_eq_hyp_7034]
    rw [h_step_hyp_51458, polynomial_rings_eq_lem_5442]
    field_simp
  · refine artin_galois_prop_of_mvpoly_poly_lem_220 w (num a₀ o * W * MX.det) (num a₁ o * (num a₀ i * num a₀ i * num a₀ i))
      (mvpoly_poly_ideal_exists_lem_42 (by omega) (hmul (hmul (h_step_hyp_42096 _ _) h_step_hyp_11080) h_det_hyp_80))
      (mvpoly_poly_ideal_exists_lem_42 (by omega) (hmul (h_step_hyp_42096 _ _) (hmul (hmul (h_step_hyp_42096 _ _) (h_step_hyp_42096 _ _)) (h_step_hyp_42096 _ _))))
      (by rw [hfe, map_mul, map_mul, map_mul]; exact mul_ne_zero h_eq_hyp_6064 (mul_ne_zero (mul_ne_zero h_eq_hyp_490 h_eq_hyp_490) h_eq_hyp_490)) ?_
    simp only [hfe, map_mul, hnum, h_eq_hyp_7034, h_det_hyp_14]
    rw [polynomial_rings_eq_lem_5442]
    field_simp


theorem log_height_le_lem_16 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem log_height_log_eq_zero_lem {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  change Height.logHeight₁ (0 : F) / _ = 0
  rw [Height.logHeight₁_zero, zero_div]

theorem log_height_eq_zero_lem_24 {F : Type} [Field F] [NumberField F] : ht (1 : F) = 0 := by
  change Height.logHeight₁ (1 : F) / _ = 0
  rw [Height.logHeight₁_one, zero_div]

theorem artin_galois_le_lem_1612 {F : Type} [Field F] [NumberField F] (P : F[X][X]) :
    0 ≤ height_2 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => log_height_le_lem_16 _

theorem artin_galois_eq_zero_lem_654 {F K : Type} [Field F] [Field K] [Algebra F K]
    (O : points_2 F K) : value_2 O (0 : K) = 0 := by
  have h0 : (0 : K) ∈ O.1 := O.1.zero_mem
  unfold value_2
  split_ifs
  have hspec := (O.2.2 0 h0).choose_spec
  set c := (O.2.2 0 h0).choose
  by_contra coeff_ne_zero_of_val_lem
  rw [zero_sub, Valuation.map_neg] at hspec
  have h1 : O.1.valuation (algebraMap F K c⁻¹) ≤ 1 := (O.1.valuation_le_one_iff _).2 (O.2.1 c⁻¹)
  have mvpoly_poly_tot_deg_le_lem_206 : O.1.valuation (algebraMap F K c) * O.1.valuation (algebraMap F K c⁻¹) = 1 := by
    rw [← Valuation.map_mul, ← map_mul, mul_inv_cancel₀ coeff_ne_zero_of_val_lem, map_one, Valuation.map_one]
  have := mul_le_of_le_one_right' (a := O.1.valuation (algebraMap F K c)) h1
  rw [mvpoly_poly_tot_deg_le_lem_206] at this
  exact absurd (lt_of_le_of_lt this hspec) (lt_irrefl _)

theorem artin_galois_le_lem_3464 (hbl : IsPolynomialRingsLePred138) {G G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') (g k : ℕ) :
    (∀ i ≤ 105, ∀ b ≤ g + k, G^[i] b ≤ G^[110] (g + k)) ∧ (∀ i ≤ 105, ∀ b ≤ g, G^[i] b ≤ G^[110] g) ∧
      G^[110] g ≤ G^[110] (g + k) ∧ g + k + 1 ≤ G^[110] g + k ∧ g + k + 1 ≤ G^[110] (g + k) ∧
      10 ^ 6 * 2 ^ g ≤ G^[110] g ∧ 1000 * G^[110] (g + k) ^ 10 ≤ G' (g + k) ∧ 1000 * G^[110] g ^ 10 ≤ G' g := by
  obtain ⟨h_step_hyp_58940, hJ'⟩ := matrix_eq_zero_lem_168
  obtain ⟨hlt, -, -, hmono, h_step_hyp_16020, h_eq_hyp_32, -, -, h_step_hyp_46212, -, -⟩ := hbl G h_step_hyp_58940
  have matrix_linear_le_lem_796 : ∀ b, G b ≤ G^[110] b := fun b => by
    simpa using hmono 1 110 b b (by norm_num) le_rfl
  have key : ∀ b, 1000 * G^[110] b ^ 10 ≤ G' b := fun b => by
    set T := G^[110] b with hT
    have h2 : T * T ≤ G^[111] b := (h_step_hyp_16020 110 b _ _ le_rfl le_rfl).2.1
    have h4 : T * T * (T * T) ≤ G^[112] b := (h_step_hyp_16020 111 b _ _ h2 h2).2.1
    have h2' : T * T ≤ G^[112] b := h2.trans (hmono 111 112 b b (by norm_num) le_rfl)
    have h_dvd_hyp_98 : T * T * (T * T) * (T * T * (T * T)) ≤ G^[113] b := (h_step_hyp_16020 112 b _ _ h4 h4).2.1
    have h_le_hyp_2360 : T * T ≤ G^[113] b := h2'.trans (hmono 112 113 b b (by norm_num) le_rfl)
    have h_step_hyp_48100 : T * T * (T * T) * (T * T * (T * T)) * (T * T) ≤ G^[114] b :=
      (h_step_hyp_16020 113 b _ _ h_dvd_hyp_98 h_le_hyp_2360).2.1
    have hk : 1000 ≤ G^[114] b :=
      le_trans (by norm_num) ((h_eq_hyp_32 b).trans (hmono 3 114 b b (by norm_num) le_rfl))
    have h5 : 1000 * (T * T * (T * T) * (T * T * (T * T)) * (T * T)) ≤ G^[115] b :=
      (h_step_hyp_16020 114 b _ _ hk h_step_hyp_48100).2.1
    have core_arithmetic_eq_lem_23628 : G^[115] b ≤ G^[99 ^ 2] b := hmono 115 (99 ^ 2) b b (by norm_num) le_rfl
    have h7 : jump G b ≤ G' b := by simpa using hJ' b
    calc 1000 * T ^ 10 = 1000 * (T * T * (T * T) * (T * T * (T * T)) * (T * T)) := by ring
      _ ≤ G' b := h5.trans (core_arithmetic_eq_lem_23628.trans ((h_step_hyp_46212 2 (by norm_num) b).trans h7))
  refine ⟨fun i hi b hb => hmono i 110 b (g + k) (by omega) hb,
    fun i hi b hb => hmono i 110 b g (by omega) hb,
    hmono 110 110 g (g + k) le_rfl (by omega), ?_, ?_, ?_, key _, key _⟩
  · have := (hlt g).trans_le (matrix_linear_le_lem_796 g)
    omega
  · have := (hlt (g + k)).trans_le (matrix_linear_le_lem_796 (g + k))
    omega
  · have h2g : 2 ^ g ≤ G^[1] g := (h_step_hyp_16020 0 g g g le_rfl le_rfl).2.2.2.1
    have h_le_hyp_12588 : 2 ^ g ≤ G^[3] g := h2g.trans (hmono 1 3 g g (by norm_num) le_rfl)
    have core_arithmetic_eq_lem_23628 : 10 ^ 6 ≤ G^[3] g := le_trans (by norm_num) (h_eq_hyp_32 g)
    exact ((h_step_hyp_16020 3 g _ _ core_arithmetic_eq_lem_23628 h_le_hyp_12588).2.1).trans (hmono 4 110 g g (by norm_num) le_rfl)

theorem artin_galois_prop_lem_2054 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K} {g g' : ℕ}
    {H H' : ℝ} (h : CoreArithmeticNs42 F t y g H f) (hg : g ≤ g') (hH : H ≤ H') : CoreArithmeticNs42 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_step_hyp_16512, h_step_hyp_34548, hBc, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_step_hyp_16512.trans hg,
    fun i j => (h_step_hyp_34548 i j).trans hH,
    fun j => (hBc j).trans hH, he⟩

theorem ncard_le_lem_54 {G : ℕ → ℕ} (hrep : IsConvexMeasureExistsPred98 G) {F K : Type} [Field F] [NumberField F] [Field K]
    [Algebra F K] {𝓑 : CombinatoricsGraphNs10 F K} {P₀ : F[X][X]} {y : K} {g g' : ℕ} {H₀ H' : ℝ} (log_height_finrank_log_le_lem_8 : Sized2 𝓑 P₀ y g H₀)
    (hg : g ≤ g') (hH : H₀ ≤ H') {f : K} (hf : CoreArithmeticNs42 F 𝓑.t y g' H' f) :
    CoreArithmeticNs42 F 𝓑.t y (G g') (G g' * (1 + H')) (𝓑.D f) ∧ ∃ B : Set (points_2 F K), B.encard ≤ G g' ∧
      ∀ O ∉ B, ht (value_2 O f) ≤ G g' * (1 + H' + ht (value_2 O 𝓑.t) + ht (value_2 O y)) := by
  obtain ⟨-, hab⟩ := hrep F K P₀ 𝓑.t y 𝓑.D g' H' log_height_finrank_log_le_lem_8.model 𝓑.prop_fld_716
    ⟨log_height_finrank_log_le_lem_8.degree.1.trans hg, fun i => (log_height_finrank_log_le_lem_8.degree.2 i).trans hg⟩ (log_height_finrank_log_le_lem_8.height_le.trans hH)
  obtain ⟨h_step_hyp_16020, witt_subspace_eq_zero_lem_174, -⟩ := hab f f hf hf
  refine ⟨h_step_hyp_16020 _ (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
  by_cases core_arithmetic_eq_zero_lem_46 : f = 0
  · refine ⟨∅, by simp, fun O _ => ?_⟩
    rw [core_arithmetic_eq_zero_lem_46, artin_galois_eq_zero_lem_654 O, log_height_log_eq_zero_lem]
    have h_lt_hyp_1960 : 0 ≤ H' := (artin_galois_le_lem_1612 P₀).trans (log_height_finrank_log_le_lem_8.height_le.trans hH)
    have := log_height_le_lem_16 (value_2 O 𝓑.t)
    have := log_height_le_lem_16 (value_2 O y)
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  · refine ⟨_, witt_subspace_eq_zero_lem_174 core_arithmetic_eq_zero_lem_46, fun O hO => ?_⟩
    simp only [Set.mem_ofPred_eq, not_or, not_lt] at hO
    exact hO.2

theorem artin_galois_prop_lem_2368 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y : K} {g : ℕ}
    {H₀ : ℝ} (h_step_hyp_334 : 0 ≤ H₀) {j : ℕ} (hj : j ≤ g) : CoreArithmeticNs42 F t y g H₀ (t ^ j) := by
  refine ⟨Polynomial.C (Polynomial.X ^ j), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp,
    fun i l => ?_,
    fun l => ?_, by rw [Polynomial.eval₂_C]; simp⟩
  · rw [Polynomial.coeff_C]
    split_ifs
    · simpa using hj
    · simp
  · rw [Polynomial.coeff_C]
    split_ifs
    · rw [Polynomial.coeff_X_pow]
      split_ifs
      · rw [log_height_eq_zero_lem_24]; exact h_step_hyp_334
      · rw [log_height_log_eq_zero_lem]; exact h_step_hyp_334
    · rw [Polynomial.coeff_zero, log_height_log_eq_zero_lem]; exact h_step_hyp_334
  · rw [Polynomial.coeff_one]
    split_ifs
    · rw [log_height_eq_zero_lem_24]; exact h_step_hyp_334
    · rw [log_height_log_eq_zero_lem]; exact h_step_hyp_334

theorem matrix_linear_prop_lem_1020 {G : ℕ → ℕ} (hrep : IsConvexMeasureExistsPred98 G) (hG : ∀ b, b < G b) {F K : Type} [Field F]
    [NumberField F] [Field K] [Algebra F K] {𝓑 : CombinatoricsGraphNs10 F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H₀ : ℝ}
    (log_height_finrank_log_le_lem_8 : Sized2 𝓑 P₀ y g H₀) (hg : 2 ≤ g) :
    CoreArithmeticNs42 F 𝓑.t y g H₀ 𝓑.t ∧ ∀ a, CoreArithmeticNs42 F 𝓑.t y (G g) (G g * (1 + H₀)) (𝓑.s a) ∧
      CoreArithmeticNs42 F 𝓑.t y (G (G g)) (G (G g) * (1 + G g * (1 + H₀))) (𝓑.D (𝓑.s a)) := by
  have h_step_hyp_334 : 0 ≤ H₀ := (artin_galois_le_lem_1612 P₀).trans log_height_finrank_log_le_lem_8.height_le
  have h_le_hyp_724 : g ≤ G g := (hG g).le
  refine ⟨by simpa using artin_galois_prop_lem_2368 (t := 𝓑.t) (y := y) (F := F) h_step_hyp_334 (j := 1) (by omega),
    fun a => ?_⟩
  obtain ⟨-, hab⟩ := hrep F K P₀ 𝓑.t y 𝓑.D g H₀ log_height_finrank_log_le_lem_8.model 𝓑.prop_fld_716 log_height_finrank_log_le_lem_8.degree log_height_finrank_log_le_lem_8.height_le
  have hj : (a.2 : ℕ) ≤ g := by
    have h1 := a.2.isLt
    have h2 := log_height_finrank_log_le_lem_8.card_le_lem_162 a.1
    omega
  have hs : CoreArithmeticNs42 F 𝓑.t y (G g) (G g * (1 + H₀)) (𝓑.s a) :=
    (hab _ _ (artin_galois_prop_lem_2368 h_step_hyp_334 hj) (log_height_finrank_log_le_lem_8.basis a.1).2).1 _ (Or.inr (Or.inl rfl))
  refine ⟨hs, ?_⟩
  have val_fld_2938 : (1 : ℝ) ≤ G g := by exact_mod_cast (show 1 ≤ G g by have := hG g; omega)
  have h_le_hyp_196 : H₀ ≤ G g * (1 + H₀) := by nlinarith
  obtain ⟨-, hab'⟩ := hrep F K P₀ 𝓑.t y 𝓑.D (G g) (G g * (1 + H₀)) log_height_finrank_log_le_lem_8.model 𝓑.prop_fld_716
    ⟨log_height_finrank_log_le_lem_8.degree.1.trans h_le_hyp_724, fun i => (log_height_finrank_log_le_lem_8.degree.2 i).trans h_le_hyp_724⟩ (log_height_finrank_log_le_lem_8.height_le.trans h_le_hyp_196)
  exact (hab' _ _ hs hs).1 _ (Or.inr (Or.inr (Or.inr rfl)))

open Height in
theorem finrank_log_le_lem_12 {E : Type} [Field E] [NumberField E] (x y : E) :
    ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have absDef_436 : ((totalWeight E : ℕ) : ℝ) = finrank ℚ E := by
    exact_mod_cast totalWeight_eq_finrank E
  have h := logHeight₁_add_le x y
  rw [absDef_436] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

theorem log_le_lem_758 {E : Type} [Field E] [NumberField E] (c : ℕ) : ht (c : E) ≤ c := by
  induction c with
  | zero => rw [Nat.cast_zero, log_height_log_eq_zero_lem, Nat.cast_zero]
  | succ c ih =>
    have h := finrank_log_le_lem_12 (c : E) 1
    have hl : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    rw [log_height_eq_zero_lem_24] at h
    push_cast
    linarith

theorem artin_galois_le_lem_2510 {X Y T H₀ H : ℝ} (hX : 0 ≤ X) (h_le_hyp_470 : X ≤ T) (hY : 0 ≤ Y) (h_eq_hyp_4784 : Y ≤ T)
    (h_step_hyp_334 : 0 ≤ H₀) (h_iff_hyp_86 : H₀ ≤ H) : X * (1 + Y * (1 + H₀)) ≤ T * (1 + T * (1 + H)) := by
  have h1 : Y * (1 + H₀) ≤ T * (1 + H) := mul_le_mul h_eq_hyp_4784 (by linarith) (by linarith) (hY.trans h_eq_hyp_4784)
  have h2 : 0 ≤ Y * (1 + H₀) := mul_nonneg hY (by linarith)
  exact mul_le_mul h_le_hyp_470 (by linarith) (by linarith) (hX.trans h_le_hyp_470)

theorem artin_galois_le_lem_2854 {X T H₀ H : ℝ} (hX : 0 ≤ X) (h_le_hyp_470 : X ≤ T) (hT : 1 ≤ T) (h_step_hyp_334 : 0 ≤ H₀)
    (h_iff_hyp_86 : H₀ ≤ H) : X * (1 + H₀) ≤ T * (1 + T * (1 + H)) := by
  refine le_trans ?_ (artin_galois_le_lem_2510 hX h_le_hyp_470 zero_le_one hT h_step_hyp_334 h_iff_hyp_86)
  nlinarith

theorem artin_galois_prop_lem_396 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K}
    {a T G' : ℕ} {b H : ℝ} (h : CoreArithmeticNs42 F t y a b f) (ha : a ≤ T) (hb : b ≤ T * (1 + T * (1 + H)))
    (hT : 2 * T ^ 2 ≤ G') (hH : 0 ≤ H) : CoreArithmeticNs42 F t y G' (G' * (1 + H)) f := by
  have h_step_hyp_26376 : T ≤ T ^ 2 := by
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · simp [h0]
    · exact Nat.le_self_pow (by norm_num) T
  refine artin_galois_prop_lem_2054 h (by omega) (hb.trans ?_)
  have h1 : (T : ℝ) ≤ (T : ℝ) ^ 2 := by exact_mod_cast h_step_hyp_26376
  have h2 : 2 * (T : ℝ) ^ 2 ≤ G' := by exact_mod_cast hT
  have h3 : 0 ≤ (T : ℝ) ^ 2 * H := by positivity
  have h4 : 2 * (T : ℝ) ^ 2 * (1 + H) ≤ G' * (1 + H) := mul_le_mul_of_nonneg_right h2 (by linarith)
  nlinarith

end Corollaries.Curves.ArtinGaloisNs2520
