module
public import Proofs.ArtinGalois.CurvesArtinGaloisKernel

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128

section Merge

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private lemma artin_galois_prop_lem_2054 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : CoreArithmeticNs42 F t y g H f) (hg : g ≤ g') (hH : H ≤ H') :
    CoreArithmeticNs42 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_step_hyp_16512, h_step_hyp_20170, h_mvpoly_poly_ne_zero_hyp, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_step_hyp_16512.trans hg,
    fun i j => (h_step_hyp_20170 i j).trans hH, fun j => (h_mvpoly_poly_ne_zero_hyp j).trans hH, he⟩

private lemma matrix_linear_prop_lem_2120 (h_step_hyp_16512 : CombinatoricsGraphNs518) {τ τ' L : Type} [CommRing L] {w : τ' → L} (e : τ → τ')
    {g g' : ℕ} {x : L} (h : QuotOfSize g (w ∘ e) x) (hg : g ≤ g') : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, he⟩ := h
  have hr := fun (P : MvPolynomial τ ℤ) (hP : Bounded2 g P) =>
    (h_step_hyp_16512 τ' τ' g g' (MvPolynomial.rename e P) 0).1 hg ((h_step_hyp_16512 τ τ' g g' P 0).2.2.2.2.2.2.2.2.2.1 hP e)
  refine ⟨MvPolynomial.rename e a, MvPolynomial.rename e b, hr a ha, hr b hb, ?_, ?_⟩
  · rwa [MvPolynomial.aeval_rename]
  · rwa [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]

private lemma log_height_le_lem_50 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma artin_galois_le_lem_326 (P : F[X][X]) : 0 ≤ height_2 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => log_height_le_lem_50 _

end Merge

section Values

variable {L F : Type} [Field L] [Field F] (z : CoreArithmeticNs62 L F)

private lemma polynomial_rings_eq_lem_4206 {x : L} (h : x ∈ z.A) : z.val x = z.φ ⟨x, h⟩ := by
  simp [CoreArithmeticNs62.val, h]

private lemma matrix_linear_mem_lem_110 {x : L} (h : z.val x ≠ 0) : x ∈ z.A := by
  by_contra hx
  exact h (by simp [CoreArithmeticNs62.val, hx])

private lemma matrix_linear_eq_lem_4102 {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hy, polynomial_rings_eq_lem_4206 z (z.A.mul_mem hx hy), ← map_mul]
  rfl

private lemma matrix_linear_ne_zero_lem_736 {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hy, polynomial_rings_eq_lem_4206 z (z.A.sub_mem hx hy), ← map_sub]
  rfl

private lemma matrix_linear_ne_zero_lem_702 {x y : L} (hx : z.val x ≠ 0) (hy : z.val y ≠ 0) : z.val (x * y) ≠ 0 := by
  rw [matrix_linear_eq_lem_4102 z (matrix_linear_mem_lem_110 z hx) (matrix_linear_mem_lem_110 z hy)]
  exact mul_ne_zero hx hy

private lemma abs_ne_zero_lem_26 {x : L} (hx : z.val x ≠ 0) (n : ℕ) : z.val (x ^ n) ≠ 0 := by
  induction n with
  | zero =>
    rw [pow_zero, polynomial_rings_eq_lem_4206 z z.A.one_mem]
    exact fun h => one_ne_zero ((map_one z.φ).symm.trans h)
  | succ n ih => rw [pow_succ]; exact matrix_linear_ne_zero_lem_702 z ih hx

private lemma matrix_linear_ne_zero_lem_312 (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) {x : L} (hx : z.val x ≠ 0) :
    z.val x⁻¹ ≠ 0 := by
  have hm := matrix_linear_mem_lem_110 z hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx ((polynomial_rings_eq_lem_4206 z z.A.zero_mem).trans (map_zero z.φ))
  have h := matrix_linear_eq_lem_4102 z hm (hinv x hm hx)
  rw [mul_inv_cancel₀ hx0, polynomial_rings_eq_lem_4206 z z.A.one_mem] at h
  intro h0
  rw [h0, mul_zero] at h
  exact one_ne_zero ((map_one z.φ).symm.trans h)

private lemma matrix_linear_ne_zero_lem_304 (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) {x y : L} (hx : z.val x ≠ 0)
    (hy : z.val y ≠ 0) : z.val (x / y) ≠ 0 := by
  rw [div_eq_mul_inv]
  exact matrix_linear_ne_zero_lem_702 z hx (matrix_linear_ne_zero_lem_312 z hinv hy)

private lemma det_mem_of_matrix_lem_30 {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι L) (h : ∀ b c, A b c ∈ z.A) :
    z.val A.det = (Matrix.of fun b c => z.val (A b c)).det := by
  let N : Matrix ι ι z.A := fun b c => ⟨_, h b c⟩
  have hN : z.A.subtype.mapMatrix N = A := by ext b c; rfl
  have hmem : A.det ∈ z.A := by rw [← hN, ← RingHom.map_det]; exact (N.det).2
  rw [polynomial_rings_eq_lem_4206 z hmem]
  have : (⟨A.det, hmem⟩ : z.A) = N.det := by
    apply Subtype.ext
    change A.det = z.A.subtype N.det
    rw [RingHom.map_det, hN]
  rw [this, RingHom.map_det]
  congr 1
  ext b c
  simp only [Matrix.of_apply, polynomial_rings_eq_lem_4206 z (h b c)]
  rfl

end Values

section SchemesCurvesNs798

variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : CombinatoricsGraphNs10 F K} {M : Type} [DecidableEq M]
  (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)) (j : 𝓑.WittSubspaceNs16 ↪ M)

private def matrixDef_182 : Matrix 𝓑.WittSubspaceNs16 𝓑.WittSubspaceNs16 P.L := Matrix.of fun b c => suppCoeffDef P (.inr (j c)) b

private def coreArithmeticDef_472 (a : 𝓑.WittSubspaceNs16) (i : M) : P.L := ∑ b, (matrixDef_182 P j).adjugate a b * suppCoeffDef P (.inr i) b

private def sumDef_124 (a : 𝓑.WittSubspaceNs16) (i : M) : P.L :=
  ∑ b, (matrixDef_182 P j).adjugate a b * P.x (.inr i) (𝓑.D (𝓑.s b))

private def constants_2 (δ : Derivation F P.L P.L) : Subring P.L where
  carrier := {a | δ a = 0}
  mul_mem' {a b} ha hb := by simp_all [Derivation.leibniz]
  one_mem' := δ.map_one_eq_zero
  add_mem' {a b} ha hb := by simp_all
  zero_mem' := δ.map_zero
  neg_mem' {a} ha := by simp_all

private lemma det_eq_lem_272 (a : 𝓑.WittSubspaceNs16) (i : M) :
    combinatoricsGraphDef_376 P j a i = (matrixDef_182 P j).det⁻¹ * coreArithmeticDef_472 P j a i := by
  simp only [combinatoricsGraphDef_376, matrixDef_28, coreArithmeticDef_472, matrixDef_182, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma det_eq_zero_lem_18 {i : M} (hi : i ∉ Set.range j) (a b : 𝓑.WittSubspaceNs16) :
    P.pd (.inr i) ((matrixDef_182 P j).adjugate a b) = 0 ∧ P.pd (.inr i) (matrixDef_182 P j).det = 0 := by
  let S := constants_2 P (P.pd (.inr i))
  have hmem : ∀ b c, matrixDef_182 P j b c ∈ S := fun b c => by
    change P.pd (.inr i) (P.x (.inr (j c)) (𝓑.s b)) = 0
    rw [P.prop_fld_2364]
    have : (Sum.inr i : 𝓑.WittSubspaceNs16 ⊕ M) ≠ .inr (j c) := fun h => hi ⟨c, (Sum.inr_injective h).symm⟩
    simp [this]
  let N : Matrix 𝓑.WittSubspaceNs16 𝓑.WittSubspaceNs16 S := fun b c => ⟨_, hmem b c⟩
  have hN : S.subtype.mapMatrix N = matrixDef_182 P j := by ext b c; rfl
  constructor
  · have h := congrFun (congrFun (RingHom.map_adjugate S.subtype N) a) b
    rw [hN] at h
    rw [← h]
    exact (N.adjugate a b).2
  · rw [← hN, ← RingHom.map_det]
    exact (N.det).2

private lemma matrix_linear_eq_lem_416 {i : M} (hi : i ∉ Set.range j) (a : 𝓑.WittSubspaceNs16) :
    P.pd (.inr i) (coreArithmeticDef_472 P j a i) = sumDef_124 P j a i := by
  simp [coreArithmeticDef_472, sumDef_124, map_sum, Derivation.leibniz, (det_eq_zero_lem_18 P j hi a _).1, suppCoeffDef, P.prop_fld_2364]

private lemma matrix_linear_eq_zero_lem_64 {i o : M} (hi : i ∉ Set.range j) (h_le_hyp_2316 : i ≠ o) (a : 𝓑.WittSubspaceNs16) :
    P.pd (.inr i) (coreArithmeticDef_472 P j a o) = 0 := by
  have : (Sum.inr i : 𝓑.WittSubspaceNs16 ⊕ M) ≠ .inr o := fun h => h_le_hyp_2316 (Sum.inr_injective h)
  simp [coreArithmeticDef_472, map_sum, Derivation.leibniz, (det_eq_zero_lem_18 P j hi a _).1, suppCoeffDef, P.prop_fld_2364, this]

private lemma witt_subspace_eq_of_fin_place_lem_36 {o : M} {a₀ a : 𝓑.WittSubspaceNs16} {i : M} (hd : (matrixDef_182 P j).det ≠ 0)
    (h₁ : coreArithmeticDef_472 P j a o ≠ 0) (h₂ : coreArithmeticDef_472 P j a₀ i ≠ 0) (h₃ : coreArithmeticDef_472 P j a₀ o ≠ 0) :
    artin_galois_eq_lem_56 P j o a₀ a i = coreArithmeticDef_472 P j a i * coreArithmeticDef_472 P j a₀ o / (coreArithmeticDef_472 P j a o * coreArithmeticDef_472 P j a₀ i) := by
  simp only [artin_galois_eq_lem_56, det_eq_lem_272]
  field_simp

private lemma deriv_eq_of_mvpoly_poly_lem_192 {o i : M} {a₀ a₁ : 𝓑.WittSubspaceNs16} (hi : i ∉ Set.range j) (h_le_hyp_2316 : i ≠ o)
    (hd : (matrixDef_182 P j).det ≠ 0) (h₁ : coreArithmeticDef_472 P j a₁ o ≠ 0) (h₂ : coreArithmeticDef_472 P j a₀ i ≠ 0)
    (h₃ : coreArithmeticDef_472 P j a₀ o ≠ 0) :
    MatrixLinearNs108 P j o a₀ a₁ i = (matrixDef_182 P j).det * coreArithmeticDef_472 P j a₀ o *
      (sumDef_124 P j a₁ i * coreArithmeticDef_472 P j a₀ i - coreArithmeticDef_472 P j a₁ i * sumDef_124 P j a₀ i) /
        (coreArithmeticDef_472 P j a₁ o * coreArithmeticDef_472 P j a₀ i ^ 3) := by
  rw [MatrixLinearNs108, witt_subspace_eq_of_fin_place_lem_36 P j hd h₁ h₂ h₃, Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz,
    matrix_linear_eq_lem_416 P j hi, matrix_linear_eq_lem_416 P j hi, matrix_linear_eq_zero_lem_64 P j hi h_le_hyp_2316, matrix_linear_eq_zero_lem_64 P j hi h_le_hyp_2316, det_eq_lem_272]
  simp only [smul_eq_mul]
  field_simp
  ring

private lemma matrix_linear_eq_of_det_lem_72 {o i i' : M} {a₀ a₁ : 𝓑.WittSubspaceNs16} (hd : (matrixDef_182 P j).det ≠ 0)
    (h₁ : coreArithmeticDef_472 P j a₁ o ≠ 0) (h₂ : coreArithmeticDef_472 P j a₀ i ≠ 0) (h₂' : coreArithmeticDef_472 P j a₀ i' ≠ 0)
    (h₃ : coreArithmeticDef_472 P j a₀ o ≠ 0) :
    artin_galois_eq_lem_56 P j o a₀ a₁ i - artin_galois_eq_lem_56 P j o a₀ a₁ i' = coreArithmeticDef_472 P j a₀ o *
      (coreArithmeticDef_472 P j a₁ i * coreArithmeticDef_472 P j a₀ i' - coreArithmeticDef_472 P j a₁ i' * coreArithmeticDef_472 P j a₀ i) /
        (coreArithmeticDef_472 P j a₁ o * coreArithmeticDef_472 P j a₀ i * coreArithmeticDef_472 P j a₀ i') := by
  rw [witt_subspace_eq_of_fin_place_lem_36 P j hd h₁ h₂ h₃, witt_subspace_eq_of_fin_place_lem_36 P j hd h₁ h₂' h₃]
  field_simp

end SchemesCurvesNs798

section ConvexMeasureNs2232

variable (h_step_hyp_16512 : CombinatoricsGraphNs518) {σ : Type}
include h_step_hyp_16512

private lemma artin_galois_le_lem_50 {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : Bounded2 g p) : Bounded2 g' p :=
  (h_step_hyp_16512 σ σ g g' p 0).1 h hp

private lemma coeff_le_lem_160 (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) := (h_step_hyp_16512 σ σ g g 0 0).2.1

private lemma mvpoly_poly_coeff_lt_lem_30 (i : σ) : Bounded2 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := (h_step_hyp_16512 σ σ 0 0 0 0).2.2.1 i

private lemma matrix_lt_lem_32 : Bounded2 1 (1 : MvPolynomial σ ℤ) := by
  simpa using (h_step_hyp_16512 σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)

private lemma matrix_eq_lem_338 {g : ℕ} {p q : MvPolynomial σ ℤ} (hp : Bounded2 g p) (hq : Bounded2 g q) :
    Bounded2 (g + 1) (p - q) := by
  rw [sub_eq_add_neg]
  exact (h_step_hyp_16512 σ σ g g p (-q)).2.2.2.2.2.1 hp ((h_step_hyp_16512 σ σ g g q 0).2.2.2.2.1 hq)

private lemma norm_le_lem_362 {g g' : ℕ} {p q : MvPolynomial σ ℤ} (hp : Bounded2 g p) (hq : Bounded2 g' q) :
    Bounded2 (g + g') (p * q) := (h_step_hyp_16512 σ σ g g' p q).2.2.2.2.2.2.1 hp hq

private lemma sum_le_lem_1372 {ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + s.card) (∑ i ∈ s, f i) := ((h_step_hyp_16512 σ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

private lemma matrix_det_eq_lem_150 {ι : Type} [Fintype ι] [DecidableEq ι] {g : ℕ} (A : Matrix ι ι (MvPolynomial σ ℤ))
    (h : ∀ b c, Bounded2 g (A b c)) : Bounded2 (Fintype.card ι * (g + Fintype.card ι)) A.det :=
  (h_step_hyp_16512 σ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 A h

end ConvexMeasureNs2232

section h_step_hyp_15162

variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : CombinatoricsGraphNs10 F K} {M : Type} [DecidableEq M]
  (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)) (j : 𝓑.WittSubspaceNs16 ↪ M)

private def mvpolyPolyAbsDef (p : M × (𝓑.WittSubspaceNs16 ⊕ 𝓑.WittSubspaceNs16)) : P.L :=
  P.x (.inr p.1) (Sum.elim 𝓑.s (fun b => 𝓑.D (𝓑.s b)) p.2)

private def mvpolyPolyMatrixDef_108 : Matrix 𝓑.WittSubspaceNs16 𝓑.WittSubspaceNs16 (MvPolynomial (M × (𝓑.WittSubspaceNs16 ⊕ 𝓑.WittSubspaceNs16)) ℤ) :=
  Matrix.of fun b c => MvPolynomial.X (j c, .inl b)

private def mvpolyPolySumDef_56 (a : 𝓑.WittSubspaceNs16) (i : M) : MvPolynomial (M × (𝓑.WittSubspaceNs16 ⊕ 𝓑.WittSubspaceNs16)) ℤ :=
  ∑ b, (mvpolyPolyMatrixDef_108 j).adjugate a b * MvPolynomial.X (i, .inl b)

private def mvpolyPolyMatrixDef_4 (a : 𝓑.WittSubspaceNs16) (i : M) : MvPolynomial (M × (𝓑.WittSubspaceNs16 ⊕ 𝓑.WittSubspaceNs16)) ℤ :=
  ∑ b, (mvpolyPolyMatrixDef_108 j).adjugate a b * MvPolynomial.X (i, .inr b)

private lemma mvpoly_poly_matrix_eq_lem_36 : (MvPolynomial.aeval (mvpolyPolyAbsDef P)).mapMatrix (mvpolyPolyMatrixDef_108 j) = matrixDef_182 P j := by
  ext b c
  simp [mvpolyPolyMatrixDef_108, matrixDef_182, mvpolyPolyAbsDef, suppCoeffDef]

private lemma matrix_det_eq_of_mvpoly_poly_lem_32 : MvPolynomial.aeval (mvpolyPolyAbsDef P) (mvpolyPolyMatrixDef_108 j).det = (matrixDef_182 P j).det := by
  rw [AlgHom.map_det, mvpoly_poly_matrix_eq_lem_36]

private lemma mvpoly_poly_eq_lem_1558 (a b : 𝓑.WittSubspaceNs16) :
    MvPolynomial.aeval (mvpolyPolyAbsDef P) ((mvpolyPolyMatrixDef_108 j).adjugate a b) = (matrixDef_182 P j).adjugate a b := by
  rw [← mvpoly_poly_matrix_eq_lem_36 P j, ← AlgHom.map_adjugate]
  rfl

private lemma mvpoly_poly_eq_lem_1274 (a : 𝓑.WittSubspaceNs16) (i : M) :
    MvPolynomial.aeval (mvpolyPolyAbsDef P) (mvpolyPolySumDef_56 j a i) = coreArithmeticDef_472 P j a i := by
  simp [mvpolyPolySumDef_56, coreArithmeticDef_472, mvpoly_poly_eq_lem_1558, mvpolyPolyAbsDef, suppCoeffDef]

private lemma mvpoly_poly_eq_lem_2218 (a : 𝓑.WittSubspaceNs16) (i : M) :
    MvPolynomial.aeval (mvpolyPolyAbsDef P) (mvpolyPolyMatrixDef_4 j a i) = sumDef_124 P j a i := by
  simp [mvpolyPolyMatrixDef_4, sumDef_124, mvpoly_poly_eq_lem_1558, mvpolyPolyAbsDef]

omit [DecidableEq M] in
private lemma card_prop_of_mvpoly_poly_lem_14 (h_step_hyp_16512 : CombinatoricsGraphNs518) (a b : 𝓑.WittSubspaceNs16) :
    Bounded2 (Fintype.card 𝓑.WittSubspaceNs16 * (1 + Fintype.card 𝓑.WittSubspaceNs16)) ((mvpolyPolyMatrixDef_108 (M := M) j).adjugate a b) := by
  rw [Matrix.adjugate_apply]
  apply matrix_det_eq_lem_150 h_step_hyp_16512
  intro r s
  by_cases hr : r = b
  · subst hr
    rw [Matrix.updateRow_self]
    by_cases hs : s = a
    · subst hs; simpa using matrix_lt_lem_32 h_step_hyp_16512
    · simpa [Pi.single_apply, hs] using coeff_le_lem_160 h_step_hyp_16512 1
  · rw [Matrix.updateRow_ne hr]
    exact mvpoly_poly_coeff_lt_lem_30 h_step_hyp_16512 _

omit [DecidableEq M] in
private lemma matrix_linear_prop_of_mvpoly_poly_lem_226 (h_step_hyp_16512 : CombinatoricsGraphNs518) (a : 𝓑.WittSubspaceNs16) (i : M) :
    Bounded2 (Fintype.card 𝓑.WittSubspaceNs16 * (1 + Fintype.card 𝓑.WittSubspaceNs16) + 1 + Fintype.card 𝓑.WittSubspaceNs16) (mvpolyPolySumDef_56 j a i) ∧
    Bounded2 (Fintype.card 𝓑.WittSubspaceNs16 * (1 + Fintype.card 𝓑.WittSubspaceNs16) + 1 + Fintype.card 𝓑.WittSubspaceNs16)
      (mvpolyPolyMatrixDef_4 j a i) := by
  constructor
  · simpa [mvpolyPolySumDef_56] using sum_le_lem_1372 h_step_hyp_16512 Finset.univ _ fun b _ => norm_le_lem_362 h_step_hyp_16512 (card_prop_of_mvpoly_poly_lem_14 j h_step_hyp_16512 a b) (mvpoly_poly_coeff_lt_lem_30 h_step_hyp_16512 _)
  · simpa [mvpolyPolyMatrixDef_4] using sum_le_lem_1372 h_step_hyp_16512 Finset.univ _ fun b _ => norm_le_lem_362 h_step_hyp_16512 (card_prop_of_mvpoly_poly_lem_14 j h_step_hyp_16512 a b) (mvpoly_poly_coeff_lt_lem_30 h_step_hyp_16512 _)

end h_step_hyp_15162

section CoreArithmeticNs2976

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private lemma artin_galois_eventually_lem_54 {t y : K} {g m : ℕ} {H : ℝ} (hH : 0 ≤ H) (hm : m ≤ g) : CoreArithmeticNs42 F t y g H (t ^ m) := by
  have matrix_linear_le_lem_662 : ∀ x : F, (x = 0 ∨ x = 1) → ht x ≤ H := by
    rintro x (rfl | rfl) <;> simp [AbcStatement.ht, hH]
  refine ⟨Polynomial.C (Polynomial.X ^ m), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_,
    fun j => ?_, by rw [map_one, one_mul, Polynomial.eval₂_C]; simp⟩
  · rw [Polynomial.coeff_C]
    split_ifs <;> simp [hm]
  · apply matrix_linear_le_lem_662
    rw [Polynomial.coeff_C]
    split_ifs
    · rw [Polynomial.coeff_X_pow]; split_ifs <;> simp
    · simp
  · apply matrix_linear_le_lem_662
    rw [Polynomial.coeff_one]
    split_ifs <;> simp

private lemma matrix_linear_prop_lem_1020 (h_step_hyp_30772 : IsPolynomialRingsLePred138) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (h_step_hyp_21180 : IsConvexMeasureExistsPred98 G) {𝓑 : CombinatoricsGraphNs10 F K}
    {P₀ : F[X][X]} {y : K} {g : ℕ} {H₀ H : ℝ} (hS : Sized2 𝓑 P₀ y g H₀) (hH : H₀ ≤ H) (b : 𝓑.WittSubspaceNs16) :
    CoreArithmeticNs42 F 𝓑.t y (G^[10] g) (G^[10] g * (1 + H)) (𝓑.s b) ∧
      CoreArithmeticNs42 F 𝓑.t y (G^[10] g) (G^[10] g * (1 + H)) (𝓑.D (𝓑.s b)) := by
  obtain ⟨hlt, -, -, hmono, h_eq_hyp_3802, -⟩ := h_step_hyp_30772 G hG
  have h_step_hyp_334 : 0 ≤ H₀ := (artin_galois_le_lem_326 P₀).trans hS.height_le
  have hm : (b.2 : ℕ) ≤ g := by have := b.2.2; have := hS.card_le_lem_162 b.1; omega
  have hs : CoreArithmeticNs42 F 𝓑.t y (G g) (G g * (1 + H₀)) (𝓑.s b) :=
    ((h_step_hyp_21180 F K P₀ 𝓑.t y 𝓑.D g H₀ hS.model 𝓑.prop_fld_716 hS.degree hS.height_le).2 _ _ (artin_galois_eventually_lem_54 h_step_hyp_334 hm)
      (hS.basis b.1).2).1 _ (Or.inr (Or.inl rfl))
  have h_le_hyp_724 : (1 : ℝ) ≤ G g := by exact_mod_cast (show 1 ≤ G g by have := hlt g; omega)
  have IsPolyCoeffNatDegLePred6 : DegreeLe P₀ (G g) := ⟨hS.degree.1.trans (hlt g).le, fun i => (hS.degree.2 i).trans (hlt g).le⟩
  have h_eq_hyp_7622 : height_2 P₀ ≤ G g * (1 + H₀) := hS.height_le.trans (by nlinarith)
  have hD : CoreArithmeticNs42 F 𝓑.t y (G (G g)) (G (G g) * (1 + G g * (1 + H₀))) (𝓑.D (𝓑.s b)) :=
    ((h_step_hyp_21180 F K P₀ 𝓑.t y 𝓑.D (G g) _ hS.model 𝓑.prop_fld_716 IsPolyCoeffNatDegLePred6 h_eq_hyp_7622).2 _ _ hs hs).1 _ (Or.inr (Or.inr (Or.inr rfl)))
  have h1 : G g ≤ G^[10] g := by simpa using hmono 1 10 g g (by norm_num) le_rfl
  have h2 : G (G g) ≤ G^[2] g := le_rfl
  have h3 : G (G g) * (1 + G g) ≤ G^[3] g :=
    (h_eq_hyp_3802 2 g _ _ h2 (by have := hlt (G g); change 1 + G g ≤ G (G g); omega)).2.1
  have h4 : G^[3] g ≤ G^[10] g := hmono 3 10 g g (by norm_num) le_rfl
  constructor
  · exact artin_galois_prop_lem_2054 hs h1 (mul_le_mul (by exact_mod_cast h1) (by linarith) (by linarith) (by positivity))
  · refine artin_galois_prop_lem_2054 hD (h2.trans ((hmono 2 10 g g (by norm_num) le_rfl))) ?_
    have h5 : ((G (G g) * (1 + G g) : ℕ) : ℝ) ≤ G^[10] g := by exact_mod_cast h3.trans h4
    push_cast at h5
    have hA : (0 : ℝ) ≤ G (G g) := by positivity
    have core_arithmetic_eq_lem_23628 : (G (G g) : ℝ) * (1 + G g * (1 + H₀)) ≤ G (G g) * (1 + G g) * (1 + H) := by
      nlinarith [mul_nonneg hA (mul_nonneg (Nat.cast_nonneg (G g)) (sub_nonneg.2 hH)),
        mul_nonneg hA (h_step_hyp_334.trans hH)]
    exact core_arithmetic_eq_lem_23628.trans (mul_le_mul_of_nonneg_right h5 (by linarith))

private theorem matrix_linear_prop_of_lin_indep_card_lem_2 (h_step_hyp_30772 : IsPolynomialRingsLePred138) (h_le_hyp_5934 : LinIndepMatrixDetStruct6) (h_mem_hyp_686 : WittSubspaceStruct124)
    (h_step_hyp_16512 : CombinatoricsGraphNs518) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (h_step_hyp_21180 : IsConvexMeasureExistsPred98 G) (𝓑 : CombinatoricsGraphNs10 F K) (P₀ : F[X][X]) (y : K)
    (g : ℕ) (H₀ H : ℝ) (q : 𝓑.WittSubspaceNs16 → points_2 F K) (M : Type) [Fintype M] [DecidableEq M]
    (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)) (j : 𝓑.WittSubspaceNs16 ↪ M) (o : M) (a₀ a₁ : 𝓑.WittSubspaceNs16) (hS : Sized2 𝓑 P₀ y g H₀)
    (hind : LinearIndependent F 𝓑.s) (hM : Fintype.card M ≤ g) (ho : o ∉ Set.range j) (ha : a₀ ≠ a₁) :
    ∃ (n : ℕ) (Φ : Fin n → K) (𝒰 : Finset P.L), n + 𝒰.card ≤ G^[10] g ∧
      (∀ f, CoreArithmeticNs42 F 𝓑.t y (G^[10] g) (G^[10] g * (1 + H₀)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ QuotOfSize (G^[10] g) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧
      ∀ (x : M → points_2 F K) (z : CoreArithmeticNs62 P.L F), (∀ i, WittSubspaceSystemNs 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        ArtinGaloisStruct94 P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) →
          (Matrix.of fun b c => value_2 (x (j c)) (𝓑.s b)).det ≠ 0 ∧ (∀ a, z.val (combinatoricsGraphDef_376 P j a o) ≠ 0) ∧
          ∀ i ∉ insert o (Set.range j), z.val (combinatoricsGraphDef_376 P j a₀ i) ≠ 0 ∧ z.val (MatrixLinearNs108 P j o a₀ a₁ i) ≠ 0 ∧
            ∀ i' ∉ insert o (Set.range j), i ≠ i' → z.val (artin_galois_eq_lem_56 P j o a₀ a₁ i) ≠ z.val (artin_galois_eq_lem_56 P j o a₀ a₁ i') := by
  classical
  obtain ⟨-, -, -, hmono, -, -⟩ := h_step_hyp_30772 G hG
  have hK := hS.polynomial_rings_mem_of_has_deriv_deriv_lem
  let e := Fintype.equivFin (𝓑.WittSubspaceNs16 ⊕ 𝓑.WittSubspaceNs16)
  let Φ : Fin (Fintype.card (𝓑.WittSubspaceNs16 ⊕ 𝓑.WittSubspaceNs16)) → K := fun f => Sum.elim 𝓑.s (fun b => 𝓑.D (𝓑.s b)) (e.symm f)
  have h_matrix_det_eq_zero_hyp : (matrixDef_182 P j).det ≠ 0 := by
    have h := h_le_hyp_5934 F K 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M) 𝓑.WittSubspaceNs16 P (j.trans ⟨Sum.inr, Sum.inr_injective⟩) 𝓑.s hind
    rwa [← Matrix.det_transpose] at h
  have h_step_hyp_35132 : ∀ a, ∀ i ∉ Set.range j, coreArithmeticDef_472 P j a i ≠ 0 := fun a i hi h => by
    have := (h_mem_hyp_686 F K hK 𝓑 M P j).1 a i hi
    rw [det_eq_lem_272, h, mul_zero] at this
    exact this rfl
  have hout : ∀ {i}, i ∉ insert o (Set.range j) → i ∉ Set.range j ∧ i ≠ o := fun hi =>
    ⟨fun h => hi (Set.mem_insert_of_mem _ h), fun h => hi (h ▸ Set.mem_insert _ _)⟩
  have h_step_hyp_49996 : ∀ i ∉ insert o (Set.range j), MatrixLinearNs108 P j o a₀ a₁ i = (matrixDef_182 P j).det * coreArithmeticDef_472 P j a₀ o *
      (sumDef_124 P j a₁ i * coreArithmeticDef_472 P j a₀ i - coreArithmeticDef_472 P j a₁ i * sumDef_124 P j a₀ i) /
        (coreArithmeticDef_472 P j a₁ o * coreArithmeticDef_472 P j a₀ i ^ 3) := fun i hi =>
    deriv_eq_of_mvpoly_poly_lem_192 P j (hout hi).1 (hout hi).2 h_matrix_det_eq_zero_hyp (h_step_hyp_35132 a₁ o ho) (h_step_hyp_35132 a₀ i (hout hi).1) (h_step_hyp_35132 a₀ o ho)
  have h_ne_zero_hyp_604 : ∀ i ∉ insert o (Set.range j),
      sumDef_124 P j a₁ i * coreArithmeticDef_472 P j a₀ i - coreArithmeticDef_472 P j a₁ i * sumDef_124 P j a₀ i ≠ 0 := fun i hi h => by
    have := ((h_mem_hyp_686 F K hK 𝓑 M P j).2 o ho a₀ a₁ ha i hi).1
    rw [h_step_hyp_49996 i hi, h, mul_zero, zero_div] at this
    exact this rfl
  have h_eq_hyp_4880 : ∀ i ∉ insert o (Set.range j), ∀ i' ∉ insert o (Set.range j),
      artin_galois_eq_lem_56 P j o a₀ a₁ i - artin_galois_eq_lem_56 P j o a₀ a₁ i' = coreArithmeticDef_472 P j a₀ o *
        (coreArithmeticDef_472 P j a₁ i * coreArithmeticDef_472 P j a₀ i' - coreArithmeticDef_472 P j a₁ i' * coreArithmeticDef_472 P j a₀ i) /
          (coreArithmeticDef_472 P j a₁ o * coreArithmeticDef_472 P j a₀ i * coreArithmeticDef_472 P j a₀ i') := fun i hi i' hi' =>
    matrix_linear_eq_of_det_lem_72 P j h_matrix_det_eq_zero_hyp (h_step_hyp_35132 a₁ o ho) (h_step_hyp_35132 a₀ i (hout hi).1) (h_step_hyp_35132 a₀ i' (hout hi').1) (h_step_hyp_35132 a₀ o ho)
  have h_step_hyp_14068 : ∀ i ∉ insert o (Set.range j), ∀ i' ∉ insert o (Set.range j), i ≠ i' →
      coreArithmeticDef_472 P j a₁ i * coreArithmeticDef_472 P j a₀ i' - coreArithmeticDef_472 P j a₁ i' * coreArithmeticDef_472 P j a₀ i ≠ 0 := fun i hi i' hi' hii h => by
    have hsub := h_eq_hyp_4880 i hi i' hi'
    rw [h, mul_zero, zero_div, sub_eq_zero] at hsub
    have h1 := ((h_mem_hyp_686 F K hK 𝓑 M P j).2 o ho a₀ a₁ ha i' hi').2 i hi hii
    have h2 := ((h_mem_hyp_686 F K hK 𝓑 M P j).2 o ho a₀ a₁ ha i hi).1
    rw [MatrixLinearNs108, hsub, h1, zero_div] at h2
    exact h2 rfl
  let IsSumExistsPred156 : M → MvPolynomial (M × (𝓑.WittSubspaceNs16 ⊕ 𝓑.WittSubspaceNs16)) ℤ := fun i =>
    mvpolyPolyMatrixDef_4 j a₁ i * mvpolyPolySumDef_56 j a₀ i - mvpolyPolySumDef_56 j a₁ i * mvpolyPolyMatrixDef_4 j a₀ i
  let IsMatrixLinearExistsPred598 : M × M → MvPolynomial (M × (𝓑.WittSubspaceNs16 ⊕ 𝓑.WittSubspaceNs16)) ℤ := fun p =>
    mvpolyPolySumDef_56 j a₁ p.1 * mvpolyPolySumDef_56 j a₀ p.2 - mvpolyPolySumDef_56 j a₁ p.2 * mvpolyPolySumDef_56 j a₀ p.1
  let poly : Unit ⊕ (𝓑.WittSubspaceNs16 × M) ⊕ M ⊕ (M × M) → MvPolynomial (M × (𝓑.WittSubspaceNs16 ⊕ 𝓑.WittSubspaceNs16)) ℤ :=
    Sum.elim (fun _ => (mvpolyPolyMatrixDef_108 j).det) (Sum.elim (fun p => mvpolyPolySumDef_56 j p.1 p.2) (Sum.elim IsSumExistsPred156 IsMatrixLinearExistsPred598))
  let valid : Unit ⊕ (𝓑.WittSubspaceNs16 × M) ⊕ M ⊕ (M × M) → Prop :=
    Sum.elim (fun _ => True) (Sum.elim (fun p => p.2 ∉ Set.range j) (Sum.elim (fun i => i ∉ insert o (Set.range j))
      fun p => p.1 ∉ insert o (Set.range j) ∧ p.2 ∉ insert o (Set.range j) ∧ p.1 ≠ p.2))
  let 𝒰 : Finset P.L := (Finset.univ.filter valid).image fun τ => MvPolynomial.aeval (mvpolyPolyAbsDef P) (poly τ)
  have h_mem_hyp_3358 : ∀ τ, valid τ → MvPolynomial.aeval (mvpolyPolyAbsDef P) (poly τ) ∈ 𝒰 := fun τ h =>
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have hQ : ∀ i, MvPolynomial.aeval (mvpolyPolyAbsDef P) (IsSumExistsPred156 i) =
      sumDef_124 P j a₁ i * coreArithmeticDef_472 P j a₀ i - coreArithmeticDef_472 P j a₁ i * sumDef_124 P j a₀ i := fun i => by
    simp [IsSumExistsPred156, mvpoly_poly_eq_lem_1274, mvpoly_poly_eq_lem_2218]
  have hR : ∀ p : M × M, MvPolynomial.aeval (mvpolyPolyAbsDef P) (IsMatrixLinearExistsPred598 p) =
      coreArithmeticDef_472 P j a₁ p.1 * coreArithmeticDef_472 P j a₀ p.2 - coreArithmeticDef_472 P j a₁ p.2 * coreArithmeticDef_472 P j a₀ p.1 := fun p => by
    simp [IsMatrixLinearExistsPred598, mvpoly_poly_eq_lem_1274]
  have coeff_ne_zero_of_val_lem : ∀ τ, valid τ → MvPolynomial.aeval (mvpolyPolyAbsDef P) (poly τ) ≠ 0 := by
    rintro (_ | ⟨a, i⟩ | i | ⟨i, i'⟩) h
    · simpa [poly, matrix_det_eq_of_mvpoly_poly_lem_32] using h_matrix_det_eq_zero_hyp
    · simpa [poly, mvpoly_poly_eq_lem_1274] using h_step_hyp_35132 a i h
    · simpa [poly, hQ] using h_ne_zero_hyp_604 i h
    · simpa [poly, hR] using h_step_hyp_14068 i h.1 i' h.2.1 h.2.2
  have hc : Fintype.card 𝓑.WittSubspaceNs16 ≤ g := hS.card_le
  have norm_le_lem_26 : 2 ≤ Fintype.card 𝓑.WittSubspaceNs16 := Fintype.one_lt_card_iff.2 ⟨a₀, a₁, ha⟩
  have val_fld_4290 : (g + 2) ^ 3 ≤ G^[10] g := by
    have h1 : (g + 2) ^ 3 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : G g ≤ G^[10] g := by simpa using hmono 1 10 g g (by norm_num) le_rfl
    exact h1.trans ((hG.2 g).trans h2)
  have hcg : Fintype.card 𝓑.WittSubspaceNs16 * (1 + Fintype.card 𝓑.WittSubspaceNs16) ≤ g * (1 + g) := Nat.mul_le_mul hc (by omega)
  have prop_fld_212 : 2 * (g * (1 + g)) + 2 * g + 3 ≤ (g + 2) ^ 3 := by nlinarith [Nat.zero_le (g * g * g)]
  have hsize : Fintype.card 𝓑.WittSubspaceNs16 * (1 + Fintype.card 𝓑.WittSubspaceNs16) + 1 + Fintype.card 𝓑.WittSubspaceNs16 +
      (Fintype.card 𝓑.WittSubspaceNs16 * (1 + Fintype.card 𝓑.WittSubspaceNs16) + 1 + Fintype.card 𝓑.WittSubspaceNs16) + 1 ≤ G^[10] g := by omega
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ τ, Bounded2 (Fintype.card 𝓑.WittSubspaceNs16 * (1 + Fintype.card 𝓑.WittSubspaceNs16) + 1 + Fintype.card 𝓑.WittSubspaceNs16 +
      (Fintype.card 𝓑.WittSubspaceNs16 * (1 + Fintype.card 𝓑.WittSubspaceNs16) + 1 + Fintype.card 𝓑.WittSubspaceNs16) + 1) (poly τ) := by
    rintro (_ | ⟨a, i⟩ | i | ⟨i, i'⟩)
    · exact artin_galois_le_lem_50 h_step_hyp_16512 (by omega) (matrix_det_eq_lem_150 h_step_hyp_16512 (mvpolyPolyMatrixDef_108 (M := M) j) fun b c => mvpoly_poly_coeff_lt_lem_30 h_step_hyp_16512 _)
    · exact artin_galois_le_lem_50 h_step_hyp_16512 (by omega) (matrix_linear_prop_of_mvpoly_poly_lem_226 j h_step_hyp_16512 a i).1
    · exact matrix_eq_lem_338 h_step_hyp_16512 (norm_le_lem_362 h_step_hyp_16512 (matrix_linear_prop_of_mvpoly_poly_lem_226 j h_step_hyp_16512 a₁ i).2 (matrix_linear_prop_of_mvpoly_poly_lem_226 j h_step_hyp_16512 a₀ i).1)
        (norm_le_lem_362 h_step_hyp_16512 (matrix_linear_prop_of_mvpoly_poly_lem_226 j h_step_hyp_16512 a₁ i).1 (matrix_linear_prop_of_mvpoly_poly_lem_226 j h_step_hyp_16512 a₀ i).2)
    · exact matrix_eq_lem_338 h_step_hyp_16512 (norm_le_lem_362 h_step_hyp_16512 (matrix_linear_prop_of_mvpoly_poly_lem_226 j h_step_hyp_16512 a₁ i).1 (matrix_linear_prop_of_mvpoly_poly_lem_226 j h_step_hyp_16512 a₀ i').1)
        (norm_le_lem_362 h_step_hyp_16512 (matrix_linear_prop_of_mvpoly_poly_lem_226 j h_step_hyp_16512 a₁ i').1 (matrix_linear_prop_of_mvpoly_poly_lem_226 j h_step_hyp_16512 a₀ i).1)
  have sumDef_588 : (fun p : M × Fin (Fintype.card (𝓑.WittSubspaceNs16 ⊕ 𝓑.WittSubspaceNs16)) => P.x (.inr p.1) (Φ p.2)) ∘
      (fun p : M × (𝓑.WittSubspaceNs16 ⊕ 𝓑.WittSubspaceNs16) => (p.1, e p.2)) = mvpolyPolyAbsDef P := by
    funext p
    simp [Φ, mvpolyPolyAbsDef]
  refine ⟨Fintype.card (𝓑.WittSubspaceNs16 ⊕ 𝓑.WittSubspaceNs16), Φ, 𝒰, ?_, ?_, ?_, ?_⟩
  · have h1 : 𝒰.card ≤ Fintype.card (Unit ⊕ (𝓑.WittSubspaceNs16 × M) ⊕ M ⊕ (M × M)) :=
      Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit] at h1 ⊢
    have h2 : Fintype.card 𝓑.WittSubspaceNs16 * Fintype.card M ≤ g * g := Nat.mul_le_mul hc hM
    have h3 : Fintype.card M * Fintype.card M ≤ g * g := Nat.mul_le_mul hM hM
    have h4 : 2 * (g * g) + 3 * g + 1 ≤ (g + 2) ^ 3 := by nlinarith [Nat.zero_le (g * g * g)]
    omega
  · intro f
    change CoreArithmeticNs42 F 𝓑.t y _ _ (Sum.elim 𝓑.s (fun b => 𝓑.D (𝓑.s b)) (e.symm f))
    generalize e.symm f = s
    rcases s with b | b
    exacts [(matrix_linear_prop_lem_1020 h_step_hyp_30772 hG h_step_hyp_21180 hS le_rfl b).1, (matrix_linear_prop_lem_1020 h_step_hyp_30772 hG h_step_hyp_21180 hS le_rfl b).2]
  · intro u hu
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hu
    have core_arithmetic_eq_lem_15176 := (Finset.mem_filter.1 hτ).2
    refine ⟨coeff_ne_zero_of_val_lem τ core_arithmetic_eq_lem_15176, matrix_linear_prop_lem_2120 h_step_hyp_16512 (fun p : M × (𝓑.WittSubspaceNs16 ⊕ 𝓑.WittSubspaceNs16) => (p.1, e p.2)) ?_ hsize⟩
    rw [sumDef_588]
    exact ⟨poly τ, 1, matrix_linear_eq_of_mvpoly_poly_lem_444 τ, artin_galois_le_lem_50 h_step_hyp_16512 (by omega) (matrix_lt_lem_32 h_step_hyp_16512), by simp, by simp⟩
  · intro x z hx hz hU
    have core_arithmetic_eq_lem_15176 : ∀ τ, valid τ → z.val (MvPolynomial.aeval (mvpolyPolyAbsDef P) (poly τ)) ≠ 0 := fun τ h => hU _ (h_mem_hyp_3358 τ h)
    have matrix_det_prod_le_lem_8 : z.val (matrixDef_182 P j).det ≠ 0 := by
      have := core_arithmetic_eq_lem_15176 (Sum.inl ()) trivial
      simpa [poly, matrix_det_eq_of_mvpoly_poly_lem_32] using this
    have h_step_hyp_29394 : ∀ a, ∀ i ∉ Set.range j, z.val (coreArithmeticDef_472 P j a i) ≠ 0 := fun a i hi => by
      have := core_arithmetic_eq_lem_15176 (Sum.inr (Sum.inl (a, i))) hi
      simpa [poly, mvpoly_poly_eq_lem_1274] using this
    have h_step_hyp_5248 : ∀ i ∉ insert o (Set.range j), z.val (sumDef_124 P j a₁ i * coreArithmeticDef_472 P j a₀ i -
        coreArithmeticDef_472 P j a₁ i * sumDef_124 P j a₀ i) ≠ 0 := fun i hi => by
      have := core_arithmetic_eq_lem_15176 (Sum.inr (Sum.inr (Sum.inl i))) hi
      simpa [poly, hQ] using this
    have coreArithmeticDef_2690 : ∀ i ∉ insert o (Set.range j), ∀ i' ∉ insert o (Set.range j), i ≠ i' →
        z.val (coreArithmeticDef_472 P j a₁ i * coreArithmeticDef_472 P j a₀ i' - coreArithmeticDef_472 P j a₁ i' * coreArithmeticDef_472 P j a₀ i) ≠ 0 :=
      fun i hi i' hi' hii => by
        have := core_arithmetic_eq_lem_15176 (Sum.inr (Sum.inr (Sum.inr (i, i')))) ⟨hi, hi', hii⟩
        simpa [poly, hR] using this
    refine ⟨?_, fun a => ?_, fun i hi => ⟨?_, ?_, fun i' hi' hii => ?_⟩⟩
    · have h_step_hyp_1538 : ∀ b c, matrixDef_182 P j b c ∈ z.A ∧ z.val (matrixDef_182 P j b c) = value_2 (x (j c)) (𝓑.s b) :=
        fun b c => by
          have hs : 𝓑.s b ∈ (x (j c)).1 := by simpa [Φ] using (hx (j c)).2 (e (Sum.inl b))
          simpa [matrixDef_182, suppCoeffDef] using hz.mem (.inr (j c)) (𝓑.s b) hs
      have hm : (Matrix.of fun b c => z.val (matrixDef_182 P j b c)) = Matrix.of fun b c => value_2 (x (j c)) (𝓑.s b) := by
        ext b c
        simp [(h_step_hyp_1538 b c).2]
      intro h0
      apply matrix_det_prod_le_lem_8
      rw [det_mem_of_matrix_lem_30 z (matrixDef_182 P j) fun b c => (h_step_hyp_1538 b c).1, hm]
      exact h0
    · rw [det_eq_lem_272]
      exact matrix_linear_ne_zero_lem_702 z (matrix_linear_ne_zero_lem_312 z hz.inv matrix_det_prod_le_lem_8) (h_step_hyp_29394 a o ho)
    · rw [det_eq_lem_272]
      exact matrix_linear_ne_zero_lem_702 z (matrix_linear_ne_zero_lem_312 z hz.inv matrix_det_prod_le_lem_8) (h_step_hyp_29394 a₀ i (hout hi).1)
    · rw [h_step_hyp_49996 i hi]
      exact matrix_linear_ne_zero_lem_304 z hz.inv (matrix_linear_ne_zero_lem_702 z (matrix_linear_ne_zero_lem_702 z matrix_det_prod_le_lem_8 (h_step_hyp_29394 a₀ o ho)) (h_step_hyp_5248 i hi))
        (matrix_linear_ne_zero_lem_702 z (h_step_hyp_29394 a₁ o ho) (abs_ne_zero_lem_26 z (h_step_hyp_29394 a₀ i (hout hi).1) 3))
    · intro heq
      have hr : ∀ l ∉ insert o (Set.range j), z.val (artin_galois_eq_lem_56 P j o a₀ a₁ l) ≠ 0 := fun l hl => by
        rw [witt_subspace_eq_of_fin_place_lem_36 P j h_matrix_det_eq_zero_hyp (h_step_hyp_35132 a₁ o ho) (h_step_hyp_35132 a₀ l (hout hl).1) (h_step_hyp_35132 a₀ o ho)]
        exact matrix_linear_ne_zero_lem_304 z hz.inv (matrix_linear_ne_zero_lem_702 z (h_step_hyp_29394 a₁ l (hout hl).1) (h_step_hyp_29394 a₀ o ho))
          (matrix_linear_ne_zero_lem_702 z (h_step_hyp_29394 a₁ o ho) (h_step_hyp_29394 a₀ l (hout hl).1))
      have hd : z.val (artin_galois_eq_lem_56 P j o a₀ a₁ i - artin_galois_eq_lem_56 P j o a₀ a₁ i') ≠ 0 := by
        rw [h_eq_hyp_4880 i hi i' hi']
        exact matrix_linear_ne_zero_lem_304 z hz.inv (matrix_linear_ne_zero_lem_702 z (h_step_hyp_29394 a₀ o ho) (coreArithmeticDef_2690 i hi i' hi' hii))
          (matrix_linear_ne_zero_lem_702 z (matrix_linear_ne_zero_lem_702 z (h_step_hyp_29394 a₁ o ho) (h_step_hyp_29394 a₀ i (hout hi).1)) (h_step_hyp_29394 a₀ i' (hout hi').1))
      rw [matrix_linear_ne_zero_lem_736 z (matrix_linear_mem_lem_110 z (hr i hi)) (matrix_linear_mem_lem_110 z (hr i' hi')), heq, sub_self] at hd
      exact hd rfl

private lemma lin_indep_prop_lem_12 (h_subset_hyp_122 : SchemesCurvesNs258) {𝓑 : CombinatoricsGraphNs10 F K} {y : K} {H : ℝ}
    {q : 𝓑.WittSubspaceNs16 → points_2 F K} (hq : SchemesCurvesNs390 𝓑 q) (hp : ∀ b, WittSubspaceSystemNs 𝓑 y H (q b)) :
    LinearIndependent F 𝓑.s := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have core_arithmetic_eq_lem_15176 : Matrix.mulVec (Matrix.of fun r b => value_2 (q r) (𝓑.s b)) c = 0 := by
    funext r
    obtain ⟨φ, hφ, hconst, -⟩ := (h_subset_hyp_122 F K).1 (q r)
    have ht : 𝓑.t ∈ (q r).1 := ((hp r).2.2 𝓑.t (Or.inl rfl)).1
    have hs : ∀ a, 𝓑.s a ∈ (q r).1 := fun a =>
      mul_mem (pow_mem ht _) ((hp r).2.2 _ (Or.inr (Or.inr (Or.inr ⟨a.1, rfl⟩)))).1
    have abs_eq_lem_1044 : ∀ a, algebraMap F K (c a) ∈ (q r).1 := fun a => (q r).2.1 (c a)
    let v : (q r).1 := ∑ a, ⟨algebraMap F K (c a), abs_eq_lem_1044 a⟩ * ⟨𝓑.s a, hs a⟩
    have hvc : (v : K) = ∑ a, c a • 𝓑.s a := by simp [v, Algebra.smul_def]
    have abs_sum_le_lem_246 : v = 0 := Subtype.ext (by rw [hvc, hc]; rfl)
    have h := congrArg φ abs_sum_le_lem_246
    rw [map_zero, map_sum] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, hφ, hφ]
    simp only [hconst]
    ring
  intro b
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hq.2.2 core_arithmetic_eq_lem_15176) b

end CoreArithmeticNs2976

theorem matrix_linear_eq_lem_11968 : IsArtinGaloisEqPred1584 := by
  intro h_step_hyp_30772 h_step_hyp_16512 h_subset_hyp_122 h_le_hyp_5934 h_mem_hyp_686 G G' hL h_step_hyp_21180 F K _ _ _ _ 𝓑 P₀ y g H₀ H q M _ _ P j o a₀ a₁ hS _ hq hn hM ho ha
  classical
  have hG : CoreArithmeticNs3170 G := hL.1
  obtain ⟨-, -, -, hmono, -, -⟩ := h_step_hyp_30772 G hG
  have hle : G^[10] g ≤ G' g := (hmono 10 99 g g (by norm_num) le_rfl).trans (hL.2 g)
  have h_step_hyp_334 : 0 ≤ H₀ := (artin_galois_le_lem_326 P₀).trans hS.height_le
  obtain ⟨n, Φ, 𝒰, hc, hR, hU, hA⟩ := matrix_linear_prop_of_lin_indep_card_lem_2 h_step_hyp_30772 h_le_hyp_5934 h_mem_hyp_686 h_step_hyp_16512 hG h_step_hyp_21180 𝓑 P₀ y g H₀ H q M P j o a₀ a₁
    hS (lin_indep_prop_lem_12 h_subset_hyp_122 hn hq) hM ho ha
  refine ⟨n, Φ, 𝒰, ∅, hc.trans hle, fun f => artin_galois_prop_lem_2054 (hR f) hle ?_, fun u hu => by
    obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, he⟩ := (hU u hu).2
    exact ⟨(hU u hu).1, a, b, artin_galois_le_lem_50 h_step_hyp_16512 hle ha, artin_galois_le_lem_50 h_step_hyp_16512 hle hb, polynomial_rings_eq_lem_496, he⟩, by simp, fun x z hx hz hu =>
      hA x z (fun i => (hx i).2) hz hu⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by linarith)

end Corollaries.Curves
