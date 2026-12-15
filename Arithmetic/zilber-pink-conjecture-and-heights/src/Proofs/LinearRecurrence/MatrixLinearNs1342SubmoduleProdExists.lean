import Proofs.CoreArithmetic.MatrixLinearNs1342SumEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1342
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : IsMvpolyPolyEqPred104 r} {s : Finset (IsMvpolyPolyEqPred104 r)} {col I : Finset (Fin r)} {i : Fin r}
variable {n : ℕ} {g : Fin n → Fin r} (w : MatrixLinearNs2862 A ϖ s col) (c : A.submatrix g g = CartanMatrix.A n)
include w c
theorem submodule_prod_exists_of_matrix_det_lem {η : Fin r → ℂ} (val_fld_3528 : ∀ i, η i ≠ 0) (m₀ : IsMvpolyPolyEqPred104 r) (x : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (d : x.det = 1) :
    (∀ m ∈ s, complex_analytic_eq_lem_4 A ϖ g m = {0} → PolynomialRingsNs8 A ϖ s g x * MatrixLinearNs540 s g m = MatrixLinearNs540 s g m * x) ∧
    (∀ C, CoreArithmeticNs782 (complexAnalyticDef_6 A ϖ s col (univ.image g)) C → C * PolynomialRingsNs8 A ϖ s g x = PolynomialRingsNs8 A ϖ s g x * C) ∧
    (∀ W : Submodule ℂ (CombinatoricsGraphNs978 s), (∀ X ∈ complexAnalyticDef_6 A ϖ s col (univ.image g), AbelianHeightsNs16 X W) → ∃ G', G' * PolynomialRingsNs8 A ϖ s g x = 1 ∧ MatrixLinearNs1586 W (PolynomialRingsNs8 A ϖ s g x) G') ∧
    ∀ y, yᵀ * (diagonal fun k => ∏ i, η i ^ (m₀ + IsHasSumEqPred g k) i) * x = (diagonal fun k => ∏ i, η i ^ (m₀ + IsHasSumEqPred g k) i) →
      (PolynomialRingsNs8 A ϖ s g y)ᵀ * (diagonal fun p : s => ∏ i, η i ^ p.1 i) * PolynomialRingsNs8 A ϖ s g x = diagonal fun p : s => ∏ i, η i ^ p.1 i := by
  have ad : ∀ u v : IsMvpolyPolyEqPred104 r, ∏ i, η i ^ (u + v) i = (∏ i, η i ^ u i) * ∏ i, η i ^ v i := fun u v => by
    simp only [Pi.add_apply, zpow_add₀ (val_fld_3528 _), prod_mul_distrib]
  have nz : ∀ u : IsMvpolyPolyEqPred104 r, ∏ i, η i ^ u i ≠ 0 := fun u => prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (val_fld_3528 i)
  revert x
  refine core_arithmetic_prop_of_matrix_det_lem_8 ?_ fun a b t x matrixLinearDef_184 ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792⟩ => ?_
  · rw [matrix_eq_lem_3008 w c]
    refine ⟨by simp, by simp, fun W _ => ⟨1, by simp [MatrixLinearNs1586]⟩, fun y e => ?_⟩
    rw [transpose_eq_one.1 ((isUnit_diagonal.2 (Pi.isUnit_iff.2 fun k => (nz _).isUnit)).mul_right_cancel
      ((mul_one _).symm.trans (e.trans (one_mul _).symm))), matrix_eq_lem_3008 w c]
    simp
  have ne : a ≠ b := by rintro rfl; simp [MatrixLinearNs42] at matrixLinearDef_184
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := core_arithmetic_eq_zero_lem_980 (g := g) w matrixLinearDef_184
  rw [core_arithmetic_eq_of_matrix_lem_372 w c matrixLinearDef_184]
  refine ⟨fun m u e => ?_, fun C k => Commute.mul_right (core_arithmetic_le_lem_2850 C k) ((Commute.one_right C).add_right (Commute.smul_right (k _ n1) t)),
    fun W k => ?_, fun y e => ?_⟩
  · rw [Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, ConvexMeasureNs918 w c u e ne, ← Matrix.mul_assoc, ← core_arithmetic_le_lem_4728 m u e,
      Matrix.mul_assoc, transvection, Matrix.mul_add _ 1, Matrix.mul_one, ← Matrix.mul_smul, smul_single, smul_eq_mul, mul_one]
  · obtain ⟨G', g1, g2⟩ := core_arithmetic_le_lem_3670 W k
    refine ⟨_, ?_, g2.mul (wittSubspaceDef_454 (k _ n1) polynomial_rings_not_lem_24 t)⟩
    rw [mul_assoc, ← mul_assoc G', g1, one_mul]
    simp [add_mul, mul_add, polynomial_rings_not_lem_24]
  have k := core_arithmetic_eq_lem_21766 (s := s) (g := g) (a := a) (b := b) (d := fun p => ∏ i, η i ^ p.1 i)
    (d' := (∏ i, η i ^ (IsHasSumEqPred g b - IsHasSumEqPred g a) i) • fun p => ∏ i, η i ^ p.1 i) fun p q e => by rw [e, ad, mul_comm]; rfl
  have k' : ∏ i, η i ^ (m₀ + IsHasSumEqPred g b) i = (∏ i, η i ^ (m₀ + IsHasSumEqPred g a) i) * ∏ i, η i ^ (IsHasSumEqPred g b - IsHasSumEqPred g a) i := by
    rw [← ad, add_add_sub_cancel]
  have z := nz (IsHasSumEqPred g b - IsHasSumEqPred g a)
  generalize ∏ i, η i ^ (IsHasSumEqPred g b - IsHasSumEqPred g a) i = κ at k k' z
  have := core_arithmetic_le_lem_3792 (y * transvection b a (t / κ)) (by
    have := congrArg (· * transvection a b (-t)) e
    simp only [mul_assoc, transvection_mul_transvection_same _ _ ne, add_neg_cancel, transvection_zero, mul_one] at this
    rw [transpose_mul, mul_assoc, mul_assoc, this]
    ext i j
    simp only [transvection, transpose_add, transpose_one, transpose_single, mul_add, add_mul, mul_one, one_mul, ← mul_assoc,
      single_mul_mul_single, diagonal_apply_ne _ ne.symm, Matrix.add_apply, mul_diagonal, diagonal_mul, single_apply]
    grind)
  rw [← mul_one y, ← transvection_zero b a, ← add_neg_cancel (t / κ), ← transvection_mul_transvection_same _ _ ne.symm,
    ← mul_assoc y, core_arithmetic_eq_of_matrix_lem_372 w c matrixLinearDef_184.symm, transpose_mul, mul_assoc _ _ᵀ, mul_assoc, ← mul_assoc _ (PolynomialRingsNs8 A ϖ s g x), this]
  simp only [transpose_add, transpose_one, transpose_smul, matrix_eq_lem_584, mul_add, add_mul, mul_one, one_mul, smul_mul_assoc,
    mul_smul_comm, ← mul_assoc, k, diagonal_smul]
  simp only [mul_assoc, polynomial_rings_not_lem_24, mul_zero, smul_zero]
  match_scalars <;> field_simp <;> ring

omit w c
theorem IsSuppAbsLePred : IsSubmoduleAbsExistsPred60 := by
  intro r A ϖ s col E η μ w hη _ I' π n g ⟨⟨c, _, h_step_hyp_1028⟩, ⟨m₀, h₀, e₀, s₀⟩, sep, iso⟩ cn
  have val_fld_3528 : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  have c₀ : complex_analytic_eq_lem_4 A ϖ g m₀ = {0} := Finset.ext fun k => by
    have a := fun i => (s₀ i).symm.trans (core_arithmetic_mem_lem_354 w c h₀ i)
    have b := a ⟨0, by omega⟩
    induction k using Fin.induction with
    | zero => simp at b; grind
    | succ i ih => have := a i; simp at this ih ⊢; grind
  have o : ∀ m a b, IsPolynomialRingsIffPred48 I' (m + (IsHasSumEqPred g b - IsHasSumEqPred g a)) = IsPolynomialRingsIffPred48 I' m := fun m a b => matrix_linear_mem_lem_666.trans (add_eq_left.2 (sum_eq_zero
    fun j u => core_arithmetic_eq_zero_lem_844 j fun v => mem_compl.1 u (forall_mem_image (p := (· ∈ I')).2 (fun i _ => h_step_hyp_1028 i) j v)))
  have o' : ∀ m k, IsPolynomialRingsIffPred48 I' (m + IsHasSumEqPred g k) = IsPolynomialRingsIffPred48 I' m := fun m k => by simpa [core_arithmetic_eq_zero_lem_1022] using o m 0 k
  let U' : Finset s := {p | Even (IsPolynomialRingsIffPred48 I' p.1 + π) ∧ #(complex_analytic_eq_lem_4 A ϖ g p) = 1}
  have mU : ∀ p, p ∈ U' ↔ Even (IsPolynomialRingsIffPred48 I' p.1 + π) ∧ #(complex_analytic_eq_lem_4 A ϖ g p) = 1 := by simp [U']
  have supp_coeff_eq_lem_16 : ∀ p ∈ U', ∃ k, ∃ m ∈ s, (Even (IsPolynomialRingsIffPred48 I' m + π) ∧ complex_analytic_eq_lem_4 A ϖ g m = {0}) ∧ complex_analytic_eq_lem_4 A ϖ g p = {k} ∧ p.1 = m + IsHasSumEqPred g k := fun p u => by
    obtain ⟨k, e⟩ := card_eq_one.1 ((mU p).1 u).2
    exact ⟨k, _, (core_arithmetic_mem_lem_452 w c p.2 e 0).1, ⟨(o _ _ _).symm ▸ ((mU p).1 u).1, (core_arithmetic_mem_lem_452 w c p.2 e 0).2⟩, e, by simp [core_arithmetic_eq_zero_lem_1022]⟩
  have pB : ∀ m ∈ s, Even (IsPolynomialRingsIffPred48 I' m + π) → complex_analytic_eq_lem_4 A ϖ g m = {0} → idealSumDef U' * MatrixLinearNs540 s g m = MatrixLinearNs540 s g m := fun m a b e => Matrix.ext fun p k => by
    rw [idealSumDef, diagonal_mul, MatrixLinearNs540, of_apply]
    by_cases q : p.1 = m + IsHasSumEqPred g k
    · rw [if_pos ((mU p).2 (by rw [q, o', (IsIdealAbsExistsPred w c a e k).2]; exact ⟨b, rfl⟩)), one_mul]
    · rw [if_neg q, mul_zero]
  have mvpolyPolyDef_574 : ∀ C, CoreArithmeticNs782 (complexAnalyticDef_6 A ϖ s col (univ.image g)) C → ∀ p q, C p q ≠ 0 → complex_analytic_eq_lem_4 A ϖ g p = complex_analytic_eq_lem_4 A ϖ g q := fun C k p q z =>
    core_arithmetic_eq_lem_22074 fun i => (w.matrix_linear_eq_zero_lem_1278 (k _ (submodule_matrix_sum_lt_lem (w.matrix_linear_eq_zero_lem_142 (mem_image_of_mem g (mem_univ i))).2)) z).1
  have h_le_hyp_6934 : CoreArithmeticNs782 (complexAnalyticDef_6 A ϖ s col (univ.image g)) (idealSumDef U') := core_arithmetic_eq_lem_2160 w fun a b ne => (core_arithmetic_eq_lem_21766 fun p q e => by
    have := (core_arithmetic_iff_lem_942 w c p.2 ne).1 (e ▸ q.2)
    simp only [mU, e, o, core_arithmetic_eq_lem_14992 w c p.2 ne (e ▸ q.2), card_insert_of_notMem (mt mem_of_mem_erase this.2), card_erase_add_one this.1]).symm
  let u : Fin (n + 1) → s := fun k => ⟨_, (IsIdealAbsExistsPred w c h₀ c₀ k).1⟩
  have matrixLinearDef_486 : ∀ x : CombinatoricsGraphNs978 s, x.submatrix u u = (MatrixLinearNs540 s g m₀)ᵀ * x * MatrixLinearNs540 s g m₀ := fun x => Matrix.ext fun a b =>
    ((coreArithmeticDef_2210 w c h₀ c₀ _ a b).trans ((congrFun₂ (transpose_mul xᵀ _) a _).symm.trans (coreArithmeticDef_2210 w c h₀ c₀ _ _ a))).symm
  refine ⟨U', ⟨fun p a => matrix_linear_iff_of_matrix_lem_58.2 ((mU p).1 a).1, h_le_hyp_6934, fun C k => matrix_linear_iff_lem_452 fun p q z => ?_, fun X m z => ?_⟩, fun σ C k =>
    matrix_linear_iff_lem_452 fun p q z => ?_, PolynomialRingsNs8 A ϖ s g (of fun a b => .X (u a, u b)), ?_⟩
  · have a := fun j m => (w.matrix_linear_eq_zero_lem_1278 (k _ (submodule_matrix_sum_lt_lem (w.matrix_linear_eq_zero_lem_142 (i := j) m).2)) z).1
    have := sep _ p.2 _ q.2 a
    simp only [mU, core_arithmetic_eq_lem_22074 fun i => a _ (h_step_hyp_1028 i)]
    grind
  · refine (((w.matrix_linear_le_lem_2338 cn).min (_ ⊓ LinearMap.ker (LinearMap.mulRight ℂ (idealSumDef U'))) inf_le_left fun Y a Z b => ⟨w.sum_eq_lem_6 Y a Z b.1, ?_⟩).resolve_right
      fun e => ?_).le ⟨m, z⟩
    · show (Y * Z - Z * Y) * idealSumDef U' = 0
      rw [sub_mul, mul_assoc, mul_assoc, ← h_le_hyp_6934 Y a, ← mul_assoc Z, show Z * idealSumDef U' = 0 from b.2, mul_zero, zero_mul, sub_zero]
    · have := congrFun₂ (e.ge (submodule_matrix_sum_lt_lem (w.matrix_linear_eq_zero_lem_142 (mem_image_of_mem g (mem_univ ⟨0, by omega⟩))).2)).2 ⟨m₀, h₀⟩ ⟨m₀, h₀⟩
      simp [matrix_linear_eq_zero_lem_1400, idealSumDef, mU, e₀, c₀, s₀ _] at this
  · simp only [idealSumDef, mul_diagonal, diagonal_mul, mul_ne_zero_iff, ite_ne_right_iff] at z
    obtain ⟨⟨linear_recurrence_eq_lem_486, m, a1, a2, a3, polynomial_rings_le_lem_1128⟩, l, m', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := And.intro (supp_coeff_eq_lem_16 p z.1.1.1) (supp_coeff_eq_lem_16 q z.2.1)
    have st : ∀ m ∈ s, complex_analytic_eq_lem_4 A ϖ g m = {0} → Std A ϖ g 0 m := fun m a e i => by simp [core_arithmetic_mem_lem_354 w c a, e]
    simp only [polynomial_rings_le_lem_1128, polynomial_rings_exists_lem_690, add_dotProduct, singleton_injective (a3.symm.trans ((mvpolyPolyDef_574 C k p q z.1.2).trans polynomial_rings_eq_lem_3516)),
      iso _ ⟨σ, rfl⟩ m a1 m' mvpoly_poly_eq_lem_1986 a2.1 polynomial_rings_eq_lem_4406.1 (st m a1 a2.2) (st m' mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406.2)]
  intro G
  have h_le_hyp_10430 : ∀ x, G x = PolynomialRingsNs8 A ϖ s g (x.submatrix u u) := fun x => Matrix.ext fun p q => by
    simp only [G, PolynomialRingsNs8, map_apply, of_apply]
    split_ifs
    · refine (matrix_linear_eq_lem_9498 (MvPolynomial.aeval (R := ℤ) fun i : s × s => x i.1 i.2).toRingHom _ _ _).trans ?_
      congr 1
      ext a b
      simp
    · exact map_zero _
  simp only [h_le_hyp_10430]
  refine ⟨by rw [matrixLinearDef_486, Matrix.mul_one, complexAnalyticDef_78 w c h₀ c₀, matrix_eq_lem_3008 w c], fun x x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 core_arithmetic_le_lem_306 => ?_⟩
  have h_mem_hyp_2718 : ∀ m ∈ s, Even (IsPolynomialRingsIffPred48 I' m + π) → complex_analytic_eq_lem_4 A ϖ g m = {0} → x * MatrixLinearNs540 s g m = MatrixLinearNs540 s g m * x.submatrix u u := fun m a b e => by
    have t := congrArg transpose (pB _ h₀ e₀ c₀)
    rw [transpose_mul, idealSumDef, diagonal_transpose] at t
    have := congrArg (· * MatrixLinearNs540 s g m₀) (core_arithmetic_le_lem_5742 (MatrixLinearNs540 s g m * (MatrixLinearNs540 s g m₀)ᵀ) (core_arithmetic_eq_lem_2160 w fun a' b' ne => by
      rw [← Matrix.mul_assoc, ConvexMeasureNs918 w c a e ne, Matrix.mul_assoc, ← matrix_eq_lem_584, ← transpose_mul, ConvexMeasureNs918 w c h₀ c₀ ne.symm, transpose_mul,
        transpose_single, Matrix.mul_assoc]))
    rw [← Matrix.mul_assoc (idealSumDef U'), pB m a b e, Matrix.mul_assoc (MatrixLinearNs540 s g m), idealSumDef, t] at this
    simpa only [matrixLinearDef_486, Matrix.mul_assoc, complexAnalyticDef_78 w c h₀ c₀, Matrix.mul_one] using this.symm
  have d1 : (x.submatrix u u).det = 1 := by
    refine core_arithmetic_le_lem_306 _ (Set.mem_of_eq_of_mem (det_eq_prod_roots_charpoly _) (multiset_prod_mem (S := Submonoid.closure _) _
      fun t a => Submonoid.subset_closure ?_)) ?_
    · obtain ⟨v, v0, v1⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ t).symm.trans (Polynomial.isRoot_of_mem_roots a))
      refine fun k => v0 ?_
      rw [← one_mulVec v, ← complexAnalyticDef_78 w c h₀ c₀, ← mulVec_mulVec, mulVec_injective_iff_isUnit.2 k (a₁ := MatrixLinearNs540 s g m₀ *ᵥ v) (a₂ := 0) (by
        rw [mulVec_mulVec, Matrix.sub_mul, h_mem_hyp_2718 _ h₀ e₀ c₀, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
          smul_eq_mul_diagonal, ← Matrix.mul_sub, ← mulVec_mulVec, mulVec_zero]
        exact (congrArg _ v1).trans (mulVec_zero _)), mulVec_zero]
    let M := {p : s // Even (IsPolynomialRingsIffPred48 I' p.1 + π) ∧ complex_analytic_eq_lem_4 A ϖ g p = {0}}
    let e : Fin (n + 1) × M → {p : s // Even (IsPolynomialRingsIffPred48 I' p.1 + π) ∧ #(complex_analytic_eq_lem_4 A ϖ g p) = 1} := fun z => ⟨⟨_, (IsIdealAbsExistsPred w c z.2.1.2 z.2.2.2 z.1).1⟩,
      (o' _ _).symm ▸ z.2.2.1, congrArg card (IsIdealAbsExistsPred w c z.2.1.2 z.2.2.2 z.1).2⟩
    have matrixLinearDef_166 : ∀ (a b : M) k l, a.1.1 + IsHasSumEqPred g k = b.1.1 + IsHasSumEqPred g l ↔ l = k ∧ a = b := fun a b k l => ⟨fun z => by
      obtain rfl := singleton_injective ((IsIdealAbsExistsPred w c a.1.2 a.2.2 k).2.symm.trans ((congrArg _ z).trans (IsIdealAbsExistsPred w c b.1.2 b.2.2 l).2))
      exact ⟨rfl, Subtype.ext (Subtype.ext (add_right_cancel z))⟩, fun z => by rw [z.1, z.2]⟩
    have core_arithmetic_le_lem_2382 : ∀ p q : s, ¬ (Even (IsPolynomialRingsIffPred48 I' q.1 + π) ∧ #(complex_analytic_eq_lem_4 A ϖ g q) = 1) → x p q = (1 : CombinatoricsGraphNs978 s) p q := fun p q z => by
      have := congrFun₂ (x1.trans (one_mul _).symm) p q
      rwa [idealSumDef, ← diagonal_one, diagonal_sub, mul_diagonal, mul_diagonal, if_neg (mt (mU q).1 z), sub_zero, mul_one, mul_one] at this
    rw [twoBlockTriangular_det' x _ fun p a q b => (core_arithmetic_le_lem_2382 p q b).trans (one_apply_ne fun z => b (z ▸ a)),
      show x.toSquareBlockProp (fun p : s => ¬ (Even (IsPolynomialRingsIffPred48 I' p.1 + π) ∧ #(complex_analytic_eq_lem_4 A ϖ g p) = 1)) = 1 from Matrix.ext fun p q =>
        (core_arithmetic_le_lem_2382 _ _ q.2).trans (if_congr Subtype.ext_iff.symm rfl rfl), det_one,
      mul_one, ← det_submatrix_equiv_self (Equiv.ofBijective e ⟨fun a b z => have := (matrixLinearDef_166 _ _ _ _).1 (congrArg (·.1.1) z)
        Prod.ext this.1.symm this.2, fun p => let ⟨k, m, a1, a2, _, polynomial_rings_le_lem_1128⟩ := supp_coeff_eq_lem_16 _ ((mU _).2 p.2)
          ⟨(k, ⟨⟨m, a1⟩, a2⟩), Subtype.ext (Subtype.ext polynomial_rings_le_lem_1128.symm)⟩⟩)] at core_arithmetic_le_lem_5916
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨#(univ : Finset M), card_pos.2 ⟨⟨⟨m₀, h₀⟩, e₀, c₀⟩, mem_univ _⟩, ?_⟩
    rw [← prod_const, ← det_blockDiagonal fun _ : M => x.submatrix u u]
    refine (congrArg det (Matrix.ext fun a b => Eq.trans ?_ ((congrFun₂ (h_mem_hyp_2718 _ b.2.1.2 b.2.2.1 b.2.2.2) (e a).1 b.1).symm.trans
      (coreArithmeticDef_2210 w c b.2.1.2 b.2.2.2 x _ b.1)))).trans core_arithmetic_le_lem_5916
    simp [mul_apply, MatrixLinearNs540, e, matrixLinearDef_166, ite_and, blockDiagonal_apply]
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := submodule_prod_exists_of_matrix_det_lem w c val_fld_3528 m₀ _ d1
  refine ⟨Matrix.ext fun p q => ?_, p2, core_arithmetic_ne_zero_lem_70, fun y e => matrix_linear_le_lem_512 _ ?_⟩
  · rw [idealSumDef, mul_diagonal, mul_diagonal]
    split_ifs with a
    · obtain ⟨k, m, a1, a2, -, polynomial_rings_le_lem_1128⟩ := supp_coeff_eq_lem_16 q a
      rw [show q = ⟨_, (IsIdealAbsExistsPred w c a1 a2.2 k).1⟩ from Subtype.ext polynomial_rings_le_lem_1128, ← coreArithmeticDef_2210 w c a1 a2.2 x, ← coreArithmeticDef_2210 w c a1 a2.2 (PolynomialRingsNs8 A ϖ s g _),
        p1 m a1 a2.2, h_mem_hyp_2718 m a1 a2.1 a2.2]
    · simp
  have hB : (MatrixLinearNs540 s g m₀ * diagonal fun k => ∏ i, (η i : ℂ) ^ (m₀ + IsHasSumEqPred g k) i) = (diagonal fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) *
      MatrixLinearNs540 s g m₀ := Matrix.ext fun p k => by
    simp only [mul_diagonal, diagonal_mul, MatrixLinearNs540, of_apply]
    split_ifs with a <;> simp [*]
  rw [transpose_submatrix, matrixLinearDef_486 yᵀ, Matrix.mul_assoc _ (MatrixLinearNs540 s g m₀), hB, Matrix.mul_assoc, Matrix.mul_assoc _ (MatrixLinearNs540 s g m₀),
    ← h_mem_hyp_2718 _ h₀ e₀ c₀, Matrix.mul_assoc, ← Matrix.mul_assoc yᵀ, ← Matrix.mul_assoc (yᵀ * _), e, ← hB, ← Matrix.mul_assoc,
    complexAnalyticDef_78 w c h₀ c₀, Matrix.one_mul]

end PureShimura.MatrixLinearNs1342
