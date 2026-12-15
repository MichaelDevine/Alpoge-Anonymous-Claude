import Proofs.PolynomialRings.GCoreArithmeticNs2390
import Proofs.MatrixLinear.PolynomialRingsNs1402Iff160
import Proofs.ArtinGalois.CoreArithmeticNs1796MvpolyPolyExists
import Proofs.MatrixLinear.MatrixLinearNs1832LogCardSum
set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.G
open MvPolynomial hiding funext
open SmoothHypersurfaces ProjectiveVarieties.GeneralTypeCase ProjectiveVarieties.BirationalCase ProjectiveVarieties.B.PolynomialRingsNs1402
namespace MatrixLinearNs538
variable {K R : Type} [Field K] [Field R] [Algebra K R] {n N : ℕ} {V : ValuationSubring R} (D : Fin n → Derivation K R R)

theorem IsCoreArithmeticLtPred24 {y : Fin N → R} {u : Fin n → R} (h : ∀ i, val_iff_lem_160 D (u i) ∈ Submodule.span V (Set.range fun k => val_iff_lem_160 D (y k)))
    {γ : V.ValueGroup} (hγ : ∀ S : Fin n → Fin N, V.valuation (Matrix.of fun a b => D a (y (S b))).det ≤ γ) :
    V.valuation (Matrix.of fun a b => D a (u b)).det ≤ γ := by
  choose t ht using fun i => (Submodule.mem_span_range_iff_exists_fun V).1 (h i)
  have e : (Matrix.of fun a b => D a (u b)).det =
      ∑ S : Fin n → Fin N, (∏ b, (t b (S b) : R)) * (Matrix.of fun a b => D a (y (S b))).det := by
    have : ∀ a b, D a (u b) = ∑ k, (t b k : R) * D a (y k) := fun a b => by
      have := congrFun (ht b) a
      rw [Finset.sum_apply] at this
      exact this.symm
    simp only [Matrix.det_apply', Matrix.of_apply, this, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ,
      Finset.prod_mul_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun σ _ => by ring
  rw [e]
  refine V.valuation.map_sum_le fun S _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (prod_mem fun b _ => (t b (S b)).2))).trans (hγ S)

def core_arithmetic_prop_lem_12 (o : Over K V) (M : Submodule V (Fin n → R)) : Subalgebra K R where
  carrier := {a | a ∈ V ∧ val_iff_lem_160 D a ∈ M}
  mul_mem' := fun {a b} p q => ⟨mul_mem p.1 q.1, (funext fun k => (D k).leibniz a b :
    val_iff_lem_160 D (a * b) = (⟨a, p.1⟩ : V) • val_iff_lem_160 D b + (⟨b, q.1⟩ : V) • val_iff_lem_160 D a) ▸ M.add_mem (M.smul_mem _ q.2) (M.smul_mem _ p.2)⟩
  add_mem' := fun {a b} p q => ⟨add_mem p.1 q.1, (funext fun k => map_add (D k) a b :
    val_iff_lem_160 D (a + b) = val_iff_lem_160 D a + val_iff_lem_160 D b) ▸ M.add_mem p.2 q.2⟩
  algebraMap_mem' c := ⟨o c, (funext fun k => (D k).map_algebraMap c : val_iff_lem_160 D (algebraMap K R c) = 0) ▸ M.zero_mem⟩

theorem matrix_linear_prop_of_mvpoly_poly_lem_2 (o : Over K V) (M : Submodule V (Fin n → R)) : CoreArithmeticNs2390 (core_arithmetic_prop_lem_12 D o M) V := fun a p => ⟨p.1, fun e =>
  have i : a⁻¹ ∈ V := (V.valuation_le_one_iff _).1 (by rw [map_inv₀, e, inv_one])
  ⟨i, (funext fun k => (D k).leibniz_inv a : val_iff_lem_160 D a⁻¹ = (-(⟨a⁻¹, i⟩ : V) ^ 2) • val_iff_lem_160 D a) ▸ M.smul_mem _ p.2⟩⟩

theorem matrixDef_8 {m : ℕ} {g : R} (h : ∀ O : ValuationSubring R, Over K O → UniformBounds.ArtinGaloisNs1958 D O m g 1) : GT.Regular2 D m g := fun O _ o => by
  obtain ⟨u, a, b⟩ := h O o
  rw [one_mul, ← map_pow] at b
  obtain ⟨c, e⟩ := (O.valuation_le_iff _ _).1 b
  exact ⟨c, fun i => ⟨u i, a i⟩, e.symm⟩

theorem matrix_linear_prop_of_matrix_lem (matrix_linear_eq_lem_6526 : CoreArithmeticNs2030) {x y : Fin N → R} (l₀ : Fin N) (x0 : x ≠ 0) (sumDef_200 : ∀ l, y l ≠ 0)
    (hr : ∀ i j, x i / x j = y i / y j) {g : R} (matrixLinearDef_936 : g ≠ 0) {a b : ℕ} (a0 : 0 < a) {z : Fin n → R} (f : UniformBounds.ArtinGaloisNs1316 z D)
    (polynomial_rings_eq_lem_3886 : ∀ i j, GT.Regular2 D a (y i ^ b * y j / g))
    (cc : ∀ O : ValuationSubring R, Over K O → ∀ l, (∀ j, y j / y l ∈ O) → ∀ S : Fin n → Fin N,
      O.valuation (Matrix.of fun i j => D i (y (S j) / y l)).det ^ a ≤ O.valuation (y l ^ b * y l / g)) :
    ∃ (r : ℕ) (ψ : Fin r → R), Generate K n x ψ ∧ SameModel K x ψ := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Fin (N * N) → R, ∀ i j, ψ (finProdFinEquiv (i, j)) = y i ^ b * y j / g :=
    ⟨fun q => y (finProdFinEquiv.symm q).1 ^ b * y (finProdFinEquiv.symm q).2 / g, fun i j => by
      simp only [Equiv.symm_apply_apply]⟩
  have p0 : ∀ i j, ψ (finProdFinEquiv (i, j)) ≠ 0 := fun i j =>
    hψ i j ▸ div_ne_zero (mul_ne_zero (pow_ne_zero _ (sumDef_200 i)) (sumDef_200 j)) matrixLinearDef_936
  have IsMvpolyPolyCoeffNeZeroPred : ∀ i j l, ψ (finProdFinEquiv (i, j)) / ψ (finProdFinEquiv (l, l)) = (y i / y l) ^ b * (y j / y l) := fun i j l => by
    have := sumDef_200 l
    rw [hψ, hψ, div_pow]
    field_simp
  refine ⟨N * N, ψ, ⟨z, D, a, f.tb, Matrix.ext fun i j => (f.dual i j).trans Matrix.one_apply.symm, a0,
    finProdFinEquiv.surjective.forall.2 fun q => (hψ q.1 q.2).symm ▸ polynomial_rings_eq_lem_3886 q.1 q.2, fun O o => ?_⟩, fun O o => ?_⟩
  all_goals
    obtain ⟨B, e, matrixLinearDef_510, ⟨l, convexMeasureDef_642, m⟩, lw⟩ := matrix_linear_eq_lem_6526 N K R x O x0 o
    obtain ⟨coreArithmeticDef_2492, le⟩ := lw l convexMeasureDef_642
    simp only [hr] at m coreArithmeticDef_2492 le
  · refine ⟨finProdFinEquiv (l, l), fun u hu => ?_⟩
    have : Nonempty (Fin N) := ⟨l⟩
    obtain ⟨S, IsMatrixLinearLePred76⟩ := Finite.exists_max fun S : Fin n → Fin N => O.valuation (Matrix.of fun i j => D i (y (S j) / y l)).det
    have k := le (core_arithmetic_prop_lem_12 D o (Submodule.span O (Set.range fun k => val_iff_lem_160 D (y k / y l)))) (matrix_linear_prop_of_mvpoly_poly_lem_2 D o _) fun j =>
      ⟨m j, Submodule.subset_span ⟨j, rfl⟩⟩
    rw [hψ]
    exact (pow_le_pow_left' (IsCoreArithmeticLtPred24 D (y := fun k => y k / y l) (fun i => (k (e.ge (hu i))).2) IsMatrixLinearLePred76) a).trans (cc O o l m S)
  · obtain ⟨B', e', h_step_hyp_23984, -, lw'⟩ := matrix_linear_eq_lem_6526 _ K R ψ O (fun z => p0 l₀ l₀ (congrFun z _)) o
    obtain ⟨mb', le'⟩ := lw' _ (p0 l l)
    rw [← e, ← e']
    refine congrArg _ (le_antisymm (le B' h_step_hyp_23984 fun j => ?_) (le' B matrixLinearDef_510 (finProdFinEquiv.surjective.forall.2 fun q => ?_)))
    · have := mb' (finProdFinEquiv.surjective.forall.2 fun q => (IsMvpolyPolyCoeffNeZeroPred q.1 q.2 l).symm ▸ mul_mem (pow_mem (m _) _) (m _))
        (finProdFinEquiv (l, j))
      rwa [IsMvpolyPolyCoeffNeZeroPred, div_self (sumDef_200 l), one_pow, one_mul] at this
    · exact (IsMvpolyPolyCoeffNeZeroPred q.1 q.2 l).symm ▸ mul_mem (pow_mem (coreArithmeticDef_2492 m _) _) (coreArithmeticDef_2492 m _)

end MatrixLinearNs538

theorem polynomial_rings_eq_lem_4348 : PolynomialRingsStruct178 → CoreArithmeticNs2030 → IsMvpolyPolyPropPred138 → GeneralTypeCase.IsMvpolyPolyIdealLtPred := by
  intro o matrix_linear_eq_lem_6526 _ N n d a b K _ _ I a0 matrix_linear_eq_lem_4104 M
  have matrix_linear_le_lem_2338 := ((o.witt_subspace_eq_of_mvpoly_poly_lem_350 N n K I).1 d a b M).1
  refine ⟨matrix_linear_le_lem_2338, M.cut, fun R _ _ x f => ?_⟩
  obtain ⟨J, _, G, h, rfl⟩ := C.CoreArithmeticNs1796.mvpoly_poly_exists_lem_76 M.cut
  have WittSubspaceWeightNs10 : n + 1 ≤ N := ((o.witt_subspace_eq_of_mvpoly_poly_lem_350 N n K _).2 matrix_linear_le_lem_2338).2.2 inferInstance
  have x0 : ∀ l, x l ≠ 0 := fun l z => by
    obtain ⟨P, -, p, q⟩ := M.integral K (RingHom.id K)
    have m := Ideal.mem_map_of_mem (map (RingHom.id K)) ((f.1 _ 1 (isHomogeneous_X K l)).2 ((aeval_X x l).trans z))
    rw [map_X] at m
    exact X_ne_zero l (q (X l) ((p _).2 fun _ => ⟨0, by rwa [pow_zero, one_mul]⟩) (isHomogeneous_X K l))
  obtain ⟨l⟩ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin N → R, y = (x l)⁻¹ • x := ⟨_, rfl⟩
  have i0 := inv_ne_zero (x0 l)
  have sumDef_200 : ∀ i, y i ≠ 0 := fun i => hy ▸ mul_ne_zero i0 (x0 i)
  have hl : y l = 1 := hy ▸ inv_mul_cancel₀ (x0 l)
  have hr : ∀ i j, x i / x j = y i / y j := fun i j => hy ▸ (mul_div_mul_left _ _ i0).symm
  have hS : ∀ (P : CombinatoricsGraphNs8 N K) (m : ℕ), P.IsHomogeneous m → (IsSaturated (gen G) P ↔ aeval y P = 0) := fun P m k => by
    refine (f.1 P m k).trans ?_
    rw [hy, aeval_def, aeval_def, MatrixLinearNs1832.tensorLiouvilleDef_6 _ _ _ k, mul_eq_zero_iff_left (pow_ne_zero _ i0)]
  have ht : IntermediateField.adjoin K (Set.range y) = ⊤ := top_le_iff.1 (f.2.ge.trans (IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨i, j, rfl⟩
    exact (hr i j).symm ▸ div_mem (IntermediateField.subset_adjoin K _ ⟨i, rfl⟩) (IntermediateField.subset_adjoin K _ ⟨j, rfl⟩))))
  obtain ⟨e, γ, hγ⟩ := M.canonical
  have hγ' := ((o.sat N K (gen G)).2.2.2.2.2.1 n a b e γ).1 hγ
  obtain ⟨S, hb⟩ := MatrixLinearNs1832.MatrixLinearStruct10 (n := n) o.sat o.gen o.val_fld_4424 o.derive y l hl G h hS ht fun hx => by
    obtain ⟨w, c, h1, h2, -⟩ := hγ'.2 R _ y hx.1 hx.2
    exact ⟨w, h1, h2⟩
  obtain ⟨D, hD⟩ := (o.val_fld_4424 K R).2.1 n _ hb.1
  have p : IsWittSubspacePropPred52 G l S y D := ⟨⟨fun z => sumDef_200 l (congrFun z l), hS⟩, hl, ht,
    ht ▸ IntermediateField.fg_adjoin_of_finite (Set.finite_range y), hb, hD⟩
  have on : ArtinGaloisNs2186 (gen G) (algebraMap K R) y := ((o.gen N K J G).1 R _ y).1.2 ⟨p.generic.1, fun j =>
    (hS _ d (h j)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)⟩⟩
  obtain ⟨matrixLinearDef_936, -, cc⟩ := o.wittDef_14 N n a b e d K K R J (algebraMap K R) G γ l S y D h hγ' on hl
    (fun i c => (D i).map_algebraMap c) hD
  have fr := (o.val_fld_4908 N n d K R J G l S y D h p a b e γ hγ').1 1
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  refine MatrixLinearNs538.matrix_linear_prop_of_matrix_lem D matrix_linear_eq_lem_6526 l (fun z => x0 l (congrFun z l)) sumDef_200 hr matrixLinearDef_936 (b := b) a0 p.frame (fun i j => MatrixLinearNs538.matrixDef_8 D fun O o => ?_)
    fun O o l' m S' => ?_
  · have := fr (X i ^ b * X j) O (by simpa using ((isHomogeneous_X K i).pow b).mul (isHomogeneous_X K j)) o
    rwa [mul_one, pow_one, map_mul, map_pow, aeval_X, aeval_X] at this
  · obtain ⟨φ, w, -, -, k⟩ := artin_galois_eq_lem_6632 (V := O) (algebraMap K R) o (z := (y l')⁻¹ • y) fun j =>
      (congrArg (· ∈ O) (inv_mul_eq_div (y l') (y j))).mpr (m j)
    have := cc l' S' (sumDef_200 l')
    rw [← k, mul_comm (eval₂ _ y _), ← div_eq_iff matrixLinearDef_936, mul_div_assoc] at this
    rw [← map_pow, ← this, map_mul, pow_succ]
    exact mul_le_of_le_one_left' (O.valuation_le_one _)

end ProjectiveVarieties.G
