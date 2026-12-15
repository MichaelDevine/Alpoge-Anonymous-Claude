import Proofs.PolynomialRings.UMatrixLinearEq
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890.PolynomialRingsNs1370.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open PolynomialRingsNs (ArtinGaloisStruct462 MatrixLinearNs2040 PolynomialRingsNs232)
open ArtinGaloisNs2890.ArtinGaloisNs2840 (ArtinGaloisNs846 ArtinGaloisNs1262 PolynomialRingsNs1702)
open scoped Classical
theorem tensor_liouville_eq_lem_338 : IsPolynomialRingsEqPred1674 := fun core_arithmetic_eq_of_prime_lem_4 artin_galois_prop_of_mvpoly_poly_lem_186 matrixLinearDef_1624 δ S f hf u => by
  have two := S.two
  have st := matrix_linear_eq_lem_192 S hf
  have abs_lt_lem_418 := matrix_linear_mem_of_mvpoly_poly_lem_134 S hf u
  choose e e1 e2 using fun j => artin_galois_eventually_lem_20 ((st j).mono fun _ h => h.2.1)
  have : ∀ j, ∃ (ArtinGaloisNs842 : ℕ → Finset PolynomialRingsNs244) (CoreArithmeticNs2796 : ℕ → PolynomialRingsNs244 → Finset PolynomialRingsNs244), ∀ᶠ n in convexMeasureDef_686, CoreArithmeticNs1946 (witt_subspace_eq_lem_6 (coreArithmeticDef_44 S n j)) (matrix_linear_eq_lem_166 S n j) (ArtinGaloisNs842 n) (CoreArithmeticNs2796 n) ∧
      ∀ (G : MatrixLinearNs2040 ArtinGaloisStruct462 1) d, G.IsHomogeneous d → ∀ a, (IsDerivEqZeroPred10 G (witt_subspace_eq_lem_6 (coreArithmeticDef_44 S n j) a).rep → IsDerivEqZeroPred10 (bind₁ (coreArithmeticDef_44 S n j).F G) a.rep) ∧
        (a ∉ ArtinGaloisNs842 n → IsDerivEqZeroPred10 (bind₁ (coreArithmeticDef_44 S n j).F G) a.rep → IsDerivEqZeroPred10 G (witt_subspace_eq_lem_6 (coreArithmeticDef_44 S n j) a).rep) := fun j =>
    ((st j).mono fun n h => poly_eq_lem_2 (coreArithmeticDef_44 S n j) h.1).choice.imp fun _ h => h.choice
  choose ArtinGaloisNs842 CoreArithmeticNs2796 ln using this
  have matrix_linear_le_lem_2338 : ∀ j (T : ℕ → Finset PolynomialRingsNs244), (∀ᶠ n in convexMeasureDef_686, (T n).card ≤ 2 * δ ^ 2) → S.N j {a | ∀ᶠ n in convexMeasureDef_686, a.at n ∈ T n} :=
    fun j T h c => ⟨T, (h.and (abs_lt_lem_418 j (c * (2 * δ ^ 2)))).mono fun _ a => (Nat.mul_le_mul_left _ a.1).trans a.2, fun _ a => a⟩
  have cr : ∀ j, ∀ᶠ n in convexMeasureDef_686, (ArtinGaloisNs842 j n).card ≤ 2 * δ ^ 2 := fun j => ((ln j).and (st j)).mono fun _ a =>
    a.1.1.cr.trans (Nat.mul_le_mul_left _ a.2.2.1)
  have mono : ∀ j s s', s ⊆ s' → S.N j s' → S.N j s := fun j s s' l h c => (h c).imp fun _ a => ⟨a.1, fun x y => a.2 x (l y)⟩
  have IsAbsExistsPred156 : ∀ j s, S.N j s → S.N (j + 1) (S.φ j '' s) := fun j s h c => by
    obtain ⟨T, a, b⟩ := h (c * δ)
    refine ⟨fun n => (T n).image (witt_subspace_eq_lem_6 (coreArithmeticDef_44 S n j)), (a.and (st j)).mono fun n ⟨x, _, y, z, _⟩ => (Nat.mul_le_mul_left _
      Finset.card_image_le).trans (Nat.le_of_mul_le_mul_left (c := δ ^ 2) ?_ (by positivity)), ?_⟩
    · nlinarith [Nat.mul_le_mul_right (S.m n (j + 1)) y, Nat.mul_le_mul_left δ x]
    · rintro _ ⟨x, y, rfl⟩
      exact ((b x y).and (polynomial_rings_iff_lem_50 S j x)).mono fun n z => z.2 ▸ Finset.mem_image_of_mem _ z.1
  have hom : ∀ {A : MatrixLinearNs2040 S.PolynomialRingsStruct14 2}, PolynomialRingsNs232 A → ∀ n j, (bind₁ (S.ι n j) (S.sum_iff_lem n A)).IsHomogeneous (S.m n j * A.totalDegree) :=
    fun h n j => (S.artin_galois_iff_lem_698 h.2 n).aeval _ (S.card_abs_prod_le_lem n j).hom.1
  have cont_sum_eq_lem_2 : ∀ j A, PolynomialRingsNs232 A → ∀ᶠ n in convexMeasureDef_686, ∀ a, (IsDerivEqZeroPred10 (bind₁ (S.ι n (j + 1)) (S.sum_iff_lem n A)) (witt_subspace_eq_lem_6 (coreArithmeticDef_44 S n j) a).rep →
      IsDerivEqZeroPred10 (bind₁ (S.ι n j) (S.sum_iff_lem n (f.pull A))) a.rep) ∧ (a ∉ ArtinGaloisNs842 j n → IsDerivEqZeroPred10 (bind₁ (S.ι n j) (S.sum_iff_lem n (f.pull A))) a.rep →
        IsDerivEqZeroPred10 (bind₁ (S.ι n (j + 1)) (S.sum_iff_lem n A)) (witt_subspace_eq_lem_6 (coreArithmeticDef_44 S n j) a).rep) := fun j A h => by
    filter_upwards [ln j, polynomial_rings_ne_zero_lem_512 S hf j h.2] with n l ⟨c, c0, k⟩ a
    have := l.2 _ _ (hom h n (j + 1)) a
    rwa [k, deriv_iff_lem c0] at this
  have complexAnalyticDef_58 : ∀ j A, PolynomialRingsNs232 A → ∀ᶠ n in convexMeasureDef_686, ∀ a, eval (IsConvexMeasureExistsPred2 (S.ι n (j + 1)) (witt_subspace_eq_lem_6 (coreArithmeticDef_44 S n j) a).rep) (S.sum_iff_lem n A) = 0 →
      eval (IsConvexMeasureExistsPred2 (S.ι n j) a.rep) (S.sum_iff_lem n (f.pull A)) = 0 := fun j A h => by
    filter_upwards [polynomial_rings_ne_zero_lem_512 S hf j h.2] with n ⟨c, c0, k⟩ a z
    obtain ⟨c', c1, y⟩ := polynomial_rings_ne_zero_lem_220 (coreArithmeticDef_44 S n j) a
    have z := (matrix_linear_eq_lem_13820 _ _ _).trans z
    rw [y, matrix_linear_eq_lem_136 (hom h n (j + 1)), ← ArtinGaloisNs2890.ArtinGaloisNs82.matrix_linear_ne_zero_lem_320, k, map_mul, eval_C] at z
    exact (matrix_linear_eq_lem_13820 _ _ _).symm.trans (by simpa [c0, c1] using z)
  have polynomial_rings_iff_lem_218 : ∀ v {A : MatrixLinearNs2040 S.PolynomialRingsStruct14 2}, PolynomialRingsNs232 A → PolynomialRingsNs232 (f.pull^[v] A) := fun v _ h =>
    Function.Iterate.rec PolynomialRingsNs232 h (fun _ h => (f.tot_deg_ne_zero_lem_4 h).1) v
  have mvpolyPolyIdealDef_142 : ∀ j, Tendsto (fun n => S.m n j) convexMeasureDef_686 atTop := fun j => tendsto_atTop.2 (abs_lt_lem_418 j)
  refine ⟨e, fun j a z => ?_, fun j a => artin_galois_eq_lem_86.2 ?_, ⟨fun j => ⟨((e2 j).and (st j)).exists.elim fun _ a => a.1 ▸ a.2.1,
    (e1 j).trans_eq (by rw [hf.1])⟩, fun i => ?_⟩, mono, fun j s s' h h' c => ?_, fun j s => ⟨fun h c => ?_, fun h => mono _ _ _
      (fun b x => ?_) (IsAbsExistsPred156 j _ h)⟩, IsAbsExistsPred156, fun j => mono _ _ _ (fun a x => by_contra fun y => x ?_)
      (matrix_linear_le_lem_2338 _ (fun n => (ArtinGaloisNs842 j n).image (witt_subspace_eq_lem_6 (coreArithmeticDef_44 S n j))) ((cr j).mono fun _ => Finset.card_image_le.trans)),
    fun j a a' x y z => polynomial_rings_iff_lem_360.2 ?_, fun j A a x => (core_arithmetic_eq_zero_lem_70 S).2 (x.mono fun _ => And.left), fun j A B a _ _ => ?_,
    fun j => ⟨_, matrix_linear_le_lem_2338 j (ArtinGaloisNs842 j) (cr j), fun A h a x => eventually_congr ?_⟩, fun j A B a b r => ?_, fun j H h q => ?_⟩
  · obtain ⟨n, x, y⟩ := ((val_le_of_mvpoly_poly_lem S j a).and (core_arithmetic_eq_zero_lem_248 (K := ArtinGaloisStruct462))).exists
    rw [z] at x
    exact (a.at n).rep_nonzero ((S.card_abs_prod_le_lem n j).nz _ fun i => (congrFun x i).symm.trans y)
  · filter_upwards [val_le_of_mvpoly_poly_lem S (j + 1) (S.φ j a), polynomial_rings_iff_lem_50 S j a, val_le_of_mvpoly_poly_lem S j a, st j,
      eventually_all.2 fun i => S.artin_galois_iff_of_mvpoly_poly_lem_68 (S.p j a) (f.F i)] with n x y z ⟨_, _, _, c, _, k⟩ w
    obtain ⟨c', -, v⟩ := polynomial_rings_ne_zero_lem_220 (coreArithmeticDef_44 S n j) (a.at n)
    refine ⟨c' ^ S.m n (j + 1) * c, funext fun i => ?_⟩
    rw [x, y, v, Pi.smul_apply, show suppCoeffDef n (f.matrix_linear_exists_lem_20 (S.p j a)) i = _ from w i, z]
    refine (matrix_linear_eq_lem_136 ((S.card_abs_prod_le_lem n (j + 1)).hom.1 i) _ _).trans ?_
    rw [← ArtinGaloisNs2890.ArtinGaloisNs82.matrix_linear_ne_zero_lem_320, k, map_mul, eval_C, matrix_linear_eq_lem_13820, ← mul_assoc]; rfl
  · have : ∀ᶠ n in convexMeasureDef_686, δ ^ i * S.m n 0 = (∏ l ∈ Finset.range i, e l) * S.m n i := by
      induction i with
      | zero => exact .of_forall fun _ => rfl
      | succ i ih =>
        filter_upwards [ih, st i, e2 i] with n a b c
        rw [Finset.prod_range_succ, Nat.cast_succ, mul_assoc, ← c, b.2.2.1, mul_left_comm, ← a]; ring
    obtain ⟨n, a, -, -, b⟩ := (this.and (S.coreArithmeticDef_804 i)).exists
    rw [hf.1]
    exact Nat.le_of_mul_le_mul_right (a.trans_le ((Nat.mul_le_mul_left _ (show S.m n i ≤ δ * S.m n 0 from b)).trans_eq
      (by ring))) (S.card_abs_prod_le_lem n 0).nat_deg_exists_lem_2
  · obtain ⟨T, a, b⟩ := h (2 * c)
    obtain ⟨T', a', b'⟩ := h' (2 * c)
    exact ⟨fun n => T n ∪ T' n, (a.and a').mono fun n x => (Nat.mul_le_mul_left _ (Finset.card_union_le _ _)).trans
      (by nlinarith [x.1, x.2]), fun x y => y.elim (fun y => (b x y).mono fun _ => Finset.mem_union_left _)
        fun y => (b' x y).mono fun _ => Finset.mem_union_right _⟩
  · obtain ⟨T, a, b⟩ := h (c * δ)
    refine ⟨fun n => (T n).biUnion (CoreArithmeticNs2796 j n), ?_, fun x y => ?_⟩
    · filter_upwards [a, st j, ln j] with n x ⟨_, _, z, _⟩ l
      refine (Nat.mul_le_mul_left _ (Finset.card_biUnion_le_card_mul _ _ _ fun b _ => l.1.le b)).trans
        (Nat.le_of_mul_le_mul_left (c := δ) ?_ (by omega))
      nlinarith [Nat.mul_le_mul_left (matrix_linear_eq_lem_166 S n j) x]
    · filter_upwards [b _ y, polynomial_rings_iff_lem_50 S j x, ln j] with n p q l
      exact Finset.mem_biUnion.2 ⟨_, p, (l.1.mem _ _).2 q.symm⟩
  · obtain ⟨g, hg⟩ := ((ln j).mono fun n l => (l.1.ne (b.at n)).imp fun _ => (l.1.mem _ _).1).choice
    have : S.φ j (g : Germ convexMeasureDef_686 PolynomialRingsNs244) = b := (det_deriv_iff_lem S).2 ((hg.and (polynomial_rings_iff_lem_82 g)).mono fun n y => (congrArg _ y.2).trans y.1)
    exact ⟨_, Set.mem_preimage.2 (this ▸ x), this⟩
  · rw [← ncard_abs_eventually_of_card_lem (T := fun n => CoreArithmeticNs2796 j n (a.at n)) (((polynomial_rings_eventually_lem_54 y).and ((ln j).and (e2 j))).mono fun n w =>
      (w.2.1.1.eq _ w.1).trans w.2.2)]
    exact congrArg _ (Set.ext fun b => (det_deriv_iff_lem S).trans (eventually_congr ((ln j).mono fun n l => (l.1.mem _ _).symm)))
  · filter_upwards [(det_deriv_iff_lem S).1 x, polynomial_rings_iff_lem_50 S j a', artin_galois_eq_lem_86.1 y, val_le_of_mvpoly_poly_lem S j a, val_le_of_mvpoly_poly_lem S j a', polynomial_rings_eventually_lem_54 (mt S.mvpoly_poly_iff_lem_6.2 z), det_deriv_eventually_lem S f,
      st j, hf.2] with n x1 core_arithmetic_le_lem_5742 ⟨c', y⟩ p p' z IsDerivExistsPred14 ⟨e0, _, _, c, c0, k⟩ F
    obtain ⟨b, hb⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).1 (x1.trans core_arithmetic_le_lem_5742).symm
    rw [p, p'] at y
    rw [p, IsDerivExistsPred14] at z
    simp only [F] at z k
    obtain ⟨w, hw⟩ := (artin_galois_prop_of_mvpoly_poly_lem_186 ArtinGaloisStruct462 _ _ _ (S.card_abs_prod_le_lem n j)).2.2.2.2 (toD ((S.d n).f.artinGaloisDef_16.map (S.d n).σ) (by omega)) (toD (coreArithmeticDef_44 S n j) e0) _ _ c
      (S.card_abs_prod_le_lem n (j + 1)).hom.1 c0 k _ _ b c' hb.symm y z
    exact (a.at n).mk_rep.symm.trans (((Projectivization.mk_eq_mk_iff' _ _ _ _ _).2 ⟨w, hw.symm⟩).symm.trans (a'.at n).mk_rep)
  · refine (eventually_congr ((S.matrix_linear_eq_of_matrix_lem_680 A B).mono fun n x => by rw [x, map_mul, sum_eq_lem_888])).trans ?_
    rw [Ultrafilter.eventually_or, Ultrafilter.eventually_or, eventually_and, ← core_arithmetic_eq_zero_lem_70, ← core_arithmetic_eq_zero_lem_70]; rfl
  · filter_upwards [cont_sum_eq_lem_2 j A h, polynomial_rings_iff_lem_50 S j a, polynomial_rings_eventually_lem_54 x] with n p q w
    rw [q]; exact ⟨(p _).2 w, (p _).1⟩
  · obtain ⟨s, hs⟩ := polynomial_rings_prop_lem_1902 S f A B
    obtain ⟨c₀, matrixLinearDef_1624⟩ := matrixLinearDef_1624 s
    have IsMvpolyPolyCoeffEventuallyPred : ∀ v, IsRelPrime (f.pull^[v] A) (f.pull^[v] B) := fun v => by
      induction v with
      | zero => exact r
      | succ v ih => simp only [Function.iterate_succ_apply']; exact (core_arithmetic_eq_of_prime_lem_4.1 _ _ f).2 _ _ ih
    refine mono _ _ _ (fun x y => (((S.mvpoly_poly_iff_lem_6.1 y.1).and (S.mvpoly_poly_iff_lem_6.1 y.2)).and (val_le_of_mvpoly_poly_lem S j x)).mono fun n w =>
      w.2 ▸ w.1) (card_le_lem_296 S hf u (fun j => (ln j).mono fun _ => And.left) (fun v j n x => eval (IsConvexMeasureExistsPred2 (S.ι n j) x.rep)
        (S.sum_iff_lem n (f.pull^[v] A)) = 0 ∧ eval (IsConvexMeasureExistsPred2 (S.ι n j) x.rep) (S.sum_iff_lem n (f.pull^[v] B)) = 0) c₀ (fun v j =>
        ((matrixLinearDef_1624 _ _ _ (fun n => S.card_abs_prod_le_lem n j) (mvpolyPolyIdealDef_142 j) _ (abelian_heights_eq_lem_336 (polynomial_rings_iff_lem_218 v a)) (hs v).1).1 _ (abelian_heights_eq_lem_336 (polynomial_rings_iff_lem_218 v b)) (hs v).2
          (matrix_linear_eq_lem_116 (IsMvpolyPolyCoeffEventuallyPred v))).mono fun n w => w.imp fun T y => ⟨y.1, fun x z => y.2 x z.1 z.2⟩) (fun v j => ?_) j)
    simp only [Function.iterate_succ_apply']
    exact ((complexAnalyticDef_58 j _ (polynomial_rings_iff_lem_218 v a)).and (complexAnalyticDef_58 j _ (polynomial_rings_iff_lem_218 v b))).mono fun n w x => And.imp (w.1 x) (w.2 x)
  · obtain ⟨s, hs⟩ := polynomial_rings_prop_lem_1902 S f H H
    obtain ⟨c₀, matrixLinearDef_1624⟩ := matrixLinearDef_1624 s
    have tensorPower : ∀ v (A : MatrixLinearNs2040 S.PolynomialRingsStruct14 2), (f.pow v).pull A = f.pull^[v] A := fun v => by
      induction v with
      | zero => exact f.matrix_linear_eq_lem_3034
      | succ v ih => exact fun A => (PolynomialRingsNs.ArtinGaloisNs82.matrix_linear_eq_lem_8762 _ _ A).trans (ih _)
    refine card_le_lem_296 S hf u (fun j => (ln j).mono fun _ => And.left) (fun v j n x => IsDerivEqZeroPred10 (bind₁ (S.ι n j)
      (S.sum_iff_lem n (f.pull^[v] H))) x.rep) c₀ (fun v j => (matrixLinearDef_1624 _ _ _ (fun n => S.card_abs_prod_le_lem n j) (mvpolyPolyIdealDef_142 j) _ (abelian_heights_eq_lem_336 (polynomial_rings_iff_lem_218 v h)) (hs v).1).2
        (abs_eq_lem_1564 (tensorPower v H ▸ q v))) (fun v j => ?_) j
    simp only [Function.iterate_succ_apply']
    exact (cont_sum_eq_lem_2 j _ (polynomial_rings_iff_lem_218 v h)).mono fun n w x => (w x).1

end ArtinGaloisNs2890.PolynomialRingsNs1370.U
