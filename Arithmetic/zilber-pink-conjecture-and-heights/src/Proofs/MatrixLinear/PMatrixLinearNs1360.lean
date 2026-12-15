import Proofs.MatrixLinear.PCoreArithmeticEq
import Proofs.CoreArithmetic.PMatrixExists82
import Proofs.MatrixLinear.PMatrixEq466
import Proofs.MatrixLinear.PMatrixLinearEqPart4

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2048.P
open Matrix Finset Complex Filter Topology PureShimura.L
open MatrixLinearNs826 (CoreArithmeticNs812)
open CoreArithmeticNs3762 (coeff_deg_sum_mem_lem)
open ArtinGaloisNs1350 (AlgebraicNumbers CombinatoricsGraphNs618 ArtinGaloisNs300)
open ComplexAnalyticNs6.WittSubspaceNs1056 (core_arithmetic_mem_lem_1270)
variable {D : PolynomialRingsNs280} {K : CoreArithmeticNs812 D} {μ : MatrixLinearNs186 K} {n N : ℕ} {c : MatrixLinearNs44 μ n} {y : IsPolynomialRingsEqPred490 D.n ℝ} {ι κ κ' : Type}
local notation "AlgClosureLoc2" => algebraMap ℂ (MatrixLinearNs186.M μ)

variable (μ y) in
def MatrixLinearNs1360 (S : Matrix ι κ μ.M) (S' : Matrix ι κ ℂ) : Prop := ∀ i j, PolynomialRingsNs1928 μ y (S i j) (S' i j)
section
variable (hy : y ∈ D.X)
include hy
theorem MatrixLinearNs1360.mul [Fintype κ] {S : Matrix ι κ μ.M} {S'} {T : Matrix κ κ' μ.M} {T'} (h : MatrixLinearNs1360 μ y S S') (h' : MatrixLinearNs1360 μ y T T') :
    MatrixLinearNs1360 μ y (S * T) (S' * T') := fun i j => PolynomialRingsNs1928.core_arithmetic_prop_lem_8 hy (fun k => (h i k).mul hy (h' k j)) univ
theorem MatrixLinearNs1360.const (S : Matrix ι κ ℂ) : MatrixLinearNs1360 μ y (S.map AlgClosureLoc2) S := fun i j => PolynomialRingsNs1928.const hy (S i j)
theorem PolynomialRingsNs1928.sum_eq_lem_42 [Fintype κ] {u v : κ → μ.M} {u' v'} (h : ∀ i, PolynomialRingsNs1928 μ y (u i) (u' i)) (h' : ∀ i, PolynomialRingsNs1928 μ y (v i) (v' i)) :
    PolynomialRingsNs1928 μ y (u ⬝ᵥ v) (u' ⬝ᵥ v') := PolynomialRingsNs1928.core_arithmetic_prop_lem_8 hy (fun k => (h k).mul hy (h' k)) univ
theorem PolynomialRingsNs1928.int (z : ℤ) : PolynomialRingsNs1928 μ y z z := (congrArg (PolynomialRingsNs1928 μ y · _) (map_intCast AlgClosureLoc2 z)).mp (PolynomialRingsNs1928.const hy _)
theorem MatrixLinearNs1360.det {S : CoreArithmeticNs1920 N μ.M} {S'} (h : MatrixLinearNs1360 μ y S S') : PolynomialRingsNs1928 μ y S.det S'.det := by
  rw [det_apply', det_apply']
  exact PolynomialRingsNs1928.core_arithmetic_prop_lem_8 hy (fun σ => (PolynomialRingsNs1928.int hy _).mul hy (PolynomialRingsNs1928.sum_prod_mem_of_mvpoly_poly_lem hy (fun i => h _ _) univ)) univ
theorem MatrixLinearNs1360.cont_eq_lem_14 {s : Fin N → CoreArithmeticNs1920 N μ.M} {s'} (h : ∀ i, MatrixLinearNs1360 μ y (s i) (s' i)) {u u'} (h' : ∀ i, PolynomialRingsNs1928 μ y (u i) (u' i)) :
    MatrixLinearNs1360 μ y (cont_eq_lem_14 s u) (cont_eq_lem_14 s' u') := fun i j => by
  rw [MatrixLinearNs2048.cont_eq_lem_14, MatrixLinearNs2048.cont_eq_lem_14, Matrix.sum_apply, Matrix.sum_apply]
  exact PolynomialRingsNs1928.core_arithmetic_prop_lem_8 hy (fun k => (h' k).mul hy (h k i j)) univ
theorem MatrixLinearNs1360.mvpoly_poly_eq_lem : MatrixLinearNs1360 μ y (1 : CoreArithmeticNs1920 N μ.M) 1 := (congrArg (MatrixLinearNs1360 μ y · 1) (Matrix.map_one _ (map_zero AlgClosureLoc2) (map_one AlgClosureLoc2))).mp (.const hy 1)
theorem MatrixLinearNs1360.core_arithmetic_eq_lem_90 {S : CoreArithmeticNs1920 N μ.M} {S'} (h : MatrixLinearNs1360 μ y S S') (d : S'.det ≠ 0) : IsUnit S.det ∧ MatrixLinearNs1360 μ y S⁻¹ S'⁻¹ := by
  have e := h.det hy
  have u : IsUnit S.det := Ne.isUnit fun z => d (e.2.symm.trans (z ▸ (PolynomialRingsNs1928.mvpoly_poly_eq_lem_20 hy).2))
  have m := inv_mem' (μ.O y).toSubring (mul_nonsing_inv S u) (fun i j => (h i j).1)
    (((μ.hom y hy).2.2.2 _ e.1).1 (e.2.trans_ne d))
  have := h.mul hy (T' := S⁻¹.map (μ.val y)) fun i j => ⟨m i j, rfl⟩
  rw [mul_nonsing_inv S u] at this
  rw [inv_eq_right_inv (Matrix.ext fun i j => (this i j).2.symm.trans (MatrixLinearNs1360.mvpoly_poly_eq_lem hy i j).2)]
  exact ⟨u, fun i j => ⟨m i j, rfl⟩⟩
theorem polynomial_rings_ne_zero_lem_304 {a a' : μ.M} (h : ∀ᶠ x in 𝓝[D.X] y, ∃ z, PolynomialRingsNs1928 μ x a z ∧ PolynomialRingsNs1928 μ x a' z) : a = a' := by
  have e : ∀ᶠ x in 𝓝[D.X] y, PolynomialRingsNs1928 μ x (a + -a') 0 := (h.and self_mem_nhdsWithin).mono fun x ⟨⟨z, p, q⟩, m⟩ =>
    add_neg_cancel z ▸ p.add m (q.mvpoly_poly_eq_lem_14 m)
  exact add_neg_eq_zero.1 (((μ.hom y hy).2.2.2 _ (e.self_of_nhdsWithin hy).1).2.2.2.2.1 (e.mono fun x p => p.2))
theorem matrix_linear_eventually_lem_172 [Finite ι] {a : ι → μ.M} (h : ∀ i, a i ∈ μ.O y) : ∀ᶠ x in 𝓝[D.X] y, ∀ i, a i ∈ μ.O x :=
  eventually_all.2 fun i => ((μ.hom y hy).2.2.2 _ (h i)).2.2.1
theorem IsCoreArithmeticEqPred : ∃ S : CoreArithmeticNs1920 D.n μ.M, ∀ x ∈ D.X, MatrixLinearNs1360 μ x S (CombinatoricsGraphNs1064.P.E D x) := by
  refine ⟨1 + ad D.L μ.M (K.B.map AlgClosureLoc2 *ᵥ μ.v) + AlgClosureLoc2 2⁻¹ • (ad D.L μ.M (K.B.map AlgClosureLoc2 *ᵥ μ.v) * ad D.L μ.M (K.B.map AlgClosureLoc2 *ᵥ μ.v)),
    fun x m i j => ?_⟩
  have Z : MatrixLinearNs1360 μ x (ad D.L μ.M (K.B.map AlgClosureLoc2 *ᵥ μ.v)) (ad D.L ℂ (K.B *ᵥ K.cd x)) :=
    MatrixLinearNs1360.cont_eq_lem_14 m (fun k i j => PolynomialRingsNs1928.int m _) fun k => PolynomialRingsNs1928.sum_eq_lem_42 m (MatrixLinearNs1360.const m K.B k) (μ.hom x m).2.1
  rw [CombinatoricsGraphNs1064.P.E, ← (K.bij.2 x m).2.2, PolynomialRingsNs280.e2, sq]
  exact ((MatrixLinearNs1360.mvpoly_poly_eq_lem m i j).add m (Z i j)).add m ((PolynomialRingsNs1928.const m _).mul m (Z.mul m Z i j))
end
theorem mvpoly_poly_coeff_eq_zero_lem_46 [Fintype ι] (a : ι → μ.M) : ∃ y ∈ D.X, ∀ i, a i ∈ μ.O y := by
  choose b mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 using fun i => (μ.hom _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62).2.2.1 (a i)
  obtain ⟨x, p, m, q, r⟩ := ((not_eventually.1 (mt ((μ.hom _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62).2.2.2 _ (prod_mem fun i (_ : i ∈ univ) => mvpoly_poly_eq_lem_1986 i)).2.2.2.2.1
    (prod_ne_zero_iff.2 fun i _ => polynomial_rings_eq_lem_4406 i))).and_eventually (.and self_mem_nhdsWithin
      ((matrix_linear_eventually_lem_172 CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 mvpoly_poly_eq_lem_1986).and (matrix_linear_eventually_lem_172 CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 polynomial_rings_eq_lem_3516)))).exists
  refine ⟨x, m, fun i => inv_mul_cancel_left₀ (polynomial_rings_eq_lem_4406 i) (a i) ▸ mul_mem (((μ.hom x m).2.2.2 _ (q i)).1 fun z => p ?_) (r i)⟩
  exact (PolynomialRingsNs1928.sum_prod_mem_of_mvpoly_poly_lem m (fun i => ⟨q i, rfl⟩) univ).2.trans (prod_eq_zero (mem_univ i) z)
theorem matrix_linear_eq_lem_12000 {a a' : μ.M} (h : ∀ y ∈ D.X, a ∈ μ.O y → PolynomialRingsNs1928 μ y a' (μ.val y a)) : a = a' :=
  let ⟨y, m, p⟩ := mvpoly_poly_coeff_eq_zero_lem_46 fun _ : Unit => a
  polynomial_rings_ne_zero_lem_304 m (((matrix_linear_eventually_lem_172 m p).and self_mem_nhdsWithin).mono fun x q => ⟨_, ⟨q.1 (), rfl⟩, h x q.2 (q.1 ())⟩)
theorem matrix_linear_eq_lem_652 {α : CoreArithmeticNs1920 D.n ℚ} {π π' : μ.M ≃ₐ[ℂ] μ.M} (p : μ.MatrixLinearNs760 α π) (p' : μ.MatrixLinearNs760 α π') (a : μ.M) : π a = π' a :=
  matrix_linear_eq_lem_12000 fun y m o => have o' := ((p' a).2 y m).1.2 (((p a).2 y m).1.1 o)
    ⟨o', (((p' a).2 y m).2 o').trans (((p a).2 y m).2 o).symm⟩
theorem matrix_linear_eq_of_det_lem_34 {α : CoreArithmeticNs1920 D.n ℚ} {π : μ.M ≃ₐ[ℂ] μ.M} (u : IsUnit (coeff_deg_sum_mem_lem α).det) (p : μ.MatrixLinearNs760 α π) (h : ∀ b, π (c.t b) = c.t b)
    (w : List (Fin n)) (b : Fin n) : (π ∘ c.row w b) ᵥ* (coeff_deg_sum_mem_lem α).map AlgClosureLoc2 = c.row w b := by
  have e : (pull c u p).δ = c.δ := funext fun j => Derivation.ext fun a => by
    rw [sum_eq_lem_792 c]
    simp [fun i => (congrArg ((pull c u p).δ j) (h i)).symm.trans ((pull c u p).dt j i)]
  rw [← matrix_linear_eq_of_det_lem_74 c u p]
  exact funext fun k => by rw [MatrixLinearNs44.row, e]; exact congrArg (fun z => w.foldr _ (μ.ξ _ z)) (h b)
theorem matrix_linear_eq_lem_6964 {A : Type} [CommRing A] {P : MatrixLinearNs1610 A N n} {φ : A →+* μ.M} {𝓔} (h : Real c P φ 𝓔) (w : List (Fin n)) (b : Fin n) :
    (φ ∘ P.mvpoly_poly_ideal_eq_zero_lem_10 w b) ᵥ* 𝓔 = c.row w b := by
  induction w with
  | nil => exact (h.co b).2.2.1
  | cons i w ih =>
    refine Eq.trans ?_ ((matrix_sum_eq_lem_150 ((c.δ i).restrictScalars ℤ) _ 𝓔).symm.trans (congrArg (c.δ i ∘ ·) ih))
    rw [show 𝓔.map ((c.δ i).restrictScalars ℤ) = _ from (h.co i).2.2.2, ← vecMul_vecMul, ← add_vecMul]
    exact congrArg (· ᵥ* 𝓔) (funext fun k => (map_add φ _ _).trans (congrArg₂ _ ((h.co i).2.1 _) (φ.map_vecMul _ _ k)))
theorem matrix_eq_lem_28 {F : Type} [Field F] {m : ℕ} {E : Matrix (Fin N) (Fin m) F} (h : E.rank = N) : ∃ X : Matrix (Fin m) (Fin N) F, E * X = 1 := by
  obtain ⟨g, e⟩ := E.mulVecLin.exists_rightInverse_of_surjective (Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fin_fun F).symm))
  exact ⟨LinearMap.toMatrix' g, ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]; exact LinearMap.congr_fun e x⟩
theorem card_exists_of_matrix_lem_2 {F : Type} [Field F] {m : ℕ} {E : Matrix (Fin N) (Fin m) F} {X : Matrix (Fin m) (Fin N) F} (h : E * X = 1) : E.rank = N :=
  le_antisymm (rank_le_height E) ((show N = (E * X).rank by rw [h, rank_one, Fintype.card_fin]).trans_le (rank_mul_le_left _ _))

theorem matrix_linear_exists_lem_288 (artinGaloisDef_260 : PureShimura.N.IsArtinGaloisExistsPred448) (idealSubmoduleDef : IsMvpolyPolyAbsExistsPred4) (r : c.MatrixLinearNs2330 y) {z : IsPolynomialRingsEqPred490 D.n ℂ} (h0 : ∀ b, (μ.val y ∘ c.row [] b) ⬝ᵥ z = 0)
    (h1 : ∀ i b, (μ.val y ∘ c.row [i] b) ⬝ᵥ z = if i = b then -1 else 0) : ∃ p, D.artinGaloisDef_152 y *ᵥ p = I • p ∧ ad D.L ℂ (-p) ^ 3 = 0 ∧
      PureShimura.N.MatrixLinearNs34 D (D.e2 (-p)) ∧ D.e2 (-p) *ᵥ (-I • mvpoly_poly_eq_lem_10 y) = -I • mvpoly_poly_eq_lem_10 y + p ∧ MatrixLinearNs650 D (z - (-I • mvpoly_poly_eq_lem_10 y + p)) := by
  obtain ⟨k, v⟩ := (idealSubmoduleDef D K μ n c).2 y r
  have e := ComplexAnalyticNs6.WittSubspaceNs1056.core_arithmetic_eq_lem_9828 (core_arithmetic_mem_lem_1270 r.1) (z - -I • mvpoly_poly_eq_lem_10 y)
  have sumDef_200 : D.artinGaloisDef_152 y *ᵥ mvpoly_poly_eq_lem_10 y = 0 := funext fun k => CharZero.eq_neg_self_iff.1 (congrFun (matrix_eq_lem_1910 (mvpoly_poly_eq_lem_10 y) (mvpoly_poly_eq_lem_10 y)) k)
  have q := (k (z - -I • mvpoly_poly_eq_lem_10 y)).2.1.1 fun w b l => match w, l with
    | [], _ => by
      rw [dotProduct_sub, h0, dotProduct_smul, (k _).1.2 (by simp [ComplexAnalyticNs6.WittSubspaceNs1056.matrix_eq_lem_818, sumDef_200]) [] b le_rfl, smul_zero, sub_zero]
    | [i], _ => by rw [dotProduct_sub, h1, dotProduct_smul, v]; split_ifs <;> simp
  generalize D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ (z - -I • mvpoly_poly_eq_lem_10 y) = p at e q
  have e' : D.artinGaloisDef_152 y *ᵥ -p = I • -p := by rw [mulVec_neg, e, smul_neg]
  have matrix_linear_eq_lem_12938 : ad D.L ℂ (-p) ^ 3 = 0 := ext_iff_mulVec.2 fun x => by
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact ComplexAnalyticNs6.WittSubspaceNs1056.complexAnalyticDef_128 (E := (D.artinGaloisDef_152 y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (ComplexAnalyticNs6.WittSubspaceNs1056.convexMeasureDef_696 (core_arithmetic_mem_lem_1270 r.1)) (ComplexAnalyticNs6.WittSubspaceNs1056.shift e') x
  have a : ad D.L ℂ (-p) *ᵥ (-I • mvpoly_poly_eq_lem_10 y) = p := by
    rw [mulVec_smul, matrix_eq_lem_1910, show ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ -p = _ from e', neg_smul_neg, smul_smul, I_mul_I, neg_smul_neg, one_smul]
  refine ⟨p, e, matrix_linear_eq_lem_12938, (artinGaloisDef_260 D).1 _ matrix_linear_eq_lem_12938, ?_, by rwa [← sub_sub]⟩
  rw [PolynomialRingsNs280.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, a, matrix_linear_eq_lem_11984, neg_mulVec,
    show ad D.L ℂ p *ᵥ p = 0 from funext fun k => CharZero.eq_neg_self_iff.1 (congrFun (matrix_eq_lem_1910 p p) k), neg_zero, smul_zero,
    add_zero]

variable {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {ψ : T.F →+* μ.M} (abs_exists_lem_148 : IsMatrixLinearExistsPred478 μ o m ψ) {x : T.X}
theorem inj_eq_lem_352 : Function.Injective T.ι := IsFractionRing.injective _ _
theorem matrix_linear_eq_lem_8470 (Φ : T.R ≃+* T.R) (f : T.R) : T.ext Φ (T.ι f) = T.ι (Φ f) := IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
theorem matrix_linear_mem_lem_526 (c : AlgebraicNumbers) : T.PolynomialRingsNs64 0 (algebraMap AlgebraicNumbers T.R c) := fun s x => by simp
theorem core_arithmetic_mem_lem_118 (i : m.κ) : m.z i ∈ T.polynomial_rings_exists_lem m.Γ := (m.full _).2 (Algebra.subset_adjoin ⟨i, rfl⟩)
theorem matrix_det_eq_lem_236 (g : T.G) : IsUnit (coeff_deg_sum_mem_lem (o.mat g)).det := isUnit_det_of_right_inverse (B := coeff_deg_sum_mem_lem (o.mat g⁻¹))
  ((Matrix.map_mul (f := Rat.castHom ℂ)).symm.trans (by rw [← map_mul, mul_inv_cancel, map_one]; simp))
theorem core_arithmetic_eq_lem_25726 {g : T.G} {π} (p : PolynomialRingsNs1260 g π) (h : g ∈ m.Γ) {a z} (v : Val m.Γ x a z) : π a = a := by
  obtain ⟨j, f, f1, f', f2, -, -, z0, e, -⟩ := v
  have := congrArg (T.ext (T.ρ g⁻¹).toRingEquiv) e
  rw [map_mul, matrix_linear_eq_lem_8470, matrix_linear_eq_lem_8470, ← p] at this
  exact T.φ.injective (mul_right_cancel₀ ((map_ne_zero_iff _ inj_eq_lem_352).2 fun z => z0 (by rw [z, map_zero]))
    (((congrArg (fun s => _ * T.ι s) (f2 _ (inv_mem h)).symm).trans this).trans ((congrArg _ (f1 _ (inv_mem h))).trans e.symm)))
theorem matrix_linear_exists_lem_218 (a : MatrixLinearNs1998 m n) (h : a.ArtinGaloisNs846 x) (b : Fin n) : ∃ z, Val m.Γ x (a.t b) z :=
  have z0 := left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne h)
  ⟨_, 1, _, core_arithmetic_mem_lem_118 _, _, core_arithmetic_mem_lem_118 _, m.matrix_linear_mem_lem_1776 _, m.matrix_linear_mem_lem_1776 _, z0, by
    rw [(a.ht b).1, div_mul_cancel₀ _ ((map_ne_zero_iff _ inj_eq_lem_352).2 fun z => z0 (by rw [z, map_zero]))], div_mul_cancel₀ _ z0⟩
include abs_exists_lem_148
theorem matrix_linear_eq_lem_2766 (va : IsFinrankLogAbsExistsPred) {g : T.G} (h : g ∈ m.Γ) {π} (p : μ.MatrixLinearNs760 (o.mat g) π) {a z} (v : Val m.Γ x a z) : π (ψ a) = ψ a := by
  obtain ⟨π₀, q, -⟩ := (va T).2.1 g
  obtain ⟨π', p1, p2⟩ := abs_exists_lem_148.pull g π₀ q
  rw [matrix_linear_eq_lem_652 p p1, ← p2, core_arithmetic_eq_lem_25726 q h v]
variable {L : Subring T.F} (hL : ∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z)
include hL
theorem submodule_le_lem_226 (f : L) : ψ f ∈ μ.O (o.pr x) := let ⟨_, h⟩ := (hL _).1 f.2; ((abs_exists_lem_148.val _ _ _).1 (tensor_liouville_eq_zero_lem_4 h)).1
theorem matrix_linear_eq_lem_14102 (va : IsFinrankLogAbsExistsPred) (f : L) (h : μ.val (o.pr x) (ψ f) ≠ 0) : f.1⁻¹ ∈ L := by
  obtain ⟨L', ε, a, b⟩ := (va T).1 m.Γ x
  obtain ⟨z, v⟩ := (hL _).1 f.2
  obtain ⟨p, e⟩ := (a _ _).1 v
  exact (hL _).2 ⟨_, (a _ _).2 ⟨b ⟨_, p⟩ (e.trans_ne (((abs_exists_lem_148.val _ _ _).1 (tensor_liouville_eq_zero_lem_4 v)).2 ▸ h)), rfl⟩⟩
theorem sum_exists_lem_8 [Fintype κ] (a : κ → μ.M) (h : ∀ j, a j ∈ μ.O (o.pr x) ∧ ∀ γ ∈ m.Γ, ∀ π, μ.MatrixLinearNs760 (o.mat γ) π → π (a j) = a j) :
    ∃ (k : ℕ) (z : Fin k → ℂ) (g : Fin k → L) (f : Fin k → κ → L), LinearIndependent AlgebraicNumbers z ∧
      (∃ i, μ.val (o.pr x) (ψ (g i)) ≠ 0) ∧ ∀ j, a j * ∑ i, z i • ψ (g i) = ∑ i, z i • ψ (f i j) := by
  classical
  have hy : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
  have coreArithmeticDef_1410 : Submodule.span ℂ (ψ '' {f | ∃ z, Val m.Γ x f z}) = (Algebra.adjoin ℂ (L.map ψ : Set μ.M)).toSubmodule := by
    rw [Algebra.adjoin_eq_span, ← Set.ext hL]
    exact congrArg (fun s : Submonoid μ.M => Submodule.span ℂ (s : Set μ.M)) (Submonoid.closure_eq (L.map ψ).toSubmonoid).symm
  choose g g1 g2 coreArithmeticDef_2204 using fun j => abs_exists_lem_148.inv x (a j) (h j).1 (h j).2
  have go : ∀ j, g j ∈ μ.O (o.pr x) := fun j => (Submodule.span_le (p := (μ.O _).toSubmodule)).2
    (by rintro _ ⟨f, p, rfl⟩; exact submodule_le_lem_226 abs_exists_lem_148 hL ⟨f, (hL f).2 p⟩) (g1 j)
  have s : ∀ j : Option κ, j.elim 1 a * ∏ i, g i ∈ Submodule.span ℂ (ψ '' {f | ∃ z, Val m.Γ x f z}) := fun j => by
    rw [coreArithmeticDef_1410] at g1 coreArithmeticDef_2204 ⊢
    cases j with
    | none => exact Subalgebra.mul_mem _ (one_mem _) (Subalgebra.prod_mem _ fun i _ => g1 i)
    | some j =>
      rw [← mul_prod_erase _ _ (mem_univ j), ← mul_assoc]
      exact Subalgebra.mul_mem _ (coreArithmeticDef_2204 j) (Subalgebra.prod_mem _ fun i _ => g1 i)
  choose r cf v e using fun j => Submodule.mem_span_set'.1 (s j)
  choose f f1 f2 using fun j l => (v j l).2
  have IsAbelianHeightsLePred24 : ∀ q : AlgebraicNumbers, ∃ f : L, ψ f = AlgClosureLoc2 q := fun q => by
    obtain ⟨f, p⟩ := (T.matrix_linear_iff_lem_150 _).2 ⟨0, algebraMap AlgebraicNumbers _ q, algebraMap AlgebraicNumbers _ 1, matrix_linear_mem_lem_526 _, matrix_linear_mem_lem_526 _, rfl⟩
    have : ∀ x, Val m.Γ x f q := fun x => ⟨0, _, fun g _ => (T.ρ g).commutes q, _, fun g _ => (T.ρ g).commutes 1, matrix_linear_mem_lem_526 _,
      matrix_linear_mem_lem_526 _, by simp, by simp [p], by simp⟩
    refine ⟨⟨f, (hL f).2 ⟨_, this x⟩⟩, (matrix_linear_eq_lem_12000 fun y p _ => ?_).symm⟩
    obtain ⟨x, rfl⟩ := o.im.1.ge p
    exact (PolynomialRingsNs1928.const (μ := μ) p _).2.symm ▸ (abs_exists_lem_148.val _ _ _).1 (tensor_liouville_eq_zero_lem_4 (this x))
  choose u hu using IsAbelianHeightsLePred24
  let W := Submodule.span AlgebraicNumbers (Set.range fun p : Σ j, Fin (r j) => cf p.1 p.2)
  have : Module.Finite AlgebraicNumbers W := .span_of_finite _ (Set.finite_range _)
  let β := Module.finBasis AlgebraicNumbers W
  have q : ∀ j, j.elim 1 a * ∏ i, g i = ∑ i, (β i).1 • ψ (∑ l, u (β.repr ⟨cf j l, Submodule.subset_span ⟨⟨j, l⟩, rfl⟩⟩ i) *
      ⟨f j l, (hL _).2 (f1 j l)⟩ : L) := fun j => by
    simp only [← e, AddSubmonoidClass.coe_finset_sum, Subring.coe_mul, map_sum, map_mul, hu, f2, smul_sum, ← Algebra.smul_def,
      smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_smul]
    refine congrArg (· • _) ((congrArg Subtype.val (β.sum_repr ⟨cf j l, Submodule.subset_span ⟨⟨j, l⟩, rfl⟩⟩)).symm.trans ?_)
    rw [AddSubmonoidClass.coe_finset_sum]
    exact sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨_, _, _, fun i j => _, β.linearIndependent.map' W.subtype W.ker_subtype, not_forall.1 fun z => ?_,
    fun j => (congrArg _ ((q none).symm.trans (one_mul _))).trans (q (some j))⟩
  refine prod_ne_zero_iff.2 (fun i _ => g2 i) ((PolynomialRingsNs1928.sum_prod_mem_of_mvpoly_poly_lem hy (fun i => ⟨go i, rfl⟩) univ).2.symm.trans ?_)
  rw [← one_mul (∏ i, g i), show 1 * ∏ i, g i = _ from q none]
  simpa using (PolynomialRingsNs1928.core_arithmetic_prop_lem_8 hy (fun i => PolynomialRingsNs1928.smul hy (β i).1 ⟨submodule_le_lem_226 abs_exists_lem_148 hL _, z i⟩) univ).2

end PureShimura.MatrixLinearNs2048.P
