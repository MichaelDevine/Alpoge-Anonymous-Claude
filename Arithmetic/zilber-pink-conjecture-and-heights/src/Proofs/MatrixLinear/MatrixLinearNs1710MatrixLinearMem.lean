import Proofs.MatrixLinear.MatrixLinearNs2780MatrixMatrix34
import Proofs.TensorLiouville.CombinatoricsGraphNs1064AbsPred2
import Proofs.MatrixLinear.LMatrixLinearMemPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.N.MatrixLinearNs1710
open Matrix Complex Filter Topology PureShimura.PolynomialRingsNs280 PureShimura.L
open PureShimura.N.MatrixLinearNs2780 (matrixMatrixDef_34 matrix_sum_eq_lem_182 matrix_linear_eq_zero_lem_604 G convex_measure_eq_zero_lem_32 discr_eq_zero_lem tendsto_sum_eq_lem matrix_linear_prop_lem_1686 deriv_prop_lem_14 matrix_linear_mem_lem_592 sum_eq_lem_76)
variable {D : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} {x₀ x y : IsPolynomialRingsEqPred490 D.n ℝ} {Q : CoreArithmeticNs1920 D.n ℝ}

theorem matrix_linear_mem_lem_2158 (h : D.ArtinGaloisNs1668 U x₀) : ∀ z ∈ matrixLinearDef_666 U, ad D.L ℝ x₀ *ᵥ z ∈ matrixLinearDef_666 U := fun _ hz =>
  (submodule_iff_lem_198 (W := (matrixLinearDef_666 U).comap (ad D.L ℝ x₀).mulVecLin)).2 h.2.2 hz
theorem artin_galois_exists_lem_102 (h : D.ArtinGaloisNs1668 U x₀) {s : IsPolynomialRingsEqPred490 D.n ℝ} (hs : s ∈ matrixLinearDef_666 U) : ∀ z ∈ matrixLinearDef_666 U, ad D.L ℝ s *ᵥ z ∈ matrixLinearDef_666 U := fun _ hz =>
  (submodule_iff_lem_198 (W := (matrixLinearDef_666 U).comap (ad D.L ℝ s).mulVecLin)).2 (fun u hu => by
    show ad D.L ℝ s *ᵥ matrix_linear_prop_of_prime_lem_26 u ∈ matrixLinearDef_666 U
    rw [matrix_eq_lem_1910]
    exact neg_mem ((submodule_iff_lem_198 (W := (matrixLinearDef_666 U).comap (ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 u)).mulVecLin)).2 (fun v core_arithmetic_eq_lem_15176 =>
      show ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 u) *ᵥ matrix_linear_prop_of_prime_lem_26 v ∈ matrixLinearDef_666 U from matrix_linear_eq_lem_6016 (L := D.L) u v ▸ submodule_iff_lem_144 (h.2.1 u hu v core_arithmetic_eq_lem_15176)) hs)) hz
theorem matrix_linear_iff_lem_426 {z : IsPolynomialRingsEqPred490 D.n ℝ} (h : z ∈ matrixLinearDef_666 U) : mvpoly_poly_eq_lem_10 z ∈ core_arithmetic_le_lem U :=
  convex_measure_iff_lem_52.2 fun φ => matrix_linear_iff_lem_1258.1 h (φ ∘ₗ (ofRealAm.toLinearMap.restrictScalars ℚ))

theorem proj (h : D.ArtinGaloisNs1668 U x₀) : ∃ Q : CoreArithmeticNs1920 D.n ℝ, (∀ z, Q *ᵥ z = 0 ↔ z ∈ matrixLinearDef_666 U) ∧
    ∀ s, (∀ z ∈ matrixLinearDef_666 U, ad D.L ℝ s *ᵥ z ∈ matrixLinearDef_666 U) → Q * ad D.L ℝ s = ad D.L ℝ s * Q := by
  obtain ⟨W, hW, hc⟩ : ∃ W : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ), (∀ w, w ∈ W ↔ ∀ z ∈ matrixLinearDef_666 U, z ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ w = 0) ∧
      (Disjoint (matrixLinearDef_666 U) W → IsCompl (matrixLinearDef_666 U) W) :=
    ⟨(toBilin' (matrix_linear_mem_lem_2370 D.L ℝ)).orthogonal (matrixLinearDef_666 U), fun w => forall₂_congr fun z _ => by
      rw [← toBilin'_apply'], (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint fun a b e => by
        rwa [toBilin'_apply', matrix_linear_eq_lem_2948, ← toBilin'_apply'] at e).2⟩
  have d : ∀ w ∈ matrixLinearDef_666 U, w ∈ W → w = 0 := fun w a b => by_contra fun n => by
    have p := (CoreArithmeticNs322.convex_measure_iff_lem_96 h.1).2.dotProduct_mulVec_pos n
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, matrix_linear_eq_lem_2948, (hW w).1 b _ (by
      rw [add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
      exact add_mem a (Submodule.smul_mem _ _ (matrix_linear_mem_lem_2158 h _ (matrix_linear_mem_lem_2158 h _ a)))), neg_zero] at p
    exact lt_irrefl _ p
  choose a a1 b mvpoly_poly_eq_lem_1986 e using fun i => Submodule.mem_sup.1
    ((hc (Submodule.disjoint_def.2 d)).sup_eq_top.ge (Submodule.mem_top (x := Pi.single i (1 : ℝ))))
  have q : ∀ z, (of b)ᵀ *ᵥ z ∈ W ∧ z - (of b)ᵀ *ᵥ z ∈ matrixLinearDef_666 U := fun z => by
    have : (of b)ᵀ *ᵥ z = ∑ i, z i • b i := by rw [mulVec_transpose, vecMul_eq_sum]; rfl
    rw [this]
    refine ⟨sum_mem fun i _ => W.smul_mem _ (mvpoly_poly_eq_lem_1986 i), ?_⟩
    nth_rewrite 1 [pi_eq_sum_univ' z]
    rw [← Finset.sum_sub_distrib]
    exact sum_mem fun i _ => by rw [← smul_sub, ← e, add_sub_cancel_right]; exact Submodule.smul_mem _ _ (a1 i)
  generalize (of b)ᵀ = Q at q
  refine ⟨Q, fun z => ⟨fun e => by simpa only [e, sub_zero] using (q z).2, fun hz =>
    d _ (sub_sub_cancel z (Q *ᵥ z) ▸ sub_mem hz (q z).2) (q z).1⟩, fun s hs => mulVec_injective (funext fun z => ?_)⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine sub_eq_zero.1 (d _ ?_ (sub_mem (q _).1 ((hW _).2 fun u hu => ?_)))
  · have := sub_mem (hs _ (q z).2) (q (ad D.L ℝ s *ᵥ z)).2
    rwa [mulVec_sub, sub_sub_sub_cancel_left] at this
  · exact neg_eq_zero.1 ((matrix_eq_lem_1636 s u _).symm.trans ((hW _).1 (q z).1 _ (hs u hu)))

theorem sum_iff_lem {s : IsPolynomialRingsEqPred490 D.n ℝ} (h : Q * ad D.L ℝ s = ad D.L ℝ s * Q) : Commute (Q.map ofReal) (D.artinGaloisDef_152 s) := by
  rw [artinGaloisDef_152, matrix_eq_lem_400]
  exact (Matrix.map_mul (f := ofRealHom)).symm.trans (h ▸ Matrix.map_mul (f := ofRealHom))

def ArtinGaloisNs636 (Q : CoreArithmeticNs1920 D.n ℝ) (x : IsPolynomialRingsEqPred490 D.n ℝ) (g : CoreArithmeticNs1920 D.n ℂ) : Prop :=
  Commute (Q.map ofReal) g ∧ Q.map ofReal *ᵥ g *ᵥ mvpoly_poly_eq_lem_10 x = Q.map ofReal *ᵥ mvpoly_poly_eq_lem_10 x
theorem ArtinGaloisNs636.mul {g g' : CoreArithmeticNs1920 D.n ℂ} (h : ArtinGaloisNs636 Q x g) (h' : ArtinGaloisNs636 Q x g') : ArtinGaloisNs636 Q x (g * g') := ⟨h.1.mul_right h'.1, by
  rw [← mulVec_mulVec, mulVec_mulVec _ _ g, h.1, ← mulVec_mulVec, h'.2, mulVec_mulVec, ← h.1, ← mulVec_mulVec, h.2]⟩
theorem matrix_linear_prop_lem_522 (h : D.ArtinGaloisNs1668 U x₀) (witt_subspace_eq_lem_336 : ∀ z, Q *ᵥ z = 0 ↔ z ∈ matrixLinearDef_666 U)
    (core_arithmetic_exists_lem_182 : ∀ s, (∀ z ∈ matrixLinearDef_666 U, ad D.L ℝ s *ᵥ z ∈ matrixLinearDef_666 U) → Q * ad D.L ℝ s = ad D.L ℝ s * Q)
    (hx : Commute (Q.map ofReal) (D.artinGaloisDef_152 x)) {Z : IsPolynomialRingsEqPred490 D.n ℂ} (IsConvexMeasureExistsPred82 : Z ∈ core_arithmetic_le_lem U) : ArtinGaloisNs636 Q x (D.e2 Z) := by
  have h1 : Commute (Q.map ofReal) (ad D.L ℂ Z) ∧ Q.map ofReal *ᵥ Z = 0 := by
    induction IsConvexMeasureExistsPred82 using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨u, hu, rfl⟩ := hz
      exact ⟨sum_iff_lem (core_arithmetic_exists_lem_182 _ (artin_galois_exists_lem_102 h (submodule_iff_lem_144 hu))), (matrix_linear_eq_of_matrix_lem_1158 _ _).symm.trans (by
        rw [(witt_subspace_eq_lem_336 _).2 (submodule_iff_lem_144 hu)]; exact funext fun _ => ofReal_zero)⟩
    | zero => exact ⟨by rw [sum_eq_zero_lem_176]; exact Commute.zero_right _, mulVec_zero _⟩
    | add a b _ _ ha hb => exact ⟨by rw [matrix_linear_eq_lem_7480]; exact ha.1.add_right hb.1, by rw [mulVec_add, ha.2, hb.2, add_zero]⟩
    | smul t a _ ha => exact ⟨by rw [matrix_linear_eq_zero_lem_1314]; exact ha.1.smul_right t, by rw [mulVec_smul, ha.2, smul_zero]⟩
  have h2 : Q.map ofReal *ᵥ ad D.L ℂ Z *ᵥ mvpoly_poly_eq_lem_10 x = 0 := by
    rw [matrix_eq_lem_1910, mulVec_neg, mulVec_mulVec, show Q.map ofReal * ad D.L ℂ (mvpoly_poly_eq_lem_10 x) = _ from hx, ← mulVec_mulVec, h1.2,
      mulVec_zero, neg_zero]
  refine ⟨((Commute.one_right _).add_right h1.1).add_right ((h1.1.pow_right 2).smul_right _), ?_⟩
  rw [e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_add, h2, mulVec_smul,
    mulVec_mulVec, h1.1, ← mulVec_mulVec, h2, mulVec_zero, smul_zero, add_zero, add_zero]

theorem matrix_linear_eq_lem_9746 (h : x ∈ D.X) : D.artinGaloisDef_152 x * D.mvpoly_poly_coeff_ne_zero_lem x = I • D.mvpoly_poly_coeff_ne_zero_lem x ∧ D.mvpoly_poly_coeff_ne_zero_lem x * D.artinGaloisDef_152 x = I • D.mvpoly_poly_coeff_ne_zero_lem x := by
  have h3 : D.artinGaloisDef_152 x ^ 3 = -D.artinGaloisDef_152 x := CoreArithmeticNs322.convexMeasureDef_696 h
  have c : Commute (D.artinGaloisDef_152 x) (D.mvpoly_poly_coeff_ne_zero_lem x) :=
    ((((Commute.refl _).smul_right I).add_right ((Commute.refl _).pow_right 2)).smul_right _).neg_right
  rw [← c, and_self_iff, mvpoly_poly_coeff_ne_zero_lem]
  generalize D.artinGaloisDef_152 x = A at h3
  rw [mul_neg, mul_smul_comm, mul_add, mul_smul_comm, ← pow_succ', h3, ← sq, smul_neg, smul_comm I, smul_add I,
    smul_smul I, I_mul_I, neg_one_smul, add_comm]

theorem coreArithmeticDef_1080 (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (hx : x ∈ D.X) (h : Commute (Q.map ofReal) (D.artinGaloisDef_152 x)) {g : CoreArithmeticNs1920 D.n ℂ} (h1 : MatrixLinearNs34 D g)
    (h2 : ArtinGaloisNs636 Q x g) (t : IsTensorLiouvilleMemPred2 D g x y) : Q *ᵥ (y - x) = 0 := by
  have k : D.WittSubspacePointsNs4 (Q.map ofReal) x := by
    have a : Commute (Q.map ofReal) (D.pm x) := ((h.smul_right I).sub_right (h.pow_right 2)).smul_right _
    have b : Commute (Q.map ofReal) (D.mvpoly_poly_coeff_ne_zero_lem x) := (((h.smul_right I).add_right (h.pow_right 2)).smul_right _).neg_right
    have a' : D.pm x * D.pm x = D.pm x := CoreArithmeticNs322.core_arithmetic_eq_zero_lem_696 (CoreArithmeticNs322.convexMeasureDef_696 hx)
    have b' : D.mvpoly_poly_coeff_ne_zero_lem x * D.mvpoly_poly_coeff_ne_zero_lem x = D.mvpoly_poly_coeff_ne_zero_lem x := CoreArithmeticNs322.core_arithmetic_eq_lem_3660 (matrix_linear_eq_lem_9746 hx).2
    exact ⟨by rw [← a, mul_assoc, mul_sub, mul_one, a', sub_self, mul_zero],
      by rw [mul_assoc, b, ← mul_assoc, sub_mul, one_mul, b', sub_self, zero_mul]⟩
  have c := ((artinGaloisDef_260 D).2.2 y t.1).2.2.1 Q (((((artinGaloisDef_260 D).2.2 x hx).2.2.2 g y h1 t).2.2 _).2 (by
    rwa [mul_assoc, h2.1, nonsing_inv_mul_cancel_left _ _ h1.1]))
  have e : D.artinGaloisDef_152 y *ᵥ (mvpoly_poly_eq_lem_10 y - g *ᵥ mvpoly_poly_eq_lem_10 x) = I • (mvpoly_poly_eq_lem_10 y - g *ᵥ mvpoly_poly_eq_lem_10 x) := by
    rw [← t.2, mulVec_mulVec, (matrix_linear_eq_lem_9746 t.1).1, smul_mulVec]
  have e1 : Q.map ofReal *ᵥ (mvpoly_poly_eq_lem_10 y - g *ᵥ mvpoly_poly_eq_lem_10 x) = mvpoly_poly_eq_lem_10 (Q *ᵥ (y - x)) := by
    rw [mulVec_sub, h2.2, ← mulVec_sub, matrix_linear_eq_of_matrix_lem_1158]
    exact congrArg _ (funext fun i => (ofReal_sub _ _).symm)
  replace e := congrArg (Q.map ofReal *ᵥ ·) e
  beta_reduce at e
  rw [mulVec_mulVec, sum_iff_lem c, ← mulVec_mulVec, mulVec_smul, e1, artinGaloisDef_152, matrix_eq_lem_400, ← matrix_linear_eq_of_matrix_lem_1158] at e
  generalize Q *ᵥ (y - x) = s at e
  exact funext fun i => by simpa [mvpoly_poly_eq_lem_10] using (congrArg im (congrFun e i)).symm

theorem convex_measure_eq_of_measurable_lem_2 (a : D.MatrixLinearNs1498) (h : x ∈ D.X) (V : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ)) (hV : ∀ z, D.pm x *ᵥ matrixMatrixDef_34 a ℂ z ∈ V) :
    ∃ (k : ℕ) (ξ : Fin k → IsPolynomialRingsEqPred490 D.n ℂ) (l : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] (Fin a.m → ℂ) × (Fin k → ℂ)), a.m + k = Module.finrank ℂ V ∧
      (∀ i, ξ i ∈ V) ∧ (∀ p : (Fin a.m → ℂ) × (Fin k → ℂ), l (D.pm x *ᵥ matrixMatrixDef_34 a ℂ p.1 + ∑ i, p.2 i • ξ i) = p) ∧
      Set.InjOn l V := by
  let f := (D.pm x).mulVecLin ∘ₗ matrixMatrixDef_34 a ℂ
  obtain ⟨W, hW⟩ := f.range.exists_isCompl
  let b := Module.finBasis ℂ ↥(W ⊓ V)
  let T := f.coprod ((W ⊓ V).subtype ∘ₗ b.equivFun.symm.toLinearMap)
  have hT : ∀ p, T p = D.pm x *ᵥ matrixMatrixDef_34 a ℂ p.1 + ∑ i, p.2 i • (b i).1 := fun p => by simp [T, f]
  have linear_recurrence_eq_lem_476 : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot'.2 fun p e => by
    have e' : f p.1 + (b.equivFun.symm p.2).1 = 0 := e
    have z : f p.1 = 0 := Submodule.disjoint_def.1 hW.disjoint _ ⟨_, rfl⟩ (by
      rw [eq_neg_of_add_eq_zero_left e']
      exact neg_mem (b.equivFun.symm p.2).2.1)
    rw [z, zero_add] at e'
    exact Prod.ext (MatrixLinearNs2780.inj a h z) (b.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext e'))
  obtain ⟨l, hl⟩ := T.exists_leftInverse_of_injective linear_recurrence_eq_lem_476
  have mvpoly_poly_ideal_mem_lem_34 : LinearMap.range T = V := le_antisymm (by
    rintro _ ⟨p, rfl⟩
    exact add_mem (hV p.1) (b.equivFun.symm p.2).2.2) fun w e => by
    obtain ⟨_, ⟨z, rfl⟩, w', m, rfl⟩ := Submodule.mem_sup.1 (hW.sup_eq_top.ge (Submodule.mem_top (x := w)))
    exact ⟨(z, b.equivFun ⟨w', m, (V.add_mem_iff_right (hV z)).1 e⟩),
      congrArg (f z + ·.1) (b.equivFun.symm_apply_apply _)⟩
  have r := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 linear_recurrence_eq_lem_476)
  rw [mvpoly_poly_ideal_mem_lem_34, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at r
  refine ⟨_, fun i => (b i).1, l, r.symm, fun i => (b i).2.2, fun p => hT p ▸ LinearMap.congr_fun hl p,
    fun w m w' m' e => ?_⟩
  obtain ⟨p, rfl⟩ := mvpoly_poly_ideal_mem_lem_34.ge m
  obtain ⟨p', rfl⟩ := mvpoly_poly_ideal_mem_lem_34.ge m'
  exact congrArg T ((LinearMap.congr_fun hl p).symm.trans (e.trans (LinearMap.congr_fun hl p')))

theorem matrix_linear_eq_lem_10440 (ch : PolynomialRingsMapsNs) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (abelian_heights_le_lem_94 : IsAbsExistsPred366) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) : CombinatoricsGraphNs1064.IsSumEventuallyPred := by
  intro D a U x₀ hn hN
  have h := hn.1
  obtain ⟨-, -, -, -, -, s1, s2, -⟩ := core_arithmetic_le_lem_6338 D U x₀ hn
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := proj hn
  have matrix_linear_mem_lem_1776 : ∀ z, matrixMatrixDef_34 a ℂ z ∈ core_arithmetic_le_lem U := fun z => matrix_sum_eq_lem_182 a z ▸ sum_mem fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, hN j, funext fun i => by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, submoduleDef_248]⟩)
  have matrix_linear_ne_zero_lem_38 : ∀ Z ∈ core_arithmetic_le_lem U, D.artinGaloisDef_152 x₀ *ᵥ Z ∈ core_arithmetic_le_lem U := fun Z IsConvexMeasureExistsPred82 =>
    (Submodule.span_le (p := (core_arithmetic_le_lem U).comap (D.artinGaloisDef_152 x₀).mulVecLin)).2 (by
      rintro _ ⟨u, hu, rfl⟩
      show ad D.L ℂ (mvpoly_poly_eq_lem_10 x₀) *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 u) ∈ core_arithmetic_le_lem U
      rw [matrix_eq_lem_400, ← matrix_linear_eq_of_matrix_lem_1158]
      exact matrix_linear_iff_lem_426 (hn.2.2 u hu)) IsConvexMeasureExistsPred82
  obtain ⟨k, ξ, l, hk, h_step_hyp_30254, hl, absDef_184⟩ := convex_measure_eq_of_measurable_lem_2 a h (D.slice U x₀) fun z => ⟨by
    rw [pm, smul_mulVec, sub_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
    exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (matrix_linear_ne_zero_lem_38 _ (matrix_linear_mem_lem_1776 z))) (matrix_linear_ne_zero_lem_38 _ (matrix_linear_ne_zero_lem_38 _ (matrix_linear_mem_lem_1776 z)))), _, rfl⟩
  have hξ : ∀ i, D.pm x₀ *ᵥ ξ i = ξ i := fun i => by
    obtain ⟨w, e⟩ := (h_step_hyp_30254 i).2
    rw [← e, mulVecLin_apply, mulVec_mulVec, show D.pm x₀ * D.pm x₀ = D.pm x₀ from CoreArithmeticNs322.core_arithmetic_eq_zero_lem_696 (CoreArithmeticNs322.convexMeasureDef_696 h)]
  have c0 := sum_iff_lem (core_arithmetic_exists_lem_182 _ (matrix_linear_mem_lem_2158 hn))
  refine ⟨k, ξ, hk.trans s2, h_step_hyp_30254, fun z x y hx t => ⟨t.1, ?_⟩, fun O hO => ?_⟩
  · have c := sum_iff_lem (core_arithmetic_exists_lem_182 x fun u hu => by
      rw [← sub_add_cancel x x₀, matrix_linear_eq_lem_7480, add_mulVec]
      exact add_mem (artin_galois_exists_lem_102 hn hx.2 u hu) (matrix_linear_mem_lem_2158 hn u hu))
    exact sub_add_sub_cancel y x x₀ ▸ add_mem ((witt_subspace_eq_lem_336 _).1 (coreArithmeticDef_1080 artinGaloisDef_260 hx.1 c (matrix_linear_mem_lem_592 a artinGaloisDef_260 z)
      (matrix_linear_prop_lem_522 hn witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 c (matrix_linear_eq_zero_lem_604 a z ▸ matrix_linear_mem_lem_1776 z)) t)) hx.2
  obtain ⟨Φ, core_arithmetic_mem_of_det_lem, det_deriv_ne_zero_lem, val_fld_2292⟩ := abelian_heights_le_lem_94 D x₀ h x₀ h
  obtain ⟨c1, c2⟩ := (ch D).1 x₀ h
  obtain ⟨-, n, -, c⟩ := (artinGaloisDef_260 D).2.2 x₀ h
  have ev : ∀ᶠ p in 𝓝 0, ∃ y, IsTensorLiouvilleMemPred2 D (G a ξ p) x₀ y ∧ D.co x₀ y = Φ (G a ξ p) :=
    ((tendsto_sum_eq_lem a ξ).eventually (val_fld_2292 _ univ_mem)).mono fun p e =>
      let ⟨y, _, e'⟩ := e (matrix_linear_prop_lem_1686 a artinGaloisDef_260 h hξ p)
      ⟨y, e'⟩
  rw [← convex_measure_eq_zero_lem_32 a ξ] at core_arithmetic_mem_of_det_lem det_deriv_ne_zero_lem
  have S : HasStrictFDerivAt (fun p => l (Φ (G a ξ p))) 
      (ContinuousLinearEquiv.refl ℂ ((Fin a.m → ℂ) × (Fin k → ℂ))).toContinuousLinearMap 0 := by
    refine (l.toContinuousLinearMap.hasStrictFDerivAt.comp 0
      (core_arithmetic_mem_of_det_lem.hasStrictFDerivAt.comp 0 (discr_eq_zero_lem a ξ 0).hasStrictFDerivAt)).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    change l (fderiv ℂ Φ (G a ξ 0) (fderiv ℂ (F := CoreArithmeticNs2252 D.n) (G a ξ) 0 p)) = p
    rw [deriv_prop_lem_14, det_deriv_ne_zero_lem _ rfl, mulVec_add, sum_eq_lem_76 hξ, hl]
  obtain ⟨y, t, e⟩ := ev.self_of_nhds
  rw [convex_measure_eq_zero_lem_32] at t
  rw [(c _ _ CoreArithmeticNs322.matrix_linear_eq_zero_lem_90 (CoreArithmeticNs322.det_ne_zero_lem_2 h)).1 y t] at e
  have m := image_mem_map (m := fun p => l (Φ (G a ξ p))) (inter_mem hO ev)
  rw [S.map_nhds_eq_of_equiv, ← e] at m
  filter_upwards [(l.continuous_of_finiteDimensional.continuousAt.comp_continuousWithinAt
    ((c1 x₀ h).mono (show D.submoduleAbsDef U x₀ ⊆ D.X from fun _ h => h.1))) m, self_mem_nhdsWithin] with x ⟨p, ⟨o, y, t, e⟩, f⟩ hx
  have w : y ∈ D.submoduleAbsDef U x₀ := ⟨t.1, (witt_subspace_eq_lem_336 _).1 (coreArithmeticDef_1080 artinGaloisDef_260 h c0 (matrix_linear_prop_lem_1686 a artinGaloisDef_260 h hξ p) ((matrix_linear_prop_lem_522 hn witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 c0
    (matrix_linear_eq_zero_lem_604 a p.1 ▸ matrix_linear_mem_lem_1776 p.1)).mul (matrix_linear_prop_lem_522 hn witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 c0 (sum_mem fun i _ => Submodule.smul_mem _ _ (h_step_hyp_30254 i).1))) t)⟩
  have := absDef_184 ((s1 y t.1).1 w) ((s1 x hx.1).1 hx) ((congrArg l e).trans f)
  exact ⟨p, o, (c _ _ ((artinGaloisDef_260 D).1 _ (n _ (c2 x hx.1).1)) (c2 x hx.1).2.1).1 y (this ▸ (c2 y t.1).2.1) ▸ t⟩

end PureShimura.N.MatrixLinearNs1710
