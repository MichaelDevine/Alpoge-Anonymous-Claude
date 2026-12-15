import Proofs.CoreArithmetic.CoreArithmeticNs3550SchemesCurvesNs922

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.C.CoreArithmeticNs3550
open Matrix Finset Filter Topology PureShimura PureShimura.MatrixLinearNs2048 PureShimura.MatrixLinearNs2048.P
open MatrixLinearNs826 (CoreArithmeticNs812)
open CoreArithmeticNs3762 (coeff_deg_sum_mem_lem)
open ArtinGaloisNs1350 (AlgebraicNumbers CombinatoricsGraphNs618 ArtinGaloisNs300 Is)
variable {D : PolynomialRingsNs280} {K : CoreArithmeticNs812 D} {μ : MatrixLinearNs186 K} {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {C : D.LinearRecurrenceNs6} {m : T.MatrixLinearNs1644} {ψ : T.F →+* μ.M}
  (hm : Is o 1 C 3 m) (abs_exists_lem_148 : IsMatrixLinearExistsPred478 μ o m ψ)
local notation "AlgClosureLoc2" => algebraMap ℂ (MatrixLinearNs186.M μ)
include hm abs_exists_lem_148

theorem matrix_linear_eventually_lem_124 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) {u : T.R} (core_arithmetic_eq_lem_4108 : u ∈ T.polynomial_rings_exists_lem m.Γ) {j : ℕ} (du : T.PolynomialRingsNs64 j u) {U : μ.M} (hu : SchemesCurvesNs922 μ (matrixLinearDef_550 o u) U) {f : T.F}
    (fx : ∀ g ∈ m.Γ, ∀ π, μ.MatrixLinearNs760 (o.mat g) π → π (ψ f) = ψ f) (h : U * ψ f ∈ CoreArithmeticNs2062 μ) :
    ∃ Φ ∈ T.polynomial_rings_exists_lem m.Γ, T.PolynomialRingsNs64 j Φ ∧ T.φ f * T.ι u = T.ι Φ := by
  obtain ⟨G, hG, prop_fld_1360⟩ := h
  have polynomial_rings_iff_lem_218 : D.ArtinGaloisNs1316 3 (T.k * j) G := ⟨hG, fun γ k y hy => by
    obtain ⟨g, hg⟩ := (o.inj.2 _).2 (ConvexMeasureNs1604.core_arithmetic_exists_lem_732 k)
    have artinGaloisDef_1108 : g ∈ m.Γ := (hm.core_arithmetic_eq_of_matrix_lem_476 g).2 ⟨γ, k, by rw [Matrix.one_mul, Matrix.mul_one]; exact hg⟩
    obtain ⟨π₀, p₀, -⟩ := (core_arithmetic_eq_lem_16654 T).2.1 g
    obtain ⟨π, p, -⟩ := abs_exists_lem_148.pull g π₀ p₀
    obtain ⟨J, hj⟩ := SchemesCurvesNs922.ex μ (CombinatoricsGraphNs1064.P.det_norm_ne_zero_lem cn (coeff_deg_sum_mem_lem (o.mat g)))
    have pl : ∀ {f a}, SchemesCurvesNs922 μ f a → SchemesCurvesNs922 μ (fun y => f (submoduleMatrixMatrixDef_2 (o.mat g) *ᵥ y)) (π a) := fun h y hy =>
      have y' := (matrix_linear_eq_lem_5740 o g).2.2.2 y hy
      have mm := ((p _).2 y hy).1.2 (h _ y').1
      ⟨mm, (((p _).2 y hy).2 mm).trans (h _ y').2⟩
    have e : π U = U * J ^ (T.k * j) := (pl hu).eq (hu.mul (hj.pow _)) fun y hy =>
      (core_arithmetic_eq_lem_13602 g du hy).symm.trans (by rw [core_arithmetic_eq_lem_4108 g⁻¹ (inv_mem artinGaloisDef_1108)])
    have v := (pl prop_fld_1360 y hy).2
    rw [map_mul, e, fx g artinGaloisDef_1108 π p, mul_right_comm, (prop_fld_1360.mul (hj.pow _) y hy).2] at v
    have a1 : arithmeticAction γ y = submoduleMatrixMatrixDef_2 (o.mat g) *ᵥ y := by rw [hg]; exact (ConvexMeasureNs1604.core_arithmetic_eq_lem_4192 γ y).symm
    have a2 : γ.1.map (Int.cast : ℤ → ℂ) = coeff_deg_sum_mem_lem (o.mat g) := by rw [hg]; exact Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
    rw [a1, a2]
    exact v.symm.trans (mul_comm _ _)⟩
  obtain ⟨l, c, g, hg, e⟩ := (o.polynomial_rings_iff_lem_218 3 j G three_pos).1 polynomial_rings_iff_lem_218
  obtain ⟨j', A, B, dA, h_le_hyp_2858, q⟩ := (T.matrix_linear_iff_lem_150 _).1 ⟨f, rfl⟩
  by_cases constantZero : B = 0
  · exact ⟨0, fun _ _ => map_zero _, matrix_linear_eq_lem_2264 j, by rw [q, constantZero, map_zero, div_zero, zero_mul]⟩
  have matrix_linear_eq_lem_4104 : T.ι B ≠ 0 := (map_ne_zero_iff _ inj_eq_lem_352).2 constantZero
  have q' : T.φ f * T.ι B = T.ι A := by rw [q]; exact div_mul_cancel₀ _ matrix_linear_eq_lem_4104
  obtain ⟨A', hA⟩ := SchemesCurvesNs922.ex μ (matrix_linear_mem_lem_2644 o (j := j') dA)
  obtain ⟨B', hB⟩ := SchemesCurvesNs922.ex μ (matrix_linear_mem_lem_2644 o (j := j') h_le_hyp_2858)
  have fr := mvpoly_poly_exists_lem_126 abs_exists_lem_148 (j := j') dA h_le_hyp_2858 q' hA hB
  obtain ⟨r, hr⟩ := finrank_exists_of_card_abs_lem T.ev T.ind (u * A) (fun i => g i * B) c fun x => by
    have hy := matrix_linear_exists_lem_1194 o x
    obtain ⟨s, hs⟩ := matrix_linear_eq_lem_10234 o x
    have v := (prop_fld_1360.mul hB _ hy).2
    rw [mul_assoc, fr, (hu.matrix_linear_le_lem_816 hA _ hy).2, hs (matrix_linear_eq_lem_8798 du (j' := j') dA)] at v
    refine mul_left_cancel₀ (pow_ne_zero (j + j') s.ne_zero) (v.trans ?_)
    show G (o.pr x) * matrixLinearDef_550 o B (o.pr x) = _
    rw [e _ hy, sum_mul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, ← hs (matrix_linear_eq_lem_8798 (hg i).1 (j' := j') h_le_hyp_2858), matrix_linear_eq_lem_898, mul_assoc]
    rfl
  refine ⟨∑ i, r i • g i, fun γ k => ?_, fun s x => ?_, mul_right_cancel₀ matrix_linear_eq_lem_4104 ?_⟩
  · obtain ⟨β, b, e⟩ := abs_exists_lem_148.core_arithmetic_eq_of_matrix_lem_476 γ k
    simp only [map_sum, map_smul, fun i => (hg i).2 γ β b e]
  · have := fun i => (hg i).1 s x
    simp only at this ⊢
    simp only [map_sum, map_smul, this, mul_sum, mul_smul_comm]
  · rw [mul_right_comm, q', ← map_mul, ← map_mul, mul_comm A, ← hr, sum_mul]
    simp only [smul_mul_assoc]

theorem polynomial_rings_eq_lem_4394 (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (val_lt_lem_128 : IsSchemesCurvesExistsPred80) {n : ℕ} (a : MatrixLinearNs1998 m n) (c : MatrixLinearNs2048.MatrixLinearNs44 μ n) {x : T.X} (matrixDef_332 : a.ArtinGaloisNs846 x) (hc : ∀ b, ψ (a.t b) = c.t b) :
    ∃ U ∈ CoreArithmeticNs2062 μ, SchemesCurvesNs922 μ (matrixLinearDef_550 o (m.z (a.I 0) * m.J a.I)) U ∧ ∀ w b k, w.length ≤ 3 → PolynomialRingsNs922 (CoreArithmeticNs2062 μ) U (6 * n + 8) (c.row w b k) := by
  obtain rfl : n = K.N := a.hn.trans (o.can.2.trans (ArtinGaloisNs2390.core_arithmetic_eq_lem_2346 K).symm)
  obtain ⟨t, -, ht⟩ := val_lt_lem_128 T D o C m hm K a.hn
  choose Z IsConvexMeasureExistsPred82 using fun i : Fin (K.N + 1) => SchemesCurvesNs922.ex μ (matrix_linear_mem_lem_2644 o (m.matrix_linear_mem_lem_1776 (a.I (i.cast (congrArg (· + 1) a.hn)))))
  have artinGaloisDef_1498 := SchemesCurvesNs.P.core_arithmetic_eq_lem_18068 (m := m) a.I
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := SchemesCurvesNs922.ex μ (matrix_linear_mem_lem_2644 o artinGaloisDef_1498)
  have matrixMatrixDef_208 : ∀ i, Z i ∈ CoreArithmeticNs2062 μ := fun i => ⟨_, matrix_linear_mem_lem_2644 o (m.matrix_linear_mem_lem_1776 _), IsConvexMeasureExistsPred82 i⟩
  have matrix_linear_ne_zero_lem_760 : J ∈ CoreArithmeticNs2062 μ := ⟨_, matrix_linear_mem_lem_2644 o artinGaloisDef_1498, matrix_eq_zero_lem_168⟩
  have e : J = AlgClosureLoc2 t * ArtinGaloisNs2734 Z ^ T.k := matrix_eq_zero_lem_168.eq ((SchemesCurvesNs922.const t).mul ((SchemesCurvesNs922.deriv_dvd_lem IsConvexMeasureExistsPred82).pow _)) (ht a.I)
  have z0 : m.z (a.I 0) ≠ 0 := fun z => matrixDef_332 (by rw [z, zero_mul, map_zero])
  have IsSchemesCurvesNeZeroPred10 : ∀ b : Fin K.N, Z b.succ = c.t b * Z 0 := fun b => hc b ▸ (mvpoly_poly_exists_lem_126 abs_exists_lem_148 (m.matrix_linear_mem_lem_1776 (a.I (b.cast a.hn).succ)) (m.matrix_linear_mem_lem_1776 (a.I 0))
    (by rw [(a.ht b).1, div_mul_cancel₀ _ ((map_ne_zero_iff _ inj_eq_lem_352).2 z0)]) (IsConvexMeasureExistsPred82 b.succ) (IsConvexMeasureExistsPred82 0)).symm
  have matrix_linear_le_lem_562 := mul_mem (matrixMatrixDef_208 0) matrix_linear_ne_zero_lem_760
  have t1 : ∀ b, PolynomialRingsNs922 (CoreArithmeticNs2062 μ) (Z 0 * J) 1 (c.t b) := fun b => by
    rw [PolynomialRingsNs922, pow_one, mul_comm, ← mul_assoc, ← IsSchemesCurvesNeZeroPred10]; exact mul_mem (matrixMatrixDef_208 _) matrix_linear_ne_zero_lem_760
  have t2 := fun x b => (t1 b).deriv_sum_eq_of_coeff_lem (μ.ξ x) matrix_linear_le_lem_562 (core_arithmetic_mem_lem_944 finrankDef_12 x)
  have polynomial_rings_lt_lem_158 := (isUnit_det_of_left_inverse (matrix_mem_lem_108 c)).ne_zero
  have d1 : PolynomialRingsNs922 (CoreArithmeticNs2062 μ) (Z 0 * J) 1 (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)).det⁻¹ := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero T.kpos.ne'
    have w : ArtinGaloisNs2734 Z * (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)).det⁻¹ = Z 0 ^ (K.N + 1) := by
      rw [ArtinGaloisNs2734, det_card_eq_lem_6 (fun p => μ.ξ (K.Bᵀ p)) Z _ IsSchemesCurvesNeZeroPred10, mul_inv_cancel_right₀ polynomial_rings_lt_lem_158]
    rw [hk, pow_succ] at e
    rw [PolynomialRingsNs922, pow_one, e, ← mul_assoc (AlgClosureLoc2 t), ← mul_assoc (Z 0), mul_assoc _ (ArtinGaloisNs2734 Z), w]
    exact mul_mem (mul_mem (matrixMatrixDef_208 0) (mul_mem (core_arithmetic_mem_lem_436 t) (pow_mem (det_mem_lem_20 finrankDef_12 matrixMatrixDef_208) k))) (pow_mem (matrixMatrixDef_208 0) _)
  have val_iff_lem_160 : ∀ b p, PolynomialRingsNs922 (CoreArithmeticNs2062 μ) (Z 0 * J) (1 + K.N * (1 + 1)) (c.δ b (μ.v p)) := fun b p => by
    have := congrFun₂ (inv_eq_left_inv (matrix_mem_lem_108 c)) b p
    rw [Matrix.inv_def, Ring.inverse_eq_inv'] at this
    exact (this.subst (motive := PolynomialRingsNs922 (CoreArithmeticNs2062 μ) (Z 0 * J) (1 + K.N * (1 + 1)))
      (d1.mul (PolynomialRingsNs922.matrix_linear_eventually_lem_2 matrix_linear_le_lem_562 (A := of fun p j => μ.ξ (K.Bᵀ p) (c.t j)) (fun p j => t2 _ j) b p)) :)
  have core_arithmetic_iff_lem_702 : ∀ (w : List (Fin K.N)) b k, PolynomialRingsNs922 (CoreArithmeticNs2062 μ) (Z 0 * J) (2 + w.length * (2 * K.N + 2)) (c.row w b k) := fun w b k => by
    induction w with
    | nil => exact (t2 _ b).mono matrix_linear_le_lem_562 (by simp)
    | cons i w ih =>
      show PolynomialRingsNs922 _ _ _ (c.δ i (c.row w b k))
      rw [c.sp]
      exact PolynomialRingsNs922.core_arithmetic_prop_lem_8 fun p _ => ((val_iff_lem_160 i p).mul (ih.deriv_sum_eq_of_coeff_lem (μ.ξ _) matrix_linear_le_lem_562 (core_arithmetic_mem_lem_944 finrankDef_12 _))).mono matrix_linear_le_lem_562 (by rw [List.length_cons]; ring_nf; omega)
  exact ⟨_, matrix_linear_le_lem_562, SchemesCurvesNs922.matrix_linear_le_lem_816 (F := m.z (a.I 0)) (IsConvexMeasureExistsPred82 0) matrix_eq_zero_lem_168, fun w b k l => (core_arithmetic_iff_lem_702 w b k).mono matrix_linear_le_lem_562
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ l) 2).trans (by omega))⟩
omit hm abs_exists_lem_148

theorem matrix_linear_eq_of_deriv_inj_lem (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (ge : PureShimura.MatrixLinearNs2048.PolynomialRingsNs1888) (ta : MvpolyPolyContStruct4) (val_lt_lem_128 : IsSchemesCurvesExistsPred80) (matrix_linear_eq_lem_7212 : IsSumEqPred50) (F : ℕ → ℕ) (matrixLinearDef_1292 : PolynomialRingsNs712 F) : IsDetExistsPred12 F := by
  have polynomialRingsDef_124 : IsMatrixLinearEqPred334 fun {T D} o m R s E₀ _ μ ψ a c => ∃ (S : Subfield μ.M) (U : μ.M) (n : ℕ) (L : Subring T.F) (P : MatrixLinearNs1610 L s.N s.m)
      (𝓔 : Matrix (Fin s.N) (Fin D.n) μ.M), U ∈ CoreArithmeticNs2062 μ ∧ (n * R ≤ F R ∧ n + n ≤ F R) ∧ Real c P (ψ.comp L.subtype) 𝓔 ∧
      (∀ f, ψ.comp L.subtype f ∈ S) ∧ (∀ i j, (𝓔 * (matrix_linear_mem_lem_2370 D.L μ.M)⁻¹ * 𝓔ᵀ) i j ∈ S) ∧ (∀ i j, (matrix_linear_mem_lem_2370 D.L μ.M)⁻¹ i j ∈ CoreArithmeticNs2062 μ) ∧
      (∀ w b k, w.length ≤ 3 → PolynomialRingsNs922 (CoreArithmeticNs2062 μ) U n (c.row w b k)) ∧
      (∀ l (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) ν 𝒬, PolynomialRingsNs1658 s H ν 𝒬 → ∃ τ, CoreArithmeticNs1216 τ (ψ.comp L.subtype) 𝓔 𝒬 E₀) ∧
      ∀ z ∈ S, ∀ e ≤ F R, PolynomialRingsNs922 (CoreArithmeticNs2062 μ) U e z → ∃ f, ψ f = z ∧ ArtinGaloisNs2824 (F R) m a (fun _ => True) f := by
    intro T D o C m hm R s E₀ K μ ψ a c matrix_linear_le_lem_2338 matrixMatrixDef_114 abs_exists_lem_148 ⟨x, matrixDef_332⟩ hc polynomial_rings_eq_lem_3886
    obtain ⟨L, ε, h1, -⟩ := (core_arithmetic_eq_lem_16654 T).1 m.Γ x
    have hL : ∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z := fun f => ⟨fun h => ⟨_, (h1 _ _).2 ⟨h, rfl⟩⟩, fun ⟨_, v⟩ => ((h1 _ _).1 v).fst⟩
    obtain ⟨P, 𝓔, ok, -, re⟩ := ge T D o m K μ ψ _ a c x L abs_exists_lem_148 hc polynomial_rings_eq_lem_3886 matrixDef_332 hL s E₀ matrixMatrixDef_114
    obtain ⟨U, matrix_linear_le_lem_562, hU, convexMeasureDef_652⟩ := polynomial_rings_eq_lem_4394 hm abs_exists_lem_148 finrankDef_12 val_lt_lem_128 a c matrixDef_332 fun b => (hc b).1
    have IsMvpolyPolyCardExistsPred10 := core_arithmetic_lt_lem_330 matrix_linear_le_lem_2338.2.1.1.1 (a.hn.trans_le matrix_linear_le_lem_2338.2.1.1.2.2.2.1)
    have hφ : ∀ f, ψ.comp L.subtype f ∈ Subfield.closure (Set.range (ψ.comp L.subtype)) := fun f => Subfield.subset_closure ⟨f, rfl⟩
    refine ⟨_, U, _, L, P, 𝓔, matrix_linear_le_lem_562, ⟨IsMvpolyPolyCardExistsPred10.1.trans (matrixLinearDef_1292.le R), IsMvpolyPolyCardExistsPred10.2.trans (matrixLinearDef_1292.le R)⟩, re, hφ, fun i j => ?_, fun i j => ?_, convexMeasureDef_652,
      fun l H ν 𝒬 sh => ta D s l H ν 𝒬 E₀ sh matrixMatrixDef_114 T o m K μ ψ a c x L P 𝓔 abs_exists_lem_148 polynomial_rings_eq_lem_3886 matrixDef_332 hL ok re, fun z hz e le p => ?_⟩
    · rw [← inv_eq_left_inv (matrix_linear_eq_lem_7212 D K μ _ c _ L P _ 𝓔 re).1]
      exact inv_mem' _ (fun i j => hφ (P.c i * P.c j).trace) i j
    · obtain ⟨z, hz⟩ := inv_mem' (algebraMap ℂ μ.M).fieldRange (A := matrix_linear_mem_lem_2370 D.L μ.M) (fun i j => intCast_mem _ (D.L.c i * D.L.c j).trace) i j
      rw [← hz]; exact core_arithmetic_mem_lem_436 z
    obtain ⟨f, rfl⟩ : z ∈ ψ.fieldRange := Subfield.closure_le.2 (by rintro _ ⟨f, rfl⟩; exact ⟨f.1, rfl⟩) hz
    have d := matrix_linear_eq_lem_8798 (SchemesCurvesNs.P.core_arithmetic_eq_lem_18068 (m := m) a.I) (m.matrix_linear_mem_lem_1776 (a.I 0))
    rw [mul_comm (m.J _)] at d
    obtain ⟨Φ, f1, f2, linear_recurrence_eq_lem_228⟩ := matrix_linear_eventually_lem_124 hm abs_exists_lem_148 cn (u := (m.z (a.I 0) * m.J a.I) ^ e)
      (fun γ k => by rw [map_pow, map_mul, core_arithmetic_mem_lem_118 _ γ k, m.matrixLinearDef_602 _ γ k]) (tot_deg_le_of_mvpoly_poly_lem_204 d e) (hU.matrix_linear_ne_zero_lem_268 e)
      (fun g k π q => (Subfield.closure_le (t := RingHom.eqLocusField (π : μ.M →+* μ.M) (.id _))).2 (by
        rintro _ ⟨f, rfl⟩
        obtain ⟨_, v⟩ := (hL _).1 f.2
        exact matrix_linear_eq_lem_2766 abs_exists_lem_148 core_arithmetic_eq_lem_16654 k q v) hz) p
    exact ⟨f, rfl, e, le, Φ, f1, trivial, f2, by rw [← map_pow]; exact linear_recurrence_eq_lem_228⟩
  refine ⟨fun T D o C m hm R s E₀ K μ ψ a c matrix_linear_le_lem_2338 matrixMatrixDef_114 abs_exists_lem_148 matrixDef_332 hc polynomial_rings_eq_lem_3886 w b w' b' l l' => ?_,
    fun T D o C m hm R s E₀ K μ ψ a c matrix_linear_le_lem_2338 matrixMatrixDef_114 abs_exists_lem_148 matrixDef_332 hc polynomial_rings_eq_lem_3886 l H ν 𝒬 sh w b hw Q hQ e => ?_⟩ <;>
  obtain ⟨S, U, n, L, P, 𝓔, matrix_linear_le_lem_562, IsMvpolyPolyCardExistsPred10, re, hφ, hG, hκ, convexMeasureDef_652, hτ, fin⟩ := polynomialRingsDef_124 T D o C m hm R s E₀ K μ ψ a c matrix_linear_le_lem_2338 matrixMatrixDef_114 abs_exists_lem_148 matrixDef_332 hc polynomial_rings_eq_lem_3886
  · refine fin _ ?_ _ IsMvpolyPolyCardExistsPred10.2 (PolynomialRingsNs922.sum_eq_lem_32 (fun k => convexMeasureDef_652 w b k l) hκ fun k => convexMeasureDef_652 w' b' k l')
    have := (PolynomialRingsNs922.sum_eq_lem_32 (S := S.toSubring) (u := 1) (x := ψ.comp L.subtype ∘ P.mvpoly_poly_ideal_eq_zero_lem_10 w b) (y := ψ.comp L.subtype ∘ P.mvpoly_poly_ideal_eq_zero_lem_10 w' b')
      (fun i => .convexMeasureDef_16 (hφ (P.mvpoly_poly_ideal_eq_zero_lem_10 w b i))) hG fun i => .convexMeasureDef_16 (hφ (P.mvpoly_poly_ideal_eq_zero_lem_10 w' b' i))).core_arithmetic_eq_zero_lem_8
    rwa [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, dotProduct_mulVec _ 𝓔, matrix_linear_eq_lem_6964 re, matrix_linear_eq_lem_6964 re,
      Subfield.mem_toSubring] at this
  obtain ⟨τ, hτ⟩ := hτ l H ν 𝒬 sh.toPolynomialRingsNs1658
  have hR : (of fun i => c.row (w i) (b i)) = (of fun i => ψ.comp L.subtype ∘ P.mvpoly_poly_ideal_eq_zero_lem_10 (w i) (b i)) * 𝓔 :=
    Matrix.ext fun i => congrFun (matrix_linear_eq_lem_6964 re _ _).symm
  refine (fin _ ?_ _ (by simpa using IsMvpolyPolyCardExistsPred10.1) (PolynomialRingsNs922.artin_galois_le_lem_2234 matrix_linear_le_lem_562 (Int.castRingHom μ.M) (fun z => intCast_mem _ z)
    (PolynomialRingsNs922.complexAnalyticDef_6 (B := (of fun i => c.row (w i) (b i))ᵀ) (PolynomialRingsNs922.complexAnalyticDef_6 (A := E₀.map (algebraMap ℂ μ.M)) (fun i j => .convexMeasureDef_16 (core_arithmetic_mem_lem_436 (E₀ i j))) fun i j => .convexMeasureDef_16 (hκ i j))
      fun k i => convexMeasureDef_652 (w i) (b i) k ((hw i).trans (by norm_num))) Q (sh.sz.2.2.2.2 Q hQ).1 e)).imp fun _ h => h.symm
  have := (PolynomialRingsNs922.artin_galois_le_lem_2234 (S := S.toSubring) (one_mem _) (ψ.comp L.subtype) hφ (PolynomialRingsNs922.complexAnalyticDef_6 (B := (of fun i => ψ.comp L.subtype ∘ P.mvpoly_poly_ideal_eq_zero_lem_10 (w i) (b i))ᵀ)
    (fun i j => .convexMeasureDef_16 (hG i j)) fun k i => .convexMeasureDef_16 (hφ (P.mvpoly_poly_ideal_eq_zero_lem_10 (w i) (b i) k))) (τ Q) le_rfl e).core_arithmetic_eq_zero_lem_8
  show (artin_galois_le_lem_2234 _ _ Q).coeff e ∈ S
  rw [Matrix.mul_assoc (E₀.map _), matrix_linear_eq_lem_10842 (Int.castRingHom μ.M), ← hτ Q hQ, ← matrix_linear_eq_lem_10842, hR, transpose_mul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  exact this
end PureShimuraBounds.C.CoreArithmeticNs3550
