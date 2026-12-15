import Proofs.PolynomialRings.YPolynomialRings528
import Proofs.CoreArithmetic.CoreArithmeticNs3984MatrixEq252

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.Y
open Matrix K A MvPowerSeries IsLocalRing
open CoreArithmeticNs2402 (polynomial_rings_prop_lem_392 linear_recurrence_eq_lem_872 det_eq_of_matrix_lem_126 linear_recurrence_eq_lem_954 linear_recurrence_eq_lem_854 IsCoreArithmeticEqPred1214 matrix_linear_le_lem_816 det_eq_lem sum_iff_lem_76 linear_recurrence_eq_lem_474)
open CoreArithmeticNs3984 hiding polynomial_rings_eq_lem_7404
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem ComplexAnalyticNs64)
abbrev IsPrimePropPred36 {Q : ∀ {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime], ConvexMeasureNs1330 D C p → ℕ → Prop} (_ : IsPrimePrimeExistsPred Q) {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ}
  [Fact p.Prime] (e : ConvexMeasureNs1330 D C p) : Prop := Q e 0
abbrev MatrixLinearStruct158 {Q : ∀ (_ : ℕ) {n l : ℕ}, PolynomialRingsNs1684.ArtinGaloisNs1828 n l → (Fin l → ℤ) → MatrixLinearNs1452.ArtinGaloisFramesNs l → ℕ → Prop} (_ : MatrixLinearStruct116 Q) {p : ℕ} (e : Loc p) : Prop :=
  ∀ Λ, Q p e.H e.μ Λ 0
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p N N' m : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {P Q : ArtinGaloisNs1088 e} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs e.l} {h h' h₃ b : CoreArithmeticNs1920 e.s.N e.K}
  {r : PolynomialRingsNs1660 e.toLoc} {G G' Γ k k' : CoreArithmeticNs1920 e.s.N (MatrixLinearNs1250 m e.W)} {G₀ γ : CoreArithmeticNs1920 e.s.N e.W} {ε : MatrixLinearNs1250 m e.W →+* e.w.V} {φ : MatrixLinearNs1250 m e.W →+* MatrixLinearNs1250 m e.W}
theorem matrix_mem_lem_186 : Function.Injective (mvpolyPolyDef_574 e) := Matrix.map_injective Subtype.val_injective
theorem det_eq_lem_344 (u : h ∈ MatrixLinearNs1452.G e.H Λ ⊤) : IsUnit h.det := (isUnit_iff_isUnit_det _).1 (matrix_eq_lem_292 e.hH.1 u).2.1
theorem core_arithmetic_eq_lem_1120 (x : e.CoreArithmeticNs2776 h h') : e.CoreArithmeticNs2776 h' h := let ⟨k, a, b⟩ := x
  ⟨k⁻¹, (matrix_eq_lem_292 e.hH.1 a).1, by rw [b, mul_nonsing_inv_cancel_right _ _ (det_eq_lem_344 (matrix_linear_eq_lem_2878 a))]⟩
theorem core_arithmetic_eq_lem_1958 (x : e.CoreArithmeticNs2776 h h') (y : e.CoreArithmeticNs2776 h' h₃) : e.CoreArithmeticNs2776 h h₃ :=
  let ⟨k, a, b⟩ := x; let ⟨k', a', b'⟩ := y; ⟨k * k', mul_mem a a', by rw [b', b, Matrix.mul_assoc]⟩
theorem abs_eq_lem_1258 (x : e.CoreArithmeticNs2776 h h') : e.CoreArithmeticNs2776 (e.mvpolyPolyMvpolyDef_246 b N h) (e.mvpolyPolyMvpolyDef_246 b N h') := by
  induction N with
  | zero => exact x
  | succ N ih => exact let ⟨k, a, q⟩ := ih; ⟨_, abs_mem_lem_262 (.inr rfl) a, by rw [Loc.mvpolyPolyMvpolyDef_246, Loc.mvpolyPolyMvpolyDef_246, q, Matrix.map_mul, Matrix.mul_assoc]⟩
theorem core_arithmetic_mem_lem_1124 (x : e.artinGaloisDef_1172 Λ e.μ b h) : b ∈ MatrixLinearNs1452.G e.H Λ ⊤ := by
  obtain ⟨a, k, c, k', c', d⟩ := x
  have t : ∀ {k}, k ∈ MatrixLinearNs1452.G e.H Λ e.W.toSubring → k ∈ MatrixLinearNs1452.G e.H Λ ⊤ := fun c =>
    polynomialRingsDef_1002 two_ne_zero.isUnit (.id _) (fun _ _ => trivial) le_rfl c
  have s := abs_mem_lem_262 (.inl rfl) a
  have := mul_mem (mul_mem a (d ▸ mul_mem (mul_mem (t c) (MatrixLinearNs1452.matrix_linear_ne_zero_lem_222 (MatrixLinearNs1452.matrix_linear_ne_zero_lem_494 e.μ (u := e.ϖ) trivial trivial))) (t c'))) (matrix_eq_lem_292 e.hH.1 s).1
  rwa [Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ (det_eq_lem_344 s), mul_nonsing_inv_cancel_left _ _ (det_eq_lem_344 a)] at this
theorem matrix_abs_eq_lem_44 (u : b ∈ MatrixLinearNs1452.G e.H Λ ⊤) (w : e.CoreArithmeticNs2910 Λ b h G₀) : e.CoreArithmeticNs2910 Λ b (e.mvpolyPolyMvpolyDef_246 b N h) (G₀.map (e.artinGaloisDef_1360 ^ N : _ →+* _)) := by
  induction N with
  | zero => exact w
  | succ N ih =>
    have := polynomial_rings_eq_lem_3428 ih
    rw [pow_succ']
    exact ⟨mul_mem u this.1, this.2.1, by
      rw [Loc.mvpolyPolyMvpolyDef_246, Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_smul]; exact congrArg (b * ·) this.2.2⟩
theorem core_arithmetic_eq_lem_3812 (w : e.CoreArithmeticNs2910 Λ b h G₀) : e.CoreArithmeticNs2910 ⊤ b h G₀ := ⟨matrix_linear_eq_lem_2878 w.1, core_arithmetic_eq_lem_2152 w.2.1, w.2.2⟩
theorem core_arithmetic_eq_lem_17804 {G G' Γ} (o : IsCoreArithmeticExistsPred56 e.toLoc r Λ N b h h' G G' Γ) : IsCoreArithmeticExistsPred56 e.toLoc r ⊤ N b h h' G G' Γ :=
  let ⟨G₀, G₀', γ, w, w', q, s, ⟨g₀, α, α', β, β', a1, a2, a3⟩, n⟩ := o
  ⟨G₀, G₀', γ, core_arithmetic_eq_lem_3812 w, core_arithmetic_eq_lem_3812 w', q, ⟨⟨core_arithmetic_eq_lem_2152 s.wn.1, core_arithmetic_eq_lem_2152 s.wn.2⟩, core_arithmetic_eq_lem_18060 s.up, s.polynomialRingsDef_124⟩,
    ⟨g₀, α, α', β, β', a1, fun k m => ⟨polynomial_rings_eq_lem_7404 (a2 k m).1, (a2 k m).2⟩, a3⟩, n⟩
variable (ε) in
def IsIdealExistsPred36 : Prop := (∀ i, ε (X i) ∈ maximalIdeal e.w.V) ∧ ∃ s : e.K →+* ℂ, s.comp e.W.subtype = e.w.V.subtype.comp (ε.comp C)
variable (Λ N G) in
def CoreArithmeticNs1482 : Prop := ∀ ε, IsIdealExistsPred36 ε → ∃ g ∈ MatrixLinearNs1452.G e.H Λ (⊤ : Subring ℂ), IsNormLePred22 e (G.map ε) = (p : ℂ) ^ N • g
theorem CoreArithmeticNs1482.mul (a : CoreArithmeticNs1482 N Λ G) (b : CoreArithmeticNs1482 N' Λ G') : CoreArithmeticNs1482 (N + N') Λ (G * G') := fun ε c =>
  let ⟨_, u, v⟩ := a ε c; let ⟨_, u', v'⟩ := b ε c
  ⟨_, mul_mem u u', by rw [Matrix.map_mul, map_mul, v, v', smul_mul_smul_comm, pow_add]⟩
theorem CoreArithmeticNs1482.matrix_linear_exists_lem (w : IsCoreArithmeticEqPred306 p e.artinGaloisDef_1360 φ) (a : CoreArithmeticNs1482 N Λ G) : CoreArithmeticNs1482 N Λ (G.map φ) := fun ε ⟨c, s, t⟩ => a (ε.comp φ)
  ⟨fun i => by rw [RingHom.comp_apply, w.2.2.1, map_pow]; exact Ideal.pow_mem_of_mem _ (c i) _ (combinatorics_graph_prop_lem_2 (p := p)).pos,
    s.comp e.σ.toRingHom, RingHom.ext fun x => (RingHom.congr_fun t (e.artinGaloisDef_1360 x)).trans (congrArg (fun z => (ε z : ℂ)) (w.2.2.2 x).symm)⟩
theorem matrix_eq_lem_718 (u : h ∈ MatrixLinearNs1452.G e.H Λ ⊤) (q : mvpolyPolyDef_574 e γ = (p : e.K) ^ N • h) : CoreArithmeticNs1482 N Λ (γ.map (C : _ →+* MatrixLinearNs1250 m e.W)) := fun ε ⟨_, s, t⟩ =>
  ⟨_, polynomialRingsDef_1002 two_ne_zero.isUnit s (fun _ _ => trivial) le_rfl u, by
    rw [← map_natCast s, ← map_pow, ← matrix_eq_lem_392, ← q]; exact Matrix.ext fun i j => (RingHom.congr_fun t _).symm⟩
theorem CoreArithmeticNs1482.abelianHeightsDef_598 (w : IsCoreArithmeticEqPred306 p e.artinGaloisDef_1360 φ) (a : CoreArithmeticNs1482 1 Λ G) (b : CoreArithmeticNs1482 N Λ Γ) : CoreArithmeticNs1482 (2 * N) Λ (abelianHeightsDef_598 φ G Γ N) := by
  have u : ∀ n : ℕ, CoreArithmeticNs1482 N Λ (Γ.map (φ ^ n : _ →+* _)) ∧ CoreArithmeticNs1482 n Λ (IsAbsPropPred12 φ G n) := fun n => by
    induction n with
    | zero => exact ⟨b, fun ε _ => ⟨1, one_mem _, by rw [IsAbsPropPred12, prod_eq_lem_6, map_one, pow_zero, one_smul]⟩⟩
    | succ n ih => exact ⟨by rw [pow_succ']; exact (ih.1.matrix_linear_exists_lem w :), (ih.2.matrix_linear_exists_lem w).mul a⟩
  exact two_mul N ▸ (u N).1.mul (u N).2
variable (E : SchemesCurvesNs264 e) (mvpolyPolyIdealDef_138 : IsIdealPrimeExistsPred12)
include E
theorem ideal_mem_lem_64 : Lift p e.artinGaloisDef_1360 := (E.coeff_nat_deg_sum_iff_lem.2 p e.toLoc).2.2.2.1
theorem core_arithmetic_mem_of_ideal_lem_4 {Y : CoreArithmeticNs1920 e.s.N e.w.V} (a : IsArtinGaloisNeZeroPred6 e.H Λ Y) (c : MatrixLinearNs1452.IsIdealMemPred4 (maximalIdeal _) Y 1) : IsNormLePred22 e Y ∈ MatrixLinearNs1452.G e.H Λ ⊤ :=
  let ⟨_, mvpoly_poly_eq_zero_of_prime_val_lem, core_arithmetic_eq_lem_4108⟩ := E.G; (E.polynomial_rings_eq_lem_90 e.ι (mvpoly_poly_eq_zero_of_prime_val_lem.sum_ne_zero_of_abs_lem (map_natCast e.ι _ ▸ core_arithmetic_eq_lem_4108.map e.ι) a c)).2.2 _
theorem matrix_linear_le_lem_4 {G G' Γ h₁ h₂} (o : IsCoreArithmeticExistsPred56 e.toLoc r Λ N b h h' G G' Γ) (x : e.CoreArithmeticNs2776 h₁ h) (y : e.CoreArithmeticNs2776 h' h₂) : e.MatrixLinearNs466 N (h₁⁻¹ * h₂) := by
  obtain ⟨_, _, γ, w, -, q, s, -⟩ := o
  obtain ⟨γ', t⟩ := s.up.2.1
  obtain ⟨_, x, rfl⟩ := x
  obtain ⟨_, y, rfl⟩ := y
  obtain ⟨j, -, rfl⟩ := E.convexMeasureDef_860.1 x
  obtain ⟨j', -, rfl⟩ := E.convexMeasureDef_860.1 y
  have u : (p : e.K) ^ N • h' = h₁ * mvpolyPolyDef_574 e j * mvpolyPolyDef_574 e γ' := CoreArithmeticNs2402.matrix_eq_lem_2352 (cardDef_58.pow N) (by
    rw [← Matrix.smul_mul, ← q, Matrix.mul_assoc, smul_smul, ← pow_add, ← two_mul]
    exact (by rw [t, matrix_eq_lem_392, prod_eq_lem_6, map_pow, map_natCast, Matrix.mul_smul, Matrix.mul_one] : _ = h' * (γ * γ').map e.W.subtype).trans
      (congrArg (h' * ·) Matrix.map_mul))
  have v : (p : e.K) ^ N • (h₁⁻¹ * (h' * mvpolyPolyDef_574 e j')) = mvpolyPolyDef_574 e (j * γ' * j') := by
    rw [← Matrix.mul_smul, ← Matrix.smul_mul, u, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _
      (isUnit_of_mul_isUnit_left (det_mul h₁ _ ▸ det_eq_lem_344 w.1)), map_mul, map_mul, Matrix.mul_assoc]
  exact fun a b => (congrArg (· a b ∈ e.W) v).mpr ((j * γ' * j') a b).2
theorem core_arithmetic_eq_lem_13250 (Δ : ArtinGaloisNs88 Λ P) : IsCoreArithmeticEqPred306 p e.artinGaloisDef_1360 Δ.a.φ := ⟨E.convexMeasureDef_8, ideal_mem_lem_64 E, fun i => (Δ.ok.2.1 i).2, Δ.ok.2.2⟩
theorem core_arithmetic_eq_lem_16642 {matrixDef_160 : IsCoreArithmeticEqZeroPred38} (nb : MatrixLinearStruct158 matrixDef_160 e.toLoc) (Δ : ArtinGaloisNs88 Λ P) (φ i) : IsSumEqPred30 e.H Δ.a (e.complex_analytic_eq_lem_4 Δ.c φ) (Δ.a.d i) (.id _) Δ.F Δ.k⁻¹ := by
  obtain ⟨f1, -, φ, G, f, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ := Δ.iso
  obtain ⟨-, _, -, u⟩ := Δ.combinatoricsGraphDef_256
  have o := Δ.ok.1
  exact nb Λ _ _ _ o _ _ _ _ ⊤ _ e.artinGaloisDef_1360 Δ.a.φ (.id _) Δ.F Δ.a.G G _ (witt_subspace_eq_lem_834 e u.1 f) (core_arithmetic_eq_lem_13250 E Δ)
    ⟨1, (E.K Λ).mvpoly_poly_eq_lem o (ideal_eq_of_prime_lem_26 combinatorics_graph_prop_lem_2 E.core_arithmetic_eq_lem_106 o.pad.1) Δ.a.φ, (one_mul _).symm⟩ linear_recurrence_eq_lem_228 (matrix_eq_lem_2564 linear_recurrence_eq_lem_836 ((isUnit_iff_isUnit_det _).1 f1.1)) _
    (artin_galois_eq_zero_lem_220 (ideal_mem_lem_64 E) (E.coeff_nat_deg_sum_iff_lem.2 p e.toLoc).2.2.2.2.1.2 o.pad.1 _ C)
theorem core_arithmetic_le_of_ideal_lem {t : e.w.V} (l : e.v.ν t < 1) (d : t ∣ p) (c : TensorLiouvilleNs16 (Ideal.span {t}) (e.ι.comp constantCoeff) ε) :
    (∀ x, ε (C x) = e.ι x) ∧ ∀ i, e.v.ν (ε (X i)).1 ≤ e.v.ν t :=
  ⟨RingHom.congr_fun (integral_eq_of_cont_lem_12 (x := e.ι) (x' := ε.comp C) combinatorics_graph_prop_lem_2 (ideal_mem_lem_64 E) (E.coeff_nat_deg_sum_iff_lem.2 p e.toLoc).2.2.2.2.1.2 (fun z h => witt_subspace_eq_zero_lem_8 (tendsto_eq_lem_400 E.v l d) fun k =>
    Ideal.span_singleton_pow t k ▸ Ideal.mem_span_singleton.2 (h k)) d fun f => c (C f)),
    fun i => polynomial_rings_iff_of_mvpoly_poly_lem_2.1 (by simpa using Ideal.mem_span_singleton.1 (c (X i)))⟩
include mvpolyPolyIdealDef_138
theorem artin_galois_eq_lem_2994 (a : IsArtinGaloisNeZeroPred6 e.H Λ k) (u : mvpolyPolyDef_574 e (k.map constantCoeff) ∈ MatrixLinearNs1452.G e.H Λ ⊤) : CoreArithmeticNs1482 0 Λ k := fun ε c => by
  obtain ⟨g, g1, g2⟩ := matrix_eq_lem_718 (m := m) (N := 0) u (by rw [pow_zero, one_smul]) ε c
  have a' := polynomial_rings_prop_lem_392 (polynomial_rings_prop_lem_392 (polynomial_rings_prop_lem_392 a constantCoeff) C) ε
  have n := sum_ne_zero_of_abs_lem mvpolyPolyIdealDef_138 combinatorics_graph_prop_lem_2 E.convexMeasureDef_8 (ideal_mem_lem_64 E) (u := (ε.comp C).comp constantCoeff) (v := ε) rfl (fun i => by simp) c.1
  refine ⟨_, mul_mem (core_arithmetic_mem_of_ideal_lem_4 E (linear_recurrence_eq_lem_954 (polynomial_rings_prop_lem_392 a ε) (linear_recurrence_eq_lem_872 a')) fun i j => ?_) g1, ?_⟩
  · rw [← coreArithmeticDef_72 a', ← Matrix.sub_mul, mul_apply]
    exact sum_mem fun l _ => Ideal.mul_mem_right _ _ (n (k i l))
  · rw [← Matrix.mul_smul, ← g2, ← map_mul, nonsing_inv_mul_cancel_right _ _ (det_eq_of_matrix_lem_126 a')]
theorem core_arithmetic_eq_lem_11038 (u : b ∈ MatrixLinearNs1452.G e.H Λ ⊤) (a : coreArithmeticDef_382 p e.H e.μ Λ G) (w : e.CoreArithmeticNs2910 Λ b h (G.map constantCoeff)) : CoreArithmeticNs1482 1 Λ G := by
  have s := mul_mem u (abs_mem_lem_262 (.inl rfl) w.1)
  have := matrix_eq_lem_718 (m := m) (N := 1) (mul_mem (matrix_eq_lem_292 e.hH.1 s).1 w.1) (by
    rw [pow_one, ← Matrix.mul_smul, ← w.2.2, nonsing_inv_mul_cancel_left _ _ (det_eq_lem_344 s)]; rfl : mvpolyPolyDef_574 e (G.map constantCoeff) = _)
  obtain ⟨g, a, rfl⟩ := a
  have a' := polynomial_rings_prop_lem_392 (polynomial_rings_prop_lem_392 a constantCoeff) (C : _ →+* MatrixLinearNs1250 m e.W)
  have := this.mul (artin_galois_eq_lem_2994 E mvpolyPolyIdealDef_138 (linear_recurrence_eq_lem_954 (linear_recurrence_eq_lem_872 a') a) (by
    rw [Matrix.map_mul, sum_iff_lem_76 (det_eq_of_matrix_lem_126 a')]
    exact (congrArg (mvpolyPolyDef_574 e) (polynomial_rings_exists_lem_10 (polynomial_rings_prop_lem_392 a constantCoeff))).symm ▸ (map_one (mvpolyPolyDef_574 e)).symm ▸ one_mem _))
  rwa [Matrix.map_mul, Matrix.map_mul, linear_recurrence_eq_lem_474, linear_recurrence_eq_lem_474, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ (det_eq_of_matrix_lem_126 a')] at this
theorem combinatoricsGraphDef_256 (IsMatrixSumEqPred2 : ∀ P Q : ArtinGaloisNs1088 e, ArtinGaloisNs2082 P Q → ArtinGaloisNs2082 Q P) (Δ : ArtinGaloisNs88 Λ P) (m : MatrixLinearNs2044 P h b) : Δ.k.map constantCoeff ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ ∧
    e.CoreArithmeticNs2776 h Δ.h ∧ e.CoreArithmeticNs2910 Λ b Δ.h (Δ.a.G.map constantCoeff) := by
  obtain ⟨f1, -, φ, G, f, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ := Δ.iso
  obtain ⟨i, P₀, n, u⟩ := Δ.combinatoricsGraphDef_256
  have q := mvpoly_poly_eq_lem_10 mvpolyPolyIdealDef_138 combinatorics_graph_prop_lem_2 (core_arithmetic_eq_lem_13250 E Δ)
  have a := polynomial_rings_prop_lem_392 (⟨f1, fun _ _ _ => trivial⟩ : IsArtinGaloisNeZeroPred6 e.H ⊤ Δ.k) constantCoeff
  obtain ⟨c, G₁, x, m⟩ := E.submodule_eq_lem_196 m
  obtain ⟨_, _, v, IsCombinatoricsGraphLePred60⟩ := schemes_curves_exists_lem_206 E.core_arithmetic_eq_lem_106 u (IsMatrixSumEqPred2 _ _ n).1 m.2.1
  obtain ⟨x', j, G', rfl, mvpolyPolyDef_950, m'⟩ := E.core_arithmetic_exists_lem_994 m matrix_mem_lem_256 ((congrArg (ArtinGaloisNs1958 · Δ.c _ _) (schemes_curves_mem_lem_272 P)).mpr v)
  rw [schemes_curves_mem_lem_272] at m'
  obtain ⟨Y, y, -⟩ := ((E.K ⊤).ty _ _ _ (IsAnalyticLtPred u.1) _ _ _ _ _ E.matrix_eq_lem_36 (E.computable_eq_lem_4 IsCombinatoricsGraphLePred60)).1
  have z : Δ.h * mvpolyPolyDef_574 e (Δ.k.map constantCoeff) = h * mvpolyPolyDef_574 e j * mvpolyPolyDef_574 e Y :=
    matrix_linear_eq_of_matrix_lem_498 ((map_mul _ _ _).trans ((E.artin_galois_eq_lem_4584 (IsMatrixSumEqPred2 _ _ n) u m'.2.1 (E.t y)).trans (map_mul (coreArithmeticDef_926 e) _ _).symm))
  have core_arithmetic_le_lem_1694 := E.sum_ne_zero_of_abs_lem u.1 y
  have linear_recurrence_eq_lem_486 := E.finrank_exists_of_card_abs_lem a ((E.polynomial_rings_eq_lem_90 e.W.subtype (by
    rw [← nonsing_inv_mul_cancel_left _ (mvpolyPolyDef_574 e _) (det_eq_lem_344 i), z]
    exact mul_mem (matrix_linear_eq_lem_2878 (matrix_eq_lem_292 e.hH.1 i).1) (mul_mem m'.1 ((E.polynomial_rings_eq_lem_90 (.id _) core_arithmetic_le_lem_1694).2.2 _)))).2.2 _)
  have z' : h * mvpolyPolyDef_574 e j * mvpolyPolyDef_574 e Y * mvpolyPolyDef_574 e (Δ.k.map constantCoeff)⁻¹ = Δ.h := by
    rw [← z, Matrix.mul_assoc, ← map_mul, coreArithmeticDef_72 a, map_one, Matrix.mul_one]
  refine ⟨linear_recurrence_eq_lem_486, ⟨_, E.convexMeasureDef_860.2 ⟨_, mul_mem (mul_mem mvpolyPolyDef_950 core_arithmetic_le_lem_1694) (E.polynomial_rings_eq_lem_90 (.id _) linear_recurrence_eq_lem_486).2.1, rfl⟩, by
    rw [← z', map_mul, map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]⟩, i, prime_eventually_lem_4 Δ.ok.1.wn _, ?_⟩
  have := polynomial_rings_prop_of_matrix_det_lem_6 (polynomial_rings_prop_of_matrix_det_lem_6 m'.2.2.2 (((E.fb 3 _ u.1 _).2 _ ((E.propIndicator u.1 f).1 (core_arithmetic_eq_lem_13326 linear_recurrence_eq_lem_228 _ q))).2 _ _ _ m'.2.2.1 y)) (matrix_eq_lem_2564 (wittSubspaceDef_846 linear_recurrence_eq_lem_836 _ q) (det_eq_of_matrix_lem_126 a))
  rwa [z'] at this
theorem wittPrimeDef_28 : IsReduced (e.W ⧸ Ideal.span {(p : e.W)}) :=
  have : (Ideal.span {(p : e.W)}).IsPrime := E.IsMatrixLinearLePred76 ▸ (maximalIdeal.isMaximal e.W).isPrime
  inferInstance
theorem ideal_exists_lem_22 {matrix_linear_eq_lem_308 : IsIdealExistsPred44} (core_arithmetic_eq_lem_9548 : MatrixLinearStruct158 matrix_linear_eq_lem_308 e.toLoc) (Δ : ArtinGaloisNs88 Λ P) (abelianHeightsDef_260 : e.CoreArithmeticNs2910 Λ b Δ.h (Δ.a.G.map constantCoeff)) (sl : e.CoreArithmeticNs2776 h₃ Δ.h)
    {G : CoreArithmeticNs1920 e.s.N (MatrixLinearNs1250 1 e.W)} (wn : coreArithmeticDef_382 p e.H e.μ Λ G) (w : e.CoreArithmeticNs2910 Λ b h₃ (G.map constantCoeff)) :
    ∃ ξ κ Y, ConvexMeasureNs1988 p e.H e.μ Λ Δ.a r.φ₁ G ξ κ ∧ SchemesCurvesNs588 e.H Δ.a (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ) Y ∧ CoreArithmeticNs1482 0 Λ κ ∧
      κ.map constantCoeff * Y ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ ∧ Δ.h = h₃ * mvpolyPolyDef_574 e (κ.map constantCoeff * Y) := by
  obtain ⟨_, s2, witt_subspace_eq_lem_2272⟩ := sl
  obtain ⟨j, mvpolyPolyDef_950, rfl⟩ := E.convexMeasureDef_860.1 s2
  have o := Δ.ok.1
  have core_arithmetic_eq_lem_9840 : mvpolyPolyDef_574 e j ∈ MatrixLinearNs1452.G e.H Λ ⊤ := by
    rw [← nonsing_inv_mul_cancel_left _ (mvpolyPolyDef_574 e j) (det_eq_lem_344 w.1), ← witt_subspace_eq_lem_2272]; exact mul_mem (matrix_eq_lem_292 e.hH.1 w.1).1 abelianHeightsDef_260.1
  have cm : ConvexMeasureCellNs6 e.artinGaloisDef_1360 (Δ.a.G.map constantCoeff) (G.map constantCoeff) j := matrix_mem_lem_186 ((E.matrix_linear_eq_of_ideal_lem (matrix_linear_eq_lem_2878 w.1) w.2.2).1.mul_left_cancel (by
    have := abelianHeightsDef_260.2.2
    rw [witt_subspace_eq_lem_2272, Matrix.map_mul, ← Matrix.smul_mul, ← w.2.2] at this
    simp only [map_mul, Matrix.mul_assoc] at this ⊢
    exact this.symm))
  have fb : CoreArithmeticNs2796 p e.H Δ.a e.artinGaloisDef_1360 constantCoeff (Δ.a.G.map constantCoeff) :=
    ⟨1, by rw [mvpoly_poly_eq_lem_10 mvpolyPolyIdealDef_138 combinatorics_graph_prop_lem_2 (core_arithmetic_eq_lem_13250 E Δ)]; exact (E.K Λ).mvpoly_poly_eq_lem o E.matrix_eq_lem_36 _, (one_mul _).symm⟩
  obtain ⟨z, ⟨a1, a2, a3, Y, y, rfl⟩, -⟩ := core_arithmetic_eq_lem_9548 Λ _ _ _ o _ _ _ r.φ₁ constantCoeff _ G j r.tensorPower.1 (wittPrimeDef_28 E mvpolyPolyIdealDef_138) fb wn
    ⟨(E.polynomial_rings_eq_lem_90 (.id _) mvpolyPolyDef_950).1.1, fun a b c => core_arithmetic_eq_lem_23054 core_arithmetic_eq_lem_9840 a b fun d => c (Subtype.ext d)⟩ cm
  obtain ⟨y2, h_val_hyp_172, -⟩ := ((E.K Λ).ty _ _ _ o _ _ _ _ _ E.matrix_eq_lem_36 y.1).2 Y y
  obtain ⟨_, mvpoly_poly_eq_zero_of_prime_val_lem, core_arithmetic_eq_lem_4108⟩ := E.G
  refine ⟨z.1, z.2, Y, ⟨a1, a2, a3⟩, y, artin_galois_eq_lem_2994 E mvpolyPolyIdealDef_138 a1 ?_, mvpolyPolyDef_950, witt_subspace_eq_lem_2272⟩
  rw [← mul_nonsing_inv_cancel_right _ (Matrix.map _ _) (det_eq_of_matrix_lem_126 y2), map_mul]
  exact mul_mem core_arithmetic_eq_lem_9840 ((E.polynomial_rings_eq_lem_90 (.id _) (mvpoly_poly_eq_zero_of_prime_val_lem.aut core_arithmetic_eq_lem_4108 (mvpoly_poly_eq_zero_of_prime_val_lem.sum_ne_zero_of_abs_lem core_arithmetic_eq_lem_4108 y2 (E.IsMatrixLinearLePred76 ▸ h_val_hyp_172))).2).2.2 _)
theorem ideal_exists_lem_82 {matrixDef_160 : IsCoreArithmeticEqZeroPred38} (nb : MatrixLinearStruct158 matrixDef_160 e.toLoc) {matrix_linear_eq_lem_308 : IsIdealExistsPred44} (core_arithmetic_eq_lem_9548 : MatrixLinearStruct158 matrix_linear_eq_lem_308 e.toLoc) (IsMatrixSumEqPred2 : ∀ P Q : ArtinGaloisNs1088 e, ArtinGaloisNs2082 P Q → ArtinGaloisNs2082 Q P) (Δ : ArtinGaloisNs88 Λ P)
    (m : MatrixLinearNs2044 P h b) (sl : e.CoreArithmeticNs2776 h h₃) {G : CoreArithmeticNs1920 e.s.N (MatrixLinearNs1250 1 e.W)} (wn : coreArithmeticDef_382 p e.H e.μ Λ G) (w : e.CoreArithmeticNs2910 Λ b h₃ (G.map constantCoeff)) :
    ∃ (ξ : MatrixLinearNs1250 Δ.m e.W →+* MatrixLinearNs1250 1 e.W) (κ : CoreArithmeticNs1920 e.s.N (MatrixLinearNs1250 1 e.W)) (P' : ArtinGaloisNs1088 e), IsArtinGaloisNeZeroPred6 e.H Λ κ ∧ CoreArithmeticNs3732 e.H e.μ κ ∧ CoreArithmeticNs1482 0 Λ κ ∧
      TensorLiouvilleNs16 (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ) ∧ ArtinGaloisNs2082 P P' ∧ P'.a ∈ matrix_linear_exists_lem_1216 D p 3 ∧ MatrixLinearNs718 P' h₃ b ∧
      IsIdealPrimeValExistsPred2 Δ.c r P' h₃ G (ξ.comp Δ.F) (κ * Δ.k.map ξ) := by
  obtain ⟨linear_recurrence_eq_lem_486, s1, abelianHeightsDef_260⟩ := combinatoricsGraphDef_256 E mvpolyPolyIdealDef_138 IsMatrixSumEqPred2 Δ m
  obtain ⟨ξ, κ, Y, fa, y, h_step_hyp_34286, mvpolyPolyDef_950, witt_subspace_eq_lem_2272⟩ := ideal_exists_lem_22 (r := r) E mvpolyPolyIdealDef_138 core_arithmetic_eq_lem_9548 Δ abelianHeightsDef_260 (core_arithmetic_eq_lem_1958 (core_arithmetic_eq_lem_1120 sl) s1) wn w
  obtain ⟨f1, f2, φ, F, f, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ := Δ.iso
  obtain ⟨-, P₀, n, u⟩ := Δ.combinatoricsGraphDef_256
  have o := Δ.ok.1
  have K := E.K Λ
  have abelian_heights_le_lem_112 : IsArtinGaloisNeZeroPred6 e.H ⊤ Δ.k := ⟨f1, fun _ _ _ => trivial⟩
  have z := mvpolyPolyIdealDef_138 p 1 _ _ combinatorics_graph_prop_lem_2 E.convexMeasureDef_8 (ideal_mem_lem_64 E)
  have q := mvpoly_poly_eq_lem_10 mvpolyPolyIdealDef_138 combinatorics_graph_prop_lem_2 r.tensorPower.1
  have lin_indep_exists_lem := core_arithmetic_prop_lem_1152 K o (E.K ⊤) (witt_subspace_eq_lem_834 e u.1 f) abelian_heights_le_lem_112 (core_arithmetic_eq_lem_16642 E nb Δ φ) f2 linear_recurrence_eq_lem_228 linear_recurrence_eq_lem_836 le_top z.2.2.1 (z.2.1 _ r.tensorPower.1) fa
  obtain ⟨Y', hY, ty⟩ : ∃ Y', (Δ.k.map (constantCoeff.comp ξ))⁻¹ * Y * Δ.k.map constantCoeff = Y' ∧ SchemesCurvesNs588 e.H (complex_analytic_eq_lem_4 Δ.c)
      (Ideal.span {(p : e.W)}) (constantCoeff.comp Δ.F) (constantCoeff.comp (ξ.comp Δ.F)) Y' :=
    ⟨_, rfl, witt_subspace_eq_lem_2896 (pull K o (E.K ⊤) (witt_subspace_eq_lem_834 e u.1 f) abelian_heights_le_lem_112 (core_arithmetic_eq_lem_16642 E nb Δ φ) E.matrix_eq_lem_36 y.1 y) (complex_analytic_eq_lem_4 Δ.c).φ (complex_analytic_eq_lem_4 Δ.c).G⟩
  have core_arithmetic_le_lem_1694 := E.sum_ne_zero_of_abs_lem u.1 ty
  have t := E.t ty
  have e1 : (κ * Δ.k.map ξ).map constantCoeff * Y' = κ.map constantCoeff * Y * Δ.k.map constantCoeff := by
    rw [← hY, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc _ Y, Matrix.mul_assoc _ Y]
    exact congrArg _ (mul_nonsing_inv_cancel_left (Δ.k.map (constantCoeff.comp ξ)) _ (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 abelian_heights_le_lem_112 _)))
  obtain ⟨P', r', v⟩ := schemes_curves_exists_lem_166 E.core_arithmetic_eq_lem_106 u (schemes_curves_iff_lem_26.1 t.core_arithmetic_le_lem_36) (coreArithmeticDef_926 e (h₃ * mvpolyPolyDef_574 e ((κ * Δ.k.map ξ).map constantCoeff)))
  have n' : ArtinGaloisNs2082 P P' := E.trans n (core_arithmetic_eq_lem_1368 r' (by
    rw [show IsNormLePred22 e (Y'.map e.ι) = coreArithmeticDef_926 e (mvpolyPolyDef_574 e Y') from rfl, ← map_mul (coreArithmeticDef_926 e), Matrix.mul_assoc, ← map_mul (mvpolyPolyDef_574 e), e1, map_mul (mvpolyPolyDef_574 e) (_ * _),
      ← Matrix.mul_assoc, ← witt_subspace_eq_lem_2272, map_mul (coreArithmeticDef_926 e)]
    exact u) v t)
  obtain ⟨y', a', E', s, matrixLinearDef_800, on⟩ := schemes_curves_exists_lem_172 v
  have linear_recurrence_eq_lem_500 : (κ * Δ.k.map ξ).map constantCoeff ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ := by
    rw [← mul_nonsing_inv_cancel_right _ (Matrix.map _ _) (det_eq_of_matrix_lem_126 (E.polynomial_rings_eq_lem_90 (.id _) core_arithmetic_le_lem_1694).1), e1]
    exact mul_mem (mul_mem mvpolyPolyDef_950 linear_recurrence_eq_lem_486) (E.polynomial_rings_eq_lem_90 (.id _) core_arithmetic_le_lem_1694).2.1
  refine ⟨ξ, κ, _, fa.1, fa.2.1, h_step_hyp_34286, y.1, core_arithmetic_eq_lem_818 n' s, matrixLinearDef_800, ?_, ⟨φ, f, lin_indep_exists_lem⟩, E', on, rfl⟩
  obtain ⟨-, polynomial_rings_eq_lem_4406, F', polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := lin_indep_exists_lem
  exact ⟨_, E.convexMeasureDef_860.2 ⟨_, linear_recurrence_eq_lem_500, rfl⟩, IsCoreArithmeticEqPred1214 (IsCoreArithmeticEqPred1214 polynomial_rings_eq_lem_4406 _) _, mul_mem (matrix_linear_eq_lem_2878 w.1) ((E.polynomial_rings_eq_lem_90 (.id _) linear_recurrence_eq_lem_500).2.2 _), Δ.c, _, matrix_linear_iff_lem_538 v s, φ, _, f,
    core_arithmetic_eq_lem_13326 polynomial_rings_eq_lem_3516 _ q, polynomial_rings_prop_of_matrix_det_lem_6 w.2.2 (wittSubspaceDef_846 polynomial_rings_exists_lem_690 _ q)⟩

end PureShimura.CoreArithmeticNs1734.Y
