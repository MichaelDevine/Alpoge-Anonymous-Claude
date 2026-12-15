import Proofs.SchemesCurves.ArtinGaloisNs780PolynomialRingsEq

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

theorem schemes_curves_lt_lem_156 (q : ℝ) (n m : ℕ) (h : q * n = m) : convex_measure_le_lem_54 q ^ n = (1 / 2) ^ m := by
  rw [convex_measure_le_lem_54, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, h, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, one_div, inv_pow]
theorem polynomial_rings_lt_lem_236 (q : ℝ) : 0 < convex_measure_le_lem_54 q := Real.rpow_pos_of_pos two_pos _

section
variable {t : F} [CoreArithmeticTypeclass2 K t]
local notation "A" => coreArithmeticDef_1030 K t
local notation "T" => coeff_abs_eq_zero_lem K t
def PolynomialRingsNs6.ConvexMeasureNs74 (R : PolynomialRingsNs6 K t) (L : List (ℕ × A)) : Prop :=
  R.CoreArithmeticNs3170 1 (fun _ => 1) ∧ R.CoreArithmeticNs3170 1 R.T ∧ L.Forall fun q => R.CoreArithmeticNs3170 q.1 fun x => R.ρ x q.2
def matrixLinearDef_936 (x z : A) : A := (x ^ 4 + 1 - T ^ 4 - z ^ 4) * (z ^ 4 - 1) + (x ^ 4 - T ^ 4) * T ^ 4 - (z ^ 4 - 1)
variable (K t) in
structure CoreArithmeticNs104 where
  (x z x' t' z' p : A)
  hp : p = z * x' - x * z'
  convexMeasureDef_464 : SchemesCurvesNs400 1 x
  submoduleZmodDef_2 : SchemesCurvesNs400 1 z
  val_fld_28 : SchemesCurvesNs400 2 x'
  gt' : SchemesCurvesNs400 2 t'
  val_fld_1648 : SchemesCurvesNs400 2 z'
  gp : SchemesCurvesNs400 2 p
  val_fld_5336 : SchemesCurvesNs400 2 (T * x' - x * t')
  val_fld_3040 : SchemesCurvesNs400 2 (z * t' - T * z')
  eq : x ^ 8 + 1 = T ^ 8 + z ^ 8
  tot_deg_eq_of_mvpoly_poly_lem_16 : x ^ 7 * x' = T ^ 7 * t' + z ^ 7 * z'
  speed : polynomial_rings_eq_lem_2 (p - x * z) < 1
  h2 : ‖(2 : K)‖ = 1 / 2
  spec : Spec K t
  red : ∀ L : List (ℕ × A), (L.Forall fun q => SchemesCurvesNs400 q.1 q.2) → ∃ R : PolynomialRingsNs6 K t, R.ConvexMeasureNs74 L
  coreArithmeticDef_804 : ∀ (L : List (ℕ × A)) (μ π s y₀ y₁ : A), (L.Forall fun q => SchemesCurvesNs400 q.1 q.2) → ArtinGaloisNs2926 π → polynomial_rings_eq_lem_2 (2 : A) ≤ polynomial_rings_eq_lem_2 (μ ^ 4) →
    polynomial_rings_eq_lem_2 (z - 1) ≤ polynomial_rings_eq_lem_2 μ → polynomial_rings_eq_lem_2 (x - T) ≤ polynomial_rings_eq_lem_2 μ → polynomial_rings_eq_lem_2 (2 * μ ^ 2) < polynomial_rings_eq_lem_2 π → SchemesCurvesNs400 3 y₀ → SchemesCurvesNs400 3 y₁ →
    polynomial_rings_eq_lem_2 (matrixLinearDef_936 x z * p - π * s - T ^ 7 * y₀ - y₁) < polynomial_rings_eq_lem_2 π → ∃ R : PolynomialRingsNs6 K t, R.ConvexMeasureNs74 L ∧ ∃ y y', R.CoreArithmeticNs3170 3 y ∧ R.CoreArithmeticNs3170 3 y' ∧
      ∀ v, R.ρ v s = R.T v ^ 7 * y v + y' v

variable {D : Derivation K F F}
def absDef_538 (L : List (ℕ × A)) : Set (ℕ × F) := {(1, 1), (1, t)} ∪ (fun q : ℕ × A => (q.1, (q.2 : F))) '' {q | q ∈ L}
theorem schemes_curves_exists_lem_308 (L : List (ℕ × A)) : (absDef_538 L).Finite := (Set.toFinite _).union ((List.finite_toSet L).image _)
theorem Frame.convex_measure_prop_lem_1812 {Φ : Frame D t} {L : List (ℕ × A)} (h : Φ.MatrixLinearNs364 (absDef_538 L)) (hL : L.Forall fun q => SchemesCurvesNs400 q.1 q.2) :
    ∃ o, (Φ.zmodZmodDef o).ConvexMeasureNs74 L := by
  have o : Φ.CoreArithmeticNs3170 1 fun _ => 1 := h (1, 1) (Or.inl (Or.inl rfl)) (CoreArithmeticNs912.mono CoreArithmeticNs912.mvpoly_poly_eq_lem zero_le_one) (core_arithmetic_lt_lem_306 abs_exists_lem_386.le)
  refine ⟨o, (Frame.CoreArithmeticNs3170.zmodZmodDef o o).congr fun x => matrix_linear_mem_lem_1402.symm,
    Frame.CoreArithmeticNs3170.zmodZmodDef o (h (1, t) (Or.inl (Or.inr rfl)) CoreArithmeticNs912.coeff_abs_eq_zero_lem (core_arithmetic_lt_lem_306 core_arithmetic_le_lem_5212)), ?_⟩
  rw [List.forall_iff_forall_mem] at hL ⊢
  exact fun q hq => Frame.CoreArithmeticNs3170.zmodZmodDef o (h _ (Or.inr ⟨q, hq, rfl⟩) (hL q hq) (core_arithmetic_lt_lem_306 q.2.2))

namespace CoreArithmeticNs104
variable (C : CoreArithmeticNs104 K t)
include C
theorem polynomial_rings_not_lem_24 : polynomial_rings_eq_lem_2 (2 : A) = 1 / 2 := norm_eq_lem_256.trans C.h2
theorem schemes_curves_ne_zero_lem_44 : (2 : A) ≠ 0 := artin_galois_ne_zero_lem_640 (by rw [C.polynomial_rings_not_lem_24]; norm_num)
theorem artinGaloisDef_44 : (C.z ^ 8 - 1) * C.p = T ^ 7 * -(C.z * (T * C.x' - C.x * C.t')) + C.x * C.z' := by
  rw [C.hp]; linear_combination -C.z * C.x' * C.eq + C.z * C.x * C.tot_deg_eq_of_mvpoly_poly_lem_16
theorem matrixDef_798 {y y' : A} (hy : SchemesCurvesNs400 3 y) (hy' : SchemesCurvesNs400 3 y') : max (polynomial_rings_eq_lem_2 y) (polynomial_rings_eq_lem_2 y') ≤ polynomial_rings_eq_lem_2 (T ^ 7 * y + y') := by
  refine le_of_not_gt fun h => ?_
  obtain ⟨c, hc, e⟩ := abs_le_lem_806 y y'
  have c0 : c ≠ 0 := artin_galois_ne_zero_lem_640 (((sum_exists_lem_68 _).trans_lt h).trans_eq e.symm)
  obtain ⟨u, rfl, -, det_eq_lem_344⟩ := hc.discr_finrank_dvd_lem ((le_max_left _ _).trans_eq e.symm)
  obtain ⟨u', rfl, -, h_step_hyp_5932⟩ := hc.discr_finrank_dvd_lem ((le_max_right _ _).trans_eq e.symm)
  obtain ⟨R, -, -, h1, h2⟩ := C.red [(3, u), (3, u')] ⟨det_eq_lem_344 _ hy, h_step_hyp_5932 _ hy'⟩
  have h3 : polynomial_rings_eq_lem_2 (T ^ 7 * u + u') < 1 := hc.schemes_curves_lt_lem_130 (((congrArg polynomial_rings_eq_lem_2 (by ring)).trans_lt h).trans_eq e.symm)
  have h4 : ∀ v, R.ρ v u = 0 ∧ R.ρ v u' = 0 := fun v => by
    have := R.z h3 v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    have b : R.ρ v u = 0 := PolynomialRingsNs712.mvpoly_poly_eq_lem_20 (j := 3) (y := R.ρ v u') (R.core_arithmetic_mem_lem_348 v) (PolynomialRingsNs712.core_arithmetic_eq_lem_3956 7) (h1.1 v) (h2.1 v)
      (by c2 (R.G v).two, this) (by decide)
    exact ⟨b, by simpa [b] using this⟩
  exact (max_lt (hc.core_arithmetic_le_lem_36 c0 ((R.ker _).2 fun v => (h4 v).1)) (hc.core_arithmetic_le_lem_36 c0 ((R.ker _).2 fun v => (h4 v).2))).ne e.symm
theorem convexMeasureDef_860 {π s y y' : A} (hπ : ArtinGaloisNs2926 π) (hy : SchemesCurvesNs400 3 y) (hy' : SchemesCurvesNs400 3 y') (h : polynomial_rings_eq_lem_2 (π * s - (T ^ 7 * y + y')) < polynomial_rings_eq_lem_2 π) :
    ∃ u u', SchemesCurvesNs400 3 u ∧ SchemesCurvesNs400 3 u' ∧ ∀ (R : PolynomialRingsNs6 K t) v, R.ρ v s = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have h1 := (C.matrixDef_798 hy hy').trans ((congrArg polynomial_rings_eq_lem_2 (by ring)).trans_le (schemes_curves_le_lem_358 (schemes_curves_le_lem_272 π s) h.le))
  obtain ⟨u, rfl, -, det_eq_lem_344⟩ := hπ.discr_finrank_dvd_lem ((le_max_left _ _).trans h1)
  obtain ⟨u', rfl, -, h_step_hyp_5932⟩ := hπ.discr_finrank_dvd_lem ((le_max_right _ _).trans h1)
  refine ⟨u, u', det_eq_lem_344 _ hy, h_step_hyp_5932 _ hy', fun R v => ?_⟩
  have := R.z (hπ.schemes_curves_lt_lem_130 (g := s - (T ^ 7 * u + u')) ((congrArg polynomial_rings_eq_lem_2 (by ring)).trans_lt h)) v
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
  exact sub_eq_zero.1 this
theorem logFinPlaceDef {π s y y' : A} (hπ : ArtinGaloisNs2926 π) (hy : SchemesCurvesNs400 3 y) (hy' : SchemesCurvesNs400 3 y')
    (h : polynomial_rings_eq_lem_2 ((C.z ^ 8 - 1) * C.p - π * s - T ^ 7 * y - y') < polynomial_rings_eq_lem_2 π) :
    ∃ u u', SchemesCurvesNs400 3 u ∧ SchemesCurvesNs400 3 u' ∧ ∀ (R : PolynomialRingsNs6 K t) v, R.ρ v s = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  refine C.convexMeasureDef_860 (y := -(C.z * (T * C.x' - C.x * C.t')) - y) (y' := C.x * C.z' - y') hπ
    (((C.submoduleZmodDef_2.mul C.val_fld_5336).mvpoly_poly_eq_lem_14).core_arithmetic_prop_lem_12 hy) ((C.convexMeasureDef_464.mul C.val_fld_1648).core_arithmetic_prop_lem_12 hy') ?_
  rw [← schemes_curves_eq_lem_2264]; exact (congrArg polynomial_rings_eq_lem_2 (by rw [C.artinGaloisDef_44]; ring)).trans_lt h
theorem core_arithmetic_prop_of_tendsto_lem_2 {u g : A} (h : ∀ (R : PolynomialRingsNs6 K t) v, R.ρ v u ≠ 0) : polynomial_rings_eq_lem_2 (u * g) = polynomial_rings_eq_lem_2 g := by
  refine le_antisymm (schemes_curves_le_lem_254 u g) (le_of_not_gt fun a => ?_)
  obtain ⟨c, hc, e⟩ := schemes_curves_eq_lem_1730 g
  have c0 : c ≠ 0 := artin_galois_ne_zero_lem_640 (((sum_exists_lem_68 _).trans_lt a).trans_eq e.symm)
  obtain ⟨r, rfl, -⟩ := hc.discr_finrank_dvd_lem e.ge
  obtain ⟨R, -⟩ := C.red [] trivial
  have h3 : polynomial_rings_eq_lem_2 (u * r) < 1 := hc.schemes_curves_lt_lem_130 (((congrArg polynomial_rings_eq_lem_2 (by ring)).trans_lt a).trans_eq e.symm)
  refine (hc.core_arithmetic_le_lem_36 c0 ((R.ker r).2 fun v => ?_)).ne e.symm
  have := R.z h3 v
  rw [map_mul] at this
  exact (mul_eq_zero.1 this).resolve_left (h R v)
end CoreArithmeticNs104
end

variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}
theorem ConvexMeasureNs30.absDef_14 (h : ConvexMeasureNs30 D a la) (i : Fin 4) : a i ∈ CoreArithmeticNs912 K (a 1) 1 := fun u hu => by
  have := h.IsConvexMeasureIffPred18 u hu 3 1 (by decide)
  rw [h.one, map_one] at this
  rw [pow_one, this]; exact Finset.le_sup (f := fun i => u (a i)) (Finset.mem_univ i)
theorem ConvexMeasureNs30.mvpolyPolySumDef (h : ConvexMeasureNs30 D a la) (i j : Fin 4) : polynomialRingsDef_1072 D a la i j ∈ CoreArithmeticNs912 K (a 1) 2 := CoreArithmeticNs912.core_arithmetic_eq_lem_300 (fun u hu => by
  obtain ⟨m, m0, hm⟩ : ∃ m, m ≠ 0 ∧ u m = max 1 (u (a 1)) := by
    rcases le_total (u (a 1)) 1 with b | b
    · exact ⟨1, one_ne_zero, by simp [max_eq_left b]⟩
    · exact ⟨a 1, h.IsSubmoduleMatrixMatrixIffPred.ne 1, (max_eq_right b).symm⟩
  have b : ∀ i, u (a i / m) ≤ 1 := fun i => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (u.ne_zero_iff.2 m0)), hm]; simpa using h.absDef_14 i u hu
  have e : mvpoly_poly_coeff_ne_zero_lem D a j i = m ^ 2 * (a j / m * D (a i / m) - a i / m * D (a j / m)) := by
    obtain ⟨f, hf⟩ : ∃ f, a i = m * f := ⟨a i / m, by field_simp⟩
    obtain ⟨g, hg⟩ : ∃ g, a j = m * g := ⟨a j / m, by field_simp⟩
    rw [mvpoly_poly_coeff_ne_zero_lem, hf, hg, mul_div_cancel_left₀ _ m0, mul_div_cancel_left₀ _ m0]
    simp only [Derivation.leibniz, smul_eq_mul]; ring
  rw [e, map_mul, map_pow, hm]
  refine mul_le_of_le_one_right' (u.map_sub_le ?_ ?_) <;> rw [map_mul] <;>
    exact mul_le_one' (b _) (h.flow.reg u hu _ (b _))) la
theorem SchemesCurvesNs180.matrixDef_10 (h : SchemesCurvesNs180 D a la) (G : Set (ℕ × F)) (hG : G.Finite) : ∃ Φ : Frame D (a 1), Φ.MatrixLinearNs364 G := by
  have l : ∀ i j, Le K (a 1) (a i - a j) 1 := fun i j w hw c hc =>
    w.map_sub_le ((h.1.le i i).1 w hw c hc) ((h.1.le j j).1 w hw c hc)
  have z : (0 : F) ∈ CoreArithmeticNs912 K (a 1) 3 := fun u _ => by simp
  obtain ⟨Φ, h1, -⟩ := h.2.2 G 1 0 1 0 0 hG (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)) le_rfl
    (by have := l 2 3; rwa [h.1.one] at this) (l 0 1) (by simp) z z (fun w _ c _ => by simp)
  exact ⟨Φ, h1⟩
theorem SchemesCurvesNs180.val_iff_lem_392 (h : SchemesCurvesNs180 D a la) : CoreArithmeticTypeclass2 K (a 1) := (h.matrixDef_10 ∅ Set.finite_empty).choose.val_iff_lem_392
theorem SchemesCurvesNs180.val_iff_lem_12 [IsAlgClosed K] [CharZero K] (h2 : ‖(2 : K)‖ = 1 / 2) (h : SchemesCurvesNs180 D a la) [CoreArithmeticTypeclass2 K (a 1)] :
    ∃ C : CoreArithmeticNs104 K (a 1), (C.x : F) = a 0 ∧ (C.z : F) = a 2 ∧ (C.p : F) = polynomialRingsDef_1072 D a la 0 2 ∧ (C.z' : F) = polynomialRingsDef_1072 D a la 2 3 ∧
      ((coeff_abs_eq_zero_lem K (a 1) * C.x' - C.x * C.t' : coreArithmeticDef_1030 K (a 1)) : F) = polynomialRingsDef_1072 D a la 0 1 := by
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have hs := h.1
  have q : ∀ i j, a j * polynomialRingsDef_1072 D a la i 3 - a i * polynomialRingsDef_1072 D a la j 3 = polynomialRingsDef_1072 D a la i j := fun i j => by
    simp only [polynomialRingsDef_1072, mvpoly_poly_coeff_ne_zero_lem, hs.one, Derivation.map_one_eq_zero]; ring
  have witt_subspace_eq_lem_2668 : a 0 ^ 8 + 1 = a 1 ^ 8 + a 2 ^ 8 := by simpa [hs.one] using hs.IsSubmoduleMatrixMatrixIffPred.eq
  let X : Fin 4 → coreArithmeticDef_1030 K (a 1) := fun i => ⟨a i, (hs.le i i).1.derivDef_100⟩
  let P : Fin 4 → Fin 4 → coreArithmeticDef_1030 K (a 1) := fun i j => ⟨polynomialRingsDef_1072 D a la i j, (hs.le i j).2.derivDef_100⟩
  refine ⟨⟨X 0, X 2, P 0 3, P 1 3, P 2 3, P 0 2, Subtype.ext (q 0 2).symm, hs.absDef_14 0, hs.absDef_14 2, hs.mvpolyPolySumDef 0 3, hs.mvpolyPolySumDef 1 3,
    hs.mvpolyPolySumDef 2 3, hs.mvpolyPolySumDef 0 2, ?_, ?_, Subtype.ext witt_subspace_eq_lem_2668, Subtype.ext ?_, hs.speed.nu_2 h2 one_pos, h2, h.2.1, fun L hL => ?_,
    ?_⟩, rfl, rfl, rfl, rfl, q 0 1⟩
  · have := hs.mvpolyPolySumDef 0 1
    rw [← q 0 1] at this; exact this
  · have := hs.mvpolyPolySumDef 1 2
    rw [← q 1 2] at this; exact this
  · show a 0 ^ 7 * polynomialRingsDef_1072 D a la 0 3 = a 1 ^ 7 * polynomialRingsDef_1072 D a la 1 3 + a 2 ^ 7 * polynomialRingsDef_1072 D a la 2 3
    have := congrArg D witt_subspace_eq_lem_2668
    simp only [map_add, Derivation.leibniz_pow, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, Nat.add_one_sub_one] at this
    simp only [polynomialRingsDef_1072, mvpoly_poly_coeff_ne_zero_lem, hs.one, Derivation.map_one_eq_zero]
    linear_combination (1 / 8 * (ι la)⁻¹) * this
  · obtain ⟨Φ, hΦ⟩ := h.matrixDef_10 _ (schemes_curves_exists_lem_308 L)
    obtain ⟨o, b⟩ := Frame.convex_measure_prop_lem_1812 hΦ hL
    exact ⟨_, b⟩
  · rintro L μ π s y₀ y₁ hL ⟨c, hc⟩ m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_1812 g1 g2 val_fld_5106
    have core_arithmetic_le_lem_4224 : polynomial_rings_eq_lem_2 π = ‖c‖ := by rw [polynomial_rings_eq_lem_2, hc, norm_eq_lem_218]
    have p0 : 0 < ‖c‖ := ((sum_exists_lem_68 _).trans_lt val_fld_5106).trans_eq core_arithmetic_le_lem_4224
    have c0 : ι c ≠ 0 := (map_ne_zero _).2 (norm_pos_iff.1 p0)
    have e : ι (-1) * complexAnalyticDef_42 a ^ 2 * polynomialRingsDef_1072 D a la 0 2 / 2 - a 1 ^ 7 * y₀ - y₁ =
        (matrixLinearDef_936 (X 0) (X 2) * P 0 2 - π * s - coeff_abs_eq_zero_lem K (a 1) ^ 7 * y₀ - y₁ : coreArithmeticDef_1030 K (a 1)) + ι c * s := by
      show _ = ((a 0 ^ 4 + 1 - a 1 ^ 4 - a 2 ^ 4) * (a 2 ^ 4 - 1) + (a 0 ^ 4 - a 1 ^ 4) * a 1 ^ 4 - (a 2 ^ 4 - 1)) *
        polynomialRingsDef_1072 D a la 0 2 - π * s - a 1 ^ 7 * y₀ - y₁ + _
      rw [hc, map_neg, map_one, complexAnalyticDef_42]
      linear_combination (-polynomialRingsDef_1072 D a la 0 2 / 2) * witt_subspace_eq_lem_2668
    rw [abs_le_lem_1528, norm_eq_lem_256, h2] at m1
    rw [(ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).abs_le_lem_2278, abs_le_lem_1528, norm_eq_lem_256, core_arithmetic_le_lem_4224] at val_fld_1812
    obtain ⟨Φ, hΦ, y, y', h3, h4, h5⟩ := h.2.2 (absDef_538 L) (polynomial_rings_eq_lem_2 μ) (-1) c y₀ y₁ (schemes_curves_exists_lem_308 L)
      (le_of_pow_le_pow_left₀ four_ne_zero (sum_exists_lem_68 _) (by rw [schemes_curves_lt_lem_156 _ 4 1 (by norm_num), pow_one]; exact m1))
      (schemes_curves_le_lem_120 _) (core_arithmetic_lt_lem_306 log_sum_prod_exists_lem) (core_arithmetic_lt_lem_306 abelian_heights_eq_lem_2914) (by rwa [mul_neg_one, norm_neg]) g1 g2
      (core_arithmetic_lt_lem_306 (by rw [e, ← core_arithmetic_le_lem_4224, ← hc]; exact ad val_fld_5106.le (schemes_curves_le_lem_272 π s)))
    obtain ⟨o, b⟩ := Frame.convex_measure_prop_lem_1812 hΦ hL
    refine ⟨_, b, _, _, Frame.CoreArithmeticNs3170.zmodZmodDef o h3, Frame.CoreArithmeticNs3170.zmodZmodDef o h4, fun v => ?_⟩
    have mvpoly_poly_eq_lem_1986 := Φ.le v (coeff_abs_eq_zero_lem K (a 1) ^ 7)
    rw [PolynomialRingsNs6.T, ← map_pow]
    refine ((matrix_linear_iff_lem_860 (Φ.le v s) (Valuation.map_add_le _ (core_arithmetic_le_lem_110 mvpoly_poly_eq_lem_1986 (h3.le v)) (h4.le v))).2 ?_).trans
      ((matrix_linear_mem_lem_1624 (core_arithmetic_le_lem_110 mvpoly_poly_eq_lem_1986 (h3.le v)) (h4.le v)).trans (congrArg (· + _) (matrix_linear_mem_lem_1366 mvpoly_poly_eq_lem_1986 (h3.le v))))
    have polynomial_rings_eq_lem_4406 := norm_iff_lem_58.1 (show nu_2 K (a 1) (_ / ι c) < 1 by rw [prod_eq_lem_218, div_lt_one p0, ← core_arithmetic_le_lem_4224]; exact val_fld_5106) _ (Φ.matrix_linear_dvd_of_ideal_prime_lem v)
    have polynomial_rings_eq_lem_3516 := Valuation.map_sub_lt _ (h5 v) polynomial_rings_eq_lem_4406
    rw [e, add_div, mul_div_cancel_left₀ _ c0] at polynomial_rings_eq_lem_3516
    convert polynomial_rings_eq_lem_3516 using 2
    show (s : F) - (a 1 ^ 7 * y v + y' v) = _
    ring

end Arithmetic2.ArtinGaloisNs780
