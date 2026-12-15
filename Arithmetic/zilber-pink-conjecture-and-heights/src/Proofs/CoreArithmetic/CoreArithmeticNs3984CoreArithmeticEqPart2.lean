import Proofs.CoreArithmetic.CoreArithmeticNs3984MatrixEq252
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.ACoreArithmeticEqPart7
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticExistsPart4
import Proofs.CoreArithmetic.CoreArithmeticNs3984CoreArithmeticEq
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984
open Matrix CoreArithmeticNs2402 K A MvPowerSeries
open CoreArithmeticNs3762 (ComplexAnalyticNs64)
section
variable {n l p : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {A : Type} [CommRing A] {φ : A →+* A} {G G' G'' k k' : CoreArithmeticNs1920 n A}
end
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D C p} {P Q : ArtinGaloisNs1088 e} {η : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs e.l}
  {c c' : ComplexAnalyticNs64 e.w C e.s 3} {h h' b b' g : CoreArithmeticNs1920 e.s.N e.K} {k k' : CoreArithmeticNs1920 e.s.N ℂ} {G G' j : CoreArithmeticNs1920 e.s.N e.W} {Y : CoreArithmeticNs1920 e.s.N e.w.V}
variable (E : SchemesCurvesNs264 e)
include E
omit E
variable (ty : IsIdealExistsPred38) (nat : IsIdealEqPred) (artinGaloisDef_1108 : IsIdealExistsPred10) (fb : IsIdealExistsPred2) (artinGaloisDef_260 : MatrixLinearNs1452.IsCoreArithmeticIffPred38) (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (red : IsCoreArithmeticExistsPred260)
include ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red
theorem core_arithmetic_eq_lem_1316 : IsCoreArithmeticExistsPred36 := fun D C g s => (core_arithmetic_eq_lem_3946 ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red D C g s).core_arithmetic_eq_lem_240 fun _ h => ⟨h.1, fun p _ e q l => by
  have E := h.2 p e q l
  have K := E.K ⊤
  refine ⟨fun P Q n => ?_, fun P h b m => ?_⟩
  · obtain ⟨c, x, x', k, Y, u, v, t⟩ := core_arithmetic_exists_lem_238 n
    refine ⟨core_arithmetic_eq_lem_1368 (schemes_curves_eq_lem_772 E.core_arithmetic_eq_lem_106 n.1) ((E.core_arithmetic_eq_lem_21936 (IsAnalyticLtPred u.1) t).2.symm ▸ v) u (t.symm E.v K (IsAnalyticLtPred u.1)), fun S w => w.elim (E.trans n) (core_arithmetic_eq_lem_818 n),
      fun η i => ?_, fun g => core_arithmetic_eq_lem_1368 (combinatorics_graph_exists_lem_184 n.1 g).2 (by rw [mul_assoc]; exact core_arithmetic_eq_lem_9490 u g) (core_arithmetic_eq_lem_9490 v g) t, fun c x h c' x' h' a a' i f => ?_⟩
    · obtain ⟨c', z, k', w⟩ := (E.hk Q c _ _ v η i).1
      obtain ⟨z', Z, w', t'⟩ := E.matrix_linear_eq_lem_120 n w
      exact core_arithmetic_eq_lem_1368 (E.matrixLinearDef_284 P Q n.1 η (schemes_curves_lt_lem_22 i)) w' w t'
    obtain ⟨z, Z, w, t'⟩ := E.matrix_linear_exists_of_finrank_matrix_lem n a'
    obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68⟩ := (E.hk P c _ _ a 1 matrix_mem_lem_256).2 _ _ _ ((schemes_curves_mem_lem_272 P).symm ▸ w)
    have r : h⁻¹ * h' * (IsNormLePred22 e Z * j) = 1 := by
      rw [mul_assoc, ← mul_assoc h', ← prop_fld_68, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 i)]
    have := linear_recurrence_eq_of_det_lem_2 core_arithmetic_eq_lem_9840 (det_eq_of_matrix_lem_126 (E.polynomial_rings_eq_lem_90 (e.K.subtype.comp e.W.subtype) (matrix_linear_eq_lem_2878 mvpolyPolyDef_950)).1).isRegular
      (inv_eq_right_inv r ▸ det_eq_lem f (isUnit_det_of_right_inverse r))
    obtain ⟨rfl, rfl⟩ := t'.core_arithmetic_eq_lem_5498 E.v K (IsAnalyticLtPred w.1) fun i j o => Subtype.ext (this i j o)
    rw [map_one, mul_one] at w
    exact schemes_curves_eq_lem_718 E.core_arithmetic_eq_lem_106 w n.1 a'
  obtain ⟨c, G, x, m⟩ := E.submodule_eq_lem_196 m
  have u := m.2.1
  have o := IsAnalyticLtPred u.1
  have d := fun {g} (m : g ∈ MatrixLinearNs1452.G e.H ⊤ (⊤ : Subring e.K)) => det_eq_of_matrix_lem_126 (E.polynomial_rings_eq_lem_90 e.W.subtype m).1
  refine ⟨core_arithmetic_eq_lem_1368 ?_ (by rwa [map_one, mul_one]) u (.core_arithmetic_eq_lem_114 E.v K o _), (E.coreArithmeticDef_804 m).elim fun j w => ⟨_, E.convexMeasureDef_860.2 ⟨j, w.1, rfl⟩, w.2⟩,
    fun η i => ?_, fun g i => CoreArithmeticNs1466.mk (G := G) (x := x) ⟨mul_mem i m.1, by rw [map_mul]; exact core_arithmetic_eq_lem_9490 u g, m.2.2.1, ?_⟩,
    fun Q h' b' m' => ?_, fun Z z n => ?_⟩
  · obtain ⟨y, a, F, w, k, o⟩ := schemes_curves_exists_lem_172 u
    exact ideal_le_lem_80 (coprime_eq_lem_38 w) (coprime_eq_lem_38 w) k (MatrixLinearNs1918.core_arithmetic_eq_lem_114 (matrix_linear_eq_lem_3546 o))
  · obtain ⟨c', z, k', w⟩ := (E.hk P c _ _ u η i).1
    obtain ⟨z, j, F, -, mvpolyPolyDef_950, w⟩ := E.core_arithmetic_exists_lem_994 m i w
    exact ⟨_, w.mk, _, E.convexMeasureDef_860.2 ⟨j, mvpolyPolyDef_950, rfl⟩, rfl⟩
  · rw [map_mul, ← mul_assoc, show g.map e.σ = sum_eq_lem_62 e g from rfl, nonsing_inv_mul_cancel_right _ _ (d ((E.polynomial_rings_eq_lem_90 e.W.subtype i).2.2 _)),
      mul_assoc g, mul_assoc g, m.2.2.2, mul_smul_comm]
  · obtain ⟨c', G', x', m'⟩ := E.submodule_eq_lem_196 m'
    refine ⟨fun n => ?_, fun r => ?_⟩
    · obtain ⟨z, j, mvpolyPolyDef_950, F, Y, core_arithmetic_le_lem_1694, w, t, q⟩ := E.polynomialRingsDef_124 m m' n.1
      obtain rfl : h = h' * mvpolyPolyDef_574 e j * mvpolyPolyDef_574 e Y := matrix_linear_eq_of_matrix_lem_498 ((E.artin_galois_eq_lem_4584 n u w.2.1 t).trans (map_mul (coreArithmeticDef_926 e) _ (mvpolyPolyDef_574 e Y)).symm)
      have s := polynomial_rings_prop_of_matrix_det_lem_6 w.2.2.2 q
      rw [mul_assoc b'] at s
      have i := E.polynomial_rings_eq_lem_90 (.id _) (mul_mem mvpolyPolyDef_950 core_arithmetic_le_lem_1694)
      exact ⟨(E.matrix_linear_eq_of_ideal_lem m.1 s).2.mul_right_cancel ((mul_assoc _ _ _).symm.trans (m.2.2.2.trans s.symm)), _, E.convexMeasureDef_860.2 ⟨_, i.2.1, rfl⟩, by
        rw [mul_assoc h', ← map_mul, mul_assoc, ← map_mul, mul_nonsing_inv _ (det_eq_of_matrix_lem_126 i.1), map_one, mul_one]⟩
    obtain ⟨z, j, mvpolyPolyDef_950, F, Y, core_arithmetic_le_lem_1694, w, t, -⟩ := E.polynomialRingsDef_124 m m' r
    have i := mul_mem w.1 ((E.polynomial_rings_eq_lem_90 (.id _) core_arithmetic_le_lem_1694).2.2 e.W.subtype)
    have s : ∀ g, coreArithmeticDef_926 e g * coreArithmeticDef_926 e (h' * mvpolyPolyDef_574 e j) * IsNormLePred22 e (Y.map e.ι) = coreArithmeticDef_926 e (g * (h' * mvpolyPolyDef_574 e j * mvpolyPolyDef_574 e Y)) := fun g => by
      rw [map_mul _ g, map_mul _ _ (mvpolyPolyDef_574 e Y), mul_assoc]; rfl
    exact ⟨_, ⟨mul_mem m.1 (E.polynomial_rings_eq_lem_90 e.W.subtype i).2.1, core_arithmetic_eq_lem_1368 (combinatorics_graph_exists_lem_184 r _).1 (by
      rwa [s, nonsing_inv_mul_cancel_right _ _ (d i)]) (core_arithmetic_eq_lem_9490 w.2.1 _) t⟩, fun g n => by
        rw [matrix_linear_eq_of_matrix_lem_498 ((E.artin_galois_eq_lem_4584 n.2 u (core_arithmetic_eq_lem_9490 w.2.1 g) t).trans (s g)), mul_nonsing_inv_cancel_right _ _ (d i)]⟩
  obtain ⟨x', Y, -, -, -, -, -, t, f⟩ := T.artinGaloisDef_1108 E.v K o (e.ι.comp x) z n
  obtain ⟨Q, r, v⟩ := schemes_curves_exists_lem_166 E.core_arithmetic_eq_lem_106 u (schemes_curves_iff_lem_26.1 t.core_arithmetic_le_lem_36) (coreArithmeticDef_926 e h * IsNormLePred22 e Y⁻¹)
  refine ⟨Q, c, x', _, core_arithmetic_eq_lem_1368 r ((E.core_arithmetic_eq_lem_21936 o t).1.symm ▸ u) v t, v, ?_⟩
  rwa [show e.C h = coreArithmeticDef_926 e h * IsNormLePred22 e Y⁻¹ * IsNormLePred22 e Y from (E.core_arithmetic_eq_lem_21936 o t).1.symm, mul_assoc _ (IsNormLePred22 e Y), nonsing_inv_mul_cancel_left _ _
    ((isUnit_iff_isUnit_det _).1 (((E.polynomial_rings_eq_lem_90 e.W.subtype m.1).1.1.1.map (coreArithmeticDef_926 e)).mul ((linear_recurrence_eq_lem_872 (t.polynomial_rings_eq_lem_90 E.v K o).1).1.1.map (IsNormLePred22 e))))]⟩
theorem core_arithmetic_eq_lem_5342 (core_arithmetic_eq_lem_15526 : IsBijExistsPred6) (matrix_linear_eq_lem_308 : IsIdealExistsPred24) : IsCoreArithmeticExistsPred352 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := core_arithmetic_eq_lem_3946 ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red D C g s
  obtain ⟨c2, -, h2⟩ := core_arithmetic_eq_lem_15526 _ _ g.H g.hH.1
  obtain ⟨matrix_linear_eq_lem_12938, -, h3⟩ := matrix_linear_eq_lem_308 _ _ g.H g.hH.1
  refine ⟨c1 + c2 + matrix_linear_eq_lem_12938, by omega, ?_⟩
  rintro p _ e rfl l Λ P h b _ m ⟨k, linear_recurrence_eq_lem_476, rfl⟩ i ⟨j, ideal_zmod_eventually_lem, q⟩
  have E := h1 p e rfl (by omega)
  obtain ⟨c, G, x, m1, u, abelian_heights_eq_lem_2914, val_fld_1812⟩ := E.submodule_eq_lem_196 m
  obtain ⟨k, linear_recurrence_eq_lem_486, rfl⟩ := E.convexMeasureDef_860.1 linear_recurrence_eq_lem_476
  obtain ⟨j, mvpolyPolyDef_950, rfl⟩ := E.convexMeasureDef_860.1 ideal_zmod_eventually_lem
  have w := coeff_nat_deg_sum_iff_lem.2 p e.toLoc
  have abelian_heights_le_lem_112 := (E.polynomial_rings_eq_lem_90 (.id _) linear_recurrence_eq_lem_486).1
  have derivMvpolyPolyDef_2 := (E.polynomial_rings_eq_lem_90 (.id _) mvpolyPolyDef_950).1
  obtain ⟨n, a, o, tensorPower, core_arithmetic_eq_lem_4396, matrixLinearDef_936⟩ := h2 Λ p _ combinatorics_graph_prop_lem_2 (by omega) (core_arithmetic_le_lem_4040 e.toPolynomialRingsNs1658) _ e.artinGaloisDef_1360 _ w.2.1 w.2.2.2.1 w.2.2.2.2.1 ⟨_, linear_recurrence_eq_lem_872 derivMvpolyPolyDef_2, rfl⟩
  have cm : ConvexMeasureCellNs6 e.artinGaloisDef_1360 (a.G.map constantCoeff) G k := Matrix.map_injective (f := e.W.subtype) Subtype.val_injective
    ((E.matrix_linear_eq_of_ideal_lem m1 val_fld_1812).1.mul_left_cancel (show _ * mvpolyPolyDef_574 e _ = _ * mvpolyPolyDef_574 e _ by
      rw [matrixLinearDef_936, map_mul, ← mul_assoc, val_fld_1812, map_mul, show mvpolyPolyDef_574 e (k.map e.artinGaloisDef_1360) = sum_eq_lem_62 e (mvpolyPolyDef_574 e k) from rfl, ← mul_assoc, mul_assoc b, ← map_mul,
        ← mul_nonsing_inv_cancel_left _ b (det_eq_of_matrix_lem_126 (E.polynomial_rings_eq_lem_90 e.W.subtype i).1), mul_assoc (h * mvpolyPolyDef_574 e k),
        show (h * mvpolyPolyDef_574 e k)⁻¹ * b * sum_eq_lem_62 e (h * mvpolyPolyDef_574 e k) = _ from q, map_mul, show mvpolyPolyDef_574 e (coeffDef_30 p e.H e.μ e.W) = _ from linear_recurrence_eq_lem_474 _,
        mul_assoc (h * mvpolyPolyDef_574 e k), mul_assoc (mvpolyPolyDef_574 e j), ← mul_assoc (e.H.tensorPower _ _), (abs_ne_zero_lem_304 (core_arithmetic_le_lem_4040 e.toPolynomialRingsNs1658) e.hϖ).1, smul_one_mul, mul_smul_comm,
        ← map_mul, mul_nonsing_inv _ (det_eq_of_matrix_lem_126 derivMvpolyPolyDef_2), map_one, mul_smul_one, smul_mul_assoc]))
  obtain ⟨⟨F, κ⟩, ⟨f1, f2, ⟨G₁, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩, Y, y, linear_recurrence_eq_lem_360⟩, -⟩ := h3 ⊤ p _ combinatorics_graph_prop_lem_2 (by omega) (core_arithmetic_le_lem_4040 e.toPolynomialRingsNs1658) _ _ _ (IsAnalyticLtPred u.1) _ n e.artinGaloisDef_1360 a.φ x G a.G k⁻¹ tensorPower
    (E.IsMatrixLinearLePred76 ▸ inferInstance) abelian_heights_eq_lem_2914 (o.wn.imp fun _ t => ⟨polynomial_rings_eq_lem_7404 t.1, t.2⟩) (linear_recurrence_eq_lem_872 abelian_heights_le_lem_112) (matrix_eq_lem_2564 cm (det_eq_of_matrix_lem_126 abelian_heights_le_lem_112))
  obtain ⟨Q, r, v⟩ := schemes_curves_exists_lem_166 E.core_arithmetic_eq_lem_106 u (schemes_curves_iff_lem_26.1 (E.t y).core_arithmetic_le_lem_36) (coreArithmeticDef_926 e (h * mvpolyPolyDef_574 e k) * coreArithmeticDef_926 e (mvpolyPolyDef_574 e (κ.map constantCoeff)))
  exact ⟨⟨n, a, ⟨o, fun i => ⟨(core_arithmetic_eq_lem_4396 i).1, tensorPower.2.2.1 i⟩, tensorPower.2.2.2⟩, c, F, κ, ⟨f1.1, f2, _, G₁, mvpoly_poly_le_of_submodule_lem u.1, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩, _, i, Q, core_arithmetic_eq_lem_1368 r (by
    rwa [show IsNormLePred22 e (Y.map e.ι) = coreArithmeticDef_926 e (mvpolyPolyDef_574 e Y) from rfl, mul_assoc, ← map_mul, ← map_mul, ← map_mul,
      show κ.map constantCoeff * Y = k⁻¹ from linear_recurrence_eq_lem_360, mul_assoc, ← map_mul, mul_nonsing_inv _ (det_eq_of_matrix_lem_126 abelian_heights_le_lem_112), map_one, mul_one]) v (E.t y), v⟩, rfl⟩
theorem core_arithmetic_eq_lem_8438 (matrixDef_160 : IsCoreArithmeticEqZeroPred48) : IsCoreArithmeticExistsPred380 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := core_arithmetic_eq_lem_3946 ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red D C g s
  obtain ⟨c2, -, h2⟩ := matrixDef_160 _ _ g.H g.hH.1
  refine ⟨c1 + c2, by omega, ?_⟩
  rintro p _ e rfl l Λ Q ⟨n, a, ⟨o, core_arithmetic_eq_lem_4396, pc⟩, c, F, κ, ⟨f1, f2, φ, G, f, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩, h, i, P, norm_sum_eq_lem_28, u⟩ Z ρ z card_iff_lem_18 r1 r2
  have E := h1 p e rfl (by omega)
  have K := E.K Λ
  have w := coeff_nat_deg_sum_iff_lem.2 p e.toLoc
  have abelian_heights_le_lem_112 : IsArtinGaloisNeZeroPred6 e.H ⊤ κ := ⟨f1, fun _ _ _ => trivial⟩
  obtain ⟨ev, Y, π, I, st, combinatorics_graph_eq_lem_5482, finrankDef_12, t, fl⟩ := T.artinGaloisDef_1108 E.v K o (e.ι.comp constantCoeff) z fun i =>
    (pow_le_pow_left₀ (e.v.ν.nonneg _) (card_iff_lem_18 i) _).trans_lt r2
  obtain ⟨Y', t', q⟩ := t.ideal_prime_eq_zero_lem E.v (E.K ⊤) (IsAnalyticLtPred u.1) (η := F) (Γ := κ⁻¹) fun A _ => K.nat _ _ a o A _ _ _ ⊤ F _ (IsAnalyticLtPred u.1) fun i =>
    h2 Λ p _ combinatorics_graph_prop_lem_2 (by omega) (core_arithmetic_le_lem_4040 e.toPolynomialRingsNs1658) _ _ a o _ _ _ _ ⊤ n e.artinGaloisDef_1360 a.φ (.id _) F a.G G _ (witt_subspace_eq_lem_834 e u.1 f)
      ⟨w.2.1, w.2.2.2.1, fun i => (core_arithmetic_eq_lem_4396 i).2, pc⟩ ⟨1, K.mvpoly_poly_eq_lem o (ideal_eq_of_prime_lem_26 combinatorics_graph_prop_lem_2 E.core_arithmetic_eq_lem_106 o.pad.1) a.φ, (one_mul _).symm⟩ linear_recurrence_eq_lem_228
      (matrix_eq_lem_2564 linear_recurrence_eq_lem_836 (det_eq_of_matrix_lem_126 abelian_heights_le_lem_112)) _ (supp_coeff_eq_lem_16 o.pad.1 w.2.2.2.1 w.2.2.2.2.1.2 _ (a.d i))
  obtain ⟨U, r, v⟩ := schemes_curves_exists_lem_166 E.core_arithmetic_eq_lem_106 u (schemes_curves_iff_lem_26.1 t'.core_arithmetic_le_lem_36) (coreArithmeticDef_926 e h * IsNormLePred22 e Y⁻¹ * IsNormLePred22 e (κ.map ev))
  have n' : ArtinGaloisNs2082 Q U := E.trans norm_sum_eq_lem_28 (core_arithmetic_eq_lem_1368 r (by
    rw [sum_iff_lem_76 (det_eq_of_matrix_lem_126 abelian_heights_le_lem_112), sum_iff_lem_76 (det_eq_of_matrix_lem_126 abelian_heights_le_lem_112)] at q
    rwa [mul_assoc, ← map_mul, ← nonsing_inv_mul_cancel_right _ Y' (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 abelian_heights_le_lem_112 (e.ι.comp constantCoeff))), q, ← mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 abelian_heights_le_lem_112 ev)), map_mul, ← mul_assoc, (E.core_arithmetic_eq_lem_21936 o t).1]) v t')
  obtain ⟨y, b, F', s, coreArithmeticDef_352, -⟩ := schemes_curves_exists_lem_172 v
  obtain ⟨_, core_arithmetic_eq_lem_7884, core_arithmetic_eq_lem_4108⟩ := E.G
  have ay := t.polynomial_rings_eq_lem_90 E.v K o
  have gi := mul_mem ((E.polynomial_rings_eq_lem_90 e.W.subtype i).2.2 e.K.subtype) ((E.polynomial_rings_eq_lem_90 e.ι (E.polynomial_rings_eq_lem_90 e.ι (core_arithmetic_eq_lem_7884.sum_ne_zero_of_abs_lem (map_natCast e.ι _ ▸ core_arithmetic_eq_lem_4108.map e.ι) ay.1
    ay.2)).2.1).2.2 e.w.V.subtype)
  have ideal_iff_lem_78 : TensorLiouvilleNs16 I _ ev := fun f => (Ideal.span_singleton_le_iff_mem I).2 st.2.1.2.2.2.2.1 (finrankDef_12 f)
  refine ⟨_, ev, _, coreArithmeticDef_352, core_arithmetic_eq_lem_818 n' s, ⟨(core_arithmetic_eq_lem_818 n' s).1, fun x => ?_, fun j => ?_, not_le.1 fun u =>
    (r2.trans (submoduleAbsDef_2 (e := e.toLoc))).not_ge (one_le_pow₀ u), gi, matrix_linear_iff_lem_538 v s⟩, ?_⟩
  · simpa using DFunLike.congr_fun ((o.measurableDef_2 _ I st.2.1.2.2.1 st.2.1.2.2.2.1 (e.ι.comp constantCoeff) _ fun j => witt_subspace_eq_lem_886 _ _).unique
      (y₁ := (ev.comp MvPowerSeries.C).comp constantCoeff) ⟨fun f => by simpa using ideal_iff_lem_78 (.C (constantCoeff f)), fun j => by
        simp [(core_arithmetic_eq_lem_4396 j).1]⟩ ⟨witt_subspace_eq_lem_886 _, fun _ => rfl⟩) (.C x)
  · refine (polynomial_rings_iff_of_mvpoly_poly_lem_2.1 (by simpa using Ideal.mem_span_singleton.1 (finrankDef_12 (X j)))).trans (combinatorics_graph_eq_lem_5482.elim (fun u => ?_) fun ⟨i, u⟩ => u ▸ card_iff_lem_18 i)
    rw [u, val_le_of_mvpoly_poly_lem]
    exact r1
  rwa [show e.C h = coreArithmeticDef_926 e h * IsNormLePred22 e Y⁻¹ * IsNormLePred22 e Y from (E.core_arithmetic_eq_lem_21936 o t).1.symm, mul_assoc _ (IsNormLePred22 e Y),
    nonsing_inv_mul_cancel_left _ _ (det_eq_of_matrix_lem_126 (E.polynomial_rings_eq_lem_90 (e.K.subtype.comp e.W.subtype) gi).1)]
end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984
