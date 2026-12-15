import Proofs.SchemesCurves.NComputableLe16
import Proofs.SchemesCurves.ArtinGaloisNs1838AbelianHeights230
import Proofs.MatrixLinear.XMatrixLinearExistsPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.N
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402 IsLocalRing
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {L : ℕ} {a : CoreArithmeticNs3552 e L} {A : Type} [CommRing A] {U : mvpolyPolySuppDef_14 e}

def coreArithmeticDef_2592 (a : CoreArithmeticNs3552 e L) : Subring a.R where
  carrier := {c | ∀ i, a.d i c = 0}
  mul_mem' h k i := by simp [h i, k i]
  one_mem' i := by simp
  add_mem' h k i := by simp [h i, k i]
  zero_mem' i := map_zero _
  neg_mem' h i := by simp [h i]
theorem coeffSumDef_2 {z} (h : z ∈ U.CoreArithmeticStepNs2) : (e.ι.comp z).comp U.j = e.ι := congrArg e.ι.comp h
theorem mvpolyPolyDef_32 (w : IsNcardAbsExistsPred22) : X.PolynomialRingsNs1928 X.WittSubspaceNs754 := X.mvpolyPolyDef_32 PureShimura.SchemesCurvesNs588.polynomial_rings_eq_lem_72 PureShimura.SchemesCurvesNs588.polynomial_rings_eq_of_mvpoly_poly_lem_4 PureShimura.SchemesCurvesNs588.artinGaloisDef_1108 PureShimura.SchemesCurvesNs588.matrix_norm_sum_eq_lem w
variable (ha : a ∈ e.𝒜 L)
include ha
theorem mvpoly_poly_deriv_eq_lem_24 (h : IsHausdorff (polynomial_rings_eq_lem_4420 p A) A) (x : a.R →+* A) (δ : MatrixLinearRingNs4 A) (f) : δ (x f) = ∑ j, δ (x (a.t j)) * x (a.d j f) :=
  let ⟨_, l⟩ := CoreArithmeticNs3984.witt_subspace_exists_lem_64 e ha; (PureShimura.SchemesCurvesNs588.matrix_linear_eq_lem_3778 (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha l)).log_card_sum_le_lem pm δ f
theorem coeff_eq_lem_2 (x : a.R →+* U.S) {c} (h : ∀ i, a.d i c = 0) (δ : MatrixLinearRingNs4 U.S) : δ (x c) = 0 :=
  (mvpoly_poly_deriv_eq_lem_24 ha U.pad.2.toIsHausdorff x δ c).trans (by simp [h])
theorem artin_galois_eq_lem_3780 {n ε z} (h : LinearRecurrenceNatNs8 U (n := n) ε z) (x : a.R →+* U.S) {i} {y y' : U.S →+* e.w.V} (u : y (ε i) = 1) (u' : y' (ε i) = 1)
    (j : y'.comp U.j = y.comp U.j) {s E} (o : a.ArtinGaloisNs2186 (y.comp x) s E) : ∃ s E, a.ArtinGaloisNs2186 (y'.comp x) s E :=
  a.ex _ _ s E o fun _ k => (h.at u' (coeff_eq_lem_2 ha x k)).trans (j ▸ (h.at u (coeff_eq_lem_2 ha x k)).symm)
theorem sum_eq_lem_2258 (κ : X.WittSubspaceNs754 e) (e1 : IsAbsSumLePred38) (inc : ∀ (A : Type) [CommRing A] [IsDomain A] (g : CoreArithmeticNs1920 _ A), (p : A) ∈ (⊥ : Ideal A).jacobson →
    Lie.MatrixLinearNs34 e.H.L g → ∀ (F : Type) [Field F] (f : A →+* F), g.map f ∈ MatrixLinearNs1452.G e.H ⊤ (⊤ : Subring F) → IsSchemesCurvesMemPred4 e.H g) {φ k} (l : CoreArithmeticNs3762.Lift a φ)
    (I : matrixLinearDef_1556 a U φ k) (u) (norm_sum_le_lem_4 : I.c.G = coeffDef_30 p e.H e.μ U.S * u) : IsSchemesCurvesMemPred4 e.H u := by
  obtain ⟨u', a', -, e'⟩ := I.ok.2.2
  obtain rfl := matrix_eq_lem_2368 U.pad.1 (norm_sum_le_lem_4.symm.trans e')
  obtain ⟨core_arithmetic_le_lem_4728, -, -, _, ⟨Y, t, rfl⟩, cm⟩ := I.fr
  obtain ⟨wittSubspaceDef_750, core_arithmetic_le_lem_1694⟩ := κ.core_arithmetic_dvd_lem_104 ha (κ.matrix_eq_lem_36 U.pad) t.1 (X.ideal_le_lem_14 t)
  refine ⟨a'.1, fun F _ f => ?_⟩
  obtain ⟨𝔪, m1, log_sum_prod_exists_lem⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top f)
  obtain ⟨z, s, rfl⟩ := (e1 p _ _ U (core_arithmetic_eq_lem_20546 κ.coeff_nat_deg_sum_iff_lem _)).2.2.1 𝔪 m1
  have IsDerivExistsPred14 : ∀ {A : Type} [CommRing A], MatrixLinearNs1720 p A → (p : A) ∈ (⊥ : Ideal A).jacobson := fun h => (h.2.le_jacobson_bot _) pm
  have iY := inc _ _ (IsDerivExistsPred14 κ.matrix_linear_eq_lem_7568) (polynomial_rings_prop_lem_392 wittSubspaceDef_750 z).1 _ (residue _) (by
    rw [show (Y.map z).map (residue _) = (1 : CoreArithmeticNs1920 _ _).map ((residue _).comp z) from Matrix.ext fun i j =>
      Ideal.Quotient.eq.2 (map_sub z _ _ ▸ κ.ideal_eq_lem_440.ge (computable_le_lem_16 z pm (core_arithmetic_le_lem_1694 i j))), Matrix.map_one _ (map_zero _) (map_one _)]
    exact one_mem _)
  let τ := e.w.V.subtype.comp e.ι
  have val_eq_of_prime_lem_22 := inc _ _ (IsDerivExistsPred14 κ.matrix_linear_eq_lem_7568) (polynomial_rings_prop_lem_392 a' z).1 ℂ τ (by
    obtain ⟨g, hg, eg⟩ := e.val_fld_2590.inr L a ha φ ((e.ι.comp z).comp I.x) l
    obtain ⟨-, -, g', hg', h_step_hyp_1498⟩ := κ.rel ℂ ⊤ τ (fun _ => trivial) _ (core_arithmetic_le_lem_4728.2 ℂ (τ.comp z))
    have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 K.combinatorics_graph_prop_lem_2.ne_zero
    have v := congrArg (·.map (τ.comp z)) cm
    simp only [norm_sum_le_lem_4, Matrix.map_mul, linear_recurrence_eq_lem_474] at v
    have t : e.H.tensorPower e.μ (Units.mk0 _ p0) * coeffDef_30 p e.H e.μ ℂ = (p : ℂ) • 1 := by
      rw [PolynomialRingsNs1684.ArtinGaloisNs1828.tensorPower, coeffDef_30, diagonal_mul_diagonal, smul_one_eq_diagonal]
      refine congrArg _ (funext fun i => ?_)
      rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (abs_le.1 (core_arithmetic_le_lem_5074 e.toPolynomialRingsNs1658 i)).2),
        ← zpow_add₀ p0, add_sub_cancel, zpow_one]
    have hT : e.H.tensorPower e.μ (Units.mk0 _ p0) ∈ MatrixLinearNs1452.G e.H ⊤ (⊤ : Subring ℂ) :=
      Submonoid.mem_sup_left (S := MatrixLinearNs1452.T e.H ⊤) (Submonoid.subset_closure ⟨_, _, trivial, trivial, rfl⟩)
    convert mul_mem hT
      (mul_mem (mul_mem (core_arithmetic_le_lem_4728.2 ℂ ((τ.comp z).comp I.c.φ)) (mul_mem (iY.2 ℂ τ) hg)) hg') using 1
    refine smul_right_injective _ p0 ?_
    simp only []
    rw [← mul_smul_comm, ← smul_mul_assoc, ← mul_smul_comm, ← mul_smul_comm, ← eg]
    refine Eq.trans ?_ (congrArg (fun s => _ * (s * g')) v)
    rw [mul_assoc, h_step_hyp_1498, mul_one, ← mul_assoc, t, smul_one_mul]
    rfl)
  have := RingHom.ker_isPrime f
  exact (inc (U.S ⧸ RingHom.ker f) _ (Ideal.mem_jacobson_bot.2 fun r => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    simpa using (Ideal.mem_jacobson_bot.1 (IsDerivExistsPred14 U.pad) r).map (mk (RingHom.ker f))) (polynomial_rings_prop_lem_392 a' (mk (RingHom.ker f))).1 _
    (Ideal.Quotient.lift _ ((residue _).comp z) fun _ v => (residue_eq_zero_iff _).2 (κ.ideal_eq_lem_440.ge (log_sum_prod_exists_lem v))) (val_eq_of_prime_lem_22.2 _ (residue _))).2 F f.kerLift
omit ha

theorem absDef (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (el : IsIdealExistsPred70) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (eps : SumStruct6) (e1 : IsAbsSumLePred38) (e2 : IsDetNeZeroPred8) (matrix_linear_eq_lem_9940 : IsMvpolyPolyDetExistsPred6) (inc : IsSchemesCurvesMemPred28) (polynomial_rings_eq_lem_3320 : IsSchemesCurvesIffPred44) (polynomial_rings_eq_lem_4112 : IsSchemesCurvesExistsPred92) : ConvexMeasureNs918 :=
  ((mvpolyPolyDef_32 coeff_nat_deg_sum_iff_lem).core_arithmetic_eq_lem_264 ((X.polyDef_58 inc).core_arithmetic_eq_lem_264 ((X.polyDef_58 polynomial_rings_eq_lem_3320).core_arithmetic_eq_lem_264 (X.polyDef_58 polynomial_rings_eq_lem_4112)))).mono fun {D _ p _} e ⟨κ, ⟨_, inc⟩, ⟨_, polynomial_rings_eq_lem_3320⟩, _, polynomial_rings_eq_lem_4112⟩ M matrixDef_390 a ha => by
  classical
  have w := core_arithmetic_eq_lem_20546 coeff_nat_deg_sum_iff_lem e.toLoc
  obtain ⟨-, -, polynomial_rings_eq_lem_934, -, norm_exists_lem_166, -, mvpoly_poly_ideal_mem_lem_34, -⟩ := coeff_nat_deg_sum_iff_lem.2 p e.toLoc
  obtain ⟨B, y, convex_measure_eq_lem_4552, b⟩ := IsIdealAbsExistsPred (W := e.W) complexAnalyticDef_134 w.1 ⟨a.matrix_linear_eq_zero_of_norm_lem_2, a.tendsto_eq_lem_400⟩ a.measurableDef_2
  obtain ⟨n, ε, z, h⟩ := IsAbelianHeightsLePred24 w e1 e2 matrix_linear_eq_lem_9940 B
  have linear_recurrence_eq_lem_486 : ∀ (A : Type) [CommRing A] (j : e.W →+* A) (ξ : a.R →+* A), IsAdicComplete (polynomial_rings_eq_lem_4420 p A) A → ArtinGaloisNs2926 A → ∀ c ∈ coreArithmeticDef_2592 a, ξ c ∈ j.range :=
    fun A _ j ξ c q f k => by
      obtain ⟨v, ⟨rfl, rfl⟩, -⟩ := b A j ξ c
      exact (IsCoreArithmeticExistsPred22 h.1 q v).elim fun i t => ⟨_, (h.at t (coeff_eq_lem_2 ha y k)).symm⟩
  refine ⟨fun c k => ⟨fun x => linear_recurrence_eq_lem_486 _ _ x polynomial_rings_eq_lem_934.2 schemes_curves_exists_lem_300 c k, fun A _ j x P q => linear_recurrence_eq_lem_486 A j x P.2 (ideal_eq_of_prime_lem_16 P.2.toIsHausdorff q) c k⟩, ?_,
    fun U x nb => ⟨fun A _ v c q => ?_, fun T hT z s o ho E f on u => ?_, fun φ k l hu => ?_⟩⟩
  · let G := Finset.univ.filter fun i => ∃ s E, a.ArtinGaloisNs2186 ((e.ι.comp (z i)).comp y) s E
    obtain ⟨U, π, h1, h2, -, -, h5⟩ := (e1 p _ _ B w).2.2.2.2.1 (∑ i ∈ G, ε i)
    refine ⟨U, π.comp y, ⟨fun i => (congrArg π (convex_measure_eq_lem_4552 i)).trans (h1.2 i), fun v j => ?_⟩, fun A _ j ξ c ⟨h_poly_hyp_58, s, E, o, k⟩ => ?_⟩
    · obtain ⟨i, m, t⟩ := Finset.exists_ne_zero_of_sum_ne_zero (map_sum (v.comp π) ε G ▸ (h2.map v).ne_zero :)
      obtain ⟨s, E, o⟩ := (Finset.mem_filter.1 m).2
      exact artin_galois_eq_lem_3780 ha h y ((congrArg e.ι (h.2 i).2.1).trans (map_one _)) ((schemes_curves_exists_lem_300.2 _ ((h.1.idem i).map _)).resolve_left t)
        (((h1.combinatoricsGraphDef_306 v).trans j).trans (coeffSumDef_2 (h.2 i).1).symm) o
    · obtain ⟨v, ⟨rfl, rfl⟩, matrixMatrixDef_198⟩ := b A j ξ c
      obtain ⟨v₀, ⟨rfl, j₀⟩, -⟩ := b _ e.ι h_poly_hyp_58 polynomial_rings_eq_lem_934.2
      obtain ⟨i₀, t⟩ := IsCoreArithmeticExistsPred22 h.1 schemes_curves_exists_lem_300 v₀
      have t : ∀ c ∈ coreArithmeticDef_2592 a, v₀ (y c) = e.ι (z i₀ (y c)) := fun c k => j₀ ▸ h.at t (coeff_eq_lem_2 ha y k)
      obtain ⟨r, q, u⟩ := h5 A v c (by
        rw [map_sum, Finset.sum_subset G.subset_univ fun i m g => ?_, ← map_sum, h.1.complete, map_one]
        · exact isUnit_one
        obtain ⟨c, m, g⟩ : ∃ c ∈ coreArithmeticDef_2592 a, ¬ (p : e.W) ∣ (z i).comp y c - (z i₀).comp y c := by
          by_contra! q
          exact g (Finset.mem_filter.2 ⟨m, a.ex _ _ s E o fun c k => (congrArg e.ι (b.convex_measure_eq_lem_4656 w
            ((Ideal.Quotient.isDomain_iff_prime _).1 (e.val_fld_2590.phi _ a ha).1) κ.ideal_mem_lem_64 norm_exists_lem_166.1 h (coreArithmeticDef_2592 a) (fun _ => coeff_eq_lem_2 ha y)
            (fun c k i => a.matrix_linear_eq_zero_of_norm_lem_2.1 (by simpa using k i)) q c k)).trans (t c k).symm⟩)
        obtain ⟨r, q, q'⟩ := k c m
        obtain rfl := inj_eq_lem_368 _ (q.trans (t c m))
        refine ((schemes_curves_eq_lem_502 w.2.1 w.2.2.1 g).map (v.comp B.j)).mul_left_eq_zero.1 ?_
        rw [map_sub, mul_sub, sub_eq_zero]
        exact ((map_mul v _ _).symm.trans (congrArg v ((h.2 i).2.2 _ (coeff_eq_lem_2 ha y m))).symm).trans
          ((map_mul v _ _).trans (congrArg _ q')))
      subst q
      exact ⟨r, ⟨rfl, (h1.combinatoricsGraphDef_306 r).symm⟩, fun r' ⟨q, q'⟩ => u _ (matrixMatrixDef_198 _ ⟨q, (h1.combinatoricsGraphDef_306 _).trans q'⟩)⟩
  · obtain ⟨n, ε, z, h⟩ := IsAbelianHeightsLePred24 w e1 e2 matrix_linear_eq_lem_9940 U
    obtain ⟨i, t⟩ := IsCoreArithmeticExistsPred22 h.1 (ideal_eq_of_prime_lem_16 c q) v
    obtain ⟨s, E, o⟩ := nb.2 _ (coeffSumDef_2 (h.2 i).1)
    exact ⟨_, s, E, o, fun c k => ⟨_, rfl, h.at t (coeff_eq_lem_2 ha x k)⟩⟩
  · obtain ⟨π, ⟨rfl, j⟩, -⟩ := b U.S U.j x U.pad.2
    have h0 : MatrixLinearNs2814 B U π := ⟨j, fun i => (congrArg π (convex_measure_eq_lem_4552 i)).symm.trans (nb.1 i)⟩
    obtain ⟨V, ρ, h1, h2, -, -, h5⟩ := (e1 p _ _ U w).2.2.2.2.1 f
    obtain ⟨v, q, -⟩ := h5 _ (e.ι.comp z) polynomial_rings_eq_lem_934.2 (u.map e.ι)
    obtain ⟨r, galois_mem_lem, k⟩ := up polynomial_rings_eq_lem_934.2 el eps w e1 matrix_linear_eq_lem_9940 (fun c m => (X.ideal_exists_lem_86 _ polynomial_rings_eq_lem_934.1.ne_zero m).imp fun _ t =>
      t (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self c) _)) (fun c => (mvpoly_poly_ideal_mem_lem_34 c).imp fun _ => (X.IsMatrixLinearLePred76 _ _).2) (h0.comp h1) v
    obtain ⟨n, c, g, t⟩ := b.gen r
    have t : ∀ ζ : B.S →+* e.w.V, ζ.comp B.j = e.ι → (p : e.w.V) ∣ ζ r - ∑ l, e.ι (c l) * ζ.comp y (g l) := fun ζ j => by
      simpa [← j] using schemes_curves_dvd_lem_12 ζ (mem_span_singleton.1 t)
    obtain ⟨α, ξ, E', al, val_fld_6358, u'⟩ := e.val_fld_2590.val_fld_3854 M matrixDef_390 a ha T hT _ o ho E n (fun l => e.ι (c l)) g on
      (schemes_curves_eq_lem_1380 polynomial_rings_eq_lem_934.2 ((congrArg IsUnit (DFunLike.congr_fun q (π r))).mp galois_mem_lem) (dvd_sub_comm.1 (t ((e.ι.comp z).comp π) ((h0.combinatoricsGraphDef_306 _).trans (coeffSumDef_2 s)))))
    obtain ⟨ζ, ⟨rfl, j'⟩, -⟩ := b _ e.ι ξ polynomial_rings_eq_lem_934.2
    obtain ⟨z', rfl⟩ := k ζ j' (schemes_curves_eq_lem_1380 polynomial_rings_eq_lem_934.2 u' (t ζ j'))
    exact ⟨α, E', z'.comp ρ, al, (h0.combinatoricsGraphDef_306 _).symm.trans j', val_fld_6358, h2.map z'⟩
  · have ok := CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha l
    obtain ⟨I, rfl⟩ := (polynomial_rings_eq_lem_3320 _ _ _ ok _ rfl _ U w κ.ideal_mem_lem_64).1 x nb.1 hu
    exact polynomial_rings_eq_lem_4112 _ _ _ ok _ rfl _ U w κ.ideal_mem_lem_64 I k (sum_eq_lem_2258 ha κ e1 inc l I)

end PureShimura.ArtinGaloisNs1838.N
