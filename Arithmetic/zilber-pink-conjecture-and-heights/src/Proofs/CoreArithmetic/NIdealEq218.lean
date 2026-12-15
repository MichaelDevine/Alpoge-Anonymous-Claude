import Proofs.CoreArithmetic.NCoreArithmetic2592
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.PolynomialRings.ArtinGaloisNs1838PolynomialRingsEq
import Proofs.CoreArithmetic.ArtinGaloisNs1838CoreArithmeticExists
import Proofs.CoreArithmetic.XCoreArithmeticExists
import Proofs.CoreArithmetic.SchemesCurvesNs588CoreArithmeticEq
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.N
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402 IsLocalRing
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {L : ℕ} {a : CoreArithmeticNs3552 e L} {A : Type} [CommRing A] {U : mvpolyPolySuppDef_14 e}
theorem ideal_eq_lem_218 (w : IsNcardAbsExistsPred22) : X.CoreArithmeticNs1752 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 4)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) X.WittSubspaceNs754 := X.ideal_eq_lem_218 PureShimura.SchemesCurvesNs588.core_arithmetic_eq_lem_19350 PureShimura.SchemesCurvesNs588.core_arithmetic_eq_lem_14766 PureShimura.SchemesCurvesNs588.core_arithmetic_eq_lem_1206 PureShimura.SchemesCurvesNs588.core_arithmetic_eq_lem_2454 w
variable (ha : a ∈ e.𝒜 L)
include ha
omit ha
theorem core_arithmetic_eq_lem_16120 (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (el : IsIdealExistsPred70) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (eps : SumStruct6) (e1 : IsAbsSumLePred38) (e2 : IsDetNeZeroPred8) (matrix_linear_eq_lem_9940 : IsMvpolyPolyDetExistsPred6) (inc : IsIdealMemPred6) (polynomial_rings_eq_lem_3320 : IsCoreArithmeticIffPred54) (polynomial_rings_eq_lem_4112 : IsCoreArithmeticExistsPred198) : IsPrimeExistsPred236 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up (
  ((ideal_eq_lem_218 coeff_nat_deg_sum_iff_lem).core_arithmetic_eq_lem_264 ((X.core_arithmetic_prop_lem_3628 inc).core_arithmetic_eq_lem_264 ((X.core_arithmetic_prop_lem_3628 polynomial_rings_eq_lem_3320).core_arithmetic_eq_lem_264 (X.core_arithmetic_prop_lem_3628 polynomial_rings_eq_lem_4112)))).mono fun {D _ p _} e ⟨κ, ⟨_, inc⟩, ⟨_, polynomial_rings_eq_lem_3320⟩, _, polynomial_rings_eq_lem_4112⟩ M matrixDef_390 a ha => by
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
    exact polynomial_rings_eq_lem_4112 _ _ _ ok _ rfl _ U w κ.ideal_mem_lem_64 I k (sum_eq_lem_2258 ha κ e1 inc l I))
end PureShimura.ArtinGaloisNs1838.N
