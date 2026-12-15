import Proofs.CoreArithmetic.CoreArithmeticNs1206PolynomialRingsLe
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs3068
import Proofs.CoreArithmetic.CoreArithmeticNs2402IdealPrimeAbs
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs1206
open Matrix CoreArithmeticNs2402 MvPowerSeries
theorem core_arithmetic_eq_lem_8256 (hP : IsCoreArithmeticIffPred88) (hO : IsCoreArithmeticExistsPred72) (hH : IsCoeffExistsPred30) : IsCoreArithmeticExistsPred294 := fun c₀ s => by
  obtain ⟨c1, -, h1⟩ := hP _ _ s.H s.hH.1
  obtain ⟨c2, -, h2⟩ := hO _ _ s.H s.hH.1
  obtain ⟨matrix_linear_eq_lem_12938, -, h3⟩ := hH s
  obtain ⟨combinatoricsGraphDef_634, c0, h4⟩ := ideal_prime_abs_le_lem s.hH.1
  refine ⟨c1 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634 + s.s.N * (s.s.N * (3 * c₀)), by omega, ?_⟩
  rintro p e rfl hc r Λ N b h h' G G' Γ ⟨G₀, G₀', γ, -, -, -, pr, ar, u, u'⟩
  have hp := e.v.hp.1
  have w := polynomial_rings_le_lem_1686 e.toPolynomialRingsNs1658
  have W := r.tensorPower.1.1
  obtain ⟨O, mvpoly_poly_le_of_submodule_lem, IsMatrixLinearLePred76, sat⟩ := r.core_arithmetic_dvd_lem_44
  replace h1 := h1 Λ p e.μ hp (by omega) w
  have a := ((h1 _ _ N G₀ G₀' γ W pr).2.2 1 r.φ₁ G G' Γ r.tensorPower.1 ar).1
  have a' : Pair p e.H e.μ Λ r.φ N (G.map r.ι) (G'.map r.ι) (Γ.map r.ι) := ⟨⟨prime_eventually_lem_4 a.wn.1 _, prime_eventually_lem_4 a.wn.2 _⟩, core_arithmetic_eq_lem_1586 a.up _, wittSubspaceDef_846 a.polynomialRingsDef_124 _ r.tensorPower.2.1⟩
  have un : ∀ G : CoreArithmeticNs1920 _ (MatrixLinearNs1250 1 e.W), ¬ (p : MatrixLinearNs1250 1 e.W) ∣ artin_galois_exists_of_poly_lem e.H e.μ G → IsUnit (artin_galois_exists_of_poly_lem e.H e.μ (G.map r.ι)) := fun G u =>
    combinatorics_graph_eq_of_ideal_lem IsMatrixLinearLePred76 ((Ideal.span_singleton_le_iff_mem _).2 (matrix_linear_eq_lem_128 O)) fun t => u (sat _ ((Ideal.mem_span_singleton.1 t).trans (r.ι.map_det _).symm.dvd))
  obtain ⟨Z, z, F⟩ := h2 Λ p e.μ hp (by omega) w r.O r.φ N _ _ _ O mvpoly_poly_le_of_submodule_lem
    (fun a h => Ideal.mem_span_singleton.1 (IsMatrixLinearLePred76.isPrime.mem_of_pow_mem p (Ideal.mem_span_singleton.2 h))) a' (un G u) (un G' u')
  have up := (h1 _ _ N _ _ _ O a').1.up
  rw [core_arithmetic_eq_lem_22916 r.tensorPower.2.1] at F up
  obtain ⟨⟨k, witt_subspace_eq_lem_336⟩, core_arithmetic_exists_lem_182⟩ := artin_galois_exists_lem_16 r.ι (((h4 p e.μ hp (by omega) w).2 _ _ W.2 (Ideal.mem_span_singleton_self _)).map C) O.1
    (fun i e => z i (right_ne_zero_of_mul e)) F up
  obtain ⟨a, s, e1, e2, matrix_linear_eq_lem_9940⟩ := val r.ι sat O.1 (fun t => IsMatrixLinearLePred76.ne_top (Ideal.span_singleton_eq_top.2 t)) witt_subspace_eq_lem_336
  obtain ⟨j, hj⟩ := not_forall.1 fun t => e2 ((map_natCast C p).symm.dvd.trans (coeff_exists_lem_40.2 t))
  refine ⟨j, ⟨Z, z, F, fun i => (h3 p e rfl (by omega) r).2 s j (Z i) hj (matrix_linear_eq_lem_9940 _ (core_arithmetic_exists_lem_182 i)) j le_rfl⟩, fun d1 d2 => ?_⟩
  have := det_norm_eq_lem_24 (MatrixLinearNs16 e.H e.μ e.W) (det_exists_lem_24 e.H e.μ (C : e.W →+* MatrixLinearNs1250 1 e.W)) (nat_deg_iff_lem_10 (combinatorics_graph_prop_lem_1384 (combinatorics_graph_eq_lem_442 r.tensorPower.1.2.2.1 r.tensorPower.1.2.2.2) hp.two_le (IsAbsPropPred12 r.φ₁ G) rfl (fun _ => rfl)
    (fun i j => finrank_le_lem_238.2 (d1 i j)) (fun i j => finrank_le_lem_238.2 (d2 i j)) N))
  refine (matrix_linear_le_lem_882 W.1 (Eq.mp (congrArg (PolynomialRingsNs64 _) e1) this) hj).trans ?_
  rw [← mul_assoc, ← mul_assoc, mul_assoc e.s.N]
  exact Nat.mul_le_mul_right _ le_add_self
end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs1206
