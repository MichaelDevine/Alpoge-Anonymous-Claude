import Proofs.CoreArithmetic.CoreArithmeticNs2402CoreArithmeticIdealPart3
import Proofs.CombinatoricsGraph.CoreArithmeticNs1206CoreCombinatoricsGraph306

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs1206
open Matrix CoreArithmeticNs2402 MvPowerSeries

theorem polynomial_rings_le_lem_1686 (s : PolynomialRingsNs1658) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i
  have := (s.s.w i).2
  rw [abs_le]; omega
theorem core_arithmetic_eq_lem_22916 {A B : Type} [CommRing A] [CommRing B] {φ : A →+* A} {ψ : B →+* B} {τ : A →+* B} (e : ψ.comp τ = τ.comp φ) {n : ℕ}
    (G Γ : CoreArithmeticNs1920 n A) (N : ℕ) : abelianHeightsDef_598 ψ (G.map τ) (Γ.map τ) N = (abelianHeightsDef_598 φ G Γ N).map τ := by
  have : IsAbsPropPred12 ψ (G.map τ) N = (IsAbsPropPred12 φ G N).map τ := by
    induction N with
    | zero => exact (Matrix.map_one _ (map_zero τ) (map_one τ)).symm
    | succ N ih => rw [IsAbsPropPred12, IsAbsPropPred12, ih, Matrix.map_mul, complexAnalyticDef_6 e]
  rw [abelianHeightsDef_598, abelianHeightsDef_598, this, Matrix.map_mul, complexAnalyticDef_6 (combinatorics_graph_eq_lem_4718 e N)]
theorem det_exists_lem_24 {n l : ℕ} (H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l) (μ) {A B : Type} [CommRing A] [CommRing B] (τ : A →+* B) : (MatrixLinearNs16 H μ A).map τ = MatrixLinearNs16 H μ B :=
  (diagonal_map (map_zero τ)).trans (by simp [MatrixLinearNs16, apply_ite τ])
theorem artin_galois_exists_lem_16 {n l p N : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} {μ Λ} {S O : Type} [CommRing S] [CommRing O] (ι : S →+* O) (E : ArtinGaloisNs636 H μ S) (r : IsRegular (p : O))
    {M : CoreArithmeticNs1920 n S} {Z : IsPolynomialRingsEqPred490 n O} (z : AbelianHeightsNs112 H μ Λ Z) (F : CoreArithmeticNs3732 H μ (ex H Z * M.map ι)) (u : CoreArithmeticNs3786 p H Λ N (M.map ι)) :
    (∃ k, ι (computable_eq_lem_48 H μ M.adjugate).det ∣ p ^ k) ∧ ∀ i, ι (computable_eq_lem_48 H μ M.adjugate).det * Z i ∈ ι.range := by
  have E' := E.map ι
  have z' : AbelianHeightsNs112 H μ Λ (-Z) := fun i e => z i (neg_ne_zero.1 e)
  have kf : M.adjugate.map ι * ex H (-Z) * (ex H Z * M.map ι) = ι M.det • 1 := by
    rw [mul_assoc, ← mul_assoc (ex H (-Z)), E'.core_arithmetic_eq_lem_22888 z, one_mul, ← Matrix.map_mul, adjugate_mul, matrix_sum_eq_lem_194, Matrix.map_one _ (map_zero ι) (map_one ι)]
  have k : CoreArithmeticNs3732 H μ (M.adjugate.map ι * ex H (-Z)) := linear_recurrence_eq_of_det_lem_2 F (by rw [det_mul]; exact (det_eq_of_matrix_lem_126 (E'.linear_recurrence_eq_lem_116 z)).isRegular.mul (det_eq_lem_190 r u))
    fun i j h => by rw [kf, Matrix.smul_apply, one_apply_ne fun q => h.ne (by rw [q]), smul_zero]
  obtain ⟨a, b⟩ := sum_eq_lem_1670 ι (h := E.h) (det_exists_lem_24 H μ ι) CoreArithmeticNs170 (E'.matrix_exists_lem_12 z') (by rw [E.abs_eq_zero_lem_232 ι E']; exact E'.linear_recurrence_eq_lem_610 z') (matrix_linear_eq_zero_lem_504 z)
    (by rw [E.abs_eq_zero_lem_232 ι E']; exact E'.matrix_linear_eq_zero_lem_1294) (E'.matrix_iff_lem_112.1 k).1 kf
  obtain ⟨M', e⟩ := u.2.1
  rw [ι.map_det M] at a
  exact ⟨⟨_, a.trans (matrix_det_deriv_dvd_lem e)⟩, b⟩

theorem core_arithmetic_eq_lem_25172 (hP : IsCoreArithmeticIffPred100) (hO : IsCoreArithmeticExistsPred464) (hH : IsCoeffExistsPred12) : IsCoreArithmeticExistsPred418 := fun c₀ s => by
  obtain ⟨c1, -, h1⟩ := hP _ _ s.H s.hH.1
  obtain ⟨c2, -, h2⟩ := hO _ _ s.H s.hH.1
  obtain ⟨matrix_linear_eq_lem_12938, -, h3⟩ := hH s
  obtain ⟨combinatoricsGraphDef_634, c0, h4⟩ := IsMatrixLinearPropPred s.hH.1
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
