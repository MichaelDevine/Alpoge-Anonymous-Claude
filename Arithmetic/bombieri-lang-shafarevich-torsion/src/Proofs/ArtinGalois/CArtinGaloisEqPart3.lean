import Proofs.PolynomialRings.CPolynomialRingsEq
import Proofs.PolynomialRings.ProjectiveVarietiesPolynomialRingsIff
import Proofs.ArtinGalois.CoreArithmeticNs3954SubmoduleEq242
import Proofs.ArtinGalois.ArtinGaloisNs678DetEqMvpoly
set_option autoImplicit false

namespace ProjectiveVarieties.C
open MvPolynomial SmoothHypersurfaces ProjectiveVarieties.B ArtinGaloisNs678

theorem artin_galois_eq_lem_4968 : PolynomialRingsStruct340 → IsSubadditiveTensorNorm → IsAbelianHeightsExistsPred140 → IsAbelianHeightsLePred102 := by
  intro o ga sl
  obtain ⟨B, artinGaloisDef_92, IsMvpolyPolyCardExistsPred10⟩ := o.level
  obtain ⟨B', h_step_hyp_11942, mvpolyPolyDef_182, le⟩ := o.val_fld_3220 B artinGaloisDef_92
  refine ⟨fun σ => B' σ + 1, Computable.succ.comp h_step_hyp_11942, fun σ => ⟨Nat.succ_pos _, ?_⟩⟩
  intro N n d k R J _ _ _ _ _ _ G x y D lin_indep_exists_lem ge fr deriv_norm_integral_le_lem finrankDef_12 gt e he
  have top := IsMvpolyPolyCardExistsPred10 n (B' σ + 1) (((le n).trans (mvpolyPolyDef_182 deriv_norm_integral_le_lem)).trans (Nat.le_succ _)) k R y D (fun a h => IntermediateField.mem_bot.2 (minpoly.degree_eq_one_iff.1
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral)))) gt fr.tb (Matrix.ext fr.dual)
  beta_reduce
  generalize B' σ + 1 = m at top ⊢
  obtain ⟨ρ, r1, ⟨ι₀, r2⟩, matrix_linear_le_lem_238⟩ := ga N n d k R J G x y D lin_indep_exists_lem ge fr
  have on := PolynomialRingsNs1892.on lin_indep_exists_lem.1 ge.1
  obtain ⟨l₀, convexMeasureDef_642⟩ := Function.ne_iff.1 on.1
  have t0 : x l₀ ^ e * (x l₀ ^ (n + 1) * ρ ι₀) ^ m ≠ 0 := mul_ne_zero (pow_ne_zero _ convexMeasureDef_642) (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ convexMeasureDef_642) r2))
  obtain ⟨S, hS⟩ := IsAbsExistsPred204 (f := fun g : {g // GT.Regular2 D m g} => x l₀ ^ e * (x l₀ ^ (n + 1) * ρ ι₀) ^ m * g.1) (fun z => by
      have := witt_subspace_exists_lem_2 (top_le_iff.1 (top.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w ⟨g, g', p, _, q⟩ =>
        q.trans (by rw [show g = 0 from (mul_eq_zero.1 (congrFun z ⟨g, p⟩)).resolve_left t0, zero_div])))) fr.dual
      exact mul_ne_zero t0 one_ne_zero (congrFun z ⟨1, fun O _ _ => ⟨1, isEmptyElim, by simp⟩⟩))
    (top_le_iff.1 (top.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w ⟨g, g', p, p', q⟩ => ⟨⟨g, p⟩, ⟨g', p'⟩, q.trans (mul_div_mul_left _ _ t0).symm⟩))) fr.dual
  have linear_recurrence_eq_lem_486 : ∀ i (u : Fin N × (Fin (N - (n + 1)) → J)) (O : ValuationSubring R) l, Over k O → x l ≠ 0 → (∀ j, x j / x l ∈ O) →
      (x u.1 ^ (n + 1) * ρ u.2) ^ m * (S i).1 / x l ^ (m * ((N - (n + 1)) * (d - 1))) ∈ O := fun i u O l matrix_linear_eventually_lem_124 n0 h => by
    have := mul_mem (pow_mem (pow_mem (h u.1) (n + 1)) m) ((matrix_linear_le_lem_238 m (S i).1).1 (fun O' q => by
      obtain ⟨a, v, w⟩ := (S i).2 O' q.1 q.2
      refine ⟨fun j => v j, fun j => (v j).2, ?_⟩
      rw [w, map_mul, map_pow]
      exact mul_le_mul' (O'.valuation_le_one a) le_rfl) O l u.2 matrix_linear_eventually_lem_124 n0 h)
    rwa [mul_left_comm, ← mul_pow, div_pow, mul_div_assoc', mul_left_comm, div_mul_cancel₀ _ (pow_ne_zero _ n0), div_pow, ← pow_mul', mul_comm (ρ _), ← mul_div_assoc,
      mul_comm (S i).1] at this
  choose h h1 h2 using fun i (u : Fin N × (Fin (N - (n + 1)) → J)) => sl N n d k R J G x y D lin_indep_exists_lem ge fr finrankDef_12 e (m * ((N - (n + 1)) * (d - 1)))
    ((x u.1 ^ (n + 1) * ρ u.2) ^ m * (S i).1) he (fun O l matrix_linear_eventually_lem_124 h => by
      by_cases n0 : x l = 0
      · obtain ⟨l', a, b⟩ := CoreArithmeticNs3954.matrix_linear_mem_of_mvpoly_poly_lem_134 O on.1
        have := linear_recurrence_eq_lem_486 i u O l' matrix_linear_eventually_lem_124 a b
        generalize m * ((N - (n + 1)) * (d - 1)) = s at this ⊢
        rcases s with _ | s
        · rwa [pow_zero] at this ⊢
        · rw [n0, zero_pow s.succ_ne_zero, div_zero]
          exact zero_mem O
      · exact linear_recurrence_eq_lem_486 i u O l matrix_linear_eventually_lem_124 n0 h) u.1
  obtain ⟨p, w, q⟩ := IsConvexMeasureExistsPred2 (fun a => CoreArithmeticNs3954.log_card_sum_le_lem (D a) x) (fun j => on.2 _ (Ideal.subset_span ⟨j, rfl⟩)) convexMeasureDef_642 (h := fun i => h i (l₀, ι₀)) (by
    simpa only [h2, mul_assoc] using hS)
  refine ⟨h, fun i u => ⟨h1 i u, fun u' κ z hz => ?_⟩, p, (l₀, ι₀), w, q⟩
  have log_height_discr_finrank_exists_lem : ∀ ι, (mvpolyPolyMvpolyDef G ι κ).IsHomogeneous ((N - (n + 1)) * (d - 1)) := fun ι => det_eq_of_mvpoly_poly_lem_2 fun i j => (lin_indep_exists_lem.1 (ι i)).pderiv
  obtain ⟨l, n0⟩ := Function.ne_iff.1 hz.1
  obtain ⟨s, t⟩ := (ge.1.2 (core_arithmetic_exists_of_log_surj_lem n m e G (h i) u u' κ) _ ((((isHomogeneous_X_pow _ _).mul (h1 i u)).mul ((log_height_discr_finrank_exists_lem _).pow _)).sub
    (((isHomogeneous_X_pow _ _).mul (h1 i u')).mul ((log_height_discr_finrank_exists_lem _).pow _)))).2 (by
      have := congrArg (· ^ m) (r1 u.2 u'.2 κ)
      simp only [core_arithmetic_exists_of_log_surj_lem, map_sub, map_mul, map_pow, aeval_X, h2, mul_pow] at this ⊢
      linear_combination x u.1 ^ (e + m * (n + 1)) * x u'.1 ^ (e + m * (n + 1)) * (S i).1 * this) l
  have := (Ideal.span_le (I := RingHom.ker (eval z))).2 (Set.range_subset_iff.2 hz.2) t
  rw [RingHom.mem_ker, map_mul, map_pow, eval_X] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ n0)

end ProjectiveVarieties.C
