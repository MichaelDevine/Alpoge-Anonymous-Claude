import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticStruct194
import Proofs.ArtinGalois.SmoothHypersurfacesArtinGaloisMatrix
set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties
namespace ArtinGaloisNs2432

theorem IsMatrixLinearPropPred (coreArithmeticDef_352 : CoreArithmeticStruct302) {s N c d : ℕ} {L : Type} [Field L] {F : PolynomialRingsNs1434 s N L} (h : IdealStruct78 c (mvpoly_poly_log_height_le_lem_8 d F)) (t : ∃ I, (matrixDerivCoeffDef_2 I F).det ≠ 0) :
    ArtinGaloisNs3078 c d ⊤ F := by
  let e : L →+* (⊤ : ValuationSubring L) := (RingHom.id L).codRestrict _ fun _ => ValuationSubring.mem_top _
  have e1 : (⊤ : ValuationSubring L).subtype.comp e = RingHom.id L := RingHom.ext fun _ => rfl
  obtain ⟨j, -, hj⟩ := (coreArithmeticDef_352.mvpoly_poly_log_height_le_lem_8 s N d).1
  have e2 : mvpoly_poly_log_height_le_lem_8 d (map e F) = complexAnalyticDef_134 e (mvpoly_poly_log_height_le_lem_8 d F) := funext fun β => MvPolynomial.ext _ _ fun α => by
    rw [hj, complexAnalyticDef_134, coeff_map, coeff_map, hj]
  have r : ConvexMeasureNs60 c (mvpoly_poly_log_height_le_lem_8 d F) := fun k _ φ x o => by
    obtain ⟨ι, κ, u, -, z⟩ := h k φ x o
    exact ⟨ι, κ, right_ne_zero_of_mul (by rwa [eval₂_mul] at z)⟩
  obtain ⟨I, hI⟩ := t
  refine ⟨map e F, by rw [map_map, e1, map_id], e2 ▸ (((coreArithmeticDef_352.gen N L _ (mvpoly_poly_log_height_le_lem_8 d F)).2.2.2 _ e).2.2.1 c).1 r, I, ?_⟩
  rw [((coreArithmeticDef_352.matrixSumMatrixDef_20 s N L F).2.2.2.2.2.1 _ e).2.2.1 I]
  have u := (Ne.isUnit hI).map e
  rw [RingHom.map_det] at u
  exact u

end ArtinGaloisNs2432
open SmoothHypersurfaces.ArtinGaloisNs96

theorem artin_galois_eq_lem_6272 : CoreArithmeticStruct302 → SmoothHypersurfaces.PolynomialRingsStruct350 → IsMvpolyPolyMatrixExistsPred160 → Base → SmoothHypersurfaces.PolynomialRingsStruct120 → SmoothHypersurfaces.SumStruct32 → IsMatrixExistsPred130 → IsComplexAnalyticExistsPred26 → PolynomialRingsNs368 := by
  intro coreArithmeticDef_352 artin_galois_eq_lem_276 sl poly_prop_of_coeff_lem_4 nd ld ci matrixLinearDef_1370 s' N n d a' b' c₀ θ 𝒞 polynomial_rings_mem_lem_312 k K _ _ _ _ F 𝒯 polynomial_rings_eq_lem_4284 fin mod
  have artin_galois_le_lem_2234 := coreArithmeticDef_352.matrixSumMatrixDef_20 s' N
  haveI : CharZero k := RingHom.charZero (algebraMap k ℂ)
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have contDef_4 := (𝒞.field K _ (algebraMap K (AlgebraicClosure K)) F).2 polynomial_rings_eq_lem_4284
  obtain ⟨p, τ, g1, IsCoreArithmeticLePred400, ind, s1, hD⟩ := poly_prop_of_coeff_lem_4 s' N (N - (n + 1)) d k K F (ArtinGaloisNs2432.IsMatrixLinearPropPred coreArithmeticDef_352 (𝒞.basic _ _ contDef_4).2.1.2.1 (𝒞.basic _ _ contDef_4).2.2)
  obtain ⟨q, g, hs, hO⟩ := matrixLinearDef_1370 s' N (N - (n + 1)) d k K F 𝒯 (𝒞.basic K F polynomial_rings_eq_lem_4284).1 fin mod
  generalize map (algebraMap K (AlgebraicClosure K)) F = coreArithmeticDef_1042 at s1 hD hs hO contDef_4 ⊢
  have alg : ∀ α, IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
      ((matrixSumMatrixDef_20 g1.val coreArithmeticDef_1042).coeff α) := fun α => ((artin_galois_eq_lem_276 k _).1 _ _).2 fun D h => by
    rw [← ((artin_galois_le_lem_2234 _ (matrixSumMatrixDef_20 g1.val coreArithmeticDef_1042)).2.2.2.2.2.2.2.2.2 k D).1 α, (hD D).1 fun a => h _ ⟨a, rfl⟩]
    rfl
  rcases Nat.eq_zero_or_pos p with rfl | p0
  · refine ⟨0, 0, τ, 1, g1, ind, one_ne_zero, alg, fun O _ => ⟨1, ⟨0, Fin.elim0, fun a => a.elim0, fun i => i.elim0,
      fun _ a => a.elim0, fun I => by rw [Matrix.det_isEmpty]⟩, fun i => ?_⟩⟩
    have e : mvpoly_poly_eq_lem τ i = 1 := Fin.cases (motive := fun i => mvpoly_poly_eq_lem τ i = 1) rfl (fun a => a.elim0) i
    rw [e, pow_zero, mul_one, mul_one]
    exact O.one_mem
  have e : ∀ j, matrixSumMatrixDef_20 (g1⁻¹ * g j).val (matrixSumMatrixDef_20 g1.val coreArithmeticDef_1042) = matrixSumMatrixDef_20 (g j).val coreArithmeticDef_1042 := fun j => by
    rw [(artin_galois_le_lem_2234 _ coreArithmeticDef_1042).2.1, ← Units.val_mul, mul_inv_cancel_left]
  obtain ⟨m, s, m0, s0, core⟩ := ci s' N n d a' b' c₀ θ 𝒞 polynomial_rings_mem_lem_312 p k (AlgebraicClosure K) (Fin q) (fun a => algebraMap K _ (τ a)) (matrixSumMatrixDef_20 g1.val coreArithmeticDef_1042)
    (fun j => g1⁻¹ * g j) p0
    (ind.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K)).injective)
    (𝒞.move _ coreArithmeticDef_1042 g1 contDef_4)
    (fun D Y h => (hD D).2 ((sl s' N k _ ⊤ coreArithmeticDef_1042 g1 IsCoreArithmeticLePred400 s1 fun _ => ValuationSubring.mem_top _).2.2 D Y h))
    fun D h => ⟨(hD D).1 h, fun j => by
      obtain ⟨I, hI⟩ := hs j
      have t : IsMvpolyPolyPropPred k ⊤ (matrixSumMatrixDef_20 g1.val coreArithmeticDef_1042) (g1⁻¹ * g j) I :=
        ⟨fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩, by rw [e]; exact hI.2⟩
      exact (sl s' N k _ ⊤ _ _ I t fun _ => ValuationSubring.mem_top _).2.1 D ((hD D).1 h)⟩
  simp only [e, artin_galois_eq_lem_3136] at core
  obtain ⟨r, f, linear_recurrence_eq_lem_96, hn⟩ := nd k K p m τ s m0 s0 ind.ne_zero
  refine ⟨p, r, τ, f, g1, ind, linear_recurrence_eq_lem_96, alg, fun O matrix_linear_eventually_lem_124 => hn O _ ?_⟩
  rintro O' rfl i
  have h_step_hyp_23588 : Over k O' := fun a => by
    rw [IsScalarTower.algebraMap_apply k K (AlgebraicClosure K)]
    exact matrix_linear_eventually_lem_124 a
  obtain ⟨⟨y, M, v1, v2⟩, c2⟩ := core O' h_step_hyp_23588 i
  by_cases hT : ∃ T ∈ 𝒯, T ⊆ O'.comap (algebraMap K (AlgebraicClosure K))
  · obtain ⟨j, good, q', z, hz, hc⟩ := hO O' h_step_hyp_23588 hT
    obtain ⟨α, M', abelianHeightsDef_260, complexAnalyticDef_38⟩ := c2 j good
    choose c c1 matrix_linear_eq_lem_12938 using hc
    refine artin_galois_prop_of_matrix_det_lem_2 z (fun b => c (α b)) M' (fun l => ⟨fun z0 => ?_, fun _ => hz l⟩) (fun b => c1 (α b))
      (fun D b => (complexAnalyticDef_38 D b).trans (matrix_linear_eq_lem_12938 (α b) D)) abelianHeightsDef_260
    have h := hz l
    rw [z0, map_zero] at h
    exact zero_ne_one h
  · choose q' z c c1 matrix_linear_eq_lem_12938 using fun b => ld k K O' (y b) h_step_hyp_23588
    refine artin_galois_prop_of_matrix_det_lem_2 (ι := Σ b, Fin (q' b)) (fun x => z x.1 x.2) (fun b x => if x.1 = b then c x.1 x.2 else 0) M
      (fun x => ⟨(c1 x.1 x.2).1, fun h => absurd h hT⟩) (fun b x => ?_)
      (fun D b => ((v2 D b).trans (matrix_linear_eq_lem_12938 b D)).trans (artin_galois_eq_of_sum_lem_26 c
        (fun b l => D (algebraMap K _ (z b l)) / algebraMap K _ (z b l)) b)) v1
    split_ifs
    · exact (c1 x.1 x.2).2
    · exact O'.zero_mem

end ProjectiveVarieties
