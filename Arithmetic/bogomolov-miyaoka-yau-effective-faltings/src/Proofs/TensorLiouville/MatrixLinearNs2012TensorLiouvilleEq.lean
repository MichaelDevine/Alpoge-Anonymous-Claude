import Proofs.ArtinGalois.MatrixLinearNs2012MatrixLinearExists

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
open ArtinGaloisNs1868.V Module Filter WithZero
open SmoothCurve SmoothCurve.AbelianHeightsStateNs SchemesCurvesNs522
open scoped Classical
open ArtinGaloisNs726

theorem tensor_liouville_eq_lem_592 (h : WittSubspaceStruct110) : MatrixLinearNs2012.WittSubspaceNs360 := by
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hc _ _ _ _ g hg M hM
  have := hM.fn
  choose π val using polynomial_rings_eq_lem_5426 h.IsAbsExistsPred204 he hl hc hg hM
  have reg : ∀ P (z : M) w, z = ℓ w → ((π P).1 z ≤ 1 ↔ ∀ᶠ k in 𝒰, (P k).1 (w k) ≤ 1) := fun P z w => val P z w 0
  have surj : Function.Surjective π := fun Q => by
    obtain ⟨R, r1, r2⟩ := h.val_fld_5522 𝒰 E L K Ω e ℓ he hl hc inferInstance inferInstance M hM.fn
      Q.1.valuationSubring fun a => abs_le_lem_1042 Q a
    have ex : ∀ k, ∃ P : CoreArithmeticNs226 (E k) (L k), R k ≠ ⊤ → ∀ f, f ∈ R k ↔ P.1 f ≤ 1 := fun k => by
      by_cases c : R k = ⊤
      · exact ⟨Classical.arbitrary _, fun a => (a c).elim⟩
      · exact (coeff_exists_of_nat_deg_lem_2 (R k) c (r1 k)).imp fun _ a _ => a
    choose P hP using ex
    obtain ⟨u, hu⟩ := hl.1 (Q.u⁻¹ : M)
    have ne : ∀ᶠ k in 𝒰, u k ∉ R k := Ultrafilter.eventually_not.2 fun a => by
      have := r2 _ _ hu.symm a
      rw [Valuation.mem_valuationSubring_iff, map_inv₀, artin_galois_ne_zero_lem_522, ← exp_neg, ← exp_zero, exp_le_exp] at this
      omega
    refine ⟨P, artin_galois_ne_zero_lem_516 fun z a => ?_⟩
    obtain ⟨w, hw⟩ := hl.1 z
    exact r2 z w hw.symm ((ne.and ((reg P z w hw.symm).1 a)).mono fun k c =>
      (hP k (fun t => c.1 (t ▸ trivial)) _).2 c.2)
  have inj : ∀ P P', π P = π P' ↔ ∀ᶠ k in 𝒰, P k = P' k := fun P P' => by
    refine ⟨fun a => by_contra fun c => ?_, fun a => artin_galois_ne_zero_lem_516 fun z b => ?_⟩
    · choose b mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using fun k => matrix_linear_exists_lem_1142 h.IsAbsExistsPred204 (P k) (n := 2 * g + 1) (by rw [hg]; omega)
      have := (reg P' ⟨_, artin_galois_mem_lem_1394 hM mvpoly_poly_eq_lem_1986⟩ b rfl).2 ((Ultrafilter.eventually_not.2 c).mono fun k d => by
        simpa [Finsupp.single_eq_of_ne' d] using artin_galois_iff_lem_392.1 (mvpoly_poly_eq_lem_1986 k) (P' k))
      obtain ⟨k, d⟩ := ((reg P _ b rfl).1 (a ▸ this)).exists
      rw [polynomial_rings_eq_lem_4406, ← exp_zero, exp_le_exp] at d
      omega
    · obtain ⟨w, hw⟩ := hl.1 z
      exact (reg P' z w hw.symm).2 ((a.and ((reg P z w hw.symm).1 b)).mono fun k c => c.1 ▸ c.2)
  refine ⟨π, surj, inj, val, fun P z w hz => ?_, fun P z w n hz => ?_⟩
  · by_cases c : (π P).1 z ≤ 1
    · refine CoreArithmeticNs226.mvpoly_poly_eq_lem_994 _ (MatrixLinearNs398.val_lt_of_irred_lem.2 ((val P _ (w - fun k => algebraMap _ _ ((P k).ev (w k))) _ ?_).2
        (((reg P z w hz).1 c).mono fun k a => MatrixLinearNs398.val_lt_of_irred_lem.1 ((P k).schemes_curves_le_lem_178 a))))
      rw [map_sub, ← hc, ← hz]
      rfl
    · rw [CoreArithmeticNs226.artin_galois_iff_lem_592 _ (not_le.1 c), eq_comm, he.2]
      exact (Ultrafilter.eventually_not.2 fun a => c ((reg P z w hz).2 a)).mono fun k a => CoreArithmeticNs226.artin_galois_iff_lem_592 _ (not_le.1 a)
  · have key : ∀ P', (π P').1 z ≤ exp ((n • IsConvexMeasureExistsPred2 (π P)) (π P')) ↔
        ∀ᶠ k in 𝒰, (P' k).1 (w k) ≤ exp ((n • IsConvexMeasureExistsPred2 (P k)) (P' k)) := fun P' => by
      refine (val P' z w _ hz).trans (eventually_congr ?_)
      by_cases c : π P = π P'
      · exact ((inj _ _).1 c).mono fun k a => by simp [c, a]
      · exact (Ultrafilter.eventually_not.2 fun a => c ((inj _ _).2 a)).mono fun k a => by
          simp [Finsupp.single_eq_of_ne' c, Finsupp.single_eq_of_ne' a]
    refine ⟨fun a => ?_, fun a => artin_galois_iff_lem_392.2 fun Q => ?_⟩
    · have ex : ∀ k, ∃ P' : CoreArithmeticNs226 (E k) (L k), P'.1 (w k) ≤ exp ((n • IsConvexMeasureExistsPred2 (P k)) P') → w k ∈ matrixDef_200 (n • IsConvexMeasureExistsPred2 (P k)) :=
        fun k => by
          by_cases c : w k ∈ matrixDef_200 (n • IsConvexMeasureExistsPred2 (P k))
          · exact ⟨P k, fun _ => c⟩
          · exact (not_forall.1 (mt artin_galois_iff_lem_392.2 c)).imp fun _ b d => (b d).elim
      choose P' hP' using ex
      exact ((key P').1 (artin_galois_iff_lem_392.1 a _)).mono hP'
    · obtain ⟨P', rfl⟩ := surj Q
      exact (key P').2 (a.mono fun k b => artin_galois_iff_lem_392.1 b _)

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
