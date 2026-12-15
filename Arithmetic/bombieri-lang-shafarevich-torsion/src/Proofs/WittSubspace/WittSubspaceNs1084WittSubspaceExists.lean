module
public import Proofs.WittSubspace.CoreArithmeticNs190ProdExistsFin

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs1084
open AbcStatement NumberField MvPolynomial Arithmetic2.V.WittSubspaceNs1084.CoreArithmeticNs190

theorem witt_subspace_exists_lem_38 : IsInfPlaceExistsPred := by
  classical
  intro P m k N f hf C
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hf (funext h)
  obtain ⟨j₀, prop_fld_236⟩ := P.proper
  obtain ⟨Lr, hLr⟩ := InfPlaceMvpolyPolyStruct C.r
  obtain ⟨PolynomialRingsNs2010, hLc⟩ := InfPlaceMvpolyPolyStruct fun q : Fin C.convexMeasureDef_460 × Fin N × Fin C.sum_eq_lem_2612 => C.c q.1 q.2.1 q.2.2
  let e := (Fintype.equivFin
    {q : Fin C.convexMeasureDef_460 × Fin C.sum_eq_lem_2612 × Fin m // P.matrixDetDef_90 (C.u q.1 q.2.1 q.2.2) ≠ 0}).symm
  let gen : (Fin (P.M + 1) ⊕ Fin (P.M + 1)) ⊕ (Fin N ⊕ Bool) ⊕
      ((Fin C.convexMeasureDef_460 × Fin C.sum_eq_lem_2612 × Fin m) ⊕ (Fin C.convexMeasureDef_460 × Fin C.sum_eq_lem_2612 × Fin m)) ⊕
      ((Fin C.convexMeasureDef_460 × Fin C.sum_eq_lem_2612 × Fin m × Fin P.n) ⊕ (Fin C.convexMeasureDef_460 × Fin C.sum_eq_lem_2612 × Fin m × Fin P.n)) → P.K :=
    Sum.elim (Sum.elim P.x fun b => (P.x b)⁻¹) <|
      Sum.elim (Sum.elim f fun c => bif c then (f i₀)⁻¹ else (aeval P.x (P.g j₀))⁻¹) <|
        Sum.elim
          (Sum.elim (fun q => P.matrixDetDef_90 (C.u q.1 q.2.1 q.2.2))
            fun q => (P.matrixDetDef_90 (C.u q.1 q.2.1 q.2.2))⁻¹)
          (Sum.elim (fun q => C.u q.1 q.2.1 q.2.2.1 q.2.2.2) fun q => (C.u q.1 q.2.1 q.2.2.1 q.2.2.2)⁻¹)
  refine ⟨_, C.den * (C.convexMeasureDef_460 * C.sum_eq_lem_2612 * Lr * PolynomialRingsNs2010 + 1), fun a => C.u (e a).1.1 (e a).1.2.1 (e a).1.2.2,
    Finset.univ.image gen, Nat.mul_pos C.den_pos (Nat.succ_pos _), fun a i => (C.unit _ _ _ i).1,
    fun a => (e a).2, ?_⟩
  intro F _ _ z hG
  have mem : ∀ q, gen q ∈ z.A := fun q => hG _ (Finset.mem_image_of_mem gen (Finset.mem_univ q))
  have hx : ∀ b, P.x b ∈ z.A := fun b => mem (.inl (.inl b))
  have hxi : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => mem (.inl (.inr b))
  have hf : ∀ i, f i ∈ z.A := fun i => mem (.inr (.inl (.inl i)))
  have hfi : (f i₀)⁻¹ ∈ z.A := mem (.inr (.inl (.inr true)))
  have hgi : (aeval P.x (P.g j₀))⁻¹ ∈ z.A := mem (.inr (.inl (.inr false)))
  have matrix_eq_zero_lem_168 : ∀ t a l, P.matrixDetDef_90 (C.u t a l) ∈ z.A := fun t a l => mem (.inr (.inr (.inl (.inl (t, a, l)))))
  have hJi : ∀ t a l, (P.matrixDetDef_90 (C.u t a l))⁻¹ ∈ z.A :=
    fun t a l => mem (.inr (.inr (.inl (.inr (t, a, l)))))
  have hu : ∀ t a l i, C.u t a l i ∈ z.A := fun t a l i => mem (.inr (.inr (.inr (.inl (t, a, l, i)))))
  have hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A := fun t a l i => mem (.inr (.inr (.inr (.inr (t, a, l, i)))))
  have hy : z.val (f i₀) ≠ 0 := (abs_ne_zero_lem z (hf i₀) hfi hi₀).2
  choose artinGaloisDef_74 polynomial_rings_le_lem_80 constantH hbF huF using fun w : FinitePlace F =>
    prod_exists_of_fin_place_lem P C z hx hxi hf matrix_eq_zero_lem_168 hu hui hy (R := C.den * (C.convexMeasureDef_460 * C.sum_eq_lem_2612 * Lr * PolynomialRingsNs2010 + 1))
      (Dvd.intro _ rfl) w
  choose core_arithmetic_eq_lem_5630 aI h_exists_hyp_126 h_eq_hyp_5670 using fun w : InfinitePlace F =>
    witt_subspace_exists_of_inf_place_lem P C z hx hxi hf matrix_eq_zero_lem_168 hy (R := C.den * (C.convexMeasureDef_460 * C.sum_eq_lem_2612 * Lr * PolynomialRingsNs2010 + 1)) w
      (fun t ξ hξ => hLr t F w ξ hξ) (fun t i a ξ hξ => hLc (t, i, a) F w ξ hξ)
      (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ C.den_pos))
  refine ⟨fun h => hy (congrFun h i₀), fun a => (abs_ne_zero_lem z (matrix_eq_zero_lem_168 _ _ _) (hJi _ _ _) (e a).2).2,
    fun a i => (abs_ne_zero_lem z (hu _ _ _ _) (hui _ _ _ _) (C.unit _ _ _ i).1).2, ⟨j₀, ?_⟩,
    fun l w => e.symm ⟨(core_arithmetic_eq_lem_5630 w, aI w, l), h_exists_hyp_126 w l⟩, fun l w => e.symm ⟨(artinGaloisDef_74 w, polynomial_rings_le_lem_80 w, l), constantH w l⟩, ?_, ?_, ?_⟩
  · rw [← (mvpoly_poly_mem_lem_304 z P.x hx (P.g j₀)).2]
    exact (abs_ne_zero_lem z (mvpoly_poly_mem_lem_304 z P.x hx (P.g j₀)).1 hgi prop_fld_236).2
  · intro w i
    simpa only [Equiv.apply_symm_apply] using h_eq_hyp_5670 w i
  · intro w i
    simpa only [Equiv.apply_symm_apply] using hbF w i
  · intro w hR hM l i
    simpa only [Equiv.apply_symm_apply] using huF w hR hM l i

end Arithmetic2.V.WittSubspaceNs1084
