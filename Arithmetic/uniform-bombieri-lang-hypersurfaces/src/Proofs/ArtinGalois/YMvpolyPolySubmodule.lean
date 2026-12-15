import Proofs.PolynomialRings.YArtinGaloisNs2734
import Proofs.PolynomialRings.WMvpolyPolyTot
import Proofs.PolynomialRings.YFieldsConvexMeasureMem
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.ArtinGaloisNs740.Y
open MvPolynomial IntermediateField Set GT
open DynamicalSetting (ArtinGaloisStruct462)
open ArtinGaloisNs3042 (polyIdealPrimeDef)
open MatrixLinearNs2212 (PolynomialRingsNs8 CoreArithmeticNs930 ArtinGaloisNs164 U core_arithmetic_le_lem_1462)
open UniformPoints2.Y (matrix_norm_sum_eq_lem)
open Fintype (card)
theorem mvpoly_poly_submodule_iff_lem_2 (artin_galois_prop_lem_222 : UniformPoints2.Y.IsPolynomialRingsExistsPred176) (polynomial_rings_eq_lem_2708 : UniformPoints2.Y.IsMvpolyPolyCoeffIffPred6) (lw : UniformPoints2.Y.CoreArithmeticNs1734) (sub : UniformBounds.IsMatrixLinearEqPred912) (down : UniformBounds.MatrixLinearNs2428) (sum_iff_lem_44 : UniformBounds.MatrixLinearStruct144) (matrix_linear_eq_of_mvpoly_poly_lem_274 : MatrixLinearNs2212.IsMvpolyPolyDerivIffPred2) (matrixMatrixDef_114 : MatrixLinearNs2212.MatrixLinearNs502) (matrix_linear_mem_of_mvpoly_poly_lem_134 : MatrixLinearNs2212.IsFinrankExistsPred134)
    (h_step_hyp_45510 : MatrixLinearNs2212.IsMvpolyPolyIdealExistsPred58) : UniformPoints2.Y.IsMvpolyPolyExistsPred76 := by
  intro val_iff_lem_160 wp
  obtain ⟨C₁, b₁, h₁⟩ := artin_galois_prop_lem_222 val_iff_lem_160 wp
  obtain ⟨C₂, b₂, h₂⟩ := polynomial_rings_eq_lem_2708 val_iff_lem_160
  obtain ⟨C₃, b₃, h₃⟩ := lw
  obtain ⟨G₀, G₂, h_step_hyp_58272, hg⟩ := core_arithmetic_lt_lem_330 UniformPoints2.PolynomialRingsNs1966.W.polynomial_rings_le_lem_1670 b₁ b₂ b₃
  refine ⟨fun s => U 71 (h_step_hyp_58272 s), fun s => (hg s).2.2.2, fun s K ι _ _ _ _ _ N T η cd hT matrix_linear_le_lem_2338 dom => ?_⟩
  obtain ⟨n, hn, ξ, m, gen, W, le, CoreArithmeticNs2152, gt⟩ := h₁ s K ι N T η cd hT matrix_linear_le_lem_2338 dom
  obtain ⟨e0, e2, matrix_linear_eq_lem_662, -⟩ := hg s
  beta_reduce
  generalize G₀ s = g₀ at e0 e2
  generalize G₂ s = g₂ at e2 matrix_linear_eq_lem_662
  generalize h_step_hyp_58272 s = g₄ at matrix_linear_eq_lem_662
  have l1 := core_arithmetic_le_lem_1462 25 g₀
  have sqrtNormIntegralDef := core_arithmetic_le_lem_1462 1 (C₂ (U 25 g₀) + U 25 g₀)
  have core_arithmetic_le_lem_1308 := core_arithmetic_le_lem_1462 35 g₂
  have core_arithmetic_le_lem_2090 := core_arithmetic_le_lem_1462 71 g₄
  have h_card_hyp_20 : card (ι ⊕ Fin n × Fin N) ≤ s + C₁ s * s := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have := Nat.mul_le_mul hn (show N ≤ s by omega)
    omega
  have c0 : card Empty = 0 := Fintype.card_empty
  have val_fld_852 := Fintype.card_fin (card (ι ⊕ Fin n × Fin N) + 1)
  have c1 := Fintype.card_sum (α := ι ⊕ Fin n × Fin N) (β := Fin (card (ι ⊕ Fin n × Fin N) + 1))
  obtain ⟨I, combinatoricsGraphDef_556⟩ : ∃ I : Ideal (MvPolynomial (ι ⊕ Fin n × Fin N) ArtinGaloisStruct462),
    I = Ideal.span (rename Sum.inl '' {A ∈ polyIdealPrimeDef ArtinGaloisStruct462 η | PolynomialRingsNs8 s A} ∪ ⋃ i, rename (Sum.map id fun l => (i, l)) '' T) := ⟨_, rfl⟩
  have hI : ArtinGaloisNs164 g₀ I := MatrixLinearNs2212.ArtinGaloisNs164.convexMeasureDef_16 combinatoricsGraphDef_556 (by
    rintro _ (⟨A, a, rfl⟩ | h)
    · exact (a.2.mono (by omega)).core_arithmetic_eq_lem_22754 (by omega) Sum.inl_injective
    · obtain ⟨i, A, a, rfl⟩ := mem_iUnion.1 h
      exact ((hT A a).mono (by omega)).core_arithmetic_eq_lem_22754 (by omega) (Sum.map_injective.2 ⟨Function.injective_id, fun _ _ e => congrArg Prod.snd e⟩))
  have ev : ∀ (M : Type) [Field M] [Algebra ArtinGaloisStruct462 M] (κ : ι → M) (x : Fin n × Fin N → M) i (A : MvPolynomial (ι ⊕ Fin N) ArtinGaloisStruct462),
      aeval (Sum.elim κ x) (rename (Sum.map id fun l => (i, l)) A) = aeval (Sum.elim κ fun l => x (i, l)) A := fun M _ _ κ x i A => by
    rw [aeval_rename, Sum.elim_comp_map]
    rfl
  have linear_recurrence_eq_lem_486 : ∀ (M : Type) [Field M] [Algebra ArtinGaloisStruct462 M] (κ : ι → M) (x : Fin n × Fin N → M), polyIdealPrimeDef ArtinGaloisStruct462 η ≤ polyIdealPrimeDef ArtinGaloisStruct462 κ → (∀ i, (fun l => x (i, l)) ∈ matrix_norm_sum_eq_lem T κ) →
      I ≤ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim κ x) := fun M _ _ κ x u v => combinatoricsGraphDef_556.le.trans (Ideal.span_le.2 (by
    rintro _ (⟨A, a, rfl⟩ | h)
    · exact (aeval_rename _ _ A).trans (u a.1)
    · obtain ⟨i, A, a, rfl⟩ := mem_iUnion.1 h
      exact (ev M κ x i A).trans (v i A a)))
  have mp := nat_deg_val_ne_zero_lem matrix_linear_mem_of_mvpoly_poly_lem_134 (linear_recurrence_eq_lem_486 K η ξ le_rfl m) (fun A a => matrix_linear_le_lem_2338.2.le (J := I.comap (rename Sum.inl : _ →ₐ[ArtinGaloisStruct462] _)) (fun A a p => combinatoricsGraphDef_556.ge (Ideal.subset_span (.inl ⟨A, ⟨a, p⟩, rfl⟩))) a)
    fun x h => gen x fun i A a => (ev K η x i A).symm.trans (h (combinatoricsGraphDef_556.ge (Ideal.subset_span (.inr (mem_iUnion.2 ⟨i, A, a, rfl⟩)))))
  obtain ⟨K₀, _, _, z, i, u, IsPolynomialRingsIffPred36, top, u0⟩ := absDef_30 _ le CoreArithmeticNs2152
  rw [← IsPolynomialRingsIffPred36] at mp
  obtain ⟨L, _, _, _, _, j, polynomial_rings_eq_lem_3548, mvpolyPolySuppDef_90⟩ := up K sum_iff_lem_44 (K := K₀) (by
    have := fg_adjoin_of_finite (F := ArtinGaloisStruct462) (finite_range z)
    rwa [top] at this)
  have ids := (h_step_hyp_45510 K (ι ⊕ Fin n × Fin N) Empty g₀ (by omega)).2.1 I hI _ mp
  have e := Fintype.equivFin (ι ⊕ Fin n × Fin N)
  have IsConvexMeasureExistsPred54 := UniformBounds.ArtinGaloisNs2750.finrank_det_le_of_submodule_matrix_lem (F := K) sub (j.comp i) gt
  obtain ⟨a, ha, a0, hW⟩ := h₂ (U 25 g₀) K Empty _ (rename (Sum.inr ∘ e) '' {A ∈ polyIdealPrimeDef ArtinGaloisStruct462 z | PolynomialRingsNs8 (U 25 g₀) A}) Empty.elim (by omega)
    (by
      rintro _ ⟨A, a, rfl⟩
      exact a.2.core_arithmetic_eq_lem_22754 (by omega) (Sum.inr_injective.comp e.injective)) L (j ∘ (z ∘ e.symm))
    (fun P => (mvpolyPolySuppDef_90 _ _ P).trans (forall_congr' fun x => imp_congr_left ⟨fun h => by
      rintro _ ⟨A, a, rfl⟩
      have := ideal_mem_lem_218 h e
      rw [Function.comp_assoc, e.symm_comp_self] at this
      exact (aeval_rename _ _ A).trans (this a.1), fun h => by
      have := ideal_mem_lem_218 (ids.le (J := polyIdealPrimeDef ArtinGaloisStruct462 (x ∘ e)) fun A a p => (aeval_rename (Sum.inr ∘ e) (Sum.elim Empty.elim x) A).symm.trans (h _ ⟨A, ⟨a, p⟩, rfl⟩)) e.symm
      rwa [Function.comp_assoc x, e.self_comp_symm] at this⟩)) (adjoin K (range (j.comp i)))
    (by
      rw [range_comp j, e.symm.surjective.range_comp, ← UniformBounds.ArtinGaloisNs2208.artin_galois_mem_lem_1370, top]
      exact adjoin.mono _ _ _ (range_subset_iff.2 fun a => ⟨i a, mem_top, rfl⟩)) IsConvexMeasureExistsPred54
  choose b hb artin_galois_le_lem_2990 using fun o => lift (g := g₂) ((ha o).1.trans (by omega)) fun α => by
    obtain ⟨P, p, r, a', r'⟩ := (ha o).2 α
    obtain ⟨c, v, e⟩ := matrix_linear_exists_of_poly_lem matrix_linear_eq_of_mvpoly_poly_lem_274 (g := C₂ (U 25 g₀) + U 25 g₀) (by omega) (p.mono (by omega)) r r'
    exact ⟨c, v.mono e2, e⟩
  have matrix_linear_eq_lem_13958 : ∀ o, aeval (j ∘ (z ∘ e.symm)) (a o) = j (aeval z (rename e.symm (b o))) := fun o => by rw [← artin_galois_le_lem_2990, witt_subspace_eq_lem_746, aeval_rename]
  have hb' : ∀ o, PolynomialRingsNs8 g₂ (rename e.symm (b o)) := fun o => (hb o).core_arithmetic_eq_lem_22754 (by omega) e.symm.injective
  have matrix_linear_eq_lem_4104 : aeval z (rename e.symm (b none)) ≠ 0 := fun h => a0 (by rw [matrix_linear_eq_lem_13958, h, map_zero])
  obtain ⟨w, hw, hW'⟩ : ∃ w : Fin (card (ι ⊕ Fin n × Fin N) + 1) → K₀, (∀ l, aeval z (rename e.symm (b none)) * w l = aeval z (rename e.symm (b (some l)))) ∧
      adjoin K (range (j.comp i)) = adjoin K (range (j ∘ w)) :=
    ⟨fun l => aeval z (rename e.symm (b (some l))) / aeval z (rename e.symm (b none)), fun l => mul_div_cancel₀ _ matrix_linear_eq_lem_4104,
      hW.trans (congrArg (fun v => adjoin K (range v)) (funext fun l => by rw [matrix_linear_eq_lem_13958, matrix_linear_eq_lem_13958, Function.comp_apply, map_div₀]))⟩
  rw [hW'] at IsConvexMeasureExistsPred54
  obtain ⟨convexMeasureDef_860, polynomial_rings_lt_lem_158⟩ := abs_le_of_sum_lem down j polynomial_rings_eq_lem_3548 w IsConvexMeasureExistsPred54 u0 (hW'.le (subset_adjoin _ _ ⟨u, rfl⟩))
  obtain ⟨Q, q0, hQ, polynomialRingsDef_1212⟩ := h₃ (U 35 g₂) K₀ _ w ((h_step_hyp_45510 K₀ _ _ g₂ (by omega)).1 z w ⟨by omega, ids.mono (by omega)⟩ fun l => ⟨_, _, hb' _, hb' _, matrix_linear_eq_lem_4104, hw l⟩) convexMeasureDef_860 polynomial_rings_lt_lem_158
  obtain ⟨P, p0, hP, coreArithmeticDef_2466⟩ := fin matrixMatrixDef_114 h_step_hyp_45510 (g := g₄) (by omega) (by omega) (hI.mono (by omega)) mp (fun o => (hb' o).mono (by omega)) matrix_linear_eq_lem_4104 hw q0 (hQ.mono (by omega))
    (ArtinGaloisNs2964.ArtinGaloisNs220 (U 35 g₂)) (fun o α => (((hb' o).2 α).mono core_arithmetic_le_lem_1308).convex_measure_mem_lem_12) polynomialRingsDef_1212
  refine ⟨n, by omega, P, hP, ⟨ξ, m, fun h => p0 (IsPolynomialRingsIffPred36.ge h)⟩, fun κ x c v => coreArithmeticDef_2466 _ (fun o => SubfieldClass.ratCast_mem _ _) ?_⟩
  have := linear_recurrence_eq_lem_486 ArtinGaloisStruct462 (fun i => (κ i : ArtinGaloisStruct462)) (fun i => (x i : ArtinGaloisStruct462)) c v
  convert this using 2
  ext o
  cases o <;> rfl
end UniformPoints2.ArtinGaloisNs740.Y
