import Proofs.ArtinGalois.ArtinGaloisNs2CoreArithmeticPred12
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module Arithmetic2.CoreArithmeticNs3662 IntermediateField

namespace ArtinGaloisNs8

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem artin_galois_ne_lem_124 (X : Frame Ω F) (c : Ω) : X.x ≠ algebraMap Ω F c := fun h => by
  have := X.hD
  rw [h, Derivation.map_algebraMap] at this
  exact zero_ne_one this

theorem artin_galois_eq_lem_7170 [IsAlgClosed Ω] (X : Frame Ω F) : Transcendental Ω X.x := fun h => by
  have := isAlgebraic_adjoin_simple h.isIntegral
  obtain ⟨c, hc⟩ := adjoin_simple_eq_bot_iff.1 (eq_bot_of_isAlgClosed_of_isAlgebraic Ω⟮X.x⟯)
  exact artin_galois_ne_lem_124 X c hc.symm

theorem matrix_linear_mem_of_mvpoly_poly_lem {K : Type} [Field K] [Algebra Ω K] [Algebra F K] [IsScalarTower Ω F K] (x : F)
    (a : Ω⟮x⟯) : algebraMap F K a ∈ Ω⟮algebraMap F K x⟯ := by
  have h : (Ω⟮x⟯).map (IsScalarTower.toAlgHom Ω F K) = Ω⟮algebraMap F K x⟯ := by
    rw [adjoin_map, Set.image_singleton]
    rfl
  exact h ▸ (mem_map _).2 ⟨a, a.2, rfl⟩

theorem artin_galois_prop_lem_990 {K : Type} [Field K] [Algebra Ω K] [Algebra F K] [IsScalarTower Ω F K]
    [Algebra.IsAlgebraic F K] (x : F) [FiniteDimensional Ω⟮x⟯ F] :
    Algebra.IsAlgebraic Ω⟮algebraMap F K x⟯ K := by
  have := Algebra.IsAlgebraic.trans Ω⟮x⟯ F K
  let φ : Ω⟮x⟯ →+* Ω⟮algebraMap F K x⟯ :=
    (algebraMap Ω⟮x⟯ K).codRestrict Ω⟮algebraMap F K x⟯ (matrix_linear_mem_of_mvpoly_poly_lem x)
  refine ⟨fun z => ?_⟩
  simpa using (Algebra.IsAlgebraic.isAlgebraic (R := Ω⟮x⟯) z).ringHom_of_comp_eq φ (RingHom.id K)
    φ.injective (by ext; rfl)

end ArtinGaloisNs8

open ArtinGaloisNs8 in
theorem artin_galois_eq_lem_1844 : IsMatrixLinearEqPred890 := by
  intro k L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE
  have : IsAlgClosed Ω := MatrixLinearNs232.val_fld_182 (k := Ω) (F := F)
  have : CharZero Ω := MatrixLinearNs232.val_fld_5046 (k := Ω) (F := F)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  obtain ⟨hfin, -⟩ := k.polynomial_rings_mem_of_has_deriv_deriv_lem.artinGaloisDef_748 Ω F E.X.x (artin_galois_ne_lem_124 E.X)
  refine ⟨⟨inferInstance, inferInstance, inferInstance,
    (transcendental_algebraMap_iff (algebraMap F (AlgebraicClosure F)).injective).2 (artin_galois_eq_lem_7170 E.X),
    artin_galois_prop_lem_990 E.X.x⟩, finrank_pos, ?_⟩
  obtain ⟨A, hA, -⟩ := k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_6060 F (AlgebraicClosure F) E.a
  obtain ⟨A', hA', -⟩ := k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_6060 F (AlgebraicClosure F) (E.X.D.restrictScalars ℤ)
  obtain ⟨d, core_arithmetic_eq_lem_3242, h_finrank_le_hyp_120, hlift⟩ := hE.lift
  have hA' : ∀ f, A' (algebraMap F _ f) = algebraMap F _ (E.X.D f) := hA'
  refine ⟨A, A', ⟨fun c => ?_, ?_, fun c => ?_, ?_⟩, fun f => ⟨hA f, hA' f⟩⟩
  · rw [IsAbelianHeightsLePred24, IsScalarTower.algebraMap_apply Ω F, hA, hlift, h_finrank_le_hyp_120, map_zero, map_zero]
  · rw [IsScalarTower.algebraMap_apply Ω F, hA, hlift, core_arithmetic_eq_lem_3242, map_one, map_one]
  · rw [IsScalarTower.algebraMap_apply Ω F, hA', Derivation.map_algebraMap, map_zero]
  · rw [hA', E.X.hD, map_one]

end Arithmetic2.Parshin.ArtinGaloisNs2
