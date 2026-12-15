import Proofs.MatrixLinear.ArtinGaloisNs2656MatrixLinearMem
import Proofs.PolynomialRings.PolynomialRingsCountNsCountAbs564
import Proofs.ArtinGalois.PolynomialRingsNs480Size

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.PolynomialRingsNs480
open MvPolynomial Set IntermediateField GT UniformBounds.PolynomialRingsCountNs
open DynamicalSetting (ArtinGaloisStruct462)

theorem polynomial_rings_prop_lem_952 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (core_arithmetic_eq_lem_20596 : UniformBounds.IsArtinGaloisEqPred2246) (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8) {K F R L : Type} [Field K] [CharZero K] [Field F] [CharZero F] [Field R] [Field L] [Algebra K F] [Algebra K R] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] [Algebra.IsAlgebraic K F] (j : R →ₐ[K] L) (ge : UniformBounds.CoreArithmeticNs184 K R) (fr : UniformBounds.WittSubspaceNs64 F j) {n m δ : ℕ} {z : Fin n → R}
    {D : Fin n → Derivation K R R} (b : IsTranscendenceBasis K z) (du : (Matrix.of fun i j => D i (z j)) = 1) (m0 : 0 < m) (le : m ≤ δ) {s : R} {w : Fin (n + 1) → R} (s0 : s ≠ 0)
    (hs : Regular2 D m s) (hw : ∀ i, Regular2 D m (s * w i)) (top : adjoin K (range w) = ⊤) : CoreArithmeticNs172 δ F L := by
  have submoduleDef_184 := up j fr.1 top
  have f : (⊤ : IntermediateField F L).FG := submoduleDef_184 ▸ fg_adjoin_of_finite (finite_range _)
  obtain ⟨D', polynomial_rings_iff_lem_218, -⟩ := (matrixLinearDef_1116 F L f _ (j ∘ z) (ArtinGaloisStruct2 j b fr.2)).1
  have e := core_arithmetic_eq_lem_20596 K F L R j ge fr _ z D D' m ⟨top ▸ fg_adjoin_of_finite (finite_range _), b, fun a c => (Matrix.ext_iff.2 du a c).trans Matrix.one_apply⟩ polynomial_rings_iff_lem_218
  have mem : ∀ g, Regular2 D m g → j g ∈ UniformBounds.CombinatoricsGraphNs470 D' m := fun g h => e.ge (Submodule.subset_span ⟨g, ArtinGaloisNs2656.matrix_linear_mem_lem_1912 h, rfl⟩)
  have ideal_zmod_eventually_lem : j s ≠ 0 := (map_ne_zero j).2 s0
  obtain ⟨n', z', D'', m', g, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := ArtinGaloisNs2656.core_arithmetic_eq_of_matrix_lem_476 m0 ((matrix_linear_eq_lem_10882 F L f _ _ D' polynomial_rings_iff_lem_218 m).2.2.2.1.2 ⟨(Submodule.ne_bot_iff _).2 ⟨_, mem s hs, ideal_zmod_eventually_lem⟩,
    polynomial_rings_eq_lem_6022 (top_le_iff.1 (submoduleDef_184.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨_, mem _ (hw i), _, mem s hs, by
      rw [map_mul, mul_div_cancel_left₀ _ ideal_zmod_eventually_lem, Function.comp_apply]⟩))))⟩)
  exact ⟨n', z', D'', m', g, a1, a2, a3, polynomial_rings_le_lem_1128.trans le, polynomial_rings_le_lem_1056⟩

theorem polynomial_rings_eq_lem_5384 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (sum_iff_lem_44 : UniformBounds.MatrixLinearStruct144) (core_arithmetic_eq_lem_20596 : UniformBounds.IsArtinGaloisEqPred2246) (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8) : UniformPoints2.IsArtinGaloisEqPred2012 := by
  rintro ⟨G, cG, un⟩
  obtain ⟨δ, h_le_hyp_6906, hδ⟩ := size
  refine ⟨_, mvpoly_poly_eq_lem cG h_le_hyp_6906, fun σ n hn m hm K R _ _ _ _ z D r ψ hd ge b du core_arithmetic_eq_lem_15176 hψ ht => ⟨_, le_rfl, ?_⟩⟩
  obtain ⟨d1, d2⟩ := hδ σ n m hn.2 hm.1 hm.2
  have h_le_hyp_2210 : n + 1 ≤ δ σ := (Nat.succ_le_succ hn.2).trans d2
  have mem : ∀ g, g ∈ Submodule.span K (range ψ) ↔ Regular2 D m g := Set.ext_iff.1 hψ
  obtain ⟨linear_recurrence_eq_lem_96, f1⟩ := artin_galois_prop_of_abs_lem ht
  obtain ⟨s, hs, s0, w, hw, polynomial_rings_eq_lem_3548, top⟩ := gen hn.1 b linear_recurrence_eq_lem_96 (Submodule.span K (range ψ)) f1
  obtain ⟨_, E, _, hE, core_arithmetic_eq_lem_15772⟩ := IsCoreArithmeticEqPred10 K (hd.trans (Nat.le_of_succ_le d2))
  obtain ⟨E', prod_eq_lem_152, mE'⟩ := matrix_exists_lem_184 (k := ArtinGaloisStruct462) E
  obtain ⟨L, _, _, _, _, j, fr⟩ := sum_iff_lem_44.2 K R linear_recurrence_eq_lem_96 ArtinGaloisStruct462
  have submoduleDef_184 := up j fr.1 top
  have f : (⊤ : IntermediateField ArtinGaloisStruct462 L).FG := submoduleDef_184 ▸ fg_adjoin_of_finite (finite_range _)
  have g2 : CoreArithmeticNs172 (δ σ) ArtinGaloisStruct462 (⊤ : IntermediateField ArtinGaloisStruct462 L) := polynomial_rings_prop_lem_952 matrixLinearDef_1116 core_arithmetic_eq_lem_20596 matrix_linear_eq_lem_10882
    ((((topEquiv (F := ArtinGaloisStruct462) (E := L)).symm : L →ₐ[ArtinGaloisStruct462] (⊤ : IntermediateField ArtinGaloisStruct462 L)).restrictScalars K).comp j) ge
    ⟨up _ (polynomial_rings_prop_lem_328 f).2 fr.1, (topEquiv (F := ArtinGaloisStruct462) (E := L)).trdeg_eq.trans fr.2⟩ b du hm.1 (hm.2.trans (Nat.le_of_succ_le d2)) s0 ((mem _).1 hs) (fun i => (mem _).1 (hw i)) top
  have h_eq_hyp_7474 := polynomial_rings_le_lem_1906 (F := ArtinGaloisStruct462) j polynomial_rings_eq_lem_3548
  obtain ⟨a, c, artin_galois_eq_lem_276, cont_sum_eq_lem_2, matrix_linear_eq_lem_13958, nb⟩ := matrix_linear_prop_of_mvpoly_poly_lem_2 hn.1 h_le_hyp_2210 (j ∘ w) submoduleDef_184 h_eq_hyp_7474
  refine matrix_linear_prop_of_matrix_lem j (sum_iff_lem_44.1 K ArtinGaloisStruct462 L R j linear_recurrence_eq_lem_96 ge fr).2.1 (fun j => {g | Regular2 D j g}) (fun O _ _ => ⟨1, 0, by simp⟩)
    (fun _ _ _ _ p q O o c => matrix_linear_le_lem_1358 O (fun u : Fin n → O => (Matrix.of fun i j => D i (u j)).det) (p O o c) (q O o c)) hm.1 ψ hψ hs s0 w hw h_eq_hyp_7474 core_arithmetic_eq_lem_15176
    fun P₀ coeffDef_30 g => ?_
  obtain ⟨P, p, ⟨x, q, q'⟩, e⟩ := un ArtinGaloisStruct462 (δ σ) (n + 1) h_le_hyp_2210 ∅ algebraicIndependent_empty E' (prod_eq_lem_152.trans_le hE) {x | eval x P₀ = 0}
    ⟨{P₀}, fun A hA => by rw [hA]; exact coeffDef_30.trans d1, by simp⟩ ⟨L, _, _, j ∘ w, a, c, ⊤, g, artin_galois_eq_lem_276, cont_sum_eq_lem_2, matrix_linear_eq_lem_13958, nb, g2⟩
  exact ⟨P, p, ⟨x, q, q'⟩, fun y hy => e _ ⟨hy, fun i => mE' _ (core_arithmetic_eq_lem_15772 (y i))⟩⟩
end UniformPoints2.PolynomialRingsNs480
