import Proofs.ArtinGalois.ArtinGaloisNs400Iff
import Proofs.MatrixLinear.ArtinGaloisNs2026OneMatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs928.ArtinGaloisNs400
open IntermediateField ArtinGaloisNs3042 UniformBounds GT Set MatrixLinearNs2160.MatrixLinearNs718.J
open Fintype (card)

theorem matrix_linear_ne_zero_lem_22 (h_step_hyp_36970 : ArtinGaloisNs928.IsArtinGaloisEqPred230) (val_exists_lem_48 : ArtinGaloisNs928.IsValExistsPred42) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_iff_lem_404 : UniformBounds.IsMatrixLinearExistsPred654) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) : ArtinGaloisNs928.IsCoreArithmeticLtPred76 := by
  intro Ω R _ _ _ _ ι _ J x hx matrixLinearDef_900 _ _ _ q t n y D _ tb co _
  refine ⟨fun I I' L L' _ _ _ _ _ e' e α O _ => ?_, ?_, h_step_hyp_36970 Ω R ι J x hx matrixLinearDef_900 n y D co, fun m m0 r g hg => ?_⟩
  · refine congrArg (fun P : Prop => @ite ℕ P (Classical.propDecidable P) 1 0) (propext ⟨fun h i => ?_, fun h i => ?_⟩)
    · obtain ⟨i, rfl⟩ := e.surjective i
      exact (val_iff_lem_284 (α : L →+* L') O J (e' (e i) ∘ x)).2 (h i)
    · exact (val_iff_lem_284 (α : L →+* L') O J (e' (e i) ∘ x)).1 (h (e i))
  · obtain ⟨j, hj, x0⟩ := hx
    refine ⟨_, (fun i => x i / x j) ∘ (Fintype.equivFin ι).symm, fun O _ h => ?_⟩
    have o : MatrixLinearNs2764 J O.valuation x := ⟨j, hj, fun i => (val_iff_lem O x0).2 (by simpa using h (Fintype.equivFin ι i))⟩
    exact if_pos fun _ => o
  choose U T h using fun i => val_exists_lem_48 Ω R n y D co ι J x hx m m0 (g i) (hg i).1 (hg i).2
  obtain ⟨l, b, -, hb⟩ := ((finite_range t).union (finite_iUnion fun i => (T i).finite_toSet)).fin_param
  refine ⟨l, b, fun I _ _ => ⟨card I + card (Fin q) * m + m, fun L _ _ _ _ e _ K D' polynomial_rings_iff_lem_218 O o π p => ?_⟩⟩
  obtain ⟨β, -, -, hβ⟩ := val_exists_lem_122 (algebraMap Ω L ∘ b) O
  have H1 := artin_galois_le_lem_100 (algebraMap Ω L ∘ b) O
  have hc : ∀ c ∈ range t ∪ ⋃ i, (T i : Set Ω), O.valuation (algebraMap Ω L c) ≤ UniformBounds.ht (algebraMap Ω L ∘ b) O := fun c hc => by
    obtain ⟨i, rfl⟩ := hb.ge hc
    exact val_le_lem_190 (algebraMap Ω L ∘ b) O i
  have hT : ∀ i, ∀ c ∈ T i, O.valuation (algebraMap Ω L c) ≤ UniformBounds.ht (algebraMap Ω L ∘ b) O := fun i c m => hc c (.inr (mem_iUnion.2 ⟨i, m⟩))
  choose u _ hu hu' using fun i => h (K i) (O.comap (e i : R →+* L))
  have dg : (Matrix.of fun a b => D' (.inl a) (algebraMap Ω L (t b))) = 1 := by
    ext a b
    exact (polynomial_rings_iff_lem_218.dual (.inl a) (.inl b)).trans (by simp [Matrix.one_apply])
  have matrixLinearDef_486 := (UniformBounds.ArtinGaloisNs2026.core_arithmetic_prop_of_matrix_lem tb co.polynomial_rings_iff_lem_218 e polynomial_rings_iff_lem_218.dual).2.2 t u
  rw [dg, Matrix.det_one, one_mul] at matrixLinearDef_486
  obtain ⟨a, a'⟩ := matrix_linear_prop_of_matrix_lem matrixLinearDef_1116 val_iff_lem_404 val_abs_ne_zero_lem_4 polynomial_rings_iff_lem_218 o p (m := m) (algebraMap Ω L ∘ t) (fun i b => e i (u i b)) (fun i => e i (IsDerivExistsPred14 D (u i))) (fun i => e i (g (K i))) matrixLinearDef_486
    (fun a => ⟨(map_ne_zero _).2 (tb.1.ne_zero a), hc _ (.inl ⟨a, rfl⟩)⟩) fun i => by
      have r := mvpoly_poly_eq_lem_4 (e i) O H1 (hT _) (hu i)
      rwa [matrix_det_prod_eq_lem_42, map_div₀, map_prod] at r
  refine IsCoreArithmeticEqPred2 p hβ H1 a fun h1 off => a' h1 fun i c => val_eq_lem_62 (e i : R →+* L) O (hu' i (fun c m => ?_) ((val_iff_lem_284 _ O J x).2 (off i)) c)
  exact (O.valuation_le_one_iff _).1 ((congrArg O.valuation ((e i).commutes c)).trans_le ((hT _ c m).trans_eq h1))
end ArtinGaloisNs928.ArtinGaloisNs400
