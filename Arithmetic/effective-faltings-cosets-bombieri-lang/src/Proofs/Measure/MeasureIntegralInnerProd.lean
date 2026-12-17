module

public import Proofs.Matrix.MatrixInnerProdTendsto
public import Proofs.Convex.ConvexMeasureIntegralDefs
import Proofs.Topology.FilterEnnrealNnrealNonempty2
import Proofs.Measure.MeasureIntegrableIntegralEq16

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65
open ProbabilityTheory MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def auxDef_10958 (σ β β' : ℝ) : ℝ := ∫ z, Real.exp (max (σ * z + β) β') ∂gaussianReal 0 1

def auxDef_1027 (σ b : ℝ) : ℝ := (gaussianReal 0 1).real {z | b ≤ σ * z}

namespace AuxNs3507
variable {r : aux_sym_9784 E E} (h : AuxNs3507 r) (ρ : AuxNs2179 r)
include h

theorem norm_ennreal_eq_lem (e : E) (b : ℝ) :
    ρ.M.rel (ρ.aux_decl_365 e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (auxDef_1027 ‖e‖ b) := by
  obtain ⟨W⟩ := AuxNs1264.aux_nonempty_lem_79 h ρ
  rw [← AuxNs1264.ennreal_eq_lem_8 h, ← AuxNs1264.aux_eq_lem_7120 h W, AuxNs1264.norm_eq_lem_31,
    map_measureReal_apply (by fun_prop) measurableSet_Ici]
  rfl

theorem ennreal_of_norm_lem (ξ η : E) {p q s : ℝ} (hp : p ^ 2 = ‖ξ‖ ^ 2) (hq : p * q = inner ℝ ξ η)
    (hs : q ^ 2 + s ^ 2 = ‖η‖ ^ 2) (a b : ℝ) :
    ρ.M.rel (ρ.aux_decl_365 ξ a ⟨0, 0⟩ ⊓ ρ.aux_decl_365 η b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (prodDef_43 p q s a b) := by
  obtain ⟨W⟩ := AuxNs1264.aux_nonempty_lem_79 h ρ
  have corner := aux_sym_6440.aux_eq_lem_1601 (AuxNs1264.aux_sym_217 h W ξ) (AuxNs1264.aux_sym_217 h W η) a b
  rw [AuxNs1264.eq_of_norm_lem h W ξ η hp hq hs, AuxNs1264.aux_lem_22237, AuxNs1264.aux_eq_lem_519 W
      (le_inf (AuxNs1264.aux_le_lem_459 ρ _ _ _) (AuxNs1264.aux_le_lem_459 ρ _ _ _)) (inf_le_left.trans (AuxNs1264.aux_le_lem_2530 ρ _ _ _)),
    measureProdDef, map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)] at corner
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top (AuxNs1264.aux_ne_lem_20 h ρ ξ a 0)
    (ρ.M.aux_le_lem_5168 inf_le_left _)), ← corner]
  rfl

theorem aux_lem_22118 (ξ : E) (β β' : ℝ) :
    r.aux_sym_322 (fun _ : Unit => ⟨0, 0⟩) (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) = auxDef_10958 ‖ξ‖ β β' := by
  obtain ⟨ρ⟩ := r.aux_nonempty_lem_31
  obtain ⟨W⟩ := AuxNs1264.aux_nonempty_lem_79 h ρ
  have len := ρ.aux_eq_lem_669 (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) fun _ : Unit => ⟨0, 0⟩
  have high : ρ.high (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) = ρ.U ⟨ξ, β⟩ ⊔ ρ.U ⟨0, β'⟩ := by
    simp [AuxNs2179.high]
  have low : ρ.low (fun _ : Unit => ⟨0, 0⟩) = ρ.K ⟨0, 0⟩ := by simp [AuxNs2179.low]
  rw [high, low, AuxNs1264.integral_exp_lem_2 h W, AuxNs1264.norm_eq_lem_31, lintegral_map (by fun_prop) (by fun_prop)] at len
  rw [auxDef_10958, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (by fun_prop), len]
  exact (ENNReal.toReal_ofReal (NNReal.coe_nonneg _)).symm

theorem aux_lem_30087 (ζ : E) (β β' : ℝ) :
    r.aux_sym_322 (fun o : Bool => if o then ⟨ζ, -β⟩ else ⟨0, -β'⟩) (fun _ : Unit => ⟨0, 0⟩) = auxDef_10958 ‖ζ‖ β β' := by
  rw [← h.aux_sym_159.aux_lem_22118]
  refine congrArg NNReal.toReal (Eq.trans ?_ (r.matrix_eq_lem_252 _ _ _).symm)
  congr 1
  · funext o
    cases o <;> rfl
  · funext _
    simp [Tag.aux_sym_191]

end AuxNs3507
end aux_sym_4249.AuxNs65
