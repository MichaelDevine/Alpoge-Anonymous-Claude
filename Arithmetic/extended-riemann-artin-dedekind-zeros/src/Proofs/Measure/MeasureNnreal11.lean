module
public import Proofs.Measure.MeasureZmodDist14
public import Proofs.Measure.MeasureNnreal6
public import Proofs.Measure.MeasureMatrixDetNeZero2
public import Proofs.Measure.MeasureZmodDist35
public import Proofs.Measure.MeasureFilterDist21
public import Proofs.Measure.MeasureIntegralTendsto6
public import Proofs.Matrix.MatrixDetNnreal2
public import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Measure.MeasureLinIndepZmodEq2
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Finset.SubgroupFinsetIff
public import Proofs.Metric.DistNnrealEq8
public import Proofs.Measure.MeasureFilterDistEq10
public import Proofs.Measure.MeasurableMeasureIntegralIff3
public import Proofs.Measure.MeasureSubmoduleLinearMapEqZero4
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureMatrixFilterDefs8
public import Proofs.Measure.MeasurableMeasureIntegrableEq43
public import Proofs.Measure.MeasurableMeasureIntegrableEq41

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
variable {w : aux_sym_9833.AuxNs1686}
namespace AuxNs207

section Comap

variable {Γ Γ' : Type} [Fintype Γ] [Fintype Γ']

theorem aux_lem_24513 {f : Γ' → Γ} (hf : AuxNs234 f) (X : aux_sym_1797 → Γ') (hX : AuxNs2909 X) :
    AuxNs2909 fun o => f (X o) :=
  hX.comp hf

def aux_sym_254 (f : Γ' → Γ) (hf : AuxNs234 f) (y : AuxStruct302 w Γ) : AuxStruct302 w Γ' :=
  y.aux_sym_254 f (aux_lem_24513 hf)

end Comap

section Zero

variable {Γ : Type} [Fintype Γ]

theorem aux_lem_16057 : Eqv fun _ : aux_sym_1797 → Γ => (0 : w.A.M.F) := by
  intro g _ _
  exact aux_sym_9332 g

theorem aux_eq_zero_lem_312 : (0 : w.A.M.F).aux_sym_181 = 0 :=
  aux_sym_6440.aux_sym_8397

theorem aux_lem_18798 (X : aux_sym_1797 → Γ) : aux_sym_34 X (0 : w.A.M.F) := by
  intro g _
  exact aux_sym_9332 g

def aux_sym_256 : AuxStruct302 w Γ where
  Y _ := 0
  eqv := aux_lem_16057
  mean _ _ := aux_eq_zero_lem_312
  fix X _ := aux_lem_18798 X

def add (y y' : AuxStruct302 w Γ) : AuxStruct302 w Γ := y.auxDef_12680 y'

end Zero

section h_step_33106

variable {Γ Θ : Type} [Fintype Γ] [Fintype Θ]

theorem aux_eq_zero_lem_1193 (Z : aux_sym_1797 → Θ) (aux_sym_5944 : Loc Z) : (aux_sym_9505 w.A.toAuxStruct53 Z).aux_sym_181 = 0 :=
  (w.A.toAuxStruct53.aux_eq_zero_lem_665 (aux_lem_15041 aux_sym_5944)).1

theorem of_nnreal_lem_16 (ρ : ℝ≥0) (φ : Γ → Θ) (y : AuxStruct302 w Γ) :
    Eqv fun X : aux_sym_1797 → Γ => y.Y X ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => φ (X o) := by
  intro g X hX
  have hL : Loc fun o => φ (X o) := hX.1.comp φ
  simp only
  rw [aux_sym_5795, smul_comm, aux_sym_7913 g hL, y.eqv g X hX]
  rfl

theorem eq_zero_of_nnreal_lem_34 (ρ : ℝ≥0) (φ : Γ → Θ) (y : AuxStruct302 w Γ) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) :
    (y.Y X ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => φ (X o)).aux_sym_181 = 0 := by
  have hL : Loc fun o => φ (X o) := hX.1.comp φ
  rw [aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_sym_1080, y.mean X hX, aux_eq_zero_lem_1193 _ hL, mul_zero, add_zero]

theorem of_nnreal_lem_225 (ρ : ℝ≥0) (φ : Γ → Θ) (y : AuxStruct302 w Γ) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) :
    aux_sym_34 X (y.Y X ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => φ (X o)) := by
  have h₁ := y.fix X hX
  have hL : Loc fun o => φ (X o) := hX.1.comp φ
  have h₂ : aux_sym_34 X (aux_sym_9505 w.A.toAuxStruct53 fun o => φ (X o)) :=
    (aux_sym_9660 hL).mono fun ω ω' h => congrArg φ h
  intro g hg
  rw [aux_sym_5795, smul_comm, h₁ g hg, h₂ g hg]

def nnreal_aux (ρ : ℝ≥0) (φ : Γ → Θ) (y : AuxStruct302 w Γ) : AuxStruct302 w Γ where
  Y X := y.Y X ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => φ (X o)
  eqv := of_nnreal_lem_16 ρ φ y
  mean := eq_zero_of_nnreal_lem_34 ρ φ y
  fix := of_nnreal_lem_225 ρ φ y

end h_step_33106

section Push

variable {Γ Φ : Type} [Fintype Γ] [Fintype Φ]

open Classical in
def auxDef_1542 (y : AuxStruct302 w (Γ × Φ)) (X : aux_sym_1797 → Γ) : w.A.M.F :=
  if h : ∃ U : aux_sym_1797 → Φ, AuxNs2909 (aux_sym_352 X U) then aux_decl_921 X (y.Y (aux_sym_352 X h.choose)) else 0

theorem aux_eq_lem_8753 (y : AuxStruct302 w (Γ × Φ)) (X : aux_sym_1797 → Γ) (U : aux_sym_1797 → Φ) (h : AuxNs2909 (aux_sym_352 X U)) :
    auxDef_1542 y X = aux_decl_921 X (y.Y (aux_sym_352 X U)) := by
  have hex : ∃ U : aux_sym_1797 → Φ, AuxNs2909 (aux_sym_352 X U) := ⟨U, h⟩
  rw [auxDef_1542, dif_pos hex]
  obtain ⟨g, h_step_40088, hgU⟩ := AuxNs2909.aux_lem_2523 hex.choose_spec h
  have hfix : aux_sym_34 X (aux_decl_921 X (y.Y (aux_sym_352 X hex.choose))) := AuxNs57.aux_lem_12094 X _
  have hp : aux_decl_574 g (aux_sym_352 X hex.choose) = aux_sym_352 (aux_decl_574 g X) (aux_decl_574 g hex.choose) := rfl
  calc aux_decl_921 X (y.Y (aux_sym_352 X hex.choose))
      = g • aux_decl_921 X (y.Y (aux_sym_352 X hex.choose)) := (hfix g h_step_40088).symm
    _ = aux_decl_921 (aux_decl_574 g X) (g • y.Y (aux_sym_352 X hex.choose)) := aux_eq_lem_10587 g X _
    _ = aux_decl_921 X (y.Y (aux_sym_352 X U)) := by rw [y.eqv g _ hex.choose_spec, hp, h_step_40088, hgU]

theorem aux_lem_27868 (y : AuxStruct302 w (Γ × Φ)) : Eqv (auxDef_1542 y) := by
  intro g X hX
  by_cases hex : ∃ U : aux_sym_1797 → Φ, AuxNs2909 (aux_sym_352 X U)
  · obtain ⟨U, hU⟩ := hex
    have hp : aux_decl_574 g (aux_sym_352 X U) = aux_sym_352 (aux_decl_574 g X) (aux_decl_574 g U) := rfl
    have hU' : AuxNs2909 (aux_sym_352 (aux_decl_574 g X) (aux_decl_574 g U)) := by rw [← hp]; exact hU.aux_decl_574 g
    rw [aux_eq_lem_8753 y X U hU, aux_eq_lem_8753 y _ _ hU', aux_eq_lem_10587, y.eqv g _ hU, hp]
  · have hex' : ¬ ∃ U : aux_sym_1797 → Φ, AuxNs2909 (aux_sym_352 (aux_decl_574 g X) U) := by
      rintro ⟨U', hU'⟩
      apply hex
      refine ⟨aux_decl_574 g⁻¹ U', ?_⟩
      have hu := hU'.aux_decl_574 g⁻¹
      have hp : aux_decl_574 g⁻¹ (aux_sym_352 (aux_decl_574 g X) U') = aux_sym_352 (aux_decl_574 g⁻¹ (aux_decl_574 g X)) (aux_decl_574 g⁻¹ U') := rfl
      rwa [hp, AuxNs811.aux_eq_lem_7773] at hu
    rw [auxDef_1542, dif_neg hex, auxDef_1542, dif_neg hex', aux_sym_9332]

theorem aux_eq_zero_lem_1466 (y : AuxStruct302 w (Γ × Φ)) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) : (auxDef_1542 y X).aux_sym_181 = 0 := by
  by_cases hex : ∃ U : aux_sym_1797 → Φ, AuxNs2909 (aux_sym_352 X U)
  · obtain ⟨U, hU⟩ := hex
    rw [aux_eq_lem_8753 y X U hU]
    exact AuxNs57.aux_eq_zero_lem_1052 X (y.mean _ hU)
  · rw [auxDef_1542, dif_neg hex]
    exact aux_sym_6440.aux_sym_8397

theorem aux_lem_26353 (y : AuxStruct302 w (Γ × Φ)) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) : aux_sym_34 X (auxDef_1542 y X) := by
  by_cases hex : ∃ U : aux_sym_1797 → Φ, AuxNs2909 (aux_sym_352 X U)
  · obtain ⟨U, hU⟩ := hex
    rw [aux_eq_lem_8753 y X U hU]
    exact AuxNs57.aux_lem_12094 X _
  · rw [auxDef_1542, dif_neg hex]
    intro g _
    exact aux_sym_9332 g

def push (y : AuxStruct302 w (Γ × Φ)) : AuxStruct302 w Γ where
  Y := auxDef_1542 y
  eqv := aux_lem_27868 y
  mean := aux_eq_zero_lem_1466 y
  fix := aux_lem_26353 y

end Push

section AuxNs6792

variable {Γ : Type} [Fintype Γ]

theorem of_nnreal_lem_167 (θ : ℝ≥0) (y : AuxStruct302 w Γ) : Eqv fun X => aux_sym_23 w.A.toAuxStruct53 θ (y.Y X) := by
  intro g X hX
  simp only
  rw [eq_of_nnreal_lem_503 g ((y.fix X hX).aux_lem_32935 hX.1) θ, y.eqv g X hX]

theorem eq_zero_of_nnreal_lem_30 (θ : ℝ≥0) (y : AuxStruct302 w Γ) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) :
    (aux_sym_23 w.A.toAuxStruct53 θ (y.Y X)).aux_sym_181 = 0 := by
  unfold aux_sym_1256.aux_sym_23
  split_ifs with h
  · have hn : (finsetDef_215 w.A.toAuxStruct53 h.choose).aux_sym_181 = 0 :=
      (w.A.toAuxStruct53.aux_eq_zero_lem_665 (aux_sym_4249.aux_sym_1256.of_finset_lem_193 h.choose)).1
    refine AuxNs57.aux_eq_zero_lem_1052 _ ?_
    rw [aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_sym_1080, y.mean X hX, hn, mul_zero, add_zero]
  · exact y.mean X hX

theorem of_nnreal_lem_486 (θ : ℝ≥0) (y : AuxStruct302 w Γ) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) :
    aux_sym_34 X (aux_sym_23 w.A.toAuxStruct53 θ (y.Y X)) :=
  of_nnreal_lem_120 hX.1 (y.fix X hX) θ

def aux_sym_1960 (θ : ℝ≥0) (y : AuxStruct302 w Γ) : AuxStruct302 w Γ where
  Y X := aux_sym_23 w.A.toAuxStruct53 θ (y.Y X)
  eqv := of_nnreal_lem_167 θ y
  mean := eq_zero_of_nnreal_lem_30 θ y
  fix := of_nnreal_lem_486 θ y

end AuxNs6792

end AuxNs207
end aux_sym_10207
