module

public import Proofs.Matrix.MatrixZmodNnreal3
public import Proofs.Matrix.MatrixZmodPrime40
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129
open aux_sym_10207.AuxNs2450 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

theorem aux_lem_7157 (data : auxDef_7036) (h_step_19636 : zmodPrimeDef_20) (move : AuxNs3770) (base : zmodDef_255)
    (congr : AuxNs3888) (aux_sym_2144 : AuxNs1119) (names : AuxNs889) (pull : matrixZmodSumDef_3) (aux_sym_10934 : AuxNs3798)
    (h_step_27800 : AuxNs1186) (aux_sym_2695 : AuxNs2264) (aux_sym_4519 : AuxNs2972) (second : AuxNs898) (h_step_35808 : AuxNs2258)
    (aux_sym_5190 : matrixZmodPrimeDef_2) : auxDef_3979 := by
  intro _ aux_sym_9758 lines p _ _ W _ D S U lam m hU hI ok
  have h_step_56152 : auxDef_6969 := move aux_sym_9758
  obtain ⟨R⟩ := data lines p W D S U lam m hU hI ok
  refine ⟨nnrealFinsetDef_5 R, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro σ _ _ E a hE
    exact base h_step_19636 p W D S U lam m hU hI ok R E a hE
  · intro A A' σ _ _ _ _ _ Z L w a aux_sym_5944 h_step_10613 hw
    exact pull h_step_19636 h_step_56152 names p W D S U lam m hU hI ok R Z L w a aux_sym_5944 h_step_10613 hw
  · intro A σ _ _ _ Z w a g aux_sym_5944 hw
    exact aux_sym_2144 h_step_19636 h_step_56152 p W D S U lam m hU hI ok R Z w a g aux_sym_5944 hw
  · intro A σ _ _ _ Z w w' a aux_sym_5944 hw hc
    exact congr p W D S U lam m hU hI ok R Z w w' a aux_sym_5944 hw hc
  · intro A _ _ Z l aux_sym_5944
    have e0 : (1 : aux_sym_2902 p m).1 (aux_sym_253 0) = aux_sym_253 0 := rfl
    have e1 : aux_sym_192 (1 : aux_sym_2902 p m) (hyp 1 0) = hyp 1 0 := Submodule.map_id _
    have spec : ∀ k, aux_decl_574 (aux_decl_333 m Z) (aux_sym_4243 (Function.Embedding.refl ℕ) ((1 : aux_sym_2902 p m).1 (aux_sym_253 (aux_sym_6703 A k)))) = Z k :=
      h_step_19636 p m Z aux_sym_5944
    exact ⟨_, aux_sym_10934 p W D S U lam m hU hI ok R Z _ 1 l aux_sym_5944 e0 e1 spec,
      h_step_27800 h_step_19636 h_step_56152 p W D S U lam m hU hI ok R Z _ 1 l aux_sym_5944 e0 e1 spec⟩
  · intro A B _ _ _ _ Z Z' aux_sym_5944 hZ'
    exact aux_sym_2695 h_step_19636 h_step_56152 aux_sym_10934 h_step_27800 h_step_35808 aux_sym_5190 p W D S U lam m hU hI ok R Z Z' aux_sym_5944 hZ'
  · intro σ _ _ E a α γ i χ ne hE hl
    exact aux_sym_4519 p W D S U lam m hU hI ok E a α γ i χ ne hE hl
  · intro ι A _ _ i l c hc
    exact second h_step_19636 h_step_56152 aux_sym_10934 h_step_27800 h_step_35808 aux_sym_5190 p W D S U lam m hU hI ok R ι i l c hc

end aux_sym_10207.AuxNs2450.AuxNs4129
