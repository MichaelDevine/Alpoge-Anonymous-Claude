import Proofs.Computability.Computable33
import Proofs.General.AuxLemmas255
import Proofs.Matrix.MatrixAlgHomComplex2
import Proofs.Matrix.MatrixComplexNorm2

namespace aux_sym_5167.AuxNs2305.AuxNs3864

open aux_sym_5167.aux_sym_6953 AuxNs4304

def aux_decl_928 (M₀ : ℕ → ℕ) : ℕ → ℕ → ℕ := auxDef_13071 (fun g n => 4 * auxDef_1091 g (n + 1)) (fun _ => 4) M₀

def auxDef_9660 (S G G₁ : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  auxDef_13170 (fun g n M d => auxDef_12352 g M (n + 1) * d)
    (auxDef_8115 S auxDef_872 (auxDef_9448 E.aux_sym_9577 G G₁ G))

theorem aux_lem_4629 {M₀ S G G₁ : ℕ → ℕ} (hS : AuxNs2876.auxDef_95 G) (hG : AuxNs2876.auxDef_46 G)
    (hC : aux_sym_3096.aux_sym_7037.auxDef_11713 G₁) (h : auxDef_10939 S M₀) : numberFieldMatrixFinrankDef_7 (aux_decl_928 M₀) (auxDef_9660 S G G₁) :=
  aux_lem_25193 aux_lem_1948 hS hG hC h aux_lem_18891 aux_lem_17642 aux_lem_26708

attribute [local irreducible] Computable auxDef_12352 auxDef_1091 in
theorem aux_lem_20739 (h : computableDef_105) : computableDef_2 :=
  have hB : Computable E.aux_sym_9577 := E.AuxNs377.aux_lem_11890.2 _ _ E.aux_sym_5792.aux_lem_32065 E.AuxNs377.aux_lem_11890.1
  of_computable_lem_21 E.aux_sym_9577 hB aux_lem_1948 h (M₁ := fun g n => 4 * auxDef_1091 g (n + 1))
    (C₁ := fun g n M d => auxDef_12352 g M (n + 1) * d) (M₂ := fun _ => 4) computable_lem_379
    computable_lem_746 (.const 4) aux_lem_18891 aux_lem_17642 aux_lem_26708

end aux_sym_5167.AuxNs2305.AuxNs3864
