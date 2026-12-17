import Proofs.WittVector.WittNumberFieldMatrix3
import Proofs.ZMod.ZmodFinsetListEq

namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_5167.E.AuxNs3967
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)

variable {T : AuxNs4834} {p : ℕ} [Fact p.Prime] {W : aux_sym_1256.zmodPrimeDef_17 p} {A : Type} [Fintype A]

theorem eval_of_zmod_lem (ξ : matrixZmodNnrealDef_2 W T.n) (Z : A → aux_sym_1797 → ZMod (p ^ T.n))
    (w : G.AuxStruct196 T.dep → A → AuxNs265 p) (σ : ℝ) (s : AuxStruct286) (Y : T.V → T.ι → AuxNs265 p) (hY : Y T.o = 0)
    (b : Bool) (x : aux_sym_7815 (AuxNs4792 T.ι T.V)) :
    evalDef_33 ξ Z w σ s Y x =
      ((up T s b x).map (G.AuxNs470.map fun v : aux_sym_3628 T => Y v.1)).eval (auxDef_2123 ξ Z w σ) := by
  have hf : (fun v : aux_sym_3628 T => Y v.1) 0 = 0 := hY
  unfold evalDef_33 up
  rw [aux_eq_lem_8320]
  congr 2
  funext a
  exact (aux_eq_lem_13117 s (fun v : aux_sym_3628 T => Y v.1) hf (fun v => ((v, b) : aux_sym_3628 T)) a).symm

end aux_sym_5167.aux_sym_10058
