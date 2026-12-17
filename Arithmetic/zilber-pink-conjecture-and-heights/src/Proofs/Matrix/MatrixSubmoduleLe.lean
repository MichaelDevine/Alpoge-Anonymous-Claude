import Proofs.Polynomial.PolyMatrixTraceEq3
import Proofs.Matrix.MatrixSubmoduleLinearMapMem4
import Proofs.Matrix.MatrixSubgroupFinset
import Proofs.Matrix.MatrixSubmoduleLinearMapMem3
import Proofs.Matrix.MatrixComplexEventually6

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs3427
open Matrix aux_sym_6671 aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_4729 aux_sym_4729.K
open aux_sym_4729.aux_sym_3388 (aux_lem_30134 aux_lem_25768)
variable {F : ℕ → ℕ} {R : ℕ} {D D' E : AuxStruct54}
variable (g : AuxStruct114 F)
include g
theorem aux_le_lem_10566 {c : ℕ} (c1 : c ≤ A 30 R) (h : ∀ U X, AuxNs4273 U X → ∀ y, D.aux_sym_5787 U y → ∃ N ≤ (X + 2) ^ c, D.AuxNs313 U N) (red : aux_sym_4729.auxDef_12687 F) (s : aux_sym_2788 D R)
    {U V : aux_sym_5898 D.n} {y m n} (u : D.aux_sym_5787 U y) (v : D.aux_sym_5787 V y) (w : D.aux_sym_5787 (U ⊔ V) y)
    (m1 : m ≤ R) (d : D.AuxNs313 U m) (n1 : n ≤ R) (e : D.AuxNs313 V n) : ∃ N ≤ aux_sym_8270 F R, D.AuxNs313 (U ⊔ V) N := by
  obtain ⟨γ, hγ, r⟩ := (red D R s).1 y u.1
  have a := fun γ h => (((aux_lem_8125 D 3).1 γ).1 h).1
  have tr := fun U (o : D.aux_sym_5787 U y) => (aux_sym_122.aux_sym_79 aux_lem_8125 aux_lem_25332 (a γ hγ) o).1
  have k : ∀ U N, D.aux_sym_5787 U y → N ≤ R → D.AuxNs313 U N → AuxNs4273 (U.map (aux_sym_5088 γ).mulVecLin) ((aux_sym_6872 g s.1).aux_sym_326 2 * R ^ 2) := fun U N o l d => by
    obtain ⟨p, q⟩ := aux_sym_6671.aux_sym_2902.aux_exists_lem_143 (aux_sym_122.aux_lem_17073 (a γ hγ) d)
    refine aux_sym_463.aux_sym_5684 q (tr U o) fun i => Submodule.subset_span ⟨(q.2 _).1, _, rfl, fun j => ?_⟩
    rw [show (p *ᵥ Pi.single i 1) j = p j i by simp]
    exact ((red D _ (aux_lem_30134 s (J.aux_le_lem_12 g R))).2.1 _ _ N p r (tr U o) q j i).trans
      (by exact_mod_cast Nat.mul_le_mul_left (F (F R)) (Nat.pow_le_pow_left l 2))
  obtain ⟨N, l, aux_sym_9054⟩ := h _ _ (aux_sym_5562.aux_decl_213 (k U m u m1 d) (k V n v n1 e)) _ (Submodule.map_sup U V (aux_sym_5088 γ).mulVecLin ▸ tr _ w)
  have : aux_sym_2733 (aux_sym_6872 g s.1) c 4 := ⟨c1.trans (aux_sym_4136 g (n := 4) (by omega) R)⟩
  refine ⟨N, l.trans (aux_sym_5 (aux_sym_6872 g s.1) _ 99), ?_⟩
  have := aux_sym_122.aux_lem_17073 (a _ (inv_mem hγ)) aux_sym_9054
  rwa [← Submodule.map_sup, ← Submodule.map_comp, ← mulVecLin_mul, show aux_sym_5088 γ⁻¹ * aux_sym_5088 γ = 1 from (aux_eq_lem_10532 γ).2, mulVecLin_one,
    Submodule.map_id] at this
end AuxNs5875.AuxNs3427
