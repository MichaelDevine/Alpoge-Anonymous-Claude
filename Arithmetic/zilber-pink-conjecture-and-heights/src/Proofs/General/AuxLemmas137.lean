import Proofs.LinearMap.LinearMapPrime

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
open aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10058

theorem aux_lem_32233 (hF : linearMapPrimeDef_4) (hL : AuxNs6877) : primeDef_39 := by
  intro p _ ι _ _ dep
  obtain ⟨c, hc⟩ := aux_exists_lem_163 (p := p)
  obtain ⟨π, hπ, h_step_32421⟩ := hF p dep c hc
  refine ⟨π, prodDef_70 p dep c (aux_sym_4249.aux_sym_1256.aux_sym_7932 p), auxDef_253 dep c (aux_sym_4249.aux_sym_1256.aux_sym_7932 p), hπ, h_step_32421, ?_⟩
  intro A _ _ D t ht h_step_26491
  obtain ⟨ϱ, ν, hl, aux_sym_6778⟩ := hL p dep (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) c hc A D t ht h_step_26491
  exact ⟨ϱ, ν, hl, fun x y hxy => aux_sym_6778 x y hxy⟩

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
