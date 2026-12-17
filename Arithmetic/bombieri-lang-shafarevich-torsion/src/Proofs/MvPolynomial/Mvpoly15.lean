import Proofs.WittVector.WittMvpolyMatrix8

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391

theorem aux_lem_6513 : wittMatrixSubmoduleDef → AuxNs1246 → AuxNs2174 → wittSubmodulePrimeDef →
    wittMatrixSubmoduleDef_2 → auxDef_8837 := by
  intro hG h_step_7875 h_step_5337 h_step_33188 hSE aux_sym_9614 h_step_15425 h_step_8321 p _ m Γ θ B T d c K S ι κ η _ _ _ _ _ _ _ Q x ν w 𝔅 I k
    hΓ h_step_44554 hB hQ h_step_6948 h_step_26873 h_step_16022 hidx h_step_50472
  obtain ⟨G, h1, h2, h3, h4⟩ := hG h_step_15425 p m Γ θ d K S ι κ Q x 𝔅 I k hΓ hQ h_step_16022 hidx
  rw [h1 ν]
  refine hSE aux_sym_9614 p m c d K S ι κ η ν w 𝔅 k G h_step_26873 ?_ h4
  refine h_step_33188 h_step_5337 h_step_8321 p m B d K _ ι (mvpolySubmoduleCoeffDef_3 𝔅) G h_step_44554 hB h3 ?_
  intro a ha e he
  rw [h2 a] at he
  refine h_step_7875 p m B T K _ ι κ Q (aux_sym_3628.map C x) (wittMatrixDef_2 p m S ι κ) a k I ha h_step_6948 h_step_50472 e ?_
  rw [MvPolynomial.mem_support_iff]
  intro h0
  exact he (h0 ▸ (mvpolySubmoduleCoeffDef_3 𝔅).zero_mem)

end aux_sym_5167.AuxNs1036
