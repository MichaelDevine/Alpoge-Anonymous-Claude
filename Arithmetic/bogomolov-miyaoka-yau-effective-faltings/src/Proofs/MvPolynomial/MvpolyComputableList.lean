import Proofs.MvPolynomial.MvpolyComplexComputable11
noncomputable section
namespace aux_sym_5167.aux_sym_7037
open MvPolynomial V.aux_sym_956 AuxNs5782 Encodable AuxNs1379

theorem aux_sym_4743 : auxDef_6080 := by
  intro T S C
  obtain ⟨AuxStruct292, h_step_46153, h_step_46039⟩ := S.list
  obtain ⟨N, cN, hN⟩ := computable_list_iff_lem_8 C
  obtain ⟨Z, aux_sym_6010, aux_sym_5944⟩ := mvpoly_computable_iff_lem T
  obtain ⟨A, aux_sym_10311, hA⟩ := computable_list_iff_lem_3 T
  obtain ⟨U, h_step_24890, hU⟩ := computable_list_iff_lem_4 T
  obtain ⟨aux_sym_7279, h_step_55951, h_step_27925⟩ := S.prog _ _ N cN
  obtain ⟨aux_sym_5527, h_step_25771, h_step_45590⟩ := S.prog _ _ Z aux_sym_6010
  obtain ⟨aux_sym_2902, h_step_52417, h_step_5078⟩ := S.prog _ _ A aux_sym_10311
  obtain ⟨aux_sym_1121, h_step_24910, hGU⟩ := S.prog _ _ U h_step_24890
  have aux_sym_1990 : AuxNs5212 fun b : ℕ => aux_sym_5527 (AuxStruct292 (b + (AuxStruct292 (b * b + b) + 2) ^ 2)) := by fun_prop
  have h_step_23122 : AuxNs5212 fun b : ℕ => aux_sym_1121 ((b + AuxStruct292 ((b + 2) ^ 2 + 1) + 1) ^ 2) := by fun_prop
  have aux_sym_6470 : AuxNs5212 fun b : ℕ => aux_sym_2902 (AuxStruct292 b) := by fun_prop
  refine ⟨fun b => encode ([[(false, [])]] : List AuxNs44) + aux_sym_5527 (AuxStruct292 (b + (AuxStruct292 (b * b + b) + 2) ^ 2)) + aux_sym_7279 b +
    aux_sym_2902 (AuxStruct292 b) + aux_sym_1121 ((b + AuxStruct292 ((b + 2) ^ 2 + 1) + 1) ^ 2),
    ((((AuxNs5212.const _).add aux_sym_1990).add h_step_55951).add aux_sym_6470).add h_step_23122, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun V p b => AuxNs1379.AuxNs680.mono (complex_list_lem_2 V p) (by omega)
  · exact fun V p b hp => AuxNs1379.AuxNs680.mono (aeval_eq_zero_of_mvpoly_list_lem T h_step_46039 aux_sym_5944 h_step_45590 V p b hp) (by omega)
  · exact fun V R b h => AuxNs1379.AuxNs680.mono (of_complex_list_lem_4 hN h_step_27925 V R b h) (by omega)
  · exact fun V J _ R b aux_sym_5952 h => AuxNs1379.AuxNs680.mono (of_complex_card_lem_5 hA h_step_5078 h_step_46039 V J R b aux_sym_5952 h) (by omega)
  · exact fun V W R b h => AuxNs1379.AuxNs680.mono (exists_of_complex_list_lem S hU hGU h_step_46039 V W R b h) (by omega)
  · intro V R e b h he
    obtain ⟨E, hE, hR⟩ := complex_list_iff_lem S hU hGU h_step_46039 V R e b h he
    exact ⟨E, hE.trans (by omega), hR⟩

end aux_sym_5167.aux_sym_7037
