module
public import Proofs.ArtinGalois.SchemeSettingAttributeArtinGaloisEq

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

section

attribute [-instance] SchemesCurvesNs610.witt_eq_lem_2

theorem log_height_eq_lem_50 : LogHeightStruct2 := by
  intro F _ _ x
  rw [Height.logHeight₁_eq_logHeight, Height.logHeight_swap]

end

end Arithmetic2.V.SchemeSetting
