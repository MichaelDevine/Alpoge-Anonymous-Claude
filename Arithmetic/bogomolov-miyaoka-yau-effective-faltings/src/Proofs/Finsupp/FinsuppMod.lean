import Proofs.IntermediateField.IntermediateFieldValuationDerivation30

namespace aux_sym_5167.AuxNs6291

def auxDef_6194 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F]
  (t : Ω), AuxNs311 L t → ∀ X : Frame Ω F, ∃ C : AuxNs409 L F t, C.X = X

def auxDef_4161 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
  [AuxNs699 Ω F] (t : Ω), AuxNs311 L t → 2 ≤ aux_sym_2928 Ω F → ∀ (X : Frame Ω F) (b : aux_sym_3292 L t),
    ∃ (S : AuxNs5357 L) (M : AuxStruct121 Ω F S), AuxNs6188 X b.1 M ∧ S.auxDef_3918 ∧ S.AuxNs4271

def auxDef_12150 : Prop := auxDef_6787 fun _ _ _ _ _ _ _ _ _ _ C => AuxNs1126 (C.ν 1) (C.X.R 1 0) ∧
  aux_sym_2348 (C.ν 1) (C.X.R 1 0) = C.la ∧ ∀ n ≥ (1 : ℤ), aux_sym_2348 (C.ν n) (C.X.R n 0) =
    (6 * n ^ 2 - 6 * n + 1) * aux_sym_2348 (C.ν 1) (C.X.R 1 0) - n * (n - 1) / 2 * C.aux_decl_190

namespace AuxNs105

def finsuppDef_21 : Prop := valuationNnrealDef_11 fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ x, M.sp x ∉ S.aux_decl_114 → ∀ k ≥ (1 : ℤ),
  ∀ y ∈ S.aux_sym_4509 1 (M.push (Finsupp.single x k)),
    ∃ q ∈ X.R 1 (Finsupp.single x k), (∀ i, M.aux_sym_4658 X 1 i q ≤ 1) ∧ M.aux_sym_8801 X 1 q = y

def auxDef_12398 : Prop := auxDef_6787 fun _ _ _ _ _ _ _ _ _ _ C => AuxNs1126 (C.ν 1) (C.X.R 1 0)

end AuxNs105

end aux_sym_5167.AuxNs6291
