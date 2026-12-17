import Proofs.Valuation.ValuationAlgHomNnreal4

namespace aux_sym_5167.AuxNs6291.AuxNs253

open scoped Classical NNReal

theorem aux_lem_27264 : auxDef_11362 := by
  intro cl aux_sym_2765 aux_sym_6762 la aux_sym_1168 L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a i hd hf ha hz
  have le := hM.aux_sym_1508 i a (fun c => by rw [ha c, hM.ext]; exact hd c) hz
  choose s s1 s2 using hM.fld_1338 i
  have key : ∀ h, M.v i h ≤ 1 → M.red i (a (s (M.red i h))) = M.red i (a h) := fun h hh => by
    rw [hM.toAuxStruct159.aux_iff_lem_1135 ((le _).trans (s1 _)) ((le _).trans hh), ← map_sub]
    exact (le _).trans_lt ((hM.toAuxStruct159.aux_iff_lem_1135 (s1 _) hh).1 (s2 _))
  have aux_sym_7098 := fun y => (le _).trans (s1 y)
  have mul : ∀ y y', M.red i (a (s (y * y'))) = y * M.red i (a (s y')) + y' * M.red i (a (s y)) := fun y y' => by
    have := key _ (hM.toAuxStruct159.aux_le_lem_6363 (s1 y) (s1 y'))
    rwa [hM.aux_sym_6601 i _ _ (s1 y) (s1 y'), a.leibniz, smul_eq_mul, smul_eq_mul, hM.aux_sym_3771 i _ _
      (hM.toAuxStruct159.aux_le_lem_6363 (s1 y) (aux_sym_7098 y')) (hM.toAuxStruct159.aux_le_lem_6363 (s1 y') (aux_sym_7098 y)), hM.aux_sym_6601 i _ _ (s1 y) (aux_sym_7098 y'),
      hM.aux_sym_6601 i _ _ (s1 y') (aux_sym_7098 y), s2, s2] at this
  have aux_sym_2745 : ∀ l : L, M.red i (a (s (algebraMap L _ l))) = 0 := fun l => by
    have h : M.v i (a (algebraMap Ω F (algebraMap L Ω l))) < 1 := by rw [ha, hM.ext]; exact hf l
    rw [← hM.aux_sym_4371, key _ (by rw [hM.ext]; exact b.alg_hom_le_lem l), (hM.aux_sym_2057 i _ h.le).2 h]
  let δ : Derivation L (S.K i) (S.K i) := Derivation.mk'
    { toFun := fun y => M.red i (a (s y))
      map_add' := fun y y' => by
        have := key _ ((M.v i).map_add_le (s1 y) (s1 y'))
        rwa [hM.aux_sym_3771 i _ _ (s1 y) (s1 y'), map_add, hM.aux_sym_3771 i _ _ (aux_sym_7098 y) (aux_sym_7098 y'), s2, s2] at this
      map_smul' := fun l y => by simp [Algebra.smul_def, mul, aux_sym_2745] } mul
  have one : ∀ h, M.v i h ≤ 1 → M.red i (a h) = derivationDef_133 M a i * (S.X i).D (M.red i h) := fun h hh => by
    have := congrArg (fun D : Derivation L (S.K i) (S.K i) => D (M.red i h))
      (cl.fld_949 L _ (S.X i).D δ _ (S.X i).hD)
    rw [← key h hh, derivationDef_133, ← key _ (hM.frame i).1, (hM.frame i).2]
    exact this
  refine ⟨one, fun n q hq => ?_⟩
  have z0 := (aux_sym_2765.vertex L Ω F t ht X b S M hM.pre i).2.2
  have h1 : M.v i (X.D (a (M.z i)) / X.D (M.z i)) ≤ 1 := by
    rw [div_eq_inv_mul]
    exact (hM.aux_sym_1508 i (aux_sym_31 X (X.D (M.z i))⁻¹) (by simp) (by simp [z0]) _).trans hz
  have h2 := (aux_sym_6762 L Ω F t ht hg X b S M hM).1 i _ hz
  rw [AuxStruct121.aux_sym_8801, zpow_one] at h2
  obtain ⟨h3, h4⟩ := aux_sym_925 hM (aux_lem_26779 n) (hM.toAuxStruct159.aux_le_lem_6363 h1 hq)
  rw [Algebra.smul_def, map_intCast, ← mul_assoc] at h3 h4
  rw [AuxStruct121.aux_sym_4658, AuxStruct121.aux_sym_8801, (((la Ω F X).2.2.2 d a ha).2 n _ q z0)]
  refine ⟨(M.v i).map_add_le ((le _).trans hq) h3, ?_⟩
  rw [hM.aux_sym_3771 i _ _ ((le _).trans hq) h3, h4, hM.aux_sym_6601 i _ _ h1 hq, h2, one _ hq]
  simp [auxDef_10302, aux_decl_27, (S.X i).hD, AuxStruct121.aux_sym_8801, derivationDef_133, Algebra.smul_def, mul_assoc]

end aux_sym_5167.AuxNs6291.AuxNs253
