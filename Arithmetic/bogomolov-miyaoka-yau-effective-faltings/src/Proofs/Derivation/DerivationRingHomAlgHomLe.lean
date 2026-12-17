import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly79
import Proofs.Submodule.SubmoduleLocalRingAlgHom
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs4657.DerivationRingHomNs3

open aux_sym_5167.AuxNs6291

section Regular

variable {K L : Type} [Field K] [Field L] [Algebra K L] [AuxNs699 K L]

theorem aux_sym_5069 (hL : AuxNs2638) (Y : Frame K L) (P : aux_sym_9762 K L) (hx : P.aux_decl_218 0 Y.x) :
    0 ≤ Y.K P := by
  have hM := hL.aux_sym_7194
  have hz := P.aux_eq_lem_12895 hL.fld_1474
  have h_step_18726 := P.aux_ne_zero_lem_266 hL.fld_1474
  have h_step_47719 := hL.fld_1197 K L Y P P.aux_sym_350 hz
  by_contra hneg
  replace hneg := not_le.mp hneg
  have hDz : P.aux_decl_218 0 (Y.D P.aux_sym_350) := Or.inr (by omega)
  have h_step_1592 : ∀ f ∈ P.R, Y.D f ∈ P.R := by
    have h := (hL.fld_264 K L P P.aux_sym_350 (Y.D.restrictScalars ℤ) 0 hz (fun c => by simp)).1
    exact fun f hf => h.mpr ((hL.aux_sym_1768 K L P _).mpr hDz) f hf
  have h_step_5401 : ∀ f, P.aux_decl_218 0 f → P.aux_decl_218 0 (Y.D f) := fun f hf =>
    (hL.aux_sym_1768 K L P _).mp (h_step_1592 f ((hL.aux_sym_1768 K L P f).mpr hf))
  set t := Y.x - algebraMap K L (P.val Y.x) with ht
  have aux_sym_799 : P.aux_decl_218 1 t := P.aux_sym_1310 hL.aux_sym_7926 hx
  have h_step_21322 : Y.D t = 1 := by rw [ht, map_sub, Y.hD, Y.D.map_algebraMap, sub_zero]
  have aux_sym_9449 : t ≠ 0 := fun h => by rw [h, map_zero] at h_step_21322; exact zero_ne_one h_step_21322
  have h_step_26621 : 1 ≤ P.aux_sym_61 t := aux_sym_799.resolve_left aux_sym_9449
  rcases h_step_26621.lt_or_eq with h2 | h1
  ·
    set w := t / P.aux_sym_350 with hw
    have hw0 : w ≠ 0 := div_ne_zero aux_sym_9449 h_step_18726
    have hw1 : P.aux_decl_218 1 w := Or.inr (by rw [hw, P.aux_eq_lem_10546 hM aux_sym_9449 h_step_18726, hz]; omega)
    have h_step_50472 : t = P.aux_sym_350 * w := by rw [hw]; field_simp
    have hsum : P.aux_decl_218 1 (P.aux_sym_350 • Y.D w + w • Y.D P.aux_sym_350) := by
      refine hL.aux_sym_3120 K L P 1 _ _ ?_ ?_
      · simpa using P.aux_sym_1014 hM (Or.inr hz.ge : P.aux_decl_218 1 P.aux_sym_350) (h_step_5401 w (P.aux_lem_27824 (by norm_num) hw1))
      · simpa using P.aux_sym_1014 hM hw1 hDz
    rw [← Derivation.leibniz, ← h_step_50472, h_step_21322] at hsum
    rcases hsum with h | h
    · exact one_ne_zero h
    · rw [P.aux_lem_603 hM] at h
      omega
  ·
    have h := hL.fld_1197 K L Y P t h1.symm
    rw [h_step_21322, P.aux_lem_603 hM] at h
    omega

end Regular

section Ext

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] {i : k →+* k'} {j : F →+* F'}

theorem derivation_lem_3 (hA : derivationLinIndepRingHomDef) (hE : AuxNs5990 i j) (X : Frame k F) :
    ∃ D' : Derivation k' F' F', ∀ f, D' (j f) = j (X.D f) := by
  obtain ⟨-, -, -, -, -, -, -, h_step_10585⟩ := hA k F k' F' i j hE
  obtain ⟨a, ha, hj⟩ := h_step_10585 0 (X.D.restrictScalars ℤ) 0 (fun c => by simp) (fun c => by simp)
  have h0 : ∀ c, a (algebraMap k' F' c) = 0 := fun c => by rw [ha c]; simp
  refine ⟨{ toFun := a
            map_add' := map_add a
            map_smul' := fun c f => by
              simp only [RingHom.id_apply, Algebra.smul_def, Derivation.leibniz, h0,
                Algebra.algebraMap_self, mul_zero, add_zero]
            map_one_eq_zero' := a.map_one_eq_zero
            leibniz' := a.leibniz }, fun f => ?_⟩
  exact (hj f).trans (by simp)

omit [IsAlgClosed k'] in
theorem aux_eq_lem_984 (hL : AuxNs2638) [AuxNs699 k' F'] (X : Frame k F) (X' : Frame k' F')
    (hD : ∀ f, X'.D (j f) = j (X.D f)) (P : aux_sym_9762 k F) (P' : aux_sym_9762 k' F')
    (h : ∀ f, P'.aux_sym_61 (j f) = P.aux_sym_61 f) : X'.K P' = X.K P := by
  have hz := P.aux_eq_lem_12895 hL.fld_1474
  have hz' : P'.aux_sym_61 (j P.aux_sym_350) = 1 := by rw [h, hz]
  rw [hL.fld_1197 k' F' X' P' _ hz', hL.fld_1197 k F X P _ hz, hD, h]

theorem aux_eq_zero_lem_1173 (hL : AuxNs2638) (hA : derivationLinIndepRingHomDef) (hE : AuxNs5990 i j) (X : Frame k F)
    (X' : Frame k' F') (hx : X'.x = j X.x) (hD : ∀ f, X'.D (j f) = j (X.D f)) (P' : aux_sym_9762 k' F')
    (h : ∀ f, P'.aux_decl_218 0 (j f)) : X'.K P' = 0 := by
  obtain ⟨hC', hg, -, -, hPl, h_step_32599, -, -⟩ := hA k F k' F' i j hE
  have := hC'
  have hM := hL.aux_sym_7194
  have h_step_51991 : ∀ P : aux_sym_9762 k F, ∃ Q : aux_sym_9762 k' F', (∀ f, Q.aux_sym_61 (j f) = P.aux_sym_61 f) ∧
      ∀ Q' : aux_sym_9762 k' F', (∀ f, Q'.aux_sym_61 (j f) = P.aux_sym_61 f) → Q' = Q := h_step_32599
  choose φ hφ hu using h_step_51991
  have hinj : Function.Injective φ := by
    intro P Q hPQ
    apply aux_sym_9762.aux_eq_lem_15170
    ext f
    have hf : P.aux_sym_61 f = Q.aux_sym_61 f := by rw [← hφ P f, ← hφ Q f, hPQ]
    rw [hL.aux_sym_1768 k F P f, hL.aux_sym_1768 k F Q f]
    simp only [aux_sym_9762.aux_decl_218, hf]
  have hnon : ∀ Q : aux_sym_9762 k' F', Q ∉ Set.range φ → 0 ≤ X'.K Q := by
    intro Q hQ
    rcases hPl Q with ⟨P, hP⟩ | aux_sym_9943
    · exact absurd ⟨P, (hu P Q hP).symm⟩ hQ
    · exact aux_sym_5069 hL X' Q (by rw [hx]; exact aux_sym_9943 X.x)
  have aux_sym_3171 : ∀ P, X'.K (φ P) = X.K P := fun P => aux_eq_lem_984 hL X X' hD P (φ P) (hφ P)
  set N : AuxNs84 k' F' := X'.K - Finsupp.mapDomain φ X.K with hN
  have aux_sym_6804 : ∀ Q, 0 ≤ N Q := by
    intro Q
    by_cases hQ : Q ∈ Set.range φ
    · obtain ⟨P, rfl⟩ := hQ
      simp [hN, Finsupp.mapDomain_apply_of_injective hinj, aux_sym_3171]
    · simp [hN, Finsupp.mapDomain_of_notMem_range _ _ hQ, hnon Q hQ]
  have aux_sym_8921 : N.aux_sym_377 = 0 := by
    rw [hN, AuxNs84.aux_lem_22815, hL.fld_1093 k' F' X', hg, ← hL.fld_1093 k F X]
    unfold AuxNs84.aux_sym_377
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact sub_self _
  have hs : ∑ Q ∈ N.support, N Q = 0 := aux_sym_8921
  have h_step_55697 : ∀ Q, N Q = 0 := by
    intro Q
    by_contra hQ
    exact hQ ((Finset.sum_eq_zero_iff_of_nonneg fun Q _ => aux_sym_6804 Q).mp hs Q
      (Finsupp.mem_support_iff.mpr hQ))
  have hP' : P' ∉ Set.range φ := by
    rintro ⟨P, rfl⟩
    have hp0 := P.aux_ne_zero_lem_266 hL.fld_1474
    rcases h P.aux_sym_350⁻¹ with h0 | h0
    · exact inv_ne_zero hp0 ((map_eq_zero j).mp h0)
    · rw [hφ, P.aux_eq_lem_15486 hM hp0, P.aux_eq_lem_12895 hL.fld_1474] at h0
      omega
  simpa [hN, Finsupp.mapDomain_of_notMem_range _ _ hP'] using h_step_55697 P'

end Ext

end aux_sym_5167.AuxNs6291.AuxNs4657.DerivationRingHomNs3

namespace aux_sym_5167.AuxNs6291.AuxNs4657

open aux_sym_5167.AuxNs6291 DerivationRingHomNs3

theorem aux_lem_22413 : auxDef_9357 := by
  intro hL hA k F k' F' _ _ _ _ _ _ _ _ i j hE X
  obtain ⟨hC', -, -, -, -, -, h_step_14446, -⟩ := hA k F k' F' i j hE
  have := hC'
  obtain ⟨D', hD'⟩ := derivation_lem_3 hA hE X
  let X' : Frame k' F' := ⟨j X.x, D', by rw [hD', X.hD, map_one]⟩
  refine ⟨X', rfl, hD', fun n => ?_⟩
  refine h_step_14446 (n • X.K + 0) (n • X'.K + 0) (fun P P' h => ?_) (fun P' h => ?_)
  · simp [aux_eq_lem_984 hL X X' hD' P P' h]
  · simp [aux_eq_zero_lem_1173 hL hA hE X X' rfl hD' P' h]

end aux_sym_5167.AuxNs6291.AuxNs4657
