import Proofs.IntermediateField.IntermediateFieldDerivationTrace

namespace aux_sym_5167.AuxNs6291

open scoped Classical

namespace IdealLocalRingNs2

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

private theorem aux_iff_lem_1996 (φ : AuxNs1877 k F F') (P : aux_sym_9762 k F) (a : F) :
    φ.σ a ∈ (P.aux_sym_166 φ).R ↔ a ∈ P.R := by
  change φ.σ a ∈ P.R.comap φ.σ.symm.toRingHom ↔ _
  rw [ValuationSubring.mem_comap]
  simp

private def ringHomComapDef_4 (φ : AuxNs1877 k F F') (P : aux_sym_9762 k F) :
    P.R ≃+* (P.aux_sym_166 φ).R where
  toFun x := ⟨φ.σ x, (aux_iff_lem_1996 φ P x).mpr x.2⟩
  invFun y := ⟨φ.σ.symm y, by
    have hy := y.2
    change (y : F') ∈ P.R.comap φ.σ.symm.toRingHom at hy
    rw [ValuationSubring.mem_comap] at hy
    simpa using hy⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_mul' x y := by ext; simp
  map_add' x y := by ext; simp

private theorem aux_eq_lem_13328 (φ : AuxNs1877 k F F') (P : aux_sym_9762 k F) (a : F) :
    (P.aux_sym_166 φ).localRingDef_6 (φ.σ a) = P.localRingDef_6 a := by
  unfold aux_sym_9762.localRingDef_6
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  have aux_sym_5406 : ∀ ha : a ∈ P.R, (⟨a, ha⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ n ↔
      ringHomComapDef_4 φ P ⟨a, ha⟩ ∈ IsLocalRing.maximalIdeal (P.aux_sym_166 φ).R ^ n := by
    intro ha
    rw [← IsLocalRing.map_ringEquiv_maximalIdeal (ringHomComapDef_4 φ P), ← Ideal.map_pow]
    exact Ideal.apply_mem_of_equiv_iff.symm
  constructor
  · rintro ⟨h, hn⟩
    have ha : a ∈ P.R := (aux_iff_lem_1996 φ P a).mp h
    exact ⟨ha, (aux_sym_5406 ha).mpr hn⟩
  · rintro ⟨ha, hn⟩
    exact ⟨(aux_iff_lem_1996 φ P a).mpr ha, (aux_sym_5406 ha).mp hn⟩

private theorem aux_eq_lem_15909 (φ : AuxNs1877 k F F') (P : aux_sym_9762 k F) (a : F) :
    (P.aux_sym_166 φ).aux_sym_61 (φ.σ a) = P.aux_sym_61 a := by
  unfold aux_sym_9762.aux_sym_61
  rw [show (φ.σ a)⁻¹ = φ.σ a⁻¹ from (map_inv₀ φ.σ a).symm, aux_eq_lem_13328, aux_eq_lem_13328]
  simp only [aux_iff_lem_1996]

private theorem aux_iff_lem_290 (φ : AuxNs1877 k F F') (P : aux_sym_9762 k F) (n : ℤ) (a : F) :
    (P.aux_sym_166 φ).aux_decl_218 n (φ.σ a) ↔ P.aux_decl_218 n a := by
  unfold aux_sym_9762.aux_decl_218
  rw [aux_eq_lem_15909]
  simp

private theorem eq_of_alg_hom_lem_64 [AuxNs699 k F] (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173)
    (P : aux_sym_9762 k F) {a : F} {c d : k} (hc : P.aux_decl_218 1 (a - algebraMap k F c))
    (hd : P.aux_decl_218 1 (a - algebraMap k F d)) : c = d := by
  have h := P.aux_sym_3675 hM hA hd hc
  have h2 : a - algebraMap k F d - (a - algebraMap k F c) = algebraMap k F (c - d) := by
    rw [map_sub]; ring
  rw [h2] at h
  exact sub_eq_zero.mp (P.eq_zero_of_alg_hom_lem_28 hC h)

private theorem aux_eq_lem_2438 [AuxNs699 k F] (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173)
    (φ : AuxNs1877 k F F') (P : aux_sym_9762 k F) (a : F) :
    (P.aux_sym_166 φ).val (φ.σ a) = φ.τ (P.val a) := by
  have hcong : ∀ c : k, (P.aux_sym_166 φ).aux_decl_218 1 (φ.σ a - algebraMap k F' c) ↔
      P.aux_decl_218 1 (a - algebraMap k F (φ.τ.symm c)) := by
    intro c
    have hs : φ.σ a - algebraMap k F' c = φ.σ (a - algebraMap k F (φ.τ.symm c)) := by
      rw [map_sub, φ.comm, RingEquiv.apply_symm_apply]
    rw [hs, aux_iff_lem_290]
  unfold aux_sym_9762.val
  by_cases h : ∃ c : k, P.aux_decl_218 1 (a - algebraMap k F c)
  · have h' : ∃ c : k, (P.aux_sym_166 φ).aux_decl_218 1 (φ.σ a - algebraMap k F' c) := by
      obtain ⟨c, hc⟩ := h
      exact ⟨φ.τ c, (hcong _).mpr (by simpa using hc)⟩
    rw [dite_eq_left h, dite_eq_left h',
      eq_of_alg_hom_lem_64 hM hA hC P (Classical.choose_spec h) ((hcong _).mp (Classical.choose_spec h'))]
    simp
  · have h' : ¬∃ c : k, (P.aux_sym_166 φ).aux_decl_218 1 (φ.σ a - algebraMap k F' c) :=
      fun ⟨c, hc⟩ => h ⟨_, (hcong c).mp hc⟩
    rw [dite_eq_right h, dite_eq_right h', map_zero]

end IdealLocalRingNs2

theorem aux_lem_12623 : auxDef_951 := by
  intro hM hA hC _ k F F' _ _ _ _ _ _ φ P f
  exact ⟨IdealLocalRingNs2.aux_eq_lem_15909 φ P f, IdealLocalRingNs2.aux_eq_lem_2438 hM hA hC φ P f⟩

end aux_sym_5167.AuxNs6291
