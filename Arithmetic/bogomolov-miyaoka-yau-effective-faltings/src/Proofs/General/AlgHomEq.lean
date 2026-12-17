import Proofs.General.AuxLemmas744

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
open AuxNs3968

private theorem aux_eq_lem_13066 {R : Type} [CommRing R] {g : ℕ} {C C' : AuxStruct209 R g} (h₁ : C.aux_sym_7455 = C'.aux_sym_7455)
    (h₂ : ∀ j w, C.c j w = C'.c j w) : C = C' := by
  obtain ⟨S, f⟩ := C
  obtain ⟨S', f'⟩ := C'
  dsimp only at h₁
  subst h₁
  congr
  funext j
  ext m
  simpa [AuxStruct209.c] using h₂ j (m + j)

private theorem aux_eq_lem_9847 {R : Type} [CommRing R] {g n : ℕ} {M M' : aux_sym_126 R g n}
    (h₁ : M.toAuxStruct209 = M'.toAuxStruct209) (h₂ : M.val = M'.val) : M = M' := by
  obtain ⟨C, v⟩ := M
  obtain ⟨C', v'⟩ := M'
  dsimp only at h₁ h₂
  subst h₁ h₂
  rfl

private theorem aux_lem_23155 (aux_sym_3477 : ringHomAlgHomDef_10) {K ι : Type} [Field K] {g n : ℕ} (M : aux_sym_126 K g n)
    (M' : ι → aux_sym_126 K g n) (hg : 0 < g) (hs : IsUnit (small g : K)) (hM : M.AuxNs91) (h : M.ringHomDef_38 M') :
    M.toAuxStruct209.ringHomDef_38 fun a => (M' a).toAuxStruct209 := by
  refine ⟨fun a => ?_, fun L _ ρ S b D hD => ?_⟩
  · obtain ⟨b, hb⟩ := h.1 a
    exact ⟨b, hb.1⟩
  · obtain ⟨h_step_54861, -, -⟩ := (aux_sym_3477 K g n M hg hM).2.2.2.2.2.2 L ρ
    have hsL : IsUnit (small g : L) := by simpa using hs.map ρ
    obtain ⟨p, hp, -⟩ := (aux_sym_3477 L g n (M.map ρ) hg h_step_54861).2.2.2.2.2.1 hsL S b D hD
    obtain ⟨a, ha⟩ := h.2 L ρ S b _ hp
    exact ⟨a, congrArg aux_sym_126.toAuxStruct209 ha⟩

theorem aux_lem_6115 : auxDef_1861 := by
  intro aux_sym_5141 aux_sym_2087 aux_sym_3477 O K ι _ _ _ _ _ _ g n M M' D μ Φ hg hs hM aux_sym_8119 hD hiso
  have hsK : IsUnit (small g : K) := by simpa using hs.map (algebraMap O K)
  obtain ⟨a, Dc, Ψ, h_step_3241, aux_sym_9897, hΨ, -⟩ := aux_sym_5141.cells.aux_sym_1192 O K ι g M.toAuxStruct209 (fun a => (M' a).toAuxStruct209)
    D.toAuxStruct209 μ Φ hg hs hM.1 (aux_lem_23155 aux_sym_3477 M M' hg hsK hM aux_sym_8119) hD.1 hiso.1
  choose p hp using fun i =>
    (((aux_sym_2087 O g D.toAuxStruct209 hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.2 Dc 1 Ψ h_step_3241 hΨ).1.exists
  let D' : aux_sym_126 O g n := ⟨Dc, p⟩
  have hD' : D'.AuxNs91 := ⟨h_step_3241, fun i => (hp i).1⟩
  have h_step_39735 : D.AuxNs199 D' 1 Ψ := ⟨hΨ, fun i j => (hp i).2 j⟩
  refine ⟨a, D', Ψ, hD', ?_, h_step_39735⟩
  obtain ⟨h_step_41128, -, h_step_53697⟩ := (aux_sym_3477 O g n D hg hD).2.2.2.2.2.2 K (algebraMap O K)
  obtain ⟨Φ₁, hΦ₁⟩ := h_step_53697 D' 1 Ψ hD' h_step_39735
  rw [map_one] at hΦ₁
  obtain ⟨h_step_26867, -, -⟩ := (aux_sym_3477 O g n D' hg hD').2.2.2.2.2.2 K (algebraMap O K)
  have h_step_55025 := ((aux_sym_3477 K g n M hg hM).2.2.2.1 _ μ Φ h_step_41128 hiso).2.2.2 _ 1 Φ₁ h_step_26867 hΦ₁
  rw [mul_one] at h_step_55025
  obtain ⟨b, -, h_step_29088, h_step_44615, h_step_3591, -⟩ := aux_sym_8119.1 a
  obtain ⟨N, Φ₂, hN, hsN, hΦ₂, -⟩ := (aux_sym_3477 K g n (M' a) hg h_step_29088).2.1 μ
  have hMN := ((aux_sym_3477 K g n M hg hM).2.2.2.1 _ 1 h_step_44615 h_step_29088 h_step_3591).2.2.2 N μ Φ₂ hN hΦ₂
  rw [one_mul] at hMN
  have hc : N.toAuxStruct209 = (D'.map (algebraMap O K)).toAuxStruct209 := by
    refine aux_eq_lem_13066 (hsN.1.trans aux_sym_9897.1.symm) fun j w => ?_
    have := hsN.2 (Sum.inl (j, w))
    simp only [aux_sym_126.aux_sym_201, Sum.elim_inl, AuxNs73.aux_sym_257] at this
    rw [this]
    exact (aux_sym_9897.2 j w).symm
  have h_step_27883 : M.toAuxStruct209.AuxNs199 (D'.map (algebraMap O K)).toAuxStruct209 μ (h_step_44615.trans Φ₂) := hc ▸ hMN.1
  have hΘ := (aux_sym_5141.cells.aux_sym_8896 K g M.toAuxStruct209 μ hM.1).1 _ _ _ hg hsK.ne_zero h_step_27883 h_step_55025.1
  have aux_sym_6589 : N.val = (D'.map (algebraMap O K)).val := by
    funext i
    have hu := (((aux_sym_2087 K g M.toAuxStruct209 hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 _ μ _ h_step_26867.1 h_step_55025.1).1
    refine hu.unique ⟨hc ▸ hN.2 i, fun j => ?_⟩ ⟨h_step_26867.2 i, h_step_55025.2 i⟩
    rw [← hΘ]
    exact hMN.2 i j
  rw [← aux_eq_lem_9847 hc aux_sym_6589]
  exact hsN

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
