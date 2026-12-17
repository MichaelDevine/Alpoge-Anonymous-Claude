import Proofs.General.AuxLemmas744

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109.LaurentRingHomNs
open AuxNs3968
open HahnSeries (single)

theorem eq_of_ring_hom_lem_124 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g n : ℕ} (M : aux_sym_126 R g n)
    (ρ : R →+* R') (ρ' : R' →+* R'') : (M.map ρ).map ρ' = M.map (ρ'.comp ρ) := by
  rfl

theorem aux_exists_lem_295 (aux_sym_5141 : AuxStruct306) (aux_sym_2087 : aux_decl_999)
    {R ι : Type} [CommRing R] {g n : ℕ} (M : aux_sym_126 R g n) (C' : ι → AuxStruct209 R g) (hg : 0 < g)
    (h_step_41736 : IsUnit (small g : R)) (hM : M.AuxNs91) (aux_sym_8119 : M.toAuxStruct209.ringHomDef_38 C') :
    ∃ p : ι → Fin n → ℕ → R, M.ringHomDef_38 fun a => ⟨C' a, p a⟩ := by
  have hS := aux_sym_5141.cells.aux_sym_10313
  have key : ∀ a, ∃ (b : Fin (2 * g) → R) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), M.toAuxStruct209.AuxNs6072 (C' a).aux_sym_7455 b (C' a) ∧
      M.toAuxStruct209.AuxNs199 (C' a) 1 Φ ∧ Φ (M.aux_sym_262 b) = single (-(2 * g : ℕ) : ℤ) 1 := by
    intro a
    obtain ⟨b, hb⟩ := aux_sym_8119.1 a
    obtain ⟨Φ, hΦ, h_step_10210⟩ := hb.1.2.2.2
    exact ⟨b, Φ, hb, hΦ, h_step_10210⟩
  choose b Φ h_step_2799 hiso h_step_10210 using key
  have aux_sym_4295 : ∀ a (i : Fin n), ∃ q : ℕ → R, aux_decl_954 (C' a) q ∧ ∀ j, M.val i j = aux_sym_42 q (Φ a (M.f j)) := by
    intro a i
    obtain ⟨q, hq, -⟩ := ((aux_sym_2087 R g M.toAuxStruct209 hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 (C' a) 1 (Φ a)
      (h_step_2799 a).1.2.1 (hiso a) |>.1
    exact ⟨q, hq⟩
  choose q hq hqv using aux_sym_4295
  refine ⟨q, fun a => ⟨b a, h_step_2799 a, ⟨(h_step_2799 a).1.2.1, fun i => hq a i⟩, Φ a, ⟨hiso a, fun i j => hqv a i j⟩, h_step_10210 a⟩,
    fun L _ ρ S b' D hD => ?_⟩
  obtain ⟨a, h_step_47264⟩ := aux_sym_8119.2 L ρ S b' D.toAuxStruct209 hD.1
  refine ⟨a, ?_⟩
  have hva : (C' a).AuxNs91 := (h_step_2799 a).1.2.1
  have hML := (hS.aux_sym_9134 R g M.toAuxStruct209 hM.1).2.2.2.2.2.1 L ρ
  have aux_sym_7773 := (hS.aux_sym_9134 R g (C' a) hva).2.2.2.2.2.1 L ρ
  obtain ⟨Φ', h_step_43071, hcomm⟩ := (((hS.aux_sym_7914 R).2 1).2 (Φ a) (hiso a).1).2.2.1 L ρ
  have h_step_42482 : (M.toAuxStruct209.map ρ).AuxNs199 ((C' a).map ρ) (Units.map (ρ : R →* L) 1) Φ' :=
    hML.2.2.2.2 (C' a) 1 (Φ a) Φ' hva (hiso a) h_step_43071 hcomm
  rw [map_one] at h_step_42482
  obtain ⟨Φ₁, hΦ₁, -⟩ := hD.2.2
  have h_step_8349 : (small g : L) ≠ 0 := by
    have := (h_step_41736.map ρ).ne_zero
    simpa using this
  have h_step_4284 : Φ₁ = Φ' := by
    have h1 : (M.toAuxStruct209.map ρ).AuxNs199 ((C' a).map ρ) 1 Φ₁ := by
      rw [← h_step_47264]
      exact hΦ₁.1
    exact (aux_sym_5141.cells.aux_sym_8896 L g (M.toAuxStruct209.map ρ) 1 hML.1).1 _ _ _ hg h_step_8349 h1 h_step_42482
  have aux_sym_1515 : ∀ i, D.val i = ρ ∘ q a i := by
    intro i
    have hP := (aux_sym_2087 R g M.toAuxStruct209 hM.1).2 (M.val i) (hM.2 i)
    have hPL := (aux_sym_2087 L g (M.toAuxStruct209.map ρ) hML.1).2 (ρ ∘ M.val i) (hP.2.2.2.2.1 L ρ).1
    have huniq := (hPL.2.2.2.2.2 ((C' a).map ρ) 1 Φ' aux_sym_7773.1 h_step_42482).1
    have hQ := (aux_sym_2087 R g (C' a) hva).2 (q a i) (hq a i)
    refine huniq.unique ⟨?_, fun j => ?_⟩ ⟨(hQ.2.2.2.2.1 L ρ).1, fun j => ?_⟩
    · rw [← h_step_47264]
      exact hD.2.1.2 i
    · rw [← h_step_4284]
      exact hΦ₁.2 i j
    · change ρ (M.val i j) = _
      rw [hqv a i j, ← (hQ.2.2.2.2.1 L ρ).2, ← hcomm]
      rfl
  cases D with
  | mk C v =>
    change C = (C' a).map ρ at h_step_47264
    subst h_step_47264
    change (⟨(C' a).map ρ, v⟩ : aux_sym_126 L g n) = ⟨(C' a).map ρ, fun i => ρ ∘ q a i⟩
    congr 1
    funext i
    exact aux_sym_1515 i

theorem of_ring_hom_lem_157 (aux_sym_3477 : ringHomAlgHomDef_10) {K K' ι : Type} [Field K] [Field K'] (ρ : K →+* K')
    {g n : ℕ} (hg : 0 < g) {M : aux_sym_126 K g n} {M' : ι → aux_sym_126 K g n} (hM : M.AuxNs91)
    (h : M.ringHomDef_38 M') : (M.map ρ).ringHomDef_38 (fun a => (M' a).map ρ) := by
  refine ⟨fun a => ?_, fun L _ ρ' S b D hD => ?_⟩
  · obtain ⟨b, hb⟩ := h.1 a
    exact ⟨ρ ∘ b, ((aux_sym_3477 K g n M hg hM).2.2.2.2.2.2 K' ρ).2.1 _ _ _ hb⟩
  · rw [eq_of_ring_hom_lem_124] at hD
    obtain ⟨a, ha⟩ := h.2 L (ρ'.comp ρ) S b D hD
    exact ⟨a, by rw [ha, eq_of_ring_hom_lem_124]⟩

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109.LaurentRingHomNs
