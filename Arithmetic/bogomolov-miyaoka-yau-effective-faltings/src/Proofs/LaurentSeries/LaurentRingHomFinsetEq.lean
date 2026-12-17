import Proofs.LaurentSeries.LaurentAlgHomSubalgebraEq
import Proofs.General.AuxDefs45

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs1907

open AuxNs3968.AuxNs4853
open AuxNs3968.AuxNs4853 Set Cone AuxNs3968
open scoped LaurentSeries

namespace AuxNs3898

variable {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ}

theorem coeff_eq_of_laurent_ring_hom_lem (ρ : R →+* R') (y : R⸨X⸩) (k : ℤ) : (y.map ρ).coeff k = ρ (y.coeff k) := rfl

theorem eq_of_ring_hom_lem_264 (C : AuxStruct209 R g) (ρ : R →+* R') {a : ℕ} (b : Fin a → R) :
    (C.map ρ).aux_sym_262 (ρ ∘ b) = (C.aux_sym_262 b).map ρ := by
  ext k
  simp [AuxStruct209.aux_sym_262, AuxStruct209.map, map_sum]

theorem eq_of_ring_hom_lem_154 (ρ : R →+* R') (m : ℤ) :
    (HahnSeries.single m (1 : R)).map ρ = HahnSeries.single m (1 : R') := by
  ext k
  rw [coeff_eq_of_laurent_ring_hom_lem, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

theorem of_ring_hom_lem_37 (pl : aux_decl_999) (cells : AuxNs3968.AuxNs204.AuxNs66) {M : aux_sym_126 R g n} (hM : M.AuxNs91)
    (ρ : R →+* R') : (M.map ρ).AuxNs91 :=
  ⟨((cells.aux_sym_10313.aux_sym_9134 R g M.toAuxStruct209 hM.1).2.2.2.2.2.1 R' ρ).1,
    fun i => (((pl R g M.toAuxStruct209 hM.1).2 _ (hM.2 i)).2.2.2.2.1 R' ρ).1⟩

theorem of_ring_hom_lem_228 (pl : aux_decl_999) (cells : AuxNs3968.AuxNs204.AuxNs66) {M D : aux_sym_126 R g n}
    (hM : M.AuxNs91) {S : Finset ℕ} {b : Fin (2 * g) → R} (h : M.AuxNs6072 S b D) (ρ : R →+* R') :
    (M.map ρ).AuxNs6072 S (ρ ∘ b) (D.map ρ) := by
  obtain ⟨⟨⟨hb, -, hS, -⟩, hN, aux_sym_5952⟩, hD, Φ, ⟨hI, aux_sym_6589⟩, hΦ⟩ := h
  obtain ⟨Φ', h_step_43071, h_step_39496⟩ := ((cells.aux_sym_10313.aux_sym_7914 R).2 1).2 Φ hI.1 |>.2.2.1 R' ρ
  have h_step_37681 := (cells.aux_sym_10313.aux_sym_9134 R g M.toAuxStruct209 hM.1).2.2.2.2.2.1 R' ρ |>.2.2.2.2
    D.toAuxStruct209 1 Φ Φ' hD.1 hI h_step_43071 h_step_39496
  have h_step_48837 := (cells.aux_sym_10313.aux_sym_9134 R g D.toAuxStruct209 hD.1).2.2.2.2.2.1 R' ρ
  rw [map_one] at h_step_37681
  have aux_sym_875 : Φ' ((M.map ρ).aux_sym_262 (ρ ∘ b)) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 := by
    show Φ' ((M.toAuxStruct209.map ρ).aux_sym_262 (ρ ∘ b)) = _
    rw [eq_of_ring_hom_lem_264, h_step_39496, hΦ, eq_of_ring_hom_lem_154]
  refine ⟨⟨⟨fun h hh => ?_, h_step_48837.1, hS, Φ', h_step_37681, aux_sym_875⟩, h_step_48837.2.2.1 hN, ?_⟩,
    of_ring_hom_lem_37 pl cells hD ρ, Φ', ⟨h_step_37681, fun i j => ?_⟩, aux_sym_875⟩
  · show ρ (b h) = 0
    rw [hb h hh, map_zero]
  · show IsUnit (D.toAuxStruct209.map ρ).aux_sym_211
    rw [h_step_48837.2.1]
    exact aux_sym_5952.map ρ
  · show ρ (M.val i j) = aux_sym_42 (ρ ∘ D.val i) (Φ' ((M.f j).map ρ))
    rw [h_step_39496, aux_sym_6589 i j]
    exact ((((pl R g D.toAuxStruct209 hD.1).2 _ (hD.2 i)).2.2.2.2.1 R' ρ).2 (Φ (M.f j))).symm

end AuxNs3898

theorem AuxNs3898 : auxDef_8445 := by
  intro aux_sym_7778 g n R R' ι _ _ ρ M _ _ hM
  refine ⟨AuxNs3898.of_ring_hom_lem_37 aux_sym_7778.aux_sym_2087 aux_sym_7778.cells hM ρ,
    fun S b D h => AuxNs3898.of_ring_hom_lem_228 aux_sym_7778.aux_sym_2087 aux_sym_7778.cells hM h ρ,
    fun M' aux_sym_8119 => ⟨fun a => ?_, fun L _ ρ' S b D hD => ?_⟩⟩
  · obtain ⟨b, hb⟩ := aux_sym_8119.1 a
    exact ⟨ρ ∘ b, AuxNs3898.of_ring_hom_lem_228 aux_sym_7778.aux_sym_2087 aux_sym_7778.cells hM hb ρ⟩
  · obtain ⟨a, rfl⟩ := aux_sym_8119.2 L (ρ'.comp ρ) S b D hD
    exact ⟨a, rfl⟩

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs1907
