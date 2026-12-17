module

public import Proofs.Measure.MeasureGaloisNumberFieldDefs11
public import Proofs.Galois.GaloisNumberFieldDist12
public import Proofs.Metric.DistNnreal4
public import Proofs.Measure.MeasureGaloisNumberFieldLe246

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs2966.GaloisNumberFieldNs131
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {c : FinsetStruct h.toExt} {p : aux_sym_360 L}
  (S : AuxNs2966 h c p)

theorem le_of_dist_lem_19 {u u' u'' α β β' : h.W.M.F} (hu : AuxNs305.AuxNs6591 h u) (hu' : AuxNs305.AuxNs6591 h u')
    (hu'' : AuxNs305.AuxNs6591 h u'') (h_step_768 : aux_sym_6440.aux_sym_9799 u u') (h_step_53278 : aux_sym_6440.aux_sym_9799 u u'') (hα : aux_sym_6440.AuxNs5301 u u' α)
    (hβ' : aux_sym_6440.AuxNs5301 u u' β') (hβ : aux_sym_6440.AuxNs5301 u u'' β) {o : ℝ} (hd : dist (β ⊞₂ u) (β' ⊞₂ u) ≤ o) :
    aux_sym_6129 (S.aux_sym_27 α) (S.aux_sym_27 β) ≤ aux_sym_6129 (S.aux_sym_27 α) (S.aux_sym_27 β') + aux_sym_2804 α * o := by
  obtain ⟨-, -, hb⟩ := MeasureGaloisNs78.aux_eq_lem_16120 S hu hu'' h_step_53278 hβ
  obtain ⟨h_step_7325, -, hb'⟩ := MeasureGaloisNs78.aux_eq_lem_16120 S hu hu' h_step_768 hβ'
  obtain ⟨hka, -, -⟩ := MeasureGaloisNs78.aux_eq_lem_16120 S hu hu' h_step_768 hα
  have hr' := MeasureGaloisNs78.aux_lem_13213 S hu hu' h_step_768
  have hd' : dist (S.aux_sym_27 (β ⊞₂ u)) (S.aux_sym_27 (β' ⊞₂ u)) ≤ o := (aux_sym_5890.dist_le_lem_162 S.res _ _).trans hd
  rw [hb, hb'] at hd'
  have h1 : aux_sym_6129 (S.aux_sym_27 β ⊞₂ S.aux_sym_27 u) (S.aux_sym_27 α) - aux_sym_6129 (S.aux_sym_27 β' ⊞₂ S.aux_sym_27 u) (S.aux_sym_27 α) ≤
      dist (S.aux_sym_27 β ⊞₂ S.aux_sym_27 u) (S.aux_sym_27 β' ⊞₂ S.aux_sym_27 u) * aux_sym_2804 (S.aux_sym_27 α) :=
    aux_sym_9833.dist_le_lem_5 (S.aux_sym_27 β ⊞₂ S.aux_sym_27 u) (S.aux_sym_27 β' ⊞₂ S.aux_sym_27 u) (S.aux_sym_27 α)
  have hn : aux_sym_2804 (S.aux_sym_27 α) = aux_sym_2804 α := (aux_sym_5890.aux_eq_lem_3563 S.res α).2
  have h2 : aux_sym_6129 (S.aux_sym_27 α) (S.aux_sym_27 β' ⊞₂ S.aux_sym_27 u) = aux_sym_6129 (S.aux_sym_27 α) (S.aux_sym_27 β') + aux_sym_6129 (S.aux_sym_27 α) (S.aux_sym_27 u) :=
    hr'.aux_lem_27896 h_step_7325 hka
  have h3 : aux_sym_6129 (S.aux_sym_27 α) (S.aux_sym_27 β) + aux_sym_6129 (S.aux_sym_27 α) (S.aux_sym_27 u) ≤ aux_sym_6129 (S.aux_sym_27 α) (S.aux_sym_27 β ⊞₂ S.aux_sym_27 u) :=
    aux_sym_10020.aux_lem_27896 (S.aux_sym_27 α) (S.aux_sym_27 β) (S.aux_sym_27 u)
  have h4 : dist (S.aux_sym_27 β ⊞₂ S.aux_sym_27 u) (S.aux_sym_27 β' ⊞₂ S.aux_sym_27 u) * aux_sym_2804 α ≤ o * aux_sym_2804 α :=
    mul_le_mul_of_nonneg_right hd' (aux_sym_6881 α)
  rw [aux_sym_876 (S.aux_sym_27 β ⊞₂ S.aux_sym_27 u), aux_sym_876 (S.aux_sym_27 β' ⊞₂ S.aux_sym_27 u), hn] at h1
  linarith

end aux_sym_10207.AuxNs2966.GaloisNumberFieldNs131
