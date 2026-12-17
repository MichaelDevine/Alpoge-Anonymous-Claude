module
public import Proofs.Measure.MeasureIntegralFilterLe4
public import Proofs.Topology.FilterContinuousDistMem2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833.Field.AuxNs6869
open aux_sym_4249 aux_sym_10020

variable {L : Type*} [aux_sym_7861 L]

theorem dist_le_lem_248 (g : aux_sym_6440 L → aux_sym_6440 L) (hg : Isometry g) (aux_sym_903 : ∀ x x', g (x ⊞₂ x') = g x ⊞₂ g x')
    (h0 : g 0 = 0) {y u F AuxStruct153 : aux_sym_6440 L} {o h_step_41578 : ℝ} (h_step_19063 : aux_sym_6440.aux_sym_9799 F AuxStruct153) (hy : aux_sym_6440.AuxNs5301 F AuxStruct153 y)
    (hu : aux_sym_6440.AuxNs5301 F AuxStruct153 u) (aux_sym_3576 : g F = F) (aux_sym_8175 : aux_sym_6129 y F = 0) (huF : aux_sym_6129 u F = 0)
    (hdy : dist (g (y ⊞₂ F)) (y ⊞₂ F) ≤ o) (hdu : dist (g (u ⊞₂ F)) (u ⊞₂ F) ≤ o)
    (h_step_241 : aux_sym_6129 y u ≤ aux_sym_6129 u (g y) + h_step_41578) :
    dist ((y ⊞₂ u) ⊞₂ F) (g ((y ⊞₂ u) ⊞₂ F)) ^ 2 ≤ 2 * h_step_41578 + 2 * o * (aux_sym_2804 ((y ⊞₂ u) ⊞₂ F) + aux_sym_2804 u) := by
  obtain ⟨p, hp⟩ : ∃ p : aux_sym_6440 L, p = (y ⊞₂ u) ⊞₂ F := ⟨_, rfl⟩
  rw [← hp]
  have h_step_14260 : ∀ x, aux_sym_2804 (g x) = aux_sym_2804 x := fun x => by
    unfold aux_sym_2804
    rw [← hg.dist_eq x 0, h0]
  have e1 : p = (y ⊞₂ F) ⊞₂ u := by
    rw [hp, aux_sym_7494 y u, h_step_19063.aux_eq_lem_3409 hu hy, aux_sym_7494 u]
  have e2 : p = y ⊞₂ (u ⊞₂ F) := by rw [hp, h_step_19063.aux_eq_lem_3409 hy hu]
  have h_step_7103 : g p = g y ⊞₂ g (u ⊞₂ F) := by rw [e2, aux_sym_903]
  have h_step_45059 : aux_sym_6129 F (y ⊞₂ u) = 0 := by
    rw [h_step_19063.aux_eq_lem_12972 hy hu, aux_sym_876 F y, aux_sym_876 F u, aux_sym_8175, huF]; ring
  have hp2 : aux_sym_2804 p ^ 2 = aux_sym_2804 y ^ 2 + aux_sym_2804 u ^ 2 + aux_sym_2804 F ^ 2 + 2 * aux_sym_6129 y u := by
    rw [hp, aux_eq_lem_15214 (y ⊞₂ u) F, aux_sym_876 (y ⊞₂ u) F, h_step_45059, aux_eq_lem_15214 y u]; ring
  have hA : aux_sym_6129 (y ⊞₂ F) p = aux_sym_2804 y ^ 2 + aux_sym_2804 F ^ 2 + aux_sym_6129 y u := by
    rw [e1, AuxNs3948.aux_eq_lem_5545, aux_eq_lem_15214, aux_sym_876 (y ⊞₂ F) u, h_step_19063.aux_lem_27896 hy hu, aux_sym_8175, huF,
      aux_sym_876 u y]; ring
  have hB : aux_sym_6129 (g p) (g (y ⊞₂ F)) = aux_sym_6129 (y ⊞₂ F) p := by rw [aux_sym_876, aux_eq_lem_12199 hg h0]
  have hC : aux_sym_6129 (g p) (g (y ⊞₂ F)) - aux_sym_6129 (g p) (y ⊞₂ F) ≤ aux_sym_2804 p * o := by
    have h := dist_le_lem_5 (g p) (g (y ⊞₂ F)) (y ⊞₂ F)
    rw [h_step_14260] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdy (aux_sym_6881 _))
  have hD : aux_sym_6129 (g p) (y ⊞₂ F) + aux_sym_6129 (g p) u ≤ aux_sym_6129 (g p) p := by
    have h := aux_lem_27896 (g p) (y ⊞₂ F) u
    rwa [← e1] at h
  have hE : aux_sym_6129 u (g y) + aux_sym_6129 u (g (u ⊞₂ F)) ≤ aux_sym_6129 u (g p) := by
    rw [h_step_7103]; exact aux_lem_27896 _ _ _
  have hF : aux_sym_6129 u (u ⊞₂ F) - aux_sym_6129 u (g (u ⊞₂ F)) ≤ aux_sym_2804 u * o := by
    have h := dist_le_lem_5 u (u ⊞₂ F) (g (u ⊞₂ F))
    rw [dist_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdu (aux_sym_6881 _))
  have hG : aux_sym_6129 u (u ⊞₂ F) = aux_sym_2804 u ^ 2 := by rw [AuxNs3948.aux_eq_lem_5545, huF]; ring
  have hd : dist p (g p) ^ 2 = 2 * aux_sym_2804 p ^ 2 - 2 * aux_sym_6129 (g p) p := by
    rw [dist_lem, h_step_14260, aux_sym_876]; ring
  have hcu : aux_sym_6129 (g p) u = aux_sym_6129 u (g p) := aux_sym_876 _ _
  rw [hd]
  nlinarith [hp2, hA, hB, hC, hD, hE, hF, hG, hcu, h_step_241]

theorem dist_le_lem_45 (g : aux_sym_6440 L → aux_sym_6440 L) (hg : Isometry g) (aux_sym_903 : ∀ x x', g (x ⊞₂ x') = g x ⊞₂ g x')
    (h0 : g 0 = 0) {y u F AuxStruct153 a aux_sym_9400 C aux_sym_8538 h_step_3841 h_step_53004 h_step_32746 : aux_sym_6440 L} {h_step_37520 κ H υ : ℝ} (h_step_19063 : aux_sym_6440.aux_sym_9799 F AuxStruct153)
    (hy : aux_sym_6440.AuxNs5301 F AuxStruct153 y) (hu : aux_sym_6440.AuxNs5301 F AuxStruct153 u) (aux_sym_3576 : g F = F)
    (h_step_1003 : aux_sym_6440.aux_sym_9799 h_step_53004 h_step_32746) (h_step_22711 : aux_sym_6440.AuxNs5301 h_step_53004 h_step_32746 ((y ⊞₂ u) ⊞₂ F)) (h_step_33275 : aux_sym_6440.AuxNs5301 h_step_53004 h_step_32746 aux_sym_9400)
    (h_step_44035 : dist (g a ⊞₂ h_step_53004) (aux_sym_9400 ⊞₂ h_step_53004) ≤ h_step_37520) (hC : aux_sym_9400 ⊞₂ C = aux_sym_8538 ⊞₂ F) (h_step_41594 : aux_sym_6440.AuxNs5301 F AuxStruct153 aux_sym_8538)
    (h_step_11373 : aux_sym_6440.aux_sym_9799 aux_sym_8538 h_step_3841) (h1 : 0 ≤ aux_sym_6129 F a) (h2 : 0 ≤ aux_sym_6129 y C) (h3 : 0 ≤ aux_sym_6129 u C) (h4 : 0 ≤ aux_sym_6129 u h_step_3841)
    (h5 : 0 ≤ aux_sym_6129 F h_step_3841) (aux_sym_8175 : aux_sym_6129 y F ≤ 0) (huF : aux_sym_6129 u F ≤ 0) (hκ : aux_sym_2804 F ^ 2 - κ ≤ aux_sym_6129 F C) (hH : -H ≤ aux_sym_6129 y h_step_3841) (h_step_11329 : υ ≤ aux_sym_6129 u a) :
    aux_sym_6129 y a ≤ κ - υ + H + dist ((y ⊞₂ u) ⊞₂ F) (g ((y ⊞₂ u) ⊞₂ F)) * aux_sym_2804 a +
      h_step_37520 * aux_sym_2804 ((y ⊞₂ u) ⊞₂ F) := by
  obtain ⟨p, hp⟩ : ∃ p : aux_sym_6440 L, p = (y ⊞₂ u) ⊞₂ F := ⟨_, rfl⟩
  rw [← hp] at h_step_22711 ⊢
  have h_step_14260 : ∀ x, aux_sym_2804 (g x) = aux_sym_2804 x := fun x => by
    unfold aux_sym_2804
    rw [← hg.dist_eq x 0, h0]
  have hpk : aux_sym_6440.AuxNs5301 F AuxStruct153 p := by rw [hp]; exact h_step_19063.aux_lem_29127 (h_step_19063.aux_lem_29127 hy hu) h_step_19063.aux_sym_5519
  have s1 : aux_sym_6129 a y + aux_sym_6129 a u ≤ aux_sym_6129 a p := by
    have h := aux_lem_27896 a y u
    have h' := aux_lem_27896 a (y ⊞₂ u) F
    rw [← hp] at h'
    have hF : 0 ≤ aux_sym_6129 a F := by rw [aux_sym_876]; exact h1
    linarith
  have s2 : aux_sym_6129 a p = aux_sym_6129 (g a) (g p) := (aux_eq_lem_12199 hg h0 a p).symm
  have aux_sym_7098 : aux_sym_6129 (g a) (g p) - aux_sym_6129 (g a) p ≤ dist p (g p) * aux_sym_2804 a := by
    have h := dist_le_lem_5 (g a) (g p) p
    rw [h_step_14260, dist_comm] at h
    linarith [mul_comm (aux_sym_2804 a) (dist p (g p))]
  have aux_sym_9858 : aux_sym_6129 p (g a) ≤ aux_sym_6129 p aux_sym_9400 + h_step_37520 * aux_sym_2804 p := by
    have h := aux_lem_27896 p (g a) h_step_53004
    have h' := dist_le_lem_5 p (g a ⊞₂ h_step_53004) (aux_sym_9400 ⊞₂ h_step_53004)
    have h'' := h_step_1003.aux_lem_27896 h_step_33275 h_step_22711
    have h_step_6129 := mul_le_mul_of_nonneg_left h_step_44035 (aux_sym_6881 p)
    linarith [mul_comm (aux_sym_2804 p) h_step_37520]
  have aux_sym_4813 : aux_sym_6129 p aux_sym_9400 + aux_sym_6129 p C ≤ aux_sym_6129 p aux_sym_8538 + aux_sym_6129 p F := by
    have h := aux_lem_27896 p aux_sym_9400 C
    rw [hC, h_step_19063.aux_lem_27896 h_step_41594 hpk] at h
    exact h
  have aux_sym_2697 := h_step_11373.aux_le_lem_6218 p
  have aux_sym_6329 : aux_sym_6129 p F ≤ aux_sym_2804 F ^ 2 := by
    have h : aux_sym_6129 F p = aux_sym_2804 F ^ 2 + aux_sym_6129 F (y ⊞₂ u) := by
      rw [hp, aux_sym_7494 (y ⊞₂ u) F, AuxNs3948.aux_eq_lem_5545]
    rw [h_step_19063.aux_eq_lem_12972 hy hu, aux_sym_876 F y, aux_sym_876 F u] at h
    rw [aux_sym_876]; linarith
  have h_step_12797 : aux_sym_2804 F ^ 2 - κ ≤ aux_sym_6129 p C := by
    have h := aux_lem_27896 C (y ⊞₂ u) F
    have h' := aux_lem_27896 C y u
    rw [← hp] at h
    linarith [aux_sym_876 C y, aux_sym_876 C u, aux_sym_876 C F, aux_sym_876 C p]
  have h_step_5113 : -H ≤ aux_sym_6129 p h_step_3841 := by
    have h := aux_lem_27896 h_step_3841 (y ⊞₂ u) F
    have h' := aux_lem_27896 h_step_3841 y u
    rw [← hp] at h
    linarith [aux_sym_876 h_step_3841 y, aux_sym_876 h_step_3841 u, aux_sym_876 h_step_3841 F, aux_sym_876 h_step_3841 p]
  have c1 : aux_sym_6129 a y = aux_sym_6129 y a := aux_sym_876 _ _
  have c2 : aux_sym_6129 a u = aux_sym_6129 u a := aux_sym_876 _ _
  have aux_sym_10146 : aux_sym_6129 (g a) p = aux_sym_6129 p (g a) := aux_sym_876 _ _
  linarith

end aux_sym_9833.Field.AuxNs6869
