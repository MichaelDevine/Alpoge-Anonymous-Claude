import Proofs.General.AuxLemmas735

noncomputable section

namespace aux_sym_5167.AuxNs4944

open aux_sym_5167.AuxNs4562

namespace AuxNs1274

variable {K : Type} [Field K] [Algebra ℂ K] {S : Subalgebra ℂ K} {ev : S →ₐ[ℂ] ℂ}
  {V : K → ℂ → Prop}

theorem eq_of_complex_lem_353 (aux_sym_398 : ∀ r v, V r v ↔ ∃ h : r ∈ S, ev ⟨r, h⟩ = v) {r : K} {v u : ℂ}
    (aux_sym_6589 : V r v) (hu : V r u) : v = u := by
  obtain ⟨_, rfl⟩ := (aux_sym_398 r v).1 aux_sym_6589
  obtain ⟨_, rfl⟩ := (aux_sym_398 r u).1 hu
  rfl

theorem aux_lem_585 (aux_sym_398 : ∀ r v, V r v ↔ ∃ h : r ∈ S, ev ⟨r, h⟩ = v) {r s : K} {v u : ℂ}
    (hrv : V r v) (aux_sym_10045 : V s u) : V (r * s) (v * u) := by
  obtain ⟨hr, rfl⟩ := (aux_sym_398 r v).1 hrv
  obtain ⟨hs, rfl⟩ := (aux_sym_398 s u).1 aux_sym_10045
  refine (aux_sym_398 _ _).2 ⟨S.mul_mem hr hs, ?_⟩
  rw [show (⟨r * s, S.mul_mem hr hs⟩ : S) = ⟨r, hr⟩ * ⟨s, hs⟩ from rfl, map_mul]

theorem sum_lem_4 (aux_sym_398 : ∀ r v, V r v ↔ ∃ h : r ∈ S, ev ⟨r, h⟩ = v) {ι : Type} (s : Finset ι)
    (f : ι → K) (g : ι → ℂ) (h : ∀ i, V (f i) (g i)) : V (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  have hm : ∀ i, f i ∈ S := fun i => ((aux_sym_398 _ _).1 (h i)).1
  have he : ∀ i, ev ⟨f i, hm i⟩ = g i := fun i => ((aux_sym_398 _ _).1 (h i)).2
  refine (aux_sym_398 _ _).2 ⟨S.sum_mem fun i _ => hm i, ?_⟩
  rw [show (⟨∑ i ∈ s, f i, S.sum_mem fun i _ => hm i⟩ : S) = ∑ i ∈ s, ⟨f i, hm i⟩ from
    Subtype.ext (by simp), map_sum]
  exact Finset.sum_congr rfl fun i _ => he i

theorem aux_lem_14696 (aux_sym_398 : ∀ r v, V r v ↔ ∃ h : r ∈ S, ev ⟨r, h⟩ = v) {ι : Type} (s : Finset ι)
    (f : ι → K) (g : ι → ℂ) (h : ∀ i, V (f i) (g i)) : V (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  have hm : ∀ i, f i ∈ S := fun i => ((aux_sym_398 _ _).1 (h i)).1
  have he : ∀ i, ev ⟨f i, hm i⟩ = g i := fun i => ((aux_sym_398 _ _).1 (h i)).2
  refine (aux_sym_398 _ _).2 ⟨S.prod_mem fun i _ => hm i, ?_⟩
  rw [show (⟨∏ i ∈ s, f i, S.prod_mem fun i _ => hm i⟩ : S) = ∏ i ∈ s, ⟨f i, hm i⟩ from
    Subtype.ext (by simp), map_prod]
  exact Finset.prod_congr rfl fun i _ => he i

theorem prod_eq_of_complex_lem_18 {n : ℕ} (w : Fin n → ℂ) (hw : ∀ j, w j ≠ 0) (a : ℂ) (i : Fin n) :
    a / auxDef_259 i w = a * w i / ∏ j, w j := by
  have hO : auxDef_259 i w ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hw j
  have hW : ∏ j, w j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hw j
  rw [div_eq_div_iff hO hW, ← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ i)]
  simp only [auxDef_259]
  ring

end AuxNs1274

theorem AuxNs1274 : auxDef_7628 := by
  unfold auxDef_7628 derivationComplexFinsetDef
  intro aux_sym_2575 h_step_22745 K _ _ X p t P D D' z z' c y w w' g g' h h' δ A hP hD hD' aux_sym_6589 hs hs' hδ
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hP.1
  obtain ⟨q, ev, -, aux_sym_398⟩ := h_step_22745 ℂ K X P b hP hb
  have e1 : aux_decl_205 D c y = aux_sym_14 D z' * aux_decl_205 D' c y := ((aux_sym_2575 ℂ K p t D c y 0).2 D' z' hD').2.2
  refine ⟨AuxNs1274.eq_of_complex_lem_353 aux_sym_398 hs (by rw [e1]; exact AuxNs1274.aux_lem_585 aux_sym_398 hδ hs'),
    fun hw l => ?_⟩
  have e2 : derivationSumDef_15 D c y (z' l) = ∑ i, D i (z' l) * derivationSumDef_15 D c y (z i) :=
    ((aux_sym_2575 ℂ K p t D c y (z' l)).2 D z hD).1
  have aux_sym_7858 : derivationSumDef_15 D c y (z' l) = aux_sym_14 D z' * derivationSumDef_15 D' c y (z' l) :=
    ((aux_sym_2575 ℂ K p t D c y (z' l)).2 D' z' hD').2.1
  have h1 : ∀ i, (derivationSumDef_15 D c y (z i) * ∏ j ∈ Finset.univ.erase i, z j) * z i =
      derivationSumDef_15 D c y (z i) * ∏ j, z j := fun i => by
    rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have h_step_48525 : (derivationSumDef_15 D' c y (z' l) * ∏ j ∈ Finset.univ.erase l, z' j) * z' l =
      derivationSumDef_15 D' c y (z' l) * ∏ j, z' j := by
    rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ l)]
  have key : (∏ j, z' j) * ∑ i, (derivationSumDef_15 D c y (z i) * ∏ j ∈ Finset.univ.erase i, z j) * z i *
      D i (z' l) = aux_sym_14 D z' * (∏ j, z j) *
        ((derivationSumDef_15 D' c y (z' l) * ∏ j ∈ Finset.univ.erase l, z' j) * z' l) := by
    simp_rw [h1, h_step_48525]
    rw [show (∑ i, derivationSumDef_15 D c y (z i) * (∏ j, z j) * D i (z' l)) =
        (∏ j, z j) * derivationSumDef_15 D c y (z' l) by
      rw [e2, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, aux_sym_7858]
    ring
  have hL := AuxNs1274.aux_lem_585 aux_sym_398 (AuxNs1274.aux_lem_14696 aux_sym_398 Finset.univ z' w' fun j =>
      (aux_sym_6589 j).2.1) (AuxNs1274.sum_lem_4 aux_sym_398 Finset.univ _ (fun i => g i * w i * A i l) fun i =>
      AuxNs1274.aux_lem_585 aux_sym_398 (AuxNs1274.aux_lem_585 aux_sym_398 (aux_sym_6589 i).2.2.1 (aux_sym_6589 i).1)
        ((aux_sym_6589 l).2.2.2.2 i))
  have hR := AuxNs1274.aux_lem_585 aux_sym_398 (AuxNs1274.aux_lem_585 aux_sym_398 hδ
      (AuxNs1274.aux_lem_14696 aux_sym_398 Finset.univ z w fun j => (aux_sym_6589 j).1))
      (AuxNs1274.aux_lem_585 aux_sym_398 (aux_sym_6589 l).2.2.2.1 (aux_sym_6589 l).2.1)
  rw [key] at hL
  have E := AuxNs1274.eq_of_complex_lem_353 aux_sym_398 hL hR
  have hW : ∏ j, w j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hw j).1
  have hW' : ∏ j, w' j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hw j).2
  calc ∑ i, g i / auxDef_259 i w * A i l = (∑ i, g i * w i * A i l) / ∏ j, w j := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by
          rw [AuxNs1274.prod_eq_of_complex_lem_18 w (fun j => (hw j).1)]; ring
    _ = δ * (g' l * w' l / ∏ j, w' j) := by
        field_simp
        linear_combination E
    _ = δ * (g' l / auxDef_259 l w') := by
        rw [AuxNs1274.prod_eq_of_complex_lem_18 w' (fun j => (hw j).2)]

end aux_sym_5167.AuxNs4944
