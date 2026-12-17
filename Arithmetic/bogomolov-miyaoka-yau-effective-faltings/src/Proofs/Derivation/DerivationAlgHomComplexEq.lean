import Proofs.General.AuxLemmas735

noncomputable section

namespace aux_sym_5167.AuxNs4944

open aux_sym_5167.AuxNs4562

namespace AuxNs5814

open aux_sym_5167.V.aux_sym_956

variable {K : Type} [Field K] [Algebra ℂ K] {X : AuxNs400 ℂ K} {P : Fin (X.M + 1) → ℂ}
  {b : Fin (X.M + 1)} {q : PrimeSpectrum (X.aux_sym_7565 b)} {ev : aux_decl_367 q →ₐ[ℂ] ℂ}

theorem eq_of_complex_lem_353 (aux_sym_398 : ∀ r v, AuxNs2277 X r P v ↔ ∃ h : r ∈ aux_decl_367 q, ev ⟨r, h⟩ = v) {r : K}
    {u v : ℂ} (hu : AuxNs2277 X r P u) (aux_sym_6589 : AuxNs2277 X r P v) : u = v := by
  obtain ⟨h1, rfl⟩ := (aux_sym_398 _ _).1 hu
  obtain ⟨h2, rfl⟩ := (aux_sym_398 _ _).1 aux_sym_6589
  rfl

theorem aux_lem_585 (aux_sym_398 : ∀ r v, AuxNs2277 X r P v ↔ ∃ h : r ∈ aux_decl_367 q, ev ⟨r, h⟩ = v) {r s : K}
    {u v : ℂ} (hr : AuxNs2277 X r P u) (hs : AuxNs2277 X s P v) : AuxNs2277 X (r * s) P (u * v) := by
  obtain ⟨hr', rfl⟩ := (aux_sym_398 _ _).1 hr
  obtain ⟨hs', rfl⟩ := (aux_sym_398 _ _).1 hs
  exact (aux_sym_398 _ _).2 ⟨mul_mem hr' hs', by rw [← map_mul]; rfl⟩

theorem aux_lem_530 (aux_sym_398 : ∀ r v, AuxNs2277 X r P v ↔ ∃ h : r ∈ aux_decl_367 q, ev ⟨r, h⟩ = v) {r s : K}
    {u v : ℂ} (hr : AuxNs2277 X r P u) (hs : AuxNs2277 X s P v) : AuxNs2277 X (r + s) P (u + v) := by
  obtain ⟨hr', rfl⟩ := (aux_sym_398 _ _).1 hr
  obtain ⟨hs', rfl⟩ := (aux_sym_398 _ _).1 hs
  exact (aux_sym_398 _ _).2 ⟨add_mem hr' hs', by rw [← map_add]; rfl⟩

theorem aux_lem_14696 (aux_sym_398 : ∀ r v, AuxNs2277 X r P v ↔ ∃ h : r ∈ aux_decl_367 q, ev ⟨r, h⟩ = v) {ι : Type}
    (s : Finset ι) (r : ι → K) (v : ι → ℂ) (h : ∀ i ∈ s, AuxNs2277 X (r i) P (v i)) :
    AuxNs2277 X (∏ i ∈ s, r i) P (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact (aux_sym_398 _ _).2 ⟨one_mem _, by convert map_one ev⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact aux_lem_585 aux_sym_398 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem sum_lem_4 (aux_sym_398 : ∀ r v, AuxNs2277 X r P v ↔ ∃ h : r ∈ aux_decl_367 q, ev ⟨r, h⟩ = v) {ι : Type}
    (s : Finset ι) (r : ι → K) (v : ι → ℂ) (h : ∀ i ∈ s, AuxNs2277 X (r i) P (v i)) :
    AuxNs2277 X (∑ i ∈ s, r i) P (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (aux_sym_398 _ _).2 ⟨zero_mem _, by convert map_zero ev⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact aux_lem_530 aux_sym_398 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end AuxNs5814

theorem AuxNs5814 : auxDef_7452 := by
  intro hPi h_step_22745 h_step_35719 K _ _ X p t b D z U W ψ c y h g hC hg w hw hh hw0
  obtain ⟨hP, hb1, -⟩ := hC.point w hw
  obtain ⟨q, ev, -, aux_sym_398⟩ := h_step_22745 ℂ K X (ψ w) b hP (by rw [hb1]; exact one_ne_zero)
  have aux_sym_2511 : ∀ l, AuxNs2277 X (D l (derivationSumDef_15 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i)) (ψ w)
      (fderiv ℂ (g l) w (Pi.single l 1)) := fun l =>
    (h_step_35719 K X (p + 1) b D z U W ψ U _ (g l) hC hC.isOpen.1 subset_rfl (hg l)).2 w hw l
  have hz : ∀ i, AuxNs2277 X (z i) (ψ w) (w i) := hC.value w hw
  have hsum := AuxNs5814.sum_lem_4 aux_sym_398 Finset.univ
    (fun l => z l * D l (derivationSumDef_15 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i))
    (fun l => w l * fderiv ℂ (g l) w (Pi.single l 1))
    fun l _ => AuxNs5814.aux_lem_585 aux_sym_398 (hz l) (aux_sym_2511 l)
  have aux_sym_8200 := AuxNs5814.aux_lem_585 aux_sym_398
    (AuxNs5814.aux_lem_14696 aux_sym_398 Finset.univ z w fun i _ => hz i) hh
  have aux_sym_5181 : ∀ l, D l (∏ i ∈ Finset.univ.erase l, z i) = 0 := by
    intro l
    refine Finset.prod_induction _ (fun x => D l x = 0) ?_ ?_ ?_
    · intro a a' ha ha'
      rw [Derivation.leibniz, ha, ha', smul_zero, smul_zero, add_zero]
    · exact Derivation.map_one_eq_zero _
    · intro i hi
      rw [hC.dual.1 l i]
      simp [(Finset.ne_of_mem_erase hi).symm]
  have aux_sym_8526 : ∑ l, z l * D l (derivationSumDef_15 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i) =
      (∏ i, z i) * aux_decl_205 D c y := by
    rw [← hPi ℂ K p t D z c y hC.dual, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Derivation.leibniz, aux_sym_5181 l, smul_zero, zero_add, smul_eq_mul,
      ← Finset.mul_prod_erase Finset.univ z (Finset.mem_univ l)]
    ring
  rw [aux_sym_8526] at hsum
  have h_step_12015 := AuxNs5814.eq_of_complex_lem_353 aux_sym_398 hsum aux_sym_8200
  have aux_sym_8036 : (∏ i, w i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hw0 i
  have key : ∀ l, fderiv ℂ (g l) w (Pi.single l 1) / auxDef_259 l w =
      w l * fderiv ℂ (g l) w (Pi.single l 1) / ∏ i, w i := by
    intro l
    rw [← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ l), auxDef_259]
    have h1 := hw0 l
    have h2 : ∏ i ∈ Finset.univ.erase l, w i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hw0 i
    field_simp
  rw [Finset.sum_congr rfl fun l _ => key l, ← Finset.sum_div, h_step_12015, mul_div_cancel_left₀ _ aux_sym_8036]

end aux_sym_5167.AuxNs4944
