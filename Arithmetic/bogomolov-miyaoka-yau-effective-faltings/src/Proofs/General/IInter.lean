import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



theorem aux_lem_15745 {K : Type} [Field K] (s r u aux_sym_1371 aux_sym_7755 η : K) (m k : ℕ)
    (hu : u ≠ 0) (hr : r ≠ 0) (h_step_52055 : aux_sym_1371 ≠ 0) (hcz : aux_sym_7755 ≠ 0) (hη : η ≠ 0) :
    s ^ m / (r ^ m * η ^ k) =
      (u * s) ^ m * ((u * aux_sym_1371 ^ k * r) ^ m)⁻¹ * ((aux_sym_1371 / aux_sym_7755) ^ m * (η / aux_sym_7755 ^ m)⁻¹) ^ k := by
  rw [inv_div, div_pow, div_mul_div_comm, mul_comm (aux_sym_7755 ^ m) η,
    mul_div_mul_right _ _ (pow_ne_zero m hcz), div_pow, ← pow_mul]
  field_simp
  ring

theorem aux_lem_3203 : auxDef_1617 := by
  intro _ hU X _ n n' c s r k hc hP y
  obtain ⟨u, ⟨hs, -⟩, ⟨-, j, hj⟩⟩ := hP y
  obtain ⟨t, ht, hto, aux_sym_5826⟩ := eventually_nhds_iff.mp (hc y)
  set v := u * c y ^ k * r j with aux_sym_6589
  let O : X.Opens := ⟨t ∩ {z | AuxNs5534 z v} ∩ ⋂ i, {z | u * s i ∈ aux_sym_5398 z},
    (hto.inter ((hU X).1 v).2.1).inter (isOpen_iInter_of_finite fun i => ((hU X).1 _).1)⟩
  have aux_sym_10642 : v ≠ 0 := hj.1
  have hu0 : u ≠ 0 := by rintro rfl; simp [aux_sym_6589] at aux_sym_10642
  have hr0 : r j ≠ 0 := by rintro h; simp [aux_sym_6589, h] at aux_sym_10642
  have h_step_52055 : c y ≠ 0 := by
    intro h; have := (ht y aux_sym_5826).1; simp [h] at this
  refine ⟨O, j, ⟨⟨aux_sym_5826, ?_⟩, ?_⟩, hr0, ?_⟩
  · simpa [aux_sym_6589, mul_assoc, mul_comm, mul_left_comm] using hj
  · simp only [Set.mem_iInter, Set.mem_ofPred_eq]; exact hs
  · rintro z ⟨⟨hzt, aux_sym_6080⟩, hzs⟩ m η i hη
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hzs
    have hcz : c z ≠ 0 := by
      intro h; have := (ht z hzt).1; simp [h] at this
    have h_step_25833 : η ≠ 0 := by rintro rfl; simp at hη; exact hη.1 rfl
    rw [aux_lem_15745 (s i) (r j) u (c y) (c z) η m k hu0 hr0 h_step_52055 hcz h_step_25833]
    refine mul_mem (mul_mem (pow_mem (hzs i) _) ?_)
      (pow_mem (mul_mem (pow_mem (ht z hzt).2.1 _) hη.2.2) _)
    rw [← inv_pow]
    exact pow_mem aux_sym_6080.2.2 _

end aux_sym_5167.AuxNs2369.AuxNs409
