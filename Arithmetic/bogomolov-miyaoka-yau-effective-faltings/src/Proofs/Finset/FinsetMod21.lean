import Proofs.General.AuxDefs29

open Set aux_sym_5167.aux_sym_7962.Order aux_sym_5167.aux_sym_7962.AuxNs102 aux_sym_5167.aux_sym_7962.AuxNs5779

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449

variable {k d n : ℕ}

private lemma aux_sym_8908 (hW : cardDef_3) (hF : AuxNs704) (Q : AuxStruct41 k (d + 2)) (u : aux_sym_8606 k (d + 2))
    (v : Fin k) : ¬aux_sym_223 (Q.ε u) .univ v := by
  intro aux_sym_6589
  have h_step_8993 : auxDef_2301 (Q.ε u) := (Q.edges u).1
  have aux_sym_3246 : ∀ w, aux_sym_223 (Q.ε u) .univ w := by
    intro w
    obtain ⟨m, hm⟩ := h_step_8993.2 v w
    obtain ⟨n, hn, hn1⟩ := aux_sym_6589
    refine ⟨n, hn, ?_⟩
    have L := hW d (Fin k) (Q.ε u) v
    have h_step_29316 : auxDef_106 (Q.ε u) v (aux_sym_160 .univ ^ n) = v := by
      rw [← (L.2.2.2.2 (aux_sym_160 .univ ^ n)).2.1, hn1, L.2.1]
    have e1 := ((L.2.2.2.2 (aux_sym_160 .univ ^ n)).1 (aux_sym_160 .univ ^ m)).2
    have e2 := ((L.2.2.2.2 (aux_sym_160 .univ ^ m)).1 (aux_sym_160 .univ ^ n)).2
    rw [h_step_29316, hn1, one_mul] at e1
    rw [hm, ← pow_mul_comm, e1] at e2
    exact (mul_eq_left.mp e2.symm)
  have h := (hF d (Fin k) (Q.ε u) .univ h_step_8993.1).2 aux_sym_3246
  have hc : 0 < finsetCardDef_55 (Q.ε u) (Finset.univ : Finset (Fin (d + 2))) := by
    unfold finsetCardDef_55
    have : Nonempty (Quot fun v w => auxDef_106 (Q.ε u) v (aux_sym_160 (Finset.univ : Finset (Fin (d + 2)))) = w) :=
      ⟨Quot.mk _ ⟨0, Q.pos⟩⟩
    exact Nat.card_pos
  have hk := Q.aux_sym_2928
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

private lemma aux_eq_lem_16474 (hE : auxDef_238) (Q : AuxNs4706 k d n) (u : AuxNs3805 k (d + 2) n) :
    ∃ π : Order.aux_sym_348 (d + n + 2) →* Order.aux_sym_348 (d + 2),
      (∀ S, π (aux_sym_160 S) = aux_sym_160 {i | Q.j u i ∈ S}) ∧
      ∀ v g, auxDef_106 (Q.ε u.aux_sym_5632) v (π g) = auxDef_106 (Q.ε' u) v g ∧
        aux_sym_310 (Q.ε u.aux_sym_5632) v (π g) = π (aux_sym_310 (Q.ε' u) v g) := by
  obtain ⟨π, _σ, h_step_56192, h_step_6456, aux_sym_446, aux_sym_6589⟩ := hE d (d + n) (Fin k) (Q.j u) (Q.ε u.aux_sym_5632) (Q.ε' u) (Q.extend u)
  exact ⟨π, aux_sym_446, fun v g => (aux_sym_6589 v).1 g⟩

open Classical in
theorem aux_lem_13498 : auxDef_3145 := by
  intro aux_sym_3265 aux_sym_8724 aux_sym_3071 k d n Q
  refine ⟨?_, fun u => ?_⟩
  · have hQ := (aux_sym_3071 k (d + 2) n (d + n + 2) Q.pos (by omega)).1
    refine continuous_induced_rng.2 ?_
    have heq : (Subtype.val ∘ Q.all) = (aux_sym_9001 (d + n + 2)) ∘ Subtype.val := by
      funext u
      exact Q.all_eq u
    rw [heq]
    exact (continuousOn_univ.mp hQ.continuousOn).comp continuous_subtype_val
  obtain ⟨π, aux_sym_446, hπ⟩ := aux_eq_lem_16474 aux_sym_8724.erase Q u
  have h_step_8993 : auxDef_2301 (Q.ε u.aux_sym_5632) := (Q.edges u.aux_sym_5632).1
  have huniv : π (aux_sym_160 .univ) = aux_sym_160 .univ := by
    rw [aux_sym_446]
    congr 1
    ext i
    simp
  have aux_sym_8036 : ∀ v, ¬aux_sym_223 (Q.ε u.aux_sym_5632) .univ v :=
    aux_sym_8908 aux_sym_3265.aux_sym_3050.aux_sym_7360 aux_sym_3265.aux_sym_3050.aux_sym_6439 Q.toAuxStruct41 u.aux_sym_5632
  refine ⟨fun v w => ?_, fun v => ⟨aux_sym_8036 v, ?_⟩, fun a b h v hadm => ?_⟩
  · obtain ⟨m, hm⟩ := h_step_8993.2 v w
    exact ⟨m, by rw [← (hπ v _).1, map_pow, huniv, hm]⟩
  · rintro ⟨m, hm0, hm⟩
    exact aux_sym_8036 v ⟨m, hm0, by rw [← huniv, ← map_pow, (hπ v _).2, hm, map_one]⟩
  · have hM := (Q.edges u.aux_sym_5632).2.2 a b h v hadm
    refine hM.trans ?_
    rw [← (hπ v _).1, aux_sym_446]
    congr 2
    ext i
    simp [AuxNs141.at, Q.branch u i]

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449
