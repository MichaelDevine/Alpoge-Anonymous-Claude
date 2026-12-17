import Proofs.General.AuxLemmas735

noncomputable section

namespace aux_sym_5167.AuxNs4944

open aux_sym_5167.AuxNs4562

theorem aux_eq_lem_13589 {L K : Type} [Field L] [Field K] [Algebra L K] {p : ℕ} (m : ℕ)
    (a f : K) (τ : Fin p → K) :
    aux_sym_215 m (a • V.aux_sym_956.wedgeD_2 L p τ) f = aux_decl_196 L m τ (f * a ^ m) := by
  have h := (PiTensorProduct.tprod K :
    MultilinearMap K (fun _ : Fin m => ⋀[K]^p Ω[K⁄L]) _).map_smul_univ
    (fun _ => a) (fun _ => V.aux_sym_956.wedgeD_2 L p τ)
  beta_reduce at h
  simp only [aux_sym_215, aux_decl_196]
  rw [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_smul]

theorem aux_lem_12849 : auxDef_3650 := by
  intro centre aux_sym_4082 aux_sym_4031 aux_sym_668 aux_sym_4765 L K _ _ _ _ X Δ n hΔ
  have : CharZero L := (algebraMap L ℂ).charZero
  rw [(aux_sym_4031 L K X Δ n hΔ).1]
  apply not_congr
  constructor
  · rintro ⟨p, m, τ, f, hp, hind, h_step_5714⟩
    exact ⟨p, m, V.aux_sym_956.wedgeD_2 L p τ, f, hp, hind, h_step_5714⟩
  · rintro ⟨p, m, ω, f, hp, hind, h_step_5714⟩
    have aux_sym_5417 : ∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) →
        sumProdDef_2 O (aux_sym_215 m ω (f i)) := by
      intro i O hO
      obtain ⟨b, q, hq, hsub⟩ := centre L K X O hO
      obtain ⟨z, ι, aux_sym_5150, hT⟩ := h_step_5714 i b q hq
      exact (aux_sym_4765 L K p m O _).2 X Δ hO
        (aux_sym_4082 L K X Δ n p m b q z ι _ O hΔ.2.2.1 aux_sym_5150 hT hsub)
    obtain ⟨a, ha⟩ := aux_sym_668 L K p m ω f ⟨X⟩ hind aux_sym_5417
    have key : ∀ i, aux_sym_215 m ω (f i) = aux_decl_196 L m (fun j : Fin p => f j.succ / f 0) (f i * a ^ m) :=
      fun i => by rw [ha]; exact aux_eq_lem_13589 m a (f i) _
    have h_step_55675 : (fun i => aux_decl_196 L m (fun j : Fin p => f j.succ / f 0) (f i * a ^ m)) =
        fun i => aux_sym_215 m ω (f i) := funext fun i => (key i).symm
    refine ⟨p, m, fun j : Fin p => f j.succ / f 0, fun i => f i * a ^ m, hp, ?_, ?_⟩
    · rw [h_step_55675]
      exact hind
    · intro i b q hq
      obtain ⟨z, ι, aux_sym_5150, hT⟩ := h_step_5714 i b q hq
      exact ⟨z, ι, aux_sym_5150, key i ▸ hT⟩

end aux_sym_5167.AuxNs4944
