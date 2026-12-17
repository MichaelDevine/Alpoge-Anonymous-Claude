import Proofs.General.AuxLemmas118
import Proofs.General.CardLe7

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_349
open aux_sym_5167.E (auxDef_263 aux_sym_10349 auxDef_1178)

namespace AuxNs3463

variable {R 𝒜 𝒜' σ σ' : Type} [CommRing R]

theorem aux_lem_12658 {τ : Type} (Z : τ → auxDef_263) : aux_sym_10349 Z Z 0 := by
  simp [aux_sym_10349, aux_sym_1256.aux_sym_297]

theorem aux_lem_12453 [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    aux_sym_7624 (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inl) w (aux_sym_3491 w w' ∘ Sum.inl) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim v 0, rfl⟩⟩, fun α v => ?_⟩
  simp [aux_sym_198, Fintype.sum_sum_type, aux_sym_3491]

theorem aux_lem_21963 [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    aux_sym_7624 (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inr) w' (aux_sym_3491 w w' ∘ Sum.inr) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim 0 v, rfl⟩⟩, fun α v => ?_⟩
  simp [aux_sym_198, Fintype.sum_sum_type, aux_sym_3491]

theorem aux_lem_25871 {A : AuxStruct6} (P : A.aux_sym_7730) (w : σ → 𝒜 → A.AuxStruct4) (w' : σ' → 𝒜' → A.AuxStruct4)
    (hw : AuxNs6901 P w) (hw' : AuxNs6901 P w') : AuxNs6901 P (aux_sym_3491 w w') := by
  unfold AuxNs6901 AuxNs564 at *
  let f := (LinearEquiv.sumArrowLequivProdArrow 𝒜 𝒜' (aux_sym_1256.aux_sym_7932 (P.1 : ℕ))
    (aux_sym_1256.aux_sym_7932 (P.1 : ℕ))).symm.toLinearMap
  have key := (linearIndependent_inl_union_inr' hw hw').map' f (LinearEquiv.ker _)
  convert key using 1
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> simp [f, aux_sym_3491]

end AuxNs3463

theorem aux_lem_25182 : auxDef_11274 := by
  intro aux_sym_7429 aux_sym_10305 A n S P 𝒜 σ 𝒜' σ' _ _ _ _ _ _ _ _ Z Z' w w' a a' y y' e e' p t hP aux_sym_5944 hZ' h
    h' ht
  have hF := AuxNs3463.aux_lem_25871 P w w' h.1 h'.1
  have aux_sym_5343 : ∀ {τ : Type} [Fintype τ] (X : τ → auxDef_263), auxDef_1178 1 X = X :=
    fun X => funext fun _ => aux_sym_1256.AuxNs811.aux_eq_lem_11966 _
  have hl : S.AuxNs4076 P (Sum.elim Z Z') (aux_sym_3491 w w' ∘ Sum.inl) a y e p := by
    have := (aux_sym_10305 S P Z w a y e p hP h).carry (Sum.elim Z Z') (fun v => v ∘ Sum.inl) _ 1 0 aux_sym_5944
      (by rw [aux_sym_5343]; exact AuxNs3463.aux_lem_12658 Z) (AuxNs3463.aux_lem_12453 w w')
    simpa only [one_smul, sub_zero] using this
  have hr : S.AuxNs4076 P (Sum.elim Z Z') (aux_sym_3491 w w' ∘ Sum.inr) a' y' e' p := by
    have := (aux_sym_10305 S P Z' w' a' y' e' p hP h').carry (Sum.elim Z Z') (fun v => v ∘ Sum.inr) _ 1 0
      hZ' (by rw [aux_sym_5343]; exact AuxNs3463.aux_lem_12658 Z') (AuxNs3463.aux_lem_21963 w w')
    simpa only [one_smul, sub_zero] using this
  have hL : S.AuxNs4076 P (Sum.elim Z Z') (aux_sym_3491 w w') (aux_sym_3343 a (0 : σ' × Fin n → ℝ≥0)) y e
      p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((aux_sym_7429 S P (aux_sym_3491 w w') E hP hF hE.1).sub Sum.inl _ a Sum.inl_injective
      (fun _ _ => rfl) ?_).2]
    · exact hl.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · exact absurd ⟨α, rfl⟩ hx
      · rfl
  have hR : S.AuxNs4076 P (Sum.elim Z Z') (aux_sym_3491 w w') (aux_sym_3343 (0 : σ × Fin n → ℝ≥0) a') y'
      e' p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((aux_sym_7429 S P (aux_sym_3491 w w') E hP hF hE.1).sub Sum.inr _ a' Sum.inr_injective
      (fun _ _ => rfl) ?_).2]
    · exact hr.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · rfl
      · exact absurd ⟨α, rfl⟩ hx
  have hsum := (aux_sym_10305 S P _ _ _ y e p hP hL).box _ y' e' t hR ht
  have hw : aux_sym_3343 a (0 : σ' × Fin n → ℝ≥0) + aux_sym_3343 0 a' = aux_sym_3343 a a' := by
    funext x
    rcases x with ⟨α | α, j⟩ <;> simp [aux_sym_3343]
  rwa [hw] at hsum

end aux_sym_5167.aux_sym_10058.AuxNs4887
