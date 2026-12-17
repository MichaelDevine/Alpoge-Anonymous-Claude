module

public import Proofs.Measure.MeasureGaloisNumberField77

@[expose] public section

namespace aux_sym_10207.AuxNs404

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open scoped NNReal

namespace GaloisNumberFieldNs44

theorem eq_of_list_lem_21 {α β : Type} (l : List α) (l' : List β) (hl : l.Nodup) (hl' : l'.Nodup)
    (hm : ∀ a, a ∈ l) (hm' : ∀ b, b ∈ l') (hlen : l.length = l'.length) :
    ∃ f : α ≃ β, l' = l.map f := by
  classical
  let e₁ := List.Nodup.getEquivOfForallMemList l hl hm
  let e₂ := List.Nodup.getEquivOfForallMemList l' hl' hm'
  refine ⟨e₁.symm.trans ((finCongr hlen).trans e₂), ?_⟩
  refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
  have hi : i < l.length := hlen ▸ h₁
  have k : e₁.symm l[i] = ⟨i, hi⟩ := by
    rw [Equiv.symm_apply_eq]
    simp [e₁]
  simp [k, e₂]

theorem finset_card_eq_lem_19 (ν : Type) [Fintype ν] :
    ∃ f : Fin (Fintype.card ν) ≃ ν,
      (Finset.univ : Finset ν).toList = (Finset.univ : Finset (Fin (Fintype.card ν))).toList.map f :=
  eq_of_list_lem_21 _ _ (Finset.nodup_toList _) (Finset.nodup_toList _)
    (fun _ => Finset.mem_toList.2 (Finset.mem_univ _)) (fun _ => Finset.mem_toList.2 (Finset.mem_univ _))
    (by simp [Finset.length_toList])

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eq_of_alg_hom_nnreal_lem_4 (w : AuxNs1686 L) {σ τ : Type} [Fintype σ] [Fintype τ] (f : τ ≃ σ)
    (hf : (Finset.univ : Finset σ).toList = (Finset.univ : Finset τ).toList.map f) {sc : AuxStruct286}
    {q : ℕ} [NeZero q] {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.AuxNs3532 sc ((fun _ => q) α) (a α)) (X : ∀ α : σ, aux_sym_1797 → aux_sym_8728 w.D ((fun _ => q) α)) :
    w.algHomNnrealFinsetDef J X = w.algHomNnrealFinsetDef (fun β => J (f β)) (fun β => X (f β)) := by
  unfold AuxNs1686.algHomNnrealFinsetDef aux_sym_4518
  rw [hf, List.map_map]
  rfl

end GaloisNumberFieldNs44

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
noncomputable def algHomFinsetSumDef_9 {ν β : Type} [Fintype ν] (η : ℝ) (aux_sym_7739 : ν → β) (start : ν → ℕ)
    (ψ : ν → (L ≃ₐ[ℚ] L) → ℕ → ℕ) (b : β) : (L ≃ₐ[ℚ] L) → ℝ → ℝ := fun τ u =>
  ∑ n ∈ Finset.univ.filter (fun n => aux_sym_7739 n = b), aux_sym_7892 η (fun j => (ψ n τ j : ℝ)) (start n) u

open Classical in
theorem alg_hom_exp_ne_zero_lem_7 (hl : algHomExpLogDef L) (w₀ : AuxNs1686 L) {β₀ : ℝ} (hβ₀ : 0 < β₀) (hβ₁ : β₀ ≤ 1 / 10) :
    ∃ (K₀ : ℕ) (C A : ℝ), ∀ a : ℝ, ∃ c : ℕ, ∀ B : ℝ, ∃ x₀ : ℝ,
    ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ 1 / 50 → ∀ K : ℕ, (K : ℝ) * η = Real.log x →
    ∀ (w : AuxNs1686 L), w.toAuxStruct6 = w₀.toAuxStruct6 → ∀ (sc : AuxStruct286) (h : ℝ), GaloisNumberFieldLogStruct w c B x sc h →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 →
    ∀ (ν β : Type) [Fintype ν] [DecidableEq ν] [Fintype β] [DecidableEq β] (aux_sym_7739 : ν → β),
      (Fintype.card ν : ℝ) ≤ x ^ a → (Fintype.card β : ℝ) ≤ x ^ a →
      (∀ b, ((Finset.univ.filter fun n => aux_sym_7739 n = b).card : ℝ) ≤ x) →
    ∀ (start num : ν → ℕ) (ψ : ν → (L ≃ₐ[ℚ] L) → ℕ → ℕ),
      (∀ n τ j, ψ n τ j ≤ num n) → (∀ n, (num n : ℝ) ≤ x) →
      (∀ n τ (j : ℕ), β₀ < ((j : ℝ) + 1) * η → ψ n τ j = 0) →
      (∀ n, (start n : ℝ) * η + β₀ ≤ Real.log x) →
      (∀ n n', n ≠ n' → aux_sym_7739 n = aux_sym_7739 n' → ∀ τ, (∃ j, ψ n τ j ≠ 0) → (∃ j, ψ n' τ j ≠ 0) →
        (start n : ℝ) * η + β₀ < start n' * η ∨ (start n' : ℝ) * η + β₀ < start n * η) →
    ∀ D : ℝ, ∀ J : ∀ n : ν, w.AuxNs3532 sc ((fun _ => q) n) fun τ' =>
        aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (auxDef_8130 K (start n) (ψ n τ'))) h η,
      AuxNs1108 w J (x ^ a) D (x ^ (-A)) →
      ∑ b, integralPrimeLogDef_2 (idealAlgHomPrimeDef L) K₀ (Real.log x) (algHomFinsetSumDef_9 L η aux_sym_7739 start ψ b) ≤
        D / (h * x) - Real.log q * ∑ b, integralSumDef_3 (Real.log x) (algHomFinsetSumDef_9 L η aux_sym_7739 start ψ b) +
          ∑ b, (integralSumDef_3 (Real.log x) (algHomFinsetSumDef_9 L η aux_sym_7739 start ψ b) *
              aux_sym_127 (Real.log x) (algHomFinsetSumDef_9 L η aux_sym_7739 start ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
            Real.log x ^ 2 * integralSumDef_3 (Real.log x) (algHomFinsetSumDef_9 L η aux_sym_7739 start ψ b)) +
          C * ∑ n, (num n : ℝ) ^ 2 * Real.exp (-((start n : ℝ) * η)) +
          Fintype.card β / Real.sqrt x := by
  obtain ⟨K₀, C, A, h_step_23389⟩ := hl w₀ β₀ hβ₀ hβ₁
  refine ⟨K₀, C, A, fun a => ?_⟩
  obtain ⟨c, hc⟩ := h_step_23389 a
  refine ⟨c, fun B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hc B
  refine ⟨x₀, ?_⟩
  intro x hx η hη₁ hη₂ K hK w hw sc h hS q _ hq₁ hq₂ ν β _ _ _ _ aux_sym_7739 hν hβ h_step_26231 start num ψ hψ hnum h_step_45523
    hstart hdisj D J aux_sym_5952
  obtain ⟨f, hf⟩ := GaloisNumberFieldNs44.finset_card_eq_lem_19 ν
  obtain ⟨eB⟩ : Nonempty (β ≃ Fin (Fintype.card β)) := ⟨Fintype.equivFin β⟩
  have hF : ∀ b : Fin (Fintype.card β),
      aux_sym_8317 L η (fun α => eB (aux_sym_7739 (f α))) (fun α => start (f α)) (fun α => ψ (f α)) b =
        algHomFinsetSumDef_9 L η aux_sym_7739 start ψ (eB.symm b) := by
    intro b
    funext τ u
    simp only [aux_sym_8317, algHomFinsetSumDef_9, Finset.sum_filter]
    exact Fintype.sum_equiv f _ _ fun α => by simp [Equiv.apply_eq_iff_eq_symm_apply]
  have h_step_5812 : ∀ G : ((L ≃ₐ[ℚ] L) → ℝ → ℝ) → ℝ,
      ∑ b, G (aux_sym_8317 L η (fun α => eB (aux_sym_7739 (f α))) (fun α => start (f α)) (fun α => ψ (f α)) b) =
        ∑ b, G (algHomFinsetSumDef_9 L η aux_sym_7739 start ψ b) := fun G =>
    Fintype.sum_equiv eB.symm _ _ fun b => by rw [hF]
  have key := hx₀ x hx η hη₁ hη₂ K hK w hw sc h hS q hq₁ hq₂ (Fintype.card ν) (Fintype.card β)
    (fun α => eB (aux_sym_7739 (f α))) hν hβ
    (fun b => by
      rw [Finset.card_equiv f (t := Finset.univ.filter fun n => aux_sym_7739 n = eB.symm b)
        (fun α => by simp [Equiv.apply_eq_iff_eq_symm_apply])]
      exact h_step_26231 _)
    (fun α => start (f α)) (fun α => num (f α)) (fun α => ψ (f α))
    (fun α τ j => hψ _ τ j) (fun α => hnum _) (fun α τ j => h_step_45523 _ τ j) (fun α => hstart _)
    (fun α α' aux_sym_8036 hb τ h₁ h₂ => hdisj _ _ (fun e => aux_sym_8036 (f.injective e)) (eB.injective hb) τ h₁ h₂)
    D (fun α => J (f α))
    (by
      intro X hX
      have hY : AuxNs2909 fun o (n : ν) => X (f.symm n) o :=
        aux_sym_1069.aux_lem_17925 hX (Equiv.arrowCongr f (Equiv.refl _))
      have hX' : (fun α => (fun (n : ν) => X (f.symm n)) (f α)) = X := by
        funext α
        exact congrArg (X : Fin (Fintype.card ν) → aux_sym_1797 → aux_sym_8728 w.D q) (f.symm_apply_apply α)
      have e := GaloisNumberFieldNs44.eq_of_alg_hom_nnreal_lem_4 w f hf J fun n => X (f.symm n)
      rw [hX'] at e
      rw [← e, Fintype.card_fin]
      exact aux_sym_5952 _ hY)
  rw [h_step_5812 (fun F => integralPrimeLogDef_2 (idealAlgHomPrimeDef L) K₀ (Real.log x) F), h_step_5812 (fun F => integralSumDef_3 (Real.log x) F),
    h_step_5812 (fun F => integralSumDef_3 (Real.log x) F * aux_sym_127 (Real.log x) F / Fintype.card (L ≃ₐ[ℚ] L) +
      Real.log x ^ 2 * integralSumDef_3 (Real.log x) F),
    Equiv.sum_comp f (fun n => (num n : ℝ) ^ 2 * Real.exp (-((start n : ℝ) * η)))] at key
  exact key

end aux_sym_10207.AuxNs404
