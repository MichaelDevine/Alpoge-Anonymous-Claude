import Proofs.MvPolynomial.MvpolyMatrixDet179

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs207
open aux_sym_5167 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_9190.AuxNs896 aux_sym_9190.AuxNs4048
open Fintype (card)

namespace AuxNs6539

private theorem aeval_eq_of_mvpoly_lem_60 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : aux_sym_416 c x P = aeval (Sum.elim c x) P := by
  rw [aeval_def]
  rfl

private def aux_sym_2044 {κ γ' ι Ψ : Type} : κ ⊕ (ι ⊕ Ψ) → ((κ ⊕ γ') ⊕ ι) ⊕ Ψ :=
  Sum.elim (fun k => .inl (.inl (.inl k))) (Sum.elim (fun l => .inl (.inr l)) .inr)

private theorem of_mvpoly_card_lem_3 (hB : AuxNs3435) (hIQ : AuxNs5663) {κ γ' ι Ψ Φ S : Type}
    [Fintype Ψ]
    [CommRing S] (F e : ℕ) (aux_sym_9065 : κ → ℚ) (c' : γ' → ℚ) (x : ι → ℚ) (cS : κ ⊕ γ' → S) (q : Φ → ℚ)
        (v : Φ → S)
    (co : ι → Φ) (sym : Ψ → Φ) (num den : Ψ → MvPolynomial ((κ ⊕ γ') ⊕ ι) ℤ) (h_step_11937 : q ∘ co = x)
    (hsym : ∀ f, aux_sym_388 e (num f) ∧ aux_sym_388 e (den f) ∧ aux_sym_416 (Sum.elim aux_sym_9065 c') x (den f) ≠
        0 ∧
      aux_sym_416 (Sum.elim aux_sym_9065 c') x (den f) * q (sym f) = aux_sym_416 (Sum.elim aux_sym_9065 c') x (num
          f))
    (hunit : ∀ f, IsUnit (aux_sym_416 cS (v ∘ co) (den f)) ∧
      v (sym f) * aux_sym_416 cS (v ∘ co) (den f) = aux_sym_416 cS (v ∘ co) (num f))
    (h_step_33593 : ∀ h, aux_sym_388 (2 * (F + 1) * (card Ψ * e + 1)) h → aux_sym_416 (Sum.elim aux_sym_9065 c') x h =
        0 →
      aux_sym_416 cS (v ∘ co) h = 0) :
    mvpolyAevalDef_59 F (Sum.elim aux_sym_9065 (q ∘ Sum.elim co sym))
        (Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym)) := by
  have key := hIQ hB F e ((κ ⊕ γ') ⊕ ι) Ψ ℚ S (Sum.elim (Sum.elim aux_sym_9065 c') x)
      (Sum.elim cS (v ∘ co)) num den
    (q ∘ sym) (v ∘ sym) (fun f => ⟨(hsym f).1, (hsym f).2.1⟩)
    (fun f => by
      rw [← aeval_eq_of_mvpoly_lem_60, ← aeval_eq_of_mvpoly_lem_60]
      exact ⟨(hsym f).2.2.1, (hsym f).2.2.2⟩)
    (fun f => by
      rw [← aeval_eq_of_mvpoly_lem_60, ← aeval_eq_of_mvpoly_lem_60, mul_comm]
      exact hunit f)
    (fun h hb h0 => by
      rw [← aeval_eq_of_mvpoly_lem_60] at h0 ⊢
      exact h_step_33593 h hb h0)
  have hy : Sum.elim (Sum.elim (Sum.elim aux_sym_9065 c') x) (q ∘ sym) ∘ aux_sym_2044 =
      Sum.elim aux_sym_9065 (q ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f
    · rfl
    · exact (congrFun h_step_11937 l).symm
    · rfl
  have hw : Sum.elim (Sum.elim cS (v ∘ co)) (v ∘ sym) ∘ aux_sym_2044 =
      Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f <;> rfl
  intro h hb h0
  have hb' : aux_sym_388 F (rename (aux_sym_2044 (γ' := γ')) h) :=
    (hB (κ ⊕ (ι ⊕ Ψ)) (((κ ⊕ γ') ⊕ ι) ⊕ Ψ) F F h 0).2.2.2.2.2.2.2.2.2.1 hb _
  have := key _ hb' (by rw [aeval_rename, hy]; exact h0)
  rwa [aeval_rename, hw] at this

private theorem eq_of_matrix_card_lem (hB : AuxNs3435) {σ Φ ψ Ψ S : Type} [Fintype σ] [DecidableEq σ]
    [CommRing S]
    {s r r' δ g W D l' : ℕ} {𝓛 : AuxNs455 σ r} {𝒩 : AuxNs5963 σ s 𝓛.s r r' Φ ψ} {x : σ ⊕ Fin r → ℚ}
    {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}
    {ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ}
    {q : Φ → ℚ} {co : σ ⊕ Fin r → Φ} {sym : Ψ → Φ} {c : 𝓛.γ → S} {v : Φ → S}
    (h_step_34073 : MvpolyMatrixDetStruct 𝓛 𝒩 δ g W D l' x V A ν q (Sum.elim co sym)) (h_step_11937 : q ∘ co = x)
    (h_step_33593 : mvpolyAevalDef_59 (auxDef_4920 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ Sum.elim co sym))
      (Sum.elim c (v ∘ Sum.elim co sym))) (l : σ ⊕ Fin r) : (𝒩.name.x l).elim 0 v = v (co l) := by
  let F := auxDef_4920 (card σ + r) g W D l'
  have hF : 2 ≤ F := by simp only [F, auxDef_4920]; omega
  have mono : ∀ (P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ) (a b : ℕ), a ≤ b → aux_sym_388 a P →
      aux_sym_388 b P :=
    fun P a b => (hB _ Empty a b P 0).1
  have hX : ∀ i : 𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ), aux_sym_388 1 (X i : MvPolynomial _ ℤ) :=
      (hB _ Empty 0 0 0 0).2.2.1
  have hx : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg AuxNs4590.x h_step_34073.names) l
  have h_step_18431 : q (co l) = x l := congrFun h_step_11937 l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hx
    have h0 : aeval (Sum.elim 𝓛.c (q ∘ Sum.elim co sym))
        (X (.inr (.inl l)) : MvPolynomial (𝓛.γ ⊕ _) ℤ) = 0 := by
      rw [aeval_X]
      exact h_step_18431.trans hx.symm
    have := h_step_33593 _ (mono _ 1 F (by omega) (hX _)) h0
    rw [aeval_X] at this
    exact this.symm
  | some φ =>
    rw [hn] at hx
    obtain ⟨p, hp⟩ := h_step_34073.named (.inl l) φ hn
    subst hp
    let P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p) - X (.inr (.inl l))
    have hb : aux_sym_388 F P := by
      let Y : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr (.inl l))
      let Z : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p)
      have hneg : aux_sym_388 1 (-Y) := (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Y 0).2.2.2.2.1 (hX _)
      have aux_sym_1264 : aux_sym_388 2 (Z + -Y) :=
        (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Z (-Y)).2.2.2.2.2.1 (hX _) hneg
      have hP : P = Z + -Y := sub_eq_add_neg _ _
      rw [hP]
      exact mono _ 2 F hF aux_sym_1264
    have h0 : aeval (Sum.elim 𝓛.c (q ∘ Sum.elim co sym)) P = 0 := by
      simp only [P, map_sub, aeval_X]
      exact sub_eq_zero.mpr (hx.trans h_step_18431.symm)
    have := h_step_33593 P hb h0
    simp only [P, map_sub, aeval_X] at this
    exact sub_eq_zero.mp this

end AuxNs6539

open AuxNs6539 in
theorem aux_lem_5559 : AuxNs6539 := by
  intro hB hIQ hE hC h_step_24630 hN σ γ' γ Φ ψ Ψ _ _ _ s r r' δ g e W D l' 𝓛 𝒩 𝓜 I c' aux_sym_9735 x V A ν q num den
      co sym hM
    h_step_11937 h_step_34073 hsym S _ c T Θ v hI hP hT hunit h_step_33593
  have h_step_9351 := of_mvpoly_card_lem_3 hB hIQ (auxDef_4920 (card σ + r) g W D l') e 𝓛.c c' x
      (c ∘ aux_sym_9735) q v co sym num den
    h_step_11937 hsym hunit h_step_33593
  have hu : ∀ φ, IsUnit (v φ) := fun φ =>
    IsUnit.of_mul_eq_one _ ((hM S c T Θ v hI hP.1 hP.2.1 hP.2.2).2.1 φ)
  have hT' : ∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i := fun i =>
    (eq_of_matrix_card_lem hB h_step_34073 h_step_11937 h_step_9351 (.inl (𝓛.e i))).trans (hT i)
  exact ⟨hE hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ aux_sym_9735 ∘ Sum.inl) T v h_step_34073 h_step_9351 hu hT',
    hC hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ aux_sym_9735 ∘ Sum.inl) v h_step_34073 h_step_9351 hu,
    h_step_24630 hB hN σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ aux_sym_9735 ∘ Sum.inl) v h_step_34073 h_step_9351 hu⟩

end aux_sym_4781.aux_sym_9190.AuxNs207
