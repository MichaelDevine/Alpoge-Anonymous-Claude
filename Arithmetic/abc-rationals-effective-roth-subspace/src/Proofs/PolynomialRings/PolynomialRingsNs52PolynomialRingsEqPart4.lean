import Proofs.PolynomialRings.PolynomialRingsNs52PolynomialRings1138Part2

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
open Arithmetic2 MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs1930.WittSubspaceNs138 PolynomialRingsNs1930.AbelianHeightsNs338
open Fintype (card)

namespace PolynomialRingsNs2208

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_400 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : mvpolyPolyDef_56 c x P = aeval (Sum.elim c x) P := by
  rw [aeval_def]
  rfl

private def IsMvpolyPolyEqPred34 {κ γ' ι Ψ : Type} : κ ⊕ (ι ⊕ Ψ) → ((κ ⊕ γ') ⊕ ι) ⊕ Ψ :=
  Sum.elim (fun k => .inl (.inl (.inl k))) (Sum.elim (fun l => .inl (.inr l)) .inr)

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_96 (hB : CombinatoricsGraphNs518) (hIQ : PolynomialRingsNs1898) {κ γ' ι Ψ Φ S : Type}
    [Fintype Ψ]
    [CommRing S] (F e : ℕ) (artinGaloisDef_1328 : κ → ℚ) (c' : γ' → ℚ) (x : ι → ℚ) (cS : κ ⊕ γ' → S) (q : Φ → ℚ)
        (v : Φ → S)
    (co : ι → Φ) (sym : Ψ → Φ) (num den : Ψ → MvPolynomial ((κ ⊕ γ') ⊕ ι) ℤ) (h_step_hyp_13532 : q ∘ co = x)
    (hsym : ∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f) ∧ mvpolyPolyDef_56 (Sum.elim artinGaloisDef_1328 c') x (den f) ≠
        0 ∧
      mvpolyPolyDef_56 (Sum.elim artinGaloisDef_1328 c') x (den f) * q (sym f) = mvpolyPolyDef_56 (Sum.elim artinGaloisDef_1328 c') x (num
          f))
    (hunit : ∀ f, IsUnit (mvpolyPolyDef_56 cS (v ∘ co) (den f)) ∧
      v (sym f) * mvpolyPolyDef_56 cS (v ∘ co) (den f) = mvpolyPolyDef_56 cS (v ∘ co) (num f))
    (h_step_hyp_38046 : ∀ h, Bounded2 (2 * (F + 1) * (card Ψ * e + 1)) h → mvpolyPolyDef_56 (Sum.elim artinGaloisDef_1328 c') x h =
        0 →
      mvpolyPolyDef_56 cS (v ∘ co) h = 0) :
    IsMvpolyPolyEqZeroPred32 F (Sum.elim artinGaloisDef_1328 (q ∘ Sum.elim co sym))
        (Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym)) := by
  have key := hIQ hB F e ((κ ⊕ γ') ⊕ ι) Ψ ℚ S (Sum.elim (Sum.elim artinGaloisDef_1328 c') x)
      (Sum.elim cS (v ∘ co)) num den
    (q ∘ sym) (v ∘ sym) (fun f => ⟨(hsym f).1, (hsym f).2.1⟩)
    (fun f => by
      rw [← polynomial_rings_eq_of_mvpoly_poly_lem_400, ← polynomial_rings_eq_of_mvpoly_poly_lem_400]
      exact ⟨(hsym f).2.2.1, (hsym f).2.2.2⟩)
    (fun f => by
      rw [← polynomial_rings_eq_of_mvpoly_poly_lem_400, ← polynomial_rings_eq_of_mvpoly_poly_lem_400, mul_comm]
      exact hunit f)
    (fun h hb h0 => by
      rw [← polynomial_rings_eq_of_mvpoly_poly_lem_400] at h0 ⊢
      exact h_step_hyp_38046 h hb h0)
  have hy : Sum.elim (Sum.elim (Sum.elim artinGaloisDef_1328 c') x) (q ∘ sym) ∘ IsMvpolyPolyEqPred34 =
      Sum.elim artinGaloisDef_1328 (q ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f
    · rfl
    · exact (congrFun h_step_hyp_13532 l).symm
    · rfl
  have hw : Sum.elim (Sum.elim cS (v ∘ co)) (v ∘ sym) ∘ IsMvpolyPolyEqPred34 =
      Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f <;> rfl
  intro h hb h0
  have hb' : Bounded2 F (rename (IsMvpolyPolyEqPred34 (γ' := γ')) h) :=
    (hB (κ ⊕ (ι ⊕ Ψ)) (((κ ⊕ γ') ⊕ ι) ⊕ Ψ) F F h 0).2.2.2.2.2.2.2.2.2.1 hb _
  have := key _ hb' (by rw [aeval_rename, hy]; exact h0)
  rwa [aeval_rename, hw] at this

private theorem polynomial_rings_prop_of_matrix_lem_6 (hB : CombinatoricsGraphNs518) {σ Φ ψ Ψ S : Type} [Fintype σ] [DecidableEq σ]
    [CommRing S]
    {s r r' δ g W D l' : ℕ} {𝓛 : PolynomialRingsNs116 σ r} {𝒩 : WittSubspaceNs1054 σ s 𝓛.s r r' Φ ψ} {x : σ ⊕ Fin r → ℚ}
    {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}
    {ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ}
    {q : Φ → ℚ} {co : σ ⊕ Fin r → Φ} {sym : Ψ → Φ} {c : 𝓛.γ → S} {v : Φ → S}
    (h_eq_hyp_5914 : MatrixStruct22 𝓛 𝒩 δ g W D l' x V A ν q (Sum.elim co sym)) (h_step_hyp_13532 : q ∘ co = x)
    (h_step_hyp_38046 : IsMvpolyPolyEqZeroPred32 (polynomialRingsDef_462 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ Sum.elim co sym))
      (Sum.elim c (v ∘ Sum.elim co sym))) (l : σ ⊕ Fin r) : (𝒩.name.x l).elim 0 v = v (co l) := by
  let F := polynomialRingsDef_462 (card σ + r) g W D l'
  have hF : 2 ≤ F := by simp only [F, polynomialRingsDef_462]; omega
  have mono : ∀ (P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ) (a b : ℕ), a ≤ b → Bounded2 a P →
      Bounded2 b P :=
    fun P a b => (hB _ Empty a b P 0).1
  have hX : ∀ i : 𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ), Bounded2 1 (X i : MvPolynomial _ ℤ) :=
      (hB _ Empty 0 0 0 0).2.2.1
  have hx : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg WittSubspaceNs788.x h_eq_hyp_5914.names) l
  have h_step_hyp_20832 : q (co l) = x l := congrFun h_step_hyp_13532 l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hx
    have h0 : aeval (Sum.elim 𝓛.c (q ∘ Sum.elim co sym))
        (X (.inr (.inl l)) : MvPolynomial (𝓛.γ ⊕ _) ℤ) = 0 := by
      rw [aeval_X]
      exact h_step_hyp_20832.trans hx.symm
    have := h_step_hyp_38046 _ (mono _ 1 F (by omega) (hX _)) h0
    rw [aeval_X] at this
    exact this.symm
  | some φ =>
    rw [hn] at hx
    obtain ⟨p, hp⟩ := h_eq_hyp_5914.named (.inl l) φ hn
    subst hp
    let P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p) - X (.inr (.inl l))
    have hb : Bounded2 F P := by
      let Y : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr (.inl l))
      let Z : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p)
      have hneg : Bounded2 1 (-Y) := (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Y 0).2.2.2.2.1 (hX _)
      have matrix_linear_le_lem_250 : Bounded2 2 (Z + -Y) :=
        (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Z (-Y)).2.2.2.2.2.1 (hX _) hneg
      have hP : P = Z + -Y := sub_eq_add_neg _ _
      rw [hP]
      exact mono _ 2 F hF matrix_linear_le_lem_250
    have h0 : aeval (Sum.elim 𝓛.c (q ∘ Sum.elim co sym)) P = 0 := by
      simp only [P, map_sub, aeval_X]
      exact sub_eq_zero.mpr (hx.trans h_step_hyp_20832.symm)
    have := h_step_hyp_38046 P hb h0
    simp only [P, map_sub, aeval_X] at this
    exact sub_eq_zero.mp this

end PolynomialRingsNs2208

open PolynomialRingsNs2208 in
theorem polynomial_rings_eq_lem_1152 : PolynomialRingsNs2208 := by
  intro hB hIQ hE hC h_card_hyp_78 hN σ γ' γ Φ ψ Ψ _ _ _ s r r' δ g e W D l' 𝓛 𝒩 𝓜 I c' matrix_linear_ne_zero_lem_760 x V A ν q num den
      co sym hM
    h_step_hyp_13532 h_eq_hyp_5914 hsym S _ c T Θ v hI hP hT hunit h_step_hyp_38046
  have h_eq_hyp_1602 := polynomial_rings_prop_of_mvpoly_poly_lem_96 hB hIQ (polynomialRingsDef_462 (card σ + r) g W D l') e 𝓛.c c' x
      (c ∘ matrix_linear_ne_zero_lem_760) q v co sym num den
    h_step_hyp_13532 hsym hunit h_step_hyp_38046
  have hu : ∀ φ, IsUnit (v φ) := fun φ =>
    IsUnit.of_mul_eq_one _ ((hM S c T Θ v hI hP.1 hP.2.1 hP.2.2).2.1 φ)
  have hT' : ∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i := fun i =>
    (polynomial_rings_prop_of_matrix_lem_6 hB h_eq_hyp_5914 h_step_hyp_13532 h_eq_hyp_1602 (.inl (𝓛.e i))).trans (hT i)
  exact ⟨hE hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ matrix_linear_ne_zero_lem_760 ∘ Sum.inl) T v h_eq_hyp_5914 h_eq_hyp_1602 hu hT',
    hC hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ matrix_linear_ne_zero_lem_760 ∘ Sum.inl) v h_eq_hyp_5914 h_eq_hyp_1602 hu,
    h_card_hyp_78 hB hN σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ matrix_linear_ne_zero_lem_760 ∘ Sum.inl) v h_eq_hyp_5914 h_eq_hyp_1602 hu⟩

end ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
