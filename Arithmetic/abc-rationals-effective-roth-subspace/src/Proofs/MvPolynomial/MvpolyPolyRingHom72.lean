import Proofs.MvPolynomial.MvpolyPolyRingHomEq44
import Proofs.MvPolynomial.MvpolyPolyMatrix146

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.aux_sym_2892
open aux_sym_5167 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_9190.AuxNs896
open Fintype (card)

open AuxNs2273 in
theorem aux_lem_10687 : auxDef_3703 := by
  intro _ cover a G hG inverse g s F K γ ι Ψ _ _ _ _ _ _ _ c e x θ W B A num den hs hcard _ hW hB hA
      h_step_52881 hind hx0
    hnd h_step_4185 aux_sym_2099 h_step_14137 hBA
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  set c' : γ → K := algebraMap F K ∘ c with hc'
  set t : Fin s → K := x ∘ e with ht
  set ϑ : K := aux_sym_416 c' x θ with aux_sym_4395
  let ev : MvPolynomial (Option (γ ⊕ Fin s)) ℤ →ₐ[ℤ] K := aeval fun o => o.elim ϑ (Sum.elim c' t)
  have hsg : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  obtain ⟨k, aux_sym_6142, h_step_15479, aux_sym_969⟩ : ∃ k : ℤ, (k : K) ≠ 0 ∧ ϑ + k ≠ 0 ∧ k.natAbs ≤ 2 := by
    by_cases h : ϑ + 1 = 0
    · refine ⟨2, by norm_num, fun h2 => one_ne_zero (α := K) ?_, by norm_num⟩
      push_cast at h2
      linear_combination h2 - h
    · exact ⟨1, by norm_num, by simpa using h, by norm_num⟩
  have hW' := poly_of_mvpoly_lem_17 c' t ϑ h_step_52881 h_step_4185 aux_sym_2099
  let N₁ := 10 * (g + 1) ^ 2
  let aux_sym_907 : K → Prop := fun y => ∃ b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ, aux_sym_388 N₁ b₁ ∧
    aux_sym_388 N₁ b₂ ∧ ev b₂ ≠ 0 ∧ ev b₂ * y = ev b₁
  have aux_sym_3753 : ∀ N, aux_sym_388 N (1 : MvPolynomial (Option (γ ⊕ Fin s)) ℤ) := fun N => by
    simpa using AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_66 (σ := Option (γ ⊕ Fin s)) (g := N) (m := 1)
        (by simpa using Nat.one_le_two_pow)
  have hconst : ∀ p, aux_sym_388 N₁ p → aux_sym_907 (ev p) := fun p hp => ⟨p, 1, hp, aux_sym_3753 N₁, by simp, by simp⟩
  have hβ : ev ((optionEquivLeft ℤ _).symm B ^ g) = mvpolyPolyEvalDef_8 c' t ϑ B ^ g := by
    rw [map_pow]
    exact congrArg (· ^ g) (aeval_of_mvpoly_poly_lem_2 c' t ϑ B)
  have h_step_27026 : aux_sym_388 N₁ ((optionEquivLeft ℤ _).symm B ^ g) :=
    AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_9332 (of_mvpoly_poly_lem_120 hB) g)
  have aux_sym_8159 : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, aux_sym_388 g Q → ∃ b, aux_sym_388 N₁ b ∧
      ev b = ev ((optionEquivLeft ℤ _).symm B ^ g) * aux_sym_416 c' x Q := fun Q hQ => by
    obtain ⟨h1, h2⟩ := aeval_of_mvpoly_poly_lem c' x t ϑ hB hA hBA hQ
    exact ⟨_, h1, h2.trans (by rw [hβ])⟩
  have h_step_45916 : ev ((optionEquivLeft ℤ _).symm B ^ g) ≠ 0 := by rw [hβ]; exact pow_ne_zero _ h_step_14137
  have h_step_9948 : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, aux_sym_388 g Q → aux_sym_907 (aux_sym_416 c' x Q) :=
      fun Q hQ => by
    obtain ⟨b, hb, hbe⟩ := aux_sym_8159 Q hQ
    exact ⟨b, _, hb, h_step_27026, h_step_45916, hbe.symm⟩
  have hinv : ∀ y, aux_sym_907 y → y ≠ 0 → aux_sym_907 y⁻¹ := fun y ⟨b₁, b₂, h₁, h₂, h0, hy⟩ hy0 =>
    ⟨b₂, b₁, h₂, h₁, by rw [← hy]; exact mul_ne_zero h0 hy0, by
        rw [← hy, mul_assoc, mul_inv_cancel₀ hy0, mul_one]⟩
  let aux_sym_3604 : MvPolynomial (γ ⊕ ι) ℤ := ∏ i, X (Sum.inr (e i))
  have h_step_40429 : aux_sym_416 c' x aux_sym_3604 = ∏ i, t i := by simp [aux_sym_3604, aux_sym_416]; rfl
  let F₁ : Finset K := (Finset.univ.image x ∪ Finset.univ.image
    (fun f => aux_sym_416 c' x (num f) / aux_sym_416 c' x (den f)) ∪ Finset.univ.image
        fun f =>
        aux_sym_416 c' x (den f)) ∪ {∏ i, t i, ϑ + k, (k : K), mvpolyPolyEvalDef_8 c' t ϑ
            (Polynomial.derivative W)}
  have hF₁ : ∀ y ∈ F₁, y ≠ 0 ∧ aux_sym_907 y := by
    intro y hy
    simp only [F₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hy
    rcases hy with ((⟨l, rfl⟩ | ⟨f, rfl⟩) | ⟨f, rfl⟩) | rfl | rfl | rfl | rfl
    · refine ⟨hx0 l, (optionEquivLeft ℤ _).symm (A l), (optionEquivLeft ℤ _).symm B,
        AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (of_mvpoly_poly_lem_120 (hA l)),
        AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (of_mvpoly_poly_lem_120 hB), ?_, ?_⟩
      · exact (aeval_of_mvpoly_poly_lem_2 c' t ϑ B).trans_ne h_step_14137
      · exact (congrArg (· * x l) (aeval_of_mvpoly_poly_lem_2 c' t ϑ B)).trans
          ((hBA l).trans (aeval_of_mvpoly_poly_lem_2 c' t ϑ (A l)).symm)
    · obtain ⟨hn, hd, aux_sym_1930, aux_sym_6653⟩ := hnd f
      obtain ⟨b₁, hb₁, he₁⟩ := aux_sym_8159 _ hn
      obtain ⟨b₂, hb₂, he₂⟩ := aux_sym_8159 _ hd
      refine ⟨div_ne_zero aux_sym_1930 aux_sym_6653, b₁, b₂, hb₁, hb₂, by rw [he₂]; exact mul_ne_zero h_step_45916 aux_sym_6653, ?_⟩
      rw [he₁, he₂]
      field_simp
    · exact ⟨(hnd f).2.2.2, h_step_9948 _ (hnd f).2.1⟩
    · refine ⟨Finset.prod_ne_zero_iff.2 fun i _ => hx0 _, ?_⟩
      rw [← h_step_40429]
      exact h_step_9948 aux_sym_3604 (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (by simp; omega)
          (AuxNs3157.AuxNs210.AuxNs3435.prod_of_mvpoly_lem_2 Finset.univ _
              fun i _ => AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_226 _))
    · refine ⟨h_step_15479, ?_⟩
      have := hconst (X none + C k) (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714
          (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_33424 (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_226 none)
            (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_66 (by simpa using aux_sym_969))))
      simpa [ev] using this
    · refine ⟨aux_sym_6142, ?_⟩
      have := hconst (C k) (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714
          (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_66 (g := 1) (by simpa using aux_sym_969)))
      simpa [ev] using this
    · refine ⟨hW', ?_⟩
      have := hconst _ (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714
          (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (of_mvpoly_poly_lem_120 (poly_of_mvpoly_lem hW)))
      rwa [aeval_of_mvpoly_poly_lem_2] at this
  let F₀ : Finset K := F₁ ∪ F₁.image (·⁻¹)
  have hF₀ : ∀ y ∈ F₀, y ≠ 0 ∧ y⁻¹ ∈ F₀ ∧ aux_sym_907 y := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact ⟨(hF₁ y h).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), (hF₁ y h).2⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      exact ⟨inv_ne_zero (hF₁ z hz).1, by rw [inv_inv]; exact Finset.mem_union_left _ hz,
        hinv z (hF₁ z hz).2 (hF₁ z hz).1⟩
  have h_step_3901 : ∀ y ∈ F₁, y ∈ F₀ := fun y hy => Finset.mem_union_left _ hy
  have h_step_49716 : F₀.card ≤ 4 * g + 8 := by
    have h₁ : F₁.card ≤ card ι + card Ψ + card Ψ + 4 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_le_four))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add ?_ ?_)) ?_) <;> exact Finset.card_image_le.trans (by simp)
    have h₀ : F₀.card ≤ F₁.card + F₁.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    omega
  let N₂ := 2 * G N₁ + 1 + N₁
  have h_step_31419 : AuxNs4315 N₁ W := ⟨hW.1.trans (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith),
    fun j => AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (hW.2 j)⟩
  have hrep : ∀ y : {y // y ∈ F₀}, ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ)
      (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ), aux_sym_388 N₂ D ∧ aux_sym_388 N₂ P ∧ aux_sym_416 c' t D
          ≠ 0 ∧
          aux_sym_416 c' t D * y.1 = ev P := by
    intro y
    obtain ⟨b₁, b₂, h₁, h₂, h0, hy⟩ := (hF₀ y.1 y.2).2.2
    obtain ⟨D, P, hD, hP, hD0, h_step_42762⟩ := AuxNs2273.aux_lem_21336 inverse c' t ϑ h_step_52881 h_step_31419
        h_step_4185 aux_sym_2099 h₁
        h₂ h0 hy
    exact ⟨D, P, AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (by omega) hD, hP, hD0, h_step_42762⟩
  choose D P hD hP hD0 h_step_42762 using hrep
  let dl : MvPolynomial (γ ⊕ Fin s) ℤ := ∏ f, D f
  have h_step_27451 : aux_sym_416 c' t dl ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f _ => hD0 f
  let F : Finset K := F₀ ∪ {aux_sym_416 c' t dl, (aux_sym_416 c' t dl)⁻¹}
  have h_step_5725 : ∀ y ∈ F, y ∈ F₀ ∨ y = aux_sym_416 c' t dl ∨ y = (aux_sym_416 c' t dl)⁻¹ :=
      fun y hy =>
    (Finset.mem_union.1 hy).imp_right fun h => by simpa using h
  have h_step_32963 : ∀ y ∈ F₀, y ∈ F := fun y hy => Finset.mem_union_left _ hy
  have hF0 : ∀ y ∈ F, y ≠ 0 := fun y hy => by
    rcases h_step_5725 y hy with h | rfl | rfl
    · exact (hF₀ y h).1
    · exact h_step_27451
    · exact inv_ne_zero h_step_27451
  have h_step_29100 : ∀ y ∈ F, y⁻¹ ∈ F := fun y hy => by
    rcases h_step_5725 y hy with h | rfl | rfl
    · exact h_step_32963 _ (hF₀ y h).2.1
    · simp [F]
    · simp [F]
  have hcard : F.card ≤ 4 * g + 10 :=
    (Finset.card_union_le _ _).trans (by
        have := Finset.card_le_two (a := aux_sym_416 c' t dl) (b := (aux_sym_416 c' t
            dl)⁻¹); omega)
  let N₃ := (2 * F₀.card + 1) * N₂
  have h_step_16731 : ∀ f : {y // y ∈ F}, ∃ p, aux_sym_388 N₃ p ∧ aux_sym_416 c' t dl * f.1 = ev p := by
    intro f
    rcases h_step_5725 f.1 f.2 with h | h | h
    · refine ⟨P ⟨f.1, h⟩ * rename some (∏ f' ∈ Finset.univ.erase ⟨f.1, h⟩, D f'),
        AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 ?_
        (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_8754 (hP _)
            (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_10023
                (AuxNs3157.AuxNs210.AuxNs3435.prod_of_mvpoly_lem_2 _ _ fun f' _ => hD f') some)), ?_⟩
      · have : (Finset.univ.erase (⟨f.1, h⟩ : {y // y ∈ F₀})).card ≤ F₀.card :=
          (Finset.card_erase_le).trans (by simp)
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [map_mul, ← h_step_42762, aeval_of_mvpoly_lem_22, map_prod, map_prod,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨f.1, h⟩ : {y // y ∈ F₀}))]
        ring
    · refine ⟨rename some (dl * dl), AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 ?_
        (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_10023 (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_8754
        (AuxNs3157.AuxNs210.AuxNs3435.prod_of_mvpoly_lem_2 Finset.univ _ fun f' _ => hD f')
            (AuxNs3157.AuxNs210.AuxNs3435.prod_of_mvpoly_lem_2 Finset.univ _ fun f' _ => hD f')) some), ?_⟩
      · simp only [Finset.card_univ, Fintype.card_coe]
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [aeval_of_mvpoly_lem_22, h, map_mul]
    · refine ⟨1, aux_sym_3753 N₃, ?_⟩
      rw [h, mul_inv_cancel₀ h_step_27451, map_one]
  choose h_step_12454 h_step_34441 h_step_16731 using h_step_16731
  have aux_sym_9985 : ∀ y ∈ F₁, y ∈ F := fun y hy => h_step_32963 _ (h_step_3901 _ hy)
  have h_step_1664 : ∀ {y}, y ∈ F₁ → y⁻¹ ∈ F := fun hy => h_step_29100 _ (aux_sym_9985 _ hy)
  let Φ := {y // y ∈ F}
  let co : ι → Φ := fun l => ⟨x l, aux_sym_9985 _ (by simp [F₁])⟩
  let sym : Ψ → Φ :=
      fun f => ⟨aux_sym_416 c' x (num f) / aux_sym_416 c' x (den f), aux_sym_9985 _ (by simp [F₁])⟩
  let aux_sym_3037 : Ψ → Φ := fun f => ⟨(aux_sym_416 c' x (den f))⁻¹, h_step_1664 (by simp [F₁])⟩
  let pt : Φ := ⟨∏ i, t i, aux_sym_9985 _ (by simp [F₁])⟩
  let aux_sym_6198 : Φ := ⟨ϑ + k, aux_sym_9985 _ (by simp [F₁])⟩
  let sa' : Φ := ⟨k, aux_sym_9985 _ (by simp [F₁])⟩
  let aux_sym_6682 : Φ := ⟨(aux_sym_416 c' t dl)⁻¹, by simp [F]⟩
  let aux_sym_3644 : Φ := ⟨(mvpolyPolyEvalDef_8 c' t ϑ (Polynomial.derivative W))⁻¹, h_step_1664 (by simp [F₁])⟩
  let 𝓜 : aux_sym_8528.AuxNs6735 γ s Φ Unit :=
    { dl := dl
      W := W
      el := fun f => optionEquivLeft ℤ _ (h_step_12454 f)
      mp := fun _ => 1
      inv := fun f => ⟨f.1⁻¹, h_step_29100 f.1 f.2⟩
      fr := fun _ i => co (e i)
      root := ()
      par := id
      rk := fun _ => 0
      pos := fun _ => ⟨0, hs⟩
      P := fun _ => 0
      u := fun _ => pt
      u' := fun _ => pt
      aux_sym_4184 := fun _ => pt
      monic := ⟨h_step_52881, fun _ => Polynomial.monic_one⟩
      aux_sym_8621 := fun _ => Nat.zero_le _
      aux_sym_10494 := rfl
      step := fun β h => absurd (Subsingleton.elim β ()) h }
  have hgen : ∀ f, aux_sym_416 c' t 𝓜.dl * f.1 = mvpolyPolyEvalDef_8 c' t ϑ (𝓜.el f) := fun f =>
    (h_step_16731 f).trans (aeval_eq_of_mvpoly_option_lem_11 c' t ϑ (h_step_12454 f)).symm
  have spec : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      mvpolyIdealAevalDef_2 (aux_sym_4781.AuxNs6735.aux_decl_31 c) c'' → IsUnit (aux_sym_416 c'' T 𝓜.dl) →
          mvpolyPolyEvalDef_8 c'' T Θ 𝓜.W = 0 →
      (∀ f, aux_sym_416 c'' T 𝓜.dl * v' f = mvpolyPolyEvalDef_8 c'' T Θ (𝓜.el f)) →
      ∀ H : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ, aeval (aux_sym_4781.AuxNs6735.optionDef_25 c' t ϑ
          Subtype.val) H = 0 →
        aeval (aux_sym_4781.AuxNs6735.optionDef_25 c'' T Θ v') H = 0 := by
    intro S _ c'' T Θ v' hc hu hΘ aux_sym_6589 H hH
    exact cover K S γ (Fin s) Φ 𝓜.dl W 𝓜.el c' t ϑ Subtype.val c'' T Θ v' h_step_52881 aux_sym_2099 h_step_4185 hgen
      (fun f hf => eq_zero_of_mvpoly_alg_hom_lem_4 c t hind c'' T hc hf) hu hΘ aux_sym_6589 H
          (RingHom.mem_ker.2 hH)
  let ρ : γ ⊕ ι → (γ ⊕ Fin s) ⊕ Option Φ :=
      Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l => Sum.inr (some (co l))
  let aux_sym_7815 : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ :=
    (Polynomial.derivative W).eval₂ (rename
        (Sum.inl : γ ⊕ Fin s → (γ ⊕ Fin s) ⊕ Option Φ)).toRingHom
      (X (Sum.inr none))
  have h_step_40667 : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      mvpolyIdealAevalDef_2 (aux_sym_4781.AuxNs6735.aux_decl_31 c) c'' → IsUnit (aux_sym_416 c'' T 𝓜.dl) →
          mvpolyPolyEvalDef_8 c'' T Θ 𝓜.W = 0 →
      (∀ f, aux_sym_416 c'' T 𝓜.dl * v' f = mvpolyPolyEvalDef_8 c'' T Θ (𝓜.el f)) → ∀ i, v' (co (e
          i)) = T i := by
    intro S _ c'' T Θ v' hc hu hΘ aux_sym_6589 i
    have h := spec S c'' T Θ v' hc hu hΘ aux_sym_6589
        (X (Sum.inr (some (co (e i)))) - X (Sum.inl (Sum.inr i)))
      (by simp [aux_sym_4781.AuxNs6735.optionDef_25, co, t])
    simpa [aux_sym_4781.AuxNs6735.optionDef_25, sub_eq_zero] using h
  have hdiff : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      mvpolyIdealAevalDef_2 (aux_sym_4781.AuxNs6735.aux_decl_31 c) c'' → IsUnit (aux_sym_416 c'' T 𝓜.dl) →
          mvpolyPolyEvalDef_8 c'' T Θ 𝓜.W = 0 →
      (∀ f, aux_sym_416 c'' T 𝓜.dl * v' f = mvpolyPolyEvalDef_8 c'' T Θ (𝓜.el f)) →
      v' aux_sym_3644 * mvpolyPolyEvalDef_8 c'' T Θ (Polynomial.derivative W) = 1 := by
    intro S _ c'' T Θ v' hc hu hΘ aux_sym_6589
    have h := spec S c'' T Θ v' hc hu hΘ aux_sym_6589 (X (Sum.inr (some aux_sym_3644)) * aux_sym_7815 - 1) (by
      rw [map_sub, map_mul, map_one, option_aeval_of_mvpoly_lem_10, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ hW'))
    rwa [map_sub, map_mul, map_one, option_aeval_of_mvpoly_lem_10, aeval_X, sub_eq_zero] at h
  have aux_sym_8590 : mvpolyPolyIdealDef_13 𝓜 (aux_sym_4781.AuxNs6735.aux_decl_31 c) := by
    intro S _ c'' T Θ v' hc hu hΘ aux_sym_6589
    refine ⟨IsUnit.of_mul_eq_one_right _ (hdiff S c'' T Θ v' hc hu hΘ aux_sym_6589), fun f => ?_,
      h_step_40667 S c'' T Θ v' hc hu hΘ aux_sym_6589, ?_, fun β hβ => absurd (Subsingleton.elim β ()) hβ⟩
    · have h := spec S c'' T Θ v' hc hu hΘ aux_sym_6589
          (X (Sum.inr (some f)) * X (Sum.inr (some (𝓜.inv f))) - 1)
        (by simp [aux_sym_4781.AuxNs6735.optionDef_25, 𝓜, mul_inv_cancel₀ (hF0 f.1 f.2)])
      simpa [aux_sym_4781.AuxNs6735.optionDef_25, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ aux_sym_6589 (X (Sum.inr (some pt)) - ∏ i, X (Sum.inl (Sum.inr i)))
        (by simp [aux_sym_4781.AuxNs6735.optionDef_25, pt])
      simpa [aux_sym_4781.AuxNs6735.optionDef_25, sub_eq_zero] using h
  have complete : mvpolyPolyIdealDef_10 𝓜 (aux_sym_4781.AuxNs6735.aux_decl_31 c) := by
    refine ⟨aux_sym_6198, sa', aux_sym_6682, aux_sym_3644, fun S _ c'' T Θ v' hc hu hΘ aux_sym_6589 =>
        ⟨?_, ?_, hdiff S c'' T Θ v' hc hu hΘ aux_sym_6589⟩⟩
    · have h := spec S c'' T Θ v' hc hu hΘ aux_sym_6589
          (X (Sum.inr (some aux_sym_6198)) - X (Sum.inr (some sa')) - X (Sum.inr none))
        (by simp [aux_sym_4781.AuxNs6735.optionDef_25, aux_sym_6198, sa'])
      simpa [aux_sym_4781.AuxNs6735.optionDef_25, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ aux_sym_6589 (X (Sum.inr (some aux_sym_6682)) * rename Sum.inl dl - 1) (by
        rw [map_sub, map_mul, map_one, option_aeval_of_mvpoly_lem_13, aeval_X]
        exact sub_eq_zero.2 (inv_mul_cancel₀ h_step_27451))
      rwa [map_sub, map_mul, map_one, option_aeval_of_mvpoly_lem_13, aeval_X, sub_eq_zero] at h
  have h_step_25479 := aux_le_lem_253 hG
  have hmono : ∀ b, b ≤ G b := fun b => by have := h_step_25479 b; nlinarith
  have hN₁ : N₁ ≤ G g := le_trans (Nat.mul_le_mul_right _ (by norm_num)) (h_step_25479 g)
  have h2 : G N₁ ≤ G (G g) := hG.1 hN₁
  have h12 : G g ≤ G (G g) := hmono _
  have h23 : G (G g) ≤ G (G (G g)) := hmono _
  have aux_sym_4030 : G (G (G g)) ≤ G^[4] g := hmono _
  have hgy : g ≤ G (G g) := (hmono g).trans h12
  have aux_sym_8385 : 6 * g + 11 ≤ G^[4] g :=
    le_trans (aux_le_lem_195 g) ((h_step_25479 g).trans (h12.trans (h23.trans aux_sym_4030)))
  have hN₂ : N₂ ≤ 3 * G (G g) + 1 := by show 2 * G N₁ + 1 + N₁ ≤ _; omega
  have hN₃ : N₃ ≤ G^[4] g := by
    have e1 : N₃ ≤ (8 * G (G g) + 17) * (3 * G (G g) + 1) := Nat.mul_le_mul (by omega) hN₂
    have e2 : (8 * G (G g) + 17) * (3 * G (G g) + 1) ≤ 1000 * (G (G g) + 1) ^ 2 := aux_le_lem_8436 _
    exact e1.trans (e2.trans ((h_step_25479 _).trans aux_sym_4030))
  have bounded : AuxNs508.cardDef_18 (G^[4] g) 𝓜 := by
    refine ⟨?_, AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 ((?_ : _ ≤ N₃).trans hN₃)
        (AuxNs3157.AuxNs210.AuxNs3435.prod_of_mvpoly_lem_2 Finset.univ _ fun f _ => hD f),
      ⟨hW.1.trans
          (by omega), fun j => AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (by omega) (hW.2 j)⟩,
      fun f => AuxNs3157.AuxNs210.AuxNs3435.of_mvpoly_option_lem_19
          (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 hN₃ (h_step_34441 f)), fun _ =>
              AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_83 _⟩
    · have hΦ : Fintype.card Φ = F.card := Fintype.card_coe F
      show s + card γ + Fintype.card Φ + card Unit ≤ _
      rw [hΦ, Fintype.card_unit]
      omega
    · simp only [Finset.card_univ, Fintype.card_coe]
      exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨Φ, inferInstance, 𝓜, Subtype.val, co, sym, ⟨aux_sym_8590, complete, bounded⟩, rfl,
    ⟨isUnit_iff_ne_zero.2 h_step_27451, h_step_4185, hgen⟩, rfl, ?_⟩
  intro S _ c'' T Θ v' hc ⟨hu, hΘ, aux_sym_6589⟩
  refine ⟨funext (h_step_40667 S c'' T Θ v' hc hu hΘ aux_sym_6589), fun f => ⟨?_, ?_⟩, fun h hh => ?_⟩
  · have h := spec S c'' T Θ v' hc hu hΘ aux_sym_6589 (X (Sum.inr (some (aux_sym_3037 f))) * rename ρ (den f) - 1) (by
      rw [map_sub, map_mul, map_one, aeval_of_mvpoly_lem_24, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ (hnd f).2.2.2))
    rw [map_sub, map_mul, map_one, aeval_of_mvpoly_lem_24, aeval_X, sub_eq_zero] at h
    exact IsUnit.of_mul_eq_one_right _ h
  · have h := spec S c'' T Θ v' hc hu hΘ aux_sym_6589
        (X (Sum.inr (some (sym f))) * rename ρ (den f) - rename ρ (num f)) (by
      rw [map_sub, map_mul, aeval_of_mvpoly_lem_24, aeval_of_mvpoly_lem_24, aeval_X]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ (hnd f).2.2.2))
    rwa [map_sub, map_mul, aeval_of_mvpoly_lem_24, aeval_of_mvpoly_lem_24, aeval_X,
        sub_eq_zero] at h
  · have h' := spec S c'' T Θ v' hc hu hΘ aux_sym_6589 (rename ρ h)
        (by rw [aeval_of_mvpoly_lem_24]; exact hh)
    rwa [aeval_of_mvpoly_lem_24] at h'

end aux_sym_4781.aux_sym_9190.aux_sym_2892
