import Proofs.PolynomialRings.CoreArithmeticNs1128PolynomialRingsEqPart4
import Proofs.CombinatoricsGraph.PolynomialRingsNs54MvpolyPolySupp

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs1128
open Arithmetic2 MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs1930.WittSubspaceNs138
open Fintype (card)

open PolynomialRingsNs726 in
theorem polynomial_rings_eq_lem_2356 : IsPolynomialRingsEqPred378 := by
  intro _ cover a G hG inverse g s F K γ ι Ψ _ _ _ _ _ _ _ c e x θ W B A num den hs hcard _ hW hB hA
      h_step_hyp_59764 hind hx0
    hnd h_step_hyp_4764 artin_galois_exists_of_submodule_matrix_lem h_step_hyp_16014 hBA
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  set c' : γ → K := algebraMap F K ∘ c with hc'
  set t : Fin s → K := x ∘ e with ht
  set ϑ : K := mvpolyPolyDef_56 c' x θ with val_fld_2606
  let ev : MvPolynomial (Option (γ ⊕ Fin s)) ℤ →ₐ[ℤ] K := aeval fun o => o.elim ϑ (Sum.elim c' t)
  have hsg : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  obtain ⟨k, core_arithmetic_exists_lem_758, h_step_hyp_17552, core_arithmetic_eq_lem_1694⟩ : ∃ k : ℤ, (k : K) ≠ 0 ∧ ϑ + k ≠ 0 ∧ k.natAbs ≤ 2 := by
    by_cases h : ϑ + 1 = 0
    · refine ⟨2, by norm_num, fun h2 => one_ne_zero (α := K) ?_, by norm_num⟩
      push_cast at h2
      linear_combination h2 - h
    · exact ⟨1, by norm_num, by simpa using h, by norm_num⟩
  have hW' := poly_deriv_ne_zero_of_mvpoly_lem_12 c' t ϑ h_step_hyp_59764 h_step_hyp_4764 artin_galois_exists_of_submodule_matrix_lem
  let N₁ := 10 * (g + 1) ^ 2
  let ArtinGaloisClosureNs : K → Prop := fun y => ∃ b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ, Bounded2 N₁ b₁ ∧
    Bounded2 N₁ b₂ ∧ ev b₂ ≠ 0 ∧ ev b₂ * y = ev b₁
  have matrix_linear_le_lem_796 : ∀ N, Bounded2 N (1 : MvPolynomial (Option (γ ⊕ Fin s)) ℤ) := fun N => by
    simpa using MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_tot_deg_le_lem_60 (σ := Option (γ ⊕ Fin s)) (g := N) (m := 1)
        (by simpa using Nat.one_le_two_pow)
  have hconst : ∀ p, Bounded2 N₁ p → ArtinGaloisClosureNs (ev p) := fun p hp => ⟨p, 1, hp, matrix_linear_le_lem_796 N₁, by simp, by simp⟩
  have hβ : ev ((optionEquivLeft ℤ _).symm B ^ g) = mvpolyPolyDef_1012 c' t ϑ B ^ g := by
    rw [map_pow]
    exact congrArg (· ^ g) (polynomial_rings_eq_of_mvpoly_poly_lem_356 c' t ϑ B)
  have h_log_hyp_264 : Bounded2 N₁ ((optionEquivLeft ℤ _).symm B ^ g) :=
    MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_318 (polynomial_rings_prop_of_mvpoly_poly_lem_1116 hB) g)
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, Bounded2 g Q → ∃ b, Bounded2 N₁ b ∧
      ev b = ev ((optionEquivLeft ℤ _).symm B ^ g) * mvpolyPolyDef_56 c' x Q := fun Q hQ => by
    obtain ⟨h1, h2⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_134 c' x t ϑ hB hA hBA hQ
    exact ⟨_, h1, h2.trans (by rw [hβ])⟩
  have h_ne_zero_hyp_1696 : ev ((optionEquivLeft ℤ _).symm B ^ g) ≠ 0 := by rw [hβ]; exact pow_ne_zero _ h_step_hyp_16014
  have h_step_hyp_11326 : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, Bounded2 g Q → ArtinGaloisClosureNs (mvpolyPolyDef_56 c' x Q) :=
      fun Q hQ => by
    obtain ⟨b, hb, hbe⟩ := matrix_linear_eq_of_mvpoly_poly_lem_444 Q hQ
    exact ⟨b, _, hb, h_log_hyp_264, h_ne_zero_hyp_1696, hbe.symm⟩
  have hinv : ∀ y, ArtinGaloisClosureNs y → y ≠ 0 → ArtinGaloisClosureNs y⁻¹ := fun y ⟨b₁, b₂, h₁, h₂, h0, hy⟩ hy0 =>
    ⟨b₂, b₁, h₂, h₁, by rw [← hy]; exact mul_ne_zero h0 hy0, by
        rw [← hy, mul_assoc, mul_inv_cancel₀ hy0, mul_one]⟩
  let MatrixLinearNs972 : MvPolynomial (γ ⊕ ι) ℤ := ∏ i, X (Sum.inr (e i))
  have h_step_hyp_45786 : mvpolyPolyDef_56 c' x MatrixLinearNs972 = ∏ i, t i := by simp [MatrixLinearNs972, mvpolyPolyDef_56]; rfl
  let F₁ : Finset K := (Finset.univ.image x ∪ Finset.univ.image
    (fun f => mvpolyPolyDef_56 c' x (num f) / mvpolyPolyDef_56 c' x (den f)) ∪ Finset.univ.image
        fun f =>
        mvpolyPolyDef_56 c' x (den f)) ∪ {∏ i, t i, ϑ + k, (k : K), mvpolyPolyDef_1012 c' t ϑ
            (Polynomial.derivative W)}
  have hF₁ : ∀ y ∈ F₁, y ≠ 0 ∧ ArtinGaloisClosureNs y := by
    intro y hy
    simp only [F₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hy
    rcases hy with ((⟨l, rfl⟩ | ⟨f, rfl⟩) | ⟨f, rfl⟩) | rfl | rfl | rfl | rfl
    · refine ⟨hx0 l, (optionEquivLeft ℤ _).symm (A l), (optionEquivLeft ℤ _).symm B,
        MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (polynomial_rings_prop_of_mvpoly_poly_lem_1116 (hA l)),
        MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (polynomial_rings_prop_of_mvpoly_poly_lem_1116 hB), ?_, ?_⟩
      · exact (polynomial_rings_eq_of_mvpoly_poly_lem_356 c' t ϑ B).trans_ne h_step_hyp_16014
      · exact (congrArg (· * x l) (polynomial_rings_eq_of_mvpoly_poly_lem_356 c' t ϑ B)).trans
          ((hBA l).trans (polynomial_rings_eq_of_mvpoly_poly_lem_356 c' t ϑ (A l)).symm)
    · obtain ⟨hn, hd, core_arithmetic_le_lem_1142, core_arithmetic_exists_lem_828⟩ := hnd f
      obtain ⟨b₁, hb₁, he₁⟩ := matrix_linear_eq_of_mvpoly_poly_lem_444 _ hn
      obtain ⟨b₂, hb₂, he₂⟩ := matrix_linear_eq_of_mvpoly_poly_lem_444 _ hd
      refine ⟨div_ne_zero core_arithmetic_le_lem_1142 core_arithmetic_exists_lem_828, b₁, b₂, hb₁, hb₂, by rw [he₂]; exact mul_ne_zero h_ne_zero_hyp_1696 core_arithmetic_exists_lem_828, ?_⟩
      rw [he₁, he₂]
      field_simp
    · exact ⟨(hnd f).2.2.2, h_step_hyp_11326 _ (hnd f).2.1⟩
    · refine ⟨Finset.prod_ne_zero_iff.2 fun i _ => hx0 _, ?_⟩
      rw [← h_step_hyp_45786]
      exact h_step_hyp_11326 MatrixLinearNs972 (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (by simp; omega)
          (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.prod_mem_of_mvpoly_poly_lem_12 Finset.univ _
              fun i _ => MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 _))
    · refine ⟨h_step_hyp_17552, ?_⟩
      have := hconst (X none + C k) (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190
          (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1126 (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 none)
            (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_tot_deg_le_lem_60 (by simpa using core_arithmetic_eq_lem_1694))))
      simpa [ev] using this
    · refine ⟨core_arithmetic_exists_lem_758, ?_⟩
      have := hconst (C k) (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190
          (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_tot_deg_le_lem_60 (g := 1) (by simpa using core_arithmetic_eq_lem_1694)))
      simpa [ev] using this
    · refine ⟨hW', ?_⟩
      have := hconst _ (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190
          (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (polynomial_rings_prop_of_mvpoly_poly_lem_1116 (poly_deriv_prop_of_mvpoly_lem hW)))
      rwa [polynomial_rings_eq_of_mvpoly_poly_lem_356] at this
  let F₀ : Finset K := F₁ ∪ F₁.image (·⁻¹)
  have hF₀ : ∀ y ∈ F₀, y ≠ 0 ∧ y⁻¹ ∈ F₀ ∧ ArtinGaloisClosureNs y := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact ⟨(hF₁ y h).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), (hF₁ y h).2⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      exact ⟨inv_ne_zero (hF₁ z hz).1, by rw [inv_inv]; exact Finset.mem_union_left _ hz,
        hinv z (hF₁ z hz).2 (hF₁ z hz).1⟩
  have h_mem_hyp_340 : ∀ y ∈ F₁, y ∈ F₀ := fun y hy => Finset.mem_union_left _ hy
  have h_card_le_hyp_378 : F₀.card ≤ 4 * g + 8 := by
    have h₁ : F₁.card ≤ card ι + card Ψ + card Ψ + 4 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_le_four))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add ?_ ?_)) ?_) <;> exact Finset.card_image_le.trans (by simp)
    have h₀ : F₀.card ≤ F₁.card + F₁.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    omega
  let N₂ := 2 * G N₁ + 1 + N₁
  have h_le_hyp_8788 : PolynomialRingsNs1488 N₁ W := ⟨hW.1.trans (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith),
    fun j => MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (hW.2 j)⟩
  have hrep : ∀ y : {y // y ∈ F₀}, ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ)
      (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ), Bounded2 N₂ D ∧ Bounded2 N₂ P ∧ mvpolyPolyDef_56 c' t D
          ≠ 0 ∧
          mvpolyPolyDef_56 c' t D * y.1 = ev P := by
    intro y
    obtain ⟨b₁, b₂, h₁, h₂, h0, hy⟩ := (hF₀ y.1 y.2).2.2
    obtain ⟨D, P, hD, hP, hD0, h_eq_hyp_7458⟩ := PolynomialRingsNs726.mvpoly_poly_ne_zero_lem_194 inverse c' t ϑ h_step_hyp_59764 h_le_hyp_8788
        h_step_hyp_4764 artin_galois_exists_of_submodule_matrix_lem h₁
        h₂ h0 hy
    exact ⟨D, P, MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) hD, hP, hD0, h_eq_hyp_7458⟩
  choose D P hD hP hD0 h_eq_hyp_7458 using hrep
  let dl : MvPolynomial (γ ⊕ Fin s) ℤ := ∏ f, D f
  have h_step_hyp_31108 : mvpolyPolyDef_56 c' t dl ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f _ => hD0 f
  let F : Finset K := F₀ ∪ {mvpolyPolyDef_56 c' t dl, (mvpolyPolyDef_56 c' t dl)⁻¹}
  have h_mem_hyp_482 : ∀ y ∈ F, y ∈ F₀ ∨ y = mvpolyPolyDef_56 c' t dl ∨ y = (mvpolyPolyDef_56 c' t dl)⁻¹ :=
      fun y hy =>
    (Finset.mem_union.1 hy).imp_right fun h => by simpa using h
  have h_mem_hyp_2550 : ∀ y ∈ F₀, y ∈ F := fun y hy => Finset.mem_union_left _ hy
  have hF0 : ∀ y ∈ F, y ≠ 0 := fun y hy => by
    rcases h_mem_hyp_482 y hy with h | rfl | rfl
    · exact (hF₀ y h).1
    · exact h_step_hyp_31108
    · exact inv_ne_zero h_step_hyp_31108
  have h_cont_hyp_136 : ∀ y ∈ F, y⁻¹ ∈ F := fun y hy => by
    rcases h_mem_hyp_482 y hy with h | rfl | rfl
    · exact h_mem_hyp_2550 _ (hF₀ y h).2.1
    · simp [F]
    · simp [F]
  have hcard : F.card ≤ 4 * g + 10 :=
    (Finset.card_union_le _ _).trans (by
        have := Finset.card_le_two (a := mvpolyPolyDef_56 c' t dl) (b := (mvpolyPolyDef_56 c' t
            dl)⁻¹); omega)
  let N₃ := (2 * F₀.card + 1) * N₂
  have h_le_hyp_4608 : ∀ f : {y // y ∈ F}, ∃ p, Bounded2 N₃ p ∧ mvpolyPolyDef_56 c' t dl * f.1 = ev p := by
    intro f
    rcases h_mem_hyp_482 f.1 f.2 with h | h | h
    · refine ⟨P ⟨f.1, h⟩ * rename some (∏ f' ∈ Finset.univ.erase ⟨f.1, h⟩, D f'),
        MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 ?_
        (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300 (hP _)
            (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020
                (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.prod_mem_of_mvpoly_poly_lem_12 _ _ fun f' _ => hD f') some)), ?_⟩
      · have : (Finset.univ.erase (⟨f.1, h⟩ : {y // y ∈ F₀})).card ≤ F₀.card :=
          (Finset.card_erase_le).trans (by simp)
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [map_mul, ← h_eq_hyp_7458, polynomial_rings_eq_of_mvpoly_poly_lem_378, map_prod, map_prod,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨f.1, h⟩ : {y // y ∈ F₀}))]
        ring
    · refine ⟨rename some (dl * dl), MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 ?_
        (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300
        (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.prod_mem_of_mvpoly_poly_lem_12 Finset.univ _ fun f' _ => hD f')
            (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.prod_mem_of_mvpoly_poly_lem_12 Finset.univ _ fun f' _ => hD f')) some), ?_⟩
      · simp only [Finset.card_univ, Fintype.card_coe]
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [polynomial_rings_eq_of_mvpoly_poly_lem_378, h, map_mul]
    · refine ⟨1, matrix_linear_le_lem_796 N₃, ?_⟩
      rw [h, mul_inv_cancel₀ h_step_hyp_31108, map_one]
  choose h_step_hyp_14128 h_step_hyp_38972 h_le_hyp_4608 using h_le_hyp_4608
  have polynomial_rings_eq_lem_6720 : ∀ y ∈ F₁, y ∈ F := fun y hy => h_mem_hyp_2550 _ (h_mem_hyp_340 _ hy)
  have h_step_hyp_1918 : ∀ {y}, y ∈ F₁ → y⁻¹ ∈ F := fun hy => h_cont_hyp_136 _ (polynomial_rings_eq_lem_6720 _ hy)
  let Φ := {y // y ∈ F}
  let co : ι → Φ := fun l => ⟨x l, polynomial_rings_eq_lem_6720 _ (by simp [F₁])⟩
  let sym : Ψ → Φ :=
      fun f => ⟨mvpolyPolyDef_56 c' x (num f) / mvpolyPolyDef_56 c' x (den f), polynomial_rings_eq_lem_6720 _ (by simp [F₁])⟩
  let has_deriv_eq_lem_26 : Ψ → Φ := fun f => ⟨(mvpolyPolyDef_56 c' x (den f))⁻¹, h_step_hyp_1918 (by simp [F₁])⟩
  let pt : Φ := ⟨∏ i, t i, polynomial_rings_eq_lem_6720 _ (by simp [F₁])⟩
  let polynomialRingsDef_692 : Φ := ⟨ϑ + k, polynomial_rings_eq_lem_6720 _ (by simp [F₁])⟩
  let sa' : Φ := ⟨k, polynomial_rings_eq_lem_6720 _ (by simp [F₁])⟩
  let artin_galois_le_lem_2234 : Φ := ⟨(mvpolyPolyDef_56 c' t dl)⁻¹, by simp [F]⟩
  let polynomial_rings_eq_lem_2330 : Φ := ⟨(mvpolyPolyDef_1012 c' t ϑ (Polynomial.derivative W))⁻¹, h_step_hyp_1918 (by simp [F₁])⟩
  let 𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ Unit :=
    { dl := dl
      W := W
      el := fun f => optionEquivLeft ℤ _ (h_step_hyp_14128 f)
      mp := fun _ => 1
      inv := fun f => ⟨f.1⁻¹, h_cont_hyp_136 f.1 f.2⟩
      fr := fun _ i => co (e i)
      root := ()
      par := id
      rk := fun _ => 0
      pos := fun _ => ⟨0, hs⟩
      P := fun _ => 0
      u := fun _ => pt
      u' := fun _ => pt
      absDef_232 := fun _ => pt
      monic := ⟨h_step_hyp_59764, fun _ => Polynomial.monic_one⟩
      finrank_le_lem_280 := fun _ => Nat.zero_le _
      nat_deg_prop_of_poly_coeff_lem_2 := rfl
      step := fun β h => absurd (Subsingleton.elim β ()) h }
  have hgen : ∀ f, mvpolyPolyDef_56 c' t 𝓜.dl * f.1 = mvpolyPolyDef_1012 c' t ϑ (𝓜.el f) := fun f =>
    (h_le_hyp_4608 f).trans (polynomial_rings_eq_of_mvpoly_poly_lem_1328 c' t ϑ (h_step_hyp_14128 f)).symm
  have spec : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      IsMvpolyPolyPropPred66 (ExplicitBounds.ArtinGaloisNs3096.primePrimeDef c) c'' → IsUnit (mvpolyPolyDef_56 c'' T 𝓜.dl) →
          mvpolyPolyDef_1012 c'' T Θ 𝓜.W = 0 →
      (∀ f, mvpolyPolyDef_56 c'' T 𝓜.dl * v' f = mvpolyPolyDef_1012 c'' T Θ (𝓜.el f)) →
      ∀ H : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ, aeval (ExplicitBounds.ArtinGaloisNs3096.mvpolyPolyDef_278 c' t ϑ
          Subtype.val) H = 0 →
        aeval (ExplicitBounds.ArtinGaloisNs3096.mvpolyPolyDef_278 c'' T Θ v') H = 0 := by
    intro S _ c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176 H hH
    exact cover K S γ (Fin s) Φ 𝓜.dl W 𝓜.el c' t ϑ Subtype.val c'' T Θ v' h_step_hyp_59764 artin_galois_exists_of_submodule_matrix_lem h_step_hyp_4764 hgen
      (fun f hf => polynomial_rings_eq_zero_of_mvpoly_poly_lem_100 c t hind c'' T hc hf) hu hΘ core_arithmetic_eq_lem_15176 H
          (RingHom.mem_ker.2 hH)
  let ρ : γ ⊕ ι → (γ ⊕ Fin s) ⊕ Option Φ :=
      Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l => Sum.inr (some (co l))
  let ArtinGaloisJoinNs : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ :=
    (Polynomial.derivative W).eval₂ (rename
        (Sum.inl : γ ⊕ Fin s → (γ ⊕ Fin s) ⊕ Option Φ)).toRingHom
      (X (Sum.inr none))
  have h_step_hyp_46074 : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      IsMvpolyPolyPropPred66 (ExplicitBounds.ArtinGaloisNs3096.primePrimeDef c) c'' → IsUnit (mvpolyPolyDef_56 c'' T 𝓜.dl) →
          mvpolyPolyDef_1012 c'' T Θ 𝓜.W = 0 →
      (∀ f, mvpolyPolyDef_56 c'' T 𝓜.dl * v' f = mvpolyPolyDef_1012 c'' T Θ (𝓜.el f)) → ∀ i, v' (co (e
          i)) = T i := by
    intro S _ c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176 i
    have h := spec S c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176
        (X (Sum.inr (some (co (e i)))) - X (Sum.inl (Sum.inr i)))
      (by simp [ExplicitBounds.ArtinGaloisNs3096.mvpolyPolyDef_278, co, t])
    simpa [ExplicitBounds.ArtinGaloisNs3096.mvpolyPolyDef_278, sub_eq_zero] using h
  have hdiff : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      IsMvpolyPolyPropPred66 (ExplicitBounds.ArtinGaloisNs3096.primePrimeDef c) c'' → IsUnit (mvpolyPolyDef_56 c'' T 𝓜.dl) →
          mvpolyPolyDef_1012 c'' T Θ 𝓜.W = 0 →
      (∀ f, mvpolyPolyDef_56 c'' T 𝓜.dl * v' f = mvpolyPolyDef_1012 c'' T Θ (𝓜.el f)) →
      v' polynomial_rings_eq_lem_2330 * mvpolyPolyDef_1012 c'' T Θ (Polynomial.derivative W) = 1 := by
    intro S _ c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176
    have h := spec S c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176 (X (Sum.inr (some polynomial_rings_eq_lem_2330)) * ArtinGaloisJoinNs - 1) (by
      rw [map_sub, map_mul, map_one, polynomial_rings_eq_of_mvpoly_poly_lem_988, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ hW'))
    rwa [map_sub, map_mul, map_one, polynomial_rings_eq_of_mvpoly_poly_lem_988, aeval_X, sub_eq_zero] at h
  have conjecture_proved_entry : IsMvpolyPolyPropPred122 𝓜 (ExplicitBounds.ArtinGaloisNs3096.primePrimeDef c) := by
    intro S _ c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176
    refine ⟨IsUnit.of_mul_eq_one_right _ (hdiff S c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176), fun f => ?_,
      h_step_hyp_46074 S c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176, ?_, fun β hβ => absurd (Subsingleton.elim β ()) hβ⟩
    · have h := spec S c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176
          (X (Sum.inr (some f)) * X (Sum.inr (some (𝓜.inv f))) - 1)
        (by simp [ExplicitBounds.ArtinGaloisNs3096.mvpolyPolyDef_278, 𝓜, mul_inv_cancel₀ (hF0 f.1 f.2)])
      simpa [ExplicitBounds.ArtinGaloisNs3096.mvpolyPolyDef_278, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176 (X (Sum.inr (some pt)) - ∏ i, X (Sum.inl (Sum.inr i)))
        (by simp [ExplicitBounds.ArtinGaloisNs3096.mvpolyPolyDef_278, pt])
      simpa [ExplicitBounds.ArtinGaloisNs3096.mvpolyPolyDef_278, sub_eq_zero] using h
  have complete : IsMvpolyPolyPropPred108 𝓜 (ExplicitBounds.ArtinGaloisNs3096.primePrimeDef c) := by
    refine ⟨polynomialRingsDef_692, sa', artin_galois_le_lem_2234, polynomial_rings_eq_lem_2330, fun S _ c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176 =>
        ⟨?_, ?_, hdiff S c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176⟩⟩
    · have h := spec S c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176
          (X (Sum.inr (some polynomialRingsDef_692)) - X (Sum.inr (some sa')) - X (Sum.inr none))
        (by simp [ExplicitBounds.ArtinGaloisNs3096.mvpolyPolyDef_278, polynomialRingsDef_692, sa'])
      simpa [ExplicitBounds.ArtinGaloisNs3096.mvpolyPolyDef_278, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176 (X (Sum.inr (some artin_galois_le_lem_2234)) * rename Sum.inl dl - 1) (by
        rw [map_sub, map_mul, map_one, polynomial_rings_eq_of_mvpoly_poly_lem_1236, aeval_X]
        exact sub_eq_zero.2 (inv_mul_cancel₀ h_step_hyp_31108))
      rwa [map_sub, map_mul, map_one, polynomial_rings_eq_of_mvpoly_poly_lem_1236, aeval_X, sub_eq_zero] at h
  have h_step_hyp_28838 := polynomial_rings_le_lem_54 hG
  have hmono : ∀ b, b ≤ G b := fun b => by have := h_step_hyp_28838 b; nlinarith
  have hN₁ : N₁ ≤ G g := le_trans (Nat.mul_le_mul_right _ (by norm_num)) (h_step_hyp_28838 g)
  have h2 : G N₁ ≤ G (G g) := hG.1 hN₁
  have h12 : G g ≤ G (G g) := hmono _
  have h23 : G (G g) ≤ G (G (G g)) := hmono _
  have complex_analytic_lt_lem_12 : G (G (G g)) ≤ G^[4] g := hmono _
  have hgy : g ≤ G (G g) := (hmono g).trans h12
  have matrixLinearDef_1242 : 6 * g + 11 ≤ G^[4] g :=
    le_trans (polynomial_rings_le_lem_38 g) ((h_step_hyp_28838 g).trans (h12.trans (h23.trans complex_analytic_lt_lem_12)))
  have hN₂ : N₂ ≤ 3 * G (G g) + 1 := by show 2 * G N₁ + 1 + N₁ ≤ _; omega
  have hN₃ : N₃ ≤ G^[4] g := by
    have e1 : N₃ ≤ (8 * G (G g) + 17) * (3 * G (G g) + 1) := Nat.mul_le_mul (by omega) hN₂
    have e2 : (8 * G (G g) + 17) * (3 * G (G g) + 1) ≤ 1000 * (G (G g) + 1) ^ 2 := polynomial_rings_le_lem_1530 _
    exact e1.trans (e2.trans ((h_step_hyp_28838 _).trans complex_analytic_lt_lem_12))
  have bounded : WittSubspaceNs86.IsWittSubspacePropPred4 (G^[4] g) 𝓜 := by
    refine ⟨?_, MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 ((?_ : _ ≤ N₃).trans hN₃)
        (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.prod_mem_of_mvpoly_poly_lem_12 Finset.univ _ fun f _ => hD f),
      ⟨hW.1.trans
          (by omega), fun j => MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (hW.2 j)⟩,
      fun f => MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.combinatorics_graph_prop_of_mvpoly_poly_lem_118
          (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 hN₃ (h_step_hyp_38972 f)), fun _ =>
              MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_le_lem_90 _⟩
    · have hΦ : Fintype.card Φ = F.card := Fintype.card_coe F
      show s + card γ + Fintype.card Φ + card Unit ≤ _
      rw [hΦ, Fintype.card_unit]
      omega
    · simp only [Finset.card_univ, Fintype.card_coe]
      exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨Φ, inferInstance, 𝓜, Subtype.val, co, sym, ⟨conjecture_proved_entry, complete, bounded⟩, rfl,
    ⟨isUnit_iff_ne_zero.2 h_step_hyp_31108, h_step_hyp_4764, hgen⟩, rfl, ?_⟩
  intro S _ c'' T Θ v' hc ⟨hu, hΘ, core_arithmetic_eq_lem_15176⟩
  refine ⟨funext (h_step_hyp_46074 S c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176), fun f => ⟨?_, ?_⟩, fun h hh => ?_⟩
  · have h := spec S c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176 (X (Sum.inr (some (has_deriv_eq_lem_26 f))) * rename ρ (den f) - 1) (by
      rw [map_sub, map_mul, map_one, polynomial_rings_eq_of_mvpoly_poly_lem_412, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ (hnd f).2.2.2))
    rw [map_sub, map_mul, map_one, polynomial_rings_eq_of_mvpoly_poly_lem_412, aeval_X, sub_eq_zero] at h
    exact IsUnit.of_mul_eq_one_right _ h
  · have h := spec S c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176
        (X (Sum.inr (some (sym f))) * rename ρ (den f) - rename ρ (num f)) (by
      rw [map_sub, map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_412, polynomial_rings_eq_of_mvpoly_poly_lem_412, aeval_X]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ (hnd f).2.2.2))
    rwa [map_sub, map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_412, polynomial_rings_eq_of_mvpoly_poly_lem_412, aeval_X,
        sub_eq_zero] at h
  · have h' := spec S c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176 (rename ρ h)
        (by rw [polynomial_rings_eq_of_mvpoly_poly_lem_412]; exact hh)
    rwa [polynomial_rings_eq_of_mvpoly_poly_lem_412] at h'

end ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs1128
