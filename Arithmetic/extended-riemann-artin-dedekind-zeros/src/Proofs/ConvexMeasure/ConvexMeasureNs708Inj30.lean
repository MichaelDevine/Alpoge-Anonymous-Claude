module
public import Mathlib
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs708

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

open Classical in
private def injDef_30 {A B : Type} [Nonempty B] (ψ : B → A) (x : A × B) : B :=
  if x.1 ∈ Set.range ψ then Function.invFun ψ x.1 else x.2

private theorem convex_measure_prop_of_inj_lem_14 {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (ψ : B → A)
    (hψ : Function.Injective ψ) : CoreArithmeticNs118 (injDef_30 ψ) := by
  classical
  intro c
  have h_step_hyp_26934 : Nat.card {x : A × B // injDef_30 ψ x = c} = Fintype.card A := by
    let φ : {x : A × B // injDef_30 ψ x = c} → A := fun x =>
      if x.1.1 ∈ Set.range ψ then ψ x.1.2 else x.1.1
    have hφ : Function.Bijective φ := by
      constructor
      · rintro ⟨⟨a, b⟩, hx⟩ ⟨⟨a', b'⟩, hx'⟩ h
        by_cases ha : a ∈ Set.range ψ <;> by_cases ha' : a' ∈ Set.range ψ
        · dsimp only [φ] at h
          simp only [ha, ha', ↓reduceIte] at h
          have hb : ψ b = ψ b' := h
          have hb' : b = b' := hψ hb
          have h1 : Function.invFun ψ a = c := by simpa [injDef_30, ha] using hx
          have h2 : Function.invFun ψ a' = c := by simpa [injDef_30, ha'] using hx'
          have h_eq_hyp_8490 : a = ψ c := by rw [← h1]; exact (Function.invFun_eq ha).symm
          have h2' : a' = ψ c := by rw [← h2]; exact (Function.invFun_eq ha').symm
          subst hb' h_eq_hyp_8490 h2'
          rfl
        · dsimp only [φ] at h
          simp only [ha, ha', ↓reduceIte] at h
          have h' : ψ b = a' := h
          exact absurd ⟨b, h'⟩ ha'
        · dsimp only [φ] at h
          simp only [ha, ha', ↓reduceIte] at h
          have h' : a = ψ b' := h
          exact absurd ⟨b', h'.symm⟩ ha
        · dsimp only [φ] at h
          simp only [ha, ha', ↓reduceIte] at h
          have h' : a = a' := h
          have hb : b = c := by simpa [injDef_30, ha] using hx
          have hb' : b' = c := by simpa [injDef_30, ha'] using hx'
          subst h' hb hb'
          rfl
      · intro a
        by_cases ha : a ∈ Set.range ψ
        · obtain ⟨b, rfl⟩ := ha
          have hc : injDef_30 ψ (ψ c, b) = c := by
            simp only [injDef_30, Set.mem_range_self, ite_true]
            exact Function.leftInverse_invFun hψ c
          refine ⟨⟨(ψ c, b), hc⟩, ?_⟩
          simp [φ]
        · have hc : injDef_30 ψ (a, c) = c := by simp only [injDef_30, ha, ↓reduceIte]
          refine ⟨⟨(a, c), hc⟩, ?_⟩
          simp only [φ, ha, ↓reduceIte]
    rw [Nat.card_eq_of_bijective φ hφ, Nat.card_eq_fintype_card]
  rw [h_step_hyp_26934, Fintype.card_prod]

theorem convex_measure_mem_of_inj_lem {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (ψ : B → A)
    (hψ : Function.Injective ψ) {G : towerBound → A} (hG : MatrixLinearNs1134 G) :
    ∃ V : towerBound → B, MatrixLinearNs1134 V ∧ ∀ ω, G ω ∈ Set.range ψ → ψ (V ω) = G ω := by
  classical
  obtain ⟨F, hF, hFG⟩ := sum_eq_zero_of_submodule_card_lem B hG.1
  have h_step_hyp_18170 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 G F) := convex_measure_iff_lem_102.2 ⟨hG, hF, hFG.symm⟩
  refine ⟨injDef_30 ψ ∘ mvpoly_poly_eq_lem_28 G F, h_step_hyp_18170.comp (convex_measure_prop_of_inj_lem_14 ψ hψ), fun ω hω => ?_⟩
  simp only [Function.comp, injDef_30, hω, ↓reduceIte]
  exact Function.invFun_eq hω

theorem card_eq_of_inj_lem_4 {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (ψ : B → A)
    (hψ : Function.Injective ψ) {G : towerBound → A} (hG : MatrixLinearNs1134 G) :
    card_abs_prod_le_lem (fun ω => G ω ∉ Set.range ψ) = 1 - (Fintype.card B : ℝ) / Fintype.card A := by
  classical
  have hcomp := CombinatoricsGraphNs104.combinatorics_graph_eq_lem_4750 hG.1 (fun a => a ∉ Set.range ψ) (s := Finset.univ)
    (fun ω => Finset.mem_univ _)
  rw [hcomp]
  simp only [hG.2, Finset.sum_const, nsmul_eq_mul]
  have hBA : Fintype.card B ≤ Fintype.card A := Fintype.card_le_of_injective ψ hψ
  have hA : 0 < Fintype.card A := lt_of_lt_of_le Fintype.card_pos hBA
  have hrange : (Finset.univ.filter fun a : A => a ∈ Set.range ψ).card = Fintype.card B := by
    have : (Finset.univ.filter fun a : A => a ∈ Set.range ψ) = Finset.univ.image ψ := by
      ext a
      simp [eq_comm]
    rw [this, Finset.card_image_of_injective _ hψ, Finset.card_univ]
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset A))
    (fun a => a ∈ Set.range ψ)
  rw [hrange, Finset.card_univ] at hsplit
  have hcard : ((Finset.univ.filter fun a : A => a ∉ Set.range ψ).card : ℝ) =
      (Fintype.card A : ℝ) - Fintype.card B := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hsplit
    simp only [Nat.cast_add] at h
    linarith
  have hA' : (0 : ℝ) < Fintype.card A := by exact_mod_cast hA
  have hfin : ((Finset.univ.filter fun a : A => a ∉ Set.range ψ).card : ℝ) * (1 / Fintype.card A) =
      1 - (Fintype.card B : ℝ) / Fintype.card A := by
    rw [hcard]
    field_simp
  convert hfin using 4
  ext a
  simp

theorem inj_eq_of_card_lem {A Γ : Type} [Fintype A] [DecidableEq Γ] (f : A → Γ) (k : ℕ)
    (hk : ∀ γ, k ≤ Fintype.card {a // f a = γ}) :
    ∃ ψ : Γ × Fin k → A, Function.Injective ψ ∧ ∀ x, f (ψ x) = x.1 := by
  have h_eq_hyp_2418 : ∀ γ, Nonempty (Fin k ↪ {a // f a = γ}) := fun γ =>
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hk γ)
  let emb : ∀ γ, Fin k ↪ {a // f a = γ} := fun γ => (h_eq_hyp_2418 γ).some
  refine ⟨fun x => (emb x.1 x.2).1, ?_, fun x => (emb x.1 x.2).2⟩
  rintro ⟨γ, i⟩ ⟨γ', i'⟩ h
  have hγ : γ = γ' := by
    have h1 := (emb γ i).2
    have h2 := (emb γ' i').2
    simp only at h
    rw [← h1, ← h2, h]
  subst hγ
  have : emb γ i = emb γ i' := Subtype.ext h
  rw [(emb γ).injective this]

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs708
