module
public import Proofs.IntermediateField.IntermediateFieldPolyMatrix9
public import Proofs.IntermediateField.IntermediateFieldPolyRingHomDefs

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

universe u

variable {Ω : Type u} {B : Type} [CommRing B] {k K : Ω → Type} [∀ o, Field (k o)] [∀ o, IsAlgClosed (k o)]
  [∀ o, Field (K o)] [∀ o, Algebra (k o) (K o)] [∀ o, aux_sym_6047 (k o) (K o)] {σ : AuxNs38}
  [∀ o, CharZero (k o)] {ev : ∀ o, B →+* k o} {ξ υ : ∀ o, K o} {G : σ.Γ → B[X][Y]} {N : σ.aux_sym_4509 → B[X][Y]}

namespace AuxNs4401

abbrev auxDef_4956 (β : AuxNs4401 σ) : Type :=
  Fin 2 ⊕ Unit ⊕ Fin β.r ⊕ Fin 3 × Fin β.r × Fin (σ.auxDef_1669 * β.d)

def auxDef_11165 (β : AuxNs4401 σ) : β.auxDef_4956 → σ.aux_sym_4509
  | .inl j => σ.inf j
  | .inr (.inl _) => β.eta
  | .inr (.inr (.inl i)) => β.fld_1839 i
  | .inr (.inr (.inr (j, i, e))) => ![β.top i e, β.bot i e, β.fld_410 i e] j

structure AuxNs1531 (β : AuxNs4401 σ) : Prop where
  injective : Function.Injective β.auxDef_11165
  ne : ∀ c j l, β.auxDef_11165 l ≠ σ.s c j

theorem aux_lem_5303 (β : AuxNs4401 σ) (hβ : β.AuxNs6177) (h_step_13620 : β.AuxNs1531) (h : σ.AuxNs6811 ev ξ υ G N)
    (hB : AuxNs52 ev) (hN : ∀ s, AuxNs5989 (σ.wt s * σ.auxDef_1669 ^ 2) (N s)) {π : B[X]} (hπ : π.coeff β.d = 1)
    (hd : π.natDegree ≤ β.d) {a : Fin β.r → B} (ha : polyRingHomAlgHomDef_2 ev ξ π a) :
    ∃ (x : σ.AuxInd2 → B) (y : β.CoeffInd → B), AuxNs38.Core x ∧ AuxNs364 y x ∧ AuxNs38.aux_sym_4716 x = G ∧
      (∀ s, s ∉ Set.range β.auxDef_11165 → AuxNs38.polyDef_198 x s = N s) ∧ polyCoeffSumDef_2 y = π ∧ auxDef_7728 y = a ∧
      σ.AuxNs6811 ev ξ υ (AuxNs38.aux_sym_4716 x) (AuxNs38.polyDef_198 x) := by
  classical
  obtain ⟨u, hu, h_step_9669⟩ := h.aux_sym_1234 hB
  obtain ⟨η, T, D, E, A, hη, hT, hD, hE, hA, h_step_55422, hfac, h_step_20222⟩ := β.of_poly_lem_241 hβ h hB hπ hd ha
  let val : β.auxDef_4956 → B[X][Y] := fun
    | .inl j => u j
    | .inr (.inl _) => η
    | .inr (.inr (.inl i)) => A i
    | .inr (.inr (.inr (j, i, e))) => ![T i e, D i e, E i e] j
  have aux_sym_1515 : ∀ l, σ.polyDef_25 ev ξ υ G (σ.wt (β.auxDef_11165 l)) (val l) := by
    rintro (j | _ | i | ⟨j, i, e⟩)
    · rw [auxDef_11165, σ.aux_sym_6531 j]
      exact hu j
    · exact hη
    · exact hA i
    · fin_cases j
      exacts [hT i e, hD i e, hE i e]
  set N' := Function.extend β.auxDef_11165 val N with hN'
  have h_step_49574 : ∀ l, N' (β.auxDef_11165 l) = val l := fun l => h_step_13620.injective.extend_apply _ _ l
  have h_step_6364 : ∀ s, s ∉ Set.range β.auxDef_11165 → N' s = N s := fun s hs => Function.extend_apply' _ _ _ hs
  have h_step_38299 : ∀ c j, N' (σ.s c j) = N (σ.s c j) := fun c j =>
    h_step_6364 _ fun ⟨l, hl⟩ => h_step_13620.ne c j l hl
  have h_step_41585 : σ.AuxNs6811 ev ξ υ G N' := by
    intro o
    refine (h o).congr (fun c j => by rw [h_step_38299]) fun s => ?_
    by_cases hs : s ∈ Set.range β.auxDef_11165
    · obtain ⟨l, rfl⟩ := hs
      simp only [AuxNs38.auxDef_284, h_step_49574]
      exact (aux_sym_1515 l).2 o
    · simp only [AuxNs38.auxDef_284, h_step_6364 s hs]
      exact (h o).mem s
  have aux_sym_8921 : ∀ s, AuxNs5989 (σ.wt s * σ.auxDef_1669 ^ 2) (N' s) := by
    intro s
    by_cases hs : s ∈ Set.range β.auxDef_11165
    · obtain ⟨l, rfl⟩ := hs
      rw [h_step_49574]
      exact (aux_sym_1515 l).1
    · rw [h_step_6364 s hs]
      exact hN s
  have h_step_29306 : ∀ j, N' (σ.inf j) = u j := fun j => h_step_49574 (.inl j)
  have hinf : σ.auxDef_10965 G N' := by
    simp only [AuxNs38.auxDef_10965, h_step_38299, h_step_29306]
    exact h_step_9669
  obtain ⟨x, hx, h_step_50430, h_step_14239⟩ := h_step_41585.aux_lem_16577 hB aux_sym_8921 hinf
  have hinv : ∀ i j, i ≠ j → ∃ b', (a i - a j) * b' = 1 := fun i j hij =>
    hB.aux_eq_lem_7 fun o => by
      rw [map_sub]
      exact sub_ne_zero.2 fun e => hij ((ha o).1 e)
  choose! inv hinv using hinv
  let y : β.CoeffInd → B := fun
    | .coeff j => π.coeff j
    | .value i => a i
    | .inverse i j => inv i j
  have aux_sym_8159 : polyCoeffSumDef_2 y = π := by
    change X ^ β.d + ∑ j : Fin β.d, monomial j.val (π.coeff j) = π
    conv_rhs => rw [π.as_sum_range' (β.d + 1) (Nat.lt_succ_of_le hd)]
    rw [Finset.sum_range_succ, hπ, ← X_pow_eq_monomial, add_comm,
      Fin.sum_univ_eq_sum_range (fun j => monomial j (π.coeff j))]
  have h_step_709 : auxDef_7728 y = a := rfl
  have h_step_54690 : N' β.eta = η := h_step_49574 (.inr (.inl ()))
  have htop : ∀ i e, N' (β.top i e) = T i e := fun i e => h_step_49574 (.inr (.inr (.inr (0, i, e))))
  have hbot : ∀ i e, N' (β.bot i e) = D i e := fun i e => h_step_49574 (.inr (.inr (.inr (1, i, e))))
  have h_step_28798 : ∀ i e, N' (β.fld_410 i e) = E i e := fun i e => h_step_49574 (.inr (.inr (.inr (2, i, e))))
  have h_step_42782 : ∀ i, N' (β.fld_1839 i) = A i := fun i => h_step_49574 (.inr (.inr (.inl i)))
  refine ⟨x, y, hx, ⟨?_, fun i j hij => hinv i j hij⟩, h_step_50430, fun s hs => ?_, aux_sym_8159, h_step_709, ?_⟩
  · change β.AuxNs145 (AuxNs38.aux_sym_4716 x σ.aux_decl_918) (AuxNs38.polyDef_198 x) (polyCoeffSumDef_2 y) (auxDef_7728 y)
    rw [h_step_50430, h_step_14239, aux_sym_8159, h_step_709]
    refine ⟨?_, fun i e => ?_, fun i => ?_⟩
    · rw [h_step_38299, h_step_54690]
      exact h_step_55422
    · rw [htop, hbot, h_step_54690]
      exact hfac i e
    · simp only [h_step_38299, h_step_42782, h_step_28798, htop, hbot]
      exact h_step_20222 i
  · rw [h_step_14239]
    exact h_step_6364 s hs
  · rw [h_step_50430, h_step_14239]
    exact h_step_41585

end AuxNs4401

end aux_sym_5167.aux_sym_3096
