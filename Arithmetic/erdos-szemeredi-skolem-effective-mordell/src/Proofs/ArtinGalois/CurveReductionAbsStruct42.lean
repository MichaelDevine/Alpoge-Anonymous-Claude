module
public import Proofs.ArtinGalois.CurveReductionSumEq504
public import Proofs.ArtinGalois.CurveReductionHelpersConvexMeasureCone

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

universe u

variable {Ω : Type u} {B : Type} [CommRing B] {k K : Ω → Type} [∀ o, Field (k o)] [∀ o, IsAlgClosed (k o)]
  [∀ o, Field (K o)] [∀ o, Algebra (k o) (K o)] [∀ o, CoreArithmeticNs2252 (k o) (K o)] {σ : WittSubspaceNs8}
  [∀ o, CharZero (k o)] {ev : ∀ o, B →+* k o} {ξ υ : ∀ o, K o} {G : σ.Γ → B[X][Y]} {N : σ.CoreArithmeticStepNs2 → B[X][Y]}

namespace CoreArithmeticNs2576

abbrev AbsStruct42 (β : CoreArithmeticNs2576 σ) : Type :=
  Fin 2 ⊕ Unit ⊕ Fin β.r ⊕ Fin 3 × Fin β.r × Fin (σ.coreArithmeticDef_362 * β.d)

def IsAbsPropPred48 (β : CoreArithmeticNs2576 σ) : β.AbsStruct42 → σ.CoreArithmeticStepNs2
  | .inl j => σ.inf j
  | .inr (.inl _) => β.eta
  | .inr (.inr (.inl i)) => β.val_fld_4172 i
  | .inr (.inr (.inr (j, i, e))) => ![β.top i e, β.bot i e, β.val_fld_888 i e] j

structure CoreArithmeticNs822 (β : CoreArithmeticNs2576 σ) : Prop where
  injective : Function.Injective β.IsAbsPropPred48
  ne : ∀ c j l, β.IsAbsPropPred48 l ≠ σ.s c j

theorem abelian_heights_exists_lem_34 (β : CoreArithmeticNs2576 σ) (hβ : β.ConvexMeasureConeNs24) (h_step_hyp_15418 : β.CoreArithmeticNs822) (h : σ.ArtinGaloisNs3148 ev ξ υ G N)
    (hB : MatrixLinearHelpersNs ev) (hN : ∀ s, ArtinGaloisNs2758 (σ.wt s * σ.coreArithmeticDef_362 ^ 2) (N s)) {π : B[X]} (hπ : π.coeff β.d = 1)
    (hd : π.natDegree ≤ β.d) {a : Fin β.r → B} (ha : IsInjNePred ev ξ π a) :
    ∃ (x : σ.AbsVariant6 → B) (y : β.CoeffAbsVariant → B), WittSubspaceNs8.Core x ∧ MatrixLinearNs118 y x ∧ WittSubspaceNs8.mvpolyPolyDef_636 x = G ∧
      (∀ s, s ∉ Set.range β.IsAbsPropPred48 → WittSubspaceNs8.coreArithmeticDef_2572 x s = N s) ∧ coeffSumDef_10 y = π ∧ coreArithmeticDef_1636 y = a ∧
      σ.ArtinGaloisNs3148 ev ξ υ (WittSubspaceNs8.mvpolyPolyDef_636 x) (WittSubspaceNs8.coreArithmeticDef_2572 x) := by
  classical
  obtain ⟨u, hu, h_step_hyp_11008⟩ := h.convex_measure_exists_lem_48 hB
  obtain ⟨η, T, D, E, A, hη, hT, hD, hE, hA, h_le_hyp_15252, hfac, h_step_hyp_22856⟩ := β.artin_galois_exists_of_coeff_nat_deg_lem hβ h hB hπ hd ha
  let val : β.AbsStruct42 → B[X][Y] := fun
    | .inl j => u j
    | .inr (.inl _) => η
    | .inr (.inr (.inl i)) => A i
    | .inr (.inr (.inr (j, i, e))) => ![T i e, D i e, E i e] j
  have zmodDef_48 : ∀ l, σ.IsArtinGaloisMemPred4 ev ξ υ G (σ.wt (β.IsAbsPropPred48 l)) (val l) := by
    rintro (j | _ | i | ⟨j, i, e⟩)
    · rw [IsAbsPropPred48, σ.prop_fld_1358 j]
      exact hu j
    · exact hη
    · exact hA i
    · fin_cases j
      exacts [hT i e, hD i e, hE i e]
  set N' := Function.extend β.IsAbsPropPred48 val N with hN'
  have h_step_hyp_55980 : ∀ l, N' (β.IsAbsPropPred48 l) = val l := fun l => h_step_hyp_15418.injective.extend_apply _ _ l
  have h_step_hyp_7250 : ∀ s, s ∉ Set.range β.IsAbsPropPred48 → N' s = N s := fun s hs => Function.extend_apply' _ _ _ hs
  have h_supp_mem_hyp_60 : ∀ c j, N' (σ.s c j) = N (σ.s c j) := fun c j =>
    h_step_hyp_7250 _ fun ⟨l, hl⟩ => h_step_hyp_15418.ne c j l hl
  have h_step_hyp_47064 : σ.ArtinGaloisNs3148 ev ξ υ G N' := by
    intro o
    refine (h o).congr (fun c j => by rw [h_supp_mem_hyp_60]) fun s => ?_
    by_cases hs : s ∈ Set.range β.IsAbsPropPred48
    · obtain ⟨l, rfl⟩ := hs
      simp only [WittSubspaceNs8.artinGaloisDef_68, h_step_hyp_55980]
      exact (zmodDef_48 l).2 o
    · simp only [WittSubspaceNs8.artinGaloisDef_68, h_step_hyp_7250 s hs]
      exact (h o).mem s
  have IsPolyCoeffNatDegLePred6 : ∀ s, ArtinGaloisNs2758 (σ.wt s * σ.coreArithmeticDef_362 ^ 2) (N' s) := by
    intro s
    by_cases hs : s ∈ Set.range β.IsAbsPropPred48
    · obtain ⟨l, rfl⟩ := hs
      rw [h_step_hyp_55980]
      exact (zmodDef_48 l).1
    · rw [h_step_hyp_7250 s hs]
      exact hN s
  have h_step_hyp_33262 : ∀ j, N' (σ.inf j) = u j := fun j => h_step_hyp_55980 (.inl j)
  have hinf : σ.IsDerivAbsDvdPred G N' := by
    simp only [WittSubspaceNs8.IsDerivAbsDvdPred, h_supp_mem_hyp_60, h_step_hyp_33262]
    exact h_step_hyp_11008
  obtain ⟨x, hx, h_step_hyp_56972, h_step_hyp_16150⟩ := h_step_hyp_47064.convex_measure_eq_lem_3720 hB IsPolyCoeffNatDegLePred6 hinf
  have hinv : ∀ i j, i ≠ j → ∃ b', (a i - a j) * b' = 1 := fun i j hij =>
    hB.combinatorics_graph_exists_lem fun o => by
      rw [map_sub]
      exact sub_ne_zero.2 fun e => hij ((ha o).1 e)
  choose! inv hinv using hinv
  let y : β.CoeffAbsVariant → B := fun
    | .coeff j => π.coeff j
    | .value i => a i
    | .inverse i j => inv i j
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : coeffSumDef_10 y = π := by
    change X ^ β.d + ∑ j : Fin β.d, monomial j.val (π.coeff j) = π
    conv_rhs => rw [π.as_sum_range' (β.d + 1) (Nat.lt_succ_of_le hd)]
    rw [Finset.sum_range_succ, hπ, ← X_pow_eq_monomial, add_comm,
      Fin.sum_univ_eq_sum_range (fun j => monomial j (π.coeff j))]
  have h_step_hyp_864 : coreArithmeticDef_1636 y = a := rfl
  have h_step_hyp_61800 : N' β.eta = η := h_step_hyp_55980 (.inr (.inl ()))
  have htop : ∀ i e, N' (β.top i e) = T i e := fun i e => h_step_hyp_55980 (.inr (.inr (.inr (0, i, e))))
  have hbot : ∀ i e, N' (β.bot i e) = D i e := fun i e => h_step_hyp_55980 (.inr (.inr (.inr (1, i, e))))
  have h_step_hyp_32674 : ∀ i e, N' (β.val_fld_888 i e) = E i e := fun i e => h_step_hyp_55980 (.inr (.inr (.inr (2, i, e))))
  have h_step_hyp_48360 : ∀ i, N' (β.val_fld_4172 i) = A i := fun i => h_step_hyp_55980 (.inr (.inr (.inl i)))
  refine ⟨x, y, hx, ⟨?_, fun i j hij => hinv i j hij⟩, h_step_hyp_56972, fun s hs => ?_, matrix_linear_eq_of_mvpoly_poly_lem_444, h_step_hyp_864, ?_⟩
  · change β.ArtinGaloisHelpersNs (WittSubspaceNs8.mvpolyPolyDef_636 x σ.polynomial_rings_eq_lem_6236) (WittSubspaceNs8.coreArithmeticDef_2572 x) (coeffSumDef_10 y) (coreArithmeticDef_1636 y)
    rw [h_step_hyp_56972, h_step_hyp_16150, matrix_linear_eq_of_mvpoly_poly_lem_444, h_step_hyp_864]
    refine ⟨?_, fun i e => ?_, fun i => ?_⟩
    · rw [h_supp_mem_hyp_60, h_step_hyp_61800]
      exact h_le_hyp_15252
    · rw [htop, hbot, h_step_hyp_61800]
      exact hfac i e
    · simp only [h_supp_mem_hyp_60, h_step_hyp_48360, h_step_hyp_32674, htop, hbot]
      exact h_step_hyp_22856 i
  · rw [h_step_hyp_16150]
    exact h_step_hyp_7250 s hs
  · rw [h_step_hyp_56972, h_step_hyp_16150]
    exact h_step_hyp_47064

end CoreArithmeticNs2576

end Arithmetic2.CurveReduction
