module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiTensorLiouvilleSubsetPart2
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphStruct42Part2
import Proofs.CoreArithmetic.CoreArithmeticNs1520MatrixEq2176Part2
import Proofs.TensorLiouville.TensorLiouvilleNs164TensorLiouville8Part2
import Proofs.CoreArithmetic.CoreArithmeticNs692CoreArithmeticNs36Part2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs692

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (I : Finset matrixDef_658) (E : Finset ℝ)
  (j : ℕ) (L : ℝ)

def coreArithmeticDef_192 : CoreArithmeticNs3752 where
  V := CombinatoricsGraphStruct42 E
  X _ := AbsStruct24 ρ κ I j
  T := absDef_114 s I E j
  y := absDef_260 E j L
  wt := absDef_148 s I E j
  polynomial_rings_lt_lem_158 := -(L * MatrixLinearNs596 I j)

def coreArithmeticDef_2124 (E : κ → Finset ℝ) : CoreArithmeticNs3752 :=
  poly_exists_lem_16 L (fun _ : ρ => TensorLiouvilleTellNs.polynomialRingsDef_20 (CMFieldProperties I j)) (fun i => (tensorLiouvilleDef_180 I j (s.x i) (E i)).up (s.β i))
    (s.v.map (↑))

private theorem core_arithmetic_eq_lem_14442 : CoreArithmeticNs36 (coreArithmeticDef_192 s I E j L) (fun p : ρ × κ × CMFieldProperties I j =>
    absDef_214 s I E j p.1 p.2.1 p.2.2) fun p => (s.v p.1 p.2.1 : ℚ) := by
  intro z
  simp only [coreArithmeticDef_192, absDef_114, Fintype.sum_prod_type, core_arithmetic_lt_lem_154]

private theorem core_arithmetic_eq_lem_13230 (r i ω) : (coreArithmeticDef_192 s I E j L).witt_subspace_eq_lem_40 (absDef_214 s I E j r i ω) =
    s.β i - integralDef_22 (s.x i) I j - L * MatrixLinearNs596 I j := by
  refine congrArg (· + -(L * MatrixLinearNs596 I j)) (Fintype.sum_eq_single (Sum.inl false : CombinatoricsGraphStruct42 E) ?_)
  rintro ((_ | _) | _) core_arithmetic_eq_lem_15176 <;> first | exact absurd rfl core_arithmetic_eq_lem_15176 | rfl

private def IsCoreArithmeticEqPred1200 (p : ρ × κ × CMFieldProperties I j) : ∀ v, (coreArithmeticDef_2124 s I j L fun _ => E).X v :=
  Sum.rec (TensorLiouvilleTellNs.IsCoreArithmeticEqPred10 (fun _ : ρ => TensorLiouvilleTellNs.polynomialRingsDef_20 (CMFieldProperties I j)) p.1 fun _ => p.2.2)
    (TensorLiouvilleTellNs.IsCoreArithmeticEqPred10 (fun i => (tensorLiouvilleDef_180 I j (s.x i) E).up (s.β i)) p.2.1
      (Option.rec p.2.2 fun e => p.2.2.convexMeasureDef_462 (s.x p.2.1 e)))

variable {s I E j L} in
private theorem core_arithmetic_eq_lem_19026 (r i ω) :
    IsCoreArithmeticEqPred1200 s I E j L (r, i, ω) (.inl (some ⟨r, ()⟩)) = some ω := by
  exact TensorLiouvilleTellNs.core_arithmetic_eq_lem_18616 (a := fun _ : ρ => TensorLiouvilleTellNs.polynomialRingsDef_20 (CMFieldProperties I j)) (fun _ => ω) ()

variable {s I E j L} in
private theorem core_arithmetic_eq_lem_4114 (r i ω) :
    IsCoreArithmeticEqPred1200 s I E j L (r, i, ω) (.inr (some ⟨i, none⟩)) = some ω := by
  exact TensorLiouvilleTellNs.core_arithmetic_eq_lem_18616 (a := fun i => (tensorLiouvilleDef_180 I j (s.x i) E).up (s.β i)) _ none

variable {s I E j L} in
private theorem core_arithmetic_eq_lem_2124 (r i ω) (e : E) :
    IsCoreArithmeticEqPred1200 s I E j L (r, i, ω) (.inr (some ⟨i, some e⟩)) = some (ω.convexMeasureDef_462 (s.x i e)) := by
  exact TensorLiouvilleTellNs.core_arithmetic_eq_lem_18616 (a := fun i => (tensorLiouvilleDef_180 I j (s.x i) E).up (s.β i)) _ (some e)

variable {s I E j L} in
private theorem core_arithmetic_eq_lem_3230 (r ω) {i c} (h : c ≠ i) (l) :
    IsCoreArithmeticEqPred1200 s I E j L (r, i, ω) (.inr (some ⟨c, l⟩)) = none := by
  exact TensorLiouvilleTellNs.core_arithmetic_eq_lem_22044 (a := fun i => (tensorLiouvilleDef_180 I j (s.x i) E).up (s.β i)) _ h l

private theorem core_arithmetic_eq_lem_18800 {A : Type} {e : TensorLiouvilleTellNs A} {ψ} (h : TensorLiouvilleNs164.CoreArithmeticNs3032 e ψ) (ω x) :
    e.T ω x = polynomial_rings_prop_of_mvpoly_poly_lem_412 (x = ψ ω) := by
  by_cases hx : x = ψ ω
  · subst hx
    rw [h.one, core_arithmetic_eq_zero_lem_854 rfl]
  · rw [h.zero ω x hx, core_arithmetic_iff_lem_722 hx]

private theorem core_arithmetic_eq_lem_6482 :
    CoreArithmeticNs36 (coreArithmeticDef_2124 s I j L fun _ => E) (IsCoreArithmeticEqPred1200 s I E j L) fun p => (s.v p.1 p.2.1 : ℚ) := by
  exact core_arithmetic_eq_of_matrix_lem_620 (A := CMFieldProperties I j) L (fun _ => core_arithmetic_eq_lem_18800 (TensorLiouvilleNs164.CoreArithmeticNs3032.polynomialRingsDef_20 _))
    (fun i => core_arithmetic_eq_lem_18800 ((TensorLiouvilleNs164.tensor_liouville_eq_lem_450 I j (s.x i) E).up (s.β i))) _

private theorem core_arithmetic_eq_lem_16678 (p) : (coreArithmeticDef_2124 s I j L fun _ => E).witt_subspace_eq_lem_40 (IsCoreArithmeticEqPred1200 s I E j L p) =
    s.β p.2.1 - integralDef_22 (s.x p.2.1) I j - L * MatrixLinearNs596 I j := by
  refine (log_card_eq_of_matrix_lem_2 ..).trans ?_
  change _ - L * MatrixLinearNs596 I j = _
  congr 1
  refine (congrArg₂ (· + ·) (TensorLiouvilleTellNs.sum_eq_lem_628 _) (TensorLiouvilleTellNs.sum_eq_lem_628 _)).trans ?_
  simp [TensorLiouvilleTellNs.witt_subspace_eq_lem_40, TensorLiouvilleTellNs.polynomialRingsDef_20, TensorLiouvilleTellNs.up, tensorLiouvilleDef_180, sub_eq_neg_add]

private theorem abs_eq_lem_602 : (coreArithmeticDef_2124 s I j L fun _ => E).TensorLiouvilleNs146 (coreArithmeticDef_192 s I E j L) := by
  refine (core_arithmetic_eq_lem_6482 s I E j L).IsAbsExistsPred156 (core_arithmetic_eq_lem_14442 s I E j L) ?_ fun p =>
    ((core_arithmetic_eq_lem_16678 ..).trans (core_arithmetic_eq_lem_13230 ..).symm).le
  rintro (l | l) ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (h (.inl true) (by cases l <;> exact (zero_add _).symm))
    cases Sum.inr.inj h1
    cases CMFieldProperties.inj_le_lem_50 h2
    rfl
  have hsrc (hl : (coreArithmeticDef_2124 s I j L fun _ => E).y (.inr l) = 0) :
      IsCoreArithmeticEqPred1200 s I E j L (r, i, ω) (.inr l) = IsCoreArithmeticEqPred1200 s I E j L (r', i', ω') (.inr l) := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (h (.inl false) hl.symm)
    cases Sum.inl.inj h1
    cases CMFieldProperties.inj_le_lem_50 h2
    rfl
  rcases l with _ | ⟨c, _ | e⟩
  · exact hsrc rfl
  · exact hsrc rfl
  obtain ⟨h1, h2⟩ := Prod.mk.inj (h (.inr e) rfl)
  cases Sum.inl.inj h1
  by_cases hc : c = i
  · subst hc
    rw [core_arithmetic_eq_lem_2124, core_arithmetic_eq_lem_2124, h2]
  · exact (core_arithmetic_eq_lem_3230 r ω hc _).trans (core_arithmetic_eq_lem_3230 r' ω' hc _).symm

private theorem core_arithmetic_eq_lem_11480 : (coreArithmeticDef_192 s I E j L).TensorLiouvilleNs146 ((coreArithmeticDef_2124 s I j L fun _ => E).IsTensorLiouvillePropPred4 (M := κ)
    (.inr none) id fun e : E => !₂[e * absDef_16 j, 0]) := by
  refine (core_arithmetic_eq_lem_14442 s I E j L).IsAbsExistsPred156 ((core_arithmetic_eq_lem_6482 s I E j L).IsTensorLiouvillePropPred4 _ _ _) ?_ fun p =>
    ((core_arithmetic_eq_lem_13230 ..).trans ((CoreArithmeticNs3752.sum_eq_lem_1594 ..).trans (core_arithmetic_eq_lem_16678 ..)).symm).le
  rintro ((_ | _) | e) ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  · cases (h (.inl (.inr none)) rfl : i = i')
    cases Option.some.inj <| (core_arithmetic_eq_lem_4114 r i ω).symm.trans <|
      (h (.inl (.inr (some ⟨i, none⟩))) rfl).trans (core_arithmetic_eq_lem_4114 r' i ω')
    rfl
  · cases (h (.inl (.inl none)) (zero_add _) : r = r')
    cases Option.some.inj <| (core_arithmetic_eq_lem_19026 r i ω).symm.trans <|
      (h (.inl (.inl (some ⟨r, ()⟩))) (zero_add _)).trans (core_arithmetic_eq_lem_19026 r i' ω')
    rfl
  · cases (h (.inr e) rfl : i = i')
    exact Prod.ext rfl <| Option.some.inj <| (core_arithmetic_eq_lem_2124 r i ω e).symm.trans <|
      (h (.inl (.inr (some ⟨i, some e⟩))) rfl).trans (core_arithmetic_eq_lem_2124 r' i ω' e)

variable {s E L} (F : Flat) (hL : 0 < L)
include hL

theorem core_arithmetic_le_lem_4380 (hE : ∀ i, CombinatoricsGraphNs1042 (s.x i) E) :
    (coreArithmeticDef_2124 s I j L fun i => matrix_linear_exists_lem_284 (s.x i)).ex F L ≤ (coreArithmeticDef_192 s I E j L).ex F L := by
  have hp : (coreArithmeticDef_2124 s I j L fun i => matrix_linear_exists_lem_284 (s.x i)).TensorLiouvilleNs146 (coreArithmeticDef_2124 s I j L fun _ => E) :=
    tensor_liouville_prop_of_matrix_lem_8 (fun _ => TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _) (fun i => (abs_lt_lem_318 (tensor_liouville_lt_lem_16 (hE i))).up le_rfl) _
  exact (hp.trans (abs_eq_lem_602 s I E j L)).combinatorics_graph_le_lem_722 F hL

theorem log_exp_card_le_lem_14 (hx : ∀ i, (s.x i).CombinatoricsGraphNs34) (hE : ∀ e ∈ E, 0 < e) {R : ℝ} (h0 : 0 ≤ R)
    (hR : ∀ e ∈ E, e * absDef_16 j ≤ R) :
    (coreArithmeticDef_192 s I E j L).ex F L ≤ (coreArithmeticDef_2124 s I j L fun i => matrix_linear_exists_lem_284 (s.x i)).ex F L *
      Real.exp (R * (7 * (Real.log (Fintype.card κ) + Real.log (Fintype.card ρ)) +
        Real.pi * Real.log (Fintype.card κ)) / L) := by
  choose e h_step_hyp_54020 h_step_hyp_36884 using fun i => tensor_liouville_exists_lem_54 (I := I) (hx i) (tensor_liouville_subset_lem (hx i)) hE hR
  have h₁ := CoreArithmeticNs3752.log_exp_card_le_lem_12 F (M := κ) (coreArithmeticDef_2124 s I j L fun _ => E) (.inr none) id
    (fun e : E => !₂[e * absDef_16 j, 0]) h0 (fun e => (dist_zero_right _).trans_le <| by
      rw [TensorLiouvilleNs164.euclid_sqrt_norm_le_lem_2, abs_of_pos (mul_pos (hE e e.2) (TensorLiouvilleNs164.sqrt_lt_lem_10 j))]
      exact hR e e.2) hL
  have h₂ := log_exp_le_of_matrix_lem_4 F (s := L) hL h0
    (fun _ : ρ => (TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 (TensorLiouvilleTellNs.polynomialRingsDef_20 (CMFieldProperties I j))).tensor_liouville_eq_lem_690 R)
    (fun i => (h_step_hyp_54020 i).up (s.β i)) (s.v.map (↑))
  have h₃ := tensor_liouville_le_of_matrix_lem_2 F (s := L) hL
    (fun _ : ρ => (TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 (TensorLiouvilleTellNs.polynomialRingsDef_20 (CMFieldProperties I j))).tensor_liouville_eq_lem_402)
    (fun i => (h_step_hyp_36884 i).up (s.β i)) (s.v.map (↑))
  calc _ ≤ _ := (core_arithmetic_eq_lem_11480 s I E j L).combinatorics_graph_le_lem_722 F hL
    _ ≤ _ := h₁
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (h₂.trans (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

theorem core_arithmetic_eq_lem_6404 (hF : F.WittSubspaceNs908) (hx : ∀ i, (s.x i).CombinatoricsGraphNs34) :
    (coreArithmeticDef_2124 s I j L fun i => matrix_linear_exists_lem_284 (s.x i)).ex F L =
      (poly_exists_lem_16 1 (fun _ : ρ => (tensorLiouvilleDef_174 I j ConvexMeasureNs406.mvpoly_poly_eq_lem_20).up (-0))
        (fun i => (tensorLiouvilleDef_174 I j (IsCombinatoricsGraphLePred62 (s.x i) (1 / L))).up (1 / L * s.β i)) (s.v.map (↑))).ex F 1 := by
  have ht : 0 < 1 / L := one_div_pos.2 hL
  have hu (e : TensorLiouvilleTellNs (CMFieldProperties I j)) : e.up (-0) = e := by simp [TensorLiouvilleTellNs.up]
  rw [hu, coreArithmeticDef_2124, ← tensor_liouville_eq_of_matrix_lem_44 F hF ht, one_div_mul_cancel hL.ne']
  simp only [CoreArithmeticNs1520.core_arithmetic_eq_lem_13962]
  refine CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_432 F 1 (tensor_liouville_prop_of_matrix_lem_8 (fun _ => ?_) (fun i => ?_) _)
    (tensor_liouville_prop_of_matrix_lem_8 (fun _ => ?_) (fun i => ?_) _)
  · exact (TensorLiouvilleTellNs.tensor_liouville_eq_lem_936 _).1.trans abs_eq_lem_546.2
  · exact (abs_eq_lem_1264 (hx i) ht.le).2.up le_rfl
  · exact abs_eq_lem_546.1.trans (TensorLiouvilleTellNs.tensor_liouville_eq_lem_936 _).2
  · exact (abs_eq_lem_1264 (hx i) ht.le).1.up le_rfl

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs692
