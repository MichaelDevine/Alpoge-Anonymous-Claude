module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart22
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart3
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

structure ConvexMeasureNs1682 (R : Type) [CommRing R] extends CoreArithmeticNs3872.{u} R where
  o : toCoreArithmeticNs170.Sub Unit
  L : ∀ (ι : Type) [Fintype ι], Sublattice (toCoreArithmeticNs170.Sub ι)
  matrix_mem_lem_52 : ∀ ι [Fintype ι], o.pow ι ∈ L ι
  fin : ∀ {ι} [Fintype ι], ∀ A ∈ L ι, rel A (o.pow ι) ≠ ∞ ∧ rel (o.pow ι) A ≠ ∞
  core_arithmetic_prop_of_matrix_lem_134 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ, A ⊓ B.tensorLiouvilleDef_10 t ∈ L ι
  matrix_mem_fld : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ, A.map t ⊔ B ∈ L κ
  map_mem' : ∀ {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R) (s : Matrix ι κ R), t * s = 1 →
    (∀ A ∈ L ι, A.map t ∈ L κ) ∧ ∀ A ∈ L ι, A.tensorLiouvilleDef_10 s ∈ L κ
  prop_fld_1266 : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ A ∈ L ι, ∀ B ∈ L κ, A.convex_measure_eq_lem_4092 B ∈ L (ι ⊕ κ)
  closed : ∀ {ι} [Fintype ι] (A : ℕ → toCoreArithmeticNs170.Sub ι) (B), (∀ n, A n ∈ L ι) →
    Tendsto (fun n => rel (A n) B + rel B (A n)) atTop (𝓝 0) → B ∈ L ι
  shift : ℝ → ∀ (ι : Type) [Fintype ι], L ι ≃o L ι
  shift_add : ∀ s t ι [Fintype ι] A, shift (s + t) ι A = shift s ι (shift t ι A)
  prop_fld_192 : ∀ s ι [Fintype ι] (A B : L ι), rel (shift s ι A).1 (shift s ι B).1 = rel A.1 B.1
  prop_fld_1018 : ∀ s ι [Fintype ι], 0 ≤ s → o.pow ι ≤ (shift s ι ⟨_, matrix_mem_lem_52 ι⟩).1 ∧
    rel (shift s ι ⟨_, matrix_mem_lem_52 ι⟩).1 (o.pow ι) = ENNReal.ofReal (s * Fintype.card ι)
  linear_recurrence_eq_lem_956 : ∀ s {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : L ι) (B : L κ),
    (shift s κ ⟨_, matrix_mem_fld t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1.map t ⊔ (shift s κ B).1
  matrix_fld_4 : ∀ s {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : L ι) (B : L κ),
    (shift s ι ⟨_, core_arithmetic_prop_of_matrix_lem_134 t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1 ⊓ (shift s κ B).1.tensorLiouvilleDef_10 t
  matrix_fld : ∀ r {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R) (s : Matrix ι κ R)
    (h : t * s = 1) (A : L ι), (shift r κ ⟨_, (map_mem' t s h).1 A.1 A.2⟩).1 = (shift r ι A).1.map t ∧
      (shift r κ ⟨_, (map_mem' t s h).2 A.1 A.2⟩).1 = (shift r ι A).1.tensorLiouvilleDef_10 s
  prop_fld_314 : ∀ r {ι κ} [Fintype ι] [Fintype κ] (A : L ι) (B : L κ),
    (shift r (ι ⊕ κ) ⟨_, prop_fld_1266 A.1 A.2 B.1 B.2⟩).1 = (shift r ι A).1.convex_measure_eq_lem_4092 (shift r κ B).1

namespace ConvexMeasureNs1682
variable {R : Type} [CommRing R] (N : ConvexMeasureNs1682.{u} R) (ι : Type) [Fintype ι]
def convex_measure_eq_lem_7024 {ι : Type} [Fintype ι] (A : N.toCoreArithmeticNs170.Sub ι) : ℝ :=
  (N.rel A (N.o.pow ι)).toReal - (N.rel (N.o.pow ι) A).toReal
section Basic
variable {N ι} {A B : N.toCoreArithmeticNs170.Sub ι}
private theorem convex_measure_ne_lem_116 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) : N.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(N.fin A hA).1, (N.fin B hB).2⟩) (N.convex_measure_le_lem_2974 A _ B)
private theorem convex_measure_eq_lem_6096 {D : N.toCoreArithmeticNs170.Sub ι} (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (hD : D ∈ N.L ι) (h : D ≤ A)
    (h' : D ≤ B) : (N.rel A B).toReal - (N.rel B A).toReal = (N.rel A D).toReal - (N.rel B D).toReal := by
  have hAB := (N.L ι).inf_mem hA hB
  have e := N.rel_add (le_inf h h') inf_le_left
  have e' := N.rel_add (le_inf h h') inf_le_right
  rw [N.prop_fld_2318] at e
  rw [show N.rel B (A ⊓ B) = N.rel B A by rw [inf_comm, N.prop_fld_2318]] at e'
  rw [e, e', ENNReal.toReal_add (convex_measure_ne_lem_116 hA hB) (convex_measure_ne_lem_116 hAB hD), ENNReal.toReal_add (convex_measure_ne_lem_116 hB hA) (convex_measure_ne_lem_116 hAB hD)]
  ring
private theorem convex_measure_eq_lem_4626 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) :
    N.convex_measure_eq_lem_7024 A - N.convex_measure_eq_lem_7024 B = (N.rel A B).toReal - (N.rel B A).toReal := by
  have ho := N.matrix_mem_lem_52 ι
  have hD := (N.L ι).inf_mem ((N.L ι).inf_mem hA hB) ho
  have abelianHeightsDef_64 : A ⊓ B ⊓ N.o.pow ι ≤ A := inf_le_left.trans inf_le_left
  have h_le_hyp_10052 : A ⊓ B ⊓ N.o.pow ι ≤ B := inf_le_left.trans inf_le_right
  rw [convex_measure_eq_lem_7024, convex_measure_eq_lem_7024, convex_measure_eq_lem_6096 hA ho hD abelianHeightsDef_64 inf_le_right, convex_measure_eq_lem_6096 hB ho hD h_le_hyp_10052 inf_le_right, convex_measure_eq_lem_6096 hA hB hD abelianHeightsDef_64 h_le_hyp_10052]
  ring
private theorem convex_measure_eq_lem_2846 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.convex_measure_eq_lem_7024 A - N.convex_measure_eq_lem_7024 B = (N.rel A B).toReal := by
  rw [convex_measure_eq_lem_4626 hA hB, N.convex_measure_eq_zero_lem_766 h, ENNReal.toReal_zero, sub_zero]
private theorem convex_measure_eq_lem_4024 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.rel A B = ENNReal.ofReal (N.convex_measure_eq_lem_7024 A - N.convex_measure_eq_lem_7024 B) := by
  rw [convex_measure_eq_lem_2846 hA hB h, ENNReal.ofReal_toReal (convex_measure_ne_lem_116 hA hB)]
private theorem convex_measure_eq_lem_4136 (A : N.L ι) : N.shift 0 ι A = A :=
  (N.shift 0 ι).injective (by rw [← N.shift_add, add_zero])
private theorem convex_measure_eq_lem_1206 (s : ℝ) (A : N.L ι) :
    N.convex_measure_eq_lem_7024 (N.shift s ι A).1 = N.convex_measure_eq_lem_7024 A.1 + N.convex_measure_eq_lem_7024 (N.shift s ι ⟨_, N.matrix_mem_lem_52 ι⟩).1 := by
  have h := convex_measure_eq_lem_4626 (N.shift s ι A).2 (N.shift s ι ⟨_, N.matrix_mem_lem_52 ι⟩).2
  rw [N.prop_fld_192, N.prop_fld_192] at h
  rw [convex_measure_eq_lem_7024.eq_1 N A.1, ← h, sub_add_cancel]
private theorem card_eq_lem_476 {s : ℝ} (hs : 0 ≤ s) (A : N.L ι) :
    N.convex_measure_eq_lem_7024 (N.shift s ι A).1 = N.convex_measure_eq_lem_7024 A.1 + s * Fintype.card ι := by
  obtain ⟨h, h'⟩ := N.prop_fld_1018 s ι hs
  rw [convex_measure_eq_lem_1206, convex_measure_eq_lem_7024.eq_1 N (N.shift s ι _).1, h', N.convex_measure_eq_zero_lem_766 h, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_zero, sub_zero]
end Basic
variable {N ι} in
theorem convex_measure_eq_lem_3024 (A B : N.L ι) : N.convex_measure_eq_lem_7024 (A ⊔ B).1 + N.convex_measure_eq_lem_7024 (A ⊓ B).1 = N.convex_measure_eq_lem_7024 A.1 + N.convex_measure_eq_lem_7024 B.1 := by
  have h := convex_measure_eq_lem_2846 (A ⊔ B).2 B.2 le_sup_right
  have h' := convex_measure_eq_lem_2846 A.2 (A ⊓ B).2 inf_le_left
  rw [Sublattice.coe_sup, N.toCoreArithmeticNs3730.matrix_linear_eq_lem_12718] at h
  rw [Sublattice.coe_inf, N.prop_fld_2318] at h'
  rw [Sublattice.coe_sup, Sublattice.coe_inf]
  linarith
theorem convex_measure_eq_lem_3082 : StrictMono fun A : N.L ι => N.convex_measure_eq_lem_7024 A.1 := fun A B h => by
  have := ENNReal.toReal_pos (fun e => h.not_ge (N.strict e)) (convex_measure_ne_lem_116 B.2 A.2)
  rwa [← convex_measure_eq_lem_2846 B.2 A.2 h.le, sub_pos] at this
theorem tendsto_le_of_mono_lem (a : ℕ → N.L ι) (h : Monotone a) (hb : BddAbove (Set.range fun n => N.convex_measure_eq_lem_7024 (a n).1)) :
    ∃ b : N.L ι, (∀ n, a n ≤ b) ∧ Tendsto (fun n => N.convex_measure_eq_lem_7024 (a n).1) atTop (𝓝 (N.convex_measure_eq_lem_7024 b.1)) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨B, h₀, hB⟩ := N.complete.up (fun n => (a n).1) h <|
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C - N.convex_measure_eq_lem_7024 (a 0).1)) <| iSup_le fun n => by
      rw [convex_measure_eq_lem_4024 (a n).2 (a 0).2 (h n.zero_le)]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (hC ⟨n, rfl⟩) _)
  have mem : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa only [h₀, zero_add] using hB)
  refine ⟨⟨B, mem⟩, fun n => N.strict (h₀ n), ?_⟩
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB).const_sub (N.convex_measure_eq_lem_7024 B)
  rw [ENNReal.toReal_zero, sub_zero] at lim
  refine lim.congr fun n => ?_
  rw [Function.comp_apply, ← convex_measure_eq_lem_2846 mem (a n).2 (N.strict (h₀ n)), sub_sub_cancel]
theorem tendsto_le_lem_2 (a : ℕ → N.L ι) (h : Antitone a) (hb : BddBelow (Set.range fun n => N.convex_measure_eq_lem_7024 (a n).1)) :
    ∃ b : N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.convex_measure_eq_lem_7024 (a n).1) atTop (𝓝 (N.convex_measure_eq_lem_7024 b.1)) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨B, h₀, hB⟩ := N.complete.down (fun n => (a n).1) h <|
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := N.convex_measure_eq_lem_7024 (a 0).1 - C)) <| iSup_le fun n => by
      rw [convex_measure_eq_lem_4024 (a 0).2 (a n).2 (h n.zero_le)]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hC ⟨n, rfl⟩) _)
  have mem : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa only [h₀, add_zero] using hB)
  refine ⟨⟨B, mem⟩, fun n => N.strict (h₀ n), ?_⟩
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB).const_add (N.convex_measure_eq_lem_7024 B)
  rw [ENNReal.toReal_zero, add_zero] at lim
  refine lim.congr fun n => ?_
  rw [Function.comp_apply, ← convex_measure_eq_lem_2846 (a n).2 mem (N.strict (h₀ n)), add_sub_cancel]
theorem card_abs_eq_lem_18 (s : ℝ) (A : N.L ι) : N.convex_measure_eq_lem_7024 (N.shift s ι A).1 = N.convex_measure_eq_lem_7024 A.1 + s * Fintype.card ι := by
  rcases le_total 0 s with hs | hs
  · exact card_eq_lem_476 hs A
  · have h := card_eq_lem_476 (neg_nonneg.2 hs) (N.shift s ι A)
    rw [← N.shift_add, neg_add_cancel, convex_measure_eq_lem_4136] at h
    linarith
theorem convex_measure_eq_zero_lem_570 : N.convex_measure_eq_lem_7024 (N.o.pow ι) = 0 := sub_self _
instance : ConvexMeasureNs1242 (N.L ι) where
  val A := N.convex_measure_eq_lem_7024 A.1
  matrix_linear_exists_of_matrix_lem_30 := convex_measure_eq_lem_3024
  strict := N.convex_measure_eq_lem_3082 ι
  up := N.tendsto_le_of_mono_lem ι
  down := N.tendsto_le_lem_2 ι
  rank := Fintype.card ι
  shift s := N.shift s ι
  shift_add s t := N.shift_add s t ι
  polynomial_rings_lt_lem_128 := N.card_abs_eq_lem_18 ι
  base := ⟨_, N.matrix_mem_lem_52 ι⟩
  log_card_sum_le_lem_70 := N.convex_measure_eq_zero_lem_570 ι
  prop_fld_2278 s hs := (N.prop_fld_1018 s ι hs).1
abbrev X := Chain2 (N.L Unit)
section Laws
variable {N ι} {κ : Type} [Fintype κ]
theorem core_arithmetic_ne_of_matrix_lem (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ := convex_measure_ne_lem_116 A.2 B.2
theorem convex_measure_eq_lem_6992 (A B : N.L ι) : N.rel A.1 B.1 = ENNReal.ofReal (ConvexMeasureNs2062.rel A B) := by
  rw [← N.prop_fld_2318]
  exact convex_measure_eq_lem_4024 A.2 (A ⊓ B).2 inf_le_left
theorem matrix_eq_zero_lem_186 (A B : N.L ι) : N.convex_measure_eq_lem_7024 A.1 - N.convex_measure_eq_lem_7024 B.1 = (N.rel A.1 B.1).toReal - (N.rel B.1 A.1).toReal :=
  convex_measure_eq_lem_4626 A.2 B.2
private theorem convex_measure_eq_of_matrix_lem_74 {μ : Type} [Fintype μ] [DecidableEq ι] {j : Matrix ι μ R} {p : Matrix κ ι R}
    {r : Matrix μ ι R} {s : Matrix ι κ R} (h₃ : j * r + s * p = 1) (h₄ : p * j = 0) (X : N.toCoreArithmeticNs170.Sub ι) :
    (X.tensorLiouvilleDef_10 j).map j = X ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 p ⊥ := by
  refine CoreArithmeticNs170.Sub.ext fun x => ⟨?_, fun ⟨hx, hp⟩ => ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.2 (CoreArithmeticNs170.Sub.submodule_iff_lem_2.2 (by rw [core_arithmetic_eq_lem_6568, h₄, matrix_eq_zero_lem_84]))⟩
  · have e : arithmeticAction N.W j (arithmeticAction N.W r x) = x := by
      have := core_arithmetic_eq_lem_248 (R := R) x
      rwa [← h₃, matrix_eq_zero_lem_80, core_arithmetic_eq_lem_24950, core_arithmetic_eq_lem_24950, CoreArithmeticNs170.Sub.submodule_iff_lem_2.1 (CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.1 hp), map_zero, add_zero] at this
    exact ⟨arithmeticAction N.W r x, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.2 (e.symm ▸ hx), e⟩
theorem convex_measure_eq_of_matrix_lem_136 {μ : Type} [Fintype μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] (j : Matrix ι μ R)
    (p : Matrix κ ι R) (r : Matrix μ ι R) (s : Matrix ι κ R) (h₁ : r * j = 1) (h₂ : p * s = 1)
    (h₃ : j * r + s * p = 1) (h₄ : p * j = 0) {A : N.toCoreArithmeticNs170.Sub ι} (hA : A ∈ N.L ι) :
    N.convex_measure_eq_lem_7024 A = N.convex_measure_eq_lem_7024 (A.tensorLiouvilleDef_10 j) + N.convex_measure_eq_lem_7024 (A.map p) := by
  have hj := (N.map_mem' r j h₁).2
  have hp := (N.map_mem' p s h₂).1
  have h_le_hyp_6048 : ∀ X ∈ N.L ι, ∀ D ∈ N.L ι, D ≤ X → N.convex_measure_eq_lem_7024 X - N.convex_measure_eq_lem_7024 D =
      N.convex_measure_eq_lem_7024 (X.map p) - N.convex_measure_eq_lem_7024 (D.map p) + (N.convex_measure_eq_lem_7024 (X.tensorLiouvilleDef_10 j) - N.convex_measure_eq_lem_7024 (D.tensorLiouvilleDef_10 j)) := fun X hX D hD h => by
    rw [convex_measure_eq_lem_2846 hX hD h, convex_measure_eq_lem_2846 (hp X hX) (hp D hD) (CoreArithmeticNs170.Sub.matrix_le_lem_6 p h),
      convex_measure_eq_lem_2846 (hj X hX) (hj D hD) (CoreArithmeticNs170.Sub.matrix_le_lem_8 j h),
      ← ENNReal.toReal_add (convex_measure_ne_lem_116 (hp X hX) (hp D hD)) (convex_measure_ne_lem_116 (hj X hX) (hj D hD)),
      ← N.toCoreArithmeticNs3730.matrix_linear_eq_of_matrix_lem_10 j, convex_measure_eq_of_matrix_lem_74 h₃ h₄, ← N.toCoreArithmeticNs3730.core_arithmetic_eq_of_matrix_lem_782 p h]
  have hD := (N.L ι).inf_mem hA (N.matrix_mem_lem_52 ι)
  have e := h_le_hyp_6048 A hA _ hD inf_le_left
  have e' := h_le_hyp_6048 _ (N.matrix_mem_lem_52 ι) _ hD inf_le_right
  rw [CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_14 h₂, CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_464 h₁, convex_measure_eq_zero_lem_570, convex_measure_eq_zero_lem_570, convex_measure_eq_zero_lem_570] at e'
  linarith
omit [Fintype ι] in
private theorem convex_measure_mem_lem_58 [DecidableEq ι] (e : κ ≃ ι) : IsCoreArithmeticExistsPred526 R e.symm * IsCoreArithmeticExistsPred526 R e = 1 := by
  rw [matrix_eq_lem_2946, e.self_comp_symm, matrix_eq_lem_1206]
private theorem convex_measure_mem_lem_482 (e : κ ≃ ι) {X : N.toCoreArithmeticNs170.Sub κ} (hX : X ∈ N.L κ) : X.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e) ∈ N.L ι := by
  classical
  exact (N.map_mem' _ _ (convex_measure_mem_lem_58 e)).2 X hX
private theorem convex_measure_eq_lem_7246 (s : ℝ) (e : κ ≃ ι) (X : N.L κ) :
    (N.shift s ι ⟨_, convex_measure_mem_lem_482 e X.2⟩).1 = (N.shift s κ X).1.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e) := by
  classical
  exact (N.matrix_fld s _ _ (convex_measure_mem_lem_58 e) X).2
private def convexMeasureDef_812 (ι J : Type) : (ι × J) ⊕ ι ≃ ι × Option J where
  toFun := Sum.elim (fun p => (p.1, some p.2)) fun i => (i, none)
  invFun p := p.2.elim (.inr p.1) fun j => .inl (p.1, j)
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro ⟨_, _ | _⟩ <;> rfl
theorem convex_measure_mem_lem_408 {J : Type} [Fintype J] {A : J → N.toCoreArithmeticNs170.Sub ι} (h : ∀ j, A j ∈ N.L ι) :
    CoreArithmeticNs170.Sub.coreArithmeticDef_34 A ∈ N.L (ι × J) := by
  revert A
  refine Fintype.induction_empty_option
    (P := fun J _ => ∀ {A : J → N.toCoreArithmeticNs170.Sub ι}, (∀ j, A j ∈ N.L ι) → CoreArithmeticNs170.Sub.coreArithmeticDef_34 A ∈ N.L (ι × J)) ?_ ?_ ?_ J
  · intro α β _ e ih A h
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    convert convex_measure_mem_lem_482 ((Equiv.refl ι).prodCongr e) (ih fun a => h (e a)) using 1
    refine CoreArithmeticNs170.Sub.ext fun x => ?_
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_450, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6]
    exact e.surjective.forall
  · intro A _
    rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11300 (CoreArithmeticNs170.Sub.coreArithmeticDef_34 A) (N.o.pow _)]
    exact N.matrix_mem_lem_52 _
  · intro α _ ih A h
    convert convex_measure_mem_lem_482 (convexMeasureDef_812 ι α) (N.prop_fld_1266 _ (ih fun a => h (some a)) _ (h none)) using 1
    refine CoreArithmeticNs170.Sub.ext fun x => ?_
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_450, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6, Option.forall, and_comm]
    rfl
private theorem convex_measure_exists_lem_206 (e : κ ≃ ι) (U : N.toCoreArithmeticNs170.Sub Unit) : (U.pow κ).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e) = U.pow ι := by
  classical
  exact CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_464 (convex_measure_mem_lem_58 e) U
private theorem convex_measure_mem_lem_310 (A : N.L Unit) : ∃ h : A.1.pow ι ∈ N.L ι,
    ∀ s, (N.shift s ι ⟨A.1.pow ι, h⟩).1 = (N.shift s Unit A).1.pow ι := by
  have equiv : ∀ {α β : Type} [Fintype α] [Fintype β] (_ : α ≃ β),
      (∃ h : A.1.pow α ∈ N.L α, ∀ s, (N.shift s α ⟨A.1.pow α, h⟩).1 = (N.shift s Unit A).1.pow α) →
      ∃ h : A.1.pow β ∈ N.L β, ∀ s, (N.shift s β ⟨A.1.pow β, h⟩).1 = (N.shift s Unit A).1.pow β := by
    rintro α β _ _ e ⟨h, hs⟩
    refine ⟨convex_measure_exists_lem_206 e A.1 ▸ convex_measure_mem_lem_482 e h, fun s => ?_⟩
    have := convex_measure_eq_lem_7246 s e ⟨_, h⟩
    simpa only [hs, convex_measure_exists_lem_206] using this
  refine Fintype.induction_empty_option (P := fun ι _ => ∃ h : A.1.pow ι ∈ N.L ι,
    ∀ s, (N.shift s ι ⟨A.1.pow ι, h⟩).1 = (N.shift s Unit A).1.pow ι) ?_ ?_ ?_ ι
  · intro α β _ e ih
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact equiv e ih
  · refine ⟨?_, fun s => CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11300 _ _⟩
    rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11300 (A.1.pow _) (N.o.pow _)]
    exact N.matrix_mem_lem_52 _
  · rintro α _ ⟨h, hs⟩
    refine equiv (Equiv.optionEquivSumPUnit.{0} α).symm ?_
    have e : ∀ U : N.toCoreArithmeticNs170.Sub Unit, U.pow (α ⊕ Unit) = (U.pow α).convex_measure_eq_lem_4092 U := fun U => by
      rw [CoreArithmeticNs170.Sub.matrix_eq_lem_128, CoreArithmeticNs170.Sub.matrix_mem_lem_262]
    refine ⟨e A.1 ▸ N.prop_fld_1266 _ h _ A.2, fun s => ?_⟩
    have := N.prop_fld_314 s ⟨_, h⟩ A
    simpa only [hs, e] using this
theorem witt_subspace_mem_of_witt_lem {A : N.toCoreArithmeticNs170.Sub Unit} (h : A ∈ N.L Unit) : A.pow ι ∈ N.L ι := (convex_measure_mem_lem_310 ⟨A, h⟩).1
end Laws
end ConvexMeasureNs1682

end PlacedTensorLiouville
