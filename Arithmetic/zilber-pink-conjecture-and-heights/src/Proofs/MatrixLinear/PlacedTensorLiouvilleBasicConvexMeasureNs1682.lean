module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart53
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart6
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart11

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
  core_arithmetic_prop_of_matrix_lem_134 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ,
    A ⊓ B.tensorLiouvilleDef_10 t ∈ L ι
  matrix_mem_fld : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ,
    A.map t ⊔ B ∈ L κ
  map_mem' : ∀ {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R) (s : Matrix ι κ R),
    t * s = 1 → (∀ A ∈ L ι, A.map t ∈ L κ) ∧ ∀ A ∈ L ι, A.tensorLiouvilleDef_10 s ∈ L κ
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
  matrix_fld : ∀ r {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R)
    (s : Matrix ι κ R) (h : t * s = 1) (A : L ι),
    (shift r κ ⟨_, (map_mem' t s h).1 A.1 A.2⟩).1 = (shift r ι A).1.map t ∧
      (shift r κ ⟨_, (map_mem' t s h).2 A.1 A.2⟩).1 = (shift r ι A).1.tensorLiouvilleDef_10 s
  prop_fld_314 : ∀ r {ι κ} [Fintype ι] [Fintype κ] (A : L ι) (B : L κ),
    (shift r (ι ⊕ κ) ⟨_, prop_fld_1266 A.1 A.2 B.1 B.2⟩).1 = (shift r ι A).1.convex_measure_eq_lem_4092 (shift r κ B).1

namespace ConvexMeasureNs1682
variable {R : Type} [CommRing R] (N : ConvexMeasureNs1682.{u} R) (ι : Type) [Fintype ι]
def convex_measure_eq_lem_7024 {ι : Type} [Fintype ι] (A : N.toCoreArithmeticNs170.Sub ι) : ℝ :=
  (N.rel A (N.o.pow ι)).toReal - (N.rel (N.o.pow ι) A).toReal

theorem convex_measure_eq_zero_lem_570 : N.convex_measure_eq_lem_7024 (N.o.pow ι) = 0 := sub_self _
section Basic
variable {N ι} {A B : N.toCoreArithmeticNs170.Sub ι}

private theorem convex_measure_ne_lem_116 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) : N.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(N.fin A hA).1, (N.fin B hB).2⟩)
    (N.convex_measure_le_lem_2974 A (N.o.pow ι) B)

private theorem convex_measure_eq_lem_6096 {D : N.toCoreArithmeticNs170.Sub ι} (hA : A ∈ N.L ι) (hB : B ∈ N.L ι)
    (hD : D ∈ N.L ι) (h : D ≤ A) (h' : D ≤ B) :
    (N.rel A B).toReal - (N.rel B A).toReal = (N.rel A D).toReal - (N.rel B D).toReal := by
  have hI : A ⊓ B ∈ N.L ι := (N.L ι).infClosed hA hB
  have e1 := N.rel_add (le_inf h h') (inf_le_left : A ⊓ B ≤ A)
  have e2 := N.rel_add (le_inf h h') (inf_le_right : A ⊓ B ≤ B)
  rw [N.prop_fld_2318] at e1
  rw [show N.rel B (A ⊓ B) = N.rel B A by rw [inf_comm]; exact N.prop_fld_2318 B A] at e2
  rw [e1, e2, ENNReal.toReal_add (convex_measure_ne_lem_116 hA hB) (convex_measure_ne_lem_116 hI hD),
    ENNReal.toReal_add (convex_measure_ne_lem_116 hB hA) (convex_measure_ne_lem_116 hI hD)]
  ring

private theorem convex_measure_eq_lem_4626 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) :
    N.convex_measure_eq_lem_7024 A - N.convex_measure_eq_lem_7024 B = (N.rel A B).toReal - (N.rel B A).toReal := by
  have hO := N.matrix_mem_lem_52 ι
  have hD : A ⊓ B ⊓ N.o.pow ι ∈ N.L ι := (N.L ι).infClosed ((N.L ι).infClosed hA hB) hO
  unfold convex_measure_eq_lem_7024
  linarith [convex_measure_eq_lem_6096 hA hO hD (inf_le_left.trans inf_le_left) inf_le_right,
    convex_measure_eq_lem_6096 hB hO hD (inf_le_left.trans inf_le_right) inf_le_right,
    convex_measure_eq_lem_6096 hA hB hD (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)]

private theorem convex_measure_eq_lem_2846 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.convex_measure_eq_lem_7024 A - N.convex_measure_eq_lem_7024 B = (N.rel A B).toReal := by
  rw [convex_measure_eq_lem_4626 hA hB, N.convex_measure_eq_zero_lem_766 h, ENNReal.toReal_zero, sub_zero]

private theorem convex_measure_eq_lem_4024 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.rel A B = ENNReal.ofReal (N.convex_measure_eq_lem_7024 A - N.convex_measure_eq_lem_7024 B) := by
  rw [convex_measure_eq_lem_2846 hA hB h, ENNReal.ofReal_toReal (convex_measure_ne_lem_116 hA hB)]

private theorem convex_measure_eq_lem_4136 (A : N.L ι) : N.shift 0 ι A = A :=
  (N.shift 0 ι).injective (by rw [← N.shift_add, add_zero])

private theorem card_eq_lem_476 {s : ℝ} (hs : 0 ≤ s) (A : N.L ι) :
    N.convex_measure_eq_lem_7024 (N.shift s ι A).1 = N.convex_measure_eq_lem_7024 A.1 + s * Fintype.card ι := by
  obtain ⟨hle, hrel⟩ := N.prop_fld_1018 s ι hs
  have h := convex_measure_eq_lem_2846 (N.shift s ι ⟨_, N.matrix_mem_lem_52 ι⟩).2 (N.matrix_mem_lem_52 ι) hle
  rw [hrel, ENNReal.toReal_ofReal (by positivity)] at h
  have h1 := convex_measure_eq_lem_4626 (N.shift s ι A).2 (N.shift s ι ⟨_, N.matrix_mem_lem_52 ι⟩).2
  rw [N.prop_fld_192, N.prop_fld_192, ← convex_measure_eq_lem_4626 A.2 (N.matrix_mem_lem_52 ι)] at h1
  linarith [convex_measure_eq_zero_lem_570 N ι]
end Basic

variable {N ι} in
theorem convex_measure_eq_lem_3024 (A B : N.L ι) :
    N.convex_measure_eq_lem_7024 (A ⊔ B).1 + N.convex_measure_eq_lem_7024 (A ⊓ B).1 = N.convex_measure_eq_lem_7024 A.1 + N.convex_measure_eq_lem_7024 B.1 := by
  have h1 := convex_measure_eq_lem_2846 (A ⊔ B).2 A.2 (le_sup_left : A ≤ A ⊔ B)
  have h2 := convex_measure_eq_lem_2846 B.2 (A ⊓ B).2 (inf_le_right : A ⊓ B ≤ B)
  erw [N.core_arithmetic_eq_lem_5254, ← N.prop_fld_2318 B.1, inf_comm] at h1
  linarith [h1.trans h2.symm]

theorem convex_measure_eq_lem_3082 : StrictMono fun A : N.L ι => N.convex_measure_eq_lem_7024 A.1 := by
  intro A B hAB
  have := ENNReal.toReal_pos (fun h0 => hAB.not_ge (N.strict h0)) (convex_measure_ne_lem_116 B.2 A.2)
  dsimp only
  linarith [convex_measure_eq_lem_2846 B.2 A.2 hAB.le]

theorem tendsto_le_of_mono_lem (a : ℕ → N.L ι) (h : Monotone a)
    (hb : BddAbove (Set.range fun n => N.convex_measure_eq_lem_7024 (a n).1)) :
    ∃ b : N.L ι, (∀ n, a n ≤ b) ∧ Tendsto (fun n => N.convex_measure_eq_lem_7024 (a n).1) atTop (𝓝 (N.convex_measure_eq_lem_7024 b.1)) := by
  obtain ⟨C, hC⟩ := hb
  have hsup : (⨆ n, N.rel (a n).1 (a 0).1) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C - N.convex_measure_eq_lem_7024 (a 0).1)) (iSup_le fun n =>
      (convex_measure_eq_lem_4024 (a n).2 (a 0).2 (h n.zero_le)).trans_le
        (ENNReal.ofReal_le_ofReal (by linarith [hC ⟨n, rfl⟩])))
  obtain ⟨B, hB1, val_fld_2436⟩ := N.complete.up (fun n => (a n).1) h hsup
  have h_step_hyp_30772 : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa [hB1] using val_fld_2436)
  refine ⟨⟨B, h_step_hyp_30772⟩, fun n => N.strict (hB1 n), ?_⟩
  convert (tendsto_const_nhds (x := N.convex_measure_eq_lem_7024 B)).sub
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp val_fld_2436) using 2
  · simp [← convex_measure_eq_lem_2846 h_step_hyp_30772 (a _).2 (N.strict (hB1 _))]
  · simp

theorem tendsto_le_lem_2 (a : ℕ → N.L ι) (h : Antitone a)
    (hb : BddBelow (Set.range fun n => N.convex_measure_eq_lem_7024 (a n).1)) :
    ∃ b : N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.convex_measure_eq_lem_7024 (a n).1) atTop (𝓝 (N.convex_measure_eq_lem_7024 b.1)) := by
  obtain ⟨C, hC⟩ := hb
  have hsup : (⨆ n, N.rel (a 0).1 (a n).1) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := N.convex_measure_eq_lem_7024 (a 0).1 - C)) (iSup_le fun n =>
      (convex_measure_eq_lem_4024 (a 0).2 (a n).2 (h n.zero_le)).trans_le
        (ENNReal.ofReal_le_ofReal (by linarith [hC ⟨n, rfl⟩])))
  obtain ⟨B, hB1, val_fld_2436⟩ := N.complete.down (fun n => (a n).1) h hsup
  have h_step_hyp_30772 : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa [hB1] using val_fld_2436)
  refine ⟨⟨B, h_step_hyp_30772⟩, fun n => N.strict (hB1 n), ?_⟩
  convert (tendsto_const_nhds (x := N.convex_measure_eq_lem_7024 B)).add
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp val_fld_2436) using 2
  · simp [← convex_measure_eq_lem_2846 (a _).2 h_step_hyp_30772 (N.strict (hB1 _))]
  · simp

theorem card_abs_eq_lem_18 (s : ℝ) (A : N.L ι) :
    N.convex_measure_eq_lem_7024 (N.shift s ι A).1 = N.convex_measure_eq_lem_7024 A.1 + s * Fintype.card ι := by
  rcases le_or_gt 0 s with hs | hs
  · exact card_eq_lem_476 hs A
  · have h := card_eq_lem_476 (neg_nonneg.2 hs.le) (N.shift s ι A)
    rw [← N.shift_add, neg_add_cancel, convex_measure_eq_lem_4136] at h
    linarith

instance : ConvexMeasureNs1242 (N.L ι) where
  val A := N.convex_measure_eq_lem_7024 A.1
  matrix_linear_exists_of_matrix_lem_30 := convex_measure_eq_lem_3024
  strict := convex_measure_eq_lem_3082 N ι
  up := tendsto_le_of_mono_lem N ι
  down := tendsto_le_lem_2 N ι
  rank := Fintype.card ι
  shift s := N.shift s ι
  shift_add s t := N.shift_add s t ι
  polynomial_rings_lt_lem_128 := card_abs_eq_lem_18 N ι
  base := ⟨_, N.matrix_mem_lem_52 ι⟩
  log_card_sum_le_lem_70 := convex_measure_eq_zero_lem_570 N ι
  prop_fld_2278 s hs := (N.prop_fld_1018 s ι hs).1

abbrev X := Chain2 (N.L Unit)
section Laws
variable {N ι} {κ : Type} [Fintype κ]

theorem core_arithmetic_ne_of_matrix_lem (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ := convex_measure_ne_lem_116 A.2 B.2

theorem convex_measure_eq_lem_6992 (A B : N.L ι) : N.rel A.1 B.1 = ENNReal.ofReal (ConvexMeasureNs2062.rel A B) :=
  (N.prop_fld_2318 A.1 B.1).symm.trans (convex_measure_eq_lem_4024 A.2 (A ⊓ B).2 inf_le_left)

theorem matrix_eq_zero_lem_186 (A B : N.L ι) :
    N.convex_measure_eq_lem_7024 A.1 - N.convex_measure_eq_lem_7024 B.1 = (N.rel A.1 B.1).toReal - (N.rel B.1 A.1).toReal := convex_measure_eq_lem_4626 A.2 B.2

private theorem convex_measure_eq_of_matrix_lem_74 {μ : Type} [Fintype μ] [DecidableEq ι] {j : Matrix ι μ R}
    {p : Matrix κ ι R} {r : Matrix μ ι R} {s : Matrix ι κ R} (h₃ : j * r + s * p = 1)
    (h₄ : p * j = 0) (X : N.toCoreArithmeticNs170.Sub ι) : (X.tensorLiouvilleDef_10 j).map j = X ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 p ⊥ := by
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_28, inf_comm]
  congr 1
  refine le_antisymm ?_ (CoreArithmeticNs170.Sub.convex_measure_iff_lem.2 fun x hx => ?_)
  · rw [CoreArithmeticNs170.Sub.matrix_iff_lem_18, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, h₄, CoreArithmeticNs170.Sub.matrix_abs_lt_lem]
  · have hp : arithmeticAction N.W p x = 0 := by simpa using CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.1 hx
    refine CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨arithmeticAction N.W r x, by simp, ?_⟩
    simpa [matrix_eq_zero_lem_80, core_arithmetic_eq_lem_24950, hp] using   congrArg (fun t => arithmeticAction N.W t x) h₃

private theorem matrix_linear_eq_of_matrix_lem_552 [DecidableEq κ] {p : Matrix κ ι R} {s : Matrix ι κ R}
    (h : p * s = 1) (U : N.toCoreArithmeticNs170.Sub Unit) : (U.pow ι).map p = U.pow κ := by
  refine le_antisymm (CoreArithmeticNs170.Sub.convex_measure_iff_lem.2 fun y hy => ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hy
    rw [CoreArithmeticNs170.Sub.submodule_iff_lem_6] at hx ⊢
    refine fun k => ?_
    convert Submodule.sum_mem (t := Finset.univ) _ fun i _ => Submodule.smul_mem _ (p k i) (hx i)
      using 1
    funext u
    simp [matrix_sum_iff_lem_12, Finset.sum_apply]
  · calc U.pow κ = ((U.pow κ).map s).map p := by rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, h, CoreArithmeticNs170.Sub.matrix_eq_lem]
      _ ≤ (U.pow ι).map p :=
        CoreArithmeticNs170.Sub.matrix_le_lem_6 p (CoreArithmeticNs170.Sub.matrix_iff_lem_18.2 (CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_464 h U).ge)

theorem convex_measure_eq_of_matrix_lem_136 {μ : Type} [Fintype μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
    (j : Matrix ι μ R) (p : Matrix κ ι R) (r : Matrix μ ι R) (s : Matrix ι κ R) (h₁ : r * j = 1)
    (h₂ : p * s = 1) (h₃ : j * r + s * p = 1) (h₄ : p * j = 0) {A : N.toCoreArithmeticNs170.Sub ι}
    (hA : A ∈ N.L ι) : N.convex_measure_eq_lem_7024 A = N.convex_measure_eq_lem_7024 (A.tensorLiouvilleDef_10 j) + N.convex_measure_eq_lem_7024 (A.map p) := by
  have hO := N.matrix_mem_lem_52 ι
  have hD : A ⊓ N.o.pow ι ∈ N.L ι := (N.L ι).infClosed hA hO
  have hj : ∀ {X}, X ∈ N.L ι → X.tensorLiouvilleDef_10 j ∈ N.L μ := fun hX => (N.map_mem' r j h₁).2 _ hX
  have hp : ∀ {X}, X ∈ N.L ι → X.map p ∈ N.L κ := fun hX => (N.map_mem' p s h₂).1 _ hX
  have key : ∀ {X}, X ∈ N.L ι → A ⊓ N.o.pow ι ≤ X → (N.rel X (A ⊓ N.o.pow ι)).toReal =
      (N.convex_measure_eq_lem_7024 (X.map p) - N.convex_measure_eq_lem_7024 ((A ⊓ N.o.pow ι).map p)) +
        (N.convex_measure_eq_lem_7024 (X.tensorLiouvilleDef_10 j) - N.convex_measure_eq_lem_7024 ((A ⊓ N.o.pow ι).tensorLiouvilleDef_10 j)) := by
    intro X hX hle
    rw [convex_measure_eq_lem_2846 (hp hX) (hp hD) (CoreArithmeticNs170.Sub.matrix_le_lem_6 p hle),
      convex_measure_eq_lem_2846 (hj hX) (hj hD) (CoreArithmeticNs170.Sub.matrix_le_lem_8 j hle),
      ← ENNReal.toReal_add (convex_measure_ne_lem_116 (hp hX) (hp hD)) (convex_measure_ne_lem_116 (hj hX) (hj hD)),
      N.core_arithmetic_eq_of_matrix_lem_782 p hle, ← convex_measure_eq_of_matrix_lem_74 h₃ h₄, N.matrix_linear_eq_of_matrix_lem_10 j]
  have h_step_hyp_28762 := key hO inf_le_right
  rw [matrix_linear_eq_of_matrix_lem_552 h₂, CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_464 h₁, convex_measure_eq_zero_lem_570, convex_measure_eq_zero_lem_570] at h_step_hyp_28762
  linarith [convex_measure_eq_zero_lem_570 N ι, key hA inf_le_left,
    (convex_measure_eq_lem_4626 hA hO).trans (convex_measure_eq_lem_6096 hA hO hD inf_le_left inf_le_right)]

private theorem convex_measure_mem_lem_482 (e : κ ≃ ι) {X : N.toCoreArithmeticNs170.Sub κ} (hX : X ∈ N.L κ) :
    X.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e) ∈ N.L ι := by
  classical
  exact (N.map_mem' (IsCoreArithmeticExistsPred526 R e.symm) (IsCoreArithmeticExistsPred526 R e)
    (by rw [matrix_eq_lem_2946, Equiv.self_comp_symm, matrix_eq_lem_1206])).2 X hX

private theorem matrix_linear_mem_lem_424 {J J' : Type} [Fintype J] [Fintype J'] (e : J ≃ J')
    (h : ∀ A : J → N.toCoreArithmeticNs170.Sub ι, (∀ j, A j ∈ N.L ι) → CoreArithmeticNs170.Sub.coreArithmeticDef_34 A ∈ N.L (ι × J))
    (A : J' → N.toCoreArithmeticNs170.Sub ι) (hA : ∀ j, A j ∈ N.L ι) : CoreArithmeticNs170.Sub.coreArithmeticDef_34 A ∈ N.L (ι × J') := by
  convert convex_measure_mem_lem_482 ((Equiv.refl ι).prodCongr e) (h (A ∘ e) fun j => hA (e j)) using 1
  ext x
  simp [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6, Function.comp_def, e.forall_congr_left]

private theorem matrix_linear_mem_lem_1322 {J : Type} [Fintype J]
    (h : ∀ A : J → N.toCoreArithmeticNs170.Sub ι, (∀ j, A j ∈ N.L ι) → CoreArithmeticNs170.Sub.coreArithmeticDef_34 A ∈ N.L (ι × J))
    (A : Option J → N.toCoreArithmeticNs170.Sub ι) (hA : ∀ j, A j ∈ N.L ι) :
    CoreArithmeticNs170.Sub.coreArithmeticDef_34 A ∈ N.L (ι × Option J) := by
  convert convex_measure_mem_lem_482 (((Equiv.refl ι).prodCongr (Equiv.optionEquivSumPUnit.{0} J)).trans
    ((Equiv.prodSumDistrib ι J PUnit).trans ((Equiv.refl _).sumCongr (Equiv.prodPUnit ι)))).symm
    (N.prop_fld_1266 _ (h (A ∘ some) fun j => hA _) _ (hA none)) using 1
  ext x
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_450, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6]
  simp [Option.forall, and_comm]

theorem convex_measure_mem_lem_408 {J : Type} [Fintype J] {A : J → N.toCoreArithmeticNs170.Sub ι} (h : ∀ j, A j ∈ N.L ι) :
    CoreArithmeticNs170.Sub.coreArithmeticDef_34 A ∈ N.L (ι × J) := by
  refine Fintype.induction_empty_option (P := fun J [Fintype J] => ∀ A : J → N.toCoreArithmeticNs170.Sub ι,
    (∀ j, A j ∈ N.L ι) → CoreArithmeticNs170.Sub.coreArithmeticDef_34 A ∈ N.L (ι × J)) ?_ ?_ (fun _ => matrix_linear_mem_lem_1322) J A h
  · intro α β _ e h
    let := Fintype.ofEquiv β e.symm
    exact matrix_linear_mem_lem_424 e h
  · intro A _
    convert N.matrix_mem_lem_52 (ι × PEmpty) using 1
    ext x
    simp [Subsingleton.elim x 0, zero_mem]

theorem witt_subspace_mem_of_witt_lem {A : N.toCoreArithmeticNs170.Sub Unit} (h : A ∈ N.L Unit) : A.pow ι ∈ N.L ι := by
  convert convex_measure_mem_lem_482 (Equiv.punitProd ι) (convex_measure_mem_lem_408 (J := ι) fun _ => h) using 1
  ext x
  rw [CoreArithmeticNs170.Sub.submodule_iff_lem_6, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_450, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6]
  rfl
end Laws
end ConvexMeasureNs1682

end PlacedTensorLiouville
