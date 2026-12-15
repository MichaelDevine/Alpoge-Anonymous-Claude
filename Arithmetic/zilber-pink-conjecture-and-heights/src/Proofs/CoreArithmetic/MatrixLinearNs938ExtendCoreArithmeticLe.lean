module

public import Proofs.CoreArithmetic.MatrixLinearNs938TendstoConvexMeasureEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSurjIff26Part2

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs938
universe u

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem core_arithmetic_le_lem_2082 {M : CoreArithmeticNs3730.{u} R} {A A' B B' : M.toCoreArithmeticNs170.Sub ι} (hA : M.rel A A' = 0)
    (hB : M.rel B' B = 0) :
    M.rel A B ≤ M.rel A' B' := by
  simpa [hA, hB] using (convex_measure_le_lem_2974 M A A' B).trans (add_le_add le_rfl (convex_measure_le_lem_2974 M A' B' B))

def congr (M : CoreArithmeticNs3730.{u} R) : M.toCoreArithmeticNs170.IsAbsEqPred2 where
  le A B := M.rel A B = 0
  of_le := fun h => M.convex_measure_eq_zero_lem_766 h
  trans {_ _ A B C} h h' := nonpos_iff_eq_zero.1
    ((core_arithmetic_le_lem_2082 (A := A) (A' := B) (B := C) h (M.convex_measure_eq_zero_lem_766 le_rfl)).trans_eq h')
  inf C h := nonpos_iff_eq_zero.1 ((convex_measure_le_lem_3536 M _ _ C).trans_eq h)
  sup C h := nonpos_iff_eq_zero.1 ((convex_measure_le_lem_2880 M _ _ C).trans_eq h)
  map t _ _ h := nonpos_iff_eq_zero.1 ((convex_measure_le_of_mono_lem M t _ _).trans_eq h)
  comap t _ _ h := nonpos_iff_eq_zero.1 ((matrix_linear_le_of_matrix_lem_42 M t _ _).trans_eq h)

theorem core_arithmetic_prop_of_surj_lem_4 {M : CoreArithmeticNs3730.{u} R} {N : CoreArithmeticNs170.{u} R} (φ : M.toCoreArithmeticNs170.Hom N)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    {r : ∀ {ι : Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞}
    (hr : ∀ ι [Fintype ι] A B, r (φ.app ι A) (φ.app ι B) = M.rel A B) : ConvexMeasureStruct74 N r := by
  constructor
  · intro ι _ X Y hXY
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs ι Y)
    rw [← inf_eq_left.2 hXY, ← InfHomClass.map_inf, hr]
    exact M.convex_measure_eq_zero_lem_766 inf_le_right
  · intro ι _ X Y
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs ι Y)
    rw [← InfHomClass.map_inf, hr, hr, M.prop_fld_2318]
  · intro ι _ X Y Z h_le_hyp_10358 hYX
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, d, rfl⟩ := And.intro (hs ι X) (And.intro (hs ι Y) (hs ι Z))
    rw [← inf_eq_left.2 hYX, ← inf_eq_left.2 (le_inf h_le_hyp_10358 (h_le_hyp_10358.trans hYX))]
    rw [← InfHomClass.map_inf, ← InfHomClass.map_inf, hr, hr, hr]
    exact M.rel_add inf_le_right inf_le_right
  · intro ι κ _ _ t X Y
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs κ Y)
    rw [← CoreArithmeticNs170.Hom.core_arithmetic_eq_lem_4674, ← SupHomClass.map_sup, ← CoreArithmeticNs170.Hom.matrix_fld_26, hr, hr, M.rel_map]

private theorem mono_eq_of_surj_lem {α β F : Type*} [Lattice α] [Lattice β] [FunLike F α β]
    [SupHomClass F α β] {f : F} (hf : Function.Surjective f) {A : ℕ → β} (hA : Monotone A) :
    ∃ a : ℕ → α, Monotone a ∧ ∀ n, f (a n) = A n :=
  ⟨partialSups (Function.surjInv hf ∘ A), (partialSups _).monotone, fun n => by
    rw [← map_partialSups]; simpa [Function.surjInv_eq] using congrFun hA.partialSups_eq n⟩

theorem core_arithmetic_prop_of_surj_lem_2 {M N : CoreArithmeticNs3730.{u} R} (hM : M.CompleteVarieties) (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hr : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : N.CompleteVarieties := by
  constructor
  · intro ι _ A hA hb
    obtain ⟨a, ha, h_le_hyp_12114⟩ := mono_eq_of_surj_lem (hs ι) hA
    obtain rfl := funext h_le_hyp_12114
    obtain ⟨B, h₁, h₂⟩ := hM.up a ha (by simpa only [hr] using hb)
    exact ⟨φ.app ι B, fun n => by simpa only [hr] using h₁ n, by simpa only [hr] using h₂⟩
  · intro ι _ A hA hb
    obtain ⟨a, ha, h_le_hyp_12114⟩ := mono_eq_of_surj_lem (α := (M.toCoreArithmeticNs170.Sub ι)ᵒᵈ)
      (β := (N.toCoreArithmeticNs170.Sub ι)ᵒᵈ) (f := InfHom.dual ⟨φ.app ι, map_inf _⟩) (hs ι ·) hA.dual_right
    obtain rfl : A = fun n => φ.app ι (OrderDual.ofDual (a n)) := funext fun n => (h_le_hyp_12114 n).symm
    obtain ⟨B, h₁, h₂⟩ := hM.down (fun n => OrderDual.ofDual (a n)) ha (by simpa only [hr] using hb)
    exact ⟨φ.app ι B, fun n => by simpa only [hr] using h₁ n, by simpa only [hr] using h₂⟩

theorem tendsto_surj_exists_lem (M : CoreArithmeticNs3730.{u} R) (h : M.CompleteVarieties) :
    ∃ (N : CoreArithmeticNs3872.{u} R) (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.toCoreArithmeticNs170.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, φ, hs, hφ⟩ := CoreArithmeticNs170.surj_iff_lem_26 M.toCoreArithmeticNs170 (MatrixLinearNs938.congr M)
  have key : ∀ {ι} [Fintype ι] {X Y : M.toCoreArithmeticNs170.Sub ι}, φ.app ι X = φ.app ι Y → M.rel X Y = 0 :=
    fun e => (hφ _ _ _).1 e.le
  let r : ∀ {ι : Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞ := fun X Y =>
    M.rel (Function.surjInv (hs _) X) (Function.surjInv (hs _) Y)
  have hr (ι) [Fintype ι] (A B : M.toCoreArithmeticNs170.Sub ι) : r (φ.app ι A) (φ.app ι B) = M.rel A B := by
    have e := Function.surjInv_eq (hs ι)
    exact le_antisymm (core_arithmetic_le_lem_2082 (key (e _)) (key (e _).symm))
      (core_arithmetic_le_lem_2082 (key (e _).symm) (key (e _)))
  let P : CoreArithmeticNs3730.{u} R := CoreArithmeticNs3730.convexMeasureDef_16 N r (core_arithmetic_prop_of_surj_lem_4 φ hs hr)
  refine ⟨{ toCoreArithmeticNs3730 := P, strict := ?_, complete := core_arithmetic_prop_of_surj_lem_2 (N := P) h φ hs hr },
    φ, hs, hr⟩
  intro ι _ X Y hXY
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs ι Y)
  exact (hφ ι a b).2 ((hr ι a b).symm.trans hXY)

section Extend
variable {M : CoreArithmeticNs170.{u} R} {N : CoreArithmeticNs3730.{u} R} {P : CoreArithmeticNs3872.{u} R} {φ : M.Hom N.toCoreArithmeticNs170} {ψ : M.Hom P.toCoreArithmeticNs170}
  {c : ℝ≥0}

theorem tendsto_eq_lem_234 (hφ : ∀ B : N.toCoreArithmeticNs170.Sub ι, ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε)
    (B : N.toCoreArithmeticNs170.Sub ι) :
    ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) := by
  choose A hA using fun n : ℕ => hφ B (n : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  exact ⟨A, tendsto_iff_edist_tendsto_0.2 <|
    tendsto_nhds_bot_mono' ENNReal.tendsto_inv_nat_nhds_zero fun n => (hA n).le⟩

theorem tendsto_eq_lem {α : Type*} {l : Filter α} {a : α → ℝ≥0∞} {b : ℝ≥0∞} (c : ℝ≥0)
    (h : Tendsto a l (𝓝 b)) :
    Tendsto (fun x => c * a x) l (𝓝 (c * b)) :=
  ENNReal.Tendsto.const_mul h (Or.inr ENNReal.coe_ne_top)

private theorem core_arithmetic_eq_lem_14534
    (h : ∀ A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B))
    (A B : M.Sub ι) : edist (ψ.app ι A) (ψ.app ι B) = c * edist (φ.app ι A) (φ.app ι B) := by
  rw [core_arithmetic_le_lem_1270, core_arithmetic_le_lem_1270, h, h, mul_add]

theorem tendsto_eq_lem_148
    (h : ∀ A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B))
    {B : N.toCoreArithmeticNs170.Sub ι} (hB : ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B)) :
    ∃ C : P.toCoreArithmeticNs170.Sub ι, ∀ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) →
      Tendsto (fun n => ψ.app ι (A n)) atTop (𝓝 C) := by
  obtain ⟨A₀, hA₀⟩ := hB
  obtain ⟨b, hb, hb₀⟩ := EMetric.cauchySeq_iff_le_tendsto_0.1 hA₀.cauchySeq
  have hc : CauchySeq fun n => ψ.app ι (A₀ n) := EMetric.cauchySeq_iff_le_tendsto_0.2
    ⟨fun k => (c : ℝ≥0∞) * b k, fun n m k hn hm =>
      (core_arithmetic_eq_lem_14534 h _ _).trans_le (mul_le_mul_right (hb n m k hn hm) _),
      by simpa using MatrixLinearNs938.tendsto_eq_lem c hb₀⟩
  obtain ⟨C, hC⟩ := tendsto_eq_lem_416 P.complete hc
  refine ⟨C, fun A hA => ?_⟩
  have h₁ := (MatrixLinearNs938.tendsto_eq_lem c (hA.edist hA₀)).add (tendsto_iff_edist_tendsto_0.1 hC)
  rw [edist_self, mul_zero, zero_add] at h₁
  refine tendsto_iff_edist_tendsto_0.2 (tendsto_nhds_bot_mono' h₁ fun n => ?_)
  rw [← core_arithmetic_eq_lem_14534 h]
  exact edist_triangle _ _ _

theorem convex_measure_nonempty_lem
    (hφ : ∀ ι [Fintype ι] (B : N.toCoreArithmeticNs170.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.toCoreArithmeticNs170.Hom P.toCoreArithmeticNs170, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := by
  choose a ha using fun ι [Fintype ι] (B : N.toCoreArithmeticNs170.Sub ι) => tendsto_eq_lem_234 (hφ ι) B
  choose F hF using fun ι [Fintype ι] (B : N.toCoreArithmeticNs170.Sub ι) => tendsto_eq_lem_148 (h ι) ⟨_, ha ι B⟩
  have matrix_linear_eq_lem_11778 (ι) [Fintype ι] (A : M.Sub ι) : F ι (φ.app ι A) = ψ.app ι A :=
    core_arithmetic_eq_of_tendsto_lem_6 (hF ι _ (fun _ => A) tendsto_const_nhds) tendsto_const_nhds
  let χ : N.toCoreArithmeticNs170.Hom P.toCoreArithmeticNs170 :=
    { app := fun ι _ =>
        { toFun := F ι
          map_sup' := fun X Y => core_arithmetic_eq_of_tendsto_lem_6 (hF ι _ (fun n => a ι X n ⊔ a ι Y n)
            (by simpa only [SupHomClass.map_sup] using tendsto_eq_lem_4 (ha ι X) (ha ι Y)))
            (by simpa only [SupHomClass.map_sup] using
              tendsto_eq_lem_4 (hF ι _ _ (ha ι X)) (hF ι _ _ (ha ι Y)))
          map_inf' := fun X Y => core_arithmetic_eq_of_tendsto_lem_6 (hF ι _ (fun n => a ι X n ⊓ a ι Y n)
            (by simpa only [InfHomClass.map_inf] using tendsto_eq_lem_8 (ha ι X) (ha ι Y)))
            (by simpa only [InfHomClass.map_inf] using
              tendsto_eq_lem_8 (hF ι _ _ (ha ι X)) (hF ι _ _ (ha ι Y)))
          map_top' := by simpa using matrix_linear_eq_lem_11778 ι ⊤
          map_bot' := by simpa using matrix_linear_eq_lem_11778 ι ⊥ }
      core_arithmetic_eq_lem_4674 := fun t X => core_arithmetic_eq_of_tendsto_lem_6 (hF _ _ (fun n => (a _ X n).map t)
        (by simpa only [CoreArithmeticNs170.Hom.core_arithmetic_eq_lem_4674] using matrix_tendsto_eq_lem t (ha _ X)))
        (by simp only [CoreArithmeticNs170.Hom.core_arithmetic_eq_lem_4674]; exact matrix_tendsto_eq_lem t (hF _ _ _ (ha _ X)))
      matrix_fld_26 := fun t Y => core_arithmetic_eq_of_tendsto_lem_6 (hF _ _ (fun n => (a _ Y n).tensorLiouvilleDef_10 t)
        (by simpa only [CoreArithmeticNs170.Hom.matrix_fld_26] using tendsto_eq_of_matrix_lem t (ha _ Y)))
        (by simp only [CoreArithmeticNs170.Hom.matrix_fld_26]; exact tendsto_eq_of_matrix_lem t (hF _ _ _ (ha _ Y))) }
  refine ⟨χ, ⟨matrix_linear_eq_lem_11778, fun ι _ X Y => tendsto_nhds_unique
    (tendsto_eq_lem_432 (hF ι _ _ (ha ι X)) (hF ι _ _ (ha ι Y))) ?_⟩, ?_⟩
  · simpa only [h] using MatrixLinearNs938.tendsto_eq_lem c (tendsto_eq_lem_432 (ha ι X) (ha ι Y))
  rintro χ' ⟨hχ, h_step_hyp_45468⟩
  refine CoreArithmeticNs170.Hom.ext fun ι _ X => core_arithmetic_eq_of_tendsto_lem_6 ?_ (hF ι _ _ (ha ι X))
  have hL : LipschitzWith c (χ'.app ι) := fun A B => by rw [core_arithmetic_le_lem_1270, core_arithmetic_le_lem_1270, h_step_hyp_45468, h_step_hyp_45468, mul_add]
  simpa only [Function.comp_def, hχ] using (hL.continuous.tendsto X).comp (ha ι X)
end Extend

end PlacedTensorLiouville.MatrixLinearNs938
