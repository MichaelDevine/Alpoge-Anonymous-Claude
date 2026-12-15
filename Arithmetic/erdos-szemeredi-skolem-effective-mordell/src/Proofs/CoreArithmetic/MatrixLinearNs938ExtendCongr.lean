module

public import Proofs.CoreArithmetic.MatrixLinearNs938TendstoConvexMeasureEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSurjIff26

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs938
universe u

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

def congr (M : CoreArithmeticNs3730.{u} R) : M.toCoreArithmeticNs170.IsAbsEqPred2 where
  le A B := M.rel A B = 0
  of_le := M.convex_measure_eq_zero_lem_766
  trans {_ _ A B C} h h' := le_zero_iff.1 ((convex_measure_le_lem_2974 M A B C).trans (by rw [h, h', add_zero]))
  inf C h := le_zero_iff.1 ((convex_measure_le_lem_3536 M _ _ C).trans h.le)
  sup C h := le_zero_iff.1 ((convex_measure_le_lem_2880 M _ _ C).trans h.le)
  map t _ _ h := le_zero_iff.1 ((convex_measure_le_of_mono_lem M t _ _).trans h.le)
  comap t _ _ h := le_zero_iff.1 ((matrix_linear_le_of_matrix_lem_42 M t _ _).trans h.le)

theorem core_arithmetic_le_lem_2082 {M : CoreArithmeticNs3730.{u} R} {A A' B B' : M.toCoreArithmeticNs170.Sub ι} (hA : M.rel A A' = 0) (hB : M.rel B' B = 0) :
    M.rel A B ≤ M.rel A' B' := by
  simpa [hA, hB] using (convex_measure_le_lem_2974 M A A' B).trans (add_le_add le_rfl (convex_measure_le_lem_2974 M A' B' B))

theorem core_arithmetic_prop_of_surj_lem_4 {M : CoreArithmeticNs3730.{u} R} {N : CoreArithmeticNs170.{u} R} (φ : M.toCoreArithmeticNs170.Hom N)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    {r : ∀ {ι : Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞}
    (hr : ∀ ι [Fintype ι] A B, r (φ.app ι A) (φ.app ι B) = M.rel A B) : ConvexMeasureStruct74 N r where
  convex_measure_eq_zero_lem_766 {ι _ X Y} h := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    rw [← inf_eq_left.2 h, ← φ.matrix_linear_eq_lem_1646, hr, M.convex_measure_eq_zero_lem_766 inf_le_right]
  prop_fld_2318 {ι _} X Y := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    rw [← φ.matrix_linear_eq_lem_1646, hr, hr, M.prop_fld_2318]
  rel_add {ι _ X Y Z} h h' := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    obtain ⟨C, rfl⟩ := hs ι Z
    rw [← inf_eq_right.2 h, ← inf_eq_right.2 h', ← φ.matrix_linear_eq_lem_1646, ← φ.matrix_linear_eq_lem_1646, hr, hr, hr,
      M.rel_add inf_le_left inf_le_left]
  rel_map {ι κ _ _} t X Y := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs κ Y
    rw [← φ.core_arithmetic_eq_lem_4674, ← φ.matrix_linear_eq_lem_1716, ← φ.matrix_fld_26, hr, hr, M.rel_map]

theorem core_arithmetic_prop_of_surj_lem_2 {M N : CoreArithmeticNs3730.{u} R} (hM : M.CompleteVarieties) (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hr : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : N.CompleteVarieties :=
  core_arithmetic_prop_of_tendsto_lem_18 fun ι _ X hX => by
    choose A hA using fun n => hs ι (X n)
    obtain ⟨B, hB⟩ := tendsto_eq_lem_416 hM (A := A) (by simpa only [core_arithmetic_iff_lem_8, ← hA, hr] using hX)
    exact ⟨φ.app ι B, by simpa only [tendsto_iff_lem_6, ← hA, hr] using hB⟩

theorem tendsto_surj_exists_lem (M : CoreArithmeticNs3730.{u} R) (h : M.CompleteVarieties) : ∃ (N : CoreArithmeticNs3872.{u} R) (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.toCoreArithmeticNs170.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, φ, hs, hle⟩ := M.toCoreArithmeticNs170.surj_iff_lem_26 (congr M)
  choose σ hσ using hs
  have hr : ∀ ι [Fintype ι] (A B : M.toCoreArithmeticNs170.Sub ι), M.rel (σ ι (φ.app ι A)) (σ ι (φ.app ι B)) = M.rel A B :=
    fun ι _ A B => le_antisymm (core_arithmetic_le_lem_2082 ((hle ι _ _).1 (hσ ι _).le) ((hle ι _ _).1 (hσ ι _).ge))
      (core_arithmetic_le_lem_2082 ((hle ι _ _).1 (hσ ι _).ge) ((hle ι _ _).1 (hσ ι _).le))
  have hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι) := fun ι _ X => ⟨_, hσ ι X⟩
  let P : CoreArithmeticNs3730.{u} R := .convexMeasureDef_16 N (fun {ι} _ X Y => M.rel (σ ι X) (σ ι Y)) (core_arithmetic_prop_of_surj_lem_4 φ hs hr)
  refine ⟨⟨P, fun {ι _ X Y} h₀ => ?_, core_arithmetic_prop_of_surj_lem_2 (N := P) h φ hs hr⟩, φ, hs, hr⟩
  rw [← hσ ι X, ← hσ ι Y]
  exact (hle ι _ _).2 h₀

section Extend
variable {M : CoreArithmeticNs170.{u} R} {N : CoreArithmeticNs3730.{u} R} {P : CoreArithmeticNs3872.{u} R} {φ : M.Hom N.toCoreArithmeticNs170} {ψ : M.Hom P.toCoreArithmeticNs170} {c : ℝ≥0}

theorem tendsto_eq_lem_234 (hφ : ∀ B : N.toCoreArithmeticNs170.Sub ι, ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) (B : N.toCoreArithmeticNs170.Sub ι) :
    ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) := by
  have h : B ∈ closure (Set.range (φ.app ι)) := EMetric.mem_closure_iff.2 fun ε hε =>
    (hφ B ε hε).elim fun A hA => ⟨_, ⟨A, rfl⟩, by rwa [edist_comm]⟩
  obtain ⟨X, hX, lim⟩ := mem_closure_iff_seq_limit.1 h
  choose A hA using hX
  exact ⟨A, by simpa only [hA] using lim⟩

theorem tendsto_eq_lem {α : Type*} {l : Filter α} {a : α → ℝ≥0∞} {b : ℝ≥0∞} (c : ℝ≥0) (h : Tendsto a l (𝓝 b)) :
    Tendsto (fun x => c * a x) l (𝓝 (c * b)) := ENNReal.Tendsto.const_mul h (.inr ENNReal.coe_ne_top)

theorem tendsto_eq_lem_148 (h : ∀ A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B))
    {B : N.toCoreArithmeticNs170.Sub ι} (hB : ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B)) :
    ∃ C : P.toCoreArithmeticNs170.Sub ι, ∀ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) →
      Tendsto (fun n => ψ.app ι (A n)) atTop (𝓝 C) := by
  obtain ⟨A₀, h₀⟩ := hB
  have matrix_linear_le_lem_666 : CauchySeq fun n => ψ.app ι (A₀ n) := core_arithmetic_iff_lem_8.2 fun ε hε => by
    have lim := tendsto_eq_lem c (tendsto_eq_lem_432 (h₀.comp tendsto_fst) (h₀.comp (tendsto_snd (f := atTop))))
    rw [matrix_linear_eq_zero_lem_1078, mul_zero, prod_atTop_atTop_eq] at lim
    obtain ⟨k, hk⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 lim ε hε)
    exact ⟨max k.1 k.2, fun m hm n hn => (h _ _).trans_le (hk (m, n) ⟨le_of_max_le_left hm, le_of_max_le_right hn⟩)⟩
  obtain ⟨C, hC⟩ := tendsto_eq_lem_416 P.complete matrix_linear_le_lem_666
  refine ⟨C, fun A hA => tendsto_iff_lem_6.2 ?_⟩
  have sum_ne_zero_of_abs_lem : Tendsto (fun n => edist (ψ.app ι (A n)) (ψ.app ι (A₀ n))) atTop (𝓝 0) := by
    simpa only [edist_self, core_arithmetic_le_lem_1270, h, ← mul_add, matrix_linear_eq_zero_lem_1078, add_zero, mul_zero] using tendsto_eq_lem c (hA.edist h₀)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [core_arithmetic_le_lem_1270] using sum_ne_zero_of_abs_lem.add (tendsto_iff_lem_6.1 hC)) (fun _ => zero_le)
    fun n => edist_triangle (ψ.app ι (A n)) (ψ.app ι (A₀ n)) C

theorem convex_measure_nonempty_lem (hφ : ∀ ι [Fintype ι] (B : N.toCoreArithmeticNs170.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.toCoreArithmeticNs170.Hom P.toCoreArithmeticNs170, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := by
  have seq := fun ι [Fintype ι] => tendsto_eq_lem_234 (hφ ι)
  choose f hf using fun ι [Fintype ι] B => tendsto_eq_lem_148 (h ι) (seq ι B)
  have ext : ∀ ι [Fintype ι] A, f ι (φ.app ι A) = ψ.app ι A := fun ι _ A =>
    core_arithmetic_eq_of_tendsto_lem_6 (hf ι _ (fun _ => A) tendsto_const_nhds) tendsto_const_nhds
  let χ : N.toCoreArithmeticNs170.Hom P.toCoreArithmeticNs170 :=
    { app ι _ :=
        { toFun := f ι
          map_sup' X Y := by
            obtain ⟨A, hA⟩ := seq ι X
            obtain ⟨B, hB⟩ := seq ι Y
            refine core_arithmetic_eq_of_tendsto_lem_6 (hf ι _ (fun n => A n ⊔ B n) (by simpa using tendsto_eq_lem_4 hA hB)) ?_
            simpa using tendsto_eq_lem_4 (hf ι X A hA) (hf ι Y B hB)
          map_inf' X Y := by
            obtain ⟨A, hA⟩ := seq ι X
            obtain ⟨B, hB⟩ := seq ι Y
            refine core_arithmetic_eq_of_tendsto_lem_6 (hf ι _ (fun n => A n ⊓ B n) (by simpa using tendsto_eq_lem_8 hA hB)) ?_
            simpa using tendsto_eq_lem_8 (hf ι X A hA) (hf ι Y B hB)
          map_top' := by simpa using ext ι ⊤
          map_bot' := by simpa using ext ι ⊥ }
      core_arithmetic_eq_lem_4674 {ι κ _ _} t X := by
        obtain ⟨A, hA⟩ := seq ι X
        refine core_arithmetic_eq_of_tendsto_lem_6 (hf κ _ (fun n => (A n).map t) (by simpa only [φ.core_arithmetic_eq_lem_4674] using matrix_tendsto_eq_lem t hA)) ?_
        simp only [ψ.core_arithmetic_eq_lem_4674]
        exact matrix_tendsto_eq_lem t (hf ι X A hA)
      matrix_fld_26 {ι κ _ _} t X := by
        obtain ⟨A, hA⟩ := seq κ X
        refine core_arithmetic_eq_of_tendsto_lem_6 (hf ι _ (fun n => (A n).tensorLiouvilleDef_10 t)
          (by simpa only [φ.matrix_fld_26] using tendsto_eq_of_matrix_lem t hA)) ?_
        simp only [ψ.matrix_fld_26]
        exact tendsto_eq_of_matrix_lem t (hf κ X A hA) }
  refine ⟨χ, ⟨ext, fun ι _ X Y => ?_⟩, fun χ' ⟨ext', scale⟩ => CoreArithmeticNs170.Hom.ext fun ι _ X => ?_⟩
  · obtain ⟨A, hA⟩ := seq ι X
    obtain ⟨B, hB⟩ := seq ι Y
    refine tendsto_nhds_unique (tendsto_eq_lem_432 (hf ι X A hA) (hf ι Y B hB)) ?_
    simpa only [h] using tendsto_eq_lem c (tendsto_eq_lem_432 hA hB)
  · obtain ⟨A, hA⟩ := seq ι X
    refine core_arithmetic_eq_of_tendsto_lem_6 ?_ (hf ι X A hA)
    simpa only [tendsto_iff_lem_6, ← ext', scale, ← mul_add, mul_zero] using tendsto_eq_lem c (tendsto_iff_lem_6.1 hA)
end Extend

end PlacedTensorLiouville.MatrixLinearNs938
