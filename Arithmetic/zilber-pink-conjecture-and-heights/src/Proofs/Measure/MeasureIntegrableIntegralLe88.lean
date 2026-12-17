module
public import Proofs.Matrix.MatrixIdealAlgHom
public import Proofs.Integration.IntegralIdealRingHom
public import Proofs.Matrix.MatrixDetSubmoduleEq24
public import Proofs.General.NnrealEq17
public import Proofs.Matrix.MatrixIdealAlgHomLe
public import Proofs.Matrix.MatrixDetIdealEq2
public import Proofs.Measure.MeasureIntegrableIntegral112
public import Proofs.Measure.MeasurableMeasureIntegrable129

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

namespace AuxNs281
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : AuxNs281 𝔽 O M P 𝔓)

theorem indicator_sum_le_lem {ι : O →+* aux_sym_7243 P} {aux_sym_5292 : aux_sym_3844.{0} (aux_sym_7243 P)} (Z : aux_sym_5890 B ι aux_sym_5292) {k : ℕ}
    (D : AuxStruct29 M k) (u : O) {q : ℕ} (hq : 1 ≤ q) (R : ℕ) (a : ℝ) :
    ∑ i : Fin q, B.iInfDef_5 (D.aux_sym_228.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) ≤
      2 * q ^ 2 * (Set.Ioc (-(D.aux_sym_5734 : ℝ)) D.aux_sym_5734).indicator 1 a +
        2 * R * Z.aux_sym_61 (D.aux_sym_228.step a) ((ι u : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) q := by
  have : Infinite 𝔽 := Infinite.of_injective (Nat.cast : ℕ → 𝔽) Nat.cast_injective
  have hE : (2 * (R : ℝ)) = ((2 * R : ℕ) : ℝ) := by push_cast; ring
  by_cases ha : a ∈ Set.Ioc (-(D.aux_sym_5734 : ℝ)) D.aux_sym_5734
  · rw [Set.indicator_of_mem ha, hE]
    have h := B.sum_le_lem_47 Z (D.aux_sym_228.deg a) u hq (2 * R)
    push_cast at h ⊢
    have hr := aux_le_lem_4423 B.aux_sym_1852 (D.aux_sym_228.step a)
    have aux_sym_5010 : (0 : ℝ) ≤ 2 * q ^ 2 := by positivity
    simp only [Pi.one_apply, mul_one]
    nlinarith
  · rw [Set.indicator_of_notMem ha, mul_zero, zero_add]
    have h_step_26621 := Z.aux_lem_29087 (D.aux_sym_228.deg a) ((ι u : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) q
    have hsum : ∑ i : Fin q, B.iInfDef_5 (D.aux_sym_228.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) = 0 := by
      rcases le_or_gt a (-(D.aux_sym_5734 : ℝ)) with h1 | h1
      · rw [aux_eq_lem_8242 D h1]
        exact Finset.sum_eq_zero fun i _ => B.aux_eq_zero_lem_1446 _ _
      · have h2 : (D.aux_sym_5734 : ℝ) < a := by
          by_contra h3
          exact ha ⟨h1, not_lt.1 h3⟩
        rw [aux_eq_lem_16571 D h2]
        exact Finset.sum_eq_zero fun i _ => B.aux_eq_zero_lem_43 _ _
    rw [hsum]
    positivity

theorem integral_le_lem_25 {ι : O →+* aux_sym_7243 P} {aux_sym_5292 : aux_sym_3844.{0} (aux_sym_7243 P)} (Z : aux_sym_5890 B ι aux_sym_5292) {k : ℕ}
    (D : AuxStruct29 M k) (u : O) {q : ℕ} (hq : 1 ≤ q) (R : ℕ) :
    ∃ i : Fin q, ∫ a, B.iInfDef_5 (D.aux_sym_228.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) ≤
      (4 * q ^ 2 * D.aux_sym_5734 + 2 * R * Z.aux_sym_83 D.aux_sym_228 ((ι u : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) q) / q := by
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast hq
  have hint : ∀ i : Fin q, Integrable fun a =>
      B.iInfDef_5 (D.aux_sym_228.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) :=
    fun i => B.measure_integrable_lem_2 D.aux_sym_228 _ _
  have h_step_7201 : Integrable ((Set.Ioc (-(D.aux_sym_5734 : ℝ)) D.aux_sym_5734).indicator (1 : ℝ → ℝ)) :=
    (continuous_one.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hind : Integrable fun a : ℝ => 2 * (q : ℝ) ^ 2 * (Set.Ioc (-(D.aux_sym_5734 : ℝ)) D.aux_sym_5734).indicator 1 a :=
    h_step_7201.const_mul _
  have h_step_26621 : Integrable fun a : ℝ =>
      2 * (R : ℝ) * Z.aux_sym_61 (D.aux_sym_228.step a) ((ι u : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) q :=
    (Z.measure_integrable_lem_4 D.aux_sym_228 _ _).const_mul _
  have hsum : ∑ i : Fin q, ∫ a, B.iInfDef_5 (D.aux_sym_228.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) ≤
      4 * q ^ 2 * D.aux_sym_5734 + 2 * R * Z.aux_sym_83 D.aux_sym_228 ((ι u : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) q := by
    rw [← integral_finsetSum _ fun i _ => hint i]
    calc ∫ a, ∑ i : Fin q, B.iInfDef_5 (D.aux_sym_228.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ))
        ≤ ∫ a, (2 * (q : ℝ) ^ 2 * (Set.Ioc (-(D.aux_sym_5734 : ℝ)) D.aux_sym_5734).indicator 1 a +
            2 * R * Z.aux_sym_61 (D.aux_sym_228.step a) ((ι u : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) q) :=
          integral_mono (integrable_finsetSum _ fun i _ => hint i) (hind.add h_step_26621)
            fun a => B.indicator_sum_le_lem Z D u hq R a
      _ = 4 * q ^ 2 * D.aux_sym_5734 + 2 * R * Z.aux_sym_83 D.aux_sym_228 ((ι u : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) q := by
          rw [integral_add hind h_step_26621, integral_const_mul, integral_const_mul,
            integral_indicator_one measurableSet_Ioc,
            Real.volume_real_Ioc_of_le (by have : (0 : ℝ) ≤ D.aux_sym_5734 := Nat.cast_nonneg _; linarith),
            aux_sym_5890.aux_sym_83]
          ring
  have aux_sym_8036 : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le aux_sym_8036 (f := fun i : Fin q =>
      ∫ a, B.iInfDef_5 (D.aux_sym_228.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)))
    (g := fun _ => (4 * q ^ 2 * D.aux_sym_5734 + 2 * R * Z.aux_sym_83 D.aux_sym_228 ((ι u : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) q) / q) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ aux_sym_2439.ne']
      exact hsum)
  exact ⟨i, hi⟩

end AuxNs281
end aux_sym_9833.Field
