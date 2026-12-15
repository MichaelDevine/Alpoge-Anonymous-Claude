module

public import Proofs.ArtinGalois.ArtinGaloisNs776Spec
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart13

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214.ArtinGaloisNs776
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : SchemesCurvesNs564 L}

theorem sum_exists_lem_14 {A B : towerBound → Prop} (h : ∀ o, A o → B o) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B :=
  measureReal_mono fun o ho => h o ho

theorem sum_exists_lem_282 {ι : Type} [Fintype ι] (A : ι → towerBound → Prop) :
    card_abs_prod_le_lem (fun o => ∃ i ∈ (Finset.univ : Finset ι), A i o) ≤ ∑ i ∈ (Finset.univ : Finset ι), card_abs_prod_le_lem (A i) := by
  have e : {o | ∃ i ∈ (Finset.univ : Finset ι), A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by
    ext; simp
  unfold card_abs_prod_le_lem
  rw [e]
  exact measureReal_biUnion_finset_le _ _

theorem artin_galois_le_of_zmod_lem_4 {q : ℕ} [NeZero q] {Y : towerBound → ZMod q} (hY : MatrixLinearNs1134 Y) (M : ℕ) :
    card_abs_prod_le_lem (fun o => q ≤ (Y o).val + M) ≤ (M : ℝ) / q := by
  classical
  rw [CombinatoricsGraphNs104.convex_measure_eq_lem_1192 hY (fun x : ZMod q => q ≤ x.val + M)]
  unfold ComplexAnalyticNs196.card_abs_prod_le_lem
  rw [ZMod.card]
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  apply div_le_div_of_nonneg_right _ hq.le
  have hc : (Finset.univ.filter fun x : ZMod q => q ≤ x.val + M).card ≤ (Finset.Ico (q - M) q).card := by
    apply Finset.card_le_card_of_injOn (fun x : ZMod q => x.val)
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨by omega, ZMod.val_lt x⟩
    · intro x _ y _ h
      exact ZMod.val_injective q h
  rw [Nat.card_Ico] at hc
  have hc' : (Finset.univ.filter fun x : ZMod q => q ≤ x.val + M).card ≤ M := hc.trans (by omega)
  convert (Nat.cast_le (α := ℝ)).2 hc'

theorem artin_galois_eq_lem_3166 (F : E.ArtinGaloisNs662) {k : ℕ} (hk : k < F.r) (c : E.w.D) :
    MatrixLinearNs1134 (fun o => F.X.X k o c) := by
  have hk' : k ≤ F.S.r := by rw [F.r_eq]; exact hk.le
  have h := F.X.matrix_linear_eq_of_zmod_lem_106 k hk'
  have h2 := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h)
  have h3 := ((convex_measure_iff_lem_316 (E := fun (i : Fin (F.S.r + 1 - k)) (o : towerBound) => F.X.X (k + i) o)).1 h2).1
    ⟨0, by omega⟩
  have h5 : MatrixLinearNs1134 (F.X.X k) := h3
  exact ((convex_measure_iff_lem_316 (E := fun (j : E.w.D) (o : towerBound) => F.X.X k o j)).1 h5).1 c

theorem polynomial_rings_ne_zero_of_card_lem (F : E.ArtinGaloisNs662) {k : ℕ} (hk : k < F.r)
    (h4 : 4 * (Fintype.card E.w.D : ℝ) * E.w.artinGaloisDef_1328 ^ 3 * (F.S.P : ℝ) * F.S.N (k + 1) ≤ E.sc.τ * F.S.N k) :
    card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 (F.X.X' k) o ≠ E.w.artinGaloisDef_1058 1 (F.X.X k) o + (F.S.P : 𝓞 L) * E.w.artinGaloisDef_1058 1 (F.X.X (k + 1)) o) ≤
      E.sc.τ / 4 := by
  classical
  set M : ℕ := F.S.P * F.S.N (k + 1) with h_step_hyp_22732
  have hsub : ∀ o, E.w.artinGaloisDef_1058 1 (F.X.X' k) o ≠
      E.w.artinGaloisDef_1058 1 (F.X.X k) o + (F.S.P : 𝓞 L) * E.w.artinGaloisDef_1058 1 (F.X.X (k + 1)) o →
      ∃ c ∈ (Finset.univ : Finset E.w.D), F.S.N k ≤ (F.X.X k o c).val + M := by
    intro o ho
    by_contra hc
    push Not at hc
    apply ho
    have zmodDef_48 : ∀ c, ((F.X.X' k o c).val : ℤ) =
        ((F.X.X k o c).val : ℤ) + (F.S.P : ℤ) * ((F.X.X (k + 1) o c).val : ℤ) := by
      intro c
      have h1 := hc c (Finset.mem_univ c)
      have h2 : (F.X.X (k + 1) o c).val < F.S.N (k + 1) := ZMod.val_lt _
      have h3 : (F.X.X k o c).val + F.S.P * (F.X.X (k + 1) o c).val < F.S.N k := by
        have : F.S.P * (F.X.X (k + 1) o c).val ≤ M := Nat.mul_le_mul_left _ h2.le
        omega
      have e : F.X.X' k o c =
          (((F.X.X k o c).val + F.S.P * (F.X.X (k + 1) o c).val : ℕ) : ZMod (F.S.N k)) := by
        simp only [Local2.CoreArithmeticNs3248.CoreArithmeticNs2822.X']
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt h3]
      push_cast
      ring
    simp only [AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.artinGaloisDef_1058, AnalyticZeroFree.Field.core_arithmetic_iff_lem_206, zmodDef_48, add_smul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  have hN : (0 : ℝ) < F.S.N k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  calc card_abs_prod_le_lem _ ≤ card_abs_prod_le_lem (fun o => ∃ c ∈ (Finset.univ : Finset E.w.D), F.S.N k ≤ (F.X.X k o c).val + M) :=
        sum_exists_lem_14 hsub
    _ ≤ ∑ c ∈ (Finset.univ : Finset E.w.D), card_abs_prod_le_lem (fun o => F.S.N k ≤ (F.X.X k o c).val + M) :=
        sum_exists_lem_282 _
    _ ≤ ∑ _c ∈ (Finset.univ : Finset E.w.D), ((M : ℝ) / F.S.N k) :=
        Finset.sum_le_sum fun c _ => artin_galois_le_of_zmod_lem_4 (artin_galois_eq_lem_3166 F hk c) M
    _ = Fintype.card E.w.D * (M : ℝ) / F.S.N k := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
    _ ≤ E.sc.τ / 4 := by
        rw [div_le_div_iff₀ hN (by norm_num)]
        have hM : (M : ℝ) = (F.S.P : ℝ) * F.S.N (k + 1) := by rw [h_step_hyp_22732]; push_cast; ring
        rw [hM]
        have hPN : 0 ≤ (F.S.P : ℝ) * F.S.N (k + 1) := by positivity
        rcases Nat.eq_zero_or_pos (Fintype.card E.w.D) with h0 | h0
        · rw [h0] at h4 ⊢
          push_cast at h4 ⊢
          nlinarith
        · have hd : (1 : ℝ) ≤ Fintype.card E.w.D := by exact_mod_cast h0
          have hc : 1 ≤ E.w.artinGaloisDef_1328 := hd.trans E.w.finrank_card_le_lem_22
          have hc3 : 1 ≤ E.w.artinGaloisDef_1328 ^ 3 := one_le_pow₀ hc
          nlinarith [mul_le_mul_of_nonneg_left hc3
            (by positivity : (0 : ℝ) ≤ Fintype.card E.w.D * ((F.S.P : ℝ) * F.S.N (k + 1)))]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214.ArtinGaloisNs776

end
