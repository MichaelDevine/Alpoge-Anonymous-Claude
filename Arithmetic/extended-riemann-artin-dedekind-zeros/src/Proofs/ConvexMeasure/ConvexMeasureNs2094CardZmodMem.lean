module

public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2094

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188

theorem card_zmod_mem_lem_6 {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} [NeZero n] (i : σ) (s : Finset (ZMod n)) :
    (Finset.univ.filter fun a : σ → ZMod n => a i ∈ s).card * n = s.card * Fintype.card (σ → ZMod n) := by
  have h1 : (Finset.univ.filter fun a : σ → ZMod n => a i ∈ s).card =
      s.card * Fintype.card ({j // j ≠ i} → ZMod n) := by
    rw [← Fintype.card_subtype,
      Fintype.card_congr ((Equiv.funSplitAt i (ZMod n)).subtypeEquiv (p := fun a => a i ∈ s)
        (q := fun p => p.1 ∈ s) (fun a => Iff.rfl)),
      Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x => x ∈ s)), Fintype.card_prod]
    simp
  have h2 : Fintype.card (σ → ZMod n) = n * Fintype.card ({j // j ≠ i} → ZMod n) := by
    rw [Fintype.card_congr (Equiv.funSplitAt i (ZMod n)), Fintype.card_prod, ZMod.card]
  rw [h1, h2]
  ring

theorem card_zmod_le_lem_18 {n : ℕ} [NeZero n] (v : ℕ) :
    (Finset.univ.filter fun x : ZMod n => n ≤ x.val + v).card ≤ v := by
  calc (Finset.univ.filter fun x : ZMod n => n ≤ x.val + v).card ≤ (Finset.Ico (n - v) n).card := by
        apply Finset.card_le_card_of_injOn (fun x : ZMod n => x.val)
        · intro x hx
          simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_coe] at hx
          have := ZMod.val_lt x
          simp only [Finset.coe_Ico, Set.mem_Ico, Finset.mem_Ico, Finset.mem_coe]
          omega
        · intro x _ y _ h
          exact ZMod.val_injective n h
    _ = n - (n - v) := Nat.card_Ico _ _
    _ ≤ v := by omega

theorem convex_measure_eq_of_zmod_lem_518 {σ : Type} {Q artinGaloisDef_686 q₂ : ℕ} [NeZero Q] [NeZero artinGaloisDef_686] [NeZero q₂]
    (x : σ → ZMod Q) (a : σ → ZMod artinGaloisDef_686) (b : σ → ZMod q₂) (h : ∀ i, (a i).val + (b i).val < artinGaloisDef_686) :
    IsZmodZmodEqPred20 (IsZmodZmodEqPred20 x a) b = IsZmodZmodEqPred20 x (IsZmodZmodEqPred20 a b) := by
  funext i
  have hi := h i
  have hbv : (((b i).val : ℕ) : ZMod artinGaloisDef_686).val = (b i).val := ZMod.val_cast_of_lt (by omega)
  simp only [IsZmodZmodEqPred20]
  rw [ZMod.val_add, hbv, Nat.mod_eq_of_lt hi]
  push_cast
  ring

theorem card_ne_lem_32 {σ : Type} [Fintype σ] [DecidableEq σ] {Q artinGaloisDef_686 q₂ : ℕ} [NeZero Q] [NeZero artinGaloisDef_686] [NeZero q₂] {t : ℝ}
    (ht : (q₂ : ℝ) ≤ t * artinGaloisDef_686) :
    ((Finset.univ.filter fun p : (CoreArithmeticNs2200.Box fun _ : σ => Q) × (CoreArithmeticNs2200.Box fun _ : σ => artinGaloisDef_686) ×
        (CoreArithmeticNs2200.Box fun _ : σ => q₂) => IsZmodZmodEqPred20 (IsZmodZmodEqPred20 p.1 p.2.1) p.2.2 ≠ IsZmodZmodEqPred20 p.1 (IsZmodZmodEqPred20 p.2.1 p.2.2)).card : ℝ) ≤
      (Fintype.card σ * t) * (Fintype.card (CoreArithmeticNs2200.Box fun _ : σ => Q) * Fintype.card (CoreArithmeticNs2200.Box fun _ : σ => artinGaloisDef_686) *
        Fintype.card (CoreArithmeticNs2200.Box fun _ : σ => q₂)) := by
  set MvpolyPolyIdealStruct154 := Fintype.card (CoreArithmeticNs2200.Box fun _ : σ => Q)
  set ComplexAnalyticNs172 := Fintype.card (CoreArithmeticNs2200.Box fun _ : σ => artinGaloisDef_686)
  set N2 := Fintype.card (CoreArithmeticNs2200.Box fun _ : σ => q₂)
  have h_integrable_hyp_114 : ∀ i : σ, (Finset.univ.filter fun p : (CoreArithmeticNs2200.Box fun _ : σ => Q) × (CoreArithmeticNs2200.Box fun _ : σ => artinGaloisDef_686) ×
      (CoreArithmeticNs2200.Box fun _ : σ => q₂) => artinGaloisDef_686 ≤ (p.2.1 i).val + (p.2.2 i).val).card * artinGaloisDef_686 ≤ q₂ * (MvpolyPolyIdealStruct154 * ComplexAnalyticNs172 * N2) := by
    intro i
    have hinner : ∀ b : CoreArithmeticNs2200.Box fun _ : σ => q₂,
        (Finset.univ.filter fun a : CoreArithmeticNs2200.Box (fun _ : σ => artinGaloisDef_686) => artinGaloisDef_686 ≤ (a i).val + (b i).val).card * artinGaloisDef_686 ≤
          q₂ * ComplexAnalyticNs172 := by
      intro b
      have hs := card_zmod_le_lem_18 (n := artinGaloisDef_686) (b i).val
      have hb : (b i).val < q₂ := ZMod.val_lt _
      have h1 := card_zmod_mem_lem_6 (σ := σ) (n := artinGaloisDef_686) i (Finset.univ.filter fun x : ZMod artinGaloisDef_686 => artinGaloisDef_686 ≤ x.val + (b i).val)
      have heq : (Finset.univ.filter fun a : CoreArithmeticNs2200.Box (fun _ : σ => artinGaloisDef_686) => artinGaloisDef_686 ≤ (a i).val + (b i).val) =
          Finset.univ.filter fun a : σ → ZMod artinGaloisDef_686 =>
            a i ∈ Finset.univ.filter fun x : ZMod artinGaloisDef_686 => artinGaloisDef_686 ≤ x.val + (b i).val := by
        ext a
        simp
      rw [heq, h1]
      exact Nat.mul_le_mul_right _ (hs.trans hb.le)
    have mvpoly_poly_tot_deg_le_lem_206 : (Finset.univ.filter fun p : (CoreArithmeticNs2200.Box fun _ : σ => Q) × (CoreArithmeticNs2200.Box fun _ : σ => artinGaloisDef_686) ×
        (CoreArithmeticNs2200.Box fun _ : σ => q₂) => artinGaloisDef_686 ≤ (p.2.1 i).val + (p.2.2 i).val) =
        (Finset.univ : Finset (CoreArithmeticNs2200.Box fun _ : σ => Q)) ×ˢ
          (Finset.univ.filter fun r : (CoreArithmeticNs2200.Box fun _ : σ => artinGaloisDef_686) × (CoreArithmeticNs2200.Box fun _ : σ => q₂) =>
            artinGaloisDef_686 ≤ (r.1 i).val + (r.2 i).val) := by
      ext p
      simp
    have hsum : (Finset.univ.filter fun r : (CoreArithmeticNs2200.Box fun _ : σ => artinGaloisDef_686) × (CoreArithmeticNs2200.Box fun _ : σ => q₂) =>
        artinGaloisDef_686 ≤ (r.1 i).val + (r.2 i).val).card =
        ∑ b : CoreArithmeticNs2200.Box (fun _ : σ => q₂),
          (Finset.univ.filter fun a : CoreArithmeticNs2200.Box (fun _ : σ => artinGaloisDef_686) => artinGaloisDef_686 ≤ (a i).val + (b i).val).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.card_filter]
    rw [mvpoly_poly_tot_deg_le_lem_206, Finset.card_product, Finset.card_univ, hsum, mul_assoc, Finset.sum_mul]
    calc MvpolyPolyIdealStruct154 * ∑ b : CoreArithmeticNs2200.Box (fun _ : σ => q₂),
          (Finset.univ.filter fun a : CoreArithmeticNs2200.Box (fun _ : σ => artinGaloisDef_686) => artinGaloisDef_686 ≤ (a i).val + (b i).val).card * artinGaloisDef_686 ≤
        MvpolyPolyIdealStruct154 * ∑ _b : CoreArithmeticNs2200.Box (fun _ : σ => q₂), q₂ * ComplexAnalyticNs172 :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun b _ => hinner b)
      _ = q₂ * (MvpolyPolyIdealStruct154 * ComplexAnalyticNs172 * N2) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        ring
  have hsub : (Finset.univ.filter fun p : (CoreArithmeticNs2200.Box fun _ : σ => Q) × (CoreArithmeticNs2200.Box fun _ : σ => artinGaloisDef_686) ×
      (CoreArithmeticNs2200.Box fun _ : σ => q₂) => IsZmodZmodEqPred20 (IsZmodZmodEqPred20 p.1 p.2.1) p.2.2 ≠ IsZmodZmodEqPred20 p.1 (IsZmodZmodEqPred20 p.2.1 p.2.2)) ⊆
      Finset.univ.biUnion fun i : σ => Finset.univ.filter fun p : (CoreArithmeticNs2200.Box fun _ : σ => Q) ×
        (CoreArithmeticNs2200.Box fun _ : σ => artinGaloisDef_686) × (CoreArithmeticNs2200.Box fun _ : σ => q₂) => artinGaloisDef_686 ≤ (p.2.1 i).val + (p.2.2 i).val := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    by_contra coeff_ne_zero_of_val_lem
    push_neg at coeff_ne_zero_of_val_lem
    exact hp (convex_measure_eq_of_zmod_lem_518 p.1 p.2.1 p.2.2 coeff_ne_zero_of_val_lem)
  have h_step_hyp_56282 : (0 : ℝ) < artinGaloisDef_686 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne artinGaloisDef_686)
  have hN : (0 : ℝ) ≤ (MvpolyPolyIdealStruct154 * ComplexAnalyticNs172 * N2 : ℕ) := Nat.cast_nonneg _
  have hWr : ∀ i : σ, ((Finset.univ.filter fun p : (CoreArithmeticNs2200.Box fun _ : σ => Q) × (CoreArithmeticNs2200.Box fun _ : σ => artinGaloisDef_686) ×
      (CoreArithmeticNs2200.Box fun _ : σ => q₂) => artinGaloisDef_686 ≤ (p.2.1 i).val + (p.2.2 i).val).card : ℝ) ≤
        t * (MvpolyPolyIdealStruct154 * ComplexAnalyticNs172 * N2 : ℕ) := by
    intro i
    have h := h_integrable_hyp_114 i
    have hr : (((Finset.univ.filter fun p : (CoreArithmeticNs2200.Box fun _ : σ => Q) × (CoreArithmeticNs2200.Box fun _ : σ => artinGaloisDef_686) ×
        (CoreArithmeticNs2200.Box fun _ : σ => q₂) => artinGaloisDef_686 ≤ (p.2.1 i).val + (p.2.2 i).val).card : ℕ) : ℝ) * artinGaloisDef_686 ≤
          (q₂ : ℝ) * (MvpolyPolyIdealStruct154 * ComplexAnalyticNs172 * N2 : ℕ) := by exact_mod_cast h
    refine le_of_mul_le_mul_right ?_ h_step_hyp_56282
    calc _ ≤ (q₂ : ℝ) * (MvpolyPolyIdealStruct154 * ComplexAnalyticNs172 * N2 : ℕ) := hr
      _ ≤ (t * artinGaloisDef_686) * (MvpolyPolyIdealStruct154 * ComplexAnalyticNs172 * N2 : ℕ) := mul_le_mul_of_nonneg_right ht hN
      _ = t * (MvpolyPolyIdealStruct154 * ComplexAnalyticNs172 * N2 : ℕ) * artinGaloisDef_686 := by ring
  calc ((Finset.univ.filter fun p : (CoreArithmeticNs2200.Box fun _ : σ => Q) × (CoreArithmeticNs2200.Box fun _ : σ => artinGaloisDef_686) ×
        (CoreArithmeticNs2200.Box fun _ : σ => q₂) => IsZmodZmodEqPred20 (IsZmodZmodEqPred20 p.1 p.2.1) p.2.2 ≠ IsZmodZmodEqPred20 p.1 (IsZmodZmodEqPred20 p.2.1 p.2.2)).card : ℝ)
      ≤ ((∑ i : σ, (Finset.univ.filter fun p : (CoreArithmeticNs2200.Box fun _ : σ => Q) × (CoreArithmeticNs2200.Box fun _ : σ => artinGaloisDef_686) ×
          (CoreArithmeticNs2200.Box fun _ : σ => q₂) => artinGaloisDef_686 ≤ (p.2.1 i).val + (p.2.2 i).val).card : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _i : σ, t * (MvpolyPolyIdealStruct154 * ComplexAnalyticNs172 * N2 : ℕ) := by
        push_cast
        exact Finset.sum_le_sum fun i _ => by exact_mod_cast hWr i
    _ = (Fintype.card σ * t) * (MvpolyPolyIdealStruct154 * ComplexAnalyticNs172 * N2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        push_cast
        ring

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2094
