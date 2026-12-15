module
public import Proofs.ConvexMeasure.ConvexMeasureNs1488ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs402ConvexMeasure1502
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ConvexMeasureNs1312ConvexMeasureSurj
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmetic3990
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.MatrixLinear.ConvexMeasureFrameNsProductsZmodMem34Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs576

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ArtinGaloisNs38 ArtinDedekindLSeries.ConvexMeasureNs1488

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}

theorem convex_measure_eq_of_card_zmod_lem (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) {𝔅 : Type}
    [Fintype 𝔅] [DecidableEq 𝔅] (L : 𝔅 → ConvexMeasureStruct52 p n) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3)
    (ℓ : OnePoint (ZMod p) → Node2) (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v)
    (hhi : ∀ b j μ, μ ∉ IsAbsLePred30 (L b).a → (L b).b j μ = 0 ∧ (L b).c j μ = 0)
    {E : towerBound → 𝔅 × Fin (r + 1) → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) (s : Node2) :
    dist (zmodDef_6 p N (fun v => core_arithmetic_prop_lem_1546 Finset.univ fun b =>
        IsAbsZmodPropPred8 S n ((L b).a • coreArithmeticDef_1914 r (L b).b (L b).c) (fun o l => E o (b, l)) (ℓ v)) (s.IsSubmoduleIffPred p))
      (core_arithmetic_prop_lem_1546 Finset.univ fun b => IsAbsZmodPropPred8 S n (convexMeasureDef_196 r (L b).a (L b).b (L b).c) (fun o l => E o (b, l)) s) ≤
      (Fintype.card 𝔅 : ℝ) * Real.sqrt (core_arithmetic_le_lem_5138 p r n) := by
  classical
  have hX : ∀ b, IsConvexMeasureEqPred56 n ((L b).a • coreArithmeticDef_1914 r (L b).b (L b).c) := fun b => by
    have hb : AnalyticZeroFree.ConvexMeasureNs1910 n (L b).b := by
      obtain ⟨hm, hB, ha, hz⟩ := (L b).val_fld_794
      exact ⟨hm, hB, ha, fun m hm' => hz m ((L b).prop_fld_1900.trans hm')⟩
    have hc : AnalyticZeroFree.ConvexMeasureNs1910 n (L b).c := by
      obtain ⟨hm, hB, ha, hz⟩ := (L b).val_fld_3512
      exact ⟨hm, hB, ha, fun m hm' => hz m ((L b).prop_fld_1900.trans hm')⟩
    exact ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs402.convex_measure_prop_lem_1502 (L b).a hb hc
  have h_le_hyp_776 : ∀ b, MatrixLinearNs1134 (fun o (i : Fin (r + 1)) => E o (b, i)) := fun b => by
    let φ : (𝔅 × Fin (r + 1) → ZMod (p ^ n)) →+ (Fin (r + 1) → ZMod (p ^ n)) :=
      { toFun := fun x i => x (b, i)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hφ : Function.Surjective φ := fun y => ⟨fun x => if x.1 = b then y x.2 else 0, by
      funext i
      simp [φ]⟩
    exact ArtinDedekindLSeries.PolynomialRingsNs52.convex_measure_eq_lem_5558 (ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1312.convex_measure_prop_of_surj_lem φ hφ) E hE
  have h_lt_hyp_2190 := ((convex_measure_iff_lem_316 (E := fun x o => E o x)).1 hE).2
  have key : ∀ l : List 𝔅, l.Nodup →
      dist (zmodDef_6 p N (fun v => (l.map fun b =>
          IsAbsZmodPropPred8 S n ((L b).a • coreArithmeticDef_1914 r (L b).b (L b).c) (fun o i => E o (b, i)) (ℓ v)).foldr (· ⊞₂ ·) 0) (s.IsSubmoduleIffPred p))
        ((l.map fun b => IsAbsZmodPropPred8 S n (convexMeasureDef_196 r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s).foldr (· ⊞₂ ·) 0) ≤
        (l.length : ℝ) * Real.sqrt (core_arithmetic_le_lem_5138 p r n) := by
    intro l
    induction l with
    | nil =>
      intro _
      simp only [List.map_nil, List.foldr_nil, List.length_nil, Nat.cast_zero, zero_mul]
      rw [PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_1662, dist_self]
    | cons b l ih =>
      intro hl
      have hbl : b ∉ l := (List.nodup_cons.1 hl).1
      have ih' := ih (List.nodup_cons.1 hl).2
      set Z' : towerBound → 𝔅 × Fin (r + 1) → ZMod (p ^ n) := fun o x => if x.1 = b then 0 else E o x with hZ'
      have h_step_hyp_11800 : ∀ β ∈ l, ∀ v, ConvexMeasureConeNs2 Z' (IsAbsZmodPropPred8 S n ((L β).a • coreArithmeticDef_1914 r (L β).b (L β).c) (fun o i => E o (β, i)) v) := by
        intro β hβ v
        have coeff_ne_zero_of_val_lem : β ≠ b := fun h => hbl (h ▸ hβ)
        refine ConvexMeasureConeNs2.mono (abs_eq_lem_228 S (hX β) (h_le_hyp_776 β) v) fun o o' h => ?_
        funext i
        have := congrFun h (β, i)
        simpa [hZ', coeff_ne_zero_of_val_lem] using this
      have h_step_hyp_26984 : ∀ (l' : List 𝔅) (g : 𝔅 → W.M.F), (∀ β ∈ l', ConvexMeasureConeNs2 Z' (g β)) →
          ConvexMeasureConeNs2 Z' ((l'.map g).foldr (· ⊞₂ ·) 0) := by
        intro l' g
        induction l' with
        | nil => intro _; exact fun g' _ => convex_measure_eq_zero_lem_972 g'
        | cons β l' ih2 =>
          intro hg
          have h1 := hg β (List.mem_cons_self ..)
          have h2 := ih2 fun γ hγ => hg γ (List.mem_cons_of_mem _ hγ)
          exact fun g' hg' => by
            show g' • (g β ⊞₂ (l'.map g).foldr (· ⊞₂ ·) 0) = g β ⊞₂ (l'.map g).foldr (· ⊞₂ ·) 0
            rw [convex_measure_eq_lem_3814, h1 g' hg', h2 g' hg']
      set y : OnePoint (ZMod p) → W.M.F := fun v => (l.map fun β =>
        IsAbsZmodPropPred8 S n ((L β).a • coreArithmeticDef_1914 r (L β).b (L β).c) (fun o i => E o (β, i)) (ℓ v)).foldr (· ⊞₂ ·) 0 with hy
      have h_step_hyp_2858 : ∀ v ∈ N, ConvexMeasureConeNs2 Z' (y v) := fun v _ => h_step_hyp_26984 l _ fun β hβ => h_step_hyp_11800 β hβ (ℓ v)
      have hind : Indep (fun o (i : Fin (r + 1)) => E o (b, i)) Z' := by
        have hT := AnalyticZeroFree.core_arithmetic_eq_lem_16958 h_lt_hyp_2190
          (A := fun x o => if x.1 = b then E o x else (0 : ZMod (p ^ n)))
          (B := fun x o => if x.1 = b then (0 : ZMod (p ^ n)) else E o x)
          (fun x o o' h => by simp only [h])
          (fun x o o' h => by simp only [h])
          (fun x => by
            by_cases hx : x.1 = b
            · simp only [hx, if_true]
              exact (AnalyticZeroFree.convex_measure_eq_lem_6748 0 (h_lt_hyp_2190.1 x)).symm
            · simp only [hx, if_false]
              exact AnalyticZeroFree.convex_measure_eq_lem_6748 0 (h_lt_hyp_2190.1 x))
        refine hT.mono ?_ ?_
        · intro o o' h
          funext i
          have := congrFun h (b, i)
          simpa using this
        · intro o o' h
          exact h
      have hH := convex_measure_prop_of_card_zmod_lem_28 S hW hn hp hrp (L b) hN ℓ hℓ h_step_hyp_2858 (h_le_hyp_776 b) hind (hhi b) s
      have core_arithmetic_eq_lem_3242 : dist (zmodDef_202 S (L b) r N ℓ y (fun o i => E o (b, i)) s)
          (IsAbsZmodPropPred8 S n (convexMeasureDef_196 r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s ⊞₂ zmodDef_6 p N y (s.IsSubmoduleIffPred p)) ≤
          Real.sqrt (core_arithmetic_le_lem_5138 p r n) := by
        have := Real.abs_le_sqrt hH
        rwa [abs_of_nonneg dist_nonneg] at this
      have has_deriv_eq_lem_62 : dist (IsAbsZmodPropPred8 S n (convexMeasureDef_196 r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s ⊞₂ zmodDef_6 p N y (s.IsSubmoduleIffPred p))
          (IsAbsZmodPropPred8 S n (convexMeasureDef_196 r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s ⊞₂
            (l.map fun β => IsAbsZmodPropPred8 S n (convexMeasureDef_196 r (L β).a (L β).b (L β).c) (fun o i => E o (β, i)) s).foldr (· ⊞₂ ·) 0) ≤
          (l.length : ℝ) * Real.sqrt (core_arithmetic_le_lem_5138 p r n) := by
        refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
        rw [dist_self, zero_add]
        exact ih'
      show dist (zmodDef_202 S (L b) r N ℓ y (fun o i => E o (b, i)) s)
          (IsAbsZmodPropPred8 S n (convexMeasureDef_196 r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s ⊞₂
            (l.map fun β => IsAbsZmodPropPred8 S n (convexMeasureDef_196 r (L β).a (L β).b (L β).c) (fun o i => E o (β, i)) s).foldr (· ⊞₂ ·) 0) ≤
          ((b :: l).length : ℝ) * Real.sqrt (core_arithmetic_le_lem_5138 p r n)
      calc _ ≤ Real.sqrt (core_arithmetic_le_lem_5138 p r n) + (l.length : ℝ) * Real.sqrt (core_arithmetic_le_lem_5138 p r n) :=
            (dist_triangle _ _ _).trans (add_le_add core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62)
        _ = ((b :: l).length : ℝ) * Real.sqrt (core_arithmetic_le_lem_5138 p r n) := by
            rw [List.length_cons, Nat.cast_succ]
            ring
  have h := key (Finset.univ : Finset 𝔅).toList (Finset.nodup_toList _)
  rw [Finset.length_toList, Finset.card_univ] at h
  exact h

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs576
