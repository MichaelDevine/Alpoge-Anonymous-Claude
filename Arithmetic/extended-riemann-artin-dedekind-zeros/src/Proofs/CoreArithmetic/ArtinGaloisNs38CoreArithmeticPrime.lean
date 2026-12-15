module

public import Proofs.CoreArithmetic.ArtinGaloisNs38CoreArithmeticZmod
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureIff
public import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyArtinGalois72
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart10
public import Proofs.ConvexMeasure.ConvexMeasureNs402ConvexMeasure1502
public import Proofs.ConvexMeasure.AnalyticZeroFreeFieldConvexMeasureEq
public import Proofs.CombinatoricsGraph.CoreArithmeticNs2200CombinatoricsGraphNs282Part2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

open Classical in
theorem core_arithmetic_prop_of_prime_zmod_lem_20 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} (hn : 1 ≤ n)
    (hrp : r < (P : ℕ)) {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅] {Z : towerBound → 𝔅 → Fin (r + 1) → ZMod ((P : ℕ) ^ n)}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {a : ℝ≥0} (ha : 0 < a) (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, AnalyticZeroFree.ConvexMeasureNs1910 n (b β))
    (hc : ∀ β, AnalyticZeroFree.ConvexMeasureNs1910 n (c β)) (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ matrix_linear_eq_lem_80 (P : ℕ) ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F)
    (hz : ∀ v : Fin 3, z ((((v.val + 1 : ℕ) : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) =
      w.ideal_mem_of_mvpoly_poly_lem P n (fun x : 𝔅 × Fin (r + 1) => (a • coreArithmeticDef_1914 r (b x.1) (c x.1)) x.2)
        fun x ω => sumDef_528 (((v.val + 1 : ℕ) : ℤ) : ZMod ((P : ℕ) ^ n)) (Z ω x.1) x.2) (s : ℤ) :
    convexMeasureDef_844 (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((v.val + 1 : ℕ) : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) z
        (((s : PrimeZmodPrimeStruct P)) : OnePoint (PrimeZmodPrimeStruct P)) =
      w.ideal_mem_of_mvpoly_poly_lem P n (fun x : 𝔅 × Fin (r + 1) => ((3 * a) • zmodDef_240 r a (b x.1) (c x.1)) x.2)
        fun x ω => sumDef_528 ((s : ℤ) : ZMod ((P : ℕ) ^ n)) (Z ω x.1) x.2 := by
  haveI := (w.core P).dense
  set S := w.sys P h7 with hS
  set cc : Fin 3 → ℤ := fun v => ((v.val + 1 : ℕ) : ℤ) with hcc
  have h_eq_hyp_1636 : 3 < (P : ℕ) := by omega
  have zmodDef_48 : ∀ v : Fin 3, ((cc v : ℤ) : ZMod (P : ℕ)).val = v.val + 1 := fun v => by
    simp only [hcc, Int.cast_natCast]
    exact ZMod.val_natCast_of_lt (by omega)
  have h_step_hyp_54798 : Function.Injective fun v => ((cc v : ℤ) : ZMod (P : ℕ)) := fun i j h => by
    have := congrArg ZMod.val h
    simp only [zmodDef_48] at this
    exact Fin.ext (by omega)
  have h_le_hyp_15204 : Function.Injective fun v => ((cc v : ℤ) : AlgebraicClosure (ZMod (P : ℕ))) := fun i j h => by
    apply h_step_hyp_54798
    apply (algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))).injective
    simpa [map_intCast] using h
  set X : ℤ → (w.core P).W'.M.F := fun t =>
    core_arithmetic_prop_lem_1546 Finset.univ fun β => zmodZmodDef_46 S n (a • coreArithmeticDef_1914 r (b β) (c β)) (fun ω => Z ω β) t with hX
  have h_eq_hyp_6500 : ∀ v : Fin 3, z ((((v.val + 1 : ℕ) : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) = (w.core P).convexMeasureDef_4 (X (cc v)) := by
    intro v
    rw [hz v]
    exact ConvexMeasureNs402.zmod_eq_of_prime_lem_74 w P h7 IsConvexMeasureExistsPred82 _ (fun β => ConvexMeasureNs402.convex_measure_prop_lem_1502 a (hb β) (hc β)) (cc v)
  have h1 : convexMeasureDef_844 (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((v.val + 1 : ℕ) : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)))
      z (((s : PrimeZmodPrimeStruct P)) : OnePoint (PrimeZmodPrimeStruct P)) = PlacedTensorLiouville.MatrixLinearNs370.IsConvexMeasureExistsPred82 (P : ℕ) cc (fun v => (w.core P).convexMeasureDef_4 (X (cc v))) s := by
    unfold PlacedTensorLiouville.MatrixLinearNs370.IsConvexMeasureExistsPred82
    apply convex_measure_eq_zero_lem_892
    intro u hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
    have hex : ∃ i', ((cc i' : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) = ((((i.val + 1 : ℕ) : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) :=
      ⟨i, rfl⟩
    rw [dif_pos hex, h_eq_hyp_6500 i]
    have hi : hex.choose = i := h_le_hyp_15204 (OnePoint.coe_injective hex.choose_spec)
    rw [hi]
  have h2 := AnalyticZeroFree.convex_measure_eq_of_inj_zmod_lem_4 (w.core P) cc h_le_hyp_15204 (fun v => X (cc v)) s
  have h_eq_hyp_5920 : PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.convexMeasureDef_14 (P : ℕ) cc = {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} := by
    ext u
    simp only [PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.convexMeasureDef_14, PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.coreArithmeticDef_22, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_succ, Fin.exists_fin_zero, hcc]
    norm_num
    tauto
  have h3 : PlacedTensorLiouville.MatrixLinearNs370.IsConvexMeasureExistsPred82 (P : ℕ) cc (fun v => X (cc v)) s =
      zmodDef_6 (P : ℕ) {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} (fun v => X (zmodDef_388 v))
        (OnePoint.some (s : ZMod (P : ℕ))) := by
    rw [PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.combinatorics_graph_eq_of_zmod_lem_4 (w := fun v => X (zmodDef_388 v)) (fun i => ?_) s, h_eq_hyp_5920]
    all_goals first
      | rfl
      | (show X (zmodDef_388 (((cc i : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) = X (cc i)
         congr 1
         change (((cc i : ℤ) : ZMod (P : ℕ)).val : ℤ) = cc i
         rw [zmodDef_48 i])
  have h4 := core_arithmetic_prop_of_zmod_lem_70 S w.matrix_linear_mem_lem_64 hn h_eq_hyp_1636 hrp IsConvexMeasureExistsPred82 ha b c hb hc hb01 hbs hcb s
  rw [h1, ← h2, h3, h4]
  exact (ConvexMeasureNs402.zmod_eq_of_prime_lem_74 w P h7 IsConvexMeasureExistsPred82 _
    (fun β => ConvexMeasureNs402.convex_measure_prop_lem_1370 ha (hb β) (hc β) (hb01 β) fun j μ h => ⟨(hbs β j μ h).2.1, (hbs β j μ h).2.2⟩) s).symm

end ArtinDedekindLSeries.ArtinGaloisNs38
