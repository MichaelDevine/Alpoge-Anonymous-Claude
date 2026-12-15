module
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPrimeZmod10
public import Proofs.ConvexMeasure.AnalyticZeroFreeBoxConvexMeasureLe
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart4
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeConvexMeasureEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeAbsLeZmodPart2
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmetic3990
public import Proofs.CoreArithmetic.AnalyticZeroFreeVarsConvexMeasureEq
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureNe
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs570

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries

theorem coprime_eq_of_prime_inj_lem {σ : Type} [DecidableEq σ] {m : ℕ} {Q : Fin m → Nat.Primes}
    (hQ : Function.Injective Q) (A : Fin m → Finset σ) {j : Fin m} {α : σ} (hα : α ∈ A j) :
    (Q j : ℕ) * (primeProdPrimeDef_2 Q A α / Q j) = primeProdPrimeDef_2 Q A α ∧
      Nat.Coprime (Q j) (primeProdPrimeDef_2 Q A α / Q j) := by
  classical
  have hj : j ∈ Finset.univ.filter (fun i => α ∈ A i) := by simp [hα]
  have hsplit : primeProdPrimeDef_2 Q A α = (Q j : ℕ) * ∏ i ∈ (Finset.univ.filter (fun i => α ∈ A i)).erase j, (Q i : ℕ) := by
    unfold primeProdPrimeDef_2
    exact (Finset.mul_prod_erase _ (fun i => (Q i : ℕ)) hj).symm
  have hpos : 0 < (Q j : ℕ) := (Q j).2.pos
  have log_height_le_lem_26 : primeProdPrimeDef_2 Q A α / Q j = ∏ i ∈ (Finset.univ.filter (fun i => α ∈ A i)).erase j, (Q i : ℕ) := by
    rw [hsplit, Nat.mul_div_cancel_left _ hpos]
  refine ⟨by rw [log_height_le_lem_26, ← hsplit], ?_⟩
  rw [log_height_le_lem_26]
  refine Nat.Coprime.prod_right fun i hi => ?_
  have hij : i ≠ j := Finset.ne_of_mem_erase hi
  exact (Nat.coprime_primes (Q j).2 (Q i).2).2 fun h => hij (hQ (Subtype.ext h.symm))

def zmodDef_100 (q n P D Ω : ℕ) [NeZero q] [NeZero n] (h_step_hyp_61992 : 0 < Ω) (hq : Ω ∣ q) :
    ZMod q × ZMod n → (ZMod P × Fin (q / Ω)) × (Fin Ω × ZMod D) := fun p =>
  (((((p.1.val + p.2.val : ℕ)) : ZMod P), ⟨p.1.val / Ω, Nat.div_lt_div_of_lt_of_dvd hq (ZMod.val_lt p.1)⟩),
    (⟨p.1.val % Ω, Nat.mod_lt _ h_step_hyp_61992⟩, ((p.1.val + p.2.val : ℕ) : ZMod D)))

theorem inj_prop_of_coprime_lem_2 (q n P D Ω : ℕ) [NeZero q] [NeZero n] (h_step_hyp_61992 : 0 < Ω) (hq : Ω ∣ q)
    (h_step_hyp_56208 : P * D = n) (hcop : Nat.Coprime P D) : Function.Injective (zmodDef_100 q n P D Ω h_step_hyp_61992 hq) := by
  rintro ⟨x, e⟩ ⟨x', e'⟩ h
  simp only [zmodDef_100, Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have hx : x.val = x'.val := by rw [← Nat.div_add_mod x.val Ω, ← Nat.div_add_mod x'.val Ω, h2, h3]
  have hxx : x = x' := ZMod.val_injective q hx
  subst hxx
  rw [ZMod.natCast_eq_natCast_iff] at h1 h4
  have hm : x.val + e.val ≡ x.val + e'.val [MOD n] := by
    have := (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h1, h4⟩
    rwa [h_step_hyp_56208] at this
  have he : e.val ≡ e'.val [MOD n] := Nat.ModEq.add_left_cancel' _ hm
  have matrix_linear_eq_zero_lem_1192 : e.val = e'.val := by
    unfold Nat.ModEq at he
    rwa [Nat.mod_eq_of_lt (ZMod.val_lt e), Nat.mod_eq_of_lt (ZMod.val_lt e')] at he
  exact Prod.ext rfl (ZMod.val_injective n matrix_linear_eq_zero_lem_1192)

theorem bij_prop_of_coprime_lem (q n P D Ω : ℕ) [NeZero q] [NeZero n] [NeZero P] [NeZero D] (h_step_hyp_61992 : 0 < Ω)
    (hq : Ω ∣ q) (h_step_hyp_56208 : P * D = n) (hcop : Nat.Coprime P D) : Function.Bijective (zmodDef_100 q n P D Ω h_step_hyp_61992 hq) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨inj_prop_of_coprime_lem_2 q n P D Ω h_step_hyp_61992 hq h_step_hyp_56208 hcop, ?_⟩
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
  obtain ⟨r, rfl⟩ := hq
  rw [Nat.mul_div_cancel_left _ h_step_hyp_61992, ← h_step_hyp_56208]
  ring

theorem convex_measure_eq_lem_3328 {ι : Type} [Fintype ι] {Γ Δ : ι → Type} {U : ∀ k, towerBound → Γ k}
    {R : ∀ k, towerBound → Δ k} (hW : CombinatoricsGraphNs454 fun k => mvpoly_poly_eq_lem_28 (U k) (R k)) (hU : CombinatoricsGraphNs454 U) (hR : CombinatoricsGraphNs454 R)
    (h : ∀ k, Indep (U k) (R k)) : Indep (fun ω k => U k ω) (fun ω k => R k ω) := by
  refine ⟨convex_measure_eq_zero_lem_358 hU.1, convex_measure_eq_zero_lem_358 hR.1, fun c z => ?_⟩
  have e1 : (fun ω => (fun k => U k ω) = c ∧ (fun k => R k ω) = z) =
      fun ω => ∀ k, mvpoly_poly_eq_lem_28 (U k) (R k) ω = (c k, z k) := by
    funext ω; apply propext; simp only [funext_iff, mvpoly_poly_eq_lem_28, Prod.mk.injEq, forall_and]
  have e2 : (fun ω => (fun k => U k ω) = c) = fun ω => ∀ k, U k ω = c k := by
    funext ω; exact propext funext_iff
  have matrix_linear_eq_lem_9940 : (fun ω => (fun k => R k ω) = z) = fun ω => ∀ k, R k ω = z k := by
    funext ω; exact propext funext_iff
  rw [e1, e2, matrix_linear_eq_lem_9940, hW.2 (fun k => (c k, z k)), hU.2 c, hR.2 z, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have matrix_linear_eq_lem_662 : (fun ω => mvpoly_poly_eq_lem_28 (U k) (R k) ω = (c k, z k)) = fun ω => U k ω = c k ∧ R k ω = z k := by
    funext ω; exact propext Prod.ext_iff
  rw [matrix_linear_eq_lem_662]
  exact (h k).2.2 (c k) (z k)

theorem convex_measure_eq_of_zmod_lem_488 {κ : Type} [Fintype κ] [DecidableEq κ] {q n q' : κ → ℕ} [∀ k, NeZero (q k)]
    [∀ k, NeZero (n k)] [∀ k, NeZero (q' k)] {X₁ : ∀ k, towerBound → ZMod (q k)} {E : ∀ k, towerBound → ZMod (n k)}
    {X' : ∀ k, towerBound → ZMod (q' k)} (hU : MatrixLinearNs1134 fun ω k => (X₁ k ω, E k ω, X' k ω)) :
    CombinatoricsGraphNs454 (fun k => mvpoly_poly_eq_lem_28 (X₁ k) (mvpoly_poly_eq_lem_28 (E k) (X' k))) ∧ (∀ k, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (X₁ k) (mvpoly_poly_eq_lem_28 (E k) (X' k)))) ∧
      ∀ k, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (X₁ k) (E k)) := by
  have h := (convex_measure_iff_lem_316 (E := fun k => mvpoly_poly_eq_lem_28 (X₁ k) (mvpoly_poly_eq_lem_28 (E k) (X' k)))).1 hU
  refine ⟨h.2, h.1, fun k => ?_⟩
  obtain ⟨h1, h2, h3⟩ := convex_measure_iff_lem_102.1 (h.1 k)
  obtain ⟨h4, -, -⟩ := convex_measure_iff_lem_102.1 h2
  exact convex_measure_iff_lem_102.2 ⟨h1, h4, h3.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) fun ω ω' e => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e; exact e.1⟩

theorem zmod_eq_of_coprime_lem_2 {q n : ℕ} [NeZero q] [NeZero n] {x : towerBound → ZMod q} {e : towerBound → ZMod n}
    (hxe : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 x e)) (P D Ω : ℕ) [NeZero P] [NeZero D] (h_step_hyp_61992 : 0 < Ω) (hq : Ω ∣ q) (h_step_hyp_56208 : P * D = n)
    (hcop : Nat.Coprime P D) :
    Indep (fun ω => ((((x ω).val + (e ω).val : ℕ) : ZMod P), (x ω).val / Ω))
        (fun ω => ((x ω).val % Ω, ((x ω).val + (e ω).val) % D)) ∧
      IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 x e) (mvpoly_poly_eq_lem_28 (fun ω => ((((x ω).val + (e ω).val : ℕ) : ZMod P), (x ω).val / Ω))
        (fun ω => ((x ω).val % Ω, ((x ω).val + (e ω).val) % D))) := by
  have hb := bij_prop_of_coprime_lem q n P D Ω h_step_hyp_61992 hq h_step_hyp_56208 hcop
  have hI := core_arithmetic_eq_lem_24758 hxe (Equiv.ofBijective _ hb)
  refine ⟨hI.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_), fun ω ω' h => ?_⟩
  · simp only [Equiv.ofBijective_apply, zmodDef_100, mvpoly_poly_eq_lem_28, Prod.mk.injEq, Fin.mk.injEq] at h ⊢
    exact h
  · simp only [Equiv.ofBijective_apply, zmodDef_100, mvpoly_poly_eq_lem_28, Prod.mk.injEq, Fin.mk.injEq] at h ⊢
    refine ⟨h.1, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff']
    exact h.2
  · apply inj_prop_of_coprime_lem_2 q n P D Ω h_step_hyp_61992 hq h_step_hyp_56208 hcop
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    simp only [zmodDef_100, Prod.mk.injEq, Fin.mk.injEq]
    refine ⟨⟨h1, h2⟩, h3, ?_⟩
    rw [ZMod.natCast_eq_natCast_iff']
    exact h4

theorem convex_measure_eq_lem_3712 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {𝒦 : Set X} (h : CoreArithmeticNs488 𝒦)
    {κ : Type} [Fintype κ] (p : κ → Prop) [DecidablePred p] {u : κ → X} (hu : ∀ k, p k → u k ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 (Finset.univ.filter p) u = core_arithmetic_prop_lem_1546 Finset.univ fun k => if p k then u k else 0 := by
  refine CoreArithmeticNs488.core_arithmetic_eq_of_sum_lem_12 h (fun i hi => hu i (Finset.mem_filter.1 hi).2) (fun i _ => ?_) fun z _ => ?_
  · split_ifs with hp
    · exact hu i hp
    · exact h.zero
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp [convex_measure_eq_zero_lem_128]

theorem convex_measure_le_of_prime_lem_28 {A : MatrixLinearNs110} (hI : IsArtinGaloisEqPred1330 A) (ℓ : Nat.Primes) {Γ Δ : Type} {Z : towerBound → Γ} {Z' : towerBound → Δ}
    (IsConvexMeasureExistsPred82 : Indep Z Z') {x : A.M.F} (hx : ConvexMeasureConeNs2 Z' x) (hx0 : x.integrable_integral_eq_of_tendsto_lem = 0) {y : A.M.F} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) (c : ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).nu_2 x) + c * tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Z) ≤
      (A.pl ℓ).b y ((A.pl ℓ).nu_2 (x ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Z)) := by
  by_cases hc : c = 0
  · subst hc
    simp [convex_measure_eq_lem_2852]
  · have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
    have hp : ((ConvexMeasureNs406.F (Setoid.ker Z)).tensorLiouvilleDef_6 (c : ℝ)).CombinatoricsGraphNs34 := (convex_measure_eq_lem_3392 IsConvexMeasureExistsPred82.1).imp fun _ h => h.tensorLiouvilleDef_6 hc'
    have hF : A.F ((ConvexMeasureNs406.F (Setoid.ker Z)).tensorLiouvilleDef_6 (c : ℝ)) = c • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Z :=
      A.toConvexMeasureNs210.scale c _ hc (convex_measure_eq_lem_3392 IsConvexMeasureExistsPred82.1)
    have hu : ConvexMeasureConeNs2 Z (A.F ((ConvexMeasureNs406.F (Setoid.ker Z)).tensorLiouvilleDef_6 (c : ℝ))) := by
      rw [hF]; exact (closed_abs_eq_lem_2 Z).1.smul c _ (convex_measure_eq_lem_6708 IsConvexMeasureExistsPred82.1)
    have h := core_arithmetic_le_of_prime_lem_84 hI ℓ IsConvexMeasureExistsPred82 hp hu hx hx0 hy
    rwa [hF, convex_measure_eq_lem_5064] at h

theorem convex_measure_eq_lem_562 {K : Type} [Field K] (W : ConvexMeasureNs210 K) {ι : Type} [Fintype ι] {Γ : ι → Type}
    {V : ∀ k, towerBound → Γ k} (hV : CombinatoricsGraphNs454 V) (hL : ∀ k, Loc (V k)) (c : ℝ≥0) :
    core_arithmetic_prop_lem_1546 Finset.univ (fun k => c • IsMvpolyPolyIdealEqZeroPred12 W (V k)) = c • IsMvpolyPolyIdealEqZeroPred12 W (fun ω k => V k ω) := by
  rw [← zmod_exists_lem_20 W hV hL, AnalyticZeroFree.coreArithmeticDef_1216, AnalyticZeroFree.convex_measure_eq_lem_336]
  simp only [Pi.one_apply, one_smul]

theorem convex_measure_le_lem_3334 {T β e z S t M : ℝ} (hT : 100 ≤ T) (hS : 100 ≤ S) (h_step_hyp_3496 : z ≤ S) (hST : S ≤ T)
    (he0 : 0 ≤ e) (he : e * T ^ 6 ≤ 1) (hβ : 0 ≤ β) (ht : t ≤ 2 * z * β) (hM : 0 ≤ M) :
    t * (M * (100 * e * T)) ≤ M * β / (2 * S ^ 2) := by
  have hS0 : 0 < S := by linarith
  have hA : 0 ≤ M * (100 * e * T) := by positivity
  have h1 : t * (M * (100 * e * T)) ≤ (2 * S * β) * (M * (100 * e * T)) :=
    mul_le_mul_of_nonneg_right (ht.trans (by nlinarith)) hA
  have val_fld_3972 : S ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ hS0.le hST 3
  have val_fld_6406 : 400 ≤ T ^ 2 := by nlinarith
  have h2 : 400 * S ^ 3 * e * T ≤ 1 := by
    have h3 : 400 * S ^ 3 * T ≤ T ^ 6 := by
      have : 400 * S ^ 3 * T ≤ T ^ 2 * T ^ 3 * T := by
        have val_fld_2864 : 0 ≤ T := by linarith
        have : 400 * S ^ 3 ≤ T ^ 2 * T ^ 3 := mul_le_mul val_fld_6406 val_fld_3972 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right this val_fld_2864
      calc 400 * S ^ 3 * T ≤ T ^ 2 * T ^ 3 * T := this
        _ = T ^ 6 := by ring
    calc 400 * S ^ 3 * e * T = e * (400 * S ^ 3 * T) := by ring
      _ ≤ e * T ^ 6 := mul_le_mul_of_nonneg_left h3 he0
      _ ≤ 1 := he
  rw [le_div_iff₀ (by positivity)]
  calc t * (M * (100 * e * T)) * (2 * S ^ 2) ≤ (2 * S * β) * (M * (100 * e * T)) * (2 * S ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (400 * S ^ 3 * e * T) * (M * β) := by ring
    _ ≤ 1 * (M * β) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = M * β := one_mul _

end ArtinDedekindLSeries.ConvexMeasureNs570
