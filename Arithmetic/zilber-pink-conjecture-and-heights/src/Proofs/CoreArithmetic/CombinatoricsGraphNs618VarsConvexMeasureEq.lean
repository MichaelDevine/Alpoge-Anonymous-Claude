module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticEqPart2
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart10
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BoxConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.ConvexMeasure.IndepFramesSurjective
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370

section Vars
variable {Γ Δ Θ : Type}

theorem convex_measure_eq_lem_1398 {Λ : Type} {Z₁ : towerBound → Γ} {Z₂ : towerBound → Δ} {Z₃ : towerBound → Λ} (h : IsConvexMeasureEqPred184 Z₁ Z₂) (h' : IsConvexMeasureEqPred184 Z₂ Z₃) :
    IsConvexMeasureEqPred184 Z₁ Z₃ := fun ω ω' e => h ω ω' (h' ω ω' e)

theorem core_arithmetic_prop_lem_1422 {Z : towerBound → Γ} {B : towerBound → Δ} {D : towerBound → Θ} (h : Indep Z B) (h' : Indep (mvpoly_poly_eq_lem_28 Z B) D) :
    Indep Z (mvpoly_poly_eq_lem_28 B D) :=
  (Indep.convex_measure_eq_lem_18 (Z₁ := D) (Z₂ := Z) (Z₃ := B) h'.symm h).2.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z)
    fun ω ω' e => by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e ⊢
      exact ⟨e.2, e.1⟩

theorem combinatorics_graph_le_lem_1764 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)] [Fintype Θ]
    {T : ∀ α, towerBound → Γ α} {G : towerBound → Θ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω α => T α ω) G)) (α : σ) :
    Indep (T α) (mvpoly_poly_eq_lem_28 (fun ω (β : {β // β ≠ α}) => T β ω) G) := by
  obtain ⟨hT, -, h_step_hyp_47444⟩ := convex_measure_iff_lem_102.1 h
  have hs := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hT (Equiv.piSplitAt α Γ)
  have hs' : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (T α) fun ω (β : {β // β ≠ α}) => T β ω) := hs
  refine core_arithmetic_prop_lem_1422 (convex_measure_iff_lem_102.1 hs').2.2 (h_step_hyp_47444.mono ?_ (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 G))
  intro ω ω' e
  simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq]
  exact ⟨congrFun e α, funext fun β => congrFun e β⟩

end Vars

theorem core_arithmetic_eq_lem_21136 {Γ Δ Θ : Type} {Z₁ : towerBound → Γ} {Z₂ : towerBound → Δ} {Z : towerBound → Θ} (h₁ : IsConvexMeasureEqPred184 Z₁ Z) (h₂ : IsConvexMeasureEqPred184 Z₂ Z) :
    IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 Z₁ Z₂) Z := fun ω ω' e => by
  simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq]
  exact ⟨h₁ ω ω' e, h₂ ω ω' e⟩

section Cone
variable {A : MatrixLinearNs110}

theorem abs_prop_lem_56 {Γ : Type} (Z : towerBound → Γ) : ConvexMeasureConeNs22 {y : A.M.F | y.integrable_integral_eq_of_tendsto_lem = 0 ∧ MatrixLinearNs370.ConvexMeasureConeNs2 Z y} where
  zero := ⟨FilteredRingGrading.convex_measure_eq_zero_lem_854, (closed_abs_eq_lem_2 Z).1.zero⟩
  smul a x hx := ⟨by rw [FilteredRingGrading.integral_le_lem_12, hx.1, mul_zero], (closed_abs_eq_lem_2 Z).1.smul a x hx.2⟩
  box x hx y hy := ⟨by rw [FilteredRingGrading.convex_measure_eq_lem_1062, hx.1, hy.1, add_zero], (closed_abs_eq_lem_2 Z).1.box x hx.2 y hy.2⟩

theorem abs_mem_lem_248 {Γ Δ : Type} {T : towerBound → Γ} {Z : towerBound → Δ} (hT : Loc T) (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 Z T) (c : ℝ≥0) :
    c • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Z ∈ {y : A.M.F | y.integrable_integral_eq_of_tendsto_lem = 0 ∧ MatrixLinearNs370.ConvexMeasureConeNs2 T y} :=
  (abs_prop_lem_56 T).smul c _ ⟨(convex_measure_eq_lem_3042 (hT.convex_measure_eq_lem_7476 IsConvexMeasureExistsPred82)).integrable_integral_eq_of_tendsto_lem, (convex_measure_eq_lem_6708 (hT.convex_measure_eq_lem_7476 IsConvexMeasureExistsPred82)).mono IsConvexMeasureExistsPred82⟩

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} {T : ∀ α, towerBound → Γ α} {Θ : Type} {G : towerBound → Θ}

theorem artin_galois_eq_of_abs_lem_10 (hT : CombinatoricsGraphNs454 T) (h_step_hyp_47444 : Indep (fun ω α => T α ω) G) {x : σ → A.M.F}
    (hx : ∀ β, x β ∈ {y : A.M.F | y.integrable_integral_eq_of_tendsto_lem = 0 ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T β) y}) {r : A.M.F} (hr : MatrixLinearNs370.ConvexMeasureConeNs2 G r)
    (α : σ) {v u : A.M.F} (core_arithmetic_eq_lem_15176 : v ∈ {y : A.M.F | y.integrable_integral_eq_of_tendsto_lem = 0 ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T α) y})
    (hu : u ∈ {y : A.M.F | y.integrable_integral_eq_of_tendsto_lem = 0 ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T α) y}) :
    (core_arithmetic_prop_lem_1546 Finset.univ (Function.update x α v) ⊞₂ r) ⊞₂ u =
      core_arithmetic_prop_lem_1546 Finset.univ (Function.update x α (v ⊞₂ u)) ⊞₂ r := by
  set x₁ := Function.update x α v
  have hK : ∀ β, ConvexMeasureConeNs22 {y : A.M.F | y.integrable_integral_eq_of_tendsto_lem = 0 ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T β) y} := fun β => abs_prop_lem_56 (T β)
  have hN : ∀ β, ∀ z ∈ {y : A.M.F | y.integrable_integral_eq_of_tendsto_lem = 0 ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T β) y}, ConvexMeasureConeNs14 z ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T β) z :=
    fun β z hz => ⟨convex_measure_eq_lem_3976 hz.1, hz.2⟩
  have hx₁ : ∀ β, x₁ β ∈ {y : A.M.F | y.integrable_integral_eq_of_tendsto_lem = 0 ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T β) y} := by
    intro β
    by_cases hb : β = α
    · subst hb; simpa [x₁] using core_arithmetic_eq_lem_15176
    · simpa [x₁, Function.update_of_ne hb] using hx β
  set x₂ : σ → A.M.F := fun β => if β = α then u else 0
  have hx₂ : ∀ β, x₂ β ∈ {y : A.M.F | y.integrable_integral_eq_of_tendsto_lem = 0 ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T β) y} := by
    intro β
    by_cases hb : β = α
    · subst hb; simpa [x₂] using hu
    · simpa [x₂, hb] using (hK β).zero
  have e₄ := (sum_eq_lem_2354 hT h_step_hyp_47444 hK hN hx₁ hx₂ hr hr).2.2.2
  have hs : core_arithmetic_prop_lem_1546 Finset.univ x₂ = u := by
    rw [ConvexMeasureNs878.convex_measure_eq_lem_1656 (Finset.mem_univ α) fun i _ hi => by simp [x₂, hi]]
    simp [x₂]
  have polynomial_rings_mem_of_card_lem : ∀ β (z : A.M.F), MatrixLinearNs370.ConvexMeasureConeNs2 (T β) z → MatrixLinearNs370.ConvexMeasureConeNs2 (fun ω α => T α ω) z :=
    fun β z h => h.mono fun ω ω' e => congrFun e β
  have hb : core_arithmetic_prop_lem_1546 Finset.univ x₁ ∈ {y : A.M.F | y.integrable_integral_eq_of_tendsto_lem = 0 ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (fun ω α => T α ω) y} :=
    (abs_prop_lem_56 _).core_arithmetic_prop_lem_1546 fun β _ => ⟨(hx₁ β).1, polynomial_rings_mem_of_card_lem β _ (hx₁ β).2⟩
  have e₃ := (convex_measure_eq_lem_7626 h_step_hyp_47444 (convex_measure_eq_lem_3976 hb.1) (convex_measure_eq_lem_3976 hu.1)
    (convex_measure_eq_lem_3976 (by rw [FilteredRingGrading.convex_measure_eq_lem_1062, hb.1, hu.1, add_zero])) hb.2 (polynomial_rings_mem_of_card_lem α u hu.2) hr (closed_abs_eq_lem_2 G).1.zero).2.2
  rw [convex_measure_eq_lem_2852, convex_measure_eq_lem_2852] at e₃
  rw [e₃]
  congr 1
  conv_lhs => rw [← hs]
  rw [e₄]
  congr 1
  funext β
  by_cases hb : β = α
  · subst hb; simp [x₁, x₂]
  · simp [x₁, x₂, hb, convex_measure_eq_lem_2852]

end Cone

theorem sum_le_lem_84 {σ : Type} [Fintype σ] [DecidableEq σ] {X : Type} (ψ : (σ → X) → ℝ) (x₀ x₁ : σ → X)
    (δ : σ → ℝ)
    (h : ∀ (S : Finset σ) (α : σ), α ∉ S → ψ (fun β => if β ∈ S then x₁ β else x₀ β) + δ α ≤
      ψ (Function.update (fun β => if β ∈ S then x₁ β else x₀ β) α (x₁ α))) :
    ψ x₀ + ∑ α, δ α ≤ ψ x₁ := by
  have key : ∀ S : Finset σ, ψ x₀ + ∑ α ∈ S, δ α ≤ ψ (fun β => if β ∈ S then x₁ β else x₀ β) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert α S ha ih =>
      rw [Finset.sum_insert ha]
      have step := h S α ha
      have e : Function.update (fun β => if β ∈ S then x₁ β else x₀ β) α (x₁ α) =
          fun β => if β ∈ insert α S then x₁ β else x₀ β := by
        funext β
        by_cases hb : β = α
        · subst hb; simp
        · simp [hb]
      rw [e] at step
      linarith
  simpa using key Finset.univ

section h_step_hyp_53812
variable {A : MatrixLinearNs110} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} {T : ∀ α, towerBound → Γ α} {Θ : Type}
  {G : towerBound → Θ}

theorem abs_ne_lem_12 {x : σ → A.M.F} (hx : ∀ β, x β ∈ {y : A.M.F | y.integrable_integral_eq_of_tendsto_lem = 0 ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T β) y}) {r : A.M.F}
    (hr : MatrixLinearNs370.ConvexMeasureConeNs2 G r) (hr0 : r.integrable_integral_eq_of_tendsto_lem = 0) (α : σ) {h_step_hyp_3290 : Type} {V : towerBound → h_step_hyp_3290} {v : A.M.F} (abs_sum_le_lem_246 : v.integrable_integral_eq_of_tendsto_lem = 0)
    (h_mem_hyp_68 : MatrixLinearNs370.ConvexMeasureConeNs2 V v) :
    core_arithmetic_prop_lem_1546 Finset.univ (Function.update x α v) ⊞₂ r ∈
      {y : A.M.F | y.integrable_integral_eq_of_tendsto_lem = 0 ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 V (mvpoly_poly_eq_lem_28 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y} := by
  refine (abs_prop_lem_56 _).box _ ((abs_prop_lem_56 _).core_arithmetic_prop_lem_1546 fun β _ => ?_) _ ⟨hr0, hr.mono ?_⟩
  · by_cases hb : β = α
    · subst hb
      simpa using ⟨abs_sum_le_lem_246, h_mem_hyp_68.mono (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 _ _)⟩
    · simp only [Function.update_of_ne hb]
      refine ⟨(hx β).1, (hx β).2.mono fun ω ω' e => ?_⟩
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e
      exact congrFun e.2.1 ⟨β, hb⟩
  · intro ω ω' e
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e
    exact e.2.2

theorem artin_galois_prop_of_abs_lem_2 (hI : IsArtinGaloisEqPred1330 A) (ℓ : Nat.Primes) (hT : CombinatoricsGraphNs454 T) (h_step_hyp_47444 : Indep (fun ω α => T α ω) G)
    {x : σ → A.M.F} (hx : ∀ β, x β ∈ {y : A.M.F | y.integrable_integral_eq_of_tendsto_lem = 0 ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T β) y}) {r : A.M.F}
    (hr : MatrixLinearNs370.ConvexMeasureConeNs2 G r) (hr0 : r.integrable_integral_eq_of_tendsto_lem = 0) {y : A.M.F} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) (α : σ) {h_step_hyp_3290 h_step_hyp_1672 : Type}
    {V : towerBound → h_step_hyp_3290} {Z : towerBound → h_step_hyp_1672} {v : A.M.F} (core_arithmetic_eq_lem_15176 : v ∈ {y : A.M.F | y.integrable_integral_eq_of_tendsto_lem = 0 ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T α) y})
    (h_mem_hyp_68 : MatrixLinearNs370.ConvexMeasureConeNs2 V v) (IsConvexMeasureExistsPred82 : Indep Z (mvpoly_poly_eq_lem_28 V (mvpoly_poly_eq_lem_28 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (hZT : IsConvexMeasureEqPred184 Z (T α)) (c : ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).nu_2 (core_arithmetic_prop_lem_1546 Finset.univ (Function.update x α v) ⊞₂ r)) +
        c * tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Z) ≤
      (A.pl ℓ).b y ((A.pl ℓ).nu_2
        (core_arithmetic_prop_lem_1546 Finset.univ (Function.update x α (v ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Z)) ⊞₂ r)) := by
  rw [← artin_galois_eq_of_abs_lem_10 hT h_step_hyp_47444 hx hr α core_arithmetic_eq_lem_15176 (abs_mem_lem_248 (hT.1 α) hZT c)]
  have hP := abs_ne_lem_12 hx hr hr0 α core_arithmetic_eq_lem_15176.1 h_mem_hyp_68
  by_cases hc : c = 0
  · subst hc
    simp [convex_measure_eq_lem_2852]
  · have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
    have hp : ((ConvexMeasureNs406.F (Setoid.ker Z)).tensorLiouvilleDef_6 (c : ℝ)).CombinatoricsGraphNs34 := (convex_measure_eq_lem_3392 IsConvexMeasureExistsPred82.1).imp fun _ h => h.tensorLiouvilleDef_6 hc'
    have hF : A.F ((ConvexMeasureNs406.F (Setoid.ker Z)).tensorLiouvilleDef_6 (c : ℝ)) = c • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Z :=
      A.toConvexMeasureNs210.scale c _ hc (convex_measure_eq_lem_3392 IsConvexMeasureExistsPred82.1)
    have hu : MatrixLinearNs370.ConvexMeasureConeNs2 Z (A.F ((ConvexMeasureNs406.F (Setoid.ker Z)).tensorLiouvilleDef_6 (c : ℝ))) := by
      rw [hF]; exact (closed_abs_eq_lem_2 Z).1.smul c _ (convex_measure_eq_lem_6708 IsConvexMeasureExistsPred82.1)
    have h := core_arithmetic_le_of_prime_lem_84 hI ℓ IsConvexMeasureExistsPred82 hp hu hP.2 hP.1 hy
    rwa [hF, convex_measure_eq_lem_5064] at h

theorem artin_galois_eq_lem_8616 (hI : IsArtinGaloisEqPred1330 A) (ℓ : Nat.Primes) {h_step_hyp_1638 : Type} {B : WittSubspaceNs122} {Y : towerBound → h_step_hyp_1638} (hB : B.Is Y) (c t : ℝ≥0) :
    dist ((A.pl ℓ).nu_2 (t • c • B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210)) ((A.pl ℓ).nu_2 (t • c • B.top A.toConvexMeasureNs210)) =
      t * dist (c • B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) (c • B.top A.toConvexMeasureNs210) := by
  have hL : Loc Y := hB.core_arithmetic_eq_lem_236
  have hn : (ConvexMeasureNs406.move (↑B.g) (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ B.I)).CombinatoricsGraphNs34 :=
    ConvexMeasureNs406.CombinatoricsGraphNs34.move (⟨B.I, ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top⟩ : (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ B.I).CombinatoricsGraphNs34) B.g.2
  have h_eq_hyp_4586 : B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210 = A.F (ConvexMeasureNs406.move (↑B.g) (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ B.I)) :=
    convex_measure_eq_lem_3964 B.g ⟨B.I, ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top⟩
  have h_step_hyp_52172 : B.top A.toConvexMeasureNs210 = A.F (ConvexMeasureNs406.F (Setoid.ker Y)) := hB.top
  rw [smul_smul, smul_smul, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  by_cases hk : t * c = 0
  · rcases mul_eq_zero.1 hk with h | h
    · subst h; simp
    · subst h; simp
  · have hk' : (0 : ℝ) < (t * c : ℝ≥0) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
    have hn' := hn.imp fun _ h => h.tensorLiouvilleDef_6 hk'
    have ht' := (convex_measure_eq_lem_3392 hL).imp fun _ h => h.tensorLiouvilleDef_6 hk'
    rw [h_eq_hyp_4586, h_step_hyp_52172, ← A.toConvexMeasureNs210.scale _ _ hk hn, ← A.toConvexMeasureNs210.scale _ _ hk (convex_measure_eq_lem_3392 hL), hI ℓ _ _ hn' ht',
      core_arithmetic_eq_zero_lem_808 (A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 hn').1, core_arithmetic_eq_zero_lem_808 (A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 ht').1,
      A.toConvexMeasureNs210.scale _ _ hk hn, A.toConvexMeasureNs210.scale _ _ hk (convex_measure_eq_lem_3392 hL), CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    push_cast
    ring

theorem artin_galois_prop_of_abs_lem_12 (hI : IsArtinGaloisEqPred1330 A) (ℓ : Nat.Primes) (hT : CombinatoricsGraphNs454 T) (h_step_hyp_47444 : Indep (fun ω α => T α ω) G)
    {x : σ → A.M.F} (hx : ∀ β, x β ∈ {y : A.M.F | y.integrable_integral_eq_of_tendsto_lem = 0 ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T β) y}) {r : A.M.F}
    (hr : MatrixLinearNs370.ConvexMeasureConeNs2 G r) (hr0 : r.integrable_integral_eq_of_tendsto_lem = 0) {y : A.M.F} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) (α : σ) {h_step_hyp_3290 h_step_hyp_1638 : Type} [Fintype h_step_hyp_1638]
    {V : towerBound → h_step_hyp_3290} {Y : towerBound → h_step_hyp_1638} {v : A.M.F} (core_arithmetic_eq_lem_15176 : v ∈ {y : A.M.F | y.integrable_integral_eq_of_tendsto_lem = 0 ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T α) y})
    (h_mem_hyp_68 : MatrixLinearNs370.ConvexMeasureConeNs2 V v) (h_mem_hyp_1758 : MatrixLinearNs1134 Y) (hY : Indep Y (mvpoly_poly_eq_lem_28 V (mvpoly_poly_eq_lem_28 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (h_eq_hyp_4784 : IsConvexMeasureEqPred184 Y (T α)) (hyV : MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 V (mvpoly_poly_eq_lem_28 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y)
    (c : ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).nu_2
        (core_arithmetic_prop_lem_1546 Finset.univ (Function.update x α (v ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Y)) ⊞₂ r)) ≤
      (A.pl ℓ).b y ((A.pl ℓ).nu_2 (core_arithmetic_prop_lem_1546 Finset.univ (Function.update x α v) ⊞₂ r)) := by
  rw [← artin_galois_eq_of_abs_lem_10 hT h_step_hyp_47444 hx hr α core_arithmetic_eq_lem_15176 (abs_mem_lem_248 (hT.1 α) h_eq_hyp_4784 c)]
  have hP := abs_ne_lem_12 hx hr hr0 α core_arithmetic_eq_lem_15176.1 h_mem_hyp_68
  set P := core_arithmetic_prop_lem_1546 Finset.univ (Function.update x α v) ⊞₂ r
  obtain ⟨B, hB, h_mem_hyp_3366⟩ := h_mem_hyp_1758.core_arithmetic_ne_zero_lem_424 hY
  have h_step_hyp_52172 : B.top A.toConvexMeasureNs210 = IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Y := hB.top
  have hsum : c • B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210 ⊞₂ c • B.top A.toConvexMeasureNs210 = 0 := convex_measure_eq_zero_lem_706 (ConvexMeasureNs878.convex_measure_eq_zero_lem_12 B) c
  have h_step_hyp_20250 : ∀ z : A.M.F, MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 V (mvpoly_poly_eq_lem_28 (fun ω (β : {β // β ≠ α}) => T β ω) G)) z →
      CoreArithmeticNs3666.ConvexMeasureNs1122 (c • B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) (c • B.top A.toConvexMeasureNs210) z := fun z hz => by
    have h := ConvexMeasureNs878.convex_measure_eq_lem_526 B.matrix_linear_eq_lem_3368 (WittSubspaceNs122.convex_measure_prop_of_zmod_lem_20 (hz.IsTensorLiouvilleLtPred h_mem_hyp_3366))
    unfold CoreArithmeticNs3666.ConvexMeasureNs1122 at h ⊢
    rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_5064]
    linear_combination (c : ℝ) * h
  have h_eq_hyp_2448 := h_step_hyp_20250 P hP.2
  have hon : B.ArtinGaloisNs2186 (B.top A.toConvexMeasureNs210) := by
    rw [h_step_hyp_52172]; exact (convex_measure_eq_lem_6708 h_mem_hyp_1758.1).on hB.ge
  have h_step_hyp_23664 : CoreArithmeticNs3666.ConvexMeasureNs1122 (c • B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) (c • B.top A.toConvexMeasureNs210) (c • B.top A.toConvexMeasureNs210) := by
    have h := ConvexMeasureNs878.convex_measure_eq_zero_lem_62 hon
    unfold CoreArithmeticNs3666.ConvexMeasureNs1122 at h ⊢
    rw [convex_measure_le_lem_1476, convex_measure_le_lem_1476]
    linear_combination (c : ℝ) * c * h
  have h_step_hyp_26052 : (B.top A.toConvexMeasureNs210).integrable_integral_eq_of_tendsto_lem = 0 := by rw [h_step_hyp_52172]; exact (convex_measure_eq_lem_3042 h_mem_hyp_1758.1).integrable_integral_eq_of_tendsto_lem
  have h_step_hyp_39940 : (B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210).integrable_integral_eq_of_tendsto_lem = 0 := by
    have h := congrArg FilteredRingGrading.integrable_integral_eq_of_tendsto_lem (ConvexMeasureNs878.convex_measure_eq_zero_lem_12 (W := A.toConvexMeasureNs210) B)
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, h_step_hyp_26052, FilteredRingGrading.convex_measure_eq_zero_lem_854, add_zero] at h
    exact h
  have h_eq_zero_hyp_66 : (P ⊞₂ c • B.top A.toConvexMeasureNs210).integrable_integral_eq_of_tendsto_lem = 0 := by
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.integral_le_lem_12, hP.1, h_step_hyp_26052, mul_zero, add_zero]
  have tensorKronecker := core_arithmetic_le_lem_2494 (A.pl ℓ) h_eq_zero_hyp_66 (by rw [FilteredRingGrading.integral_le_lem_12, h_step_hyp_39940, mul_zero]) (by rw [FilteredRingGrading.integral_le_lem_12, h_step_hyp_26052, mul_zero])
    hy hsum (artin_galois_eq_lem_8616 hI ℓ hB c) (ConvexMeasureNs1122.box hsum h_eq_hyp_2448 h_step_hyp_23664)
  have e : P ⊞₂ c • B.top A.toConvexMeasureNs210 ⊞₂ c • B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210 = P := by
    rw [ConvexMeasureNs1122.convex_measure_eq_lem_18 hsum h_eq_hyp_2448 h_step_hyp_23664, convex_measure_eq_lem_5090 (c • B.top A.toConvexMeasureNs210), hsum, convex_measure_eq_lem_2852]
  have h_step_hyp_18182 : tensorLiouvilleDef_126 y (c • B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) = 0 := by
    have h := ConvexMeasureNs878.convex_measure_eq_lem_526 B.matrix_linear_eq_lem_3368 (WittSubspaceNs122.convex_measure_prop_of_zmod_lem_20 (hyV.IsTensorLiouvilleLtPred h_mem_hyp_3366))
    have h0 : tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Y) = 0 := (convex_measure_eq_zero_lem_106 hY.symm hyV).2
    unfold CoreArithmeticNs3666.ConvexMeasureNs1122 at h
    rw [h_step_hyp_52172, h0, zero_add] at h
    rw [convex_measure_eq_lem_5064, h, mul_zero]
  rw [e, h_step_hyp_18182, add_zero, h_step_hyp_52172] at tensorKronecker
  exact tensorKronecker

theorem artin_galois_prop_of_abs_lem_6 (hI : IsArtinGaloisEqPred1330 A) (ℓ : Nat.Primes) (hT : CombinatoricsGraphNs454 T) (h_step_hyp_47444 : Indep (fun ω α => T α ω) G)
    {r : A.M.F} (hr : MatrixLinearNs370.ConvexMeasureConeNs2 G r) (hr0 : r.integrable_integral_eq_of_tendsto_lem = 0) {y : A.M.F} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) {h_step_hyp_3290 h_step_hyp_1672 : σ → Type}
    {V : ∀ α, towerBound → h_step_hyp_3290 α} {Z : ∀ α, towerBound → h_step_hyp_1672 α} {x₀ : σ → A.M.F}
    (hx₀ : ∀ α, x₀ α ∈ {y : A.M.F | y.integrable_integral_eq_of_tendsto_lem = 0 ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T α) y}) (hV : ∀ α, MatrixLinearNs370.ConvexMeasureConeNs2 (V α) (x₀ α))
    (IsConvexMeasureExistsPred82 : ∀ α, Indep (Z α) (mvpoly_poly_eq_lem_28 (V α) (mvpoly_poly_eq_lem_28 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (hZT : ∀ α, IsConvexMeasureEqPred184 (Z α) (T α)) (c : σ → ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).nu_2 (core_arithmetic_prop_lem_1546 Finset.univ x₀ ⊞₂ r)) + ∑ α, (c α : ℝ) * tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (Z α)) ≤
      (A.pl ℓ).b y ((A.pl ℓ).nu_2
        (core_arithmetic_prop_lem_1546 Finset.univ (fun α => x₀ α ⊞₂ c α • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (Z α)) ⊞₂ r)) := by
  refine sum_le_lem_84 (fun x => (A.pl ℓ).b y ((A.pl ℓ).nu_2 (core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ r))) x₀ _ _ ?_
  intro S α h_step_hyp_2708
  set IsCoreArithmeticLtPred36 : σ → A.M.F := fun β => if β ∈ S then x₀ β ⊞₂ c β • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (Z β) else x₀ β
  have hmem : ∀ β, IsCoreArithmeticLtPred36 β ∈ {y : A.M.F | y.integrable_integral_eq_of_tendsto_lem = 0 ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T β) y} := by
    intro β
    by_cases hb : β ∈ S
    · simp only [IsCoreArithmeticLtPred36, hb, ↓reduceIte]
      exact (abs_prop_lem_56 _).box _ (hx₀ β) _ (abs_mem_lem_248 (hT.1 β) (hZT β) (c β))
    · simp only [IsCoreArithmeticLtPred36, hb, ↓reduceIte]
      exact hx₀ β
  have h := artin_galois_prop_of_abs_lem_2 hI ℓ hT h_step_hyp_47444 hmem hr hr0 hy α (hx₀ α) (hV α) (IsConvexMeasureExistsPred82 α) (hZT α) (c α)
  have e : Function.update IsCoreArithmeticLtPred36 α (x₀ α) = IsCoreArithmeticLtPred36 := by
    funext β
    by_cases hb : β = α
    · subst hb; simp [IsCoreArithmeticLtPred36, h_step_hyp_2708]
    · simp [Function.update_of_ne hb]
  rw [e] at h
  exact h

theorem artin_galois_prop_of_abs_lem_14 (hI : IsArtinGaloisEqPred1330 A) (ℓ : Nat.Primes) (hT : CombinatoricsGraphNs454 T) (h_step_hyp_47444 : Indep (fun ω α => T α ω) G)
    {r : A.M.F} (hr : MatrixLinearNs370.ConvexMeasureConeNs2 G r) (hr0 : r.integrable_integral_eq_of_tendsto_lem = 0) {y : A.M.F} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) {h_step_hyp_3290 h_step_hyp_1638 : σ → Type}
    [∀ α, Fintype (h_step_hyp_1638 α)] {V : ∀ α, towerBound → h_step_hyp_3290 α} {Y : ∀ α, towerBound → h_step_hyp_1638 α} {v : σ → A.M.F}
    (core_arithmetic_eq_lem_15176 : ∀ α, v α ∈ {y : A.M.F | y.integrable_integral_eq_of_tendsto_lem = 0 ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T α) y}) (hV : ∀ α, MatrixLinearNs370.ConvexMeasureConeNs2 (V α) (v α))
    (h_mem_hyp_1758 : ∀ α, MatrixLinearNs1134 (Y α)) (hY : ∀ α, Indep (Y α) (mvpoly_poly_eq_lem_28 (V α) (mvpoly_poly_eq_lem_28 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (h_eq_hyp_4784 : ∀ α, IsConvexMeasureEqPred184 (Y α) (T α))
    (hyV : ∀ α, MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (V α) (mvpoly_poly_eq_lem_28 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y) (c : σ → ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).nu_2
        (core_arithmetic_prop_lem_1546 Finset.univ (fun α => v α ⊞₂ c α • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (Y α)) ⊞₂ r)) ≤
      (A.pl ℓ).b y ((A.pl ℓ).nu_2 (core_arithmetic_prop_lem_1546 Finset.univ v ⊞₂ r)) := by
  have h := sum_le_lem_84 (fun x => (A.pl ℓ).b y ((A.pl ℓ).nu_2 (core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ r)))
    (fun α => v α ⊞₂ c α • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (Y α)) v (fun _ => 0) ?_
  · simpa using h
  intro S α h_step_hyp_2708
  set IsCoreArithmeticLtPred36 : σ → A.M.F := fun β => if β ∈ S then v β else v β ⊞₂ c β • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (Y β)
  have hmem : ∀ β, IsCoreArithmeticLtPred36 β ∈ {y : A.M.F | y.integrable_integral_eq_of_tendsto_lem = 0 ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T β) y} := by
    intro β
    by_cases hb : β ∈ S
    · simp only [IsCoreArithmeticLtPred36, hb, ↓reduceIte]
      exact core_arithmetic_eq_lem_15176 β
    · simp only [IsCoreArithmeticLtPred36, hb, ↓reduceIte]
      exact (abs_prop_lem_56 _).box _ (core_arithmetic_eq_lem_15176 β) _ (abs_mem_lem_248 (hT.1 β) (h_eq_hyp_4784 β) (c β))
  have h := artin_galois_prop_of_abs_lem_12 hI ℓ hT h_step_hyp_47444 hmem hr hr0 hy α (core_arithmetic_eq_lem_15176 α) (hV α) (h_mem_hyp_1758 α) (hY α) (h_eq_hyp_4784 α) (hyV α) (c α)
  have e : Function.update IsCoreArithmeticLtPred36 α (v α ⊞₂ c α • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (Y α)) = IsCoreArithmeticLtPred36 := by
    funext β
    by_cases hb : β = α
    · subst hb; simp [IsCoreArithmeticLtPred36, h_step_hyp_2708]
    · simp [Function.update_of_ne hb]
  rw [e] at h
  simpa using h

omit [Fintype σ] [DecidableEq σ] in
theorem zmod_eq_lem_544 {h_step_hyp_61108 : σ → Type} {X : ∀ α, towerBound → h_step_hyp_61108 α} {y : A.M.F} (hy : MatrixLinearNs370.ConvexMeasureConeNs2 (fun ω α => X α ω) y)
    (h_le_hyp_470 : ∀ β, IsConvexMeasureEqPred184 (X β) (T β)) (α : σ) {h_step_hyp_3290 : Type} {V : towerBound → h_step_hyp_3290} (h_step_hyp_5732 : IsConvexMeasureEqPred184 (X α) V) :
    MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 V (mvpoly_poly_eq_lem_28 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y := by
  refine hy.mono fun ω ω' e => funext fun β => ?_
  simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e
  by_cases hb : β = α
  · subst hb; exact h_step_hyp_5732 ω ω' e.1
  · exact h_le_hyp_470 β ω ω' (congrFun e.2.1 ⟨β, hb⟩)

end h_step_hyp_53812

end AnalyticZeroFree
