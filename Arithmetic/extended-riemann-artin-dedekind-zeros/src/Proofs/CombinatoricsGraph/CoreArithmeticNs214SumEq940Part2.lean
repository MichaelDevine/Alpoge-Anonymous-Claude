module
public import Proofs.CombinatoricsGraph.CoreArithmeticNs214CombinatoricsGraph516Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace WalshCayleyExpander

section combinatorics_graph_prop_lem_1000
variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : CoreArithmeticNs104 (Fin z) z} {R N ι H G Λ : Type} [Fintype ι] [Fintype H] [Fintype G]
  {c c' L β ld : ℕ} {𝓦 : CoreArithmeticNs2594}

lemma sum_eq_lem_940 {ν : (R → F) → N} (h : CoreArithmeticNs1426 Γ c ν) (r : ι → R) (f : ι → N → F → ℕ) (hι : CoreArithmeticNs3798 z c' ι)
    (hf : ∀ j n t, f j n t ≤ L) : CoreArithmeticNs1426 Γ (2 * c + 2 * (c' + L) + 410) fun ω => ∑ j, f j (ν ω) (ω (r j)) := by
  have matrix_linear_ne_zero_lem_38 := hz.out
  have matrix_linear_eq_lem_13028 : 1 ≤ z := by omega
  have hm : card ι * L ≤ z ^ (c' + L) := by
    rw [pow_add]; exact Nat.mul_le_mul hι (core_arithmetic_le_lem_1094 L)
  have hι' : CoreArithmeticNs3798 z (c' + L) ι := hι.trans (Nat.pow_le_pow_right matrix_linear_eq_lem_13028 (by omega))
  have := h.sum' (fun j => some (r j)) f hι' le_rfl (m := z ^ (c' + L)) (fun n b => (Finset.sum_le_card_nsmul _ _ _
    fun j _ => hf j n (b j)).trans (by simpa using hm)) (by positivity)
  refine this.mono ?_ le_rfl
  calc 2 * z ^ (c' + L) ≤ z * z ^ (c' + L) := Nat.mul_le_mul_right _ matrix_linear_ne_zero_lem_38
    _ = z ^ (c' + L + 1) := by ring
    _ ≤ _ := Nat.pow_le_pow_right matrix_linear_eq_lem_13028 (by omega)

lemma combinatorics_graph_le_lem_1416 : CoreArithmeticNs3798 z (card H + 4) (UniformBounds z H) := by
  have matrix_linear_ne_zero_lem_38 := hz.out
  have h1 : card H ≤ z ^ card H := (Nat.lt_pow_self (by omega)).le
  show card (UniformBounds z H) ≤ _
  simp only [UniformBounds, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit]
  calc z * card H * (2 + 1) ≤ z * z ^ card H * (z * z) := by gcongr; nlinarith
    _ ≤ z ^ (card H + 4) := by
      rw [show card H + 4 = 1 + card H + 2 + 1 by ring, pow_add, pow_add, pow_add, pow_one, pow_two]
      exact Nat.le_mul_of_pos_right _ (by omega)

lemma sum_le_lem_988 (h β ld : ℕ) (s : tensorLiouvilleDef_140) : combinatoricsGraphDef_360 h β ld s ≤ ld + 1 + 2 * β * h := by
  cases s <;> simp [combinatoricsGraphDef_360]

private lemma combinatorics_graph_eq_lem_3556 : CoreArithmeticNs3798 z (2 * card H + card (H × G) + 10) ((H × G) × Fin z) := by
  have matrix_linear_ne_zero_lem_38 := hz.out
  show card ((H × G) × Fin z) ≤ _
  rw [Fintype.card_prod (H × G), Fintype.card_fin]
  calc card (H × G) * z ≤ z ^ card (H × G) * z := by gcongr; exact (Nat.lt_pow_self (by omega)).le
    _ = z ^ (card (H × G) + 1) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

private lemma combinatorics_graph_eq_lem_1294 : CoreArithmeticNs3798 z (2 * card H + card (H × G) + 10) (UniformBounds z H ⊕ Option (Fin z × H)) := by
  have matrix_linear_ne_zero_lem_38 := hz.out
  have hX : card (UniformBounds z H) ≤ z ^ (card H + 4) := combinatorics_graph_le_lem_1416
  have hY : card (Fin z × H) ≤ card (UniformBounds z H) := by
    simp only [UniformBounds, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_unit]; omega
  have h1 : 1 ≤ z ^ (card H + 4) := Nat.one_le_pow _ _ (by omega)
  show card (UniformBounds z H ⊕ Option (Fin z × H)) ≤ _
  rw [Fintype.card_sum, Fintype.card_option]
  calc card (UniformBounds z H) + (card (Fin z × H) + 1) ≤ z ^ 2 * z ^ (card H + 4) := by
        nlinarith [Nat.pow_le_pow_left matrix_linear_ne_zero_lem_38 2]
    _ = z ^ (card H + 6) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

variable {r : (R → F) → ℕ} (hr : CoreArithmeticNs1426 Γ c r) (mvpolyPolyDef_504 : UniformBounds z H → R)
include hr

lemma sum_eq_lem_1598 : CoreArithmeticNs1426 Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => ∑ i, IsCombinatoricsGraphLtPred12 β ld (r ω) (fun i => ω (mvpolyPolyDef_504 i)) i := by
  refine sum_eq_lem_940 hr mvpolyPolyDef_504 (fun i n t => if i.1.1 < n ∧ t = 1 then combinatoricsGraphDef_360 (card H) β ld (combinatoricsGraphDef_516 i.2) else 0) combinatorics_graph_le_lem_1416
    fun i n t => ?_
  split_ifs
  exacts [sum_le_lem_988 .., Nat.zero_le _]

lemma combinatorics_graph_eq_lem_188 (i : UniformBounds z H) : CoreArithmeticNs1426 Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => IsTensorLiouvilleLtPred (IsCombinatoricsGraphLtPred12 β ld (r ω) fun i => ω (mvpolyPolyDef_504 i)) i := by
  refine sum_eq_lem_940 hr mvpolyPolyDef_504 (fun j n t => if Fintype.equivFin _ j < Fintype.equivFin _ i then
    if j.1.1 < n ∧ t = 1 then combinatoricsGraphDef_360 (card H) β ld (combinatoricsGraphDef_516 j.2) else 0 else 0) combinatorics_graph_le_lem_1416 fun j n t => ?_
  split_ifs
  exacts [sum_le_lem_988 .., Nat.zero_le _, Nat.zero_le _]


lemma abs_eq_lem_1462 (i : Option (Fin z × H)) : CoreArithmeticNs1426 Γ (2 * c + 2 * card H + 2000) fun ω => schemes_curves_prop_lem_1272 (r ω) (fun i => ω (mvpolyPolyDef_504 i)) i := by
  cases i with
  | none =>
    have := (hr.card_le_of_mvpoly_poly_lem_20 mvpolyPolyDef_504 (fun j n t => ¬ j.1.1 < n ∧ t = 1) combinatorics_graph_le_lem_1416).map (· ≠ 0)
    refine (this.mono ?_).congr fun ω => ?_
    · omega
    · simp only [schemes_curves_prop_lem_1272]; congr 2; ext; simp
  | some j =>
    exact ((hr.mvpoly_poly_eq_lem_28 (CoreArithmeticNs1426.coreArithmeticDef_34 fun t : Bool ⊕ Unit => CoreArithmeticNs1426.core_arithmetic_eq_lem_110 (Γ := Γ) (mvpolyPolyDef_504 (j, t)))).map
      fun p => j.1 < p.1 ∧ ¬ IsCombinatoricsGraphIffPred32 p.2).mono (by simp; omega)

lemma combinatorics_graph_eq_lem_1868 (fl : G → Equiv.Perm H) (A : H → IsLogSumNeZeroPred6 𝓦.W H G β ld) (matrix_linear_eq_lem_2250 : H → Fin z × H → Bool × Fin β → Λ)
    (v : H) (i : UniformBounds z H ⊕ Option (Fin z × H)) : CoreArithmeticNs1426 Γ (3 * c + 2 * (card H + (ld + 1 + 2 * β * card H)) + 2000)
    fun ω => combinatoricsGraphDef_530 fl A matrix_linear_eq_lem_2250 (r ω) (fun i => ω (mvpolyPolyDef_504 i)) v i := by
  cases i with
  | inl i =>
    exact ((hr.mvpoly_poly_eq_lem_28 ((CoreArithmeticNs1426.core_arithmetic_eq_lem_110 (Γ := Γ) (mvpolyPolyDef_504 i)).mvpoly_poly_eq_lem_28 (combinatorics_graph_eq_lem_188 hr mvpolyPolyDef_504 (β := β) (ld := ld) i))).map fun p =>
      coreArithmeticDef_592 (core_arithmetic_eq_lem_258 fl) (fun v w => A i.1.2 (combinatoricsGraphDef_516 i.2) v fun l => w (l.map (matrix_linear_eq_lem_2250 v i.1) id))
        (i.1.1 < p.1 ∧ p.2.1 = 1) p.2.2 v).mono (by omega)
  | inr i =>
    have := (abs_eq_lem_1462 hr mvpolyPolyDef_504 i).map fun p (_ : Λ ⊕ (H × G) × Fin z → 𝓦.W) => (propIndicator (¬ p) : ConvexMeasureNs1494)
    exact this.mono (by omega)
end combinatorics_graph_prop_lem_1000

section IsConvexMeasureExistsPred58
variable {R U X' H : Type} [Fintype R] [Fintype U] [Fintype X'] [Fintype H] {convexMeasureDef_462 : R → Option (ℕ × Bool)}
  {σ i z : ℕ}

abbrev combinatoricsGraphDef_502 (convexMeasureDef_462 : R → Option (ℕ × Bool)) (U : Type) (i : ℕ) : R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim convexMeasureDef_462 fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma sum_le_lem_602 {ω} (h : CoreArithmeticNs3170 σ (combinatoricsGraphDef_502 convexMeasureDef_462 U i) ω) (c : Bool) : absDef (fun u : U => ω (.inr (u, .inl c)) = 1) ≤ σ := by
  refine le_trans ?_ (h (i, c))
  refine Finset.card_le_card_of_injOn (fun u => .inr (u, .inl c)) (fun u hu => ?_) fun u _ v _ e => ?_
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨by simp [combinatoricsGraphDef_502], hu⟩
  · simpa using e

lemma sum_le_lem_1546 {ω} (h : CoreArithmeticNs3170 σ (combinatoricsGraphDef_502 convexMeasureDef_462 (X' × Fin z × H) i) ω) (r : X' → ℕ) :
    ∑ o, IsCombinatoricsGraphLePred68 (r o) (fun i : UniformBounds z H => ω (.inr ((o, i.1), i.2))) ≤ 2 * σ := by
  calc ∑ o, IsCombinatoricsGraphLePred68 (r o) (fun i : UniformBounds z H => ω (.inr ((o, i.1), i.2)))
      ≤ ∑ o, ∑ j : Fin z × H, ∑ c : Bool, (if ω (.inr ((o, j), .inl c)) = 1 then 1 else 0) := by
        gcongr with o
        rw [IsCombinatoricsGraphLePred68, sum_eq_lem_294, Fintype.sum_prod_type]
        gcongr with j _ c
        split_ifs <;> simp_all
    _ = ∑ c : Bool, ∑ u : X' × Fin z × H, (if ω (.inr (u, .inl c)) = 1 then 1 else 0) := by
        conv_rhs => rw [Finset.sum_comm, Fintype.sum_prod_type]
    _ ≤ ∑ _c : Bool, σ := by
        gcongr with c
        rw [← sum_eq_lem_294]
        exact sum_le_lem_602 h c
    _ = 2 * σ := by simp

lemma sum_le_lem_1490 {β ld : ℕ} {ω} (h : CoreArithmeticNs3170 σ (combinatoricsGraphDef_502 convexMeasureDef_462 (X' × Fin z × H) i) ω) (r : X' → ℕ) (hr : ∀ o, r o ≤ z) :
    ∑ o, (∑ j, IsCombinatoricsGraphLtPred12 β ld (r o) (fun i : UniformBounds z H => ω (.inr ((o, i.1), i.2))) j) ^ 2 ≤
      2 * ∑ o, (r o * card H * (ld + 1)) ^ 2 + 8 * card H * (2 * β * card H) ^ 2 * (z * σ) := by
  set core_arithmetic_eq_lem_15176 := fun o => IsCombinatoricsGraphLePred68 (r o) (fun i : UniformBounds z H => ω (.inr ((o, i.1), i.2)))
  have key : ∀ o, (∑ j, IsCombinatoricsGraphLtPred12 β ld (r o) (fun i : UniformBounds z H => ω (.inr ((o, i.1), i.2))) j) ^ 2 ≤
      2 * (r o * card H * (ld + 1)) ^ 2 + 2 * (2 * β * card H) ^ 2 * (2 * z * card H) * core_arithmetic_eq_lem_15176 o := by
    intro o
    have h1 := sum_le_lem_454 (β := β) (ld := ld) (r := r o) fun i : UniformBounds z H => ω (.inr ((o, i.1), i.2))
    have h2 : core_arithmetic_eq_lem_15176 o ≤ 2 * z * card H :=
      (sum_le_lem_976 _).trans (by have := hr o; nlinarith)
    set S := ∑ j, IsCombinatoricsGraphLtPred12 β ld (r o) (fun i : UniformBounds z H => ω (.inr ((o, i.1), i.2))) j
    set a := r o * card H * (ld + 1)
    set B := 2 * β * card H
    have h3 : (B * core_arithmetic_eq_lem_15176 o) ^ 2 ≤ B ^ 2 * (2 * z * card H) * core_arithmetic_eq_lem_15176 o := by
      rw [mul_pow, sq (core_arithmetic_eq_lem_15176 o), mul_assoc]; gcongr
    change S ≤ a + B * core_arithmetic_eq_lem_15176 o at h1
    have h4 : (a + B * core_arithmetic_eq_lem_15176 o) ^ 2 ≤ 2 * a ^ 2 + 2 * (B * core_arithmetic_eq_lem_15176 o) ^ 2 := by
      zify; nlinarith [sq_nonneg ((a : ℤ) - B * core_arithmetic_eq_lem_15176 o)]
    nlinarith [Nat.pow_le_pow_left h1 2]
  calc _ ≤ ∑ o, (2 * (r o * card H * (ld + 1)) ^ 2 + 2 * (2 * β * card H) ^ 2 * (2 * z * card H) * core_arithmetic_eq_lem_15176 o) :=
        Finset.sum_le_sum fun o _ => key o
    _ = 2 * ∑ o, (r o * card H * (ld + 1)) ^ 2 + 2 * (2 * β * card H) ^ 2 * (2 * z * card H) * ∑ o, core_arithmetic_eq_lem_15176 o := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by
        have := sum_le_lem_1546 h r
        have : 2 * (2 * β * card H) ^ 2 * (2 * z * card H) * ∑ o, core_arithmetic_eq_lem_15176 o ≤
            2 * (2 * β * card H) ^ 2 * (2 * z * card H) * (2 * σ) := by gcongr
        nlinarith
end IsConvexMeasureExistsPred58

variable {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]

def WittSubspaceNs412 {W Λ : Type} {z β : ℕ} (matrix_linear_eq_lem_2250 : H → Fin z × H → Bool × Fin β → Λ) (r : ℕ) (x : H → Λ → W) : Prop :=
  ∀ u : Fin z × H, u.1 < r → ∀ v t, x v (matrix_linear_eq_lem_2250 v u (true, t)) = x (v + u.2) (matrix_linear_eq_lem_2250 (v + u.2) u (false, t))

theorem combinatorics_graph_exists_lem_94 (fl : G → Equiv.Perm H) (β ld c : ℕ) : ∃ c', c ≤ c' ∧ ∀ (𝒜 : CoreArithmeticNs3622) (X X' R Λ : Type) [Fintype X]
    [Fintype X'] [Fintype R] [Fintype Λ] (ε : X' × H ≃ X) (convexMeasureDef_462 : R → Option (ℕ × Bool))
    (V : (R → F) → (𝒜.MatrixLinearNs1324 → 𝒜.W) → ConvexMeasureNs1494) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (r : X' → (R → F) → ℕ)
    (matrix_linear_eq_lem_2250 : H → Fin 𝒜.z × H → Bool × Fin β → Λ) (N N' : ℕ), 𝒜.ConvexMeasureSitesNs2 → 𝒜.k < 𝒜.km →
    IsCombinatoricsGraphPropPred20 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) fl β ld → CoreArithmeticLawsNs 𝒜.P 𝒜.k 𝒜.f convexMeasureDef_462 V → (∀ o, CoreArithmeticNs1426 𝒜.Γ c (r o)) →
    (∀ o κ, c' * r o κ ≤ 𝒜.z) → card R ≤ 𝒜.nb → card X * 𝒜.Γ.matrix_linear_le_lem_4 c' ≤ 𝒜.nb →
    (∀ κ, CoreArithmeticNs3170 𝒜.σ₁ convexMeasureDef_462 κ → ∑ o, (r o κ + 1) ≤ N') →
    AbelianHeightsNs16 𝒜 c N (CoreArithmeticNs3170 𝒜.σ₁ convexMeasureDef_462) V (fun κ a => propIndicator (q κ a ∧ ∀ o, WittSubspaceNs412 matrix_linear_eq_lem_2250 (r o κ) fun v => a (ε (o, v)))) →
    ∃ (R' Λ' : Type) (_ : Fintype R') (_ : Fintype Λ') (IsCombinatoricsGraphLtPred34 : R' → Option (ℕ × Bool))
      (V' : (R' → F) → (𝒜.MatrixLinearNs1324 → 𝒜.W) → ConvexMeasureNs1494) (ι : R → R') (μ : Λ → Λ') (M : X' → (R' → F) → ℕ)
      (cm : H → (H × G) × Fin 𝒜.z → Λ'), card R' ≤ card R + 3 * card X * 𝒜.z ∧ CoreArithmeticLawsNs 𝒜.P (𝒜.k + 1) 𝒜.f IsCombinatoricsGraphLtPred34 V' ∧
      (∀ ω, CoreArithmeticNs3170 𝒜.σ₁ IsCombinatoricsGraphLtPred34 ω → CoreArithmeticNs3170 𝒜.σ₁ convexMeasureDef_462 fun i => ω (ι i)) ∧ (∀ o, CoreArithmeticNs1426 𝒜.Γ c' (M o)) ∧
      (∀ o ω, M o ω ≤ c' * r o fun i => ω (ι i)) ∧
      (∀ ω, CoreArithmeticNs3170 𝒜.σ₁ IsCombinatoricsGraphLtPred34 ω → ∑ o, M o ω ^ 2 ≤
        2 * ∑ o, ((r o fun i => ω (ι i)) * card H * (ld + 1)) ^ 2 + c' * (𝒜.z * 𝒜.σ₁)) ∧
      AbelianHeightsNs16 (𝒜.next 1) c' (N + c' * N') (CoreArithmeticNs3170 𝒜.σ₁ IsCombinatoricsGraphLtPred34) V' fun ω (a : X → Λ' → 𝒜.W) =>
        propIndicator (q (fun i => ω (ι i)) (fun x l => a x (μ l)) ∧
          ∀ o, PolynomialRingsNs712 (combinatoricsGraphDef_280 fl) (fun _ => M o ω) fun v s => a (ε (o, v)) (cm v s)) := by
  classical
  refine ⟨c + (3 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 2000) + 4 * card H + card (H × G) + 20 +
    card H * (ld + 1 + 4 * β * card H) +
    card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) +
    8 * card H * (2 * β * card H) ^ 2, by omega, ?_⟩
  intro 𝒜 X X' R Λ _ _ _ _ ε convexMeasureDef_462 V q r matrix_linear_eq_lem_2250 N N' h_step_hyp_7150 hk h_mem_hyp_4030 h_step_hyp_40020 h_step_hyp_29070 h_ne_zero_hyp_1034 h1 h2 hN' hst
  have := 𝒜.hz
  have matrix_linear_ne_zero_lem_38 := 𝒜.hz.out
  set L := card H * (ld + 1 + 4 * β * card H) with hL
  set n₁ := card H * (card H * card G * L + 4 * card H + 1) with hn₁
  set c₁ := 3 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 2000 with hc₁
  set K := 8 * card H * (2 * β * card H) ^ 2 with hK
  generalize hc' : c + c₁ + 4 * card H + card (H × G) + 20 + L + n₁ + K = c' at h_ne_zero_hyp_1034 h2 ⊢
  have hX : card X = card X' * card H := by rw [← Fintype.card_prod]; exact (Fintype.card_congr ε).symm
  have deriv_card_coeff_prop_lem : 𝒜.z ≤ 𝒜.Γ.matrix_linear_le_lem_4 c' :=
    le_trans (le_trans (by simp) (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ c'))) core_arithmetic_le_lem_266
  have hD : 𝒜.𝓕.D = 𝒜.P.MatrixLinearNs718.D := h_step_hyp_7150.1
  choose A hA h_le_hyp_8720 using h_mem_hyp_4030
  have hst' : AbelianHeightsNs16 𝒜 c N (CoreArithmeticNs3170 𝒜.σ₁ convexMeasureDef_462) V fun κ a => propIndicator (q κ a) * ∏ u : X' × Fin 𝒜.z × H,
      propIndicator ((u.2.1 : ℕ) < r u.1 κ → ∀ v t, a (ε (u.1, v)) (matrix_linear_eq_lem_2250 v u.2 (true, t)) =
        a (ε (u.1, v + u.2.2)) (matrix_linear_eq_lem_2250 (v + u.2.2) u.2 (false, t))) :=
    hst.congr fun κ a => by
      rw [prod_eq_lem_438, tensor_liouville_eq_zero_lem_10]
      exact core_arithmetic_eq_lem_7614 ⟨fun h => ⟨h.1, fun o j => h.2 (o, j)⟩, fun h => ⟨h.1, fun u => h.2 u.1 u.2⟩⟩
  have hg : ∀ κ (a : X → Λ → 𝒜.W) (u : X' × Fin 𝒜.z × H),
      CoreArithmeticNs1322 𝒜.P.MatrixLinearNs718.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p ((u.2.1 : ℕ) < r u.1 κ → ∀ v t, a (ε (u.1, v)) (matrix_linear_eq_lem_2250 v u.2 (true, t)) =
        a (ε (u.1, v + u.2.2)) (matrix_linear_eq_lem_2250 (v + u.2.2) u.2 (false, t)))
      (fun s => if (u.2.1 : ℕ) < r u.1 κ then
        IsAbsSumProdNeZeroPred (𝓦 := 𝒜.coreArithmeticDef_174) fl (A u.2.2) (fun v t => a (ε (u.1, v)) (matrix_linear_eq_lem_2250 v u.2 t)) s else propIndicator (s = none)) := by
    intro κ a u
    by_cases hact : (u.2.1 : ℕ) < r u.1 κ
    · simp only [hact, ite_true, true_imp_iff]
      rw [← hD]
      exact hA u.2.2 fun v t => a (ε (u.1, v)) (matrix_linear_eq_lem_2250 v u.2 t)
    · simp only [hact, ite_false, false_imp_iff]
      exact CoreArithmeticNs1322.core_arithmetic_eq_lem_36 _
  have h3 : card (X' × Fin 𝒜.z × H) ≤ 𝒜.nb := by
    refine le_trans ?_ h2
    rw [hX, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    calc card X' * (𝒜.z * card H) = card X' * card H * 𝒜.z := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ deriv_card_coeff_prop_lem
  obtain ⟨V', h_step_hyp_22980, h_step_hyp_32506⟩ := AbelianHeightsNs16.matrix_linear_eq_lem_192 (U := X' × Fin 𝒜.z × H) (B := Unit) h_step_hyp_7150 hk h_step_hyp_40020 q _ _
    (fun κ a u b => tensorLiouvilleDef_16 ((u.2.1 : ℕ) < r u.1 κ)
      (IsAbsSumProdNeZeroPred (𝓦 := 𝒜.coreArithmeticDef_174) fl (A u.2.2) (fun v t => a (ε (u.1, v)) (matrix_linear_eq_lem_2250 v u.2 t))) b)
    hg (fun κ a u s => by convert combinatorics_graph_eq_of_sum_lem_46 _ _ s) (fun κ a u b h0 h1 => combinatorics_graph_eq_zero_lem_624 _ _ h0 h1) h1
    (le_trans (Nat.mul_le_mul_left _ (core_arithmetic_le_lem_6024 (by omega))) h2) h3 hst'
  have : Nonempty H := ⟨0⟩
  have h_step_hyp_13738 : AbelianHeightsNs16 (𝒜.next 1) c N (CoreArithmeticNs3170 𝒜.σ₁ (combinatoricsGraphDef_502 convexMeasureDef_462 (X' × Fin 𝒜.z × H) (𝒜.P.i₀ + 𝒜.k))) V'
      fun ω (a : X → Λ → 𝒜.W) => propIndicator (q (fun i => ω (.inl i)) a) * ∏ _u : Unit, ∏ o : X',
        (fun x : H → Λ → 𝒜.W => ∏ j : Fin 𝒜.z × H, tensorLiouvilleDef_16 ((j.1 : ℕ) < r o fun i => ω (.inl i))
          (IsAbsSumProdNeZeroPred (𝓦 := (𝒜.next 1).coreArithmeticDef_174) fl (A j.2) fun v t => x v (matrix_linear_eq_lem_2250 v j t)) fun t => ω (.inr ((o, j), t)))
          fun v => a (ε (o, v)) :=
    h_step_hyp_32506.congr fun ω a => by
      rw [Fintype.prod_unique, Fintype.prod_prod_type]
      rfl
  have hA' : ∀ q s v, (𝒜.next 1).coreArithmeticDef_174.ArtinGaloisNs1958 _ (A q s v) := h_le_hyp_8720
  have h_eq_hyp_698 : ∀ o (ω : R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F),
      ∑ i, IsCombinatoricsGraphLtPred12 β ld (r o fun i => ω (.inl i)) (fun i : UniformBounds 𝒜.z H => ω (.inr ((o, i.1), i.2))) i ≤
        c' * r o fun i => ω (.inl i) :=
    fun o ω => (sum_le_lem_476 _).trans (Nat.mul_le_mul_right _ (by omega))
  have matrix_linear_le_lem_2040 : ∀ (_ : Unit) o v (s : (H × G) × Fin 𝒜.z), CoreArithmeticNs1426 𝒜.Γ c₁ fun ω : R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F =>
      (∃ b, combinatoricsGraphDef_280 fl s.1 b = v) ∧ (s.2 : ℕ) <
        ∑ i, IsCombinatoricsGraphLtPred12 β ld (r o fun i => ω (.inl i)) (fun i : UniformBounds 𝒜.z H => ω (.inr ((o, i.1), i.2))) i := by
    intro _ o v s
    refine ((sum_eq_lem_1598 (β := β) (ld := ld) ((h_step_hyp_29070 o).comp Sum.inl)
      (fun i : UniformBounds 𝒜.z H => Sum.inr ((o, i.1), i.2))).map fun n => (∃ b, combinatoricsGraphDef_280 fl s.1 b = v) ∧ (s.2 : ℕ) < n).mono ?_
    omega
  have polynomial_rings_le_lem_1078 : ∀ (_ : Unit) o v (i : UniformBounds 𝒜.z H ⊕ Option (Fin 𝒜.z × H)),
      CoreArithmeticNs1426 𝒜.Γ c₁ fun ω : R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F =>
        combinatoricsGraphDef_530 (𝓦 := (𝒜.next 1).coreArithmeticDef_174) fl A matrix_linear_eq_lem_2250 (r o fun i => ω (.inl i)) (fun i : UniformBounds 𝒜.z H => ω (.inr ((o, i.1), i.2))) v i := by
    intro _ o v i
    refine (combinatorics_graph_eq_lem_1868 (𝓦 := (𝒜.next 1).coreArithmeticDef_174) (β := β) (ld := ld) ((h_step_hyp_29070 o).comp Sum.inl) (fun i : UniformBounds 𝒜.z H => Sum.inr ((o, i.1), i.2)) fl A matrix_linear_eq_lem_2250 v i).mono ?_
    omega
  have h_eq_hyp_8004 : ∀ (_ : Unit) o (ω : R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F),
      CoreArithmeticNs1002 (𝓦 := (𝒜.next 1).coreArithmeticDef_174) (card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) *
               ((r o fun i => ω (.inl i)) + 1)) (combinatoricsGraphDef_280 fl)
        (fun _ => ∑ i, IsCombinatoricsGraphLtPred12 β ld (r o fun i => ω (.inl i)) (fun i : UniformBounds 𝒜.z H => ω (.inr ((o, i.1), i.2))) i)
        (fun x : H → Λ → 𝒜.W => ∏ j : Fin 𝒜.z × H, tensorLiouvilleDef_16 ((j.1 : ℕ) < r o fun i => ω (.inl i))
          (IsAbsSumProdNeZeroPred (𝓦 := (𝒜.next 1).coreArithmeticDef_174) fl (A j.2) fun v t => x v (matrix_linear_eq_lem_2250 v j t)) fun t => ω (.inr ((o, j), t)))
        (id : (H × G) × Fin 𝒜.z → _)
        (fun v (s : (H × G) × Fin 𝒜.z) => (∃ b, combinatoricsGraphDef_280 fl s.1 b = v) ∧ (s.2 : ℕ) <
          ∑ i, IsCombinatoricsGraphLtPred12 β ld (r o fun i => ω (.inl i)) (fun i : UniformBounds 𝒜.z H => ω (.inr ((o, i.1), i.2))) i)
        (combinatoricsGraphDef_530 (𝓦 := (𝒜.next 1).coreArithmeticDef_174) fl A matrix_linear_eq_lem_2250 (r o fun i => ω (.inl i))
          fun i : UniformBounds 𝒜.z H => ω (.inr ((o, i.1), i.2))) :=
    fun _ o ω => sum_prod_lt_lem_2 (𝓦 := (𝒜.next 1).coreArithmeticDef_174) (r := r o fun i => ω (.inl i)) fl A hA' matrix_linear_eq_lem_2250
      (fun i : UniformBounds 𝒜.z H => ω (.inr ((o, i.1), i.2))) ((h_eq_hyp_698 o ω).trans (h_ne_zero_hyp_1034 o _))
  have hU : CoreArithmeticNs3798 𝒜.z (2 * card H + card (H × G) + 10) ((H × G) × Fin 𝒜.z) := combinatorics_graph_eq_lem_3556
  have hC : CoreArithmeticNs3798 𝒜.z (2 * card H + card (H × G) + 10) (UniformBounds 𝒜.z H ⊕ Option (Fin 𝒜.z × H)) := combinatorics_graph_eq_lem_1294
  have hrw := AbelianHeightsNs16.core_arithmetic_prop_of_inj_lem_8 (𝒜 := 𝒜.next 1) (Q := Unit) (IsValIffPred14 := X') (IsFinrankSumSubmoduleIffPred := H) (P := H × G) (en := combinatoricsGraphDef_280 fl)
    (U := (H × G) × Fin 𝒜.z) (C' := UniformBounds 𝒜.z H ⊕ Option (Fin 𝒜.z × H)) (c₁ := c₁)
    (c₂ := 2 * card H + card (H × G) + 10)
    (N' := card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) * N')
    hU hC (fun _ v o => ε (o, v)) (fun _ v o o' e => by simpa using ε.injective e) id
    (m := fun _ o ω => card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) *
      ((r o fun i => ω (.inl i)) + 1))
    (ld := fun _ o ω _ => ∑ i, IsCombinatoricsGraphLtPred12 β ld (r o fun i => ω (.inl i)) (fun i : UniformBounds 𝒜.z H => ω (.inr ((o, i.1), i.2))) i)
    (g := fun _ o ω (x : H → Λ → 𝒜.W) => ∏ j : Fin 𝒜.z × H, tensorLiouvilleDef_16 ((j.1 : ℕ) < r o fun i => ω (.inl i))
          (IsAbsSumProdNeZeroPred (𝓦 := (𝒜.next 1).coreArithmeticDef_174) fl (A j.2) fun v t => x v (matrix_linear_eq_lem_2250 v j t)) fun t => ω (.inr ((o, j), t)))
    (lv := fun _ o ω v (s : (H × G) × Fin 𝒜.z) => (∃ b, combinatoricsGraphDef_280 fl s.1 b = v) ∧ (s.2 : ℕ) <
          ∑ i, IsCombinatoricsGraphLtPred12 β ld (r o fun i => ω (.inl i)) (fun i : UniformBounds 𝒜.z H => ω (.inr ((o, i.1), i.2))) i)
    (op' := fun _ o ω => combinatoricsGraphDef_530 (𝓦 := (𝒜.next 1).coreArithmeticDef_174) fl A matrix_linear_eq_lem_2250 (r o fun i => ω (.inl i))
          fun i : UniformBounds 𝒜.z H => ω (.inr ((o, i.1), i.2)))
    (PolynomialRingsNs1332 := fun ω (a : X → Λ → 𝒜.W) => propIndicator (q (fun i => ω (.inl i)) a))
    (V := V') (c := c) (N := N) (ArtinGaloisNs636 := CoreArithmeticNs3170 𝒜.σ₁ (combinatoricsGraphDef_502 convexMeasureDef_462 (X' × Fin 𝒜.z × H) (𝒜.P.i₀ + 𝒜.k)))
    matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 h_eq_hyp_8004 (fun ω hω => by
      rw [Fintype.sum_unique, ← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (hN' _ (CoreArithmeticNs3170.convex_measure_eq_lem_22 hω))) h_step_hyp_13738
  have matrix_linear_eq_lem_5150 : card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) ≤ c' := by
    rw [← hc', hn₁, hL]; omega
  refine ⟨R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit), Λ ⊕ (Unit × H) × ((H × G) × Fin 𝒜.z), inferInstance,
    inferInstance, combinatoricsGraphDef_502 convexMeasureDef_462 (X' × Fin 𝒜.z × H) (𝒜.P.i₀ + 𝒜.k), V', Sum.inl, Sum.inl,
    fun o ω => ∑ i, IsCombinatoricsGraphLtPred12 β ld (r o fun i => ω (.inl i)) (fun i : UniformBounds 𝒜.z H => ω (.inr ((o, i.1), i.2))) i,
    fun v s => .inr (((), v), s), ?_, h_step_hyp_22980, fun ω hω => CoreArithmeticNs3170.convex_measure_eq_lem_22 hω, fun o => ?_, fun o ω => h_eq_hyp_698 o ω,
    fun ω hω => ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit, hX]
    apply le_of_eq; ring
  · refine (sum_eq_lem_1598 (β := β) (ld := ld) ((h_step_hyp_29070 o).comp Sum.inl)
      (fun i : UniformBounds 𝒜.z H => Sum.inr ((o, i.1), i.2))).mono ?_
    omega
  · refine (sum_le_lem_1490 (β := β) (ld := ld) hω (fun o => r o fun i => ω (.inl i))
      fun o => le_trans (Nat.le_mul_of_pos_left _ (by omega)) (h_ne_zero_hyp_1034 o _)).trans ?_
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  · refine (hrw.mono ?_ (Nat.add_le_add_left (Nat.mul_le_mul_right _ matrix_linear_eq_lem_5150) _)).congr fun ω a => ?_
    · rw [show card (Unit × H) = card H by simp]; omega
    · rw [tensor_liouville_eq_zero_lem_10]
      exact core_arithmetic_eq_lem_7614 ⟨fun h => ⟨h.1, fun _ o => h.2 o⟩, fun h => ⟨h.1, fun o => h.2 () o⟩⟩

end WalshCayleyExpander

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
