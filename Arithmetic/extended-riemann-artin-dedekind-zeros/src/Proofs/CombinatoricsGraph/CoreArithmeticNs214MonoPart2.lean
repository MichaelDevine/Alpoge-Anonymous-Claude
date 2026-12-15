module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs214CombinatoricsGraphNs734

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {𝒜 : CoreArithmeticNs3622} {D D' X X' IsValIffPred14 R Λ : Type} [Fintype D] [Fintype D'] [Fintype X] [Fintype X']
  [Fintype IsValIffPred14] [Fintype R] [Fintype Λ] {c c' nR h_step_hyp_61794 K K' N N' : ℕ} {Ψ h_step_hyp_19362 : ℝ}
  {en : D → Bool → IsValIffPred14 → X}
lemma CombinatoricsGraphNs734.mono (h : CombinatoricsGraphNs734 𝒜 c nR N en K Ψ) (hc : c ≤ c') (hR : nR ≤ h_step_hyp_61794) (hN : N ≤ N')
    (hK : K ≤ K') (hΨ : Ψ ≤ h_step_hyp_19362) :
    CombinatoricsGraphNs734 𝒜 c' h_step_hyp_61794 N' en K' h_step_hyp_19362 := by
  obtain ⟨R, Λ, _, _, cl, n, convexMeasureDef_462, V, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := h
  exact ⟨R, Λ, _, _, cl, n, convexMeasureDef_462, V, h1.trans hR, h2, h3.mono hc hN, fun k o => (h4 k o).mono hc,
    fun k o ω => (h5 k o ω).trans hK, fun ω hω => (core_arithmetic_eq_lem_23628 ω hω).trans hΨ⟩

lemma CombinatoricsGraphNs734.up (h : CombinatoricsGraphNs734 𝒜 c nR N en K Ψ) (hK : K < 𝒜.z) (hc : 2 * c + 412 ≤ c') :
    CombinatoricsGraphNs734 (𝒜.up c') 0 nR N en K Ψ := by
  obtain ⟨R, Λ, _, _, cl, n, convexMeasureDef_462, V, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := h
  exact ⟨R, Λ, _, _, cl, n, convexMeasureDef_462, V, h1, h2, (h3.mono (by omega) le_rfl).up,
    fun k o => (h4 k o).up (fun ω => (h5 k o ω).trans hK.le) hc, h5, core_arithmetic_eq_lem_23628⟩

lemma CombinatoricsGraphNs734.linear_recurrence_eq_of_computable_lem (h : CombinatoricsGraphNs734 𝒜 c nR N en K Ψ) (e : D' ≃ D) (ψ : D' → IsValIffPred14 ≃ IsValIffPred14) {en' : D' → Bool → IsValIffPred14 → X}
    (H : ∀ k b o, en' k b o = en (e k) b (ψ k o)) : CombinatoricsGraphNs734 𝒜 c nR N en' K Ψ := by
  obtain ⟨R, Λ, _, _, cl, n, convexMeasureDef_462, V, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := h
  refine ⟨R, Λ, _, _, fun k => cl (e k), fun k o => n (e k) (ψ k o), convexMeasureDef_462, V, h1, h2,
    h3.congr fun ω a => ?_, fun k o => h4 _ _, fun k o ω => h5 _ _ ω, fun ω hω => ?_⟩
  · simp only [H]
    exact congrArg _ (propext (e.surjective.forall.trans
      (forall_congr' fun k => (ψ k).surjective.forall)).symm)
  · simpa only [fun k => Equiv.sum_comp (ψ k) fun o => (n (e k) o ω : ℝ) ^ 2,
      Equiv.sum_comp e fun k => ∑ o, (n k o ω : ℝ) ^ 2] using core_arithmetic_eq_lem_23628 ω hω

lemma CombinatoricsGraphNs734.combinatorics_graph_eq_lem_5482 {e : D → Bool → Equiv.Perm X} (h : CombinatoricsGraphNs734 𝒜 c nR N (fun k b => e k b) K Ψ) (q : D' ≃ D) :
    CombinatoricsGraphNs734 𝒜 c nR N (combinatorics_graph_eq_lem_5482 fun k => e (q k) true * (e (q k) false)⁻¹) K Ψ := by
  exact h.linear_recurrence_eq_of_computable_lem q (fun k => (e (q k) false)⁻¹) fun k b o => by cases b <;> simp [CombinatoricsGraphNs1028.combinatorics_graph_eq_lem_5482]
lemma CombinatoricsGraphNs734.tensor_liouville_le_lem_6 (h : CombinatoricsGraphNs734 𝒜 c nR N en K Ψ) : 0 ≤ Ψ := by
  obtain ⟨R, Λ, _, _, cl, n, convexMeasureDef_462, V, -, -, -, -, -, core_arithmetic_eq_lem_23628⟩ := h
  exact (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _).trans (core_arithmetic_eq_lem_23628 0 (CoreArithmeticNs3170.mvpoly_poly_eq_lem_20 _ _))

lemma sum_le_lem_8 {n : D → IsValIffPred14 → ℕ} {B : ℕ} (h : ∑ k, ∑ o, (n k o : ℝ) ^ 2 ≤ Ψ)
    (h' : card IsValIffPred14 * card D * Ψ ≤ B ^ 2) :
    ∑ k, ∑ o, n k o ≤ B := by
  have hs := sq_sum_le_card_mul_sum_sq (s := (univ ×ˢ univ : Finset (D × IsValIffPred14)))
    (f := fun p => (n p.1 p.2 : ℝ))
  simp only [sum_product, card_product, card_univ, Nat.cast_mul] at hs
  have : (∑ k, ∑ o, (n k o : ℝ)) ^ 2 ≤ (B : ℝ) ^ 2 := hs.trans
    (by linarith [mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (card D : ℝ) * card IsValIffPred14)])
  exact_mod_cast (abs_le_of_sq_le_sq' this (by positivity)).2
lemma card_le_lem_712 {z m : ℕ} : card {j : Fin z // j < m} ≤ m := by
  exact (Fintype.card_le_of_injective (fun j => (⟨j.1, j.2⟩ : Fin m))
    fun a b h => Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h))).trans_eq
      (Fintype.card_fin m)

private lemma combinatorics_graph_le_lem_818 {δ : ℝ} (hδ : 0 < δ) {t r : ℕ} (ht : 1 + δ⁻¹ ≤ t) (hr : 0 < r) (u : ℕ) :
    (r : ℝ) * ((u / r + 1 : ℕ) : ℝ) ^ 2 ≤ (1 + δ) * ((u : ℝ) ^ 2 / r) + (t * r : ℕ) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hs : ((u / r : ℕ) : ℝ) ≤ u / r := Nat.cast_div_le
  push_cast
  set s : ℝ := ((u / r : ℕ) : ℝ)
  have e1 : δ * (s - δ⁻¹) ^ 2 = δ * s ^ 2 - 2 * s * (δ * δ⁻¹) + δ⁻¹ * (δ * δ⁻¹) := by ring
  rw [mul_inv_cancel₀ hδ.ne'] at e1
  have key : (s + 1) ^ 2 ≤ (1 + δ) * s ^ 2 + t := by
    nlinarith [mul_nonneg hδ.le (sq_nonneg (s - δ⁻¹))]
  have hrs : r * s ≤ u := by rwa [le_div_iff₀' hr'] at hs
  have hsq : r * s ^ 2 ≤ u ^ 2 / r := by
    rw [le_div_iff₀ hr']
    nlinarith [mul_le_mul hrs hrs (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left key hr'.le,
    mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ 1 + δ)]

private lemma combinatorics_graph_prop_lem_394 {𝓦 : CoreArithmeticNs2594} {z : ℕ} (β : AbelianHeightsNs314 z Λ) :
    CoreArithmeticNs3162 (𝓦 := 𝓦) (3 * β.1) (fun _ : Unit => id) (fun _ => β.convexMeasureDef_8) fun x =>
      propIndicator (∀ j : Fin z, j < β.1 → x β.2.1.1 (β.2.2 false j) = x β.2.1.2 (β.2.2 true j)) := by
  refine (((CoreArithmeticNs2910.core_arithmetic_eq_lem_258 (𝓦 := 𝓦) (P := Unit) (en := fun _ => id) (J := {j : Fin z // j < β.1})
    (a := fun _ => β.2.1.1) (b := fun _ => β.2.1.2)
    (fun _ => if β.2.1.1 = β.2.1.2 then none else some ())
      fun _ => ?_) _ (fun j => β.2.2 false j.1) fun j => β.2.2 true j.1).mono
        (by have := card_le_lem_712 (z := z) (m := β.1); omega) fun _ => ?_).congr fun x => ?_
  · split_ifs with h <;> simp [h]
  · simp only [AbelianHeightsNs314.convexMeasureDef_8]; split_ifs with h <;> simp [h, card_le_lem_712]
  · simp only [Subtype.forall]

theorem norm (Q B : Type) [Fintype Q] [Fintype B] (r : Q → ℕ) (hr : ∀ q, 0 < r q) (c : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c', ∀ (𝒜 : CoreArithmeticNs3622) (X IsValIffPred14 R Λ : Type) [Fintype X] [Fintype IsValIffPred14] [Fintype R] [Fintype Λ]
    (witt_subspace_prop_lem_328 : Q → Bool → IsValIffPred14 → X) (ν : Q → B → IsValIffPred14 → (R → F) → AbelianHeightsNs314 𝒜.z Λ) (K N coreArithmeticDef_382 : ℕ) (Ψ : ℝ)
    (convexMeasureDef_462 : R → Option (ℕ × Bool)) (V : (R → F) → (𝒜.MatrixLinearNs1324 → 𝒜.W) → ConvexMeasureNs1494), CoreArithmeticLawsNs 𝒜.P 𝒜.k 𝒜.f convexMeasureDef_462 V →
    (∀ q v, (witt_subspace_prop_lem_328 q v).Injective) → (∀ q b o, CoreArithmeticNs1426 𝒜.Γ c (ν q b o)) →
    AbelianHeightsNs16 𝒜 c N (CoreArithmeticNs3170 𝒜.σ₁ convexMeasureDef_462) V (fun ω (a : X → Λ → 𝒜.W) =>
      propIndicator (∀ q o b (j : Fin 𝒜.z), j < (ν q b o ω).1 →
      a (witt_subspace_prop_lem_328 q (ν q b o ω).2.1.1 o) ((ν q b o ω).2.2 false j) =
        a (witt_subspace_prop_lem_328 q (ν q b o ω).2.1.2 o) ((ν q b o ω).2.2 true j))) →
    (∀ q b o ω, (ν q b o ω).1 ≤ K) → c' * (K + 1) < 𝒜.z →
    (∀ ω, CoreArithmeticNs3170 𝒜.σ₁ convexMeasureDef_462 ω → ∑ q, ∑ o, ∑ b, (ν q b o ω).1 ≤ coreArithmeticDef_382) →
    (∀ ω, CoreArithmeticNs3170 𝒜.σ₁ convexMeasureDef_462 ω → ∑ q, ∑ o, (∑ b, ((ν q b o ω).convexMeasureDef_8 : ℝ)) ^ 2 / r q ≤ Ψ) →
    CombinatoricsGraphNs734 𝒜 c' (card R) (N + 6 * coreArithmeticDef_382) (fun k : Σ q, Fin (r q) => witt_subspace_prop_lem_328 k.1) (c' * (K + 1))
      ((1 + δ) * Ψ + c' * card IsValIffPred14) := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ, 1 + δ⁻¹ ≤ t := exists_nat_ge _
  obtain ⟨c', hc'⟩ : ∃ c', c' = 3 * card B + 1 + (c + card (Q × Bool) + (card B * (c + 2) + c) +
    card (Fin (∑ q, r q)) + 5) + t * ∑ q, r q := ⟨_, rfl⟩
  refine ⟨c', fun 𝒜 X IsValIffPred14 R Λ _ _ _ _ witt_subspace_prop_lem_328 ν K N coreArithmeticDef_382 Ψ convexMeasureDef_462 V hR core_arithmetic_eq_lem_15176 hν hS hK hz hW hΨ => ?_⟩
  have hrq : ∀ q, r q ≤ ∑ q, r q := fun q => single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ q)
  let ld := fun q (T : B → AbelianHeightsNs314 𝒜.z Λ) (p : Fin (∑ q, r q)) =>
    if (p : ℕ) < r q then (∑ b, (T b).convexMeasureDef_8) / r q + 1 else 0
  let m := fun (_ : Q) (T : B → AbelianHeightsNs314 𝒜.z Λ) => ∑ b, 3 * (T b).1
  let g := fun (_ : Q) (T : B → AbelianHeightsNs314 𝒜.z Λ) (x : Bool → Λ → 𝒜.W) => ∏ b,
    (propIndicator (∀ j : Fin 𝒜.z, j < (T b).1 → x (T b).2.1.1 ((T b).2.2 false j) =
      x (T b).2.1.2 ((T b).2.2 true j)) : ConvexMeasureNs1494)
  have hw : ∀ q o ω, ∑ b, (ν q b o ω).convexMeasureDef_8 ≤ card B * K := fun q o ω =>
    (sum_le_card_nsmul _ _ _ fun b _ => show (ν q b o ω).convexMeasureDef_8 ≤ K by
      unfold AbelianHeightsNs314.convexMeasureDef_8; split_ifs <;> simp [hK]).trans_eq (by simp)
  have h_diff_hyp_84 : ∀ q o ω p, ld q (fun b => ν q b o ω) p ≤ c' * (K + 1) := fun q o ω p => by
    refine le_trans ?_ (combinatorics_graph_le_lem_844 (by omega : card B < c'))
    simp only [ld]; split_ifs
    exacts [Nat.add_le_add_right ((Nat.div_le_self _ _).trans (hw q o ω)) 1, Nat.zero_le _]
  have h_norm_le_hyp_160 : ∀ q o ω, m q (fun b => ν q b o ω) ≤ 𝒜.z := fun q o ω => by
    have := combinatorics_graph_le_lem_844 (K := K) (by omega : 3 * card B < c')
    have : m q (fun b => ν q b o ω) ≤ card B * (3 * K) :=
      (sum_le_card_nsmul _ _ _ fun b _ => Nat.mul_le_mul_left 3 (hK q b o ω)).trans_eq (by simp)
    nlinarith
  have h1 := AbelianHeightsNs16.rw (IsFinrankSumSubmoduleIffPred := Bool) (en := fun _ : Fin (∑ q, r q) => id) witt_subspace_prop_lem_328 core_arithmetic_eq_lem_15176
    (ν := fun q o ω b => ν q b o ω)
    (fun q o => CoreArithmeticNs1426.coreArithmeticDef_34 fun b => hν q b o) g ld m (fun q o ω =>
      ⟨fun p => (h_diff_hyp_84 q o ω p).trans hz.le, h_norm_le_hyp_160 q o ω,
      (CoreArithmeticNs3162.sum_prod_mem_of_mvpoly_poly_lem fun b => combinatorics_graph_prop_lem_394 _).split (by
        simp only [ld, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul,
          Fin.card_filter_val_lt,
          min_eq_right (hrq q)]
        exact (Nat.lt_mul_div_succ _ (hr q)).le)⟩)
    (N' := 3 * coreArithmeticDef_382) (fun ω hω => by simp only [m, ← mul_sum]; exact Nat.mul_le_mul_left 3 (hW ω hω))
    (PolynomialRingsNs1332 := fun _ _ => 1) (hS.congr fun ω a => by simp only [one_mul, g, prod_eq_lem_438])
  refine ⟨R, Λ ⊕ (Q × Bool) × (Fin (∑ q, r q) × Fin 𝒜.z ⊕ Fin 𝒜.z), inferInstance, inferInstance,
    fun k b j => .inr ((k.1, b), .inl (Fin.castLE (hrq k.1) k.2, j)),
    fun k o ω => ld k.1 (fun b => ν k.1 b o ω) (Fin.castLE (hrq k.1) k.2), convexMeasureDef_462, V, le_rfl, hR,
    (h1.mono (by omega) (by simp only [Fintype.card_bool]; omega)).congr fun ω a => ?_,
    fun k o => ((CoreArithmeticNs1426.coreArithmeticDef_34 fun b => hν k.1 b o).map
      fun T => ld k.1 T (Fin.castLE (hrq k.1) k.2)).mono (by omega),
    fun k o ω => h_diff_hyp_84 _ _ _ _, fun ω hω => ?_⟩
  · simp only [one_mul]
    refine congrArg _ (propext ⟨fun H q o p j hj => ?_, fun H k o j hj => H k.1 o _ j hj⟩)
    have hp : (p : ℕ) < r q := by by_contra hp; simp [ld, hp] at hj
    exact H ⟨q, ⟨p, hp⟩⟩ o j hj
  · simp only [ld, Fin.coe_castLE, Fin.is_lt, if_true, Fintype.sum_sigma, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_sum]
    refine (sum_le_sum fun q _ => sum_le_sum fun o _ => combinatorics_graph_le_lem_818 hδ ht (hr q) _).trans ?_
    have ht' : (t : ℝ) * ∑ q, (r q : ℝ) ≤ c' := by exact_mod_cast (by omega : t * ∑ q, r q ≤ c')
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]; push_cast
    simp only [← mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left (hΨ ω hω) (by linarith : (0 : ℝ) ≤ 1 + δ),
      mul_le_mul_of_nonneg_left ht' (by positivity : (0 : ℝ) ≤ card IsValIffPred14)]

theorem combinatorics_graph_prop_lem_6 (D L MatrixLinearNs1560 C : Type) [Fintype D] [Fintype C] (hC : 2 * card D < card C)
    [Fintype L] [AddCommGroup L] [Fintype MatrixLinearNs1560] (convexMeasureDef_462 : L ≃ MatrixLinearNs1560)
    (c : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ c', ∀ (𝒜 : CoreArithmeticNs3622) (X X' : Type)
    [Fintype X] [Fintype X'] [Nonempty X']
    (π : D → Equiv.Perm X) (π' : D → Equiv.Perm X')
    (ε : X' × (C → L) ≃ X) v nR N K (B : ℕ) (Ψ : ℝ), Lift π π' ε v →
    CombinatoricsGraphNs734 𝒜 c nR N (combinatorics_graph_eq_lem_5482 π) K Ψ → c' * (K + 1) < 𝒜.z → card X * card D * Ψ ≤ B ^ 2 → ∃ h_step_hyp_19362 : ℝ,
    CombinatoricsGraphNs734 𝒜 c' nR (N + 6 * B) (fun (k : D × MatrixLinearNs1560 × MatrixLinearNs1560) b o => (combinatorics_graph_eq_lem_5482 π' k.1 b o, cond b k.2.2 k.2.1))
      (c' * (K + 1)) h_step_hyp_19362 ∧
      card X' * card MatrixLinearNs1560 ^ 2 * h_step_hyp_19362 ≤
        (1 + δ) * card X * Ψ + c' * card X' ^ 2 := by
  obtain ⟨c₁, hn⟩ := norm (D × MatrixLinearNs1560 × MatrixLinearNs1560) (C → L) (fun _ => 1) (fun _ => one_pos)
    (c + card (C → L) + 414) hδ
  refine ⟨c₁ + c₁ * card MatrixLinearNs1560 ^ 2, fun 𝒜 X X' _ _ _ π π' ε v nR N K B Ψ hL hS hz hB => ?_⟩
  obtain ⟨R, Λ, _, _, cl, n, lb, V, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := hS
  obtain ⟨χ, hχ⟩ := abs_eq_lem_500 hC π'
  obtain ⟨act, hact⟩ : ∃ act : D × MatrixLinearNs1560 × MatrixLinearNs1560 → (C → L) → X' → Prop, ∀ q f o,
      act q f o ↔ q.2 = (convexMeasureDef_462 (f (χ o)), convexMeasureDef_462 ((f + v q.1 o) (χ (π' q.1 o)))) :=
    ⟨_, fun _ _ _ => Iff.rfl⟩
  have col : ∀ {M : Type} [AddCommMonoid M] (g : D → X → M),
      ∑ q : D × MatrixLinearNs1560 × MatrixLinearNs1560, ∑ o, ∑ f, (if act q f o then g q.1 (ε (o, f)) else 0) =
        ∑ k, ∑ x, g k x := by
    intro M _ g
    rw [sum_comm]; refine (sum_congr rfl fun o _ => sum_comm).trans ?_
    simp only [Fintype.sum_prod_type, hact, sum_ite_eq', sum_ite_eq, mem_univ, if_true]
    simp only [← Equiv.sum_comp ε, Fintype.sum_prod_type]
    exact (sum_congr rfl fun o _ => sum_comm).trans sum_comm
  let witt_subspace_prop_lem_328 : D × MatrixLinearNs1560 × MatrixLinearNs1560 → Bool → X' → X' × MatrixLinearNs1560 := fun q b o => (combinatorics_graph_eq_lem_5482 π' q.1 b o, cond b q.2.2 q.2.1)
  let IsMvpolyPolyCardExistsPred10 : D × MatrixLinearNs1560 × MatrixLinearNs1560 → (C → L) → X' → ℕ → AbelianHeightsNs314 𝒜.z ((C → L) × Λ) := fun q f o m =>
    (if act q f o then m else 0, (false, decide (π' q.1 o ≠ o)),
      fun b j => (cond b (f + v q.1 o) f, cl q.1 b j))
  let ν := fun q f o ω => IsMvpolyPolyCardExistsPred10 q f o (n q.1 (ε (o, f)) ω)
  let pl : (R → F) → X → (X' × MatrixLinearNs1560) × (C → L) := fun _ x =>
    (((ε.symm x).1, convexMeasureDef_462 ((ε.symm x).2 (χ (ε.symm x).1))), (ε.symm x).2)
  have hP := (h3.norm_iff_lem (X' := X' × MatrixLinearNs1560) (c' := 0) pl (fun y => ε (y.1.1, y.2))
    (fun ω x => by simp [pl]) fun y => CoreArithmeticNs1426.const (pl 0 (ε (y.1.1, y.2)) = y)).mono
      (c' := c + card (C → L) + 414) (by omega) le_rfl
  have hl : (0 : ℝ) < card MatrixLinearNs1560 := by exact_mod_cast Fintype.card_pos_iff.2 ⟨convexMeasureDef_462 0⟩
  have hN := hn 𝒜 (X' × MatrixLinearNs1560) X' R ((C → L) × Λ) witt_subspace_prop_lem_328 ν K N B (card (C → L) / card MatrixLinearNs1560 ^ 2 * Ψ) lb V h2
    (fun q b x y h => inj_eq_lem_318 π' q.1 b (congrArg Prod.fst h))
    (fun q f o => ((h4 q.1 (ε (o, f))).map (IsMvpolyPolyCardExistsPred10 q f o)).mono (by omega))
    (hP.congr fun ω a => ?_)
    (fun q f o ω => by simp only [ν, IsMvpolyPolyCardExistsPred10]; split_ifs; exacts [h5 _ _ _, Nat.zero_le _])
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) hz)
    (fun ω hω => (col fun k x => n k x ω).trans_le (sum_le_lem_8 (core_arithmetic_eq_lem_23628 ω hω) hB)) fun ω hω => ?_
  · have hX : (card X : ℝ) = card X' * card (C → L) := by
      rw [← Fintype.card_congr ε, Fintype.card_prod, Nat.cast_mul]
    refine ⟨_, (hN.linear_recurrence_eq_of_computable_lem (Equiv.sigmaUnique _ fun _ => Fin 1).symm (fun _ => Equiv.refl _)
      fun _ _ _ => rfl).mono
      (by omega) h1 le_rfl (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) le_rfl, ?_⟩
    have e : (card X' : ℝ) * card MatrixLinearNs1560 ^ 2 *
        ((1 + δ) * (card (C → L) / card MatrixLinearNs1560 ^ 2 * Ψ) + c₁ * card X')
        = (1 + δ) * (card X' * card (C → L)) * Ψ + c₁ * card MatrixLinearNs1560 ^ 2 * card X' ^ 2 := by
      field_simp
    rw [e, hX]; push_cast
    nlinarith [(by positivity : (0 : ℝ) ≤ c₁ * card X' ^ 2)]
  · apply core_arithmetic_eq_lem_7614; constructor
    · intro H k x j hj
      obtain ⟨⟨o, f⟩, rfl⟩ := ε.surjective x
      have ha : act (k, convexMeasureDef_462 (f (χ o)), convexMeasureDef_462 ((f + v k o) (χ (π' k o)))) f o := (hact _ _ _).2 rfl
      have := H (k, convexMeasureDef_462 (f (χ o)), convexMeasureDef_462 ((f + v k o) (χ (π' k o)))) o f j
        (by simp only [ν, IsMvpolyPolyCardExistsPred10, if_pos ha]; exact hj)
      by_cases ho : π' k o = o <;> simpa [ν, IsMvpolyPolyCardExistsPred10, witt_subspace_prop_lem_328, pl, CombinatoricsGraphNs1028.combinatorics_graph_eq_lem_5482, hL.1, ho, hL.2 k o] using this
    · intro H q o f j hj
      obtain ⟨k, l1, sqrtNormIntegralDef⟩ := q
      by_cases ha : act (k, l1, sqrtNormIntegralDef) f o
      · have := H k (ε (o, f)) j (by simpa only [ν, IsMvpolyPolyCardExistsPred10, if_pos ha] using hj)
        simp only [hact, Prod.mk.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
        by_cases ho : π' k o = o <;> simpa [ν, IsMvpolyPolyCardExistsPred10, witt_subspace_prop_lem_328, pl, CombinatoricsGraphNs1028.combinatorics_graph_eq_lem_5482, hL.1, ho, hL.2 k o] using this
      · simp only [ν, IsMvpolyPolyCardExistsPred10, if_neg ha] at hj; exact absurd hj (Nat.not_lt_zero _)
  · have h_step_hyp_22994 : card MatrixLinearNs1560 = card L := (Fintype.card_congr convexMeasureDef_462).symm
    have key : ∀ q o, (∑ f, ((ν q f o ω).convexMeasureDef_8 : ℝ)) ^ 2 ≤ card (C → L) / card MatrixLinearNs1560 ^ 2 *
        ∑ f, if act q f o then (n q.1 (ε (o, f)) ω : ℝ) ^ 2 else 0 := fun q o => by
      by_cases ho : π' q.1 o = o
      · exact (by simp [ν, IsMvpolyPolyCardExistsPred10, AbelianHeightsNs314.convexMeasureDef_8, ho] : (∑ f, ((ν q f o ω).convexMeasureDef_8 : ℝ)) ^ 2 = 0).trans_le
          (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
            (sum_nonneg fun _ _ => by split_ifs <;> positivity))
      · have hw : ∀ f, ((ν q f o ω).convexMeasureDef_8 : ℝ) = if act q f o then (n q.1 (ε (o, f)) ω : ℝ) else 0 :=
          fun f => by simp [ν, IsMvpolyPolyCardExistsPred10, AbelianHeightsNs314.convexMeasureDef_8, ho]
        simp only [hw]
        refine (abs_sum_le_lem_126 _ _).trans
          (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => by split_ifs <;> positivity))
        rw [le_div_iff₀ (pow_pos hl 2), h_step_hyp_22994]
        exact_mod_cast card_abs_le_lem_18 (hχ q.1 o ho) (act q · o) fun f g hf hg => by
          rw [hact] at hf hg; rw [hf, Prod.mk.injEq] at hg
          exact ⟨add_right_cancel (convexMeasureDef_462.injective hg.2), convexMeasureDef_462.injective hg.1⟩
    simp only [Nat.cast_one, div_one]
    refine (sum_le_sum fun q _ => sum_le_sum fun o _ => key q o).trans ?_
    simp only [← mul_sum]; rw [col fun k x => (n k x ω : ℝ) ^ 2]
    exact mul_le_mul_of_nonneg_left (core_arithmetic_eq_lem_23628 ω hω) (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
