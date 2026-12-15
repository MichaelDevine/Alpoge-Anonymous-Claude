module

public import Proofs.CoreArithmetic.CoreArithmeticNs3704CoreArithmeticLe

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : TensorLiouvilleExtNs P B G)

theorem core_arithmetic_eq_lem_6280 {α : Type} {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q) {a b : α} :
    @ite α p hp a b = @ite α q hq a b := by
  by_cases hq' : q <;> simp [h, hq']

theorem core_arithmetic_eq_lem_3152 {p q r : Prop} {hp : Decidable p} {hq : Decidable q} {hr : Decidable r} (h : r ↔ p ∧ q) :
    @ite ℚ r hr 1 0 = @ite ℚ p hp 1 0 * @ite ℚ q hq 1 0 := by
  by_cases hp' : p <;> by_cases hq' : q <;> simp [h, hp', hq']

theorem core_arithmetic_eq_lem_6174 {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q) {a : ℚ} :
    @ite ℚ p hp a 0 = a * @ite ℚ q hq 1 0 := by
  by_cases hq' : q <;> simp [h, hq']

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
theorem TensorLiouvilleNs146.core_arithmetic_prop_of_prod_lem [Fintype V'] {S : ConvexMeasureNs1988 B Z' W' V' X'} {T : ConvexMeasureNs1988 B Z W V X} {y' : V' → P} {y : V → P}
    (e : Z' ≃ Z) (κ : W' → W) (a : ∀ v, X' v → ℚ) {g : (∀ v, X' v) → ∀ v, X v} (hg : CoreArithmeticClosureNs y' y g)
    (h : ∀ z w x, S z w x = (∏ v, a v (x v)) * T (fun b => e (z b)) (fun b => κ (w b)) (g x)) : TensorLiouvilleNs146 S y' T y := by
  classical
  refine TensorLiouvilleNs146.core_arithmetic_prop_of_prod_lem_2 (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1) ((Loc.sum_prod_mem_of_mvpoly_poly_lem univ (L := fun v x _ => a v (x v))
    fun v _ => CoreArithmeticClosureNs2.core_arithmetic_eq_lem_236 (p := y' v) fun x x' _ _ h _ => by rw [h v rfl]).mul (Loc.subst hg)) fun z w x => ?_
  rw [h, core_arithmetic_eq_lem_4172]; simp

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
open Classical in
theorem TensorLiouvilleNs146.core_arithmetic_prop_lem [Nonempty Z'] {S : ConvexMeasureNs1988 B Z' W' V' X'} {T : ConvexMeasureNs1988 B Z W V X} {y' : V' → P} {y : V → P}
    (j : B → Z' → Z) (D : B → Set Z') (hj : ∀ b, (D b).InjOn (j b)) (κ : W' → W) {K} (hK : Loc y' y K)
    (h : ∀ z w x, S z w x = if ∀ b, z b ∈ D b then coreArithmeticDef_502 K (T (fun b => j b (z b)) fun b => κ (w b)) x else 0) :
    TensorLiouvilleNs146 S y' T y := by
  refine Or.inr ⟨fun b => Function.invFunOn (j b) (D b), fun _ _ => κ,
    fun b z _ => if z ∈ j b '' D b then 1 else 0, K, hK, ?_⟩
  rw [← core_arithmetic_eq_lem_2742]
  funext z w x
  simp only [h, coreArithmeticDef_1650, IsCoreArithmeticEqPred1214, prod_ite_zero, prod_const_one, mem_univ, forall_const]
  rw [sum_eq_single (fun b => j b (z b)) (fun z' _ hz => ?_) (by simp)]
  · by_cases hD : ∀ b, z b ∈ D b
    · rw [ite_eq_left hD, ite_eq_left fun b => (hj b).leftInvOn_invFunOn (hD b),
        ite_eq_left fun b => Set.mem_image_of_mem _ (hD b), one_mul]
    · rw [ite_eq_right hD]
      split_ifs with h1 h2
      · exact absurd (fun b => h1 b ▸ Function.invFunOn_mem (h2 b)) hD
      · simp
      · rfl
  · split_ifs with h1 h2
    · exact absurd (funext fun b => by rw [← h1 b, Function.invFunOn_eq (h2 b)]) hz
    · simp
    · rfl

def convexMeasureDef_462 (node : A → B) (MatrixLinearNs2340 : B → Finset M) : ConvexMeasureNs1988 B M Unit A fun _ => M := fun z _ x => open Classical in
  if (∀ b, z b ∈ MatrixLinearNs2340 b) ∧ ∀ a, x a = z (node a) then 1 else 0

theorem core_arithmetic_ne_zero_lem_526 (node : A → B) {MatrixLinearNs2340 : B → Finset M} (h : ∀ b, (MatrixLinearNs2340 b).Nonempty) : convexMeasureDef_462 node MatrixLinearNs2340 ≠ 0 := by
  choose z hz using h
  exact core_arithmetic_iff_lem_264.2 ⟨z, default, fun a => z (node a), by simp [convexMeasureDef_462, hz]⟩

theorem core_arithmetic_prop_lem_1470 (T : ConvexMeasureNs1988 B Z W V X) (node : A → B) (MatrixLinearNs2340 : B → Finset M) (y : V ⊕ A → P) :
    TensorLiouvilleNs146 (T.coreArithmeticDef_88 node MatrixLinearNs2340) y (IsCoreArithmeticIffPred76 T (convexMeasureDef_462 node MatrixLinearNs2340)) y :=
  TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (.refl _) (fun w => (w, ())) (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => core_arithmetic_eq_lem_6174 Iff.rfl

theorem core_arithmetic_prop_lem_1026 (T : ConvexMeasureNs1988 B Z W V X) (node : A → B) (MatrixLinearNs2340 : B → Finset M) (y : V ⊕ A → P) :
    TensorLiouvilleNs146 (IsCoreArithmeticIffPred76 T (convexMeasureDef_462 node MatrixLinearNs2340)) y (T.coreArithmeticDef_88 node MatrixLinearNs2340) y :=
  TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (.refl _) Prod.fst (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => (core_arithmetic_eq_lem_6174 Iff.rfl).symm

theorem core_arithmetic_prop_of_card_lem_14 {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B) (pos : A → P)
    {MatrixLinearNs2340 : B → Finset M} {h_step_hyp_23194 : B → Finset M'} (h : ∀ b, (MatrixLinearNs2340 b).card ≤ (h_step_hyp_23194 b).card) :
    TensorLiouvilleNs146 (convexMeasureDef_462 node MatrixLinearNs2340) pos (convexMeasureDef_462 node h_step_hyp_23194) pos := by
  classical
  choose j hm hj using fun b => (MatrixLinearNs2340 b).finite_toSet.exists_injOn_of_encard_le (t := (h_step_hyp_23194 b : Set M'))
    (by simpa using h b)
  refine TensorLiouvilleNs146.core_arithmetic_prop_lem j (fun b => MatrixLinearNs2340 b) hj id ((Loc.sum_prod_mem_of_mvpoly_poly_lem univ
    (L := fun a (x : A → M) (_ : A → M') => if x a ∈ MatrixLinearNs2340 (node a) then (1 : ℚ) else 0) fun a _ =>
    CoreArithmeticClosureNs2.core_arithmetic_eq_lem_236 (p := pos a) fun x x' _ _ h _ => by simp only [h a rfl]).mul
    (Loc.subst (CoreArithmeticClosureNs.matrix_linear_prop_of_mvpoly_poly_lem (h := id) (fun _ => rfl) fun a => j (node a)))) fun z w x => ?_
  rw [core_arithmetic_eq_lem_4172]
  simp only [convexMeasureDef_462, prod_ite_zero, prod_const_one, mem_univ, forall_const, mem_coe, id]
  by_cases hz : ∀ b, z b ∈ MatrixLinearNs2340 b
  · have hz' : ∀ b, j b (z b) ∈ h_step_hyp_23194 b := fun b => hm b (hz b)
    simp only [hz, hz', implies_true, true_and, ite_true, ite_zero_mul_ite_zero, mul_one]
    refine core_arithmetic_eq_lem_6280 ⟨fun H => ⟨fun a => H a ▸ hz _, fun a => by rw [H a]⟩, fun H a => ?_⟩
    exact hj _ (H.1 a) (hz _) (H.2 a)
  · simp [hz]

theorem core_arithmetic_eq_lem_7764 {M' : Type} [Fintype M'] (node : A → B) (pos : A → P) (MatrixLinearNs2340 : B → Finset M)
    (h_step_hyp_23194 : B → Finset M') :
    TensorLiouvilleNs146 (convexMeasureDef_462 node fun b => MatrixLinearNs2340 b ×ˢ h_step_hyp_23194 b) pos ((convexMeasureDef_462 node MatrixLinearNs2340).tensorKronecker (convexMeasureDef_462 node h_step_hyp_23194)) pos ∧
      TensorLiouvilleNs146 ((convexMeasureDef_462 node MatrixLinearNs2340).tensorKronecker (convexMeasureDef_462 node h_step_hyp_23194)) pos (convexMeasureDef_462 node fun b => MatrixLinearNs2340 b ×ˢ h_step_hyp_23194 b) pos := by
  have key : ∀ z w w' x, (convexMeasureDef_462 node fun b => MatrixLinearNs2340 b ×ˢ h_step_hyp_23194 b) z w x = (convexMeasureDef_462 node MatrixLinearNs2340).tensorKronecker (convexMeasureDef_462 node h_step_hyp_23194) z w' x := by
    intro z w w' x
    refine core_arithmetic_eq_lem_3152 ?_
    simp only [mem_product, Prod.ext_iff, forall_and]
    tauto
  exact ⟨TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (.refl _) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => key ..,
    TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (.refl _) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => (key ..).symm⟩

def IsCoreArithmeticIffPred72 (b b' : B) : Finset Bool := if b' = b then univ else {false}

theorem core_arithmetic_iff_lem_314 {b : B} {z : B → Bool} : (∀ b', z b' ∈ IsCoreArithmeticIffPred72 b b') ↔ ∀ b', b' ≠ b → z b' = false :=
  forall_congr' fun b' => by by_cases h : b' = b <;> simp [IsCoreArithmeticIffPred72, h]

theorem core_arithmetic_eq_lem_24332 (node : A → B) (pos : A → P) (b : B) :
    TensorLiouvilleNs146 (ConvexMeasureNs1988.IsCoreArithmeticNePred26 b {a // node a = b}) (fun a => pos a) (convexMeasureDef_462 node (IsCoreArithmeticIffPred72 b)) pos := by
  refine TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (.refl _) id (g := fun x a => if h : node a = b then x ⟨a, h⟩ else false)
    (fun a x x' H => ?_) fun z _ x => ?_
  · by_cases h : node a = b
    · simp only [h, dite_true]; exact H ⟨a, h⟩ rfl
    · simp only [h, dite_false]
  · simp only [ConvexMeasureNs1988.IsCoreArithmeticNePred26, convexMeasureDef_462, core_arithmetic_iff_lem_314, Equiv.refl_apply]
    refine core_arithmetic_eq_lem_6280 (and_congr_right fun hz => ⟨fun H a => ?_, fun H a => ?_⟩)
    · by_cases h : node a = b
      · simp only [h, dite_true]; exact H ⟨a, h⟩
      · simp only [h, dite_false]; exact (hz _ h).symm
    · simpa only [a.2, dite_true] using H a

theorem core_arithmetic_eq_lem_24194 (node : A → B) (pos : A → P) (b : B) :
    TensorLiouvilleNs146 (convexMeasureDef_462 node (IsCoreArithmeticIffPred72 b)) pos (ConvexMeasureNs1988.IsCoreArithmeticNePred26 b {a // node a = b}) fun a => pos a := by
  classical
  refine TensorLiouvilleNs146.core_arithmetic_prop_of_prod_lem (.refl _) id (fun a x => if node a ≠ b → x = false then 1 else 0)
    (CoreArithmeticClosureNs.matrix_linear_prop_of_mvpoly_poly_lem (h := Subtype.val) (fun _ => rfl) fun _ => id) fun z _ x => ?_
  simp only [ConvexMeasureNs1988.IsCoreArithmeticNePred26, convexMeasureDef_462, core_arithmetic_iff_lem_314, Equiv.refl_apply, prod_ite_zero, prod_const_one, mem_univ,
    forall_const, id]
  refine core_arithmetic_eq_lem_3152 ?_
  refine ⟨fun ⟨hz, H⟩ => ⟨fun a h => (H a).trans (hz _ h), hz, fun a => (H a).trans (by rw [a.2])⟩,
    fun ⟨H, hz, H'⟩ => ⟨hz, fun a => ?_⟩⟩
  by_cases h : node a = b
  · rw [h]; exact H' ⟨a, h⟩
  · rw [H a h, hz _ h]

theorem core_arithmetic_le_lem_4450 {a b C : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + C) : a ≤ b := by
  by_contra hab
  have hp : 0 < a - b := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (a - b))
  rw [div_lt_iff₀ hp] at hn
  linarith [h n]

theorem log_eq_lem_102 (μ : ℕ → ℝ) (mul : ∀ a b, 0 < a → 0 < b → μ (a * b) = μ a + μ b)
    (mono : ∀ a b, 0 < a → a ≤ b → μ a ≤ μ b) {k : ℕ} (hk : 0 < k) : μ k = μ 2 / Real.log 2 * Real.log k := by
  have one : μ 1 = 0 := by have := mul 1 1 one_pos one_pos; rw [mul_one] at this; linarith
  have tensorPower : ∀ a n : ℕ, 0 < a → μ (a ^ n) = n * μ a := fun a n ha => by
    induction n with
    | zero => simpa using one
    | succ n ih => rw [pow_succ, mul _ _ (by positivity) ha, ih]; push_cast; ring
  have sqrtNormIntegralDef : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : 0 ≤ μ 2 / Real.log 2 := div_nonneg (one ▸ mono 1 2 one_pos one_le_two) sqrtNormIntegralDef.le
  have e2 : μ 2 = μ 2 / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ sqrtNormIntegralDef.ne').symm
  set c := μ 2 / Real.log 2
  have key : ∀ n : ℕ, ∃ j : ℕ, j * μ 2 ≤ n * μ k ∧ n * μ k ≤ (j + 1) * μ 2 ∧
      j * Real.log 2 ≤ n * Real.log k ∧ n * Real.log k ≤ (j + 1) * Real.log 2 := fun n => by
    have h1 := Nat.pow_log_le_self 2 (pow_pos hk n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (k ^ n)).le
    set j := Nat.log 2 (k ^ n)
    have a1 := mono _ _ (by positivity) h1
    have a2 := mono _ _ (by positivity) h2
    have mvpoly_poly_eq_lem_1986 := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 h1)
    have polynomial_rings_eq_lem_4406 := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 h2)
    rw [tensorPower _ _ two_pos, tensorPower _ _ hk] at a1 a2
    push_cast at a2 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
    rw [Real.log_pow, Real.log_pow] at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
    push_cast at polynomial_rings_eq_lem_4406
    exact ⟨j, a1, a2, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩
  refine le_antisymm (core_arithmetic_le_lem_4450 (C := μ 2) fun n => ?_) (core_arithmetic_le_lem_4450 (C := μ 2) fun n => ?_)
  · obtain ⟨j, -, a2, mvpoly_poly_eq_lem_1986, -⟩ := key n
    have := mul_le_mul_of_nonneg_left mvpoly_poly_eq_lem_1986 hc
    rw [e2] at a2 ⊢; linarith
  · obtain ⟨j, a1, -, -, polynomial_rings_eq_lem_4406⟩ := key n
    have := mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_4406 hc
    rw [e2] at a1 ⊢; linarith

def IsCardLePred92 (m : B → ℕ) (b : B) : Finset (Fin (univ.sup m + 1)) :=
  univ.map (Fin.castLEEmb ((le_sup (mem_univ b)).trans (Nat.le_succ _) : m b ≤ univ.sup m + 1))

theorem card_eq_lem_96 (m : B → ℕ) (b : B) : (IsCardLePred92 m b).card = m b := by simp [IsCardLePred92]

theorem core_arithmetic_eq_of_card_lem {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B) (pos : A → P)
    {MatrixLinearNs2340 : B → Finset M} {h_step_hyp_23194 : B → Finset M'} (h : ∀ b, (MatrixLinearNs2340 b).card = (h_step_hyp_23194 b).card) :
    ψ.val (convexMeasureDef_462 node MatrixLinearNs2340) pos = ψ.val (convexMeasureDef_462 node h_step_hyp_23194) pos :=
  tensor_liouville_eq_lem_710 ψ (core_arithmetic_prop_of_card_lem_14 node pos fun b => (h b).le) (core_arithmetic_prop_of_card_lem_14 node pos fun b => (h b).ge)

theorem log_card_sum_eq_lem_10 (node : A → B) (pos : A → P) {MatrixLinearNs2340 : B → Finset M} (hM : ∀ b, (MatrixLinearNs2340 b).Nonempty) :
    ψ.val (convexMeasureDef_462 node MatrixLinearNs2340) pos = ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (MatrixLinearNs2340 b).card := by
  rcases isEmpty_or_nonempty B with _ | ⟨⟨b₀⟩⟩
  · rw [sum_of_isEmpty]
    refine le_antisymm ((tensor_liouville_le_lem_220 ψ ?_).trans (tensor_liouville_eq_zero_lem_90 ψ 1 Empty.elim).le) (tensor_liouville_le_lem_6 ..)
    refine TensorLiouvilleNs146.core_arithmetic_prop_of_prod_lem_2 (fun b => isEmptyElim b) (fun _ _ => id) (fun _ _ _ => 1) Loc.mvpoly_poly_eq_lem fun z w x => ?_
    have : IsEmpty A := node.isEmpty
    simp [convexMeasureDef_462, coreArithmeticDef_502, matrix_eq_lem_1402, ConvexMeasureNs1988.coreArithmeticDef_2494]
  have : Nonempty M := ⟨(hM b₀).choose⟩
  let lam : (B → ℕ) → ℝ := fun m => ψ.val (convexMeasureDef_462 node (IsCardLePred92 m)) pos
  have ne : ∀ {m : B → ℕ}, (∀ b, 0 < m b) → convexMeasureDef_462 node (IsCardLePred92 m) ≠ 0 := fun h =>
    core_arithmetic_ne_zero_lem_526 node fun b => card_pos.1 (by rw [card_eq_lem_96]; exact h b)
  have mul : ∀ m m' : B → ℕ, (∀ b, 0 < m b) → (∀ b, 0 < m' b) → lam (m * m') = lam m + lam m' := fun m m' h h' => by
    rw [← ψ.mul pos (ne h) (ne h'), ← tensor_liouville_eq_lem_710 ψ (core_arithmetic_eq_lem_7764 ..).1 (core_arithmetic_eq_lem_7764 ..).2]
    exact core_arithmetic_eq_of_card_lem ψ node pos fun b => by simp [card_eq_lem_96]
  have mono : ∀ m m' : B → ℕ, m ≤ m' → lam m ≤ lam m' := fun m m' h =>
    tensor_liouville_le_lem_220 ψ (core_arithmetic_prop_of_card_lem_14 node pos fun b => by simpa only [card_eq_lem_96] using h b)
  have pos1 : ∀ (b : B) (k : ℕ), 0 < k → ∀ b', 0 < Pi.mulSingle (M := fun _ => ℕ) b k b' := fun b k hk b' => by
    rw [Pi.mulSingle_apply]; split_ifs; exacts [hk, one_pos]
  have single : ∀ b k, 0 < k → lam (Pi.mulSingle b k) =
      ψ.I b (fun a : {a // node a = b} => pos a) * Real.log k := fun b k hk => by
    have := log_eq_lem_102 (fun k => lam (Pi.mulSingle b k))
      (fun a a' ha ha' => by rw [Pi.mulSingle_mul]; exact mul _ _ (pos1 b a ha) (pos1 b a' ha'))
      (fun a a' _ h => mono _ _ (Pi.mulSingle_le_mulSingle.2 h)) hk
    rw [this, TensorLiouvilleExtNs.I, tensor_liouville_eq_lem_710 ψ (core_arithmetic_eq_lem_24332 node pos b) (core_arithmetic_eq_lem_24194 node pos b)]
    congr 2
    refine core_arithmetic_eq_of_card_lem ψ node pos fun b' => ?_
    rw [card_eq_lem_96, Pi.mulSingle_apply, IsCoreArithmeticIffPred72]
    split_ifs <;> simp
  have all : ∀ (m : B → ℕ), (∀ b, 0 < m b) → ∀ s : Finset B,
      lam (∏ b ∈ s, Pi.mulSingle b (m b)) = ∑ b ∈ s, lam (Pi.mulSingle b (m b)) := fun m hm s => by
    induction s using Finset.induction_on with
    | empty =>
      have := mul 1 1 (fun _ => one_pos) fun _ => one_pos
      rw [mul_one] at this
      rw [prod_empty, sum_empty]; linarith
    | insert b s hb ih =>
      rw [prod_insert hb, sum_insert hb, mul _ _ (pos1 b _ (hm b)), ih]
      intro b'
      rw [Finset.prod_apply]
      exact prod_pos fun i _ => pos1 i _ (hm i) b'
  have := all (fun b => (MatrixLinearNs2340 b).card) (fun b => card_pos.2 (hM b)) univ
  rw [Finset.univ_prod_mulSingle] at this
  rw [core_arithmetic_eq_of_card_lem ψ node pos fun b => (card_eq_lem_96 (fun b => (MatrixLinearNs2340 b).card) b).symm]
  exact this.trans (sum_congr rfl fun b _ => single b _ (card_pos.2 (hM b)))

theorem log_card_sum_eq_lem_22 {T : ConvexMeasureNs1988 B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (MatrixLinearNs2340 : B → Finset M) (hM : ∀ b, (MatrixLinearNs2340 b).Nonempty) :
    ψ.val (T.coreArithmeticDef_88 node MatrixLinearNs2340) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (MatrixLinearNs2340 b).card := by
  rw [tensor_liouville_eq_lem_710 ψ (core_arithmetic_prop_lem_1470 ..) (core_arithmetic_prop_lem_1026 ..), tensor_liouville_eq_lem_624 ψ h0 (core_arithmetic_ne_zero_lem_526 node hM), log_card_sum_eq_lem_10 ψ node pos hM]

theorem log_le_lem_74 (b : B) (pos : A → P) : 0 ≤ ψ.I b pos := div_nonneg (tensor_liouville_le_lem_6 ..) (Real.log_pos one_lt_two).le

theorem tensor_liouville_le_lem_266 {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) (f : A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos := by
  classical
  refine div_le_div_of_nonneg_right (tensor_liouville_le_lem_220 ψ ?_) (Real.log_pos one_lt_two).le
  refine TensorLiouvilleNs146.core_arithmetic_prop_of_prod_lem_2 (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) (Loc.sum_prod_mem_of_mvpoly_poly_lem univ
    (L := fun a (x' : A' → Bool) (x : A → Bool) => if x' a = x (f a) then (1 : ℚ) else 0) fun a _ =>
    CoreArithmeticClosureNs2.core_arithmetic_eq_lem_236 (p := pos (f a)) fun x x' _ _ h h' => by simp only [h a rfl, h' (f a) rfl]) fun z w x => ?_
  simp only [coreArithmeticDef_502, prod_const_one, one_mul, Equiv.refl_apply]
  rw [sum_eq_single (fun _ => z b) (fun x' _ hx => ?_) (by simp)]
  · simp only [ConvexMeasureNs1988.IsCoreArithmeticNePred26, prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_zero_mul_ite_zero, mul_one,
      implies_true, and_true]
    exact core_arithmetic_eq_lem_6280 and_comm
  · rw [ConvexMeasureNs1988.IsCoreArithmeticNePred26, ite_eq_right fun h => hx (funext h.2), mul_zero]

theorem core_arithmetic_eq_of_surj_lem_4 {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) {f : A' → A}
    (hf : Function.Surjective f) : ψ.I b (pos ∘ f) = ψ.I b pos := by
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  refine le_antisymm (tensor_liouville_le_lem_266 ψ b pos f) ?_
  have := tensor_liouville_le_lem_266 ψ b (pos ∘ f) g
  rwa [Function.comp_assoc, hg.comp_eq_id, Function.comp_id] at this

theorem tensor_liouville_le_lem_164 {F : LogPlacedTensorCost P} (hF : ψ.SchemesCurvesNs66 F id id) (b : B) (pos : A → P) : F.g pos ≤ ψ.I b pos := by
  rcases isEmpty_or_nonempty A with _ | ⟨⟨a₀⟩⟩
  · rw [LogPlacedTensorCost.g, F.matrix_linear_prop_lem_2592 _ _ fun u => isEmptyElim u, zero_div]
    exact log_le_lem_74 ..
  refine div_le_div_of_nonneg_right ((hF _ pos).symm.trans_le ?_) (Real.log_pos one_lt_two).le
  have : core_arithmetic_prop_lem_1934 (A := Bool) (univ : Finset A) = (ConvexMeasureNs1988.IsCoreArithmeticNePred26 b A).abelian_heights_le_lem (fun _ _ => ()) fun _ _ => 1 := by
    funext x
    simp only [ConvexMeasureNs1988.abelian_heights_le_lem, prod_const_one, one_mul]
    rw [sum_eq_single (Pi.single b (x a₀)) (fun z _ hz => ?_) (by simp)]
    · simp only [core_arithmetic_prop_lem_1934, ConvexMeasureNs1988.IsCoreArithmeticNePred26, mem_univ, forall_const, Pi.single_eq_same]
      exact core_arithmetic_eq_lem_6280 ⟨fun h => ⟨fun b' hb => Pi.single_eq_of_ne hb _, fun a => h a a₀⟩,
        fun h u v => (h.2 u).trans (h.2 v).symm⟩
    · refine ite_eq_right fun h => hz (funext fun b' => ?_)
      by_cases hb : b' = b
      · rw [hb, Pi.single_eq_same, h.2 a₀]
      · rw [Pi.single_eq_of_ne hb, h.1 b' hb]; rfl
  rw [this]
  exact tensor_liouville_le_lem_64 ..

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
