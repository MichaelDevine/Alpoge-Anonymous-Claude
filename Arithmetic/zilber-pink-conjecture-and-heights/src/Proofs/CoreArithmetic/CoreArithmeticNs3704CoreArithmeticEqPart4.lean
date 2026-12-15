module

public import Proofs.CoreArithmetic.CoreArithmeticNs3704CoreArithmeticLePart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : TensorLiouvilleExtNs P B G)

theorem core_arithmetic_eq_lem_6280 {α : Type} {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q)
    {a b : α} :
    @ite α p hp a b = @ite α q hq a b := by
  by_cases hp' : p <;> simp_all

theorem core_arithmetic_eq_lem_3152 {p q r : Prop} {hp : Decidable p} {hq : Decidable q} {hr : Decidable r}
    (h : r ↔ p ∧ q) :
    @ite ℚ r hr 1 0 = @ite ℚ p hp 1 0 * @ite ℚ q hq 1 0 := by
  by_cases hp' : p <;> by_cases hq' : q <;> simp_all

theorem core_arithmetic_eq_lem_6174 {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q) {a : ℚ} :
    @ite ℚ p hp a 0 = a * @ite ℚ q hq 1 0 := by
  by_cases hp' : p <;> simp_all

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
theorem TensorLiouvilleNs146.core_arithmetic_prop_of_prod_lem [Fintype V'] {S : ConvexMeasureNs1988 B Z' W' V' X'} {T : ConvexMeasureNs1988 B Z W V X} {y' : V' → P}
    {y : V → P}
    (e : Z' ≃ Z) (κ : W' → W) (a : ∀ v, X' v → ℚ) {g : (∀ v, X' v) → ∀ v, X v} (hg : CoreArithmeticClosureNs y' y g)
    (h : ∀ z w x, S z w x = (∏ v, a v (x v)) * T (fun b => e (z b)) (fun b => κ (w b)) (g x)) :
    TensorLiouvilleNs146 S y' T y := by
  classical
  refine TensorLiouvilleNs146.core_arithmetic_prop_of_prod_lem_2 (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1)
    ((Loc.sum_prod_mem_of_mvpoly_poly_lem (L := fun v (x' : ∀ v, X' v) (_ : ∀ v, X v) => a v (x' v)) univ fun v _ =>
      CoreArithmeticClosureNs2.core_arithmetic_eq_lem_236 (p := y' v) fun _ _ _ _ h1 _ => by simp only [h1 v rfl]).mul (Loc.subst hg))
    fun z w x => ?_
  rw [core_arithmetic_eq_lem_4172, h]
  simp

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
open Classical in
theorem TensorLiouvilleNs146.core_arithmetic_prop_lem [Nonempty Z'] {S : ConvexMeasureNs1988 B Z' W' V' X'} {T : ConvexMeasureNs1988 B Z W V X} {y' : V' → P}
    {y : V → P} (j : B → Z' → Z) (D : B → Set Z') (hj : ∀ b, (D b).InjOn (j b)) (κ : W' → W) {K}
    (hK : Loc y' y K) (h : ∀ z w x, S z w x =
      if ∀ b, z b ∈ D b then coreArithmeticDef_502 K (T (fun b => j b (z b)) fun b => κ (w b)) x else 0) :
    TensorLiouvilleNs146 S y' T y := by
  refine Or.inr ⟨fun b => Function.invFunOn (j b) (D b), fun _ _ => κ,
    fun b u _ => if u ∈ j b '' D b then 1 else 0, K, hK, ?_⟩
  rw [← core_arithmetic_eq_lem_2742]
  funext z' w' x
  simp only [coreArithmeticDef_1650, IsCoreArithmeticEqPred1214, Fintype.prod_ite_zero, prod_const_one, h]
  split_ifs with hD
  · rw [Fintype.sum_eq_single (fun b => j b (z' b)),
      if_pos fun b => (hj b).leftInvOn_invFunOn (hD b),
      if_pos fun b => Set.mem_image_of_mem _ (hD b), one_mul]
    intro z hz
    refine ite_eq_right_iff.2 fun hf => ?_
    rw [if_neg fun hi => hz (funext fun b => by rw [← hf b, Function.invFunOn_eq (hi b)]), zero_mul]
  · refine (Fintype.sum_eq_zero _ fun z => ite_eq_right_iff.2 fun hf => ?_).symm
    rw [if_neg fun hi => hD fun b => hf b ▸ Function.invFunOn_mem (hi b), zero_mul]

def convexMeasureDef_462 (node : A → B) (MatrixLinearNs2340 : B → Finset M) : ConvexMeasureNs1988 B M Unit A fun _ => M :=
  fun z _ x => open Classical in
  if (∀ b, z b ∈ MatrixLinearNs2340 b) ∧ ∀ a, x a = z (node a) then 1 else 0

theorem core_arithmetic_ne_zero_lem_526 (node : A → B) {MatrixLinearNs2340 : B → Finset M} (h : ∀ b, (MatrixLinearNs2340 b).Nonempty) :
    convexMeasureDef_462 node MatrixLinearNs2340 ≠ 0 := by
  choose m hm using h
  intro h0
  have := congrFun (congrFun (congrFun h0 m) fun _ => ()) fun a => m (node a)
  simp [convexMeasureDef_462, hm] at this

theorem core_arithmetic_prop_lem_1470 (T : ConvexMeasureNs1988 B Z W V X) (node : A → B) (MatrixLinearNs2340 : B → Finset M) (y : V ⊕ A → P) :
    TensorLiouvilleNs146 (T.coreArithmeticDef_88 node MatrixLinearNs2340) y (IsCoreArithmeticIffPred76 T (convexMeasureDef_462 node MatrixLinearNs2340)) y := by
  exact TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (.refl _) (fun w => (w, ())) (g := id) (fun _ _ _ h => h _ rfl) fun _ _ _ =>
    core_arithmetic_eq_lem_6174 Iff.rfl

theorem core_arithmetic_prop_lem_1026 (T : ConvexMeasureNs1988 B Z W V X) (node : A → B) (MatrixLinearNs2340 : B → Finset M) (y : V ⊕ A → P) :
    TensorLiouvilleNs146 (IsCoreArithmeticIffPred76 T (convexMeasureDef_462 node MatrixLinearNs2340)) y (T.coreArithmeticDef_88 node MatrixLinearNs2340) y := by
  exact TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (.refl _) Prod.fst (g := id) (fun _ _ _ h => h _ rfl) fun _ _ _ =>
    (core_arithmetic_eq_lem_6174 Iff.rfl).symm

theorem core_arithmetic_prop_of_card_lem_14 {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B)
    (pos : A → P)
    {MatrixLinearNs2340 : B → Finset M} {h_step_hyp_23194 : B → Finset M'} (h : ∀ b, (MatrixLinearNs2340 b).card ≤ (h_step_hyp_23194 b).card) :
    TensorLiouvilleNs146 (convexMeasureDef_462 node MatrixLinearNs2340) pos (convexMeasureDef_462 node h_step_hyp_23194) pos := by
  classical
  choose j hjm hji using fun b => (MatrixLinearNs2340 b).finite_toSet.exists_injOn_of_encard_le
    (t := (h_step_hyp_23194 b : Set M')) (by simpa using h b)
  refine TensorLiouvilleNs146.core_arithmetic_prop_lem j (MatrixLinearNs2340 ·) hji id
    ((Loc.sum_prod_mem_of_mvpoly_poly_lem (L := fun a (x' : A → M) (_ : A → M') => if x' a ∈ MatrixLinearNs2340 (node a) then (1 : ℚ) else 0)
      univ fun a _ => CoreArithmeticClosureNs2.core_arithmetic_eq_lem_236 (p := pos a) fun _ _ _ _ h1 _ =>
        congrArg (fun t => if t ∈ MatrixLinearNs2340 (node a) then (1 : ℚ) else 0) (h1 a rfl)).mul
      (Loc.subst (g := fun (x : A → M) a => j (node a) (x a)) fun v _ _ h => by
        simp only [h v rfl])) fun z w x => ?_
  rw [core_arithmetic_eq_lem_4172]
  simp only [convexMeasureDef_462, Fintype.prod_ite_zero, prod_const_one, Finset.mem_coe]
  by_cases hz : ∀ b, z b ∈ MatrixLinearNs2340 b
  · rw [if_pos hz]
    exact core_arithmetic_eq_lem_3152 ⟨fun ⟨_, hx⟩ => ⟨fun a => hx a ▸ hz _, fun b => hjm b (hz b),
      fun a => by rw [hx a]⟩, fun ⟨hx, _, he⟩ => ⟨hz, fun a => hji _ (hx a) (hz _) (he a)⟩⟩
  · rw [if_neg hz, if_neg fun h => hz h.1]

theorem core_arithmetic_eq_lem_7764 {M' : Type} [Fintype M'] (node : A → B) (pos : A → P) (MatrixLinearNs2340 : B → Finset M)
    (h_step_hyp_23194 : B → Finset M') :
    TensorLiouvilleNs146 (convexMeasureDef_462 node fun b => MatrixLinearNs2340 b ×ˢ h_step_hyp_23194 b) pos ((convexMeasureDef_462 node MatrixLinearNs2340).tensorKronecker (convexMeasureDef_462 node h_step_hyp_23194)) pos ∧
      TensorLiouvilleNs146 ((convexMeasureDef_462 node MatrixLinearNs2340).tensorKronecker (convexMeasureDef_462 node h_step_hyp_23194)) pos (convexMeasureDef_462 node fun b => MatrixLinearNs2340 b ×ˢ h_step_hyp_23194 b) pos := by
  have h : ∀ z w x, convexMeasureDef_462 node (fun b => MatrixLinearNs2340 b ×ˢ h_step_hyp_23194 b) z w x =
      (convexMeasureDef_462 node MatrixLinearNs2340).tensorKronecker (convexMeasureDef_462 node h_step_hyp_23194) z (fun _ => ((), ())) x := by
    intro z w x
    simp only [ConvexMeasureNs1988.tensorKronecker, PlacedTensorLiouville.tensorKronecker, convexMeasureDef_462]
    exact core_arithmetic_eq_lem_3152 (by simp only [mem_product, Prod.ext_iff, forall_and]; tauto)
  exact ⟨TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (.refl _) (fun _ => ((), ())) (g := id) (fun _ _ _ h => h _ rfl) h,
    TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (.refl _) (fun _ => ()) (g := id) (fun _ _ _ h => h _ rfl) fun z _ x =>
      (h z _ x).symm⟩

def IsCoreArithmeticIffPred72 (b b' : B) : Finset Bool := if b' = b then univ else {false}

theorem core_arithmetic_iff_lem_314 {b : B} {z : B → Bool} :
    (∀ b', z b' ∈ IsCoreArithmeticIffPred72 b b') ↔ ∀ b', b' ≠ b → z b' = false := by
  exact forall_congr' fun b' => by by_cases h : b' = b <;> simp [IsCoreArithmeticIffPred72, h]

theorem core_arithmetic_eq_lem_24332 (node : A → B) (pos : A → P) (b : B) :
    TensorLiouvilleNs146 (ConvexMeasureNs1988.IsCoreArithmeticNePred26 b {a // node a = b}) (fun a => pos a) (convexMeasureDef_462 node (IsCoreArithmeticIffPred72 b)) pos := by
  classical
  refine TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (.refl _) id (g := fun x a => if h : node a = b then x ⟨a, h⟩ else false)
    (fun a x x' hx => by
      show dite _ _ _ = dite _ _ _
      split
      exacts [hx _ rfl, rfl]) fun z w x => ?_
  simp only [ConvexMeasureNs1988.IsCoreArithmeticNePred26, convexMeasureDef_462, Equiv.refl_apply, id, core_arithmetic_iff_lem_314]
  refine core_arithmetic_eq_lem_6280 ⟨fun ⟨h1, h2⟩ => ⟨h1, fun a => ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, fun a => ?_⟩⟩
  · by_cases ha : node a = b
    · rw [dif_pos ha, h2, ha]
    · rw [dif_neg ha, h1 _ ha]
  · have := h2 a.1
    rwa [dif_pos a.2, a.2] at this

theorem core_arithmetic_eq_lem_24194 (node : A → B) (pos : A → P) (b : B) :
    TensorLiouvilleNs146 (convexMeasureDef_462 node (IsCoreArithmeticIffPred72 b)) pos (ConvexMeasureNs1988.IsCoreArithmeticNePred26 b {a // node a = b}) fun a => pos a := by
  classical
  refine TensorLiouvilleNs146.core_arithmetic_prop_of_prod_lem (.refl _) id (fun a t => if node a ≠ b → t = false then 1 else 0)
    (g := fun x a => x a.1) (fun v _ _ h => h v.1 rfl) fun z w x => ?_
  simp only [convexMeasureDef_462, ConvexMeasureNs1988.IsCoreArithmeticNePred26, Fintype.prod_ite_zero, prod_const_one, Equiv.refl_apply, id,
    core_arithmetic_iff_lem_314]
  refine core_arithmetic_eq_lem_3152 ⟨fun ⟨h1, h2⟩ => ⟨fun a ha => (h2 a).trans (h1 _ ha), h1,
    fun a => (h2 a).trans (by rw [a.2])⟩, fun ⟨h0, h1, h2⟩ => ⟨h1, fun a => ?_⟩⟩
  by_cases ha : node a = b
  · exact (h2 ⟨a, ha⟩).trans (by rw [ha])
  · exact (h0 a ha).trans (h1 _ ha).symm

theorem core_arithmetic_le_lem_4450 {a b C : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + C) : a ≤ b := by
  by_contra hab
  push_neg at hab
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (a - b))
  rw [div_lt_iff₀ (sub_pos.2 hab)] at hn
  linarith [h n]

theorem log_eq_lem_102 (μ : ℕ → ℝ) (mul : ∀ a b, 0 < a → 0 < b → μ (a * b) = μ a + μ b)
    (mono : ∀ a b, 0 < a → a ≤ b → μ a ≤ μ b) {k : ℕ} (hk : 0 < k) :
    μ k = μ 2 / Real.log 2 * Real.log k := by
  have h1 : μ 1 = 0 := by simpa using mul 1 1 one_pos one_pos
  have hp : ∀ a n : ℕ, 0 < a → μ (a ^ n) = n * μ a := fun a n ha => by
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ, mul _ _ (pow_pos ha n) ha, ih]; push_cast; ring
  have hl := Real.log_pos one_lt_two
  have h2 : 0 ≤ μ 2 := by linarith [mono 1 2 one_pos one_le_two]
  rw [div_mul_eq_mul_div, eq_div_iff hl.ne']
  refine le_antisymm (core_arithmetic_le_lem_4450 (C := μ 2 * Real.log 2) fun n => ?_)
    (core_arithmetic_le_lem_4450 (C := μ 2 * Real.log 2) fun n => ?_)
  all_goals
    have matrix_linear_eq_lem_14132 := pow_pos hk n
    have hlo := Nat.pow_log_le_self 2 matrix_linear_eq_lem_14132.ne'
    have hhi := (Nat.lt_pow_succ_log_self one_lt_two (k ^ n)).le
    have a1 := mono _ _ (pow_pos two_pos _) hlo
    have a2 := mono _ _ matrix_linear_eq_lem_14132 hhi
    have mvpoly_poly_eq_lem_1986 := Real.log_le_log (by positivity) ((Nat.cast_le (α := ℝ)).2 hlo)
    have polynomial_rings_eq_lem_4406 := Real.log_le_log (by exact_mod_cast matrix_linear_eq_lem_14132) ((Nat.cast_le (α := ℝ)).2 hhi)
    simp only [hp _ _ hk, hp _ _ two_pos, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_succ]
      at a1 a2 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
    nlinarith [mul_le_mul_of_nonneg_right a1 hl.le, mul_le_mul_of_nonneg_right a2 hl.le,
      mul_le_mul_of_nonneg_left mvpoly_poly_eq_lem_1986 h2, mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_4406 h2]

def IsCardLePred92 (m : B → ℕ) (b : B) : Finset (Fin (univ.sup m + 1)) :=
  univ.map (Fin.castLEEmb ((le_sup (mem_univ b)).trans (Nat.le_succ _) : m b ≤ univ.sup m + 1))

theorem card_eq_lem_96 (m : B → ℕ) (b : B) : (IsCardLePred92 m b).card = m b := by
  simp [IsCardLePred92]

theorem core_arithmetic_eq_of_card_lem {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B)
    (pos : A → P)
    {MatrixLinearNs2340 : B → Finset M} {h_step_hyp_23194 : B → Finset M'} (h : ∀ b, (MatrixLinearNs2340 b).card = (h_step_hyp_23194 b).card) :
    ψ.val (convexMeasureDef_462 node MatrixLinearNs2340) pos = ψ.val (convexMeasureDef_462 node h_step_hyp_23194) pos := by
  exact tensor_liouville_eq_lem_710 ψ (core_arithmetic_prop_of_card_lem_14 node pos fun b => (h b).le) (core_arithmetic_prop_of_card_lem_14 node pos fun b => (h b).ge)

theorem log_card_sum_eq_lem_10 (node : A → B) (pos : A → P) {MatrixLinearNs2340 : B → Finset M} (hM : ∀ b, (MatrixLinearNs2340 b).Nonempty) :
    ψ.val (convexMeasureDef_462 node MatrixLinearNs2340) pos =
      ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (MatrixLinearNs2340 b).card := by
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b₀⟩⟩
  · have : IsEmpty A := ⟨fun a => isEmptyElim (node a)⟩
    rw [show convexMeasureDef_462 node MatrixLinearNs2340 = wittSubspaceDef_20 default 1 by ext; simp [convexMeasureDef_462, wittSubspaceDef_20]; exact Subsingleton.elim _ _,
      Finset.univ_eq_empty, Finset.sum_empty]
    exact le_antisymm ((tensor_liouville_le_lem_220 ψ (tensor_liouville_prop_lem_136 _ 1 pos Empty.elim)).trans_eq (tensor_liouville_eq_zero_lem_90 ψ 1 _))
      (tensor_liouville_le_lem_6 ψ _ _)
  haveI : Nonempty M := ⟨(hM b₀).choose⟩
  set lam : (B → ℕ) → ℝ := fun m => ψ.val (convexMeasureDef_462 node (IsCardLePred92 m)) pos
  have h_integral_hyp_50 : ∀ {M' : Type} [Fintype M'] [Nonempty M'] (h_step_hyp_23194 : B → Finset M'),
      ψ.val (convexMeasureDef_462 node h_step_hyp_23194) pos = lam fun b => (h_step_hyp_23194 b).card := fun h_step_hyp_23194 =>
    core_arithmetic_eq_of_card_lem ψ node pos fun b => (card_eq_lem_96 (fun b => (h_step_hyp_23194 b).card) b).symm
  have hmono : ∀ m m' : B → ℕ, m ≤ m' → lam m ≤ lam m' := fun m m' h =>
    tensor_liouville_le_lem_220 ψ (core_arithmetic_prop_of_card_lem_14 node pos fun b => by rw [card_eq_lem_96, card_eq_lem_96]; exact h b)
  have coeff_ne_zero_of_val_lem : ∀ m : B → ℕ, (∀ b, 0 < m b) → convexMeasureDef_462 node (IsCardLePred92 m) ≠ 0 := fun m hm =>
    core_arithmetic_ne_zero_lem_526 node fun b => card_pos.1 (by rw [card_eq_lem_96]; exact hm b)
  have matrix_linear_le_lem_250 : ∀ m m' : B → ℕ, (∀ b, 0 < m b) → (∀ b, 0 < m' b) →
      lam (m * m') = lam m + lam m' := by
    intro m m' hm hm'
    have e1 : ψ.val (convexMeasureDef_462 node fun b => IsCardLePred92 m b ×ˢ IsCardLePred92 m' b) pos = lam (m * m') := by
      rw [h_integral_hyp_50 (fun b => IsCardLePred92 m b ×ˢ IsCardLePred92 m' b)]
      congr 1; funext b; simp [card_product, card_eq_lem_96]
    rw [← e1, tensor_liouville_eq_lem_710 ψ (core_arithmetic_eq_lem_7764 node pos _ _).1 (core_arithmetic_eq_lem_7764 node pos _ _).2,
      ψ.mul pos (coeff_ne_zero_of_val_lem m hm) (coeff_ne_zero_of_val_lem m' hm')]
  have h1 : lam 1 = 0 := by simpa using matrix_linear_le_lem_250 1 1 (fun _ => one_pos) fun _ => one_pos
  have hms : ∀ (b : B) (k : ℕ), 0 < k → ∀ b', 0 < (Pi.mulSingle b k : B → ℕ) b' :=
    fun b k hk b' => by
    rw [Pi.mulSingle_apply]; split_ifs
    exacts [hk, one_pos]
  have h_prod_hyp_2 : ∀ b (k : ℕ), 0 < k →
      lam (Pi.mulSingle b k) = ψ.I b (fun a : {a // node a = b} => pos a) * Real.log k := by
    intro b k hk
    have e : lam (Pi.mulSingle b 2) = ψ.val (convexMeasureDef_462 node (IsCoreArithmeticIffPred72 b)) pos := by
      rw [h_integral_hyp_50 (IsCoreArithmeticIffPred72 b)]
      congr 1; funext b'; by_cases h : b' = b <;> simp [IsCoreArithmeticIffPred72, h, Pi.mulSingle_apply]
    rw [log_eq_lem_102 (fun k => lam (Pi.mulSingle b k)) (fun a a' ha ha' => by
        rw [← matrix_linear_le_lem_250 _ _ (hms b a ha) (hms b a' ha'), Pi.mulSingle_mul])
      (fun a a' _ h => hmono _ _ (Pi.mulSingle_mono b h)) hk, e,
      tensor_liouville_eq_lem_710 ψ (core_arithmetic_eq_lem_24194 node pos b) (core_arithmetic_eq_lem_24332 node pos b), TensorLiouvilleExtNs.I]
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ m : B → ℕ, (∀ b, 0 < m b) → ∀ s : Finset B,
      lam (∏ b ∈ s, Pi.mulSingle b (m b)) =
        ∑ b ∈ s, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (m b) := by
    intro m hm s
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha, matrix_linear_le_lem_250 _ _ (hms a _ (hm a)) ?_, h_prod_hyp_2 a _ (hm a), ih]
      intro b
      rw [Finset.prod_apply]
      exact prod_pos fun i _ => hms i _ (hm i) b
  rw [h_integral_hyp_50 MatrixLinearNs2340, ← mvpoly_poly_tot_deg_le_lem_206 _ (fun b => card_pos.2 (hM b)), univ_prod_mulSingle]

theorem log_card_sum_eq_lem_22 {T : ConvexMeasureNs1988 B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (MatrixLinearNs2340 : B → Finset M) (hM : ∀ b, (MatrixLinearNs2340 b).Nonempty) :
    ψ.val (T.coreArithmeticDef_88 node MatrixLinearNs2340) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (MatrixLinearNs2340 b).card := by
  rw [tensor_liouville_eq_lem_710 ψ (core_arithmetic_prop_lem_1470 T node MatrixLinearNs2340 _) (core_arithmetic_prop_lem_1026 T node MatrixLinearNs2340 _),
    tensor_liouville_eq_lem_624 ψ h0 (core_arithmetic_ne_zero_lem_526 node hM) y pos, log_card_sum_eq_lem_10 ψ node pos hM]

theorem tensor_liouville_le_lem_266 {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) (f : A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos := by
  classical
  refine div_le_div_of_nonneg_right (tensor_liouville_le_lem_220 ψ (TensorLiouvilleNs146.core_arithmetic_prop_of_prod_lem_2 (fun _ => .refl _) (fun _ _ => id)
    (fun _ _ _ => 1) (Loc.sum_prod_mem_of_mvpoly_poly_lem (L := fun a (x' : A' → Bool) (x : A → Bool) =>
      if x' a = x (f a) then (1 : ℚ) else 0) univ fun a _ => CoreArithmeticClosureNs2.core_arithmetic_eq_lem_236 (p := pos (f a))
        fun _ _ _ _ h1 h2 =>
          congrArg₂ (fun s t => if s = t then (1 : ℚ) else 0) (h1 a rfl) (h2 (f a) rfl))
      fun z w x' => ?_))
    (Real.log_pos one_lt_two).le
  simp only [Equiv.refl_apply, id, prod_const_one, one_mul, coreArithmeticDef_502, ConvexMeasureNs1988.IsCoreArithmeticNePred26]
  rw [Fintype.sum_eq_single (fun _ => z b) fun x hx =>
    mul_eq_zero_of_right _ (if_neg fun h => hx (funext h.2))]
  simp only [Fintype.prod_ite_zero, prod_const_one]
  exact core_arithmetic_eq_lem_3152 (by tauto)

theorem core_arithmetic_eq_of_surj_lem_4 {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) {f : A' → A}
    (hf : Function.Surjective f) : ψ.I b (pos ∘ f) = ψ.I b pos := by
  refine le_antisymm (tensor_liouville_le_lem_266 ψ b pos f) ?_
  have := tensor_liouville_le_lem_266 ψ b (pos ∘ f) (Function.surjInv hf)
  rwa [show (pos ∘ f) ∘ Function.surjInv hf = pos from
    funext fun a => by simp [Function.surjInv_eq hf]] at this

theorem tensor_liouville_le_lem_164 {F : LogPlacedTensorCost P} (hF : ψ.SchemesCurvesNs66 F id id) (b : B) (pos : A → P) :
    F.g pos ≤ ψ.I b pos := by
  classical
  rw [LogPlacedTensorCost.g, TensorLiouvilleExtNs.I]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · rw [F.matrix_linear_prop_lem_2592 (core_arithmetic_prop_lem_1934 (A := Bool) (univ : Finset A)) pos fun u => isEmptyElim u]
    exact tensor_liouville_le_lem_6 ψ _ _
  have he : core_arithmetic_prop_lem_1934 (A := Bool) (univ : Finset A) =
      (ConvexMeasureNs1988.IsCoreArithmeticNePred26 b A).abelian_heights_le_lem (fun _ _ => ()) fun _ _ => 1 := by
    funext x
    simp only [ConvexMeasureNs1988.abelian_heights_le_lem, prod_const_one, one_mul, ConvexMeasureNs1988.IsCoreArithmeticNePred26]
    rw [Fintype.sum_eq_single (Function.update (fun _ => false) b (x a₀)) fun z hz => ?_]
    · simp only [core_arithmetic_prop_lem_1934, mem_univ, true_implies, forall_const, Function.update_self]
      exact core_arithmetic_eq_lem_6280 ⟨fun h => ⟨fun b' hb' => Function.update_of_ne hb' _ _, fun a => h a a₀⟩,
        fun ⟨_, h⟩ u v => (h u).trans (h v).symm⟩
    exact if_neg fun ⟨h1, h2⟩ => hz (funext fun b' => if hb : b' = b then by subst hb; simp [h2 a₀]
      else by simp [h1 b' hb, Function.update_of_ne hb])
  exact (hF _ pos).symm.trans_le (by rw [he]; exact tensor_liouville_le_lem_64 ψ _ pos _ _)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
