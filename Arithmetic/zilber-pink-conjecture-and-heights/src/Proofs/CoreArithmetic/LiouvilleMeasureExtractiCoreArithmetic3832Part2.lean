module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticNs3546Part2
import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCoreArithmeticLe

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v,
    Fintype (Y v)]

set_option linter.unusedSectionVars false

section coreArithmeticDef_2422
variable (F : LogPlacedTensorCost P) (y : V → P)

theorem core_arithmetic_prop_lem_3832 {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {T : (∀ v, X v) → ℚ} (S :
    Finset V)
    (h0 : T ≠ 0) : F.val (core_arithmetic_eq_lem_4396 (tensorKronecker T (core_arithmetic_prop_lem_1934 (A := M) S)) y) =
      F.val (core_arithmetic_eq_lem_4396 T y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  rw [F.mul _ _ _ h0 (core_arithmetic_ne_zero_lem_664 _), F.tensor_liouville_prop_lem_124]

def coreArithmeticDef_2422 : CoreArithmeticNs1488 V where
  val T := F.val (core_arithmetic_eq_lem_4396 T y)
  G := F.g y
  g S := F.g fun v : S => y v
  g_nonneg _ := F.log_le_lem_16 _
  core_arithmetic_le_lem_1050 _ := F.tensor_liouville_le_lem_202 (by rintro _ ⟨v, rfl⟩; exact ⟨v, rfl⟩)
  mono h h0 := F.mono _ _ y h.tensor_liouville_le_lem_2 h0
  matrix_linear_exists_lem_362 hS hT := (F.mul _ _ y hS hT).le
  pow n _ := F.pow _ y n
  sum_le T _ h h0 := F.log_card_sum_le_lem_2 T y h h0
  core_arithmetic_le_of_poly_lem_2 h _ := F.core_arithmetic_le_of_poly_lem_2 h y
  unit := core_arithmetic_prop_lem_3832 F y

@[simp] theorem core_arithmetic_eq_lem_6898 (T : (∀ v, X v) → ℚ) : (coreArithmeticDef_2422 F y).val T = F.val (core_arithmetic_eq_lem_4396 T y) := rfl
@[simp] theorem core_arithmetic_eq_lem_17070 : (coreArithmeticDef_2422 F y).G = F.g y := rfl
@[simp] theorem core_arithmetic_ne_zero_lem_242 (S : Finset V) : (coreArithmeticDef_2422 F y).g S = F.g fun v : S => y v := rfl
end coreArithmeticDef_2422

namespace CoreArithmeticNs1488
variable (φ : CoreArithmeticNs1488 V) {Λ : V → Type} [∀ v, Fintype (Λ v)]

theorem core_arithmetic_le_lem_1916 (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v,
    Λ v → ℕ)
    (h : poly_tot_deg_mem_of_mvpoly_lem c T n τ ≠ 0) :
    φ.val (poly_tot_deg_mem_of_mvpoly_lem c T n τ) + IsSumEqPred24 β τ ≤ n * φ.IsAbsExistsPred88 T fun v a => β v (c v a) :=
  φ.core_arithmetic_le_of_sum_lem_10 (PolynomialRingsNs1934.poly_tot_deg_mem_of_mvpoly_lem c β (PolynomialRingsNs1934.core_arithmetic_eq_lem_114 _ _)) h

theorem core_arithmetic_eq_lem_9288 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) : φ.IsAbsExistsPred88 T 0 = φ.val T := by
  refine le_antisymm (φ.core_arithmetic_le_lem_1420 h0 fun n τ hp => by simpa [IsSumEqPred24] using φ.core_arithmetic_le_lem_6524 hp) ?_
  simpa using φ.core_arithmetic_le_of_sum_lem_36 (n := 1) (w := 0) (wt := 0) (fun v a _ => a) (fun _ _ => True)
    (fun x _ => by simp [tensorPower]) (fun x h => absurd (fun _ => trivial) h) (fun _ _ => by simp) h0

theorem core_arithmetic_le_of_sum_lem_52 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) {wt IsArtinGaloisLtPred98 : ∀ v, X v → ℝ} {c : ℝ}
    (h : ∀ x, T x ≠ 0 → ∑ v, wt v (x v) ≤ ∑ v, IsArtinGaloisLtPred98 v (x v) + c) : φ.IsAbsExistsPred88 T wt ≤ φ.IsAbsExistsPred88 T IsArtinGaloisLtPred98 + c :=
        by
  refine φ.core_arithmetic_le_lem_1420 h0 fun n τ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have ht := core_arithmetic_eq_lem_23474 hz
  have hT : ∀ i, T (fun v => z v i) ≠ 0 := fun i =>
    prod_ne_zero_iff.1 (sum_ne_zero_lem_68 hz) i (mem_univ _)
  have e1 : IsSumEqPred24 wt τ = ∑ v, ∑ i, wt v (z v i) := sum_eq_lem_1074 wt ht
  have e2 : IsSumEqPred24 IsArtinGaloisLtPred98 τ = ∑ v, ∑ i, IsArtinGaloisLtPred98 v (z v i) := sum_eq_lem_1074 IsArtinGaloisLtPred98 ht
  have := φ.core_arithmetic_le_lem_1916 (fun _ a => a) IsArtinGaloisLtPred98 T n τ hp
  have key : ∑ v, ∑ i, wt v (z v i) ≤ ∑ v, ∑ i, IsArtinGaloisLtPred98 v (z v i) + n * c :=
    calc _ = ∑ i, ∑ v, wt v (z v i) := sum_comm
      _ ≤ ∑ i : Fin n, (∑ v, IsArtinGaloisLtPred98 v (z v i) + c) := sum_le_sum fun i _ => h _ (hT i)
      _ = _ := by rw [sum_add_distrib, sum_comm]; simp
  rw [mul_add]; linarith

private theorem core_arithmetic_le_of_sum_lem_46 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {ws : ∀ v, X v → ℝ} {wt : ∀
    v, Y v → ℝ}
    (h : PolynomialRingsNs1934 S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v)) (h0 : S ≠ 0) : φ.IsAbsExistsPred88 S ws ≤
        φ.IsAbsExistsPred88 T wt := by
  refine φ.core_arithmetic_le_lem_1420 h0 fun n τ hp => ?_
  obtain ⟨A, e, hl, hw⟩ := h.tensorPower n
  have h' : PolynomialRingsNs1934 (tensorPower n S) (fun z => ∑ v, ∑ i, ws v (z v i)) (tensorPower n T) fun z => ∑ v, ∑ i, wt v (z v i)
      :=
    ⟨A, e, hl, fun x z hz hA => (sum_comm.trans_le (hw x z hz hA)).trans_eq sum_comm⟩
  exact φ.core_arithmetic_le_of_sum_lem_10 (PolynomialRingsNs1934.poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) ws h') hp

theorem core_arithmetic_le_of_sum_lem_6 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (A : ∀ v, X v → Y v → ℤ)
    (h : ∀ x, S x = tensorLiouvilleDef_120 (fun v a b => (A v a b : ℚ)) T x) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤
        ∑ v, wt v (z v)) :
    φ.IsAbsExistsPred88 S ws ≤ φ.IsAbsExistsPred88 T wt :=
  φ.core_arithmetic_le_of_sum_lem_46 (PolynomialRingsNs1934.core_arithmetic_prop_of_sum_prod_lem_8 A h hw) h0

theorem core_arithmetic_le_of_poly_sum_lem {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {A : ∀ v, X v → Y v → Polynomial ℤ} {e
    : ℕ}
    (h : CoreArithmeticNs3546 A e S T) (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤
        ∑ v, wt v (z v)) :
    φ.IsAbsExistsPred88 S ws ≤ φ.IsAbsExistsPred88 T wt :=
  φ.core_arithmetic_le_of_sum_lem_46 ⟨A, e, h, hw⟩ h0

theorem core_arithmetic_le_lem_3354 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (h : ∀ x, S x = T
    fun v => f v (x v))
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) :
    φ.IsAbsExistsPred88 S ws ≤ φ.IsAbsExistsPred88 T wt :=
  φ.core_arithmetic_le_of_sum_lem_46 ((PolynomialRingsNs1934.core_arithmetic_eq_lem_114 T _).tensorLiouvilleDef_10 f (fun _ _ => True) (fun x _ => h x) (fun _ hx => absurd
      (fun _ => trivial) hx)
    fun x _ => sum_le_sum fun v _ => hw v (x v)) h0

theorem core_arithmetic_le_lem_1272 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X
    v → ℝ)
    (wt : ∀ v, Y v → ℝ) : φ.IsAbsExistsPred88 (tensorKronecker S T) (fun v a => ws v a.1 + wt v a.2) ≤ φ.IsAbsExistsPred88 S ws + φ.IsAbsExistsPred88 T
        wt := by
  refine φ.core_arithmetic_le_lem_1420 (core_arithmetic_ne_zero_lem_108 hS hT) fun n σ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hσ := core_arithmetic_eq_lem_23474 hz
  set τ := fun v => card_le_of_mvpoly_poly_lem_20 Prod.fst (z v)
  set τ' := fun v => card_le_of_mvpoly_poly_lem_20 Prod.snd (z v)
  have heq : ∀ x : ∀ v, Fin n → X v × Y v, (∀ v, card_le_of_mvpoly_poly_lem_20 (fun a => a) (x v) = σ v) →
      poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) (tensorKronecker S T) n σ x =
        poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) S n τ (fun v i => (x v i).1) * poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ' (fun v i => (x
            v i).2) := by
    intro x hx
    have h1 : ∀ v, card_le_of_mvpoly_poly_lem_20 (fun a => a) (fun i => (x v i).1) = τ v := fun v =>
      core_arithmetic_eq_lem_19602 Prod.fst ((hx v).trans (hσ v).symm)
    have h2 : ∀ v, card_le_of_mvpoly_poly_lem_20 (fun a => a) (fun i => (x v i).2) = τ' v := fun v =>
      core_arithmetic_eq_lem_19602 Prod.snd ((hx v).trans (hσ v).symm)
    rw [core_arithmetic_eq_lem_2220 _ _ hx, core_arithmetic_eq_lem_2220 _ _ h1, core_arithmetic_eq_lem_2220 _ _ h2]
    simp only [tensorPower, tensorKronecker, prod_mul_distrib]
  have hR : CoreArithmeticNs1646 (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) (tensorKronecker S T) n σ)
      (tensorKronecker (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) S n τ) (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ')) :=
    core_arithmetic_prop_lem_974 (fun v a => (fun i => (a i).1, fun i => (a i).2)) (fun v a => card_le_of_mvpoly_poly_lem_20 (fun a => a) a =
        σ v)
      heq fun x hx => core_arithmetic_eq_zero_lem_242 _ _ hx
  have hS' : poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) S n τ ≠ 0 := fun h => hz (by rw [heq z hσ, h]; simp)
  have hT' : poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ' ≠ 0 := fun h => hz (by rw [heq z hσ, h]; simp)
  have t1 : IsSumEqPred24 ws τ = ∑ v, ∑ i, ws v (z v i).1 := sum_eq_lem_1074 (c := fun _ a => a) (z := fun v i =>
      (z v i).1) ws
    fun v => rfl
  have t2 : IsSumEqPred24 wt τ' = ∑ v, ∑ i, wt v (z v i).2 := sum_eq_lem_1074 (c := fun _ a => a) (z := fun v i
      => (z v i).2) wt
    fun v => rfl
  have absDef_436 : IsSumEqPred24 (fun v a => ws v a.1 + wt v a.2) σ = IsSumEqPred24 ws τ + IsSumEqPred24 wt τ' := by
    rw [sum_eq_lem_1074 _ hσ, t1, t2]; simp [sum_add_distrib]
  rw [absDef_436, mul_add]
  linarith [φ.mono hR hp, φ.matrix_linear_exists_lem_362 hS' hT', φ.core_arithmetic_le_lem_1916 (fun _ a => a) ws S n τ hS',
    φ.core_arithmetic_le_lem_1916 (fun _ a => a) wt T n τ' hT']

private theorem sum_le_lem_82 {M : Type} (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {n : ℕ} (u :
    Fin n → M)
    (hu : ∀ i, T (u i) ≠ 0) : φ.IsAbsExistsPred88 (sum_eq_lem_390 fun i => T (u i)) (fun v a => ∑ i, wt v (a i)) ≤
      ∑ i, φ.IsAbsExistsPred88 (T (u i)) wt := by
  induction n with
  | zero =>
    have e1 : (sum_eq_lem_390 fun i : Fin 0 => T (u i)) = tensorPower 0 (0 : (∀ v, X v) → ℚ) := by funext z; simp
        [sum_eq_lem_390, tensorPower]
    have e2 : (fun v (a : Fin 0 → X v) => ∑ i, wt v (a i)) = 0 := by funext v a; simp
    rw [e2, φ.core_arithmetic_eq_lem_9288 (core_arithmetic_ne_zero_lem_310 hu), e1, φ.core_arithmetic_ne_zero_lem_78]; simp
  | succ n ih =>
    have h1 : φ.IsAbsExistsPred88 (sum_eq_lem_390 fun i => T (u i)) (fun v a => ∑ i, wt v (a i)) ≤
        φ.IsAbsExistsPred88 (tensorKronecker (T (u 0)) (sum_eq_lem_390 fun i : Fin n => T (u i.succ))) (fun v a => wt v a.1 + ∑ i, wt v
            (a.2 i)) :=
      φ.core_arithmetic_le_lem_3354 (fun v a => (a 0, fun i => a i.succ)) (fun x => by simp only [sum_eq_lem_390, tensorKronecker,
          Fin.prod_univ_succ])
        (core_arithmetic_ne_zero_lem_310 hu) fun v a => (Fin.sum_univ_succ _).le
    have h2 := φ.core_arithmetic_le_lem_1272 (hu 0) (core_arithmetic_ne_zero_lem_310 fun i : Fin n => hu i.succ) wt fun v a => ∑ i, wt v
        (a i)
    have h3 := ih (fun i : Fin n => u i.succ) fun i : Fin n => hu i.succ
    rw [Fin.sum_univ_succ]; linarith

theorem sum_eq_lem_990 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ) (n : ℕ) :
    φ.IsAbsExistsPred88 (tensorPower n T) (fun v a => ∑ i, wt v (a i)) = n * φ.IsAbsExistsPred88 T wt := by
  refine le_antisymm ?_ ?_
  · rw [core_arithmetic_eq_lem_15606]; exact (φ.sum_le_lem_82 (fun _ : Unit => T) wt (fun _ => ()) fun _ =>
      h0).trans_eq (by simp)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : (fun v (a : Fin 0 → X v) => ∑ i, wt v (a i)) = 0 := by funext v a; simp
    rw [this, φ.core_arithmetic_eq_lem_9288 (core_arithmetic_ne_zero_lem_650 h0 0), φ.core_arithmetic_ne_zero_lem_78]; simp
  rw [← le_div_iff₀' (by exact_mod_cast hn : (0 : ℝ) < n)]
  refine φ.core_arithmetic_le_lem_1420 h0 fun m τ hp => ?_
  have := φ.core_arithmetic_le_of_sum_lem_36 (n := m) (T := tensorPower n T) (wt := fun v a => ∑ i, wt v (a i)) (w := n *
      IsSumEqPred24 wt τ)
    (R := tensorPower n (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T m τ)) (fun v a j i => a i j) (fun v a => ∀ i, card_le_of_mvpoly_poly_lem_20 (fun x => x)
        (a i) = τ v)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (core_arithmetic_ne_zero_lem_650 hp n)
  · rw [φ.pow n hp] at this
    rw [mul_div_assoc', le_div_iff₀ (by exact_mod_cast hn)]; linarith
  · simp only [tensorPower, core_arithmetic_eq_lem_2220 _ _ (fun v => hx v _)]; exact prod_comm
  · push Not at hx; obtain ⟨v, i, hi⟩ := hx
    exact prod_eq_zero (mem_univ i) (core_arithmetic_eq_zero_lem_242 _ _ fun h => hi (h v))
  · have e : ∀ i, IsSumEqPred24 wt τ = ∑ v, ∑ j, wt v (x v i j) := fun i =>
      sum_eq_lem_1074 (c := fun _ a => a) (z := fun v => x v i) wt fun v => hx v i
    refine le_of_eq ?_
    calc (n : ℝ) * IsSumEqPred24 wt τ = ∑ i : Fin n, ∑ v, ∑ j, wt v (x v i j) := by simp [← e]
      _ = _ := sum_comm.trans (sum_congr rfl fun v _ => sum_comm)

theorem core_arithmetic_le_lem_682 (ψ : CoreArithmeticNs1488 V) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ)
    (h : ∀ n τ, poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ ≠ 0 →
      φ.val (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ) ≤ ψ.val (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ)) :
    φ.IsAbsExistsPred88 T wt ≤ ψ.IsAbsExistsPred88 T wt :=
  φ.core_arithmetic_le_lem_1420 h0 fun n τ hp => by linarith [h n τ hp, ψ.core_arithmetic_le_lem_1916 (fun _ a => a) wt T n τ hp]

private theorem sum_ne_zero_lem_60 {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (n
    : ℕ)
    (τ : ∀ v, X v → ℕ) : ∃ W : (Fin n → M) → (∀ v, Fin n → X v) → ℚ,
      poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) (∑ m, T m) n τ = ∑ u, W u ∧
      ∀ u, W u ≠ 0 → (∀ i, T (u i) ≠ 0) ∧ φ.val (W u) + IsSumEqPred24 wt τ ≤ ∑ i, φ.IsAbsExistsPred88 (T (u i)) wt := by
  classical
  refine ⟨fun u z => if ∀ v, card_le_of_mvpoly_poly_lem_20 (fun a => a) (z v) = τ v then sum_eq_lem_390 (fun i => T (u i)) z else 0, ?_,
      fun u hu => ?_⟩
  · funext z
    by_cases hz : ∀ v, card_le_of_mvpoly_poly_lem_20 (fun a => a) (z v) = τ v
    · simp [core_arithmetic_eq_lem_2220 _ _ hz, Finset.sum_apply, hz, tensorPower, sum_eq_lem_390, Fintype.prod_sum]
    · simp only [core_arithmetic_eq_zero_lem_242 _ _ hz, Finset.sum_apply, hz, ↓reduceIte, sum_const_zero]
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hu
  have hz' : ∀ v, card_le_of_mvpoly_poly_lem_20 (fun a => a) (z v) = τ v := by by_contra h; exact hz (by simp only [h,
      ↓reduceIte, Pi.zero_apply])
  have hT : ∀ i, T (u i) ≠ 0 := fun i h => hz (by
    simp only [hz', implies_true, ↓reduceIte, sum_eq_lem_390]; exact prod_eq_zero (mem_univ i) (congrFun h _))
  refine ⟨hT, le_trans ?_ (φ.sum_le_lem_82 T wt u hT)⟩
  simpa using φ.core_arithmetic_le_of_sum_lem_36 (n := 1) (T := sum_eq_lem_390 fun i => T (u i)) (wt := fun v a => ∑ i, wt v
      (a i))
    (fun v a _ => a) (fun v a => card_le_of_mvpoly_poly_lem_20 (fun a => a) a = τ v) (fun x hx => by simp [tensorPower, hx])
    (fun x hx => by simp only [hx, ↓reduceIte]) (fun x hx => by rw [sum_eq_lem_1074 wt hx]; simp) hu

theorem log_card_sum_le_lem_42 {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {s : ℝ}
    (h : ∀ m, T m ≠ 0 → φ.IsAbsExistsPred88 (T m) wt ≤ s) (hs : ∑ m, T m ≠ 0) :
    φ.IsAbsExistsPred88 (∑ m, T m) wt ≤ s + φ.G * Real.log (Fintype.card M) := by
  refine φ.core_arithmetic_le_lem_1420 hs fun n τ hp => ?_
  obtain ⟨W, hW, hb⟩ := φ.sum_ne_zero_lem_60 T wt n τ
  rw [hW] at hp ⊢
  have := φ.sum_le W (s := n * s - IsSumEqPred24 wt τ) (fun u hu => by
    obtain ⟨hT, hle⟩ := hb u hu
    have : ∑ i, φ.IsAbsExistsPred88 (T (u i)) wt ≤ ∑ _i : Fin n, s := sum_le_sum fun i _ => h _ (hT i)
    simp at this; linarith) hp
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at this
  nlinarith

private theorem log_exp_le_of_sum_lem_2 {U K : Type} [Fintype U] [Fintype K] (W : U → (∀ v, X v) → ℚ) (cl : U
    → K)
    {s : U → ℝ} {w G : ℝ} (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∀ u u', cl u = cl u' → s u = s u')
    (h : ∀ u, W u ≠ 0 → φ.val (W u) + w ≤ s u) (hW : ∑ u, W u ≠ 0) :
    φ.val (∑ u, W u) + w ≤ G * Real.log (∑ u, Real.exp (s u / G)) + φ.G * Real.log (Fintype.card K)
        := by
  classical
  rw [← Fintype.sum_fiberwise cl W] at hW ⊢
  have := φ.sum_le (fun k => ∑ u : {u // cl u = k}, W u) (s := G * Real.log (∑ u, Real.exp (s u /
      G)) - w)
    (fun k hk => ?_) hW
  · linarith
  obtain ⟨⟨u₀, h_ne_zero_hyp_810⟩, -, h_prod_ne_zero_hyp_6⟩ := exists_ne_zero_of_sum_ne_zero hk
  have core_arithmetic_prop_lem_2620 := φ.sum_le (fun u : {u // cl u = k} => W u) (s := s u₀ - w) (fun u hu => by
    have := h u hu; rw [hs u u₀ (u.2.trans h_ne_zero_hyp_810.symm)] at this; linarith) hk
  have hc : (1 : ℝ) ≤ Fintype.card {u // cl u = k} := Nat.one_le_cast.2 (Fintype.card_pos_iff.2
      ⟨⟨u₀, h_ne_zero_hyp_810⟩⟩)
  have e1 : (Fintype.card {u // cl u = k} : ℝ) * Real.exp (s u₀ / G) ≤ ∑ u, Real.exp (s u / G) :=
    calc _ = ∑ u ∈ univ.filter (cl · = k), Real.exp (s u / G) := by
          rw [Fintype.card_subtype, ← nsmul_eq_mul, ← sum_const]
          exact sum_congr rfl fun u hu => by rw [hs u u₀ ((mem_filter.1 hu).2.trans h_ne_zero_hyp_810.symm)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
  have e2 := Real.log_le_log (by positivity) e1
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at e2
  have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_left e2 h0.le
  rw [mul_add, mul_div_cancel₀ _ h0.ne'] at matrix_linear_eq_lem_9940
  have matrix_linear_eq_lem_662 := mul_le_mul_of_nonneg_right hG (Real.log_nonneg hc)
  linarith

private theorem log_exp_sum_le_lem {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ)
    {G : ℝ}
    (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    φ.IsAbsExistsPred88 (∑ m, T m) wt ≤ G * Real.log (∑ m, Real.exp (φ.IsAbsExistsPred88 (T m) wt / G)) := by
  classical
  refine CoreArithmeticNs2646.core_arithmetic_le_lem_1420 (C := G * Fintype.card M) (fun n τ hp => ?_) hs
  obtain ⟨W, hW, hb⟩ := φ.sum_ne_zero_lem_60 T wt n τ
  rw [hW] at hp ⊢
  have := φ.log_exp_le_of_sum_lem_2 W (fun u m => (⟨card_le_of_mvpoly_poly_lem_20 (fun a => a) u m, sum_lt_lem_154 _ _ _⟩ : Fin (n + 1))) hG h0
    (s := fun u => ∑ i, φ.IsAbsExistsPred88 (T (u i)) wt) (w := IsSumEqPred24 wt τ) (fun u u' he => ?_) (fun u hu => (hb
        u hu).2) hp
  · have e : ∑ u : Fin n → M, Real.exp ((∑ i, φ.IsAbsExistsPred88 (T (u i)) wt) / G) =
        (∑ m, Real.exp (φ.IsAbsExistsPred88 (T m) wt / G)) ^ n := by
      rw [Fintype.sum_pow]; simp [sum_div, Real.exp_sum]
    rw [e, Real.log_pow, Fintype.card_fun, Fintype.card_fin] at this
    push_cast at this
    rw [Real.log_pow] at this
    have := mul_le_mul_of_nonneg_right hG
      (mul_nonneg (Nat.cast_nonneg (Fintype.card M)) (Real.log_nonneg (le_add_of_nonneg_left
          n.cast_nonneg)))
    linarith
  · have hc : card_le_of_mvpoly_poly_lem_20 (fun a => a) u = card_le_of_mvpoly_poly_lem_20 (fun a => a) u' := funext fun m => congrArg Fin.val (congrFun
      he m)
    exact (sum_eq_lem_1362 (fun a => a) u fun m => φ.IsAbsExistsPred88 (T m) wt).trans
      (by rw [hc]; exact (sum_eq_lem_1362 (fun a => a) u' fun m => φ.IsAbsExistsPred88 (T m) wt).symm)

theorem exp_sum_ne_zero_lem_4 {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {G : ℝ} (hG
    : φ.G ≤ G)
    (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    Real.exp (φ.IsAbsExistsPred88 (∑ m, T m) wt / G) ≤
      open Classical in ∑ m with T m ≠ 0, Real.exp (φ.IsAbsExistsPred88 (T m) wt / G) := by
  classical
  have e : ∑ m, T m = ∑ m : {m // T m ≠ 0}, T m :=
    (sum_filter_ne_zero _).symm.trans (sum_subtype _ (p := fun m => T m ≠ 0) (fun _ => by simp) _)
  have := φ.log_exp_sum_le_lem (fun m : {m // T m ≠ 0} => T m) wt hG h0 (e ▸ hs)
  rw [← e] at this
  obtain ⟨m, -, hm⟩ := exists_ne_zero_of_sum_ne_zero hs
  have hpos : 0 < ∑ m : {m // T m ≠ 0}, Real.exp (φ.IsAbsExistsPred88 (T m) wt / G) :=
    sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨m, hm⟩, mem_univ _⟩
  calc _ ≤ ∑ m : {m // T m ≠ 0}, Real.exp (φ.IsAbsExistsPred88 (T m) wt / G) := by
        rw [← Real.le_log_iff_exp_le hpos, div_le_iff₀' h0]; exact this
    _ = _ := by convert (sum_subtype (univ.filter fun m => T m ≠ 0) (p := fun m => T m ≠ 0) (fun _
        => by simp) _).symm; rfl

theorem matrix_linear_exists_lem_8 (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (n : ℕ)
    :
    ∃ τ, poly_tot_deg_mem_of_mvpoly_lem c T n τ ≠ 0 ∧ n * (φ.IsAbsExistsPred88 T fun v a => β v (c v a)) ≤ φ.val (poly_tot_deg_mem_of_mvpoly_lem c T n τ) + IsSumEqPred24 β
        τ +
      φ.G * ((∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1)) := by
  classical
  have hs : ∑ τ : ∀ v, Λ v → Fin (n + 1), poly_tot_deg_mem_of_mvpoly_lem c T n (fun v l => τ v l) ≠ 0 := by
    rw [core_arithmetic_eq_of_sum_lem_36]; exact core_arithmetic_ne_zero_lem_650 h0 n
  obtain ⟨τ, hτ, hmax⟩ := exists_max_image (univ.filter fun τ : ∀ v, Λ v → Fin (n + 1) =>
    poly_tot_deg_mem_of_mvpoly_lem c T n (fun v l => τ v l) ≠ 0) (fun τ => φ.val (poly_tot_deg_mem_of_mvpoly_lem c T n (fun v l => τ v l)) + IsSumEqPred24 β
        (fun v l => τ v l))
    (by obtain ⟨τ, -, h⟩ := exists_ne_zero_of_sum_ne_zero hs; exact ⟨τ, by simpa⟩)
  refine ⟨fun v l => τ v l, (mem_filter.1 hτ).2, ?_⟩
  have hB := φ.log_card_sum_le_lem_42 (s := φ.val (poly_tot_deg_mem_of_mvpoly_lem c T n fun v l => τ v l) + IsSumEqPred24 β fun v l => τ v l) _
    (fun v a => ∑ i, β v (c v (a i))) (fun τ' hτ' => ?_) hs
  · rw [core_arithmetic_eq_of_sum_lem_36, log_card_sum_eq_lem_6, φ.sum_eq_lem_990 h0 (fun v a => β v (c v a))] at hB
    linarith
  refine (φ.core_arithmetic_le_of_sum_lem_52 hτ' (IsArtinGaloisLtPred98 := 0) (c := IsSumEqPred24 β fun v l => τ' v l) fun x hx => ?_).trans
      ?_
  · simp [sum_eq_lem_1074 β (core_arithmetic_eq_lem_23474 hx)]
  · rw [φ.core_arithmetic_eq_lem_9288 hτ']; exact hmax τ' (mem_filter.2 ⟨mem_univ _, hτ'⟩)

end CoreArithmeticNs1488
end PlacedTensorLiouville.LiouvilleMeasureExtraction
