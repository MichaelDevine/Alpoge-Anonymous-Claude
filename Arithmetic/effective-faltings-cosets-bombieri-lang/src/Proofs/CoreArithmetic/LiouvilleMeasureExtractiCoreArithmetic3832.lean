module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticNs3546
import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticLe

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

section coreArithmeticDef_2422
variable (F : LogPlacedTensorCost P) (y : V → P)

theorem core_arithmetic_prop_lem_3832 {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {T : (∀ v, X v) → ℚ} (S : Finset V)
    (h0 : T ≠ 0) : F.val (core_arithmetic_eq_lem_4396 (tensorKronecker T (core_arithmetic_prop_lem_1934 (A := M) S)) y) =
      F.val (core_arithmetic_eq_lem_4396 T y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  rw [F.mul _ _ y h0 (core_arithmetic_ne_zero_lem_664 S), F.tensor_liouville_prop_lem_124]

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

theorem core_arithmetic_le_lem_1916 (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, Λ v → ℕ)
    (h : poly_tot_deg_mem_of_mvpoly_lem c T n τ ≠ 0) :
    φ.val (poly_tot_deg_mem_of_mvpoly_lem c T n τ) + IsSumEqPred24 β τ ≤ n * φ.IsAbsExistsPred88 T fun v a => β v (c v a) :=
  φ.core_arithmetic_le_of_sum_lem_10 ((PolynomialRingsNs1934.core_arithmetic_eq_lem_114 _ _).poly_tot_deg_mem_of_mvpoly_lem c β) h

theorem core_arithmetic_eq_lem_9288 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) : φ.IsAbsExistsPred88 T 0 = φ.val T := by
  refine le_antisymm (φ.core_arithmetic_le_lem_1420 h0 fun n τ h => by simpa [IsSumEqPred24] using φ.core_arithmetic_le_lem_6524 h) ?_
  simpa using φ.core_arithmetic_le_of_sum_lem_36 (T := T) (wt := 0) (w := 0) (n := 1) (fun _ a _ => a) (fun _ _ => True)
    (fun _ _ => by simp [tensorPower]) (by simp) (by simp) h0

theorem core_arithmetic_le_of_sum_lem_52 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) {wt IsArtinGaloisLtPred98 : ∀ v, X v → ℝ} {c : ℝ}
    (h : ∀ x, T x ≠ 0 → ∑ v, wt v (x v) ≤ ∑ v, IsArtinGaloisLtPred98 v (x v) + c) : φ.IsAbsExistsPred88 T wt ≤ φ.IsAbsExistsPred88 T IsArtinGaloisLtPred98 + c := by
  refine φ.core_arithmetic_le_lem_1420 h0 fun n τ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hw : IsSumEqPred24 wt τ ≤ IsSumEqPred24 IsArtinGaloisLtPred98 τ + n * c := by
    rw [sum_eq_lem_1074 wt (core_arithmetic_eq_lem_23474 hz), sum_eq_lem_1074 IsArtinGaloisLtPred98 (core_arithmetic_eq_lem_23474 hz), sum_comm,
      sum_comm (s := univ) (t := univ) (f := fun v i => IsArtinGaloisLtPred98 v (z v i))]
    refine (sum_le_sum fun i _ => h _ (prod_ne_zero_iff.1 (sum_ne_zero_lem_68 hz) i (mem_univ i))).trans_eq ?_
    simp [sum_add_distrib]
  linarith [φ.core_arithmetic_le_lem_1916 (fun _ a => a) IsArtinGaloisLtPred98 T n τ hp]

private theorem core_arithmetic_le_of_sum_lem_46 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (h : PolynomialRingsNs1934 S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v)) (h0 : S ≠ 0) : φ.IsAbsExistsPred88 S ws ≤ φ.IsAbsExistsPred88 T wt := by
  refine φ.core_arithmetic_le_lem_1420 h0 fun n τ hp => φ.core_arithmetic_le_of_sum_lem_10 (PolynomialRingsNs1934.poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) ws ?_) hp
  simpa only [sum_comm (γ := Fin n)] using h.tensorPower n

theorem core_arithmetic_le_of_sum_lem_6 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (A : ∀ v, X v → Y v → ℤ)
    (h : ∀ x, S x = tensorLiouvilleDef_120 (fun v a b => (A v a b : ℚ)) T x) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    φ.IsAbsExistsPred88 S ws ≤ φ.IsAbsExistsPred88 T wt :=
  φ.core_arithmetic_le_of_sum_lem_46 (.core_arithmetic_prop_of_sum_prod_lem_8 A h hw) h0

theorem core_arithmetic_le_of_poly_sum_lem {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ}
    (h : CoreArithmeticNs3546 A e S T) (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    φ.IsAbsExistsPred88 S ws ≤ φ.IsAbsExistsPred88 T wt :=
  φ.core_arithmetic_le_of_sum_lem_46 ⟨A, e, h, hw⟩ h0

theorem core_arithmetic_le_lem_3354 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (h : ∀ x, S x = T fun v => f v (x v))
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) :
    φ.IsAbsExistsPred88 S ws ≤ φ.IsAbsExistsPred88 T wt :=
  φ.core_arithmetic_le_of_sum_lem_46 ((PolynomialRingsNs1934.core_arithmetic_eq_lem_114 _ _).tensorLiouvilleDef_10 f (fun _ _ => True) (fun x _ => h x) (by simp)
    fun _ _ => sum_le_sum fun _ _ => hw _ _) h0

theorem core_arithmetic_le_lem_1272 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X v → ℝ)
    (wt : ∀ v, Y v → ℝ) : φ.IsAbsExistsPred88 (tensorKronecker S T) (fun v a => ws v a.1 + wt v a.2) ≤ φ.IsAbsExistsPred88 S ws + φ.IsAbsExistsPred88 T wt := by
  refine φ.core_arithmetic_le_lem_1420 (core_arithmetic_ne_zero_lem_108 hS hT) fun n σ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hσ := core_arithmetic_eq_lem_23474 hz
  set τ : ∀ v, X v → ℕ := fun v => card_le_of_mvpoly_poly_lem_20 Prod.fst (z v)
  set τ' : ∀ v, Y v → ℕ := fun v => card_le_of_mvpoly_poly_lem_20 Prod.snd (z v)
  have hsplit (x : ∀ v, Fin n → X v × Y v) (hx : ∀ v, card_le_of_mvpoly_poly_lem_20 (fun a => a) (x v) = σ v) :
      poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) (tensorKronecker S T) n σ x =
        poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) S n τ (fun v i => (x v i).1) * poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ' fun v i => (x v i).2 := by
    rw [core_arithmetic_eq_lem_2220 _ _ hx, core_arithmetic_eq_lem_2220, core_arithmetic_eq_lem_2220]
    · exact prod_mul_distrib
    · exact fun v => core_arithmetic_eq_lem_19602 Prod.snd ((hx v).trans (hσ v).symm)
    · exact fun v => core_arithmetic_eq_lem_19602 Prod.fst ((hx v).trans (hσ v).symm)
  have coeff_ne_zero_of_val_lem := mul_ne_zero_iff.1 (hsplit z hσ ▸ hz)
  have h1 : poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) S n τ ≠ 0 := Function.ne_iff.2 ⟨_, coeff_ne_zero_of_val_lem.1⟩
  have h2 : poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ' ≠ 0 := Function.ne_iff.2 ⟨_, coeff_ne_zero_of_val_lem.2⟩
  have hres : CoreArithmeticNs1646 (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) (tensorKronecker S T) n σ)
      (tensorKronecker (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) S n τ) (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ')) :=
    core_arithmetic_prop_lem_974 (fun _ a => (fun i => (a i).1, fun i => (a i).2)) (fun v a => card_le_of_mvpoly_poly_lem_20 (fun a => a) a = σ v) hsplit
      fun _ => core_arithmetic_eq_zero_lem_242 _ _
  have core_arithmetic_eq_lem_15176 := (φ.mono hres hp).trans (φ.matrix_linear_exists_lem_362 h1 h2)
  have hw : IsSumEqPred24 (fun v a => ws v a.1 + wt v a.2) σ = IsSumEqPred24 ws τ + IsSumEqPred24 wt τ' := by
    rw [sum_eq_lem_1074 _ hσ, sum_eq_lem_1074 ws (core_arithmetic_eq_lem_23474 coeff_ne_zero_of_val_lem.1), sum_eq_lem_1074 wt (core_arithmetic_eq_lem_23474 coeff_ne_zero_of_val_lem.2)]
    simp only [sum_add_distrib]
  linarith [φ.core_arithmetic_le_lem_1916 (fun _ a => a) ws S n τ h1, φ.core_arithmetic_le_lem_1916 (fun _ a => a) wt T n τ' h2]

theorem sum_eq_lem_990 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ) (n : ℕ) :
    φ.IsAbsExistsPred88 (tensorPower n T) (fun v a => ∑ i, wt v (a i)) = n * φ.IsAbsExistsPred88 T wt := by
  refine le_antisymm (φ.core_arithmetic_le_lem_1420 (core_arithmetic_ne_zero_lem_650 h0 n) fun m σ hp => ?_) ?_
  · rw [← mul_assoc, ← Nat.cast_mul]
    refine φ.core_arithmetic_le_of_sum_lem_10 (PolynomialRingsNs1934.poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) _ ?_) hp
    exact (PolynomialRingsNs1934.core_arithmetic_eq_lem_114 _ _).tensorLiouvilleDef_10 (fun v => matrixMatrixDef_8 (X v) m n) (fun _ _ => True) (fun z _ => (core_arithmetic_eq_lem_11818 T z).symm)
      (by simp) fun z _ => (sum_congr rfl fun v _ => (sum_eq_lem_22 (wt v) (z v)).symm).le
  · rcases n.eq_zero_or_pos with rfl | hn
    · have := φ.core_arithmetic_eq_lem_9288 (core_arithmetic_ne_zero_lem_650 h0 0)
      rw [φ.core_arithmetic_ne_zero_lem_78] at this
      simpa [Pi.zero_def] using this.ge
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← le_div_iff₀' hn']
    refine φ.core_arithmetic_le_lem_1420 h0 fun m τ hp => ?_
    rw [← mul_div_assoc, le_div_iff₀' hn', mul_add, ← φ.pow n hp]
    refine φ.core_arithmetic_le_of_sum_lem_36 (fun _ a j i => a i j) (fun v a => ∀ i, card_le_of_mvpoly_poly_lem_20 (fun a => a) (a i) = τ v)
      (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (core_arithmetic_ne_zero_lem_650 hp n)
    · exact (prod_congr rfl fun i _ => core_arithmetic_eq_lem_2220 _ T fun v => hx v i).trans prod_comm
    · obtain ⟨i, hi⟩ := not_forall.1 (hx <| forall_comm.1 ·)
      exact prod_eq_zero (mem_univ i) (core_arithmetic_eq_zero_lem_242 _ T hi)
    · refine le_of_eq ?_
      calc (n : ℝ) * IsSumEqPred24 wt τ = ∑ _i : Fin n, IsSumEqPred24 wt τ := by simp
        _ = ∑ i, ∑ v, ∑ j, wt v (x v i j) := sum_congr rfl fun i _ => sum_eq_lem_1074 wt fun v => hx v i
        _ = _ := sum_comm.trans (sum_congr rfl fun v _ => sum_comm)

theorem core_arithmetic_le_lem_682 (ψ : CoreArithmeticNs1488 V) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ)
    (h : ∀ n τ, poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ ≠ 0 →
      φ.val (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ) ≤ ψ.val (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ)) :
    φ.IsAbsExistsPred88 T wt ≤ ψ.IsAbsExistsPred88 T wt :=
  φ.core_arithmetic_le_lem_1420 h0 fun n τ hp => by linarith [h n τ hp, ψ.core_arithmetic_le_lem_1916 (fun _ a => a) wt T n τ hp]

private theorem sum_le_lem_82 {M : Type} (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {n : ℕ} (u : Fin n → M)
    (hu : ∀ i, T (u i) ≠ 0) : φ.IsAbsExistsPred88 (sum_eq_lem_390 fun i => T (u i)) (fun v a => ∑ i, wt v (a i)) ≤
      ∑ i, φ.IsAbsExistsPred88 (T (u i)) wt := by
  induction n with
  | zero =>
    have h0 : (sum_eq_lem_390 fun i => T (u i)) ≠ 0 := core_arithmetic_ne_zero_lem_310 hu
    have h1 : (sum_eq_lem_390 fun i => T (u i)) = tensorPower 0 (0 : (∀ v, X v) → ℚ) := funext fun _ => by simp [sum_eq_lem_390, tensorPower]
    have h2 := φ.core_arithmetic_eq_lem_9288 h0
    rw [h1, φ.core_arithmetic_ne_zero_lem_78] at h2
    simpa [h1, Pi.zero_def] using h2.le
  | succ n ih =>
    have ht : ∀ i : Fin n, T (u i.succ) ≠ 0 := fun i => hu _
    rw [Fin.sum_univ_succ]
    refine le_trans ?_ ((φ.core_arithmetic_le_lem_1272 (hu 0) (core_arithmetic_ne_zero_lem_310 ht) wt _).trans (add_le_add_right (ih _ ht) _))
    exact φ.core_arithmetic_le_lem_3354 (fun _ a => (a 0, fun i => a i.succ)) (fun x => Fin.prod_univ_succ _) (core_arithmetic_ne_zero_lem_310 hu)
      fun v a => (Fin.sum_univ_succ _).le

private theorem sum_ne_zero_lem_60 {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (n : ℕ)
    (τ : ∀ v, X v → ℕ) : ∃ W : (Fin n → M) → (∀ v, Fin n → X v) → ℚ,
      poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) (∑ m, T m) n τ = ∑ u, W u ∧
      ∀ u, W u ≠ 0 → (∀ i, T (u i) ≠ 0) ∧ φ.val (W u) + IsSumEqPred24 wt τ ≤ ∑ i, φ.IsAbsExistsPred88 (T (u i)) wt := by
  classical
  refine ⟨fun u z => if ∀ v, card_le_of_mvpoly_poly_lem_20 (fun a => a) (z v) = τ v then sum_eq_lem_390 (fun i => T (u i)) z else 0,
    funext fun z => ?_, fun u hu => ?_⟩
  · rw [Finset.sum_apply]
    split_ifs with hz
    · simp only [core_arithmetic_eq_lem_2220 _ _ hz, tensorPower, sum_eq_lem_390, Finset.sum_apply, Fintype.prod_sum]
    · simp [core_arithmetic_eq_zero_lem_242 _ _ hz]
  · have hT (i : Fin n) : T (u i) ≠ 0 := fun h => hu <| funext fun z => by
      simp [sum_eq_lem_390, prod_eq_zero (f := fun i => T (u i) fun v => z v i) (mem_univ i) (congrFun h _)]
    refine ⟨hT, le_trans ?_ (φ.sum_le_lem_82 T wt u hT)⟩
    rw [← one_mul (φ.IsAbsExistsPred88 _ _), ← Nat.cast_one (R := ℝ)]
    exact φ.core_arithmetic_le_of_sum_lem_36 (fun _ a _ => a) (fun v a => card_le_of_mvpoly_poly_lem_20 (fun a => a) a = τ v)
      (fun x hx => by simp [tensorPower, hx]) (fun x hx => ite_eq_right hx)
      (fun x hx => by simp [sum_eq_lem_1074 wt hx]) hu

theorem log_card_sum_le_lem_42 {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {s : ℝ}
    (h : ∀ m, T m ≠ 0 → φ.IsAbsExistsPred88 (T m) wt ≤ s) (hs : ∑ m, T m ≠ 0) :
    φ.IsAbsExistsPred88 (∑ m, T m) wt ≤ s + φ.G * Real.log (Fintype.card M) := by
  classical
  refine φ.core_arithmetic_le_lem_1420 hs fun n τ hp => ?_
  obtain ⟨W, hW, hle⟩ := φ.sum_ne_zero_lem_60 T wt n τ
  rw [hW] at hp ⊢
  have := φ.sum_le W (s := n * s - IsSumEqPred24 wt τ) (fun u hu => ?_) hp
  · simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at this
    linarith
  · have h1 : ∑ i, φ.IsAbsExistsPred88 (T (u i)) wt ≤ ∑ _i : Fin n, s := sum_le_sum fun i _ => h _ ((hle u hu).1 i)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith [(hle u hu).2]

private theorem log_exp_le_of_sum_lem_2 {U K : Type} [Fintype U] [Fintype K] (W : U → (∀ v, X v) → ℚ) (cl : U → K)
    {s : U → ℝ} {w G : ℝ} (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∀ u u', cl u = cl u' → s u = s u')
    (h : ∀ u, W u ≠ 0 → φ.val (W u) + w ≤ s u) (hW : ∑ u, W u ≠ 0) :
    φ.val (∑ u, W u) + w ≤ G * Real.log (∑ u, Real.exp (s u / G)) + φ.G * Real.log (Fintype.card K) := by
  classical
  rw [← Fintype.sum_fiberwise cl W] at hW ⊢
  have := φ.sum_le (fun k => ∑ u : {u // cl u = k}, W u) (s := G * Real.log (∑ u, Real.exp (s u / G)) - w)
    (fun k hk => ?_) hW
  · linarith
  obtain ⟨u₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero hk
  have hcard : (1 : ℝ) ≤ Fintype.card {u // cl u = k} := by exact_mod_cast Fintype.card_pos_iff.2 ⟨u₀⟩
  have h1 := φ.sum_le (fun u : {u // cl u = k} => W u) (s := s u₀ - w)
    (fun u hu => by linarith [h u hu, hs u u₀ (u.2.trans u₀.2.symm)]) hk
  have h2 : (Fintype.card {u // cl u = k} : ℝ) * Real.exp (s u₀ / G) ≤ ∑ u, Real.exp (s u / G) := by
    rw [← Fintype.sum_fiberwise cl fun u => Real.exp (s u / G)]
    refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => by positivity) (mem_univ k))
    rw [sum_congr rfl fun u _ => by rw [hs u u₀ (u.2.trans u₀.2.symm)], sum_const, nsmul_eq_mul, card_univ]
  have h3 := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h2) h0.le
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, mul_add, mul_div_cancel₀ _ h0.ne'] at h3
  linarith [mul_le_mul_of_nonneg_right hG (Real.log_nonneg hcard)]

private theorem log_exp_sum_le_lem {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {G : ℝ}
    (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    φ.IsAbsExistsPred88 (∑ m, T m) wt ≤ G * Real.log (∑ m, Real.exp (φ.IsAbsExistsPred88 (T m) wt / G)) := by
  classical
  refine CoreArithmeticNs2646.core_arithmetic_le_lem_1420 (C := φ.G * Fintype.card M) (fun n τ hp => ?_) hs
  obtain ⟨W, hW, hle⟩ := φ.sum_ne_zero_lem_60 T wt n τ
  rw [hW] at hp ⊢
  have h1 := φ.log_exp_le_of_sum_lem_2 W (K := M → Fin (n + 1)) (fun u m => ⟨card_le_of_mvpoly_poly_lem_20 (fun a => a) u m, sum_lt_lem_154 ..⟩) hG h0
    (fun u u' h => ?_) (fun u hu => (hle u hu).2) hp
  · have h2 : ∑ u : Fin n → M, Real.exp ((∑ i, φ.IsAbsExistsPred88 (T (u i)) wt) / G) =
        (∑ m, Real.exp (φ.IsAbsExistsPred88 (T m) wt / G)) ^ n := by
      simp only [sum_div, Real.exp_sum, Fintype.sum_pow]
    simp only [h2, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_add,
      Nat.cast_one] at h1
    linarith
  · have hc : card_le_of_mvpoly_poly_lem_20 (fun a => a) u = card_le_of_mvpoly_poly_lem_20 (fun a => a) u' := funext fun m => congrArg Fin.val (congrFun h m)
    rw [sum_eq_lem_1362 (fun a => a) u fun m => φ.IsAbsExistsPred88 (T m) wt,
      sum_eq_lem_1362 (fun a => a) u' fun m => φ.IsAbsExistsPred88 (T m) wt, hc]

theorem exp_sum_ne_zero_lem_4 {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {G : ℝ} (hG : φ.G ≤ G)
    (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    Real.exp (φ.IsAbsExistsPred88 (∑ m, T m) wt / G) ≤
      open Classical in ∑ m with T m ≠ 0, Real.exp (φ.IsAbsExistsPred88 (T m) wt / G) := by
  classical
  have hmem (m : M) : m ∈ univ.filter (T · ≠ 0) ↔ T m ≠ 0 := by simp
  have hT : ∑ m, T m = ∑ m : {m // T m ≠ 0}, T m := by rw [← sum_subtype _ hmem, sum_filter_ne_zero]
  have h1 := φ.log_exp_sum_le_lem (fun m : {m // T m ≠ 0} => T m) wt hG h0 (hT ▸ hs)
  obtain ⟨m₀, -, hm₀⟩ := exists_ne_zero_of_sum_ne_zero hs
  rw [← hT, ← sum_subtype _ hmem fun m => Real.exp (φ.IsAbsExistsPred88 (T m) wt / G), ← div_le_iff₀' h0] at h1
  exact (Real.le_log_iff_exp_le (sum_pos (fun _ _ => Real.exp_pos _) ⟨m₀, (hmem m₀).2 hm₀⟩)).1 h1

theorem matrix_linear_exists_lem_8 (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (n : ℕ) :
    ∃ τ, poly_tot_deg_mem_of_mvpoly_lem c T n τ ≠ 0 ∧ n * (φ.IsAbsExistsPred88 T fun v a => β v (c v a)) ≤ φ.val (poly_tot_deg_mem_of_mvpoly_lem c T n τ) + IsSumEqPred24 β τ +
      φ.G * ((∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1)) := by
  classical
  have hs : ∑ τ : ∀ v, Λ v → Fin (n + 1), poly_tot_deg_mem_of_mvpoly_lem c T n (fun v l => τ v l) ≠ 0 := core_arithmetic_eq_of_sum_lem_36 c T n ▸ core_arithmetic_ne_zero_lem_650 h0 n
  obtain ⟨τ₀, -, h_step_hyp_15398⟩ := exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨τ, hτ, hmax⟩ := exists_max_image
    (univ.filter fun τ : ∀ v, Λ v → Fin (n + 1) => poly_tot_deg_mem_of_mvpoly_lem c T n (fun v l => τ v l) ≠ 0)
    (fun τ => φ.val (poly_tot_deg_mem_of_mvpoly_lem c T n fun v l => τ v l) + IsSumEqPred24 β fun v l => τ v l) ⟨τ₀, by simpa using h_step_hyp_15398⟩
  refine ⟨_, (mem_filter.1 hτ).2, ?_⟩
  rw [← φ.sum_eq_lem_990 h0, ← log_card_sum_eq_lem_6, ← core_arithmetic_eq_of_sum_lem_36 c T n]
  refine φ.log_card_sum_le_lem_42 _ _ (fun σ hσ => le_trans ?_ (hmax σ (by simpa using hσ))) hs
  rw [← φ.core_arithmetic_eq_lem_9288 hσ]
  exact φ.core_arithmetic_le_of_sum_lem_52 hσ fun z hz => by simp [sum_eq_lem_1074 β (core_arithmetic_eq_lem_23474 hz)]

end CoreArithmeticNs1488
end PlacedTensorLiouville.LiouvilleMeasureExtraction
