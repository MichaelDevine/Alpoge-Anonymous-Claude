module

public import Proofs.Polynomial.PolyFilterExp2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {V A : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [Fintype A]
  [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

namespace AuxNs4565

theorem le_of_log_lem_17 {a b C : ℝ}
    (h : ∀ n : ℕ, n * a ≤ n * b + C * Real.log (n + 1)) : a ≤ b := by
  by_contra hab
  have ht := ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul C
  obtain ⟨n, hn, aux_sym_1930⟩ := ((ht.eventually (gt_mem_nhds (by linarith : C * 0 < a - b))).and
    (eventually_gt_atTop 0)).exists
  simp only [Function.comp, pow_one, one_mul, add_neg_cancel_right] at hn
  rw [← mul_div_assoc, div_lt_iff₀ (by exact_mod_cast aux_sym_1930)] at hn
  nlinarith [h n]

theorem sum_eq_lem_217 {ι : Type} [Fintype ι] [DecidableEq A] (w : A → ℝ) (a : ι → A) :
    ∑ i, w (a i) = ∑ l, w l * (#{i | a i = l} : ℕ) := by
  rw [← sum_fiberwise univ a fun i => w (a i)]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_congr rfl (g := fun _ => w l) (by simp +contextual), sum_const, nsmul_eq_mul, mul_comm]

def AuxNs1568 {n : ℕ} (a : Fin n → A) (τ : A → ℕ) : Prop :=
  open Classical in ∀ l, #{i | a i = l} = τ l

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem aux_sym_760 (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, X v → ℕ)
    (z : ∀ v, Fin n → X v) :
    aux_decl_365 (fun _ a => a) T n τ z =
      open Classical in if ∀ v, AuxNs1568 (z v) (τ v) then aux_sym_9569 n T z else 0 := by
  unfold aux_decl_365 AuxNs1568; congr

theorem AuxNs1568.sum_lem_2 {n : ℕ} {a : Fin n → A} {τ : A → ℕ} (h : AuxNs1568 a τ)
    (w : A → ℝ) : ∑ i, w (a i) = ∑ l, w l * τ l := by
  classical
  exact (sum_eq_lem_217 w a).trans (sum_congr rfl fun l _ => by rw [← h l])

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem aux_ne_zero_lem_631 {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, X v → ℕ}
    {z : ∀ v, Fin n → X v} (h : aux_decl_365 (fun _ a => a) T n τ z ≠ 0) :
    (∀ v, AuxNs1568 (z v) (τ v)) ∧ ∀ i, T (fun v => z v i) ≠ 0 := by
  classical
  rw [aux_sym_760] at h
  split_ifs at h with hc
  · exact ⟨hc, fun i => prod_ne_zero_iff.1 h i (mem_univ i)⟩
  · exact (h rfl).elim

omit [DecidableEq V] in
theorem sum_eq_lem_393 {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, X v → ℕ}
    {z : ∀ v, Fin n → X v} (h : aux_decl_365 (fun _ a => a) T n τ z ≠ 0) (wt : ∀ v, X v → ℝ) :
    ∑ v, ∑ i, wt v (z v i) = sumDef_80 wt τ :=
  sum_congr rfl fun v _ => ((aux_ne_zero_lem_631 h).1 v).sum_lem_2 (wt v)

def aux_sym_23 (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (n : ℕ) (c : V → ℝ)
    (z : ∀ v, Fin n → X v) : ℚ :=
  open Classical in
  if ∀ v, ∑ i, wt v (z v i) = c v then aux_sym_9569 n T z else 0

open Classical in
private theorem aux_eq_lem_16195 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {p : ∀ v, X v → Prop}
    {g : ∀ v, X v → Y v} (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => g v (x v))
    (h0 : ∀ x, S x ≠ 0 → ∀ v, p v (x v)) (x : ∀ v, X v) :
    S x = aux_decl_727 (fun v a b => if b = g v a then if p v a then 1 else 0 else 0) T x := by
  rw [prod_eq_lem_119, Fintype.prod_boole]
  split_ifs with hp
  · rw [one_mul, h1 x hp]
  · rw [zero_mul]; exact by_contra fun hS => hp (h0 x hS)

theorem aux_lem_9178 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (p : ∀ v, X v → Prop)
    (g : ∀ v, X v → Y v) (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => g v (x v))
    (h0 : ∀ x, S x ≠ 0 → ∀ v, p v (x v)) : AuxNs451 S T :=
  ⟨_, aux_eq_lem_16195 h1 h0⟩

end AuxNs4565
open AuxNs4565

namespace AuxNs2581
variable (φ : AuxNs2581 V)

theorem aux_le_lem_8511 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ)
    {b : ℝ} (h : ∀ n τ, aux_decl_365 (fun _ a => a) T n τ ≠ 0 →
      φ.val (aux_decl_365 (fun _ a => a) T n τ) + sumDef_80 wt τ ≤ n * b) :
    φ.auxDef_2674 T wt ≤ b := by
  refine le_of_log_lem_17 (C := φ.G * ∑ v, (Fintype.card (X v) : ℝ)) fun n => ?_
  obtain ⟨τ, hτ, hle⟩ := φ.aux_lem_187 (fun _ a => a) wt h0 n
  linarith [h n τ hτ, mul_assoc φ.G (∑ v, (Fintype.card (X v) : ℝ)) (Real.log (n + 1))]

theorem aux_le_lem_2546 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0)
    (p : ∀ v, X v → Prop) (g : ∀ v, X v → Y v)
    (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => g v (x v))
    (h0 : ∀ x, S x ≠ 0 → ∀ v, p v (x v)) (wt : ∀ v, Y v → ℝ) :
    φ.auxDef_2674 S (fun v a => wt v (g v a)) ≤ φ.auxDef_2674 T wt := by
  classical
  refine φ.le_of_sum_lem_2 (fun v a b => if b = g v a then if p v a then 1 else 0 else 0)
    (fun x => ?_) hS
    fun x z _ hA => le_of_eq (sum_congr rfl fun v _ => ?_)
  · push_cast; convert aux_eq_lem_16195 h1 h0 x
  · have := hA v
    split_ifs at this with hb <;> first | rw [hb] | exact (this rfl).elim

theorem le_of_sum_lem_16 {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (wt : ∀ v, X v → ℝ) {n : ℕ}
    {R : (∀ v, Z v) → ℚ} (hR : R ≠ 0) (p : ∀ v, Z v → Prop)
    (g : ∀ v, Z v → Fin n → X v)
    (h1 : ∀ z, (∀ v, p v (z v)) → R z = aux_sym_9569 n T fun v => g v (z v))
    (h0 : ∀ z, R z ≠ 0 → ∀ v, p v (z v)) {w : ℝ}
    (hw : ∀ z, R z ≠ 0 → w ≤ ∑ v, ∑ i, wt v (g v (z v) i)) :
    φ.val R + w ≤ n * φ.auxDef_2674 T wt := by
  have h2 := φ.aux_le_lem_2546 hR p g h1 h0 fun v a => ∑ i, wt v (a i)
  have h3 := φ.le_of_sum_lem_33 hR (wt := 0) (aux_sym_9956 := fun v a => ∑ i, wt v (g v a i)) (c := -w)
    fun z hz => by simpa using hw z hz
  rw [φ.sum_eq_lem_345 hT, ← φ.aux_eq_lem_5975 hR] at *
  linarith

theorem sum_le_lem_429 {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (wt : ∀ v, X v → ℝ) {n : ℕ}
    {c : V → ℝ} (h : aux_sym_23 T wt n c ≠ 0) : φ.val (aux_sym_23 T wt n c) + ∑ v, c v ≤ n * φ.auxDef_2674 T wt := by
  classical
  refine φ.le_of_sum_lem_16 hT wt h (fun v a => ∑ i, wt v (a i) = c v) (fun _ a => a)
    (fun z hz => by simp [aux_sym_23, hz]) (fun z hz => by_contra fun hc => hz (by simp [aux_sym_23, hc]))
    fun z hz => ?_
  unfold aux_sym_23 at hz
  split_ifs at hz with hc
  · simp [hc]
  · exact (hz rfl).elim

end AuxNs2581
end aux_sym_4249.AuxNs65
