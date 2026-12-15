module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphEqPart2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs36
open Flat (PolynomialRingsNs1990)
variable {Ω P P' : Type} [Fintype Ω] [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']
  {Z W : P → Type} {Z' : P' → Type}

open Classical in
def tensorLiouvilleDef_128 (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (z : ∀ p, Z p) : ℚ :=
  ∑ x, if ∀ p, z p = f p x then w x else 0

theorem core_arithmetic_eq_lem_6280 {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b :=
  if_congr h rfl rfl

open Classical in
theorem core_arithmetic_prop_of_sum_lem_32 [∀ p, Fintype (Z p)] (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (R : ∀ p, W p → Ω → Prop)
    (hR : ∀ p z x x', f p x = f p x' → R p z x → R p z x') {S : (∀ p, W p) → ℚ}
    (hS : ∀ z, S z = ∑ x, if ∀ p, R p (z p) x then w x else 0) : TensorRestricts S (tensorLiouvilleDef_128 w f) := by
  classical
  refine ⟨fun p z b => if ∃ x, f p x = b ∧ R p z x then 1 else 0, fun z => ?_⟩
  simp only [hS, tensorLiouvilleDef_120, tensorLiouvilleDef_128, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (fun p => f p x) (fun b _ hb => if_neg fun e => hb (funext e)) (by simp)]
  simp only [Fintype.prod_boole, ite_mul, one_mul, zero_mul, eq_self_iff_true, implies_true,
    ↓reduceIte]
  exact core_arithmetic_eq_lem_6280 (forall_congr' fun p =>
    ⟨fun hp => ⟨x, rfl, hp⟩, fun ⟨x', e, hp⟩ => hR p _ x' x e hp⟩)

omit [DecidableEq P] in
theorem core_arithmetic_exists_lem_832 {w : Ω → ℚ} {f : ∀ p, Ω → Z p} {z : ∀ p, Z p} (h : tensorLiouvilleDef_128 w f z ≠ 0) :
    ∃ x, ∀ p, z p = f p x := by
  unfold tensorLiouvilleDef_128 at h
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨x, by_contra fun hc => hx (if_neg hc)⟩

omit [DecidableEq P] in
theorem core_arithmetic_ne_zero_lem_68 {w : Ω → ℚ} {f : ∀ p, Ω → Z p} (hw : w ≠ 0)
    (hf : ∀ x x', (∀ p, f p x = f p x') → x = x') :
    tensorLiouvilleDef_128 w f ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  intro H
  have h := congrFun H fun p => f p x
  rw [tensorLiouvilleDef_128, sum_eq_single x (fun b _ hb => if_neg fun e => hb (hf x b e).symm) (by simp)] at h
  exact hx (by simpa using h)

theorem core_arithmetic_le_lem_2676 {Q : Type} (F : LogPlacedTensorCost Q) [Nonempty P] [∀ p, Fintype (Z p)] [∀ p, Fintype (Z' p)]
    (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (f' : ∀ p, Ω → Z' p) (y : P → Q) (y' : P' → Q)
    (h : ∀ p', (∀ x x', f' p' x = f' p' x') ∨
      ∃ p, y p = y' p' ∧ ∀ x x', f p x = f p x' → f' p' x = f' p' x') :
    F.val (core_arithmetic_eq_lem_4396 (tensorLiouvilleDef_128 w f') y') ≤ F.val (core_arithmetic_eq_lem_4396 (tensorLiouvilleDef_128 w f) y) := by
  classical
  have hπ : ∀ p', ∃ p, (∀ x x', f' p' x = f' p' x') ∨
      (y p = y' p' ∧ ∀ x x', f p x = f p x' → f' p' x = f' p' x') := fun p' =>
    (h p').elim (fun hc => ⟨Classical.arbitrary P, Or.inl hc⟩)
      fun ⟨p, hp⟩ => ⟨p, Or.inr hp⟩
  choose π hπ using hπ
  have h1 : F.val (core_arithmetic_eq_lem_4396 (tensorLiouvilleDef_128 w f') (y ∘ π)) ≤ F.val (core_arithmetic_eq_lem_4396 (tensorLiouvilleDef_128 w f) y) := by
    rw [← F.push' π]
    refine F.tensor_liouville_le_lem_2 (core_arithmetic_prop_of_sum_lem_32 w f (fun p (z : ∀ p', Z' p') x => ∀ p', π p' = p → z p' = f' p' x)
      ?_ fun z => ?_) y
    · rintro p z x x' hx hz p' rfl
      exact (hz p' rfl).trans ((hπ p').elim (fun hc => hc x x') fun hk => hk.2 x x' hx)
    · simp only [PlacedTensorLiouville.push, tensorLiouvilleDef_128]
      exact sum_congr rfl fun x _ => core_arithmetic_eq_lem_6280
        ⟨fun H _ p' hp => hp ▸ H p', fun H p' => H _ p' rfl⟩
  have h2 := F.log_card_sum_le_lem_14 (tensorLiouvilleDef_128 w f') (y ∘ π) y' (fun p' => univ.image (f' p')) fun z hz p' =>
    (core_arithmetic_exists_lem_832 hz).elim fun x hx => mem_image.2 ⟨x, mem_univ _, (hx p').symm⟩
  refine h2.trans ((add_le_add h1 (sum_nonpos fun p' _ => ?_)).trans_eq (add_zero _))
  rcases hπ p' with hc | ⟨hy, -⟩
  · obtain h0 | h0 :=
      Nat.le_one_iff_eq_zero_or_eq_one.1
        ((card_le_one (s := univ.image (f' p'))).2 (by simpa using hc))
    all_goals simp [h0]
  · simp [hy, F.tensor_liouville_eq_zero_lem_36]

scoped instance h_step_hyp_12600 (s : Setoid Ω) : Fintype (Quotient s) := Fintype.ofFinite _

def core_arithmetic_prop_lem_58 (s : Setoid Ω) : ℝ := Real.log (Nat.card (Quotient s))

def coreArithmeticDef_842 (G : Flat) (w : Ω → ℚ) (y : P → EuclideanPlaneR2) (κ : P → Setoid Ω) : ℝ :=
  G.val (core_arithmetic_eq_lem_4396 (tensorLiouvilleDef_128 w fun p => Quotient.mk (κ p)) y)

def combinatorics_graph_le_lem_2692 (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) : Setoid Ω :=
  if p ∈ N then κ p ⊓ σ else κ p

def convex_measure_eq_lem_7024 (y : P → EuclideanPlaneR2) (S : Finset P) : ℝ := integralDef_36 (y '' S)

theorem card_le_lem_1082 {s s' : Setoid Ω} (h : s ≤ s') : core_arithmetic_prop_lem_58 s' ≤ core_arithmetic_prop_lem_58 s := by
  have hc : Nat.card (Quotient s') ≤ Nat.card (Quotient s) :=
    Nat.card_le_card_of_surjective
      (Quotient.lift (Quotient.mk s') fun _ _ e => Quotient.sound (h e))
        fun q => Quotient.inductionOn q fun a => ⟨Quotient.mk s a, rfl⟩
  unfold core_arithmetic_prop_lem_58
  rcases (Nat.card (Quotient s')).eq_zero_or_pos with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hc)

omit [Fintype Ω] [Fintype P] in
theorem core_arithmetic_eq_lem_13632 (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∈ N) :
    combinatorics_graph_le_lem_2692 κ N σ p = κ p ⊓ σ :=
  if_pos h

omit [Fintype Ω] [Fintype P] in
theorem core_arithmetic_eq_lem_1892 (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∉ N) :
    combinatorics_graph_le_lem_2692 κ N σ p = κ p :=
  if_neg h

omit [Fintype Ω] [Fintype P] in
theorem core_arithmetic_le_lem_6464 (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) :
    combinatorics_graph_le_lem_2692 κ N σ p ≤ κ p := by
  unfold combinatorics_graph_le_lem_2692
  split_ifs <;> simp

omit [Fintype Ω] [Fintype P] in
theorem core_arithmetic_le_lem_4046 {κ : P → Setoid Ω} {N : Finset P} {σ s : Setoid Ω} {p : P} (h : s ≤ κ p)
    (h' : p ∈ N → s ≤ σ) :
    s ≤ combinatorics_graph_le_lem_2692 κ N σ p := by
  unfold combinatorics_graph_le_lem_2692
  split_ifs with hp
  exacts [le_inf h (h' hp), h]

omit [Fintype Ω] [Fintype P] in
theorem core_arithmetic_eq_lem_7972 (κ : P → Setoid Ω) (σ : Setoid Ω) : combinatorics_graph_le_lem_2692 κ ∅ σ = κ :=
  funext fun p => core_arithmetic_eq_lem_1892 κ σ (notMem_empty p)

omit [Fintype Ω] [Fintype P] in
theorem core_arithmetic_eq_lem_18508 (κ : P → Setoid Ω) (N : Finset P) (q : P) (σ : Setoid Ω) :
    combinatorics_graph_le_lem_2692 κ (insert q N) σ = combinatorics_graph_le_lem_2692 (combinatorics_graph_le_lem_2692 κ N σ) {q} σ := by
  funext p
  unfold combinatorics_graph_le_lem_2692
  split_ifs <;> simp_all [inf_assoc]

omit [Fintype P] [DecidableEq P] in
theorem core_arithmetic_le_lem_4262 (y : P → EuclideanPlaneR2) (S : Finset P) : (PolynomialRingsNs1990 fun v : S => y v) = convex_measure_eq_lem_7024 y S := by
  rw [convex_measure_eq_lem_5086, convex_measure_eq_lem_7024, Set.image_eq_range]
  rfl

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem core_arithmetic_le_lem_3580 {y : P → EuclideanPlaneR2} {S : Finset P} {y' : P' → EuclideanPlaneR2}
    (h : ∀ p ∈ S, y p ∈ convexHull ℝ (Set.range y')) :
    convex_measure_eq_lem_7024 y S ≤ PolynomialRingsNs1990 y' := by
  rw [← core_arithmetic_le_lem_4262]
  exact convex_measure_le_lem_1976 _ _ fun v => h v v.2

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem core_arithmetic_le_lem_3902 {y : P → EuclideanPlaneR2} {S : Finset P} {y' : P' → EuclideanPlaneR2} (h : ∀ i, ∃ p ∈ S, y p = y' i) :
    PolynomialRingsNs1990 y' ≤ convex_measure_eq_lem_7024 y S := by
  rw [← core_arithmetic_le_lem_4262]
  refine convex_measure_le_lem_1976 _ _ fun i => subset_convexHull ℝ _ ?_
  obtain ⟨p, hp, e⟩ := h i
  exact ⟨⟨p, hp⟩, e⟩

variable (G : Flat) (w : Ω → ℚ)

theorem core_arithmetic_le_lem_5644 [Nonempty P] {y : P → EuclideanPlaneR2} {y' : P' → EuclideanPlaneR2} {κ : P → Setoid Ω}
    {κ' : P' → Setoid Ω}
    (h : ∀ p', κ' p' = ⊤ ∨ ∃ p, y p = y' p' ∧ κ p ≤ κ' p') : coreArithmeticDef_842 G w y' κ' ≤ coreArithmeticDef_842 G w y κ := by
  refine core_arithmetic_le_lem_2676 G.toLogPlacedTensorCost w _ _ y y' fun p' => (h p').imp (fun hp x x' => ?_) fun ⟨p, hy, hk⟩ =>
      ⟨p, hy, fun x x' e => Quotient.sound (hk (Quotient.exact e))⟩
  beta_reduce
  rw [hp]
  exact Quotient.sound trivial

theorem core_arithmetic_le_lem_5846 [Nonempty P] (y : P → EuclideanPlaneR2) {κ κ' : P → Setoid Ω} (h : ∀ p, κ p ≤ κ' p) :
    coreArithmeticDef_842 G w y κ' ≤ coreArithmeticDef_842 G w y κ :=
  core_arithmetic_le_lem_5644 G w fun p => Or.inr ⟨p, rfl, h p⟩

theorem core_arithmetic_eq_lem_20970 [Nonempty P] [∀ p, Fintype (Z p)] (f : ∀ p, Ω → Z p) (y : P → EuclideanPlaneR2) :
    G.val (core_arithmetic_eq_lem_4396 (tensorLiouvilleDef_128 w f) y) = coreArithmeticDef_842 G w y fun p => Setoid.ker (f p) :=
  le_antisymm
    (core_arithmetic_le_lem_2676 G.toLogPlacedTensorCost w _ f y y fun p => Or.inr ⟨p, rfl, fun _ _ e => Quotient.exact e⟩)
    (core_arithmetic_le_lem_2676 G.toLogPlacedTensorCost w f _ y y fun p => Or.inr ⟨p, rfl, fun _ _ e => Quotient.sound e⟩)

theorem core_arithmetic_le_lem_2520 (y : P → EuclideanPlaneR2) {κ : P → Setoid Ω} (u : P) (h : ∀ p ≠ u, κ p = ⊤) :
    coreArithmeticDef_842 G w y κ ≤ 0 := by
  refine (core_arithmetic_le_lem_5644 G w (y := fun _ : Unit => y u) (κ := fun _ => κ u) fun p => ?_).trans_eq
    (G.matrix_linear_prop_lem_2592 _ _ fun _ _ => rfl)
  rcases eq_or_ne p u with rfl | hp
  exacts [Or.inr ⟨(), rfl, le_rfl⟩, Or.inl (h p hp)]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs36
