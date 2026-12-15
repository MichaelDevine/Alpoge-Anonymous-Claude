module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphEq

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs36
open Flat (PolynomialRingsNs1990)
variable {Ω P P' : Type} [Fintype Ω] [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']
  {Z W : P → Type} {Z' : P' → Type}

open Classical in
def tensorLiouvilleDef_128 (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (z : ∀ p, Z p) : ℚ := ∑ x, if ∀ p, z p = f p x then w x else 0

theorem core_arithmetic_eq_lem_6280 {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b := if_congr h rfl rfl

open Classical in
theorem core_arithmetic_prop_of_sum_lem_32 [∀ p, Fintype (Z p)] (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (R : ∀ p, W p → Ω → Prop)
    (hR : ∀ p z x x', f p x = f p x' → R p z x → R p z x') {S : (∀ p, W p) → ℚ}
    (hS : ∀ z, S z = ∑ x, if ∀ p, R p (z p) x then w x else 0) : TensorRestricts S (tensorLiouvilleDef_128 w f) := by
  refine ⟨fun p z b => if ∃ x, f p x = b ∧ R p z x then 1 else 0, fun z => ?_⟩
  simp only [hS, tensorLiouvilleDef_120, tensorLiouvilleDef_128, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single fun p => f p x]
  · have key : ∀ p, (∃ x', f p x' = f p x ∧ R p (z p) x') ↔ R p (z p) x :=
      fun p => ⟨fun ⟨x', h, h'⟩ => hR p _ x' x h h', fun h => ⟨x, rfl, h⟩⟩
    simp [key, Fintype.prod_boole]
  · intro b _ hb
    rw [ite_eq_right fun h => hb (funext h), mul_zero]
  · simp

omit [DecidableEq P] in
theorem core_arithmetic_exists_lem_832 {w : Ω → ℚ} {f : ∀ p, Ω → Z p} {z : ∀ p, Z p} (h : tensorLiouvilleDef_128 w f z ≠ 0) :
    ∃ x, ∀ p, z p = f p x := by
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨x, by_contra fun h' => hx (ite_eq_right h')⟩

omit [DecidableEq P] in
theorem core_arithmetic_ne_zero_lem_68 {w : Ω → ℚ} {f : ∀ p, Ω → Z p} (hw : w ≠ 0) (hf : ∀ x x', (∀ p, f p x = f p x') → x = x') :
    tensorLiouvilleDef_128 w f ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  refine Function.ne_iff.2 ⟨fun p => f p x, ?_⟩
  rw [tensorLiouvilleDef_128, sum_eq_single x]
  · simpa using hx
  · exact fun x' _ h => ite_eq_right fun h' => h (hf x x' h').symm
  · simp

theorem core_arithmetic_le_lem_2676 {Q : Type} (F : LogPlacedTensorCost Q) [Nonempty P] [∀ p, Fintype (Z p)] [∀ p, Fintype (Z' p)] (w : Ω → ℚ)
    (f : ∀ p, Ω → Z p) (f' : ∀ p, Ω → Z' p) (y : P → Q) (y' : P' → Q)
    (h : ∀ p', (∀ x x', f' p' x = f' p' x') ∨ ∃ p, y p = y' p' ∧ ∀ x x', f p x = f p x' → f' p' x = f' p' x') :
    F.val (core_arithmetic_eq_lem_4396 (tensorLiouvilleDef_128 w f') y') ≤ F.val (core_arithmetic_eq_lem_4396 (tensorLiouvilleDef_128 w f) y) := by
  classical
  have h' : ∀ p', ∃ p, (∀ x x', f p x = f p x' → f' p' x = f' p' x') ∧
      ((∀ x x', f' p' x = f' p' x') ∨ y p = y' p') := fun p' => by
    rcases h p' with hc | ⟨p, hp, hr⟩
    exacts [⟨Classical.arbitrary P, fun x x' _ => hc x x', .inl hc⟩, ⟨p, hr, .inr hp⟩]
  choose π h_mem_hyp_2456 h_step_hyp_14294 using h'
  have merge : F.val (core_arithmetic_eq_lem_4396 (tensorLiouvilleDef_128 w f') (y ∘ π)) ≤ F.val (core_arithmetic_eq_lem_4396 (tensorLiouvilleDef_128 w f) y) := by
    rw [← F.push']
    refine F.tensor_liouville_le_lem_2 (core_arithmetic_prop_of_sum_lem_32 w f (fun p (z : ∀ p', Z' p') x => ∀ p', π p' = p → z p' = f' p' x) ?_ fun z => ?_) y
    · rintro p z x x' hx hz p' rfl
      exact (hz p' rfl).trans (h_mem_hyp_2456 p' x x' hx)
    · refine sum_congr rfl fun x _ => core_arithmetic_eq_lem_6280 ⟨?_, fun hz p' => hz _ p' rfl⟩
      rintro hz p p' rfl
      exact hz p'
  have move := F.log_card_sum_le_lem_14 (tensorLiouvilleDef_128 w f') (y ∘ π) y' (fun p' => univ.image (f' p')) fun z hz p' => by
    obtain ⟨x, hx⟩ := core_arithmetic_exists_lem_832 hz
    exact mem_image.2 ⟨x, mem_univ _, (hx p').symm⟩
  rw [sum_eq_zero, add_zero] at move
  · exact move.trans merge
  intro p' _
  rcases h_step_hyp_14294 p' with hc | hp
  · have hcard : #(univ.image (f' p')) ≤ 1 := card_le_one.2 (by simpa using hc)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h0 | h0 <;> simp [h0]
  · rw [Function.comp, hp, F.tensor_liouville_eq_zero_lem_36, mul_zero]

scoped instance h_step_hyp_12600 (s : Setoid Ω) : Fintype (Quotient s) := Fintype.ofFinite _

def core_arithmetic_prop_lem_58 (s : Setoid Ω) : ℝ := Real.log (Nat.card (Quotient s))

def coreArithmeticDef_842 (G : Flat) (w : Ω → ℚ) (y : P → EuclideanPlaneR2) (κ : P → Setoid Ω) : ℝ :=
  G.val (core_arithmetic_eq_lem_4396 (tensorLiouvilleDef_128 w fun p => Quotient.mk (κ p)) y)

def combinatorics_graph_le_lem_2692 (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) : Setoid Ω := if p ∈ N then κ p ⊓ σ else κ p

def convex_measure_eq_lem_7024 (y : P → EuclideanPlaneR2) (S : Finset P) : ℝ := integralDef_36 (y '' S)

omit [Fintype Ω] in
theorem log_le_lem_1336 (s : Setoid Ω) : 0 ≤ core_arithmetic_prop_lem_58 s := Real.log_natCast_nonneg _

theorem card_le_lem_1082 {s s' : Setoid Ω} (h : s ≤ s') : core_arithmetic_prop_lem_58 s' ≤ core_arithmetic_prop_lem_58 s := by
  have hle : Nat.card (Quotient s') ≤ Nat.card (Quotient s) :=
    Nat.card_le_card_of_surjective (Quotient.map id h) fun a => Quotient.inductionOn a fun x => ⟨⟦x⟧, rfl⟩
  rcases Nat.eq_zero_or_pos (Nat.card (Quotient s')) with h0 | h0
  · rw [core_arithmetic_prop_lem_58, h0, Nat.cast_zero, Real.log_zero]
    exact log_le_lem_1336 s
  · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hle)

omit [Fintype Ω] [Fintype P] in
theorem core_arithmetic_eq_lem_13632 (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∈ N) :
    combinatorics_graph_le_lem_2692 κ N σ p = κ p ⊓ σ := ite_eq_left h

omit [Fintype Ω] [Fintype P] in
theorem core_arithmetic_eq_lem_1892 (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∉ N) :
    combinatorics_graph_le_lem_2692 κ N σ p = κ p := ite_eq_right h

omit [Fintype Ω] [Fintype P] in
theorem core_arithmetic_le_lem_6464 (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) : combinatorics_graph_le_lem_2692 κ N σ p ≤ κ p := by
  unfold combinatorics_graph_le_lem_2692
  split_ifs
  exacts [inf_le_left, le_rfl]

omit [Fintype Ω] [Fintype P] in
theorem core_arithmetic_le_lem_4046 {κ : P → Setoid Ω} {N : Finset P} {σ s : Setoid Ω} {p : P} (h : s ≤ κ p) (h' : p ∈ N → s ≤ σ) :
    s ≤ combinatorics_graph_le_lem_2692 κ N σ p := by
  unfold combinatorics_graph_le_lem_2692
  split_ifs with hp
  exacts [le_inf h (h' hp), h]

omit [Fintype Ω] [Fintype P] in
theorem core_arithmetic_eq_lem_7972 (κ : P → Setoid Ω) (σ : Setoid Ω) : combinatorics_graph_le_lem_2692 κ ∅ σ = κ := by
  funext p
  simp [combinatorics_graph_le_lem_2692]

omit [Fintype Ω] [Fintype P] in
theorem core_arithmetic_eq_lem_18508 (κ : P → Setoid Ω) (N : Finset P) (q : P) (σ : Setoid Ω) :
    combinatorics_graph_le_lem_2692 κ (insert q N) σ = combinatorics_graph_le_lem_2692 (combinatorics_graph_le_lem_2692 κ N σ) {q} σ := by
  funext p
  by_cases hq : p = q <;> by_cases hN : p ∈ N <;> simp_all [combinatorics_graph_le_lem_2692]

omit [Fintype P] [DecidableEq P] in
theorem core_arithmetic_le_lem_4262 (y : P → EuclideanPlaneR2) (S : Finset P) : (PolynomialRingsNs1990 fun v : S => y v) = convex_measure_eq_lem_7024 y S := by
  rw [convex_measure_eq_lem_5086, convex_measure_eq_lem_7024, Set.image_eq_range]
  rfl

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem core_arithmetic_le_lem_3580 {y : P → EuclideanPlaneR2} {S : Finset P} {y' : P' → EuclideanPlaneR2} (h : ∀ p ∈ S, y p ∈ convexHull ℝ (Set.range y')) :
    convex_measure_eq_lem_7024 y S ≤ PolynomialRingsNs1990 y' :=
  core_arithmetic_le_lem_4262 y S ▸ convex_measure_le_lem_1976 _ _ fun p => h p p.2

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem core_arithmetic_le_lem_3902 {y : P → EuclideanPlaneR2} {S : Finset P} {y' : P' → EuclideanPlaneR2} (h : ∀ i, ∃ p ∈ S, y p = y' i) : PolynomialRingsNs1990 y' ≤ convex_measure_eq_lem_7024 y S :=
  core_arithmetic_le_lem_4262 y S ▸ convex_measure_le_lem_1976 _ _ fun i =>
    let ⟨p, hp, e⟩ := h i
    subset_convexHull ℝ _ ⟨⟨p, hp⟩, e⟩

variable (G : Flat) (w : Ω → ℚ)

theorem core_arithmetic_le_lem_5644 [Nonempty P] {y : P → EuclideanPlaneR2} {y' : P' → EuclideanPlaneR2} {κ : P → Setoid Ω} {κ' : P' → Setoid Ω}
    (h : ∀ p', κ' p' = ⊤ ∨ ∃ p, y p = y' p' ∧ κ p ≤ κ' p') : coreArithmeticDef_842 G w y' κ' ≤ coreArithmeticDef_842 G w y κ := by
  refine core_arithmetic_le_lem_2676 G.toLogPlacedTensorCost w _ _ y y' fun p' => (h p').imp (fun h0 x x' => Quotient.sound ?_) ?_
  · rw [h0]; trivial
  · rintro ⟨p, hp, hle⟩
    exact ⟨p, hp, fun x x' hx => Quotient.sound (hle (Quotient.exact hx))⟩

theorem core_arithmetic_le_lem_5846 [Nonempty P] (y : P → EuclideanPlaneR2) {κ κ' : P → Setoid Ω} (h : ∀ p, κ p ≤ κ' p) :
    coreArithmeticDef_842 G w y κ' ≤ coreArithmeticDef_842 G w y κ :=
  core_arithmetic_le_lem_5644 G w fun p => .inr ⟨p, rfl, h p⟩

theorem core_arithmetic_eq_lem_20970 [Nonempty P] [∀ p, Fintype (Z p)] (f : ∀ p, Ω → Z p) (y : P → EuclideanPlaneR2) :
    G.val (core_arithmetic_eq_lem_4396 (tensorLiouvilleDef_128 w f) y) = coreArithmeticDef_842 G w y fun p => Setoid.ker (f p) :=
  le_antisymm (core_arithmetic_le_lem_2676 G.toLogPlacedTensorCost w _ _ y y fun p => .inr ⟨p, rfl, fun _ _ h => Quotient.exact h⟩)
    (core_arithmetic_le_lem_2676 G.toLogPlacedTensorCost w _ _ y y fun p => .inr ⟨p, rfl, fun _ _ h => Quotient.sound h⟩)

theorem core_arithmetic_le_lem_2520 (y : P → EuclideanPlaneR2) {κ : P → Setoid Ω} (u : P) (h : ∀ p ≠ u, κ p = ⊤) : coreArithmeticDef_842 G w y κ ≤ 0 := by
  have h1 : coreArithmeticDef_842 G w y κ ≤ coreArithmeticDef_842 G w (fun _ : Unit => y u) fun _ => κ u := core_arithmetic_le_lem_5644 G w fun p => by
    by_cases hp : p = u
    exacts [.inr ⟨(), by rw [hp], by rw [hp]⟩, .inl (h p hp)]
  exact h1.trans (G.matrix_linear_prop_lem_2592 _ _ fun _ _ => rfl).le

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs36
