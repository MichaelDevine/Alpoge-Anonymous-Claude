module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleExtPart2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

variable {P V V' : Type} {X Y U : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (U v)]

def LogPlacedTensorCost.MatrixLinearExpansionNs (F : LogPlacedTensorCost P) (x : (∀ v, X v) → ℚ) (y : V → P) (θ δ h s : ℝ) : Prop :=
  ∃ (D : (∀ v, X v) → ℚ) (Z : (∀ v, X v) → ℤ),
    (∀ z, |θ * x z - D z - Z z| ≤ δ) ∧ (∀ z, |(D z : ℝ)| ≤ h) ∧ F.val (core_arithmetic_eq_lem_4396 D y) ≤ s

namespace LogPlacedTensorCost.MatrixLinearExpansionNs

variable {F : LogPlacedTensorCost P} {x : (∀ v, X v) → ℚ} {y : V → P} {θ δ h s : ℝ}

theorem mono (H : F.MatrixLinearExpansionNs x y θ δ h s) {δ' h' s' : ℝ} (hδ : δ ≤ δ') (hh : h ≤ h')
    (hs : s ≤ s') : F.MatrixLinearExpansionNs x y θ δ' h' s' :=
  let ⟨D, Z, h1, h2, h3⟩ := H
  ⟨D, Z, fun z => (h1 z).trans hδ, fun z => (h2 z).trans hh, h3.trans hs⟩

theorem tensor_liouville_le_lem_6 (H : F.MatrixLinearExpansionNs x y θ δ h s) : 0 ≤ s :=
  let ⟨_, _, _, _, h3⟩ := H; (F.tensor_liouville_le_lem_6 _).trans h3

theorem core_arithmetic_prop_lem_212 [Fintype V'] [DecidableEq V'] {X' : V' → Type} [∀ v, Fintype (X' v)] (f : V → V')
    {y : V' → P} (H : F.MatrixLinearExpansionNs x (y ∘ f) θ δ h s) {S : (∀ v, X' v) → ℚ} (r : ∀ v, X' (f v) → X v)
    (hS : ∀ z, S z = x fun v => r v (z (f v))) : F.MatrixLinearExpansionNs S y θ δ h s := by
  obtain ⟨D, Z, h1, h2, h3⟩ := H
  refine ⟨fun z => D fun v => r v (z (f v)), fun z => Z fun v => r v (z (f v)),
    fun z => by rw [hS]; exact h1 _, fun z => h2 _, le_trans ?_ h3⟩
  exact F.tensor_liouville_le_of_prod_lem f _ D (fun _ _ => 1) r (fun z => by simp) y

theorem core_arithmetic_prop_lem_12 (H : F.MatrixLinearExpansionNs x y θ δ h s) {S : (∀ v, Y v) → ℚ} (r : ∀ v, Y v → X v)
    (hS : ∀ z, S z = x fun v => r v (z v)) : F.MatrixLinearExpansionNs S y θ δ h s :=
  core_arithmetic_prop_lem_212 (y := y) id H r hS

theorem tensor_liouville_prop_lem_108 [Fintype V'] [DecidableEq V'] (f : V → V') {y : V' → P} (t : ∀ v, X v)
    (H : F.MatrixLinearExpansionNs (PlacedTensorLiouville.push f x) y θ δ h s) : F.MatrixLinearExpansionNs x (y ∘ f) θ δ h s := by
  obtain ⟨D, Z, h1, h2, h3⟩ := H
  let fill : (∀ v, X v) → V' → ∀ v, X v := fun z v' v => if f v = v' then z v else t v
  refine ⟨fun z => D (fill z), fun z => Z (fill z),
    fun z => by simpa [PlacedTensorLiouville.push, fill] using h1 (fill z), fun z => h2 _, ?_⟩
  rw [← F.push']
  refine (F.tensor_liouville_le_lem_2 (TensorRestricts.sub' (fun v' w => fill w v') fun w => ?_) y).trans h3
  simp only [PlacedTensorLiouville.push, fill]
  congr 1; funext v' v
  by_cases core_arithmetic_eq_lem_15176 : f v = v' <;> simp [core_arithmetic_eq_lem_15176]

theorem move (H : F.MatrixLinearExpansionNs x y θ δ h s) {N r : ℝ} (hN : ∑ v, Real.log (Fintype.card (X v)) ≤ N)
    (y' : V → P) (hr : 0 ≤ r) (hy : ∀ v, F.d (y v) (y' v) ≤ r) :
    F.MatrixLinearExpansionNs x y' θ δ h (s + r * N) :=
  let ⟨D, Z, h1, h2, h3⟩ := H
  ⟨D, Z, h1, h2, (F.tensor_liouville_prop_lem_156 ((core_arithmetic_eq_lem_4396 D y).core_arithmetic_le_lem_844.mono hN) y' hr hy).trans (by linarith)⟩

theorem tensorKronecker (H : F.MatrixLinearExpansionNs x y θ δ h s) {b : (∀ v, Y v) → ℚ} (hb : Integral b) {β : ℝ}
    (hβ : ∀ z, |(b z : ℝ)| ≤ β) :
    F.MatrixLinearExpansionNs (PlacedTensorLiouville.tensorKronecker x b) y θ (δ * β) (h * β) (s + F.val (core_arithmetic_eq_lem_4396 b y)) := by
  obtain ⟨D, Z, h1, h2, h3⟩ := H
  choose n hn using hb
  obtain rfl := funext hn
  refine ⟨PlacedTensorLiouville.tensorKronecker D _, fun z => Z (fun v => (z v).1) * n (fun v => (z v).2), fun z => ?_,
    fun z => ?_, (F.tensor_liouville_le_lem_8 D _ y).trans (by linarith)⟩
  · have e := h1 fun v => (z v).1
    simp only [PlacedTensorLiouville.tensorKronecker, Rat.cast_mul, Int.cast_mul, Rat.cast_intCast]
    rw [← mul_assoc, ← sub_mul, ← sub_mul, abs_mul]
    exact mul_le_mul e (by simpa using hβ fun v => (z v).2) (abs_nonneg _) ((abs_nonneg _).trans e)
  · simp only [PlacedTensorLiouville.tensorKronecker, Rat.cast_mul, abs_mul]
    exact mul_le_mul (h2 _) (hβ _) (abs_nonneg _) ((abs_nonneg _).trans (h2 fun v => (z v).1))

omit [∀ v, Fintype (U v)] in
private theorem card_abs_le_of_sum_lem_2 (A : ∀ v, U v → X v → SignType) (u : ∀ v, U v)
    {E : (∀ v, X v) → ℝ} (hE : ∀ z, |E z| ≤ δ) :
    |∑ z : ∀ v, X v, (∏ v, (A v (u v) (z v) : ℝ)) * E z| ≤ Fintype.card (∀ v, X v) * δ := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hz : ∀ z : ∀ v, X v, |(∏ v, (A v (u v) (z v) : ℝ)) * E z| ≤ δ := fun z => by
    rw [abs_mul, Finset.abs_prod]
    refine (mul_le_of_le_one_left (abs_nonneg _) (prod_le_one₀ (fun _ _ => abs_nonneg _)
      fun v _ => ?_)).trans (hE z)
    rcases A v (u v) (z v) with _ | _ | _ <;> simp
  simpa using sum_le_card_nsmul univ _ δ fun z _ => hz z

omit [∀ v, Fintype (U v)] in
private theorem prod_prop_of_sum_lem (A : ∀ v, U v → X v → SignType) (T : (∀ v, X v) → ℚ)
    (u : ∀ v, U v) :
    (IsTensorLiouvillePropPred8 A T u : ℝ) = ∑ z : ∀ v, X v, (∏ v, (A v (u v) (z v) : ℝ)) * T z := by
  have hc : ∀ s : SignType, ((s : ℚ) : ℝ) = s := fun s => by cases s <;> simp
  push_cast [PlacedTensorLiouville.IsTensorLiouvillePropPred8, PlacedTensorLiouville.tensorLiouvilleDef_120, hc]
  rfl

theorem IsTensorLiouvillePropPred8 (H : F.MatrixLinearExpansionNs x y θ δ h s) (A : ∀ v, U v → X v → SignType) :
    F.MatrixLinearExpansionNs (PlacedTensorLiouville.IsTensorLiouvillePropPred8 A x) y θ (Fintype.card (∀ v, X v) * δ) (Fintype.card (∀ v, X v) * h)
      s := by
  obtain ⟨D, Z, h1, h2, h3⟩ := H
  refine ⟨PlacedTensorLiouville.IsTensorLiouvillePropPred8 A D, fun u => ∑ z, (∏ v, (A v (u v) (z v) : ℤ)) * Z z, fun u => ?_,
    fun u => by rw [prod_prop_of_sum_lem]; exact card_abs_le_of_sum_lem_2 A u h2,
    (F.tensor_liouville_le_lem_2 ⟨_, fun _ => rfl⟩ y).trans h3⟩
  refine (le_of_eq ?_).trans (card_abs_le_of_sum_lem_2 A u h1)
  congr 1
  rw [prod_prop_of_sum_lem, prod_prop_of_sum_lem, mul_sum]
  push_cast [SignType.intCast_cast]
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  congr 1; ext; ring

theorem core_arithmetic_prop_lem_8 {ι : Type} [Fintype ι] {T : ι → (∀ v, X v) → ℚ} {a : ι → ℝ}
    (H : ∀ j, F.MatrixLinearExpansionNs (T j) y (a j) δ h s) (hs : 0 ≤ s) {acc : ℝ} {Z₀ : (∀ v, X v) → ℤ}
    (hx : ∀ z, |θ * x z - ∑ j, a j * T j z - Z₀ z| ≤ acc) :
    F.MatrixLinearExpansionNs x y θ (acc + Fintype.card ι * δ) (Fintype.card ι * h)
      (s + F.g y * Real.log (Fintype.card ι)) := by
  choose D Z h1 h2 h3 using H
  refine ⟨∑ j, D j, Z₀ + ∑ j, Z j, fun z => ?_, fun z => ?_, ?_⟩
  · calc _ = |(θ * x z - ∑ j, a j * T j z - Z₀ z) + ∑ j, (a j * T j z - D j z - Z j z)| := by
          congr 1
          push_cast [Finset.sum_apply, Pi.add_apply, sum_sub_distrib]
          ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hx z) ((abs_sum_le_sum_abs _ _).trans
          (by simpa using sum_le_card_nsmul univ _ δ fun j _ => h1 j z)))
  · rw [Finset.sum_apply]
    push_cast
    exact (abs_sum_le_sum_abs _ _).trans
      (by simpa using sum_le_card_nsmul univ _ h fun j _ => h2 j z)
  · by_cases h0 : ∑ j, D j = 0
    · rw [h0, F.zero]
      exact add_nonneg hs (mul_nonneg (F.log_le_lem_16 y) (Real.log_natCast_nonneg _))
    · exact F.log_card_sum_le_lem_2 D y (fun j _ => h3 j) h0

end LogPlacedTensorCost.MatrixLinearExpansionNs

end PlacedTensorLiouville
