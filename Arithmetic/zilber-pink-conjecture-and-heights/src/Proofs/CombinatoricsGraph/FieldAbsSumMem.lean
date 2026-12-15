module
public import Proofs.CoreArithmetic.FieldZmod370

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville MatrixLinearNs370

theorem abs_sum_mem_of_card_lem {A Γ Δ T : Type} [AddCommGroup A] [Fintype A] [AddCommGroup Δ] [Fintype Δ] [Fintype T]
    [Nonempty T] (Z : towerBound → A × Γ) (IsConvexMeasureExistsPred82 : Loc Z) (t : T → A)
    (hinv : ∀ (i : T) (S : Set (A × Γ)), card_abs_prod_le_lem (fun ω => Z ω ∈ S) = card_abs_prod_le_lem (fun ω => ((Z ω).1 + t i, (Z ω).2) ∈ S))
    (κ : A → Δ) (φ : T ≃ Δ) {τ : ℝ}
    (hτ : (∑ i, card_abs_prod_le_lem (fun ω => κ ((Z ω).1 + t i) ≠ κ (Z ω).1 + φ i)) / Fintype.card T ≤ τ) (S : Set (Δ × Γ)) :
    |card_abs_prod_le_lem (fun ω => (κ (Z ω).1, (Z ω).2) ∈ S) -
             (∑ c : Δ, card_abs_prod_le_lem (fun ω => (c, (Z ω).2) ∈ S)) / Fintype.card Δ| ≤ τ := by
  classical
  have hloc : ∀ {Θ : Type} (f : A × Γ → Θ), Loc fun ω => f (Z ω) := fun f =>
    ConvexMeasureNs72.convex_measure_eq_lem_6678 IsConvexMeasureExistsPred82 (ConvexMeasureNs72.measurable_abs_eq_lem_2 ()) (fun z (_ : Unit) => f z)
  have e1 : ∀ c : Δ, card_abs_prod_le_lem (fun ω => (κ (Z ω).1 + c, (Z ω).2) ∈ S) =
      ∑ w : Δ, card_abs_prod_le_lem (fun ω => (κ (Z ω).1 + c, (Z ω).2) ∈ S ∧ κ (Z ω).1 = w) := fun c =>
    ConvexMeasureNs72.sum_mem_lem_1402 (hloc fun z => (κ z.1 + c, z.2) ∈ S) (hloc fun z => κ z.1) (s := Finset.univ)
      (fun _ => Finset.mem_univ _)
  have e2 : ∀ c : Δ, card_abs_prod_le_lem (fun ω => (c, (Z ω).2) ∈ S) =
      ∑ w : Δ, card_abs_prod_le_lem (fun ω => (c, (Z ω).2) ∈ S ∧ κ (Z ω).1 = w) := fun c =>
    ConvexMeasureNs72.sum_mem_lem_1402 (hloc fun z => (c, z.2) ∈ S) (hloc fun z => κ z.1) (s := Finset.univ)
      (fun _ => Finset.mem_univ _)
  have hsum : ∑ c : Δ, card_abs_prod_le_lem (fun ω => (κ (Z ω).1 + c, (Z ω).2) ∈ S) =
      ∑ c : Δ, card_abs_prod_le_lem (fun ω => (c, (Z ω).2) ∈ S) := by
    calc ∑ c : Δ, card_abs_prod_le_lem (fun ω => (κ (Z ω).1 + c, (Z ω).2) ∈ S)
        = ∑ c : Δ, ∑ w : Δ, card_abs_prod_le_lem (fun ω => (w + c, (Z ω).2) ∈ S ∧ κ (Z ω).1 = w) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [e1 c]
          refine Finset.sum_congr rfl fun w _ => ConvexMeasureNs72.convex_measure_eq_zero_lem_322 fun ω => ?_
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨h2 ▸ h1, h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h2.symm ▸ h1, h2⟩
      _ = ∑ w : Δ, ∑ c : Δ, card_abs_prod_le_lem (fun ω => (w + c, (Z ω).2) ∈ S ∧ κ (Z ω).1 = w) :=
          Finset.sum_comm
      _ = ∑ w : Δ, ∑ c : Δ, card_abs_prod_le_lem (fun ω => (c, (Z ω).2) ∈ S ∧ κ (Z ω).1 = w) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          exact Fintype.sum_equiv (Equiv.addLeft w) _ _ (fun c => rfl)
      _ = ∑ c : Δ, ∑ w : Δ, card_abs_prod_le_lem (fun ω => (c, (Z ω).2) ∈ S ∧ κ (Z ω).1 = w) :=
          Finset.sum_comm
      _ = ∑ c : Δ, card_abs_prod_le_lem (fun ω => (c, (Z ω).2) ∈ S) :=
          Finset.sum_congr rfl fun c _ => (e2 c).symm
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∑ i : T, card_abs_prod_le_lem (fun ω => (κ (Z ω).1 + φ i, (Z ω).2) ∈ S) =
      ∑ c : Δ, card_abs_prod_le_lem (fun ω => (κ (Z ω).1 + c, (Z ω).2) ∈ S) :=
    Fintype.sum_equiv φ _ _ (fun i => rfl)
  have hcard : (Fintype.card T : ℝ) = Fintype.card Δ := by exact_mod_cast Fintype.card_congr φ
  have hpos : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  have hp : ∀ i : T, card_abs_prod_le_lem (fun ω => (κ (Z ω).1, (Z ω).2) ∈ S) =
      card_abs_prod_le_lem (fun ω => (κ ((Z ω).1 + t i), (Z ω).2) ∈ S) := fun i =>
    hinv i {z | (κ z.1, z.2) ∈ S}
  have hq : ∀ i : T, |card_abs_prod_le_lem (fun ω => (κ ((Z ω).1 + t i), (Z ω).2) ∈ S) -
      card_abs_prod_le_lem (fun ω => (κ (Z ω).1 + φ i, (Z ω).2) ∈ S)| ≤
      card_abs_prod_le_lem (fun ω => κ ((Z ω).1 + t i) ≠ κ (Z ω).1 + φ i) := fun i =>
    (ConvexMeasureNs72.abs_ne_lem_44 (fun ω => (κ ((Z ω).1 + t i), (Z ω).2))
      (fun ω => (κ (Z ω).1 + φ i, (Z ω).2)) (· ∈ S)).trans
      (ConvexMeasureNs72.convex_measure_iff_lem_124 fun ω h h' => h (Prod.ext h' rfl))
  have hconst : ∑ i : T, card_abs_prod_le_lem (fun ω => (κ ((Z ω).1 + t i), (Z ω).2) ∈ S) =
      (Fintype.card T : ℝ) * card_abs_prod_le_lem (fun ω => (κ (Z ω).1, (Z ω).2) ∈ S) := by
    rw [← Finset.sum_congr rfl fun i _ => hp i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hsum, ← core_arithmetic_eq_of_has_deriv_lem_2, ← hcard]
  calc |card_abs_prod_le_lem (fun ω => (κ (Z ω).1, (Z ω).2) ∈ S) -
        (∑ i : T, card_abs_prod_le_lem (fun ω => (κ (Z ω).1 + φ i, (Z ω).2) ∈ S)) / Fintype.card T|
      = |(∑ i : T, (card_abs_prod_le_lem (fun ω => (κ ((Z ω).1 + t i), (Z ω).2) ∈ S) -
          card_abs_prod_le_lem (fun ω => (κ (Z ω).1 + φ i, (Z ω).2) ∈ S))) / Fintype.card T| := by
        rw [Finset.sum_sub_distrib, hconst]
        congr 1
        field_simp
    _ = |∑ i : T, (card_abs_prod_le_lem (fun ω => (κ ((Z ω).1 + t i), (Z ω).2) ∈ S) -
          card_abs_prod_le_lem (fun ω => (κ (Z ω).1 + φ i, (Z ω).2) ∈ S))| / Fintype.card T := by
        rw [abs_div, abs_of_pos hpos]
    _ ≤ (∑ i : T, |card_abs_prod_le_lem (fun ω => (κ ((Z ω).1 + t i), (Z ω).2) ∈ S) -
          card_abs_prod_le_lem (fun ω => (κ (Z ω).1 + φ i, (Z ω).2) ∈ S)|) / Fintype.card T := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ i : T, card_abs_prod_le_lem (fun ω => κ ((Z ω).1 + t i) ≠ κ (Z ω).1 + φ i)) / Fintype.card T := by
        gcongr with i
        exact hq i
    _ ≤ τ := hτ

end AnalyticZeroFree.Field
