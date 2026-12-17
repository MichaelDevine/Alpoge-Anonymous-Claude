module
public import Proofs.ZMod.ZmodFinset3

@[expose] public section

noncomputable section
open scoped BigOperators
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_1256

theorem card_sum_le_lem_77 {A Γ Δ T : Type} [AddCommGroup A] [Fintype A] [AddCommGroup Δ] [Fintype Δ] [Fintype T]
    [Nonempty T] (Z : aux_sym_1797 → A × Γ) (aux_sym_5944 : Loc Z) (t : T → A)
    (hinv : ∀ (i : T) (S : Set (A × Γ)), aux_sym_297 (fun ω => Z ω ∈ S) = aux_sym_297 (fun ω => ((Z ω).1 + t i, (Z ω).2) ∈ S))
    (κ : A → Δ) (φ : T ≃ Δ) {τ : ℝ}
    (hτ : (∑ i, aux_sym_297 (fun ω => κ ((Z ω).1 + t i) ≠ κ (Z ω).1 + φ i)) / Fintype.card T ≤ τ) (S : Set (Δ × Γ)) :
    |aux_sym_297 (fun ω => (κ (Z ω).1, (Z ω).2) ∈ S) -
             (∑ c : Δ, aux_sym_297 (fun ω => (c, (Z ω).2) ∈ S)) / Fintype.card Δ| ≤ τ := by
  classical
  have hloc : ∀ {Θ : Type} (f : A × Γ → Θ), Loc fun ω => f (Z ω) := fun f =>
    AuxNs325.aux_sym_9630 aux_sym_5944 (AuxNs325.aux_lem_10750 ()) (fun z (_ : Unit) => f z)
  have e1 : ∀ c : Δ, aux_sym_297 (fun ω => (κ (Z ω).1 + c, (Z ω).2) ∈ S) =
      ∑ w : Δ, aux_sym_297 (fun ω => (κ (Z ω).1 + c, (Z ω).2) ∈ S ∧ κ (Z ω).1 = w) := fun c =>
    AuxNs325.sum_eq_of_finset_lem_107 (hloc fun z => (κ z.1 + c, z.2) ∈ S) (hloc fun z => κ z.1) (s := Finset.univ)
      (fun _ => Finset.mem_univ _)
  have e2 : ∀ c : Δ, aux_sym_297 (fun ω => (c, (Z ω).2) ∈ S) =
      ∑ w : Δ, aux_sym_297 (fun ω => (c, (Z ω).2) ∈ S ∧ κ (Z ω).1 = w) := fun c =>
    AuxNs325.sum_eq_of_finset_lem_107 (hloc fun z => (c, z.2) ∈ S) (hloc fun z => κ z.1) (s := Finset.univ)
      (fun _ => Finset.mem_univ _)
  have hsum : ∑ c : Δ, aux_sym_297 (fun ω => (κ (Z ω).1 + c, (Z ω).2) ∈ S) =
      ∑ c : Δ, aux_sym_297 (fun ω => (c, (Z ω).2) ∈ S) := by
    calc ∑ c : Δ, aux_sym_297 (fun ω => (κ (Z ω).1 + c, (Z ω).2) ∈ S)
        = ∑ c : Δ, ∑ w : Δ, aux_sym_297 (fun ω => (w + c, (Z ω).2) ∈ S ∧ κ (Z ω).1 = w) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [e1 c]
          refine Finset.sum_congr rfl fun w _ => AuxNs325.aux_eq_lem_4678 fun ω => ?_
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨h2 ▸ h1, h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h2.symm ▸ h1, h2⟩
      _ = ∑ w : Δ, ∑ c : Δ, aux_sym_297 (fun ω => (w + c, (Z ω).2) ∈ S ∧ κ (Z ω).1 = w) :=
          Finset.sum_comm
      _ = ∑ w : Δ, ∑ c : Δ, aux_sym_297 (fun ω => (c, (Z ω).2) ∈ S ∧ κ (Z ω).1 = w) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          exact Fintype.sum_equiv (Equiv.addLeft w) _ _ (fun c => rfl)
      _ = ∑ c : Δ, ∑ w : Δ, aux_sym_297 (fun ω => (c, (Z ω).2) ∈ S ∧ κ (Z ω).1 = w) :=
          Finset.sum_comm
      _ = ∑ c : Δ, aux_sym_297 (fun ω => (c, (Z ω).2) ∈ S) :=
          Finset.sum_congr rfl fun c _ => (e2 c).symm
  have aux_sym_8919 : ∑ i : T, aux_sym_297 (fun ω => (κ (Z ω).1 + φ i, (Z ω).2) ∈ S) =
      ∑ c : Δ, aux_sym_297 (fun ω => (κ (Z ω).1 + c, (Z ω).2) ∈ S) :=
    Fintype.sum_equiv φ _ _ (fun i => rfl)
  have hcard : (Fintype.card T : ℝ) = Fintype.card Δ := by exact_mod_cast Fintype.card_congr φ
  have hpos : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  have hp : ∀ i : T, aux_sym_297 (fun ω => (κ (Z ω).1, (Z ω).2) ∈ S) =
      aux_sym_297 (fun ω => (κ ((Z ω).1 + t i), (Z ω).2) ∈ S) := fun i =>
    hinv i {z | (κ z.1, z.2) ∈ S}
  have hq : ∀ i : T, |aux_sym_297 (fun ω => (κ ((Z ω).1 + t i), (Z ω).2) ∈ S) -
      aux_sym_297 (fun ω => (κ (Z ω).1 + φ i, (Z ω).2) ∈ S)| ≤
      aux_sym_297 (fun ω => κ ((Z ω).1 + t i) ≠ κ (Z ω).1 + φ i) := fun i =>
    (AuxNs325.aux_le_lem_7304 (fun ω => (κ ((Z ω).1 + t i), (Z ω).2))
      (fun ω => (κ (Z ω).1 + φ i, (Z ω).2)) (· ∈ S)).trans
      (AuxNs325.aux_le_lem_3747 fun ω h h' => h (Prod.ext h' rfl))
  have hconst : ∑ i : T, aux_sym_297 (fun ω => (κ ((Z ω).1 + t i), (Z ω).2) ∈ S) =
      (Fintype.card T : ℝ) * aux_sym_297 (fun ω => (κ (Z ω).1, (Z ω).2) ∈ S) := by
    rw [← Finset.sum_congr rfl fun i _ => hp i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hsum, ← aux_sym_8919, ← hcard]
  calc |aux_sym_297 (fun ω => (κ (Z ω).1, (Z ω).2) ∈ S) -
        (∑ i : T, aux_sym_297 (fun ω => (κ (Z ω).1 + φ i, (Z ω).2) ∈ S)) / Fintype.card T|
      = |(∑ i : T, (aux_sym_297 (fun ω => (κ ((Z ω).1 + t i), (Z ω).2) ∈ S) -
          aux_sym_297 (fun ω => (κ (Z ω).1 + φ i, (Z ω).2) ∈ S))) / Fintype.card T| := by
        rw [Finset.sum_sub_distrib, hconst]
        congr 1
        field_simp
    _ = |∑ i : T, (aux_sym_297 (fun ω => (κ ((Z ω).1 + t i), (Z ω).2) ∈ S) -
          aux_sym_297 (fun ω => (κ (Z ω).1 + φ i, (Z ω).2) ∈ S))| / Fintype.card T := by
        rw [abs_div, abs_of_pos hpos]
    _ ≤ (∑ i : T, |aux_sym_297 (fun ω => (κ ((Z ω).1 + t i), (Z ω).2) ∈ S) -
          aux_sym_297 (fun ω => (κ (Z ω).1 + φ i, (Z ω).2) ∈ S)|) / Fintype.card T := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ i : T, aux_sym_297 (fun ω => κ ((Z ω).1 + t i) ≠ κ (Z ω).1 + φ i)) / Fintype.card T := by
        gcongr with i
        exact hq i
    _ ≤ τ := hτ

end aux_sym_9833.Field
