module
public import Proofs.NumberField.NumberFieldPoly5

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096
open aux_sym_5167.V.aux_sym_7037 NumberField Polynomial aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

private theorem aux_lem_33518 : aux_sym_8606 fun b => (b + 2) ^ (b + 2) :=
  ⟨fun _ _ hab => (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)),
    fun _ => le_rfl⟩

theorem mem_of_number_field_lem_6 {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)]
    [∀ o, NumberField (F o)] {H : Ω → ℝ} {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)]
    {x y w : ∀ o, K o} {n : ℕ} (h : ∀ o, AuxNs4991 (F o) (H o) (x o) (y o) n (w o)) :
    w ∈ AuxNs1696 F H x y := by
  choose P Q hP hQ aux_sym_8036 hw using h
  obtain ⟨p, hp, -⟩ := AuxNs6551.aux_lem_4759 aux_lem_33518 (i := 0) (b := n) P hP
  obtain ⟨q, hq, -⟩ := AuxNs6551.aux_lem_4759 aux_lem_33518 (i := 0) (b := n) Q hQ
  refine ⟨p, q, fun o => ?_⟩
  rw [aux_eq_lem_9822, aux_eq_lem_9822, hp o, hq o]
  exact ⟨aux_sym_8036 o, hw o⟩

theorem aux_lem_18672 {g d c k n : ℕ} {Ω : Type} {X : Ω → aux_sym_2482 g d} {J : Ω → ℝ}
    {e : ∀ o, Fin (aux_sym_8316 g d) → (X o).K} {la : Fin 3 → Fin (aux_sym_8316 g d) → Fin (c + 1)}
    {t : ∀ o, (X o).K} (h : ∀ o, (X o).AuxNs5980 (J o) (e o) la k n (t o)) :
    AuxNs694 X J e la k t :=
  ⟨fun o => (h o).mem, mem_of_number_field_lem_6 fun o => (h o).small⟩

end aux_sym_5167.aux_sym_3096
