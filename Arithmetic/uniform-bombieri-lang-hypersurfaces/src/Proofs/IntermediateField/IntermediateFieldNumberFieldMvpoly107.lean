import Proofs.General.AuxModule88
import Proofs.IntermediateField.IntermediateFieldPolyAlgHom22
set_option autoImplicit false
open IntermediateField AuxNs AuxNs5292 AuxNs3136 aux_sym_1217.aux_sym_7037
open Fintype (card)
open MvPolynomial (aeval)
open scoped Classical
noncomputable section
namespace AuxNs6474

def auxDef_5006 : Prop := (∀ j j' x x', j ≤ j' → x ≤ x' → A j x ≤ A j' x') ∧ (∀ j x, AuxNs3482.T 99 x ≤ A j x) ∧
  (∀ j n x y, n ≤ y + 99 → x ≤ y → (A j)^[n] x ≤ A (j + 1) y) ∧ ∀ j x, 2 ≤ x → A j x ≤ ack (j + 5) x
def AuxNs1720 : Prop := ∀ g, {a | AuxStruct196 g a}.encard ≤ (AuxNs3482.T 10 g : ℕ) ∧ (∀ a, AuxStruct196 g a → aux_decl_69 a ≤ g + 1) ∧
  (∀ a ∈ aux_sym_789 g, aux_decl_69 a ≤ g → AuxStruct196 (AuxNs3482.T 20 g) a) ∧ (∀ a, AuxNs32 g a → AuxStruct196 (g + 2) a) ∧ (∀ q : ℤ, q.natAbs ≤ g → AuxStruct196 (g + 1) q) ∧
  (∀ a, (∀ s : aux_sym_4014 ≃ₐ[ℚ] aux_sym_4014, (∀ c, AuxStruct196 g c → s c = c) → s a = a) → a ∈ aux_sym_789 g) ∧
  ∃ _ : NumberField (aux_sym_789 g), Module.finrank ℚ (aux_sym_789 g) ≤ AuxNs3482.T 15 g ∧ (NumberField.discr (aux_sym_789 g)).natAbs ≤ AuxNs3482.T 20 g
def aux_sym_6091 : Prop := (∀ a b : aux_sym_4014, 0 ≤ aux_decl_69 a ∧ aux_decl_69 (a + b) ≤ aux_decl_69 a + aux_decl_69 b + 1 ∧ aux_decl_69 (a * b) ≤ aux_decl_69 a + aux_decl_69 b ∧ ∀ n : ℤ, aux_decl_69 (a ^ n) = n.natAbs * aux_decl_69 a) ∧
  ∀ (κ : Type) [Fintype κ] (g : ℕ) (w : κ → aux_sym_4014), (∀ P, aux_sym_388 g P → aux_decl_69 (aeval w P) ≤ g * (∑ l, aux_decl_69 (w l) + 1)) ∧
    ∀ (P : Polynomial (MvPolynomial κ ℤ)) (a : aux_sym_4014), AuxNs4315 g P → P.map (aeval w).toRingHom ≠ 0 →
      P.eval₂ (aeval w).toRingHom a = 0 → aux_decl_69 a ≤ (2 * g + 2) * (∑ l, aux_decl_69 (w l) + 1)
def auxDef_9491 : Prop := ∀ (L τ κ : Type) [Field L] [Algebra aux_sym_4014 L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L),
  AlgebraicIndependent aux_sym_4014 y → card τ ≤ g → card κ ≤ g → (∀ l, aux_sym_1601 y g (w l)) →
  (∀ (P : Polynomial (MvPolynomial κ ℤ)) (a : L), AuxNs4315 g P → P.map (aeval w).toRingHom ≠ 0 →
    P.eval₂ (aeval w).toRingHom a = 0 → aux_sym_1601 y (AuxNs3482.T 20 g) a) ∧ (∀ a, AuxNs6360 g w a → aux_sym_1601 y (AuxNs3482.T 20 g) a) ∧
  (∀ a, AlgebraicIndependent aux_sym_4014 w → aux_sym_1601 w g a → aux_sym_1601 y (AuxNs3482.T 20 g) a) ∧
  (¬ AlgebraicIndependent aux_sym_4014 w → aux_sym_6190 (AuxNs3482.T 20 g) w) ∧ (1 ≤ g → ∀ t, aux_sym_1601 y g (y t)) ∧ ∀ c, AuxStruct196 g c → aux_sym_1601 y g (algebraMap aux_sym_4014 L c)
def auxDef_663 : Prop := aux_sym_7508 fun Ω _ _ _ _ G M => (∀ g u, g ≤ G → aux_sym_1601 M.y g u → M.AuxNs346 u ∧ (M.val u = 0 → u = 0)) ∧
  (∀ (κ : Type) (w : κ → Ω), (∀ l, M.AuxNs346 (w l)) → (∀ P : MvPolynomial κ aux_sym_4014, M.AuxNs346 (aeval w P) ∧
    M.val (aeval w P) = aeval (fun l => M.val (w l)) P) ∧ ∀ P : MvPolynomial κ ℤ, M.AuxNs346 (aeval w P) ∧
    M.val (aeval w P) = aeval (fun l => M.val (w l)) P) ∧
  (∀ u, M.AuxNs346 u → M.val u ≠ 0 → M.AuxNs346 u⁻¹ ∧ M.val u⁻¹ = (M.val u)⁻¹) ∧
  ∀ (p : Polynomial Ω) (p' : Polynomial aux_sym_4014) (c : aux_sym_4014), (∀ i, M.AuxNs346 (p.coeff i) ∧ M.val (p.coeff i) = p'.coeff i) → p' ≠ 0 →
    p'.eval c = 0 → ∃ z, p.eval z = 0 ∧ M.AuxNs346 z ∧ M.val z = c
end AuxNs6474
