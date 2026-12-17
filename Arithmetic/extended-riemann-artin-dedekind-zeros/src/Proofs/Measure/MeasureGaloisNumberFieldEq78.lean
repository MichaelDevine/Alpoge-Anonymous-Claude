module
public import Proofs.Measure.MeasureGaloisNumberFieldEq59

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs4475.AuxNs608

theorem aux_lem_14974 {m k N : ℕ} [NeZero m] [NeZero k] (hN : N = m * k) {a a' : ZMod m} {h h' : ZMod k}
    (e : ((a.val + m * h.val : ℕ) : ZMod N) = ((a'.val + m * h'.val : ℕ) : ZMod N)) : a = a' ∧ h = h' := by
  have hlt : ∀ (b : ZMod m) (g : ZMod k), b.val + m * g.val < N := by
    intro b g
    have hb := ZMod.val_lt b
    have hg := ZMod.val_lt g
    rw [hN]
    calc b.val + m * g.val < m + m * g.val := by omega
      _ = m * (g.val + 1) := by ring
      _ ≤ m * k := Nat.mul_le_mul_left _ hg
  have e' := congrArg ZMod.val e
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt a h), Nat.mod_eq_of_lt (hlt a' h')] at e'
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have h1 : a.val = a'.val := by
    have := congrArg (· % m) e'
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt a), Nat.mod_eq_of_lt (ZMod.val_lt a')]
      using this
  rw [h1] at e'
  have h2 : h.val = h'.val := Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel e')
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

def zmodDef_35 (E : AuxNs3964 L) (ι : Type) (r : ℕ) :
    (ι → aux_sym_8728 E.w.D (E.P ^ r)) × (ι → aux_sym_8728 E.w.D (E.auxDef_6353 r)) → (ι → aux_sym_8728 E.w.D E.top) :=
  fun p i j => (((p.1 i j).val + E.P ^ r * (p.2 i j).val : ℕ) : ZMod E.top)

theorem aux_bijective_lem_51 (E : AuxNs3964 L) (ι : Type) [Fintype ι] [DecidableEq ι] {r : ℕ}
    (hr : r ≤ ⌈E.Z ^ 5⌉₊) : Function.Bijective (zmodDef_35 E ι r) := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun p p' e => ?_, ?_⟩
  · have hij : ∀ i j, p.1 i j = p'.1 i j ∧ p.2 i j = p'.2 i j := fun i j =>
      aux_lem_14974 (aux_eq_lem_10442 E hr) (congrFun (congrFun e i) j)
    exact Prod.ext (funext fun i => funext fun j => (hij i j).1) (funext fun i => funext fun j => (hij i j).2)
  · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ]
    rw [aux_eq_lem_10442 E hr, mul_pow, mul_pow]

def aux_sym_5004 (E : AuxNs3964 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {h_step_55642 : ι → ℕ}
    (hD : ∀ i, E.P ^ r ∣ h_step_55642 i) : (∀ i, aux_sym_8728 E.w.D (h_step_55642 i)) →+ (ι → aux_sym_8728 E.w.D (E.P ^ r)) where
  toFun d i j := ∑ l, G i l • ZMod.castHom (hD l) (ZMod (E.P ^ r)) (d l j)
  map_zero' := by
    funext i j
    simp
  map_add' d d' := by
    funext i j
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]

theorem eq_of_matrix_lem_592 (E : AuxNs3964 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {h_step_55642 : ι → ℕ}
    [∀ i, NeZero (h_step_55642 i)] (hD : ∀ i, E.P ^ r ∣ h_step_55642 i) (D : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (h_step_55642 i)) (i : ι) (o : aux_sym_1797) :
    E.matrixSumDef_18 G r D i o = aux_sym_5004 E G r hD (fun l => D l o) i := by
  funext j
  simp only [AuxNs3964.matrixSumDef_18, aux_sym_5004, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
    MeasureGaloisNs80.zmod_eq_lem_172, zmod_eq_lem_101 (hD _)]

theorem aux_sym_1472 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {h_step_55642 : ι → ℕ} [∀ i, NeZero (h_step_55642 i)] (hD : ∀ i, E.P ^ r ∣ h_step_55642 i) (hG : G.det = 1) :
    Function.Surjective (aux_sym_5004 E G r hD) := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  intro a
  refine ⟨fun l j => (((∑ m, G.adjugate l m • a m j).val : ℕ) : ZMod (h_step_55642 l)), ?_⟩
  funext i j
  simp only [aux_sym_5004, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_natCast, ZMod.natCast_zmod_val, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have hm : ∀ m, ∑ l, G i l * G.adjugate l m = (G * G.adjugate) i m := fun m => (Matrix.mul_apply).symm
  simp only [hm, Matrix.mul_adjugate, hG, one_smul, Matrix.one_apply, ite_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

def zmodDef_143 {ι D Y : Type} {aux_sym_4611 h_step_55642 : ι → ℕ} :
    (∀ i, D → ZMod (aux_sym_4611 i)) × ((∀ i, D → ZMod (h_step_55642 i)) × Y) ≃ (∀ i, D → ZMod (aux_sym_4611 i)) × ((∀ i, D → ZMod (h_step_55642 i)) × Y)
    where
  toFun p := (fun i j => p.1 i j - (((p.2.1 i j).val : ℕ) : ZMod (aux_sym_4611 i)), p.2)
  invFun p := (fun i j => p.1 i j + (((p.2.1 i j).val : ℕ) : ZMod (aux_sym_4611 i)), p.2)
  left_inv p := by simp
  right_inv p := by simp

def auxDef_671 {A B : Type} [AddCommGroup B] (f : A → B) : A × B ≃ A × B where
  toFun p := (p.1, p.2 + f p.1)
  invFun p := (p.1, p.2 - f p.1)
  left_inv p := by simp
  right_inv p := by simp

end AuxNs4475.AuxNs608

end aux_sym_10207.AuxNs3964

end
