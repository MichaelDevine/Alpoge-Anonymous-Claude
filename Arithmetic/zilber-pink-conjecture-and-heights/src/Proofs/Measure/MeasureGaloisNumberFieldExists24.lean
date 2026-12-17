module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Measure.MeasureGaloisNumberField273
public import Proofs.ZMod.RingHomZmodPrimeExists2
public import Proofs.Galois.GaloisNumberFieldMatrixEq26

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs4125
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem alg_hom_zmod_exists_lem_3 {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) (n : ℕ) {q : ℕ} [NeZero q]
    (h_step_8840 : (P : ℕ) ^ n ≤ q) {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) {Δ : Type} [Fintype Δ] {Z : aux_sym_1797 → Δ}
    (aux_sym_5944 : Loc Z) (hXZ : Indep X Z) :
    ∃ E : Unit × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n),
      w.algHomZmodDef_5 P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q) E (fun _ => w.algHomDef_175 1 X) ∧
        Indep (fun t i => E i t) Z := by
  classical
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ n with hm
  let e1 : aux_sym_8728 w.D q ≃ (Unit → aux_sym_8728 w.D q) :=
    { toFun := fun x _ => x
      invFun := fun f => f ()
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun u => by cases u; rfl }
  have hX1 : AuxNs2909 fun o (_ : Unit) => X o := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 hX e1
  have h_step_35055 : Indep (fun o (_ : Unit) => X o) Z :=
    Indep.mono hXZ (fun _ _ h => funext fun _ => h) (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_22342 Z)
  obtain ⟨F, aux_sym_4709, h_step_7463, h_step_23585, hpr⟩ := card_sum_le_lem_56 (σ := Unit) (m := m) (fun _ => w.aux_decl_33 1)
    (q := fun _ => q) (X := fun _ => X) hX1 aux_sym_5944 h_step_35055 (fun _ => h_step_8840)
  let e2 : (Unit → aux_sym_8728 w.D m × (w.D → Fin (q / m))) ≃
      (Unit → aux_sym_8728 w.D m) × (Unit → (w.D → Fin (q / m))) :=
    { toFun := fun g => (fun u => (g u).1, fun u => (g u).2)
      invFun := fun p u => (p.1 u, p.2 u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have aux_sym_4641 := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 h_step_7463 e2
  have hF : AuxNs2909 fun o (u : Unit) => F u o :=
    aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_9113 (E' := fun o (u : Unit) => aux_sym_4709 u o) aux_sym_4641
  let aux_sym_6104 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.ring_hom_zmod_fld P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (sumDef_37 (w.aux_decl_33 1) aux_sym_6104) := w.alg_hom_bijective_lem hP n
  refine ⟨fun i o => sumDef_37 (w.aux_decl_33 1) aux_sym_6104 (F i.1 o) i.2, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · convert of_ring_hom_zmod_lem_2 (w.aux_decl_33 1) aux_sym_6104 hb hF
  · have hrd : ∀ a, w.aux_sym_3555 P n a = w.ring_hom_zmod_fld P hP n a := fun a => by rw [AuxNs1686.aux_sym_3555, dif_pos hP]; rfl
    have hg : ∀ a : 𝓞 L, w.aux_sym_3555 P n (τ' • a) = aux_sym_6104 τ' a := fun a => by rw [hrd]; rfl
    have key : ∀ o, aux_sym_1850 (w.aux_decl_33 1) (X o) =
        aux_sym_1850 (w.aux_decl_33 1) (F α o) + (m : ℤ) • ∑ j, ((aux_sym_4709 α o j : ℕ) : ℤ) • w.aux_decl_33 1 j →
        sumDef_37 (w.aux_decl_33 1) aux_sym_6104 (F α o) τ' = w.aux_sym_3555 P n (τ' • w.algHomDef_175 1 X o) := by
      intro o ho
      rw [hg, AuxNs1686.algHomDef_175, ho, map_add, map_zsmul, zmod_sum_eq_of_ring_hom_lem]
      simp only [sumDef_37, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero]
    calc aux_sym_297 (fun o => sumDef_37 (w.aux_decl_33 1) aux_sym_6104 (F α o) τ' ≠ w.aux_sym_3555 P n (τ' • w.algHomDef_175 1 X o))
        ≤ aux_sym_297 (fun o => aux_sym_1850 (w.aux_decl_33 1) (X o) ≠
            aux_sym_1850 (w.aux_decl_33 1) (F α o) + (m : ℤ) • ∑ j, ((aux_sym_4709 α o j : ℕ) : ℤ) • w.aux_decl_33 1 j) :=
          measureReal_mono (fun o ho h => ho (key o h))
      _ ≤ (Fintype.card w.D : ℝ) * (m : ℝ) / q := hpr α
  · refine Indep.mono h_step_23585 (fun ω ω' h => ?_) (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_22342 Z)
    have hF' : (fun α => F α ω) = fun α => F α ω' := congrArg (fun p => p.2.1) h
    funext i
    simp only [congrFun hF' i.1]

end aux_sym_9833.Field.AuxNs305.AuxNs4125
