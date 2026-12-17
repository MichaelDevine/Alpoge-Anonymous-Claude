module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.Measure.MeasureGaloisNumberFieldDefs3
public import Proofs.Measure.MeasureGaloisNumberField36
public import Proofs.ZMod.RingHomZmodPrimeExists
public import Proofs.Galois.GaloisNumberFieldMatrixEq13
public import Proofs.Measure.MeasureZmodFilterLe30
public import Proofs.Measure.MeasurableMeasureFinsetLe2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.AuxNs1073
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem alg_hom_zmod_exists_lem (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) (n : ℕ) {q : ℕ} [NeZero q]
    [NeZero ((P : ℕ) ^ n)] (h_step_8840 : (P : ℕ) ^ n ≤ q) {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) {Δ : Type} [Fintype Δ]
    {Z : aux_sym_1797 → Δ} (hXZ : Indep X Z) :
    ∃ E : Unit × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n),
      w.algHomZmodDef_5 P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q) E (fun _ => w.algHomDef_175 1 X) ∧
        Indep (fun o i => E i o) Z := by
  classical
  set m := (P : ℕ) ^ n with hm
  let e1 : aux_sym_8728 w.D q ≃ (Unit → aux_sym_8728 w.D q) :=
    { toFun := fun x _ => x
      invFun := fun f => f ()
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun u => by cases u; rfl }
  have hX1 : AuxNs2909 fun o (_ : Unit) => X o := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 hX e1
  have h_step_1054 : Loc (fun _ : aux_sym_1797 => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have h_step_34115 : Indep (fun o (_ : Unit) => X o) (fun _ : aux_sym_1797 => ()) := aux_sym_4249.aux_sym_1256.AuxNs325.aux_lem_29309 hX1.1
  obtain ⟨F, aux_sym_4709, h_step_7463, -, hpr⟩ := card_sum_le_lem_56 (σ := Unit) (m := m) (fun _ => w.aux_decl_33 1)
    (q := fun _ => q) (X := fun _ => X) hX1 h_step_1054 h_step_34115 (fun _ => h_step_8840)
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
  have h_step_4308 : AuxNs2909 fun o (i : Unit × (L ≃ₐ[ℚ] L)) => sumDef_37 (w.aux_decl_33 1) aux_sym_6104 (F i.1 o) i.2 :=
    of_ring_hom_zmod_lem_2 (w.aux_decl_33 1) aux_sym_6104 hb hF
  have hrd : ∀ a, w.aux_sym_3555 P n a = w.ring_hom_zmod_fld P hP n a := fun a => by rw [AuxNs1686.aux_sym_3555, dif_pos hP]; rfl
  have hg : ∀ (τ' : L ≃ₐ[ℚ] L) (a : 𝓞 L), w.aux_sym_3555 P n (τ' • a) = aux_sym_6104 τ' a := fun τ' a => by rw [hrd]; rfl
  let V : aux_sym_1797 → Unit × (L ≃ₐ[ℚ] L) → ZMod m := fun o i => w.aux_sym_3555 P n (i.2 • aux_sym_1850 (w.aux_decl_33 1) (X o))
  have hV : auxDef_10189 V X := fun ω ω' h => congrArg (fun x (i : Unit × (L ≃ₐ[ℚ] L)) => w.aux_sym_3555 P n (i.2 • aux_sym_1850 (w.aux_decl_33 1) x)) h
  obtain ⟨E, h_step_50981, h_step_9352, h_step_25703⟩ := aux_sym_4249.aux_sym_1256.AuxNs1721.aux_lem_16378 hXZ hV h_step_4308
  have key : ∀ o, aux_sym_1850 (w.aux_decl_33 1) (X o) =
      aux_sym_1850 (w.aux_decl_33 1) (F () o) + (m : ℤ) • ∑ j, ((aux_sym_4709 () o j : ℕ) : ℤ) • w.aux_decl_33 1 j →
      (fun i : Unit × (L ≃ₐ[ℚ] L) => sumDef_37 (w.aux_decl_33 1) aux_sym_6104 (F i.1 o) i.2) = V o := by
    intro o ho
    funext i
    obtain ⟨u, τ'⟩ := i
    cases u
    show sumDef_37 (w.aux_decl_33 1) aux_sym_6104 (F () o) τ' = w.aux_sym_3555 P n (τ' • aux_sym_1850 (w.aux_decl_33 1) (X o))
    rw [hg, ho, map_add, map_zsmul, zmod_sum_eq_of_ring_hom_lem]
    simp only [sumDef_37, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      add_zero]
  have h0 : aux_sym_297 (fun o => (fun i : Unit × (L ≃ₐ[ℚ] L) => sumDef_37 (w.aux_decl_33 1) aux_sym_6104 (F i.1 o) i.2) ≠ V o) ≤
      (Fintype.card w.D : ℝ) * (m : ℝ) / q :=
    calc aux_sym_297 (fun o => (fun i : Unit × (L ≃ₐ[ℚ] L) => sumDef_37 (w.aux_decl_33 1) aux_sym_6104 (F i.1 o) i.2) ≠ V o)
        ≤ aux_sym_297 (fun o => aux_sym_1850 (w.aux_decl_33 1) (X o) ≠
            aux_sym_1850 (w.aux_decl_33 1) (F () o) + (m : ℤ) • ∑ j, ((aux_sym_4709 () o j : ℕ) : ℤ) • w.aux_decl_33 1 j) :=
          measureReal_mono (fun o ho h => ho (key o h))
      _ ≤ _ := hpr ()
  refine ⟨fun i o => E o i, ⟨by convert h_step_50981, fun α τ' => ?_⟩, ?_⟩
  · cases α
    calc aux_sym_297 (fun o => E o ((), τ') ≠ w.aux_sym_3555 P n (τ' • w.algHomDef_175 1 X o))
        ≤ aux_sym_297 (fun o => E o ≠ V o) := measureReal_mono (fun o ho h => ho (congrFun h ((), τ')))
      _ ≤ _ := h_step_25703
      _ ≤ _ := h0
  · exact h_step_9352.mono (fun ω ω' h => congrArg Prod.fst h) (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_22342 Z)

end aux_sym_10207.AuxNs205.AuxNs1073
