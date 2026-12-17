module

public import Proofs.Measure.MeasureGaloisNumberFieldEq115
public import Proofs.Measure.MeasureGaloisNumberFieldLe298
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.MeasureGaloisNs212
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eq_of_zmod_lem_327 {m q : ℕ} [NeZero m] {v₁ v₂ : ZMod m} {θ₁ θ₂ : Fin (q / m)}
    (h : ((v₁.val + m * (θ₁ : ℕ) : ℕ) : ZMod q) = ((v₂.val + m * (θ₂ : ℕ) : ℕ) : ZMod q)) :
    v₁ = v₂ ∧ θ₁ = θ₂ := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hlt : ∀ (v : ZMod m) (θ : Fin (q / m)), v.val + m * (θ : ℕ) < q := fun v θ => by
    have aux_sym_6589 := ZMod.val_lt v
    have hθ : (θ : ℕ) + 1 ≤ q / m := θ.2
    calc v.val + m * (θ : ℕ) < m + m * (θ : ℕ) := by omega
      _ = m * ((θ : ℕ) + 1) := by ring
      _ ≤ m * (q / m) := Nat.mul_le_mul_left _ hθ
      _ ≤ q := Nat.mul_div_le q m
  have h2 := congrArg ZMod.val h
  rw [ZMod.val_cast_of_lt (hlt _ _), ZMod.val_cast_of_lt (hlt _ _)] at h2
  have hv1 := ZMod.val_lt v₁
  have aux_sym_3543 := ZMod.val_lt v₂
  have e1 : v₁.val = v₂.val := by
    have h3 := congrArg (· % m) h2
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv1, Nat.mod_eq_of_lt aux_sym_3543] at h3
    exact h3
  refine ⟨ZMod.val_injective _ e1, Fin.ext ?_⟩
  have h4 : m * (θ₁ : ℕ) = m * (θ₂ : ℕ) := by omega
  exact Nat.eq_of_mul_eq_mul_left hm0 h4

theorem sum_eq_lem_268 {D O : Type} [Fintype D] [DecidableEq D] [CommRing O] (b : Module.Basis D ℤ O)
    (c : D → ℤ) (j : D) : b.repr (∑ i, c i • b i) j = c j := by
  rw [← b.equivFun_symm_apply, ← b.equivFun_apply, LinearEquiv.apply_symm_apply]

open Classical in
theorem alg_hom_zmod_le_lem (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) {n q : ℕ} [NeZero q]
    [NeZero ((P : ℕ) ^ n)] {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) (hm : (P : ℕ) ^ n ≤ q) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : DecidableEq Θ) (E : Unit × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n))
      (Q : aux_sym_1797 → Θ) (dec : (Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) × Θ → aux_sym_8728 w.D q),
      Function.Injective dec ∧ AuxNs2909 (aux_sym_352 (fun o i => E i o) Q) ∧
        w.algHomZmodDef_5 P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q) E (fun _ => w.algHomDef_175 1 X) ∧
        aux_sym_297 (fun o => X o ≠ dec ((fun i => E i o), Q o)) ≤
          (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q := by
  set m := (P : ℕ) ^ n with h_step_20199
  let h_step_13854 : Unit → aux_sym_1797 → aux_sym_8728 w.D q := fun _ => X
  have h_step_45997 : AuxNs2909 fun o (α : Unit) => h_step_13854 α o :=
    aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 hX (Equiv.funUnique Unit (aux_sym_8728 w.D q)).symm
  obtain ⟨F, Q', h_step_7463, -, h_step_21078⟩ := card_sum_le_lem_56 (m := m) (fun _ : Unit => w.aux_decl_33 1) (q := fun _ => q) h_step_45997
    (Z := fun _ : aux_sym_1797 => ()) (aux_sym_4249.aux_sym_1256.AuxNs325.aux_lem_10750 ()) (aux_sym_4249.aux_sym_1256.AuxNs325.aux_lem_29309 h_step_45997.1)
    (fun _ => hm)
  let aux_sym_6104 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.ring_hom_zmod_fld P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (sumDef_37 (w.aux_decl_33 1) aux_sym_6104) := w.alg_hom_bijective_lem hP n
  let aux_sym_4500 := Equiv.ofBijective _ hb
  have hinv : ∀ x, aux_sym_4500.symm (sumDef_37 (w.aux_decl_33 1) aux_sym_6104 x) = x := fun x => aux_sym_4500.symm_apply_apply x
  let G : (Unit → aux_sym_8728 w.D m × (w.D → Fin (q / m))) ≃
      ((Unit × (L ≃ₐ[ℚ] L) → ZMod m) × (w.D → Fin (q / m))) :=
    { toFun := fun f => (fun i => sumDef_37 (w.aux_decl_33 1) aux_sym_6104 (f ()).1 i.2, (f ()).2)
      invFun := fun g _ => (aux_sym_4500.symm fun τ => g.1 ((), τ), g.2)
      left_inv := fun f => by
        funext u
        cases u
        simp only [hinv]
      right_inv := fun g => by
        refine Prod.ext ?_ rfl
        funext i
        obtain ⟨u, τ⟩ := i
        cases u
        exact congrFun (aux_sym_4500.apply_symm_apply fun τ => g.1 ((), τ)) τ }
  have h_step_16059 : AuxNs2909 (aux_sym_352 (fun o (i : Unit × (L ≃ₐ[ℚ] L)) => sumDef_37 (w.aux_decl_33 1) aux_sym_6104 (F () o) i.2)
      fun o => Q' () o) :=
    aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 h_step_7463 G
  have h_step_52168 : ∀ o, aux_sym_1850 (w.aux_decl_33 1) (X o) = aux_sym_1850 (w.aux_decl_33 1) (F () o) +
      (m : ℤ) • ∑ j, ((Q' () o j : ℕ) : ℤ) • w.aux_decl_33 1 j →
      ∀ j, (((X o j).val : ℕ) : ℤ) = (((F () o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q' () o j : ℕ) : ℤ) := by
    intro o ho j
    have h1 := congrArg (fun x => (w.aux_decl_33 1).repr x j) ho
    simp only [map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, aux_eq_lem_9834, sum_eq_lem_268,
      smul_eq_mul] at h1
    exact h1
  have hrd : ∀ a, w.aux_sym_3555 P n a = w.ring_hom_zmod_fld P hP n a := fun a => by
    unfold AuxNs1686.aux_sym_3555
    split_ifs
    rfl
  refine ⟨w.D → Fin (q / m), inferInstance, inferInstance,
    fun i o => sumDef_37 (w.aux_decl_33 1) aux_sym_6104 (F () o) i.2, fun o => Q' () o,
    fun p j => (((aux_sym_4500.symm fun τ => p.1 ((), τ)) j).val + m * ((p.2 j : Fin (q / m)) : ℕ) : ℕ),
    ?_, ?_, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · intro p₁ p₂ h12
    have hj : ∀ j, (aux_sym_4500.symm fun τ => p₁.1 ((), τ)) j = (aux_sym_4500.symm fun τ => p₂.1 ((), τ)) j ∧ p₁.2 j = p₂.2 j :=
      fun j => eq_of_zmod_lem_327 (congrFun h12 j)
    have h1 : (aux_sym_4500.symm fun τ => p₁.1 ((), τ)) = aux_sym_4500.symm fun τ => p₂.1 ((), τ) := funext fun j => (hj j).1
    have h_step_48525 := aux_sym_4500.symm.injective h1
    refine Prod.ext (funext fun i => ?_) (funext fun j => (hj j).2)
    obtain ⟨u, τ⟩ := i
    cases u
    exact congrFun h_step_48525 τ
  · convert h_step_16059 using 1
  · convert aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_9113 h_step_16059 using 1
  · have hsub : ∀ o, sumDef_37 (w.aux_decl_33 1) aux_sym_6104 (F () o) τ' ≠ w.aux_sym_3555 P n (τ' • w.algHomDef_175 1 X o) →
        aux_sym_1850 (w.aux_decl_33 1) (X o) ≠ aux_sym_1850 (w.aux_decl_33 1) (F () o) + (m : ℤ) • ∑ j, ((Q' () o j : ℕ) : ℤ) • w.aux_decl_33 1 j := by
      intro o ho heq
      apply ho
      rw [hrd]
      show _ = (w.ring_hom_zmod_fld P hP n) (τ' • aux_sym_1850 (w.aux_decl_33 1) (X o))
      rw [heq]
      change _ = aux_sym_6104 τ' (aux_sym_1850 (w.aux_decl_33 1) (F () o) + (m : ℤ) • ∑ j, ((Q' () o j : ℕ) : ℤ) • w.aux_decl_33 1 j)
      rw [map_add, map_zsmul, zsmul_eq_mul]
      simp only [Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
      rw [zmod_sum_eq_of_ring_hom_lem]
      simp only [sumDef_37, ZMod.natCast_zmod_val]
    exact (measureReal_mono fun o ho => hsub o ho).trans (h_step_21078 ())
  · have hsub : ∀ o, X o ≠ (fun j => ((((aux_sym_4500.symm fun τ => sumDef_37 (w.aux_decl_33 1) aux_sym_6104 (F () o) τ) j).val +
        m * ((Q' () o j : Fin (q / m)) : ℕ) : ℕ) : ZMod q)) →
        aux_sym_1850 (w.aux_decl_33 1) (X o) ≠ aux_sym_1850 (w.aux_decl_33 1) (F () o) + (m : ℤ) • ∑ j, ((Q' () o j : ℕ) : ℤ) • w.aux_decl_33 1 j := by
      intro o ho heq
      apply ho
      funext j
      have h1 := h_step_52168 o heq j
      have h2 : (X o j).val = (F () o j).val + m * (Q' () o j : ℕ) := by exact_mod_cast h1
      rw [show (aux_sym_4500.symm fun τ => sumDef_37 (w.aux_decl_33 1) aux_sym_6104 (F () o) τ) = F () o from hinv _, ← h2,
        ZMod.natCast_zmod_val]
    exact (measureReal_mono fun o ho => hsub o ho).trans (h_step_21078 ())

end aux_sym_10207.AuxNs205.MeasureGaloisNs212
