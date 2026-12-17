module

public import Proofs.Galois.GaloisNumberFieldLog6
public import Proofs.Galois.GaloisNumberFieldNnrealLe2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.GaloisNumberFieldNs56

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs3964

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def auxDef_1784 (E : AuxNs3964 L) {ι κ : Type} (aux_sym_7739 : κ → ι) (r : ℕ) {q q' : ℕ} (X : κ → aux_sym_1797 → aux_sym_8728 E.w.D q)
    (aux_sym_7894 : ι → aux_sym_1797 → aux_sym_8728 E.w.D q') (k₁ : κ) : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r) :=
  fun o => E.aux_sym_81 r (aux_sym_7894 (aux_sym_7739 k₁)) o + E.aux_sym_81 r (E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k₁) o

def auxDef_7646 (E : AuxNs3964 L) {ι κ : Type} (aux_sym_7739 : κ → ι) (r : ℕ) {q q' : ℕ} (X : κ → aux_sym_1797 → aux_sym_8728 E.w.D q)
    (aux_sym_7894 : ι → aux_sym_1797 → aux_sym_8728 E.w.D q') (k₁ : κ) :
    aux_sym_1797 → (κ → aux_sym_8728 E.w.D q) × ({b : ι // b ≠ aux_sym_7739 k₁} → aux_sym_8728 E.w.D (E.P ^ r)) :=
  fun o => (fun k => E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k o, fun b => E.aux_sym_81 r (aux_sym_7894 b.1) o)

theorem aux_sym_2394 (E : AuxNs3964 L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (aux_sym_7739 : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → aux_sym_1797 → aux_sym_8728 E.w.D q)
    (aux_sym_7894 : ι → aux_sym_1797 → aux_sym_8728 E.w.D q') (aux_sym_6518 : ℕ) (hF : E.cardDef_121 aux_sym_6518 aux_sym_7739 m q q' X aux_sym_7894) (r : ℕ)
    (hr : E.P ^ r ∣ q') (h_step_25315 : (r : ℝ) ≤ E.Z ^ 3) (k₁ : κ) :
    AuxNs2909 (aux_sym_352 (auxDef_1784 E aux_sym_7739 r X aux_sym_7894 k₁) (auxDef_7646 E aux_sym_7739 r X aux_sym_7894 k₁)) ∧
      aux_sym_297 (fun o => E.aux_sym_81 r (X k₁) o ≠ auxDef_1784 E aux_sym_7739 r X aux_sym_7894 k₁ o) ≤ E.sc.τ / 32 ∧
      aux_sym_9505 E.w.W (aux_sym_352 (auxDef_1784 E aux_sym_7739 r X aux_sym_7894 k₁) (auxDef_7646 E aux_sym_7739 r X aux_sym_7894 k₁)) = E.auxDef_5154 aux_sym_7739 (E.P ^ r) X aux_sym_7894 ∧
      Loc (E.aux_sym_81 r (X k₁)) ∧
      Real.log (Fintype.card (aux_sym_8728 E.w.D (E.P ^ r))) ≤ E.Z ^ 4 ∧
      Real.log (Fintype.card ((κ → aux_sym_8728 E.w.D q) × ({b : ι // b ≠ aux_sym_7739 k₁} → aux_sym_8728 E.w.D (E.P ^ r)))) ≤
        2 * E.Z ^ (aux_sym_6518 + 4) := by
  classical
  have hV := aux_sym_10207.AuxNs4135.aux_decl_459 E aux_sym_7739 m q q' X aux_sym_7894 aux_sym_6518 hF
  set b₀ := aux_sym_7739 k₁ with hb₀
  have hρ : ∀ {n : ℕ} (x : aux_sym_8728 E.w.D n) (j : E.w.D),
      aux_sym_9833.Field.zmodDef_268 (E.w.aux_decl_33 1) (E.P ^ r) (aux_sym_9833.Field.aux_sym_1850 (E.w.aux_decl_33 1) x) j = (((x j).val : ℤ) : ZMod (E.P ^ r)) := by
    intro n x j
    show (((E.w.aux_decl_33 1).repr (aux_sym_9833.Field.aux_sym_1850 (E.w.aux_decl_33 1) x) j : ℤ) : ZMod (E.P ^ r)) = _
    rw [aux_sym_9833.Field.aux_sym_1850, Module.Basis.repr_sum_self]
  let φ : aux_sym_8728 E.w.D q' →+ aux_sym_8728 E.w.D (E.P ^ r) :=
    AddMonoidHom.compLeft (ZMod.castHom hr (ZMod (E.P ^ r))).toAddMonoidHom E.w.D
  have hφ : ∀ x : aux_sym_8728 E.w.D q', aux_sym_9833.Field.zmodDef_268 (E.w.aux_decl_33 1) (E.P ^ r) (aux_sym_9833.Field.aux_sym_1850 (E.w.aux_decl_33 1) x) = φ x := by
    intro x
    funext j
    rw [hρ]
    show (((x j).val : ℤ) : ZMod (E.P ^ r)) = ZMod.castHom hr (ZMod (E.P ^ r)) (x j)
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, Int.cast_natCast]
  have h_step_54237 : Function.Surjective φ := by
    intro z
    have hs := ZMod.ringHom_surjective (ZMod.castHom hr (ZMod (E.P ^ r)))
    refine ⟨fun j => Classical.choose (hs (z j)), funext fun j => ?_⟩
    exact Classical.choose_spec (hs (z j))
  let h : (ι → aux_sym_8728 E.w.D q') × (κ → aux_sym_8728 E.w.D q) →+
      aux_sym_8728 E.w.D (E.P ^ r) × ((κ → aux_sym_8728 E.w.D q) × ({b : ι // b ≠ b₀} → aux_sym_8728 E.w.D (E.P ^ r))) :=
    { toFun := fun z => (aux_sym_9833.Field.zmodDef_268 (E.w.aux_decl_33 1) (E.P ^ r) (aux_sym_9833.Field.aux_sym_1850 (E.w.aux_decl_33 1) (z.1 b₀)),
        (z.2, fun b => aux_sym_9833.Field.zmodDef_268 (E.w.aux_decl_33 1) (E.P ^ r) (aux_sym_9833.Field.aux_sym_1850 (E.w.aux_decl_33 1) (z.1 b.1))))
      map_zero' := by
        simp only [hφ, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, map_zero] <;> rfl
      map_add' := by
        intro z z'
        simp only [hφ, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Prod.mk_add_mk] <;> rfl }
  have h_step_45126 : Function.Surjective h := by
    rintro ⟨e, a, w⟩
    let g := Function.surjInv h_step_54237
    let aux_sym_7898 : ι → aux_sym_8728 E.w.D q' := fun b => if hb : b = b₀ then g e else g (w ⟨b, hb⟩)
    refine ⟨(aux_sym_7898, a), ?_⟩
    show (aux_sym_9833.Field.zmodDef_268 (E.w.aux_decl_33 1) (E.P ^ r) (aux_sym_9833.Field.aux_sym_1850 (E.w.aux_decl_33 1) (aux_sym_7898 b₀)),
        (a, fun b => aux_sym_9833.Field.zmodDef_268 (E.w.aux_decl_33 1) (E.P ^ r) (aux_sym_9833.Field.aux_sym_1850 (E.w.aux_decl_33 1) (aux_sym_7898 b.1)))) = (e, a, w)
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · show aux_sym_9833.Field.zmodDef_268 (E.w.aux_decl_33 1) (E.P ^ r) (aux_sym_9833.Field.aux_sym_1850 (E.w.aux_decl_33 1) (aux_sym_7898 b₀)) = e
      rw [hφ]
      simp only [aux_sym_7898, dif_pos rfl]
      exact Function.surjInv_eq h_step_54237 e
    · funext b
      show aux_sym_9833.Field.zmodDef_268 (E.w.aux_decl_33 1) (E.P ^ r) (aux_sym_9833.Field.aux_sym_1850 (E.w.aux_decl_33 1) (aux_sym_7898 b.1)) = w b
      rw [hφ]
      simp only [aux_sym_7898, dif_neg b.2]
      exact Function.surjInv_eq h_step_54237 _
  let c : (κ → aux_sym_8728 E.w.D q) → aux_sym_8728 E.w.D (E.P ^ r) := fun a =>
    aux_sym_9833.Field.zmodDef_268 (E.w.aux_decl_33 1) (E.P ^ r) (aux_sym_9833.Field.aux_sym_1850 (E.w.aux_decl_33 1) (a k₁))
  let g2 : aux_sym_8728 E.w.D (E.P ^ r) × ((κ → aux_sym_8728 E.w.D q) × ({b : ι // b ≠ b₀} → aux_sym_8728 E.w.D (E.P ^ r))) ≃
      aux_sym_8728 E.w.D (E.P ^ r) × ((κ → aux_sym_8728 E.w.D q) × ({b : ι // b ≠ b₀} → aux_sym_8728 E.w.D (E.P ^ r))) :=
    { toFun := fun z => (z.1 + c z.2.1, z.2)
      invFun := fun z => (z.1 - c z.2.1, z.2)
      left_inv := fun z => Prod.ext (add_sub_cancel_right _ _) rfl
      right_inv := fun z => Prod.ext (sub_add_cancel _ _) rfl }
  have aux_sym_8118 := AuxNs2909.comp hV.1 (aux_lem_30302 h h_step_45126)
  have aux_sym_3777 := aux_lem_17925 aux_sym_8118 g2
  have h_step_16059 : aux_sym_352 (auxDef_1784 E aux_sym_7739 r X aux_sym_7894 k₁) (auxDef_7646 E aux_sym_7739 r X aux_sym_7894 k₁) =
      fun o => g2 (h ((fun b => aux_sym_7894 b o), fun k => E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k o)) := rfl
  have h_step_6856 : AuxNs2909 (X k₁) := (aux_iff_lem_1763.1 (aux_sym_9113 hF.2.2.1)).1 k₁
  have h_step_660 : ∀ (n : ℕ) [NeZero n], Real.log (Fintype.card (aux_sym_8728 E.w.D n)) = Fintype.card E.w.D * Real.log n := by
    intro n _
    rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow, ZMod.card]
  have h_step_759 : 0 ≤ Real.log (E.P : ℝ) := Real.log_natCast_nonneg _
  have h_step_27667 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ E.Z := by
    have h_step_1054 : 0 < E.Z := by linarith [E.aux_sym_5516]
    rw [← Real.log_pow]
    have hP0 : (0 : ℝ) < E.P := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) E.aux_sym_10850)
    refine (Real.log_le_log (pow_pos hP0 _) E.pow_le).trans ?_
    exact (Real.log_le_sub_one_of_pos h_step_1054).trans (by linarith)
  have aux_sym_4384 : Real.log (Fintype.card (aux_sym_8728 E.w.D (E.P ^ r))) ≤ E.Z ^ 4 := by
    rw [h_step_660, Nat.cast_pow, Real.log_pow]
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    calc (Fintype.card E.w.D : ℝ) * (r * Real.log (E.P : ℝ)) = r * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
      _ ≤ E.Z ^ 3 * E.Z := mul_le_mul h_step_25315 h_step_27667 (mul_nonneg (Nat.cast_nonneg _) h_step_759)
          (pow_nonneg (by linarith [E.aux_sym_5516]) 3)
      _ = E.Z ^ 4 := by ring
  refine ⟨by rw [h_step_16059]; exact aux_sym_3777, (hV.2 k₁).2.2 r, ?_, h_step_6856.1.comp (fun x => aux_sym_9833.Field.zmodDef_268 (E.w.aux_decl_33 1) (E.P ^ r) (aux_sym_9833.Field.aux_sym_1850 (E.w.aux_decl_33 1) x)), aux_sym_4384, ?_⟩
  ·
    unfold AuxNs3964.auxDef_5154
    apply aux_eq_lem_12077
    · intro o o' he
      have hb := congrArg Prod.fst he
      have ha := congrArg Prod.snd he
      refine Prod.ext ?_ (Prod.ext ha ?_)
      · have h1 : E.aux_sym_81 r (aux_sym_7894 b₀) o = E.aux_sym_81 r (aux_sym_7894 b₀) o' := congrFun hb b₀
        have h2 : E.aux_sym_81 r (E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k₁) o = E.aux_sym_81 r (E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k₁) o' :=
          congrArg (fun z => aux_sym_9833.Field.zmodDef_268 (E.w.aux_decl_33 1) (E.P ^ r) (aux_sym_9833.Field.aux_sym_1850 (E.w.aux_decl_33 1) z)) (congrFun ha k₁)
        show E.aux_sym_81 r (aux_sym_7894 b₀) o + E.aux_sym_81 r (E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k₁) o =
          E.aux_sym_81 r (aux_sym_7894 b₀) o' + E.aux_sym_81 r (E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k₁) o'
        rw [h1, h2]
      · funext b
        exact congrFun hb b.1
    · intro o o' he
      have hE := congrArg Prod.fst he
      have hA := congrArg (fun z => z.2.1) he
      have hR := congrArg (fun z => z.2.2) he
      refine Prod.ext (funext fun b => ?_) hA
      by_cases hb : b = b₀
      · subst hb
        have h2 : E.aux_sym_81 r (E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k₁) o = E.aux_sym_81 r (E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k₁) o' :=
          congrArg (fun z => aux_sym_9833.Field.zmodDef_268 (E.w.aux_decl_33 1) (E.P ^ r) (aux_sym_9833.Field.aux_sym_1850 (E.w.aux_decl_33 1) z)) (congrFun hA k₁)
        have h_step_42058 : E.aux_sym_81 r (aux_sym_7894 b₀) o + E.aux_sym_81 r (E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k₁) o =
            E.aux_sym_81 r (aux_sym_7894 b₀) o' + E.aux_sym_81 r (E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k₁) o' := hE
        rw [h2] at h_step_42058
        exact add_right_cancel h_step_42058
      · exact congrFun hR ⟨b, hb⟩
  ·
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Fintype.card_fun (α := κ) (β := aux_sym_8728 E.w.D q),
      Fintype.card_fun (α := {b : ι // b ≠ b₀}) (β := aux_sym_8728 E.w.D (E.P ^ r)), Nat.cast_pow, Nat.cast_pow,
      Real.log_pow, Real.log_pow]
    have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith [E.aux_sym_5516]
    have hq : (Fintype.card κ : ℝ) * Real.log (Fintype.card (aux_sym_8728 E.w.D q)) ≤ E.Z ^ aux_sym_6518 := by
      rw [h_step_660]
      have := hF.2.2.2.2.2.1
      unfold AuxNs3964.logCardDef_10 at this
      linarith [mul_assoc (Fintype.card κ : ℝ) (Fintype.card E.w.D) (Real.log q)]
    have hsub : (Fintype.card {b : ι // b ≠ b₀} : ℝ) ≤ E.Z ^ aux_sym_6518 :=
      (Nat.cast_le.2 (Fintype.card_subtype_le _)).trans hF.2.2.2.1
    have hs : (Fintype.card {b : ι // b ≠ b₀} : ℝ) * Real.log (Fintype.card (aux_sym_8728 E.w.D (E.P ^ r))) ≤
        E.Z ^ (aux_sym_6518 + 4) := by
      rw [pow_add]
      exact mul_le_mul hsub aux_sym_4384 (Real.log_natCast_nonneg _) (by positivity)
    have h4 : E.Z ^ aux_sym_6518 ≤ E.Z ^ (aux_sym_6518 + 4) := pow_le_pow_right₀ aux_sym_1266 (by omega)
    linarith

end aux_sym_10207.GaloisNumberFieldNs56

end
