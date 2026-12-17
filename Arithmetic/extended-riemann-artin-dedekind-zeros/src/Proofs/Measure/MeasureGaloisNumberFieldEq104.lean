module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs1747
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem zmod_eq_lem_172 (E : AuxNs3964 L) (r : ℕ) {q : ℕ} (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (o : aux_sym_1797) (j : E.w.D) :
    E.aux_sym_81 r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  show ((((E.w.aux_decl_33 1).repr (aux_sym_9833.Field.aux_sym_1850 (E.w.aux_decl_33 1) (X o)) j : ℤ)) : ZMod (E.P ^ r)) = _
  have h : aux_sym_9833.Field.aux_sym_1850 (E.w.aux_decl_33 1) (X o) = (E.w.aux_decl_33 1).equivFun.symm (fun c => ((X o c).val : ℤ)) := by
    simp [aux_sym_9833.Field.aux_sym_1850, Module.Basis.equivFun_symm_apply]
  rw [h, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply, Int.cast_natCast]

private theorem aux_le_lem_2506 (E : AuxNs3964 L) {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have aux_sym_5944 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h : (r : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) :=
    hr.trans ((pow_le_pow_right₀ aux_sym_5944 (by norm_num)).trans (Nat.le_ceil _))
  exact_mod_cast h

private theorem aux_eq_lem_11066 (E : AuxNs3964 L) {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) :
    E.P ^ r * E.auxDef_6353 r = E.top := by
  unfold AuxNs3964.auxDef_6353 AuxNs3964.top
  rw [← pow_add, Nat.add_sub_cancel' (aux_le_lem_2506 E hr)]

private def aux_sym_102 (m n N : ℕ) (x : ZMod m × ZMod n) : ZMod N := ((x.1.val + m * x.2.val : ℕ) : ZMod N)

private theorem aux_bijective_lem_9 {m n N : ℕ} [NeZero m] [NeZero n] [NeZero N] (h : m * n = N) :
    Function.Bijective (aux_sym_102 m n N) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun z => ?_, ?_⟩
  · refine ⟨(((z.val : ℕ) : ZMod m), ((z.val / m : ℕ) : ZMod n)), ?_⟩
    have hz : z.val < N := ZMod.val_lt z
    have hq : z.val / m < n := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne m))]
      rw [mul_comm] at h
      omega
    simp only [aux_sym_102, ZMod.val_natCast, Nat.mod_eq_of_lt hq, Nat.mod_add_div, ZMod.natCast_zmod_val]
  · simp [ZMod.card, h]

private def zmodDef_22 {m n N : ℕ} [NeZero m] [NeZero n] [NeZero N] (h : m * n = N) :
    ZMod m × ZMod n ≃ ZMod N :=
  Equiv.ofBijective _ (aux_bijective_lem_9 h)

private def auxDef_1579 (D : Type) {m n N : ℕ} [NeZero m] [NeZero n] [NeZero N] (h : m * n = N) :
    aux_sym_8728 D m × aux_sym_8728 D n ≃ aux_sym_8728 D N where
  toFun x := fun j => zmodDef_22 h (x.1 j, x.2 j)
  invFun z := (fun j => ((zmodDef_22 h).symm (z j)).1, fun j => ((zmodDef_22 h).symm (z j)).2)
  left_inv x := by
    ext j <;> simp
  right_inv z := by
    funext j
    simp

private theorem aux_eq_lem_14315 (E : AuxNs3964 L) (r : ℕ) [NeZero (E.P ^ r)] (Ê : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r)) :
    E.aux_sym_81 r Ê = Ê := by
  funext o j
  rw [zmod_eq_lem_172, ZMod.natCast_zmod_val]

private theorem aux_eq_lem_3109 (E : AuxNs3964 L) (r : ℕ) [NeZero (E.P ^ r)] (Ê : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r))
    (H : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)) (h : E.P ^ r * E.auxDef_6353 r = E.top) :
    E.zmodDef_105 r Ê H E.top = fun ω => auxDef_1579 E.w.D h (Ê ω, H ω) := by
  funext ω j
  show (((E.aux_sym_81 r Ê ω j).val + E.P ^ r * (H ω j).val : ℕ) : ZMod E.top) = _
  rw [aux_eq_lem_14315]
  rfl

theorem aux_le_lem_7559 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (r : ℕ) (Ê : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r)) (H₁ H₂ : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)), (r : ℝ) ≤ E.Z ^ 3 →
      E.aux_decl_914 r (E.zmodDef_105 r Ê H₁ E.top) H₂ = E.zmodDef_105 r Ê H₂ E.top := by
  refine ⟨0, fun E _ r Ê H₁ H₂ hr => ?_⟩
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ (aux_le_lem_2506 E hr)
  have key : ∀ o j, E.aux_sym_81 r (E.zmodDef_105 r Ê H₁ E.top) o j = Ê o j := by
    intro o j
    rw [zmod_eq_lem_172]
    show ((((((E.aux_sym_81 r Ê o j).val + E.P ^ r * (H₁ o j).val : ℕ) : ZMod E.top)).val : ℕ) : ZMod (E.P ^ r)) = _
    rw [ZMod.val_natCast, (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mod_of_dvd _ hdvd),
      Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val, aux_eq_lem_14315]
  funext o j
  show (((E.aux_sym_81 r (E.zmodDef_105 r Ê H₁ E.top) o j).val + E.P ^ r * (H₂ o j).val : ℕ) : ZMod E.top) =
    (((E.aux_sym_81 r Ê o j).val + E.P ^ r * (H₂ o j).val : ℕ) : ZMod E.top)
  rw [key, aux_eq_lem_14315]

theorem aux_le_lem_9727 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (r : ℕ) (Ê : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r)) (H₁ H₂ : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)), (r : ℝ) ≤ E.Z ^ 3 →
      AuxNs2909 (fun ω => (Ê ω, H₁ ω, H₂ ω)) → AuxNs2909 (fun ω => (E.zmodDef_105 r Ê H₁ E.top ω, H₂ ω)) := by
  refine ⟨0, fun E _ r Ê H₁ H₂ hr hU => ?_⟩
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have h := aux_eq_lem_11066 E hr
  rw [aux_eq_lem_3109 E r Ê H₁ h]
  let e : aux_sym_8728 E.w.D (E.P ^ r) × aux_sym_8728 E.w.D (E.auxDef_6353 r) × aux_sym_8728 E.w.D (E.auxDef_6353 r) ≃
      aux_sym_8728 E.w.D E.top × aux_sym_8728 E.w.D (E.auxDef_6353 r) :=
    { toFun := fun x => (auxDef_1579 E.w.D h (x.1, x.2.1), x.2.2)
      invFun := fun y => (((auxDef_1579 E.w.D h).symm y.1).1, ((auxDef_1579 E.w.D h).symm y.1).2, y.2)
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  exact aux_sym_1069.aux_lem_17925 hU e

theorem aux_lem_15968 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (r : ℕ) (Ê : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r)) (H : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)), (r : ℝ) ≤ E.Z ^ 3 →
      AuxNs2909 (fun ω => (Ê ω, H ω)) → AuxNs2909 (E.zmodDef_105 r Ê H E.top) := by
  refine ⟨0, fun E _ r Ê H hr hU => ?_⟩
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have h := aux_eq_lem_11066 E hr
  rw [aux_eq_lem_3109 E r Ê H h]
  exact aux_sym_1069.aux_lem_17925 hU (auxDef_1579 E.w.D h)

theorem aux_lem_9781 {α β δ : Type} [Fintype α] [Fintype β] [Fintype δ] {A : aux_sym_1797 → α} {B C : aux_sym_1797 → β}
    {D : aux_sym_1797 → δ} (h : AuxNs2909 (fun ω => (A ω, B ω, C ω, D ω))) :
    AuxNs2909 (fun ω => ((A ω, B ω, C ω), D ω)) ∧ AuxNs2909 (fun ω => (A ω, B ω, C ω)) ∧
      AuxNs2909 (fun ω => (A ω, B ω)) ∧ AuxNs2909 (fun ω => (A ω, C ω)) ∧ AuxNs2909 D := by
  let e₁ : α × β × β × δ ≃ (α × β × β) × δ :=
    ⟨fun x => ((x.1, x.2.1, x.2.2.1), x.2.2.2), fun y => (y.1.1, y.1.2.1, y.1.2.2, y.2),
      fun _ => rfl, fun _ => rfl⟩
  let e₂ : α × β × β × δ ≃ (α × β) × (β × δ) :=
    ⟨fun x => ((x.1, x.2.1), (x.2.2.1, x.2.2.2)), fun y => (y.1.1, y.1.2, y.2.1, y.2.2),
      fun _ => rfl, fun _ => rfl⟩
  let e₃ : α × β × β × δ ≃ (α × β) × (β × δ) :=
    ⟨fun x => ((x.1, x.2.2.1), (x.2.1, x.2.2.2)), fun y => (y.1.1, y.2.1, y.1.2, y.2.2),
      fun _ => rfl, fun _ => rfl⟩
  have h₁ : AuxNs2909 (fun ω => ((A ω, B ω, C ω), D ω)) := aux_sym_1069.aux_lem_17925 h e₁
  have h₂ : AuxNs2909 (fun ω => ((A ω, B ω), (C ω, D ω))) := aux_sym_1069.aux_lem_17925 h e₂
  have h₃ : AuxNs2909 (fun ω => ((A ω, C ω), (B ω, D ω))) := aux_sym_1069.aux_lem_17925 h e₃
  exact ⟨h₁, aux_sym_1069.aux_sym_9113 (E' := D) h₁, aux_sym_1069.aux_sym_9113 (E' := fun ω => (C ω, D ω)) h₂,
    aux_sym_1069.aux_sym_9113 (E' := fun ω => (B ω, D ω)) h₃,
    aux_sym_1069.aux_sym_10511 (E := fun ω => (A ω, B ω, C ω)) h₁⟩

end aux_sym_10207.AuxNs3964.AuxNs1747

end
