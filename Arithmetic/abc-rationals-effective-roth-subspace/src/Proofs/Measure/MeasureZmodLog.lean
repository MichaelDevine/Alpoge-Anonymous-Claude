module

public import Proofs.Measure.MeasureZmodFilter2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs1232
open aux_sym_1256

section AuxNs2909
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
theorem aux_lem_17925 {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) (e : Γ ≃ Δ) : AuxNs2909 fun ω => e (E ω) := h.comp (aux_lem_18682 e)
theorem aux_lem_29076 {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) : AuxNs2909 fun ω (_ : Unit) => E ω :=
  aux_lem_17925 h (Equiv.funUnique Unit Γ).symm
theorem aux_lem_21941 {E : Fin 2 → aux_sym_1797 → Γ} : (AuxNs2909 fun ω α => E α ω) ↔ AuxNs2909 (aux_sym_352 (E 0) (E 1)) := by
  refine ⟨fun h => aux_lem_17925 h (finTwoArrowEquiv Γ), fun h => ?_⟩
  convert aux_lem_17925 h (finTwoArrowEquiv Γ).symm using 1
  funext ω α
  fin_cases α <;> rfl
theorem aux_lem_3356 [AddCommGroup Γ] {A B : aux_sym_1797 → Γ} (h : AuxNs2909 (aux_sym_352 A B)) : AuxNs2909 (aux_sym_352 (fun ω => A ω + B ω) B) := by
  obtain ⟨hA, hB, hi⟩ := aux_sym_3104.1 h
  obtain ⟨h₁, h₂⟩ := hi.aux_sym_4519 hA fun b => Equiv.addRight b
  exact aux_sym_3104.2 ⟨h₁, hB, h₂⟩
theorem card_le_of_finset_lem_64 {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) (A : Finset Γ) :
    aux_sym_297 (fun ω => E ω ∈ A) ≤ A.card / Fintype.card Γ := by
  have e : {ω | E ω ∈ A} = ⋃ c ∈ A, {ω | E ω = c} := by ext ω; simp
  have one : ∀ c, aux_sym_7730.real {ω | E ω = c} = 1 / Fintype.card Γ := h.2
  rw [aux_sym_297, e]
  refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
  simp [one, div_eq_mul_inv]
theorem log_card_le_lem_12 [AddCommGroup Γ] {Z : aux_sym_1797 → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨E, hE, hi⟩ := aux_lem_9289 Γ h
  have hS : AuxNs2909 fun ω => E ω + Z ω := (hi.aux_sym_4519 hE fun z => Equiv.addRight z).1
  have h₁ : H (aux_sym_352 E Z) ≤ H (aux_sym_352 E fun ω => E ω + Z ω) := aux_le_lem_9674 (hE.1.aux_sym_352 hS.1) fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_left_cancel (e₂.trans (congrArg (· + Z ω') e₁.symm)))
  have h₂ := aux_le_lem_268 hE.1 hS.1
  rw [hi.H, hE.H] at h₁
  rw [hE.H, hS.H] at h₂
  linarith
end AuxNs2909

theorem aux_sym_9130 (A : aux_sym_1797 → Prop) : 0 ≤ aux_sym_297 A := measureReal_nonneg
theorem aux_le_lem_3747 {A A' : aux_sym_1797 → Prop} (h : ∀ ω, A ω → A' ω) : aux_sym_297 A ≤ aux_sym_297 A' := measureReal_mono h

theorem log_le_lem_408 {S : aux_sym_1797 → ℕ} (h : Loc S) {q : ℕ} (hS : ∀ ω, S ω < 2 * q) :
    H S - H (fun ω => S ω % q) ≤ Real.log 2 := by
  have h_step_32285 : Loc fun ω => S ω % q := h.comp (· % q)
  have aux_sym_9630 : Loc fun ω => ((S ω / q : ℕ) : ZMod 2) := h.comp fun s => ((s / q : ℕ) : ZMod 2)
  have h₁ : H S ≤ H (aux_sym_352 (fun ω => S ω % q) fun ω => ((S ω / q : ℕ) : ZMod 2)) :=
    aux_le_lem_9674 (h_step_32285.aux_sym_352 aux_sym_9630) fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      have small : ∀ ω, S ω / q % 2 = S ω / q := fun ω =>
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hS ω))
      rw [ZMod.natCast_eq_natCast_iff', small, small] at e₂
      rw [← Nat.div_add_mod (S ω) q, ← Nat.div_add_mod (S ω') q, e₂, show S ω % q = S ω' % q from e₁]
  have h₂ := aux_le_lem_268 h_step_32285 aux_sym_9630
  have h₃ := log_card_le_lem_12 aux_sym_9630
  rw [ZMod.card, Nat.cast_ofNat] at h₃
  linarith

theorem aux_le_lem_3715 {π ε a b : ℝ} (h0 : 0 ≤ π) (h : π ≤ ε) (hε : ε ≤ 1 / 2) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.binEntropy π + π * a ≤ Real.binEntropy ε + ε * b :=
  add_le_add (Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans h, by linarith⟩ h)
    (mul_le_mul h hab ha (h0.trans h))

theorem aux_lt_lem_379 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : aux_sym_1797) : aux_sym_5312 q l ω < q :=
  (ω (aux_sym_225 q l)).2.trans_eq (Nat.sub_add_cancel hq)
def zmodDef_277 (N : ℕ) [NeZero N] : ZMod N ≃ Fin N where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun y := (y : ℕ)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv y := Fin.ext (ZMod.val_cast_of_lt y.2)
def aux_sym_8 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : aux_sym_1797) : Fin q := ⟨aux_sym_5312 q l ω, aux_lt_lem_379 hq l ω⟩
theorem aux_lem_15666 {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) : AuxNs2909 (aux_sym_352 (aux_sym_8 hq l₁) (aux_sym_8 hq l₂)) := by
  have : NeZero q := ⟨by omega⟩
  have inj : Function.Injective ![l₁, l₂] := by
    intro a b e
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  have he : ∀ l ω, zmodDef_277 q (aux_sym_271 q l ω) = aux_sym_8 hq l ω := fun l ω => Fin.ext (ZMod.val_cast_of_lt (aux_lt_lem_379 hq l ω))
  have := aux_lem_17925 (aux_lem_21941.1 (aux_lem_25377 hq ⟨_, inj⟩)) ((zmodDef_277 q).prodCongr (zmodDef_277 q))
  simpa [he] using this

def auxDef_3926 {M q : ℕ} (h : M ≤ q) : Fin q × Fin M ≃ Fin M × Fin q where
  toFun x := if hx : x.1 < M then (⟨x.1, hx⟩, x.2.castLE h) else (x.2, x.1)
  invFun y := if hy : y.2 < M then (y.1.castLE h, ⟨y.2, hy⟩) else (y.2, y.1)
  left_inv x := by by_cases hx : (x.1 : ℕ) < M <;> simp [hx]
  right_inv y := by by_cases hy : (y.2 : ℕ) < M <;> simp [hy]

theorem aux_lem_28127 {Γ Δ : Type} [Fintype Δ] {M q : ℕ} (hM : 0 < M) (h : M ≤ q) {E : aux_sym_1797 → Γ} {X : aux_sym_1797 → Fin q}
    {Z : aux_sym_1797 → Δ} (hu : AuxNs2909 (aux_sym_352 X Z)) (hi : Indep E (aux_sym_352 X Z)) :
    ∃ Y : aux_sym_1797 → Fin M, AuxNs2909 (aux_sym_352 Y Z) ∧ Indep E (aux_sym_352 Y Z) ∧ aux_sym_297 (fun ω => (X ω : ℕ) ≠ Y ω) ≤ (q - M : ℕ) / q := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨U, hU, h_step_54534⟩ := aux_lem_9289 (Fin M) (hi.1.aux_sym_352 hu.1)
  have h₁ : AuxNs2909 (aux_sym_352 U (aux_sym_352 X Z)) :=
    aux_sym_3104.2 ⟨hU, hu, h_step_54534.mono (fun _ _ e => e) fun _ _ e => congrArg Prod.snd e⟩
  let e : Fin M × Fin q × Δ ≃ (Fin M × Δ) × Fin q :=
    (Equiv.prodAssoc _ _ _).symm.trans (((Equiv.prodComm _ _).trans (auxDef_3926 h)).prodCongr (Equiv.refl Δ)) |>.trans
      ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans
        (Equiv.prodAssoc _ _ _).symm))
  refine ⟨fun ω => (auxDef_3926 h (X ω, U ω)).1, ?_, ?_, ?_⟩
  · exact (aux_sym_3104 (E' := fun ω => (auxDef_3926 h (X ω, U ω)).2).1 (aux_lem_17925 h₁ e)).1
  · refine (h_step_54534.aux_lem_58 hi).2.mono (fun _ _ e => e) fun ω ω' e => ?_
    simp only [aux_sym_352, Prod.mk.injEq] at e ⊢
    exact ⟨by rw [e.1, e.2.1], e.2.2⟩
  · have hX := (aux_sym_3104.1 hu).1
    refine (aux_le_lem_3747 fun ω hω => ?_).trans ((card_le_of_finset_lem_64 hX (Finset.univ.filter fun x => M ≤ (x : ℕ))).trans ?_)
    · rw [Finset.mem_filter_univ]
      by_contra hx
      exact hω (by simp [auxDef_3926, not_le.1 hx])
    · rw [Fintype.card_fin, ← Nat.card_Ico]
      gcongr
      exact Finset.card_le_card_of_injOn Fin.val (fun x hx => by simpa using hx) Fin.val_injective.injOn

theorem aux_lem_5303 {Γ : Type} {N q l₁ l₂ : ℕ} [NeZero N] (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hN : N ≤ q) {E : aux_sym_1797 → Γ}
    (hi : Indep E (aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂))) : ∃ Y : aux_sym_1797 → ℕ, (∀ ω, Y ω < q) ∧ AuxNs2909 (fun ω => (Y ω : ZMod N)) ∧
      Indep (fun ω => (Y ω : ZMod N)) (aux_sym_352 (fun ω => Y ω / N) (aux_sym_5312 q l₂)) ∧ Indep E (aux_sym_352 Y (aux_sym_5312 q l₂)) ∧
      aux_sym_297 (fun ω => aux_sym_5312 q l₁ ω ≠ Y ω) ≤ N / q := by
  have aux_sym_6804 := NeZero.pos N
  obtain ⟨Y, hu, hY, aux_sym_3679⟩ := aux_lem_28127 (M := q / N * N) (Nat.mul_pos (Nat.div_pos hN aux_sym_6804) aux_sym_6804)
    (Nat.div_mul_le_self q N) (aux_lem_15666 hq hl) (hi.mono (fun _ _ e => e) fun ω ω' e => by
      simp only [aux_sym_352, Prod.mk.injEq, aux_sym_8, Fin.mk.injEq] at e ⊢
      exact e)
  let e : Fin (q / N * N) × Fin q ≃ ZMod N × Fin (q / N) × Fin q :=
    ((finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans
      ((zmodDef_277 N).symm.prodCongr (Equiv.refl _)))).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  have res : ∀ ω, (zmodDef_277 N).symm (Y ω).modNat = ((Y ω : ℕ) : ZMod N) := fun ω => ZMod.natCast_mod _ N
  obtain ⟨h₁, -, h₂⟩ := (aux_sym_3104 (E := fun ω => (zmodDef_277 N).symm (Y ω).modNat)
    (E' := aux_sym_352 (fun ω => (Y ω).divNat) (aux_sym_8 hq l₂))).1 (aux_lem_17925 hu e)
  simp only [res] at h₁ h₂
  refine ⟨fun ω => Y ω, fun ω => (Y ω).2.trans_le (Nat.div_mul_le_self q N), h₁,
    h₂.mono (fun _ _ e => e) fun ω ω' e => ?_, hY.mono (fun _ _ e => e) fun ω ω' e => ?_, aux_sym_3679.trans ?_⟩
  · simpa only [aux_sym_352, Prod.mk.injEq, aux_sym_8, Fin.ext_iff, Fin.coe_divNat] using e
  · simpa only [aux_sym_352, Prod.mk.injEq, aux_sym_8, Fin.ext_iff] using e
  · gcongr
    have := Nat.lt_div_mul_add (a := q) aux_sym_6804
    omega

end aux_sym_4249.AuxNs1028.AuxNs1232
