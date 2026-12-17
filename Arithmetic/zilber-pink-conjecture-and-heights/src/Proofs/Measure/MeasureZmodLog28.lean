module

public import Proofs.Measure.MeasureZmodFilter47

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs1028.AuxNs1232
open _root_.aux_sym_4249 _root_.aux_sym_4249.AuxNs1028
open aux_sym_1256

section AuxNs2909
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
theorem aux_lem_17925 {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) (e : Γ ≃ Δ) : AuxNs2909 fun ω => e (E ω) :=
  aux_sym_1069.aux_lem_17925 h e

theorem aux_lem_29076 {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) : AuxNs2909 fun ω (_ : Unit) => E ω :=
  aux_lem_17925 h (Equiv.funUnique Unit Γ).symm

theorem aux_lem_21941 {E : Fin 2 → aux_sym_1797 → Γ} : (AuxNs2909 fun ω α => E α ω) ↔ AuxNs2909 (aux_sym_352 (E 0) (E 1)) := by
  refine ⟨fun h => aux_lem_17925 h (piFinTwoEquiv fun _ => Γ), fun h => ?_⟩
  convert aux_lem_17925 h (piFinTwoEquiv fun _ => Γ).symm using 1
  funext ω α
  fin_cases α <;> rfl

theorem aux_lem_3356 [AddCommGroup Γ] {A B : aux_sym_1797 → Γ} (h : AuxNs2909 (aux_sym_352 A B)) :
    AuxNs2909 (aux_sym_352 (fun ω => A ω + B ω) B) :=
  aux_lem_17925 h ((Equiv.prodComm _ _).trans
    ((Equiv.prodShear (Equiv.refl Γ) Equiv.addRight).trans (Equiv.prodComm _ _)))

theorem card_le_of_finset_lem_64 {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) (A : Finset Γ) :
    aux_sym_297 (fun ω => E ω ∈ A) ≤ A.card / Fintype.card Γ := by
  classical
  refine (aux_sym_1069.aux_eq_lem_2616 h fun x : Γ => x ∈ A).trans_le ?_
  unfold aux_sym_10343.aux_sym_297
  gcongr
  exact fun x hx => by simpa using hx

theorem log_card_le_lem_12 [AddCommGroup Γ] {Z : aux_sym_1797 → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  rw [aux_sym_1069.eq_of_finset_lem_220 hI]
  exact aux_sym_10343.log_card_le_lem_38 _

end AuxNs2909

theorem aux_sym_9130 (A : aux_sym_1797 → Prop) : 0 ≤ aux_sym_297 A := aux_sym_1069.aux_sym_9130 A

theorem aux_le_lem_3747 {A A' : aux_sym_1797 → Prop} (h : ∀ ω, A ω → A' ω) : aux_sym_297 A ≤ aux_sym_297 A' :=
  measureReal_mono fun ω => h ω

theorem log_le_lem_408 {S : aux_sym_1797 → ℕ} (h : Loc S) {q : ℕ} (hS : ∀ ω, S ω < 2 * q) :
    H S - H (fun ω => S ω % q) ≤ Real.log 2 := by
  let C : aux_sym_1797 → Fin 2 := fun ω => ⟨S ω / q, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hS ω)⟩
  have hR : Loc fun ω => S ω % q := h.aux_decl_1006 fun _ _ e => by simp only [e]
  have hC : Loc C := h.aux_decl_1006 fun _ _ e => by simp only [C, e]
  have h₁ : H S ≤ H (aux_sym_352 (fun ω => S ω % q) C) := aux_le_lem_9674 (hR.aux_sym_352 hC) fun ω ω' e => by
    simp only [aux_sym_352, C, Prod.mk.injEq, Fin.mk.injEq] at e
    rw [← Nat.div_add_mod (S ω) q, e.1, e.2, Nat.div_add_mod]
  have h₂ := aux_le_lem_268 hR hC
  have h₃ : H C ≤ Real.log 2 := by simpa using log_card_le_lem_12 hC
  linarith

theorem aux_le_lem_3715 {π ε a b : ℝ} (h0 : 0 ≤ π) (h : π ≤ ε) (hε : ε ≤ 1 / 2) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.binEntropy π + π * a ≤ Real.binEntropy ε + ε * b := by
  have hε0 : 0 ≤ ε := h0.trans h
  have hh := Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨hε0, by linarith⟩ h
  linarith [mul_le_mul h hab ha hε0]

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
  have hc := aux_lem_21941.1 (aux_lem_25377 hq ⟨![l₁, l₂], by simp [hl]⟩)
  convert aux_lem_17925 hc ((zmodDef_277 q).prodCongr (zmodDef_277 q)) using 1
  funext ω
  exact Prod.ext (Fin.ext (ZMod.val_cast_of_lt (aux_lt_lem_379 hq l₁ ω)).symm)
    (Fin.ext (ZMod.val_cast_of_lt (aux_lt_lem_379 hq l₂ ω)).symm)

def auxDef_3926 {M q : ℕ} (h : M ≤ q) : Fin q × Fin M ≃ Fin M × Fin q where
  toFun x := if hx : x.1 < M then (⟨x.1, hx⟩, x.2.castLE h) else (x.2, x.1)
  invFun y := if hy : y.2 < M then (y.1.castLE h, ⟨y.2, hy⟩) else (y.2, y.1)
  left_inv x := by by_cases hx : (x.1 : ℕ) < M <;> simp [hx]
  right_inv y := by by_cases hy : (y.2 : ℕ) < M <;> simp [hy]

theorem aux_lem_28127 {Γ Δ : Type} [Fintype Δ] {M q : ℕ} (hM : 0 < M) (h : M ≤ q) {E : aux_sym_1797 → Γ}
    {X : aux_sym_1797 → Fin q} {Z : aux_sym_1797 → Δ} (hu : AuxNs2909 (aux_sym_352 X Z)) (hi : Indep E (aux_sym_352 X Z)) :
    ∃ Y : aux_sym_1797 → Fin M, AuxNs2909 (aux_sym_352 Y Z) ∧ Indep E (aux_sym_352 Y Z) ∧
      aux_sym_297 (fun ω => (X ω : ℕ) ≠ Y ω) ≤ (q - M : ℕ) / q := by
  have hX := aux_sym_1069.aux_sym_9113 hu
  have tail : aux_sym_297 (fun ω => M ≤ (X ω : ℕ)) ≤ (q - M : ℕ) / q := by
    classical
    refine (card_le_of_finset_lem_64 hX (Finset.univ.filter fun x : Fin q => M ≤ (x : ℕ))).trans_eq' (by simp)
      |>.trans ?_
    rw [Fintype.card_fin]
    gcongr
    refine (Finset.card_le_card_of_injOn Fin.val (fun x hx => ?_) Fin.val_injective.injOn).trans
      (Nat.card_Ico M q).le
    simp_all
  have off : ∀ Y : aux_sym_1797 → Fin M, (∀ ω, (X ω : ℕ) < M → (X ω : ℕ) = Y ω) →
      aux_sym_297 (fun ω => (X ω : ℕ) ≠ Y ω) ≤ (q - M : ℕ) / q := fun Y hY =>
    (aux_le_lem_3747 fun ω aux_sym_8036 => not_lt.1 fun lt => aux_sym_8036 (hY ω lt)).trans tail
  obtain rfl | hM2 : M = 1 ∨ 2 ≤ M := by omega
  · refine ⟨fun _ => 0, aux_lem_17925 (aux_sym_1069.aux_sym_10511 hu) (Equiv.uniqueProd _ (Fin 1)).symm,
      hi.mono (aux_sym_1069.aux_lem_22342 E) fun ω ω' e => ?_, off _ fun ω lt => by simp; omega⟩
    simp only [aux_sym_352, Prod.mk.injEq] at e
    simp [aux_sym_352, e.2]
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨I, hE, hXZ⟩ := aux_sym_1069.finset_exists_lem_9 hi.1 hi.2.1
  let k := I.sup Prod.snd + 1
  let U : aux_sym_1797 → Fin M := fun ω => zmodDef_277 M (aux_sym_271 M k ω)
  have hU : AuxNs2909 U := aux_lem_17925 (aux_lem_17925
    (aux_lem_25377 hM2 ⟨fun _ : Fin 1 => k, fun _ _ _ => Subsingleton.elim _ _⟩)
    (Equiv.funUnique (Fin 1) (ZMod M))) (zmodDef_277 M)
  have aux_sym_1596 : DependsOn U ({aux_sym_225 M k} : Finset aux_sym_247) := fun ω ω' e => by
    simp only [U, aux_sym_271, e (aux_sym_225 M k) (by simp)]
  have aux_sym_9193 : Disjoint I {aux_sym_225 M k} := Finset.disjoint_singleton_right.2 fun hn => by
    exact Nat.not_succ_le_self _ (Finset.le_sup (f := Prod.snd) hn)
  let W := aux_sym_352 (aux_sym_352 X Z) U
  have hW : AuxNs2909 W := aux_sym_3104.2 ⟨hu, hU, of_finset_lem_76 hXZ aux_sym_1596 aux_sym_9193⟩
  have h_step_31911 : Indep E W :=
    ((of_finset_lem_76 aux_sym_1596 (aux_sym_1069.aux_lem_10205 hE hXZ) aux_sym_9193.symm).aux_lem_58 hi).2.mono
      (aux_sym_1069.aux_lem_22342 E) fun ω ω' e => by
        simp only [W, aux_sym_352, Prod.mk.injEq] at e ⊢
        tauto
  let K : (Fin q × Δ) × Fin M ≃ (Fin M × Δ) × Fin q :=
    { toFun := fun w => (((auxDef_3926 h (w.1.1, w.2)).1, w.1.2), (auxDef_3926 h (w.1.1, w.2)).2)
      invFun := fun w =>
        ((((auxDef_3926 h).symm (w.1.1, w.2)).1, w.1.2), ((auxDef_3926 h).symm (w.1.1, w.2)).2)
      left_inv := fun w => by simp
      right_inv := fun w => by simp }
  refine ⟨fun ω => (auxDef_3926 h (X ω, U ω)).1, aux_sym_1069.aux_sym_9113 (aux_lem_17925 hW K),
    h_step_31911.mono (aux_sym_1069.aux_lem_22342 E) fun ω ω' e => ?_,
    off _ fun ω lt => by simp [auxDef_3926, lt]⟩
  simp only [W, aux_sym_352, Prod.mk.injEq] at e
  simp only [aux_sym_352, e]

theorem aux_lem_5303 {Γ : Type} {N q l₁ l₂ : ℕ} [NeZero N] (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hN : N ≤ q)
    {E : aux_sym_1797 → Γ} (hi : Indep E (aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂))) :
    ∃ Y : aux_sym_1797 → ℕ, (∀ ω, Y ω < q) ∧ AuxNs2909 (fun ω => (Y ω : ZMod N)) ∧
      Indep (fun ω => (Y ω : ZMod N)) (aux_sym_352 (fun ω => Y ω / N) (aux_sym_5312 q l₂)) ∧
      Indep E (aux_sym_352 Y (aux_sym_5312 q l₂)) ∧
      aux_sym_297 (fun ω => aux_sym_5312 q l₁ ω ≠ Y ω) ≤ N / q := by
  have aux_sym_6804 := NeZero.pos N
  have hM : 0 < q / N * N := Nat.mul_pos (Nat.div_pos hN aux_sym_6804) aux_sym_6804
  have hi' : Indep E (aux_sym_352 (aux_sym_8 hq l₁) (aux_sym_8 hq l₂)) :=
    hi.mono (aux_sym_1069.aux_lem_22342 E) fun ω ω' e => by
      simp_all [aux_sym_352, aux_sym_8, aux_sym_5312]
  obtain ⟨Y, hu, h_step_38122, hpr⟩ := aux_lem_28127 hM (Nat.div_mul_le_self q N) (aux_lem_15666 hq hl) hi'
  let F := fun ω => finProdFinEquiv.symm (Y ω)
  have hT : AuxNs2909 (aux_sym_352 (fun ω => (F ω).2) (aux_sym_352 (fun ω => (F ω).1) (aux_sym_8 hq l₂))) :=
    aux_lem_17925 hu
      (((finProdFinEquiv.symm.trans (Equiv.prodComm _ _)).prodCongr (Equiv.refl _)).trans
        (Equiv.prodAssoc _ _ _))
  obtain ⟨hm, -, hind⟩ := aux_sym_3104.1 hT
  have key : ∀ ω, ((Y ω : ℕ) : ZMod N) = (zmodDef_277 N).symm (F ω).2 := fun ω => by
    simp [zmodDef_277, F, finProdFinEquiv, ZMod.natCast_mod]
  refine ⟨fun ω => Y ω, fun ω => (Y ω).2.trans_le (Nat.div_mul_le_self q N), ?_, ?_, ?_, ?_⟩
  · simpa only [key] using aux_lem_17925 hm (zmodDef_277 N).symm
  · refine hind.mono (fun ω ω' e => by simp only [key, e]) fun ω ω' e => ?_
    simp_all [aux_sym_352, aux_sym_8, aux_sym_5312, F, finProdFinEquiv, Fin.ext_iff]
  · refine h_step_38122.mono (aux_sym_1069.aux_lem_22342 E) fun ω ω' e => ?_
    simp_all [aux_sym_352, aux_sym_8, aux_sym_5312]
  · refine hpr.trans ?_
    have h₁ := Nat.div_add_mod q N
    have h₂ := Nat.mod_lt q aux_sym_6804
    rw [mul_comm] at h₁
    gcongr
    omega

end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs1028.AuxNs1232
