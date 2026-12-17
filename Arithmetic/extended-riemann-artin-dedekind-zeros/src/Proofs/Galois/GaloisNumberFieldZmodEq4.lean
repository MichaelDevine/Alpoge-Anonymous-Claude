module

public import Proofs.Galois.GaloisNumberFieldZmodLt
public import Proofs.ZMod.ZmodEq3
public import Proofs.ZMod.ZmodLt

@[expose] public section

noncomputable section
open scoped BigOperators
namespace aux_sym_10207.AuxNs3964.AuxNs6460.GaloisNumberFieldNs126
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

theorem card_eq_lem_194 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (aux_sym_5944 : AuxNs2909 Z)
    (hZ' : AuxNs2909 Z') (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') [Nonempty Γ] : Fintype.card Γ = Fintype.card Δ := by
  obtain ⟨h_step_36316, -⟩ := aux_sym_5944.surjective (Classical.arbitrary Γ)
  have e1 := aux_sym_5944.2 (Z h_step_36316)
  have e2 := hZ'.2 (Z' h_step_36316)
  have ev : (fun ω => Z ω = Z h_step_36316) = fun ω => Z' ω = Z' h_step_36316 := funext fun ω => propext (h ω h_step_36316)
  rw [ev, e2] at e1
  have hΓ : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have hΔ : (0 : ℝ) < Fintype.card Δ := by
    have : Nonempty Δ := ⟨Z' h_step_36316⟩
    exact_mod_cast Fintype.card_pos
  have := e1
  rw [one_div, one_div, inv_inj] at this
  exact_mod_cast this.symm

theorem of_card_lem_86 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (aux_sym_5944 : AuxNs2909 Z)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') (hc : Fintype.card Γ = Fintype.card Δ) : AuxNs2909 Z' := by
  classical
  let e := Fintype.equivOfCardEq hc
  refine AuxNs2909.aux_lem_15845 (aux_sym_1069.aux_lem_17925 aux_sym_5944 e) fun ω ω' => ?_
  rw [e.injective.eq_iff]
  exact h ω ω'

theorem finset_le_of_galois_number_field_lem {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : AuxNs3964 L} {Γ : ℕ → Type}
    [∀ i, Fintype (Γ i)] (Y : ∀ i, aux_sym_1797 → Γ i) {n : ℕ} (hU : AuxNs2909 fun ω (i : Fin n) => Y i ω)
    {𝒦 : Set E.w.W.M.F} (h : AuxNs938 𝒦) (hm : ∀ i < n, aux_sym_9505 E.w.W (Y i) ∈ 𝒦) :
    ∀ k ≤ n, aux_sym_9505 E.w.W (fun ω (i : Fin k) => Y i ω) = aux_sym_4518 (Finset.range k) fun i => aux_sym_9505 E.w.W (Y i) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    rw [Finset.range_zero, aux_sym_4366.aux_sym_8059, ← aux_eq_zero_lem_579 (W := E.w.W) ()]
    exact aux_eq_lem_12077 (fun _ _ _ => funext fun i => i.elim0) fun _ _ _ => rfl
  | succ k ih =>
    intro hk
    have aux_sym_11025 : k < n := hk
    let a : Fin n := ⟨k, aux_sym_11025⟩
    have hs := aux_sym_1069.aux_lem_17925 hU (Equiv.piSplitAt a fun i : Fin n => Γ i)
    obtain ⟨-, -, hI⟩ := (aux_sym_3104 (E := Y k) (E' := fun ω (j : {j : Fin n // j ≠ a}) => Y j ω)).1 hs
    have hI' : aux_sym_4249.aux_sym_1256.Indep (Y k) (fun ω (i : Fin k) => Y i ω) := by
      refine hI.mono (fun ω ω' e => e) fun ω ω' e => funext fun i => ?_
      have := congrFun e ⟨⟨i, by omega⟩, fun h' => by
        have := congrArg Fin.val h'
        simp [a] at this
        omega⟩
      exact this
    have aux_sym_2418 : aux_sym_9505 E.w.W (fun ω (i : Fin (k + 1)) => Y i ω) =
        aux_sym_9505 E.w.W (aux_sym_352 (Y k) (fun ω (i : Fin k) => Y i ω)) := by
      refine aux_eq_lem_12077 (fun ω ω' e => ?_) (fun ω ω' e => ?_)
      · have e' : (Y k ω, fun i : Fin k => Y i ω) = (Y k ω', fun i : Fin k => Y i ω') := e
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e'
        funext i
        obtain ⟨i, aux_sym_8999⟩ := i
        rcases Nat.lt_succ_iff_lt_or_eq.1 aux_sym_8999 with hi | hi
        · exact congrFun e2 ⟨i, hi⟩
        · subst hi
          exact e1
      · show (Y k ω, fun i : Fin k => Y i ω) = (Y k ω', fun i : Fin k => Y i ω')
        refine Prod.ext ?_ (funext fun i => ?_)
        · exact congrFun e ⟨k, by omega⟩
        · exact congrFun e ⟨i, by omega⟩
    rw [aux_sym_2418, (aux_sym_9780 hI').1, Finset.range_add_one, NnrealFinsetNs.eq_of_finset_lem_289 h Finset.notMem_range_self
      fun i hi => hm i (by simp at hi; omega), ih (by omega)]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : AuxNs3964 L}

theorem finset_lt_lem_10 (F : E.AuxNs1635) {m : ℕ} (C : aux_sym_1797 → Fin m)
    (hU : AuxNs2909 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : auxDef_10189 C (fun ω => (F.X.V ω, F.X.A ω)))
    (h_step_17920 : auxDef_10189 (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))) :
    ∃ 𝒦 : Set E.w.W.M.F, AuxNs938 𝒦 ∧ (∀ i < F.S.r, aux_sym_9505 E.w.W (F.X.δ i) ∈ 𝒦) ∧
      (∀ i < F.S.r, aux_sym_9505 E.w.W (F.X.H i) ∈ 𝒦) ∧ aux_sym_9505 E.w.W C ∈ 𝒦 ∧
      (∀ j < F.S.r, aux_sym_9505 E.w.W (fun ω => (F.X.δ j ω, F.X.H j ω)) = aux_sym_9505 E.w.W (F.X.δ j) ⊞₂ aux_sym_9505 E.w.W (F.X.H j)) ∧
      ∀ j < F.S.r, aux_sym_9505 E.w.W (fun ω => ((fun i : Fin (j + 1) => F.X.δ i ω), ((fun i : Fin F.S.r => F.X.H i ω), C ω))) =
        aux_sym_4518 (Finset.range (j + 1)) (fun i => aux_sym_9505 E.w.W (F.X.δ i)) ⊞₂
          (aux_sym_4518 (Finset.range F.S.r) (fun i => aux_sym_9505 E.w.W (F.X.H i)) ⊞₂ aux_sym_9505 E.w.W C) := by
  classical
  obtain ⟨aux_sym_3336, hr⟩ : ∃ aux_sym_3336, F.S.r = aux_sym_3336 + 1 := ⟨F.S.r - 1, by have := F.S.fld_2639; omega⟩
  have hj0 : aux_sym_3336 < F.S.r := by omega
  have u1 : AuxNs2909 (fun ω => (F.X.aux_sym_81 (aux_sym_3336 + 1) ω, F.X.V ω, F.X.A ω)) := by
    refine of_card_lem_86 (aux_sym_141.AuxNs5544.AuxNs451.aux_lem_18522 F.X) (fun ω ω' => ?_) ?_
    · simp only [Prod.mk.injEq]
      rw [GaloisNumberFieldNs9.aux_iff_lem_792, GaloisNumberFieldNs9.aux_iff_lem_792]
      exact and_congr (forall_congr' fun c => by rw [hr]) Iff.rfl
    · simp only [Fintype.card_prod]
      congr 1
      simp only [Fintype.card_fun, ZMod.card, hr]
  have aux_sym_8753 : AuxNs2909 (fun ω => ((fun i : Fin (aux_sym_3336 + 1) => F.X.δ i ω), F.X.V ω, F.X.A ω)) := by
    refine of_card_lem_86 u1 (fun ω ω' => ⟨fun e => aux_sym_141.AuxNs5544.AuxNs413.aux_lem_6080 F.X aux_sym_3336 hj0 ω ω' e,
      fun e => aux_sym_141.AuxNs5544.AuxNs413.aux_lem_10669 F.X aux_sym_3336 hj0 ω ω' e⟩) ?_
    simp only [Fintype.card_prod]
    congr 1
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [← pow_mul, ← pow_mul, mul_comm]
  have h_step_49477 : AuxNs2909 (fun ω => (F.X.V ω, F.X.A ω)) :=
    ((aux_sym_3104 (E := F.X.aux_sym_81 (aux_sym_3336 + 1)) (E' := fun ω => (F.X.V ω, F.X.A ω))).1 u1).2.1
  have aux_sym_5181 : ∀ ω ω', (F.X.V ω, F.X.A ω) = (F.X.V ω', F.X.A ω') ↔
      ((fun j : Fin F.S.r => F.X.H j ω), C ω) = ((fun j : Fin F.S.r => F.X.H j ω'), C ω') :=
    fun ω ω' => ⟨fun e => Prod.ext (aux_sym_141.AuxNs5544.AuxNs4832.aux_lem_31658 F.X ω ω' e) (hC ω ω' e),
      fun e => h_step_17920 ω ω' e⟩
  have hcard := card_eq_lem_194 h_step_49477 hU aux_sym_5181
  have aux_sym_10939 : AuxNs2909 (fun ω => ((fun i : Fin (aux_sym_3336 + 1) => F.X.δ i ω), ((fun j : Fin F.S.r => F.X.H j ω), C ω))) := by
    refine of_card_lem_86 aux_sym_8753 (fun ω ω' => ⟨fun e => ?_, fun e => ?_⟩) ?_
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact Prod.ext e1 ((aux_sym_5181 ω ω').1 e2)
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact Prod.ext e1 ((aux_sym_5181 ω ω').2 e2)
    · simp only [Fintype.card_prod] at hcard ⊢
      rw [hcard]
  let Γ : Option (Fin (aux_sym_3336 + 1) ⊕ Fin F.S.r) → Type := fun o => match o with
    | none => Fin m
    | some (Sum.inl _) => aux_sym_8728 E.w.D F.S.P
    | some (Sum.inr j) => aux_sym_8728 E.w.D (F.S.aux_sym_11007 j)
  have : ∀ o, Fintype (Γ o) := fun o => match o with
    | none => inferInstanceAs (Fintype (Fin m))
    | some (Sum.inl _) => inferInstanceAs (Fintype (aux_sym_8728 E.w.D F.S.P))
    | some (Sum.inr j) => inferInstanceAs (Fintype (aux_sym_8728 E.w.D (F.S.aux_sym_11007 j)))
  let X : ∀ o, aux_sym_1797 → Γ o := fun o => match o with
    | none => C
    | some (Sum.inl i) => F.X.δ i
    | some (Sum.inr j) => F.X.H j
  let e2 : ((Fin (aux_sym_3336 + 1) → aux_sym_8728 E.w.D F.S.P) × ((j : Fin F.S.r) → aux_sym_8728 E.w.D (F.S.aux_sym_11007 j)) × Fin m) ≃
      ∀ o, Γ o :=
    { toFun := fun t o => match o with
        | none => t.2.2
        | some (Sum.inl i) => t.1 i
        | some (Sum.inr j) => t.2.1 j
      invFun := fun g => (fun i => g (some (Sum.inl i)), fun j => g (some (Sum.inr j)), g none)
      left_inv := fun t => rfl
      right_inv := fun g => by funext o; rcases o with _ | i | j <;> rfl }
  have hX : AuxNs2909 (fun ω o => X o ω) := by
    have h2 := aux_sym_1069.aux_lem_17925 aux_sym_10939 e2
    convert h2 using 1
    funext ω o
    rcases o with _ | i | j <;> rfl
  obtain ⟨𝒦, h, hmem⟩ := MeasureGaloisNs136.aux_mem_lem_1835 (E := E) hX
  have h_step_41054 : ∀ i < aux_sym_3336 + 1, aux_sym_9505 E.w.W (F.X.δ i) ∈ 𝒦 := fun i hi => hmem (some (Sum.inl ⟨i, hi⟩))
  have h_step_22721 : ∀ i < F.S.r, aux_sym_9505 E.w.W (F.X.H i) ∈ 𝒦 := fun i hi => hmem (some (Sum.inr ⟨i, hi⟩))
  have aux_sym_10051 : aux_sym_9505 E.w.W C ∈ 𝒦 := hmem none
  obtain ⟨h_step_29665, -, hI⟩ := (aux_sym_3104 (E := fun ω (i : Fin (aux_sym_3336 + 1)) => F.X.δ i ω)
    (E' := fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))).1 aux_sym_10939
  obtain ⟨h_step_43642, -, h_step_15728⟩ := (aux_sym_3104 (E := fun ω (j : Fin F.S.r) => F.X.H j ω) (E' := C)).1 hU
  have h_step_878 := finset_le_of_galois_number_field_lem (E := E) (fun i => F.X.δ i) h_step_29665 h h_step_41054
  have h_step_46027 := finset_le_of_galois_number_field_lem (E := E) (fun i => F.X.H i) h_step_43642 h h_step_22721
  refine ⟨𝒦, h, fun i hi => h_step_41054 i (by omega), h_step_22721, aux_sym_10051, fun j hj => ?_, fun j hj => ?_⟩
  · have hI1 : aux_sym_4249.aux_sym_1256.Indep (F.X.δ j) (F.X.H j) :=
      hI.mono (fun ω ω' e => congrFun e ⟨j, by omega⟩) (fun ω ω' e => congrFun (Prod.ext_iff.1 e).1 ⟨j, hj⟩)
    exact (aux_sym_9780 hI1).1
  · have hI2 : aux_sym_4249.aux_sym_1256.Indep (fun ω (i : Fin (j + 1)) => F.X.δ i ω)
        (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) :=
      hI.mono (fun ω ω' e => funext fun i => congrFun e ⟨i, by omega⟩) (fun ω ω' e => e)
    refine ((aux_sym_9780 hI2).1).trans ?_
    rw [h_step_878 (j + 1) (by omega)]
    congr 1
    refine ((aux_sym_9780 h_step_15728).1).trans ?_
    rw [h_step_46027 F.S.r le_rfl]

end aux_sym_10207.AuxNs3964.AuxNs6460.GaloisNumberFieldNs126

end
