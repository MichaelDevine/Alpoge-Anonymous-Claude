module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs18
public import Proofs.Measure.MeasureDistLogLe22
public import Proofs.Ideal.IdealRingHomZmodEq
public import Proofs.Measure.MeasureZmodPrimeNonempty12

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs4082
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830

section h_step_14964

variable {K : Type} [Field K] (W : AuxStruct53 K) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, aux_sym_1797 → Γ j}

theorem eq_of_nnreal_finset_lem_9 [DecidableEq ι] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (aux_sym_5944 : AuxNs2970 Z) (hL : ∀ j, Loc (Z j)) {ι' : Type}
    [Fintype ι'] (f : ι' → ι) (u : ι' → ℝ≥0) (t : ι → ℝ≥0)
    (h : ∀ j, ∑ i ∈ Finset.univ.filter (fun i => f i = j), u i = t j) :
    aux_sym_4646 W (fun i => Z (f i)) u = aux_sym_4646 W Z t := by
  classical
  obtain ⟨c⟩ := aux_lem_16577 hK W
  obtain ⟨𝒦, h_step_11735, hmem⟩ := aux_mem_lem_527 W c aux_sym_5944 hL
  rw [← eq_of_nnreal_lem_73 W c (fun i => hL (f i)), ← eq_of_nnreal_lem_73 W c hL]
  congr 1
  refine h_step_11735.ext (aux_sym_9833.aux_mem_lem_868 h_step_11735 _ fun i => h_step_11735.smul _ _ (hmem (f i)))
    (aux_sym_9833.aux_mem_lem_868 h_step_11735 _ fun j => h_step_11735.smul _ _ (hmem j)) fun z hz => ?_
  rw [sum_eq_of_nnreal_lem_17 c.W' h_step_11735 (fun i => hmem (f i)) hz, sum_eq_of_nnreal_lem_17 c.W' h_step_11735 hmem hz,
    ← Finset.sum_fiberwise Finset.univ f (fun i => (u i : ℝ) * aux_sym_6129 z (aux_sym_9505 c.W' (Z (f i))))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← h j, NNReal.coe_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

end h_step_14964

def auxDef_13523 (κ A B : Type) : κ ⊕ κ → Type := Sum.elim (fun _ => A) (fun _ => B)

instance auxDef_13523.h_step_11 (κ A B : Type) [Fintype A] [Fintype B] : ∀ j, Fintype (auxDef_13523 κ A B j)
  | .inl _ => ‹Fintype A›
  | .inr _ => ‹Fintype B›

def auxDef_1088 {κ A B C : Type} (e : C ≃ A × B) : ∀ j : κ ⊕ κ, (κ → C) → auxDef_13523 κ A B j
  | .inl α, x => (e (x α)).1
  | .inr α, x => (e (x α)).2

def auxDef_1021 {κ A B C : Type} (e : C ≃ A × B) : (κ → C) ≃ ∀ j, auxDef_13523 κ A B j where
  toFun x j := auxDef_1088 e j x
  invFun y α := e.symm (y (.inl α), y (.inr α))
  left_inv x := funext fun α => by simp [auxDef_1088]
  right_inv y := funext fun j => by cases j <;> simp [auxDef_1088]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ring_hom_log_le_of_alg_hom_lem {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {aux_sym_3172 : ℝ}
    {Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172} {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → aux_sym_1797 → aux_sym_8728 w.D ω} (hG : AlgHomNnrealCardStruct2 K aux_sym_4014 a Λ X pos ω W) {k : auxDef_4947} {aux_sym_6369 aux_sym_7144 : aux_sym_788}
    (hk : ∀ γ, aux_decl_574 k (X γ) = auxDef_5517 w X pos W γ) (h_step_4176 : ∀ α, aux_decl_574 k (W α) = W α)
    (hBX : aux_sym_6369.Is (fun o α => X (pos α) o)) (h_step_41714 : aux_sym_7144.Is (fun o α => W α o))
    (h_step_3508 : aux_sym_7144.auxDef_7216 (fun o γ => X γ o))
    (h_step_34770 : aux_sym_6369.auxDef_7216 (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    ∃ C : (w.A.res p.1.P).M.F, nnrealFinsetDef_9 w p W C ∧ aux_sym_4646 (w.A.res p.1.P) (fun α => auxDef_7175 p (W α)) t ⊞₂ C = aux_sym_7144.top (w.A.res p.1.P) ∧
      aux_sym_2804 (aux_sym_7144.top (w.A.res p.1.P)) ^ 2 - ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) ≤
        aux_sym_6129 (aux_sym_7144.top (w.A.res p.1.P)) C := by
  classical
  have hK : ∃ x : aux_sym_7243 p.1.P, x ≠ 0 ∧ x ≠ 1 := by
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (aux_sym_7243 p.1.P))
    exact ⟨x, fun h => hx (by simp [h]), fun h => hx (by simp [h])⟩
  obtain ⟨R, _, e, he⟩ := IdealRingHomNs.ideal_ring_hom_eq_lem_4 (w.aux_decl_33 1) p.1.ι (N := ω) hG.dvd
  haveI : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) :=
    Finite.of_injective (fun y => e.symm (y, (e 0).2)) fun y y' h => by simpa using h
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofFinite _
  set Z : ∀ j : κ ⊕ κ, aux_sym_1797 → auxDef_13523 κ (𝓞 L ⧸ RingHom.ker p.1.ι) R j :=
    fun j o => auxDef_1088 e j (fun α => W α o) with h_step_28647
  have h_step_29740 : AuxNs2909 (fun o α => W α o) := aux_sym_1069.aux_sym_10511 hG.fld_1969
  have h_step_18853 : AuxNs2909 (fun o j => Z j o) := aux_sym_1069.aux_lem_17925 h_step_29740 (auxDef_1021 e)
  obtain ⟨h_step_49927, h_step_12450⟩ := aux_iff_lem_1763.1 h_step_18853
  have hL : ∀ j, Loc (Z j) := fun j => (h_step_49927 j).1
  set M := w.A.res p.1.P
  have htop : aux_sym_7144.top M = aux_sym_4646 M Z 1 := by
    have h1 : aux_sym_7144.top M = aux_sym_9505 M (fun o α => W α o) := by
      unfold aux_sym_788.top aux_sym_9505
      rw [h_step_41714]
    rw [h1, aux_eq_lem_4154 M h_step_12450 hL]
    refine aux_eq_lem_12077 (fun o o' h => ?_) (fun o o' h => ?_)
    · exact (auxDef_1021 e).injective h
    · exact congrArg (auxDef_1021 e) h
  have aux_sym_446 : ∀ α o, auxDef_7175 p (W α) o = RingHom.kerLift p.1.ι (Z (.inl α) o) := by
    intro α o
    simp [auxDef_7175, Z, auxDef_1088, he, RingHom.kerLift_mk]
  have hA : aux_sym_4646 M (fun α => auxDef_7175 p (W α)) t = aux_sym_4646 M Z (Sum.elim t 0) := by
    have h1 : aux_sym_4646 M (fun α => auxDef_7175 p (W α)) t = aux_sym_4646 M (fun α => Z (.inl α)) t := by
      unfold aux_sym_4646
      congr 1
      funext α
      congr 1
      refine aux_eq_lem_12077 (fun o o' h => ?_) (fun o o' h => ?_)
      · beta_reduce at h ⊢
        rw [aux_sym_446, aux_sym_446, h]
      · beta_reduce at h ⊢
        exact RingHom.kerLift_injective _ (by rw [← aux_sym_446, ← aux_sym_446, h])
    rw [h1]
    refine eq_of_nnreal_finset_lem_9 M hK h_step_12450 hL Sum.inl t _ fun j => ?_
    cases j with
    | inl β => simp [Finset.filter_eq']
    | inr β => simp
  set s : κ ⊕ κ → ℝ≥0 := Sum.elim (fun α => 1 - t α) 1 with hs
  have hsum : Sum.elim t 0 + s = 1 := by
    funext j
    cases j with
    | inl β => simp [hs, add_tsub_cancel_of_le (ht β)]
    | inr β => simp [hs]
  set h_step_54949 := Fintype.equivFin (κ ⊕ κ)
  refine ⟨aux_sym_4646 M Z s, ?_, ?_, ?_⟩
  · refine ⟨Fintype.card (κ ⊕ κ), fun i => auxDef_13523 κ (𝓞 L ⧸ RingHom.ker p.1.ι) R (h_step_54949.symm i),
      fun i x => auxDef_1088 e (h_step_54949.symm i) x, fun i => s (h_step_54949.symm i), ?_⟩
    show aux_sym_4646 M Z s = aux_sym_4646 M (fun i => Z (h_step_54949.symm i)) (fun i => s (h_step_54949.symm i))
    refine (eq_of_nnreal_finset_lem_9 M hK h_step_12450 hL h_step_54949.symm _ s fun j => ?_).symm
    have hf : Finset.univ.filter (fun i => h_step_54949.symm i = j) = {h_step_54949 j} := by
      ext i
      simp [Equiv.symm_apply_eq]
    rw [hf, Finset.sum_singleton, Equiv.symm_apply_apply]
  · rw [hA, htop, ← aux_eq_lem_13344 M hK h_step_12450 hL, hsum]
  · rw [htop, ← aux_sym_10020.aux_sym_2604, eq_of_nnreal_lem_197 M hK h_step_12450 hL, eq_of_nnreal_lem_197 M hK h_step_12450 hL]
    have hH : ∀ α, H (Z (.inl α)) = Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) := by
      intro α
      rw [(h_step_49927 (.inl α)).H, Nat.card_eq_fintype_card]
      rfl
    have hc : ∀ α, ((1 - t α : ℝ≥0) : ℝ) = 1 - t α := fun α => by
      rw [NNReal.coe_sub (ht α), NNReal.coe_one]
    simp only [Fintype.sum_sum_type, Pi.one_apply, NNReal.coe_one, one_mul, hs, Sum.elim_inl, Sum.elim_inr, hc,
      hH, sub_mul, Finset.sum_sub_distrib]
    linarith

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs4082
