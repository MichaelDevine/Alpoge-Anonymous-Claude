import Mathlib
import Reductions.Derivation.DerivationKaehlerSubmoduleMem3

namespace AuxNs6572

variable (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]

def derivationSubmoduleIdealDef_2 (P : Ideal S) : Submodule S (Derivation k S S) where
  carrier := {D : Derivation k S S | ∀ x ∈ P, D x ∈ P}
  add_mem' := by
    intro D D' hD hD' x hx
    have h := P.add_mem (hD x hx) (hD' x hx)
    simpa using h
  zero_mem' := by
    intro x _
    simp
  smul_mem' := by
    intro a D hD x hx
    have h := Ideal.mul_mem_left P a (hD x hx)
    simpa [smul_eq_mul] using h

theorem iff_of_derivation_ideal_lem (P : Ideal S) (D : Derivation k S S) :
    D ∈ derivationSubmoduleIdealDef_2 k P ↔ ∀ x ∈ P, D x ∈ P := Iff.rfl

theorem mem_of_derivation_ideal_lem (P : Ideal S) {p : S} (hp : p ∈ P)
    (D : Derivation k S S) : p • D ∈ derivationSubmoduleIdealDef_2 k P := by
  rw [iff_of_derivation_ideal_lem]
  intro x _
  have h := Ideal.mul_mem_right (D x) P hp
  simpa [smul_eq_mul] using h

theorem ideal_iff_of_derivation_lem (x : S) (D : Derivation k S S) :
    D ∈ derivationSubmoduleIdealDef_2 k (Ideal.span ({x} : Set S)) ↔
      D x ∈ Ideal.span ({x} : Set S) := by
  rw [iff_of_derivation_ideal_lem]
  constructor
  · intro hD
    exact hD x (Ideal.subset_span (Set.mem_singleton x))
  · intro hD y hy
    refine mem_of_derivation_ideal_lem_21 D le_rfl ?_ hy
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact hD

theorem derivation_submodule_eq_lem :
    derivationSubmoduleIdealDef_2 k (⊤ : Ideal S) = (⊤ : Submodule S (Derivation k S S)) := by
  refine eq_top_iff.mpr ?_
  intro D _
  rw [iff_of_derivation_ideal_lem]
  intro x _
  exact Submodule.mem_top

def idealDef_18 (P J : Ideal S) : Ideal S :=
  J ⊔ Ideal.span {x : S | ∃ D ∈ derivationSubmoduleIdealDef_2 k P, ∃ y ∈ J, D y = x}

private theorem ideal_eq_lem_18 (P J : Ideal S) :
    idealDef_18 k P J =
      J ⊔ Ideal.span {x : S | ∃ D ∈ derivationSubmoduleIdealDef_2 k P, ∃ y ∈ J, D y = x} := rfl

theorem le_of_ideal_lem_81 (P J : Ideal S) : J ≤ idealDef_18 k P J := by
  rw [ideal_eq_lem_18]
  exact le_sup_left

theorem mem_of_derivation_ideal_lem_5 (P J : Ideal S) (D : Derivation k S S)
    (hD : D ∈ derivationSubmoduleIdealDef_2 k P) {x : S} (hx : x ∈ J) :
    D x ∈ idealDef_18 k P J := by
  rw [ideal_eq_lem_18]
  exact Submodule.mem_sup_right (Ideal.subset_span ⟨D, hD, x, hx, rfl⟩)

theorem iff_of_ideal_lem_33 (P J K : Ideal S) :
    idealDef_18 k P J ≤ K ↔
      J ≤ K ∧ ∀ D ∈ derivationSubmoduleIdealDef_2 k P, ∀ x ∈ J, D x ∈ K := by
  rw [ideal_eq_lem_18, sup_le_iff, Ideal.span_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun D hD x hx => h2 ⟨D, hD, x, hx, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro x ⟨D, hD, y, hy, rfl⟩
    exact h2 D hD y hy

theorem ideal_mono_lem (P : Ideal S) : Monotone (idealDef_18 k P : Ideal S → Ideal S) := by
  intro I J h
  rw [iff_of_ideal_lem_33]
  refine ⟨h.trans (le_of_ideal_lem_81 k P J), fun D hD x hx => ?_⟩
  exact mem_of_derivation_ideal_lem_5 k P J D hD (h hx)

theorem le_of_ideal_lem_68 (P : Ideal S) {I J : Ideal S} (h : I ≤ J) :
    idealDef_18 k P I ≤ idealDef_18 k P J :=
  ideal_mono_lem k P h

theorem le_of_ideal_lem_93 (P J : Ideal S) :
    idealDef_18 k P J ≤ idealDef_67 k J := by
  rw [iff_of_ideal_lem_33]
  refine ⟨le_of_ideal_lem_43 k J, fun D _ x hx => ?_⟩
  exact mem_of_derivation_ideal_lem_9 k J D hx

theorem ideal_eq_lem_43 (J : Ideal S) :
    idealDef_18 k (⊤ : Ideal S) J = idealDef_67 k J := by
  refine le_antisymm (le_of_ideal_lem_93 k ⊤ J) ?_
  rw [derivation_iff_of_ideal_lem]
  refine ⟨le_of_ideal_lem_81 k ⊤ J, fun D x hx => ?_⟩
  refine mem_of_derivation_ideal_lem_5 k ⊤ J D ?_ hx
  rw [iff_of_derivation_ideal_lem]
  intro y _
  exact Submodule.mem_top

theorem ideal_eq_lem_28 (P : Ideal S) : idealDef_18 k P (⊤ : Ideal S) = ⊤ :=
  eq_top_iff.mpr (le_of_ideal_lem_81 k P ⊤)

theorem ideal_eq_lem_10 (P : Ideal S) : idealDef_18 k P (⊥ : Ideal S) = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [iff_of_ideal_lem_33]
  refine ⟨le_rfl, fun D _ x hx => ?_⟩
  rw [Ideal.mem_bot] at hx
  subst hx
  simp

theorem eq_of_ideal_lem_24 (P I J : Ideal S) :
    idealDef_18 k P (I ⊔ J) = idealDef_18 k P I ⊔ idealDef_18 k P J := by
  refine le_antisymm ?_ ?_
  · rw [iff_of_ideal_lem_33]
    refine ⟨sup_le (le_sup_of_le_left (le_of_ideal_lem_81 k P I))
      (le_sup_of_le_right (le_of_ideal_lem_81 k P J)), ?_⟩
    intro D hD x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    have h1 : D a ∈ idealDef_18 k P I := mem_of_derivation_ideal_lem_5 k P I D hD ha
    have h2 : D b ∈ idealDef_18 k P J := mem_of_derivation_ideal_lem_5 k P J D hD hb
    have h3 := Submodule.add_mem_sup h1 h2
    simpa using h3
  · exact sup_le (ideal_mono_lem k P le_sup_left) (ideal_mono_lem k P le_sup_right)

theorem i_sup_le_of_ideal_lem_2 {ι : Sort*} (P : Ideal S) (J : ι → Ideal S) :
    idealDef_18 k P (⨆ i, J i) ≤ ⨆ i, idealDef_18 k P (J i) := by
  rw [iff_of_ideal_lem_33]
  refine ⟨iSup_mono fun i => le_of_ideal_lem_81 k P (J i), ?_⟩
  intro D hD x hx
  refine Submodule.iSup_induction
    (motive := fun z : S => D z ∈ ⨆ i, idealDef_18 k P (J i)) J hx ?_ ?_ ?_
  · intro i y hy
    exact le_iSup (fun i => idealDef_18 k P (J i)) i
      (mem_of_derivation_ideal_lem_5 k P (J i) D hD hy)
  · simpa only [map_zero] using Submodule.zero_mem (⨆ i, idealDef_18 k P (J i))
  · intro a b ha hb
    simpa only [map_add] using Submodule.add_mem (⨆ i, idealDef_18 k P (J i)) ha hb

theorem le_of_ideal_lem_76 (P J : Ideal S) :
    P * idealDef_67 k J ≤ idealDef_18 k P J := by
  refine Ideal.mul_le.mpr ?_
  intro p hp d hd
  have h_step_45035 : idealDef_67 k J
      = J ⊔ Ideal.span {x : S | ∃ D : Derivation k S S, ∃ y ∈ J, D y = x} := rfl
  rw [h_step_45035] at hd
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hd
  clear hd h_step_45035
  rw [mul_add]
  refine Ideal.add_mem _ (le_of_ideal_lem_81 k P J (Ideal.mul_mem_left J p ha)) ?_
  clear ha
  induction hb using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨D, y, hy, rfl⟩ := hx
      have h2 := mem_of_derivation_ideal_lem_5 k P J (p • D)
        (mem_of_derivation_ideal_lem k P hp D) hy
      simpa [smul_eq_mul] using h2
  | zero => simp
  | add x y _ _ ihx ihy =>
      rw [mul_add]
      exact Ideal.add_mem _ ihx ihy
  | smul c x _ ihx =>
      rw [smul_eq_mul, ← mul_assoc, mul_comm p c, mul_assoc]
      exact Ideal.mul_mem_left _ c ihx

def idealDef_24 (P : Ideal S) : ℕ → Ideal S → Ideal S
  | 0, J => J
  | r + 1, J => idealDef_18 k P (idealDef_24 P r J)

theorem eq_of_ideal_lem_109 (P J : Ideal S) : idealDef_24 k P 0 J = J := rfl

theorem eq_of_ideal_lem_15 (P : Ideal S) (r : ℕ) (J : Ideal S) :
    idealDef_24 k P (r + 1) J = idealDef_18 k P (idealDef_24 k P r J) := rfl

theorem eq_of_ideal_lem_66 (P J : Ideal S) :
    idealDef_24 k P 1 J = idealDef_18 k P J := rfl

theorem of_ideal_lem_106 (P : Ideal S) (r s : ℕ) (J : Ideal S) :
    idealDef_24 k P (r + s) J =
      idealDef_24 k P r (idealDef_24 k P s J) := by
  induction r with
  | zero => rw [Nat.zero_add, eq_of_ideal_lem_109]
  | succ r ih => rw [Nat.succ_add, eq_of_ideal_lem_15, eq_of_ideal_lem_15, ih]

theorem le_of_ideal_lem_3 (P : Ideal S) (r : ℕ) (J : Ideal S) :
    J ≤ idealDef_24 k P r J := by
  induction r with
  | zero => exact (eq_of_ideal_lem_109 k P J).ge
  | succ r ih =>
      rw [eq_of_ideal_lem_15]
      exact ih.trans (le_of_ideal_lem_81 k P _)

theorem ideal_mono_lem_3 (P : Ideal S) (r : ℕ) :
    Monotone (idealDef_24 k P r : Ideal S → Ideal S) := by
  induction r with
  | zero =>
      intro I J h
      rw [eq_of_ideal_lem_109, eq_of_ideal_lem_109]
      exact h
  | succ r ih =>
      intro I J h
      rw [eq_of_ideal_lem_15, eq_of_ideal_lem_15]
      exact ideal_mono_lem k P (ih h)

theorem le_of_ideal_lem_45 (P : Ideal S) {r r' : ℕ} (h : r ≤ r') (J : Ideal S) :
    idealDef_24 k P r J ≤ idealDef_24 k P r' J := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm r d, of_ideal_lem_106]
  exact le_of_ideal_lem_3 k P d _

theorem le_of_ideal_lem_54 (P : Ideal S) (r : ℕ) (J : Ideal S) :
    idealDef_24 k P r J ≤ idealDef_24 k P (r + 1) J := by
  rw [eq_of_ideal_lem_15]
  exact le_of_ideal_lem_81 k P _

theorem ideal_eq_lem_58 (r : ℕ) (J : Ideal S) :
    idealDef_24 k (⊤ : Ideal S) r J = idealDef_43 k r J := by
  induction r with
  | zero => rw [eq_of_ideal_lem_109, eq_of_ideal_lem_76]
  | succ r ih =>
      rw [eq_of_ideal_lem_15, eq_of_ideal_lem_29, ih, ideal_eq_lem_43]

theorem le_of_ideal_lem_69 (P : Ideal S) (r : ℕ) (J : Ideal S) :
    idealDef_24 k P r J ≤ idealDef_43 k r J := by
  induction r with
  | zero => rw [eq_of_ideal_lem_109, eq_of_ideal_lem_76]
  | succ r ih =>
      rw [eq_of_ideal_lem_15, eq_of_ideal_lem_29]
      exact (le_of_ideal_lem_93 k P _).trans (aux_mono_lem_67 k ih)

theorem i_sup_le_of_ideal_lem_4 {ι : Sort*} (P : Ideal S) (r : ℕ) (J : ι → Ideal S) :
    idealDef_24 k P r (⨆ i, J i) ≤ ⨆ i, idealDef_24 k P r (J i) := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
      rw [eq_of_ideal_lem_15]
      refine le_trans (ideal_mono_lem k P ih) ?_
      refine le_trans (i_sup_le_of_ideal_lem_2 k P fun i => idealDef_24 k P r (J i)) ?_
      exact iSup_mono fun i => le_of_eq (eq_of_ideal_lem_15 k P r (J i)).symm

end AuxNs6572
