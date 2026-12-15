import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart10

namespace SchemesCurvesNs936

variable (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]

def submoduleIdealDef (P : Ideal S) : Submodule S (Derivation k S S) where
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

theorem matrix_linear_iff_of_ideal_lem_12 (P : Ideal S) (D : Derivation k S S) :
    D ∈ submoduleIdealDef k P ↔ ∀ x ∈ P, D x ∈ P := Iff.rfl

theorem matrix_linear_mem_of_ideal_lem (P : Ideal S) {p : S} (hp : p ∈ P)
    (D : Derivation k S S) : p • D ∈ submoduleIdealDef k P := by
  rw [matrix_linear_iff_of_ideal_lem_12]
  intro x _
  have h := Ideal.mul_mem_right (D x) P hp
  simpa [smul_eq_mul] using h

theorem ideal_iff_lem_66 (x : S) (D : Derivation k S S) :
    D ∈ submoduleIdealDef k (Ideal.span ({x} : Set S)) ↔
      D x ∈ Ideal.span ({x} : Set S) := by
  rw [matrix_linear_iff_of_ideal_lem_12]
  constructor
  · intro hD
    exact hD x (Ideal.subset_span (Set.mem_singleton x))
  · intro hD y hy
    refine schemes_curves_mem_of_ideal_lem_112 D le_rfl ?_ hy
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact hD

theorem ideal_submodule_eq_lem_2 :
    submoduleIdealDef k (⊤ : Ideal S) = (⊤ : Submodule S (Derivation k S S)) := by
  refine eq_top_iff.mpr ?_
  intro D _
  rw [matrix_linear_iff_of_ideal_lem_12]
  intro x _
  exact Submodule.mem_top

def IsIdealAbsIdealExistsPred (P J : Ideal S) : Ideal S :=
  J ⊔ Ideal.span {x : S | ∃ D ∈ submoduleIdealDef k P, ∃ y ∈ J, D y = x}

private theorem ideal_abs_exists_lem_6 (P J : Ideal S) :
    IsIdealAbsIdealExistsPred k P J =
      J ⊔ Ideal.span {x : S | ∃ D ∈ submoduleIdealDef k P, ∃ y ∈ J, D y = x} := rfl

theorem ideal_le_lem_114 (P J : Ideal S) : J ≤ IsIdealAbsIdealExistsPred k P J := by
  rw [ideal_abs_exists_lem_6]
  exact le_sup_left

theorem matrix_linear_mem_of_ideal_lem_24 (P J : Ideal S) (D : Derivation k S S)
    (hD : D ∈ submoduleIdealDef k P) {x : S} (hx : x ∈ J) :
    D x ∈ IsIdealAbsIdealExistsPred k P J := by
  rw [ideal_abs_exists_lem_6]
  exact Submodule.mem_sup_right (Ideal.subset_span ⟨D, hD, x, hx, rfl⟩)

theorem matrix_linear_iff_of_ideal_lem_22 (P J K : Ideal S) :
    IsIdealAbsIdealExistsPred k P J ≤ K ↔
      J ≤ K ∧ ∀ D ∈ submoduleIdealDef k P, ∀ x ∈ J, D x ∈ K := by
  rw [ideal_abs_exists_lem_6, sup_le_iff, Ideal.span_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun D hD x hx => h2 ⟨D, hD, x, hx, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro x ⟨D, hD, y, hy, rfl⟩
    exact h2 D hD y hy

theorem ideal_mono_le_lem_2 (P : Ideal S) : Monotone (IsIdealAbsIdealExistsPred k P : Ideal S → Ideal S) := by
  intro I J h
  rw [matrix_linear_iff_of_ideal_lem_22]
  refine ⟨h.trans (ideal_le_lem_114 k P J), fun D hD x hx => ?_⟩
  exact matrix_linear_mem_of_ideal_lem_24 k P J D hD (h hx)

theorem matrix_linear_le_of_ideal_lem_52 (P : Ideal S) {I J : Ideal S} (h : I ≤ J) :
    IsIdealAbsIdealExistsPred k P I ≤ IsIdealAbsIdealExistsPred k P J :=
  ideal_mono_le_lem_2 k P h

theorem matrix_linear_le_of_ideal_lem_70 (P J : Ideal S) :
    IsIdealAbsIdealExistsPred k P J ≤ idealIdealDef_28 k J := by
  rw [matrix_linear_iff_of_ideal_lem_22]
  refine ⟨schemes_curves_le_of_ideal_lem_54 k J, fun D _ x hx => ?_⟩
  exact schemes_curves_mem_of_ideal_lem_52 k J D hx

theorem ideal_eq_lem_286 (J : Ideal S) :
    IsIdealAbsIdealExistsPred k (⊤ : Ideal S) J = idealIdealDef_28 k J := by
  refine le_antisymm (matrix_linear_le_of_ideal_lem_70 k ⊤ J) ?_
  rw [schemes_curves_mem_of_ideal_lem_114]
  refine ⟨ideal_le_lem_114 k ⊤ J, fun D x hx => ?_⟩
  refine matrix_linear_mem_of_ideal_lem_24 k ⊤ J D ?_ hx
  rw [matrix_linear_iff_of_ideal_lem_12]
  intro y _
  exact Submodule.mem_top

theorem ideal_eq_lem_194 (P : Ideal S) : IsIdealAbsIdealExistsPred k P (⊤ : Ideal S) = ⊤ :=
  eq_top_iff.mpr (ideal_le_lem_114 k P ⊤)

theorem ideal_eq_lem_68 (P : Ideal S) : IsIdealAbsIdealExistsPred k P (⊥ : Ideal S) = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [matrix_linear_iff_of_ideal_lem_22]
  refine ⟨le_rfl, fun D _ x hx => ?_⟩
  rw [Ideal.mem_bot] at hx
  subst hx
  simp

theorem matrix_linear_eq_of_ideal_lem_30 (P I J : Ideal S) :
    IsIdealAbsIdealExistsPred k P (I ⊔ J) = IsIdealAbsIdealExistsPred k P I ⊔ IsIdealAbsIdealExistsPred k P J := by
  refine le_antisymm ?_ ?_
  · rw [matrix_linear_iff_of_ideal_lem_22]
    refine ⟨sup_le (le_sup_of_le_left (ideal_le_lem_114 k P I))
      (le_sup_of_le_right (ideal_le_lem_114 k P J)), ?_⟩
    intro D hD x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    have h1 : D a ∈ IsIdealAbsIdealExistsPred k P I := matrix_linear_mem_of_ideal_lem_24 k P I D hD ha
    have h2 : D b ∈ IsIdealAbsIdealExistsPred k P J := matrix_linear_mem_of_ideal_lem_24 k P J D hD hb
    have h3 := Submodule.add_mem_sup h1 h2
    simpa using h3
  · exact sup_le (ideal_mono_le_lem_2 k P le_sup_left) (ideal_mono_le_lem_2 k P le_sup_right)

theorem matrix_linear_le_of_ideal_lem_22 {ι : Sort*} (P : Ideal S) (J : ι → Ideal S) :
    IsIdealAbsIdealExistsPred k P (⨆ i, J i) ≤ ⨆ i, IsIdealAbsIdealExistsPred k P (J i) := by
  rw [matrix_linear_iff_of_ideal_lem_22]
  refine ⟨iSup_mono fun i => ideal_le_lem_114 k P (J i), ?_⟩
  intro D hD x hx
  refine Submodule.iSup_induction
    (motive := fun z : S => D z ∈ ⨆ i, IsIdealAbsIdealExistsPred k P (J i)) J hx ?_ ?_ ?_
  · intro i y hy
    exact le_iSup (fun i => IsIdealAbsIdealExistsPred k P (J i)) i
      (matrix_linear_mem_of_ideal_lem_24 k P (J i) D hD hy)
  · simpa only [map_zero] using Submodule.zero_mem (⨆ i, IsIdealAbsIdealExistsPred k P (J i))
  · intro a b ha hb
    simpa only [map_add] using Submodule.add_mem (⨆ i, IsIdealAbsIdealExistsPred k P (J i)) ha hb

theorem matrix_linear_le_of_ideal_lem_62 (P J : Ideal S) :
    P * idealIdealDef_28 k J ≤ IsIdealAbsIdealExistsPred k P J := by
  refine Ideal.mul_le.mpr ?_
  intro p hp d hd
  have h_step_hyp_50860 : idealIdealDef_28 k J
      = J ⊔ Ideal.span {x : S | ∃ D : Derivation k S S, ∃ y ∈ J, D y = x} := rfl
  rw [h_step_hyp_50860] at hd
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hd
  clear hd h_step_hyp_50860
  rw [mul_add]
  refine Ideal.add_mem _ (ideal_le_lem_114 k P J (Ideal.mul_mem_left J p ha)) ?_
  clear ha
  induction hb using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨D, y, hy, rfl⟩ := hx
      have h2 := matrix_linear_mem_of_ideal_lem_24 k P J (p • D)
        (matrix_linear_mem_of_ideal_lem k P hp D) hy
      simpa [smul_eq_mul] using h2
  | zero => simp
  | add x y _ _ ihx ihy =>
      rw [mul_add]
      exact Ideal.add_mem _ ihx ihy
  | smul c x _ ihx =>
      rw [smul_eq_mul, ← mul_assoc, mul_comm p c, mul_assoc]
      exact Ideal.mul_mem_left _ c ihx

def idealAbsDef_10 (P : Ideal S) : ℕ → Ideal S → Ideal S
  | 0, J => J
  | r + 1, J => IsIdealAbsIdealExistsPred k P (idealAbsDef_10 P r J)

theorem ideal_eq_lem_488 (P J : Ideal S) : idealAbsDef_10 k P 0 J = J := rfl

theorem matrix_linear_eq_of_ideal_lem_18 (P : Ideal S) (r : ℕ) (J : Ideal S) :
    idealAbsDef_10 k P (r + 1) J = IsIdealAbsIdealExistsPred k P (idealAbsDef_10 k P r J) := rfl

theorem matrix_linear_eq_of_ideal_lem_64 (P J : Ideal S) :
    idealAbsDef_10 k P 1 J = IsIdealAbsIdealExistsPred k P J := rfl

theorem matrix_linear_eq_of_ideal_lem_90 (P : Ideal S) (r s : ℕ) (J : Ideal S) :
    idealAbsDef_10 k P (r + s) J =
      idealAbsDef_10 k P r (idealAbsDef_10 k P s J) := by
  induction r with
  | zero => rw [Nat.zero_add, ideal_eq_lem_488]
  | succ r ih => rw [Nat.succ_add, matrix_linear_eq_of_ideal_lem_18, matrix_linear_eq_of_ideal_lem_18, ih]

theorem matrix_linear_le_of_ideal_lem_2 (P : Ideal S) (r : ℕ) (J : Ideal S) :
    J ≤ idealAbsDef_10 k P r J := by
  induction r with
  | zero => exact (ideal_eq_lem_488 k P J).ge
  | succ r ih =>
      rw [matrix_linear_eq_of_ideal_lem_18]
      exact ih.trans (ideal_le_lem_114 k P _)

theorem ideal_mono_prop_lem_4 (P : Ideal S) (r : ℕ) :
    Monotone (idealAbsDef_10 k P r : Ideal S → Ideal S) := by
  induction r with
  | zero =>
      intro I J h
      rw [ideal_eq_lem_488, ideal_eq_lem_488]
      exact h
  | succ r ih =>
      intro I J h
      rw [matrix_linear_eq_of_ideal_lem_18, matrix_linear_eq_of_ideal_lem_18]
      exact ideal_mono_le_lem_2 k P (ih h)

theorem matrix_linear_le_of_ideal_lem_28 (P : Ideal S) {r r' : ℕ} (h : r ≤ r') (J : Ideal S) :
    idealAbsDef_10 k P r J ≤ idealAbsDef_10 k P r' J := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm r d, matrix_linear_eq_of_ideal_lem_90]
  exact matrix_linear_le_of_ideal_lem_2 k P d _

theorem matrix_linear_le_of_ideal_lem_38 (P : Ideal S) (r : ℕ) (J : Ideal S) :
    idealAbsDef_10 k P r J ≤ idealAbsDef_10 k P (r + 1) J := by
  rw [matrix_linear_eq_of_ideal_lem_18]
  exact ideal_le_lem_114 k P _

theorem ideal_eq_lem_422 (r : ℕ) (J : Ideal S) :
    idealAbsDef_10 k (⊤ : Ideal S) r J = idealAbsDef_12 k r J := by
  induction r with
  | zero => rw [ideal_eq_lem_488, schemes_curves_eq_of_ideal_lem_372]
  | succ r ih =>
      rw [matrix_linear_eq_of_ideal_lem_18, schemes_curves_eq_of_ideal_lem_148, ih, ideal_eq_lem_286]

theorem matrix_linear_le_of_ideal_lem_54 (P : Ideal S) (r : ℕ) (J : Ideal S) :
    idealAbsDef_10 k P r J ≤ idealAbsDef_12 k r J := by
  induction r with
  | zero => rw [ideal_eq_lem_488, schemes_curves_eq_of_ideal_lem_372]
  | succ r ih =>
      rw [matrix_linear_eq_of_ideal_lem_18, schemes_curves_eq_of_ideal_lem_148]
      exact (matrix_linear_le_of_ideal_lem_70 k P _).trans (ideal_mono_prop_lem k ih)

theorem matrix_linear_le_of_ideal_lem_36 {ι : Sort*} (P : Ideal S) (r : ℕ) (J : ι → Ideal S) :
    idealAbsDef_10 k P r (⨆ i, J i) ≤ ⨆ i, idealAbsDef_10 k P r (J i) := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
      rw [matrix_linear_eq_of_ideal_lem_18]
      refine le_trans (ideal_mono_le_lem_2 k P ih) ?_
      refine le_trans (matrix_linear_le_of_ideal_lem_22 k P fun i => idealAbsDef_10 k P r (J i)) ?_
      exact iSup_mono fun i => le_of_eq (matrix_linear_eq_of_ideal_lem_18 k P r (J i)).symm

end SchemesCurvesNs936
