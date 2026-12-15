import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace SchemesCurvesNs936

namespace SchemesCurvesNs174

variable {X : Scheme.{u}}

private theorem schemes_curves_prop_lem_874 (s : SchemesCurvesNs174 X) {i : ℕ} (h : i ≤ i) :
    IsIso (s.ideal_prime_eq_zero_lem h) := by
  have he : (homOfLE h : i ⟶ i).op = 𝟙 (Opposite.op i) := rfl
  have coreArithmeticDef_2274 : s.ideal_prime_eq_zero_lem h = 𝟙 (s.IsAbsEqPred4 i) := by
    rw [SchemesCurvesNs174.schemes_curves_eq_lem_2892, he]
    exact s.tower.map_id (Opposite.op i)
  rw [coreArithmeticDef_2274]
  infer_instance

theorem schemes_curves_prop_lem_898 (s : SchemesCurvesNs174 X) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ s.length) (h : ∀ i, a ≤ i → i < b → s.center i = ⊤) :
    IsIso (s.ideal_prime_eq_zero_lem hab) := by
  revert hb h
  induction b, hab using Nat.le_induction with
  | base =>
    intro _ _
    exact schemes_curves_prop_lem_874 s _
  | succ b hab ih =>
    intro hb h
    have hbl : b ≤ s.length := le_trans (Nat.le_succ b) hb
    have hlt : b < s.length := lt_of_lt_of_le (Nat.lt_succ_self b) hb
    have prop_fld_860 : s.center b = ⊤ := h b hab (Nat.lt_succ_self b)
    have : IsIso (s.ideal_prime_eq_zero_lem hab) :=
      ih hbl fun i hi hib => h i hi (Nat.lt_succ_of_lt hib)
    have hB : SchemesCurvesNs742 (s.schemesCurvesDef_78 b) (s.center b) := s.schemes_curves_prop_lem_1402 b hlt
    rw [prop_fld_860] at hB
    have : IsIso (s.ideal_prime_eq_zero_lem (Nat.le_succ b)) := by
      have h4 := hB.schemes_curves_prop_of_ideal_scheme_lem_276
      rw [s.schemes_curves_eq_lem_2434 b] at h4
      exact h4
    have h3 : IsIso (s.ideal_prime_eq_zero_lem (Nat.le_succ b) ≫ s.ideal_prime_eq_zero_lem hab) := inferInstance
    rw [s.schemes_curves_eq_lem_2442 hab (Nat.le_succ b)] at h3
    exact h3

theorem schemes_curves_exists_lem_286 (s : SchemesCurvesNs174 X) (a : ℕ) :
    ∃ i, a ≤ i ∧ (s.center i ≠ ⊤ ∨ s.length ≤ i) :=
  ⟨max a s.length, le_max_left _ _, Or.inr (le_max_right _ _)⟩

noncomputable def IsSchemesCurvesNePred (s : SchemesCurvesNs174 X) (a : ℕ) : ℕ :=
  @Nat.find _ (fun _ => Classical.propDecidable _) (s.schemes_curves_exists_lem_286 a)

theorem schemes_curves_ne_lem_14 (s : SchemesCurvesNs174 X) (a : ℕ) :
    a ≤ s.IsSchemesCurvesNePred a ∧ (s.center (s.IsSchemesCurvesNePred a) ≠ ⊤ ∨ s.length ≤ s.IsSchemesCurvesNePred a) :=
  @Nat.find_spec _ (fun _ => Classical.propDecidable _) (s.schemes_curves_exists_lem_286 a)

theorem schemes_curves_ne_lem_46 (s : SchemesCurvesNs174 X) (a : ℕ) : a ≤ s.IsSchemesCurvesNePred a :=
  (s.schemes_curves_ne_lem_14 a).1

theorem schemes_curves_ne_lem_26 (s : SchemesCurvesNs174 X) (a : ℕ) :
    s.center (s.IsSchemesCurvesNePred a) ≠ ⊤ ∨ s.length ≤ s.IsSchemesCurvesNePred a :=
  (s.schemes_curves_ne_lem_14 a).2

theorem schemes_curves_le_lem_310 (s : SchemesCurvesNs174 X) {a i : ℕ} (hi : a ≤ i)
    (h : s.center i ≠ ⊤ ∨ s.length ≤ i) : s.IsSchemesCurvesNePred a ≤ i :=
  @Nat.find_min' _ (fun _ => Classical.propDecidable _) (s.schemes_curves_exists_lem_286 a) i ⟨hi, h⟩

theorem schemes_curves_le_lem_378 (s : SchemesCurvesNs174 X) {a : ℕ} (h : a ≤ s.length) :
    s.IsSchemesCurvesNePred a ≤ s.length :=
  s.schemes_curves_le_lem_310 h (Or.inr le_rfl)

theorem schemes_curves_eq_lem_1234 (s : SchemesCurvesNs174 X) {a i : ℕ} (hai : a ≤ i)
    (h : i < s.IsSchemesCurvesNePred a) : s.center i = ⊤ := by
  by_contra hc
  exact absurd (s.schemes_curves_le_lem_310 hai (Or.inl hc)) (not_le.mpr h)

noncomputable def schemesCurvesDef_652 (s : SchemesCurvesNs174 X) (j : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (s.IsSchemesCurvesNePred 0) (fun _ ih => s.IsSchemesCurvesNePred (ih + 1)) j

@[simp] theorem schemes_curves_eq_lem_1084 (s : SchemesCurvesNs174 X) : s.schemesCurvesDef_652 0 = s.IsSchemesCurvesNePred 0 := rfl

@[simp] theorem schemes_curves_eq_lem_1786 (s : SchemesCurvesNs174 X) (j : ℕ) :
    s.schemesCurvesDef_652 (j + 1) = s.IsSchemesCurvesNePred (s.schemesCurvesDef_652 j + 1) := rfl

theorem schemes_curves_lt_lem_8 (s : SchemesCurvesNs174 X) (j : ℕ) : s.schemesCurvesDef_652 j < s.schemesCurvesDef_652 (j + 1) := by
  have h := s.schemes_curves_ne_lem_46 (s.schemesCurvesDef_652 j + 1)
  rw [schemes_curves_eq_lem_1786]
  exact h

theorem schemes_curves_le_lem_294 (s : SchemesCurvesNs174 X) (j : ℕ) :
    s.schemesCurvesDef_652 j + 1 ≤ s.schemesCurvesDef_652 (j + 1) :=
  s.schemes_curves_lt_lem_8 j

theorem mono_eq_lem_38 (s : SchemesCurvesNs174 X) : StrictMono s.schemesCurvesDef_652 :=
  strictMono_nat_of_lt_succ s.schemes_curves_lt_lem_8

theorem mono_le_lem_74 (s : SchemesCurvesNs174 X) : Monotone s.schemesCurvesDef_652 :=
  s.mono_eq_lem_38.monotone

theorem schemes_curves_ne_lem_2 (s : SchemesCurvesNs174 X) (j : ℕ) : j ≤ s.schemesCurvesDef_652 j :=
  s.mono_eq_lem_38.le_apply

theorem schemes_curves_ne_lem_16 (s : SchemesCurvesNs174 X) (j : ℕ) :
    s.center (s.schemesCurvesDef_652 j) ≠ ⊤ ∨ s.length ≤ s.schemesCurvesDef_652 j := by
  cases j with
  | zero => exact s.schemes_curves_ne_lem_26 0
  | succ j => exact s.schemes_curves_ne_lem_26 (s.schemesCurvesDef_652 j + 1)

theorem schemes_curves_eq_lem_1376 (s : SchemesCurvesNs174 X) {i : ℕ} (h : i < s.schemesCurvesDef_652 0) :
    s.center i = ⊤ :=
  s.schemes_curves_eq_lem_1234 (Nat.zero_le i) h

theorem schemes_curves_eq_lem_1884 (s : SchemesCurvesNs174 X) {i j : ℕ} (h1 : s.schemesCurvesDef_652 j < i)
    (h2 : i < s.schemesCurvesDef_652 (j + 1)) : s.center i = ⊤ :=
  s.schemes_curves_eq_lem_1234 h1 h2

theorem schemes_curves_exists_lem_16 (s : SchemesCurvesNs174 X) : ∃ j, s.length ≤ s.schemesCurvesDef_652 j :=
  ⟨s.length, s.schemes_curves_ne_lem_2 s.length⟩

noncomputable def IsSchemesCurvesLePred46 (s : SchemesCurvesNs174 X) : ℕ :=
  @Nat.find _ (fun _ => Classical.propDecidable _) s.schemes_curves_exists_lem_16

theorem schemes_curves_le_lem_198 (s : SchemesCurvesNs174 X) :
    s.length ≤ s.schemesCurvesDef_652 s.IsSchemesCurvesLePred46 :=
  @Nat.find_spec _ (fun _ => Classical.propDecidable _) s.schemes_curves_exists_lem_16

private theorem schemes_curves_le_lem_384 (s : SchemesCurvesNs174 X) (j : ℕ)
    (h : ∀ i, i < j → s.schemesCurvesDef_652 i < s.length) : s.schemesCurvesDef_652 j ≤ s.length := by
  cases j with
  | zero =>
      show s.IsSchemesCurvesNePred 0 ≤ s.length
      exact s.schemes_curves_le_lem_378 (Nat.zero_le _)
  | succ j =>
      have hj : s.schemesCurvesDef_652 j < s.length := h j (Nat.lt_succ_self j)
      show s.IsSchemesCurvesNePred (s.schemesCurvesDef_652 j + 1) ≤ s.length
      exact s.schemes_curves_le_lem_378 hj

theorem schemes_curves_eq_lem_1168 (s : SchemesCurvesNs174 X) : s.schemesCurvesDef_652 s.IsSchemesCurvesLePred46 = s.length := by
  refine le_antisymm (schemes_curves_le_lem_384 s s.IsSchemesCurvesLePred46 ?_)
    s.schemes_curves_le_lem_198
  intro i hi
  have artin_galois_exists_of_submodule_matrix_lem := @Nat.find_min _ (fun _ => Classical.propDecidable _)
    s.schemes_curves_exists_lem_16 i hi
  exact not_le.mp artin_galois_exists_of_submodule_matrix_lem

theorem schemes_curves_lt_lem_88 (s : SchemesCurvesNs174 X) {j : ℕ} (h : j < s.IsSchemesCurvesLePred46) :
    s.schemesCurvesDef_652 j < s.length := by
  have h' : ¬ (s.length ≤ s.schemesCurvesDef_652 j) :=
    @Nat.find_min _ (fun _ => Classical.propDecidable _) s.schemes_curves_exists_lem_16 j h
  exact not_le.mp h'

theorem schemes_curves_le_lem_28 (s : SchemesCurvesNs174 X) {j : ℕ} (h : j ≤ s.IsSchemesCurvesLePred46) :
    s.schemesCurvesDef_652 j ≤ s.length := by
  cases j with
  | zero => exact s.schemes_curves_le_lem_378 (Nat.zero_le _)
  | succ i =>
    have hi : i < s.IsSchemesCurvesLePred46 := lt_of_lt_of_le (Nat.lt_succ_self i) h
    have hlt : s.schemesCurvesDef_652 i + 1 ≤ s.length := s.schemes_curves_lt_lem_88 hi
    exact s.schemes_curves_le_lem_378 hlt

theorem schemes_curves_ne_lem (s : SchemesCurvesNs174 X) {j : ℕ} (h : j < s.IsSchemesCurvesLePred46) :
    s.center (s.schemesCurvesDef_652 j) ≠ ⊤ := by
  rcases s.schemes_curves_ne_lem_16 j with hc | hc
  · exact hc
  · exact absurd hc (not_le.mpr (s.schemes_curves_lt_lem_88 h))

theorem schemes_curves_prop_lem_1094 (s : SchemesCurvesNs174 X) :
    IsIso (s.ideal_prime_eq_zero_lem (Nat.zero_le (s.schemesCurvesDef_652 0))) := by
  refine s.schemes_curves_prop_lem_898 (Nat.zero_le (s.schemesCurvesDef_652 0)) ?_ ?_
  · exact s.schemes_curves_le_lem_378 (Nat.zero_le _)
  · intro i _ hi
    exact s.schemes_curves_eq_lem_1376 hi

theorem schemes_curves_prop_lem_130 (s : SchemesCurvesNs174 X) {j : ℕ} (h : j < s.IsSchemesCurvesLePred46) :
    IsIso (s.ideal_prime_eq_zero_lem (s.schemes_curves_le_lem_294 j)) := by
  refine s.schemes_curves_prop_lem_898 (s.schemes_curves_le_lem_294 j)
    (s.schemes_curves_le_lem_28 (Nat.succ_le_of_lt h)) ?_
  intro i hi hib
  exact s.schemes_curves_eq_lem_1884 (Nat.lt_of_succ_le hi) hib

noncomputable def schemesCurvesDef_828 (s : SchemesCurvesNs174 X) : s.IsAbsEqPred4 (s.schemesCurvesDef_652 0) ≅ X :=
  haveI : IsIso (s.ideal_prime_eq_zero_lem (Nat.zero_le (s.schemesCurvesDef_652 0))) := s.schemes_curves_prop_lem_1094
  (asIso (s.ideal_prime_eq_zero_lem (Nat.zero_le (s.schemesCurvesDef_652 0)))).trans s.isoZero

theorem schemes_curves_eq_lem_644 (s : SchemesCurvesNs174 X) :
    s.schemesCurvesDef_828.hom = s.schemesCurvesDef_52 (s.schemesCurvesDef_652 0) := by
  rw [schemes_curves_eq_lem_2214]
  rfl

noncomputable def IsMonoSchemeLtPred (s : SchemesCurvesNs174 X) : ℕᵒᵖ ⥤ Scheme.{u} :=
  (Monotone.functor s.mono_le_lem_74).op ⋙ s.tower

private theorem schemes_curves_prop_lem_378 (s : SchemesCurvesNs174 X) (i : ℕ) (hi : i < s.IsSchemesCurvesLePred46) :
    SchemesCurvesNs742 (s.IsMonoSchemeLtPred.map (homOfLE (Nat.le_succ i)).op) (s.center (s.schemesCurvesDef_652 i)) := by
  have : IsIso (s.ideal_prime_eq_zero_lem (s.schemes_curves_le_lem_294 i)) := s.schemes_curves_prop_lem_130 hi
  have hB : SchemesCurvesNs742 (s.schemesCurvesDef_78 (s.schemesCurvesDef_652 i)) (s.center (s.schemesCurvesDef_652 i)) :=
    s.schemes_curves_prop_lem_1402 (s.schemesCurvesDef_652 i) (s.schemes_curves_lt_lem_88 hi)
  have hcomp := hB.schemes_curves_prop_of_scheme_lem_324 (asIso (s.ideal_prime_eq_zero_lem (s.schemes_curves_le_lem_294 i)))
  have heq : (asIso (s.ideal_prime_eq_zero_lem (s.schemes_curves_le_lem_294 i))).hom ≫ s.schemesCurvesDef_78 (s.schemesCurvesDef_652 i)
      = s.ideal_prime_eq_zero_lem (s.mono_le_lem_74 (Nat.le_succ i)) := by
    rw [SchemesCurvesNs174.schemes_curves_eq_lem_2434]
    exact s.schemes_curves_eq_lem_2442 (Nat.le_succ (s.schemesCurvesDef_652 i)) (s.schemes_curves_le_lem_294 i)
  rw [heq] at hcomp
  show SchemesCurvesNs742 (s.ideal_prime_eq_zero_lem (s.mono_le_lem_74 (Nat.le_succ i))) (s.center (s.schemesCurvesDef_652 i))
  exact hcomp

noncomputable def schemesCurvesDef_272 (s : SchemesCurvesNs174 X) : SchemesCurvesNs174 X where
  length := s.IsSchemesCurvesLePred46
  tower := s.IsMonoSchemeLtPred
  isoZero := s.schemesCurvesDef_828
  center := fun j => s.center (s.schemesCurvesDef_652 j)
  prop_fld_1030 := s.schemes_curves_prop_lem_378

@[simp] theorem schemes_curves_eq_lem_620 (s : SchemesCurvesNs174 X) : s.schemesCurvesDef_272.length = s.IsSchemesCurvesLePred46 := rfl

@[simp] theorem schemes_curves_eq_lem_1676 (s : SchemesCurvesNs174 X) (j : ℕ) :
    s.schemesCurvesDef_272.IsAbsEqPred4 j = s.IsAbsEqPred4 (s.schemesCurvesDef_652 j) := rfl

@[simp] theorem schemes_curves_eq_lem_2184 (s : SchemesCurvesNs174 X) (j : ℕ) :
    s.schemesCurvesDef_272.center j = s.center (s.schemesCurvesDef_652 j) := rfl

theorem schemes_curves_le_lem_228 (s : SchemesCurvesNs174 X) : s.schemesCurvesDef_272.isoZero = s.schemesCurvesDef_828 := rfl

theorem schemes_curves_eq_lem_2172 (s : SchemesCurvesNs174 X) {j j' : ℕ} (h : j ≤ j') :
    s.schemesCurvesDef_272.ideal_prime_eq_zero_lem h = s.ideal_prime_eq_zero_lem (s.mono_le_lem_74 h) := by
  rw [SchemesCurvesNs174.schemes_curves_eq_lem_2892, SchemesCurvesNs174.schemes_curves_eq_lem_2892]
  rfl

theorem schemes_curves_eq_lem_1712 (s : SchemesCurvesNs174 X) (j : ℕ) :
    s.schemesCurvesDef_272.schemesCurvesDef_78 j = s.ideal_prime_eq_zero_lem (s.mono_le_lem_74 (Nat.le_succ j)) := by
  rw [SchemesCurvesNs174.schemes_curves_eq_lem_2434, schemes_curves_eq_lem_2172]

theorem schemes_curves_ne_lem_44 (s : SchemesCurvesNs174 X) {j : ℕ} (h : j < s.schemesCurvesDef_272.length) :
    s.schemesCurvesDef_272.center j ≠ ⊤ := by
  exact s.schemes_curves_ne_lem h

theorem schemes_curves_eq_lem_2524 (s : SchemesCurvesNs174 X) : s.schemesCurvesDef_272.top = s.top :=
  congrArg s.IsAbsEqPred4 s.schemes_curves_eq_lem_1168

private theorem schemes_curves_eq_lem_1190 (s : SchemesCurvesNs174 X) {a b : ℕ} (h : a = b) :
    s.schemesCurvesDef_52 a = eqToHom (congrArg s.IsAbsEqPred4 h) ≫ s.schemesCurvesDef_52 b := by
  subst h
  simp

theorem schemes_curves_eq_lem_3958 (s : SchemesCurvesNs174 X) (j : ℕ) :
    s.schemesCurvesDef_272.schemesCurvesDef_52 j = s.schemesCurvesDef_52 (s.schemesCurvesDef_652 j) := by
  have h0 : s.schemesCurvesDef_272.isoZero.hom = s.schemesCurvesDef_52 (s.schemesCurvesDef_652 0) := s.schemes_curves_eq_lem_644
  rw [schemes_curves_eq_lem_2214, schemes_curves_eq_lem_2172, h0]
  exact s.schemes_curves_eq_lem_1100 _

theorem schemes_curves_eq_lem_1222 (s : SchemesCurvesNs174 X) :
    s.schemesCurvesDef_272.schemesCurvesDef_12 = eqToHom s.schemes_curves_eq_lem_2524 ≫ s.schemesCurvesDef_12 := by
  have h0 : s.schemesCurvesDef_272.isoZero.hom = s.schemesCurvesDef_52 (s.schemesCurvesDef_652 0) := s.schemes_curves_eq_lem_644
  have h1 : s.schemesCurvesDef_272.schemesCurvesDef_12 = s.schemesCurvesDef_52 (s.schemesCurvesDef_652 s.schemesCurvesDef_272.length) := by
    rw [scheme_le_lem_6, schemes_curves_eq_lem_2214, schemes_curves_eq_lem_2172, h0]
    exact s.schemes_curves_eq_lem_1100 _
  rw [h1, scheme_le_lem_6]
  exact schemes_curves_eq_lem_1190 s s.schemes_curves_eq_lem_1168

theorem schemes_curves_eq_lem_3536 (s : SchemesCurvesNs174 X) :
    s.schemesCurvesDef_272.schemesCurvesDef_12 = s.schemesCurvesDef_52 (s.schemesCurvesDef_652 s.IsSchemesCurvesLePred46) := by
  rw [scheme_le_lem_6]
  exact s.schemes_curves_eq_lem_3958 _

theorem schemes_curves_eq_lem_2962 (s : SchemesCurvesNs174 X) :
    eqToHom s.schemes_curves_eq_lem_2524.symm ≫ s.schemesCurvesDef_272.schemesCurvesDef_12 = s.schemesCurvesDef_12 := by
  rw [schemes_curves_eq_lem_1222, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

theorem schemes_curves_prop_lem_1588 (s : SchemesCurvesNs174 X) {S : Set X} (h : s.IsSuppSchemeLtPred4 S) :
    s.schemesCurvesDef_272.IsSuppSchemeLtPred4 S := by
  intro j hj x hx
  have hx' : x ∈ (s.center (s.schemesCurvesDef_652 j)).support := hx
  have h2 := h (s.schemesCurvesDef_652 j) (s.schemes_curves_lt_lem_88 hj) x hx'
  rw [schemes_curves_eq_lem_3958]
  exact h2

end SchemesCurvesNs174

end SchemesCurvesNs936
