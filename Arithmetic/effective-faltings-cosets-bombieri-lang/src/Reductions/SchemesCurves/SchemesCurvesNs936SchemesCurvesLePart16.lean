import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_le_of_scheme_lem_14 {X' : Scheme.{u}} {s' s'' : SchemesCurvesNs174 X'}
    (ε : ∀ i : ℕ, i ≤ s'.length → (s'.IsAbsEqPred4 i ≅ s''.IsAbsEqPred4 i))
    (h0 : (ε 0 (Nat.zero_le _)).hom ≫ s''.isoZero.hom = s'.isoZero.hom)
    (hst : ∀ i : ℕ, ∀ hi : i < s'.length,
      (ε (i + 1) hi).hom ≫ s''.schemesCurvesDef_78 i = s'.schemesCurvesDef_78 i ≫ (ε i hi.le).hom) :
    ∀ i : ℕ, ∀ hi : i ≤ s'.length, (ε i hi).hom ≫ s''.schemesCurvesDef_52 i = s'.schemesCurvesDef_52 i := by
  intro i
  induction i with
  | zero =>
    intro hi
    rw [s''.schemes_curves_eq_lem_120, s'.schemes_curves_eq_lem_120]
    exact h0
  | succ n ih =>
    intro hi
    rw [s''.schemes_curves_eq_lem_3602 n, s'.schemes_curves_eq_lem_3602 n, ← Category.assoc,
      hst n hi, Category.assoc, ih (Nat.le_of_succ_le hi)]

private def schemeDef_140 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : SchemesCurvesNs174 X) {a b : ℕ}
    (h : a = b) :
    Limits.pullback φ (s.schemesCurvesDef_52 a) ≅ Limits.pullback φ (s.schemesCurvesDef_52 b) :=
  eqToIso (by rw [h])

private theorem schemes_curves_eq_of_scheme_lem_1042 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : SchemesCurvesNs174 X)
    {a b : ℕ} (h : a = b) :
    (schemeDef_140 φ s h).hom ≫ Limits.pullback.fst φ (s.schemesCurvesDef_52 b)
      = Limits.pullback.fst φ (s.schemesCurvesDef_52 a) := by
  subst h
  simp [schemeDef_140]

private theorem schemes_curves_eq_of_scheme_lem_1066 {X X' : Scheme.{u}} (φ : X' ⟶ X)
    (s : SchemesCurvesNs174 X) {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (hab : a ≤ b) (hab' : a' ≤ b') :
    (schemeDef_140 φ s hb).hom ≫ s.schemeDef_2 φ hab'
      = s.schemeDef_2 φ hab ≫ (schemeDef_140 φ s ha).hom := by
  subst ha
  subst hb
  have hpr : hab = hab' := rfl
  subst hpr
  simp [schemeDef_140]

private theorem schemes_curves_eq_of_scheme_lem_652 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : SchemesCurvesNs174 X) {a b : ℕ}
    (h : a = b) {W : Scheme.{u}} (g : W ⟶ Limits.pullback φ (s.schemesCurvesDef_52 a)) :
    (s.center b).comap (g ≫ (schemeDef_140 φ s h).hom ≫ Limits.pullback.snd φ (s.schemesCurvesDef_52 b))
      = (s.center a).comap (g ≫ Limits.pullback.snd φ (s.schemesCurvesDef_52 a)) := by
  subst h
  simp [schemeDef_140]

private theorem schemes_curves_le_lem_306 {n m L : ℕ} {r q : ℕ → ℕ} {P : ℕ → Prop}
    (norm_le_lem_480 : ∀ i j : ℕ, j ≤ n → i < j → r i < r j)
    (polynomial_rings_eq_lem_774 : ∀ i, i < m → q i < L)
    (norm_le_lem_540 : ∀ i j : ℕ, j ≤ m → i < j → q i < q j)
    (h_step_hyp_51420 : ∀ i, i < L → (P i ↔ ∃ j, j < n ∧ r j = i))
    (hq4 : ∀ i, i < L → (P i ↔ ∃ j, j < m ∧ q j = i)) :
    ∀ i, i < n → i < m → r i ≤ q i := by
  have main : ∀ k i : ℕ, i < k → i < n → i < m → r i ≤ q i := by
    intro k
    induction k with
    | zero => intro i hik; exact absurd hik (Nat.not_lt_zero i)
    | succ k ih =>
      intro i hik core_arithmetic_prop_lem_2620 core_arithmetic_eq_of_has_deriv_lem
      by_contra hcon
      push Not at hcon
      have h_ne_zero_hyp_30 : q i < L := polynomial_rings_eq_lem_774 i core_arithmetic_eq_of_has_deriv_lem
      obtain ⟨j, hjn, hj⟩ := (h_step_hyp_51420 (q i) h_ne_zero_hyp_30).mp ((hq4 (q i) h_ne_zero_hyp_30).mpr ⟨i, core_arithmetic_eq_of_has_deriv_lem, rfl⟩)
      have hji : j < i := by
        by_contra hc
        push Not at hc
        rcases Nat.eq_or_lt_of_le hc with h' | h'
        · rw [← h'] at hj
          omega
        · have hlt := norm_le_lem_480 i j hjn.le h'
          omega
      have h1 : r j ≤ q j := ih j (by omega) (by omega) (by omega)
      have h2 : q j < q i := norm_le_lem_540 j i core_arithmetic_eq_of_has_deriv_lem.le hji
      omega
  intro i core_arithmetic_prop_lem_2620 core_arithmetic_eq_of_has_deriv_lem
  exact main (i + 1) i (Nat.lt_succ_self i) core_arithmetic_prop_lem_2620 core_arithmetic_eq_of_has_deriv_lem

private theorem schemes_curves_le_lem_176 {n m L : ℕ} {r q : ℕ → ℕ} {P : ℕ → Prop}
    (hr1 : ∀ i, i < n → r i < L)
    (norm_le_lem_480 : ∀ i j : ℕ, j ≤ n → i < j → r i < r j)
    (hrn : r n = L)
    (h_step_hyp_51420 : ∀ i, i < L → (P i ↔ ∃ j, j < n ∧ r j = i))
    (polynomial_rings_eq_lem_774 : ∀ i, i < m → q i < L)
    (norm_le_lem_540 : ∀ i j : ℕ, j ≤ m → i < j → q i < q j)
    (hqm : q m = L)
    (hq4 : ∀ i, i < L → (P i ↔ ∃ j, j < m ∧ q j = i)) :
    n = m ∧ ∀ i, i ≤ n → r i = q i := by
  have witt_subspace_le_of_fin_place_ideal_lem_2 := schemes_curves_le_lem_306 norm_le_lem_480 polynomial_rings_eq_lem_774 norm_le_lem_540 h_step_hyp_51420 hq4
  have matrix_linear_le_lem_2210 := schemes_curves_le_lem_306 norm_le_lem_540 hr1 norm_le_lem_480 hq4 h_step_hyp_51420
  have heq : ∀ i, i < n → i < m → r i = q i := fun i h1 h2 =>
    le_antisymm (witt_subspace_le_of_fin_place_ideal_lem_2 i h1 h2) (matrix_linear_le_lem_2210 i h2 h1)
  have hnm : n = m := by
    rcases lt_trichotomy n m with hlt | h_step_hyp_10236 | hgt
    · exfalso
      have matrix_linear_lt_lem_254 : q n < L := polynomial_rings_eq_lem_774 n hlt
      obtain ⟨j, hjn, hj⟩ := (h_step_hyp_51420 (q n) matrix_linear_lt_lem_254).mp ((hq4 (q n) matrix_linear_lt_lem_254).mpr ⟨n, hlt, rfl⟩)
      have ha : r j = q j := heq j hjn (hjn.trans hlt)
      have hb : q j < q n := norm_le_lem_540 j n hlt.le hjn
      omega
    · exact h_step_hyp_10236
    · exfalso
      have hrm : r m < L := hr1 m hgt
      obtain ⟨j, hjm, hj⟩ := (hq4 (r m) hrm).mp ((h_step_hyp_51420 (r m) hrm).mpr ⟨m, hgt, rfl⟩)
      have ha : r j = q j := heq j (hjm.trans hgt) hjm
      have hb : r j < r m := norm_le_lem_480 j m hgt.le hjm
      omega
  refine ⟨hnm, ?_⟩
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with h | h
  · rw [h, hrn, hnm, hqm]
  · exact heq i h (by omega)

namespace SchemesCurvesNs566

theorem core_arithmetic_prop_lem_14 {X X' : Scheme.{u}} {φ : X' ⟶ X} {s : SchemesCurvesNs174 X} {s' s'' : SchemesCurvesNs174 X'}
    (h : SchemesCurvesNs566 φ s' s) (e : s'.SchemesCurvesNs26 s'') : SchemesCurvesNs566 φ s'' s := by
  obtain ⟨r, E, hr1, norm_le_lem_480, h_le_hyp_5428, h_step_hyp_51420, hfst, h_step_hyp_11624, prop_fld_860⟩ := h
  obtain ⟨hlen, ε, h0, hst, hc⟩ := e
  have polynomial_rings_eq_lem_148 : ∀ i : ℕ, i ≤ s''.length → i ≤ s'.length := fun i hi => le_of_le_of_eq hi hlen.symm
  have h_step_hyp_48136 : ∀ i : ℕ, i < s''.length → i < s'.length := fun i hi => lt_of_lt_of_eq hi hlen.symm
  have hSM := schemes_curves_le_of_scheme_lem_14 ε h0 hst
  refine ⟨r, fun i hi => (ε i (polynomial_rings_eq_lem_148 i hi)).symm ≪≫ E i (polynomial_rings_eq_lem_148 i hi),
    fun i hi => hr1 i (h_step_hyp_48136 i hi), fun i j hj hij => norm_le_lem_480 i j (polynomial_rings_eq_lem_148 j hj) hij,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hlen]; exact h_le_hyp_5428
  · intro i hi
    rw [h_step_hyp_51420 i hi, hlen]
  · intro i hi
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, hfst i (polynomial_rings_eq_lem_148 i hi)]
    rw [← hSM i (polynomial_rings_eq_lem_148 i hi)]
    simp
  · intro i hi hr
    have h1 := h_step_hyp_11624 i (h_step_hyp_48136 i hi) hr
    have h2 := hst i (h_step_hyp_48136 i hi)
    have key : s''.schemesCurvesDef_78 i ≫ (ε i (polynomial_rings_eq_lem_148 i hi.le)).inv
        = (ε (i + 1) (h_step_hyp_48136 i hi)).inv ≫ s'.schemesCurvesDef_78 i := by
      rw [← Iso.cancel_iso_hom_left (ε (i + 1) (h_step_hyp_48136 i hi)), ← Category.assoc, h2]
      simp
    simp only [Iso.trans_hom, Iso.symm_hom]
    rw [← Category.assoc, key, Category.assoc, h1, Category.assoc]
  · intro i hi
    have h1 := prop_fld_860 i (h_step_hyp_48136 i hi)
    have h2 := hc i (h_step_hyp_48136 i hi)
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [Scheme.IdealSheafData.comap_comp, ← h1, ← h2, ← Scheme.IdealSheafData.comap_comp,
      Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]

theorem absDef_28 {X X' : Scheme.{u}} {φ : X' ⟶ X} {s : SchemesCurvesNs174 X} {s' s'' : SchemesCurvesNs174 X'}
    (h : SchemesCurvesNs566 φ s' s) (h' : SchemesCurvesNs566 φ s'' s) : s'.SchemesCurvesNs26 s'' := by
  obtain ⟨r, E, hr1, norm_le_lem_480, h_le_hyp_5428, h_step_hyp_51420, hfst, h_step_hyp_11624, prop_fld_860⟩ := h
  obtain ⟨q, G, polynomial_rings_eq_lem_774, norm_le_lem_540, hq3, hq4, h_step_hyp_63024, matrix_linear_exists_lem_1490, h_step_hyp_45168⟩ := h'
  obtain ⟨hnm, core_arithmetic_eq_lem_7230⟩ := schemes_curves_le_lem_176 hr1 norm_le_lem_480 h_le_hyp_5428 h_step_hyp_51420 polynomial_rings_eq_lem_774 norm_le_lem_540 hq3 hq4
  refine ⟨hnm, fun i hi => E i hi ≪≫ schemeDef_140 φ s (core_arithmetic_eq_lem_7230 i hi) ≪≫
    (G i (le_of_le_of_eq hi hnm)).symm, ?_, ?_, ?_⟩
  · have h_ne_zero_hyp_1506 : (G 0 (le_of_le_of_eq (Nat.zero_le _) hnm)).inv ≫ s''.schemesCurvesDef_52 0
        = Limits.pullback.fst φ (s.schemesCurvesDef_52 (q 0)) := by
      rw [← h_step_hyp_63024 0 (le_of_le_of_eq (Nat.zero_le _) hnm)]
      simp
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [← s''.schemes_curves_eq_lem_120, h_ne_zero_hyp_1506, schemes_curves_eq_of_scheme_lem_1042, hfst 0 (Nat.zero_le _),
      s'.schemes_curves_eq_lem_120]
  · intro i hi
    have hr : r i ≤ r (i + 1) := (norm_le_lem_480 i (i + 1) hi (Nat.lt_succ_self i)).le
    have hq' : q i ≤ q (i + 1) :=
      (norm_le_lem_540 i (i + 1) (le_of_le_of_eq hi hnm) (Nat.lt_succ_self i)).le
    have h1 := h_step_hyp_11624 i hi hr
    have h2 := matrix_linear_exists_lem_1490 i (lt_of_lt_of_eq hi hnm) hq'
    have h_matrix_eq_hyp : (G (i + 1) (le_of_le_of_eq hi hnm)).inv ≫ s''.schemesCurvesDef_78 i
        = s.schemeDef_2 φ hq' ≫ (G i (le_of_le_of_eq (Nat.le_of_succ_le hi) hnm)).inv := by
      rw [← Iso.cancel_iso_hom_left (G (i + 1) (le_of_le_of_eq hi hnm)), ← Category.assoc,
        Iso.hom_inv_id, Category.id_comp, ← Category.assoc, ← h2]
      simp
    have hL2 := schemes_curves_eq_of_scheme_lem_1066 φ s (core_arithmetic_eq_lem_7230 i (Nat.le_of_succ_le hi))
      (core_arithmetic_eq_lem_7230 (i + 1) hi) hr hq'
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, h_matrix_eq_hyp]
    rw [reassoc_of% h1, reassoc_of% hL2]
  · intro i hi
    have h1 := prop_fld_860 i hi
    have h2 := h_step_hyp_45168 i (lt_of_lt_of_eq hi hnm)
    simp only [Iso.trans_hom, Iso.symm_hom]
    rw [h2, h1, ← Scheme.IdealSheafData.comap_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact schemes_curves_eq_of_scheme_lem_652 φ s (core_arithmetic_eq_lem_7230 i (Nat.le_of_succ_le hi)) _

end SchemesCurvesNs566

end SchemesCurvesNs936
