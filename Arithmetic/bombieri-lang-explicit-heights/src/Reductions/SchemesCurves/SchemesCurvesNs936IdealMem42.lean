import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart10
import Reductions.MatrixLinear.SchemesCurvesNs936SubmoduleIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart18

namespace SchemesCurvesNs936

namespace SchemesCurvesNs228

variable (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S]
  [Algebra (MvPolynomial ι k) S] [Algebra k S] [IsScalarTower k (MvPolynomial ι k) S]
  [Algebra.FormallyEtale (MvPolynomial ι k) S]

theorem ideal_mem_lem_42 (h : ι) :
    artinGaloisDef_50 k ι S h • schemesCurvesDef_188 k ι S h ∈
      submoduleIdealDef k (Ideal.span ({artinGaloisDef_50 k ι S h} : Set S)) :=
  matrix_linear_mem_of_ideal_lem k (Ideal.span ({artinGaloisDef_50 k ι S h} : Set S))
    (Ideal.mem_span_singleton_self (artinGaloisDef_50 k ι S h)) (schemesCurvesDef_188 k ι S h)

theorem ideal_mem_lem_200 {i h : ι} (h_eq_hyp_6674 : i ≠ h) :
    schemesCurvesDef_188 k ι S i ∈ submoduleIdealDef k (Ideal.span ({artinGaloisDef_50 k ι S h} : Set S)) := by
  rw [ideal_iff_lem_66, schemes_curves_eq_zero_lem_90 k ι S i h h_eq_hyp_6674]
  exact Submodule.zero_mem _

theorem ideal_mem_lem_232 (h : ι) (J : Ideal S) {g : S} (hg : g ∈ J) :
    artinGaloisDef_50 k ι S h * schemesCurvesDef_188 k ι S h g ∈
      IsIdealAbsIdealExistsPred k (Ideal.span ({artinGaloisDef_50 k ι S h} : Set S)) J := by
  have hmem := matrix_linear_mem_of_ideal_lem_24 k (Ideal.span ({artinGaloisDef_50 k ι S h} : Set S)) J
    (artinGaloisDef_50 k ι S h • schemesCurvesDef_188 k ι S h)
    (ideal_mem_lem_42 k ι S h) hg
  simpa [smul_eq_mul] using hmem

theorem ideal_mem_lem_76 {i h : ι} (h_eq_hyp_6674 : i ≠ h) (J : Ideal S) {g : S}
    (hg : g ∈ J) :
    schemesCurvesDef_188 k ι S i g ∈ IsIdealAbsIdealExistsPred k (Ideal.span ({artinGaloisDef_50 k ι S h} : Set S)) J :=
  matrix_linear_mem_of_ideal_lem_24 k (Ideal.span ({artinGaloisDef_50 k ι S h} : Set S)) J
    (schemesCurvesDef_188 k ι S i) (ideal_mem_lem_200 k ι S h_eq_hyp_6674) hg

def IsIdealAbsIdealExistsPred6 (h : ι) (J : Ideal S) : Ideal S :=
  J ⊔ Ideal.span {x : S | ∃ g ∈ J, schemesCurvesDef_188 k ι S h g = x}

private theorem ideal_abs_exists_lem_34 (h : ι) (J : Ideal S) :
    IsIdealAbsIdealExistsPred6 k ι S h J =
      J ⊔ Ideal.span {x : S | ∃ g ∈ J, schemesCurvesDef_188 k ι S h g = x} := rfl

theorem ideal_le_lem_38 (h : ι) (J : Ideal S) : J ≤ IsIdealAbsIdealExistsPred6 k ι S h J := by
  rw [ideal_abs_exists_lem_34]
  exact le_sup_left

theorem schemes_curves_mem_of_ideal_lem_12 (h : ι) (J : Ideal S) {g : S} (hg : g ∈ J) :
    schemesCurvesDef_188 k ι S h g ∈ IsIdealAbsIdealExistsPred6 k ι S h J := by
  rw [ideal_abs_exists_lem_34]
  exact Submodule.mem_sup_right (Ideal.subset_span ⟨g, hg, rfl⟩)

theorem schemes_curves_iff_of_ideal_lem_24 (h : ι) (J K : Ideal S) :
    IsIdealAbsIdealExistsPred6 k ι S h J ≤ K ↔ J ≤ K ∧ ∀ g ∈ J, schemesCurvesDef_188 k ι S h g ∈ K := by
  rw [ideal_abs_exists_lem_34, sup_le_iff, Ideal.span_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun g hg => h2 ⟨g, hg, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro x hx
    obtain ⟨g, hg, rfl⟩ := hx
    exact h2 g hg

theorem schemes_curves_le_of_ideal_lem_118 (h : ι) {J K : Ideal S} (hJK : J ≤ K)
    (hD : ∀ g ∈ J, schemesCurvesDef_188 k ι S h g ∈ K) : IsIdealAbsIdealExistsPred6 k ι S h J ≤ K :=
  (schemes_curves_iff_of_ideal_lem_24 k ι S h J K).mpr ⟨hJK, hD⟩

theorem ideal_mono_le_lem (h : ι) : Monotone (IsIdealAbsIdealExistsPred6 k ι S h) := by
  intro I J hIJ
  rw [schemes_curves_iff_of_ideal_lem_24]
  refine ⟨hIJ.trans (ideal_le_lem_38 k ι S h J), fun g hg => ?_⟩
  exact schemes_curves_mem_of_ideal_lem_12 k ι S h J (hIJ hg)

theorem schemes_curves_le_of_ideal_lem_50 (h : ι) {I J : Ideal S} (hIJ : I ≤ J) :
    IsIdealAbsIdealExistsPred6 k ι S h I ≤ IsIdealAbsIdealExistsPred6 k ι S h J :=
  ideal_mono_le_lem k ι S h hIJ

theorem schemes_curves_le_of_ideal_lem_158 (h : ι) (J : Ideal S) :
    IsIdealAbsIdealExistsPred6 k ι S h J ≤ idealIdealDef_28 k J := by
  rw [schemes_curves_iff_of_ideal_lem_24]
  refine ⟨schemes_curves_le_of_ideal_lem_54 k J, fun g hg => ?_⟩
  exact schemes_curves_mem_of_ideal_lem_52 k J (schemesCurvesDef_188 k ι S h) hg

theorem schemes_curves_mem_of_ideal_lem_90 (h : ι) {G : Set S} {T : Ideal S}
    (h_step_hyp_14776 : Ideal.span G ≤ T) (hG : ∀ g ∈ G, schemesCurvesDef_188 k ι S h g ∈ T)
    {g : S} (hg : g ∈ Ideal.span G) : schemesCurvesDef_188 k ι S h g ∈ T :=
  schemes_curves_mem_of_ideal_lem_112 (schemesCurvesDef_188 k ι S h) h_step_hyp_14776 hG hg

def idealAbsDef_34 (h : ι) : ℕ → Ideal S → Ideal S
  | 0, J => J
  | l + 1, J => IsIdealAbsIdealExistsPred6 k ι S h (idealAbsDef_34 h l J)

theorem schemes_curves_eq_of_ideal_lem_6 (h : ι) (J : Ideal S) :
    idealAbsDef_34 k ι S h 0 J = J := rfl

theorem schemes_curves_eq_of_ideal_lem_240 (h : ι) (l : ℕ) (J : Ideal S) :
    idealAbsDef_34 k ι S h (l + 1) J =
      IsIdealAbsIdealExistsPred6 k ι S h (idealAbsDef_34 k ι S h l J) := rfl

theorem schemes_curves_eq_of_ideal_lem_362 (h : ι) (J : Ideal S) :
    idealAbsDef_34 k ι S h 1 J = IsIdealAbsIdealExistsPred6 k ι S h J := rfl

theorem schemes_curves_le_of_ideal_lem_92 (h : ι) (l : ℕ) (J : Ideal S) :
    J ≤ idealAbsDef_34 k ι S h l J := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
      rw [schemes_curves_eq_of_ideal_lem_240]
      exact ih.trans (ideal_le_lem_38 k ι S h _)

theorem mono_prop_lem_26 (h : ι) (l : ℕ) :
    Monotone (idealAbsDef_34 k ι S h l) := by
  induction l with
  | zero =>
      intro I J hIJ
      exact hIJ
  | succ l ih =>
      intro I J hIJ
      rw [schemes_curves_eq_of_ideal_lem_240, schemes_curves_eq_of_ideal_lem_240]
      exact ideal_mono_le_lem k ι S h (ih hIJ)

theorem schemes_curves_le_of_ideal_lem_42 (h : ι) (l : ℕ) (J : Ideal S) :
    idealAbsDef_34 k ι S h l J ≤ idealAbsDef_34 k ι S h (l + 1) J := by
  rw [schemes_curves_eq_of_ideal_lem_240]
  exact ideal_le_lem_38 k ι S h _

theorem schemes_curves_eq_of_ideal_lem_366 (h : ι) (l m : ℕ) (J : Ideal S) :
    idealAbsDef_34 k ι S h (l + m) J =
      idealAbsDef_34 k ι S h l (idealAbsDef_34 k ι S h m J) := by
  induction l with
  | zero => rw [Nat.zero_add, schemes_curves_eq_of_ideal_lem_6]
  | succ l ih =>
      rw [Nat.succ_add, schemes_curves_eq_of_ideal_lem_240, schemes_curves_eq_of_ideal_lem_240, ih]

theorem schemes_curves_le_of_ideal_lem_16 (h : ι) {l l' : ℕ} (hl : l ≤ l') (J : Ideal S) :
    idealAbsDef_34 k ι S h l J ≤ idealAbsDef_34 k ι S h l' J := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Nat.add_comm l d, schemes_curves_eq_of_ideal_lem_366]
  exact schemes_curves_le_of_ideal_lem_92 k ι S h d _

theorem schemes_curves_le_of_ideal_lem_82 (h : ι) (l : ℕ) (J : Ideal S) :
    idealAbsDef_34 k ι S h l J ≤ idealAbsDef_12 k l J := by
  induction l with
  | zero => rw [schemes_curves_eq_of_ideal_lem_6, schemes_curves_eq_of_ideal_lem_372]
  | succ l ih =>
      rw [schemes_curves_eq_of_ideal_lem_240, schemes_curves_eq_of_ideal_lem_148]
      exact (schemes_curves_le_of_ideal_lem_158 k ι S h _).trans (ideal_mono_prop_lem k ih)

private def schemesCurvesDef_424 (g : S) : Derivation k S S →+ S where
  toFun D := D g
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
  [Algebra.FormallyEtale (MvPolynomial ι k) S] in
private theorem sum_mem_lem_1330 (s : Finset ι) (f : ι → Derivation k S S) (g : S) :
    (∑ i ∈ s, f i) g = ∑ i ∈ s, f i g :=
  map_sum (schemesCurvesDef_424 k S g) f s

theorem sum_eq_lem_1922 [Fintype ι] (D : Derivation k S S) (g : S) :
    D g = ∑ i, D (artinGaloisDef_50 k ι S i) * schemesCurvesDef_188 k ι S i g := by
  have h1 : D g = (∑ i, D (artinGaloisDef_50 k ι S i) • schemesCurvesDef_188 k ι S i : Derivation k S S) g :=
    congrArg (fun E : Derivation k S S => E g) (schemes_curves_prop_of_sum_lem_6 k ι S D)
  have h2 : (∑ i, D (artinGaloisDef_50 k ι S i) • schemesCurvesDef_188 k ι S i : Derivation k S S) g
      = ∑ i, D (artinGaloisDef_50 k ι S i) * schemesCurvesDef_188 k ι S i g :=
    sum_mem_lem_1330 k ι S Finset.univ (fun i => D (artinGaloisDef_50 k ι S i) • schemesCurvesDef_188 k ι S i) g
  exact h1.trans h2

private theorem ideal_le_lem_120 [Fintype ι] (h : ι) (I : Ideal S) :
    idealIdealDef_28 k I ≤
      IsIdealAbsIdealExistsPred k (Ideal.span ({artinGaloisDef_50 k ι S h} : Set S)) I ⊔ IsIdealAbsIdealExistsPred6 k ι S h I := by
  rw [schemes_curves_mem_of_ideal_lem_114]
  refine ⟨(ideal_le_lem_114 k (Ideal.span ({artinGaloisDef_50 k ι S h} : Set S)) I).trans le_sup_left, ?_⟩
  intro D g hg
  rw [sum_eq_lem_1922 k ι S D g]
  refine Ideal.sum_mem _ ?_
  intro i _
  by_cases hi : i = h
  · rw [hi]
    exact Submodule.mem_sup_right
      (Ideal.mul_mem_left _ _ (schemes_curves_mem_of_ideal_lem_12 k ι S h I hg))
  · exact Submodule.mem_sup_left
      (Ideal.mul_mem_left _ _ (ideal_mem_lem_76 k ι S hi I hg))

private def idealIdealDef_12 (h : ι) (K : Ideal S) : Ideal S where
  carrier := {g : S | g ∈ K ∧ schemesCurvesDef_188 k ι S h g ∈ K}
  add_mem' := by
    intro a b ha hb
    obtain ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨Submodule.add_mem K polynomial_rings_lt_lem_106 hb1, ?_⟩
    rw [map_add]
    exact Submodule.add_mem K matrix_linear_eq_lem_2406 hb2
  zero_mem' := by
    refine ⟨Submodule.zero_mem K, ?_⟩
    rw [map_zero]
    exact Submodule.zero_mem K
  smul_mem' := by
    intro c x hx
    obtain ⟨hx1, hx2⟩ := hx
    refine ⟨Ideal.mul_mem_left K c hx1, ?_⟩
    have hl : schemesCurvesDef_188 k ι S h (c * x)
        = c * schemesCurvesDef_188 k ι S h x + x * schemesCurvesDef_188 k ι S h c := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    show schemesCurvesDef_188 k ι S h (c * x) ∈ K
    rw [hl]
    exact Submodule.add_mem K (Ideal.mul_mem_left K c hx2) (Ideal.mul_mem_right _ K hx1)

private theorem schemes_curves_iff_of_ideal_lem_28 (h : ι) (K : Ideal S) (g : S) :
    g ∈ idealIdealDef_12 k ι S h K ↔ g ∈ K ∧ schemesCurvesDef_188 k ι S h g ∈ K := Iff.rfl

private theorem ideal_le_lem_28 [Fintype ι] [DecidableEq ι] (h : ι) (I : Ideal S) :
    IsIdealAbsIdealExistsPred6 k ι S h
        (IsIdealAbsIdealExistsPred k (Ideal.span ({artinGaloisDef_50 k ι S h} : Set S)) I) ≤
      IsIdealAbsIdealExistsPred k (Ideal.span ({artinGaloisDef_50 k ι S h} : Set S)) (IsIdealAbsIdealExistsPred6 k ι S h I) := by
  have key : IsIdealAbsIdealExistsPred k (Ideal.span ({artinGaloisDef_50 k ι S h} : Set S)) I ≤
      idealIdealDef_12 k ι S h
        (IsIdealAbsIdealExistsPred k (Ideal.span ({artinGaloisDef_50 k ι S h} : Set S))
          (IsIdealAbsIdealExistsPred6 k ι S h I)) := by
    rw [matrix_linear_iff_of_ideal_lem_22]
    constructor
    · intro g hg
      rw [schemes_curves_iff_of_ideal_lem_28]
      refine ⟨?_, ?_⟩
      · exact ideal_le_lem_114 k _ _ (ideal_le_lem_38 k ι S h I hg)
      · exact ideal_le_lem_114 k _ _ (schemes_curves_mem_of_ideal_lem_12 k ι S h I hg)
    · intro D hD y hy
      rw [schemes_curves_iff_of_ideal_lem_28]
      have h_submodule_mem_hyp_80 : D (artinGaloisDef_50 k ι S h) ∈ Ideal.span ({artinGaloisDef_50 k ι S h} : Set S) :=
        (ideal_iff_lem_66 k (artinGaloisDef_50 k ι S h) D).mp hD
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h_submodule_mem_hyp_80
      refine ⟨?_, ?_⟩
      · exact ideal_mono_le_lem_2 k _ (ideal_le_lem_38 k ι S h I)
          (matrix_linear_mem_of_ideal_lem_24 k _ I D hD hy)
      · rw [sum_eq_lem_1922 k ι S D y]
        rw [map_sum]
        refine Ideal.sum_mem _ ?_
        intro i _
        rw [Derivation.leibniz]
        refine Submodule.add_mem _ ?_ ?_
        · by_cases hi : i = h
          · rw [hi, smul_eq_mul, ← hc, mul_assoc]
            refine Ideal.mul_mem_left _ _ ?_
            exact ideal_mem_lem_232 k ι S h
              (IsIdealAbsIdealExistsPred6 k ι S h I)
              (schemes_curves_mem_of_ideal_lem_12 k ι S h I hy)
          · rw [smul_eq_mul, schemes_curves_eq_of_mvpoly_poly_lem_162 k ι S h i y]
            refine Ideal.mul_mem_left _ _ ?_
            exact ideal_mem_lem_76 k ι S hi
              (IsIdealAbsIdealExistsPred6 k ι S h I)
              (schemes_curves_mem_of_ideal_lem_12 k ι S h I hy)
        · by_cases hi : i = h
          · rw [hi, smul_eq_mul]
            refine Ideal.mul_mem_right _ _ ?_
            exact ideal_le_lem_114 k _ _ (schemes_curves_mem_of_ideal_lem_12 k ι S h I hy)
          · rw [smul_eq_mul]
            refine Ideal.mul_mem_right _ _ ?_
            exact ideal_mono_le_lem_2 k _ (ideal_le_lem_38 k ι S h I)
              (ideal_mem_lem_76 k ι S hi I hy)
  refine schemes_curves_le_of_ideal_lem_118 k ι S h ?_ ?_
  · intro g hg
    exact ((schemes_curves_iff_of_ideal_lem_28 k ι S h _ g).mp (key hg)).1
  · intro g hg
    exact ((schemes_curves_iff_of_ideal_lem_28 k ι S h _ g).mp (key hg)).2

private theorem ideal_le_lem_44 [Fintype ι] [DecidableEq ι] (h : ι) (m : ℕ)
    (I : Ideal S) :
    IsIdealAbsIdealExistsPred6 k ι S h
        (idealAbsDef_10 k (Ideal.span ({artinGaloisDef_50 k ι S h} : Set S)) m I) ≤
      idealAbsDef_10 k (Ideal.span ({artinGaloisDef_50 k ι S h} : Set S)) m
        (IsIdealAbsIdealExistsPred6 k ι S h I) := by
  induction m with
  | zero => exact le_of_eq (by simp only [ideal_eq_lem_488])
  | succ m ih =>
      rw [matrix_linear_eq_of_ideal_lem_18, matrix_linear_eq_of_ideal_lem_18]
      exact (ideal_le_lem_28 k ι S h _).trans (ideal_mono_le_lem_2 k _ ih)

theorem ideal_le_lem_122 [Fintype ι] [DecidableEq ι]
    (h : ι) (n : ℕ) (J : Ideal S) :
    idealAbsDef_12 k n J ≤
      ⨆ l, ⨆ _ : l ≤ n,
        idealAbsDef_10 k (Ideal.span ({artinGaloisDef_50 k ι S h} : Set S)) (n - l)
          (idealAbsDef_34 k ι S h l J) := by
  induction n with
  | zero =>
      rw [schemes_curves_eq_of_ideal_lem_372]
      exact le_iSup₂ (f := fun m (_ : m ≤ 0) =>
        idealAbsDef_10 k (Ideal.span ({artinGaloisDef_50 k ι S h} : Set S)) (0 - m)
          (idealAbsDef_34 k ι S h m J)) 0 le_rfl
  | succ n ih =>
      rw [schemes_curves_eq_of_ideal_lem_148]
      refine le_trans (ideal_mono_prop_lem k ih) ?_
      refine le_trans (schemes_curves_le_of_ideal_lem_124 k _) ?_
      refine iSup_le fun l => ?_
      refine le_trans (schemes_curves_le_of_ideal_lem_124 k _) ?_
      refine iSup_le fun hl => ?_
      refine le_trans (ideal_le_lem_120 k ι S h _) ?_
      refine sup_le ?_ ?_
      · rw [← matrix_linear_eq_of_ideal_lem_18, show n - l + 1 = n + 1 - l from by omega]
        exact le_iSup₂ (f := fun m (_ : m ≤ n + 1) =>
          idealAbsDef_10 k (Ideal.span ({artinGaloisDef_50 k ι S h} : Set S)) (n + 1 - m)
            (idealAbsDef_34 k ι S h m J)) l (by omega)
      · refine le_trans (ideal_le_lem_44 k ι S h (n - l) _) ?_
        rw [← schemes_curves_eq_of_ideal_lem_240, show n - l = n + 1 - (l + 1) from by omega]
        exact le_iSup₂ (f := fun m (_ : m ≤ n + 1) =>
          idealAbsDef_10 k (Ideal.span ({artinGaloisDef_50 k ι S h} : Set S)) (n + 1 - m)
            (idealAbsDef_34 k ι S h m J)) (l + 1) (by omega)

theorem ideal_submodule_abs_ne_lem [Fintype ι] (h : ι) :
    submoduleIdealDef k (Ideal.span ({artinGaloisDef_50 k ι S h} : Set S)) =
      Submodule.span S
        (insert (artinGaloisDef_50 k ι S h • schemesCurvesDef_188 k ι S h)
          ((fun i => schemesCurvesDef_188 k ι S i) '' {i : ι | i ≠ h})) := by
  refine le_antisymm ?_ ?_
  · intro D hD
    rw [ideal_iff_lem_66] at hD
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hD
    rw [schemes_curves_prop_of_sum_lem_6 k ι S D]
    refine Submodule.sum_mem _ ?_
    intro i _
    by_cases hi : i = h
    · rw [hi, ← hc, mul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩))
  · rw [Submodule.span_le]
    rintro D (rfl | ⟨i, hi, rfl⟩)
    · exact ideal_mem_lem_42 k ι S h
    · exact ideal_mem_lem_200 k ι S hi

theorem schemes_curves_ne_of_ideal_lem [Fintype ι] (h : ι) (J K : Ideal S) :
    IsIdealAbsIdealExistsPred k (Ideal.span ({artinGaloisDef_50 k ι S h} : Set S)) J ≤ K ↔
      J ≤ K ∧ (∀ g ∈ J, artinGaloisDef_50 k ι S h * schemesCurvesDef_188 k ι S h g ∈ K) ∧
        ∀ i : ι, i ≠ h → ∀ g ∈ J, schemesCurvesDef_188 k ι S i g ∈ K := by
  constructor
  · intro hle
    refine ⟨(ideal_le_lem_114 k (Ideal.span ({artinGaloisDef_50 k ι S h} : Set S)) J).trans hle, ?_, ?_⟩
    · intro g hg
      exact hle (ideal_mem_lem_232 k ι S h J hg)
    · intro i hi g hg
      exact hle (ideal_mem_lem_76 k ι S hi J hg)
  · rintro ⟨h1, h2, h3⟩
    rw [matrix_linear_iff_of_ideal_lem_22]
    refine ⟨h1, ?_⟩
    intro D hD g hg
    rw [ideal_iff_lem_66] at hD
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hD
    rw [sum_eq_lem_1922 k ι S D g]
    refine Ideal.sum_mem _ ?_
    intro i _
    by_cases hi : i = h
    · rw [hi, ← hc, mul_assoc]
      exact Ideal.mul_mem_left _ _ (h2 g hg)
    · exact Ideal.mul_mem_left _ _ (h3 i hi g hg)

theorem ideal_abs_exists_lem_16 [Fintype ι] (h : ι) (J : Ideal S) :
    IsIdealAbsIdealExistsPred k (Ideal.span ({artinGaloisDef_50 k ι S h} : Set S)) J =
      J ⊔ Ideal.span {x : S | ∃ g ∈ J, artinGaloisDef_50 k ι S h * schemesCurvesDef_188 k ι S h g = x} ⊔
        ⨆ i : {i : ι // i ≠ h}, Ideal.span {x : S | ∃ g ∈ J, schemesCurvesDef_188 k ι S i.1 g = x} := by
  refine le_antisymm ?_ ?_
  · rw [schemes_curves_ne_of_ideal_lem]
    refine ⟨?_, ?_, ?_⟩
    · exact le_sup_of_le_left le_sup_left
    · intro g hg
      exact Submodule.mem_sup_left (Submodule.mem_sup_right (Ideal.subset_span ⟨g, hg, rfl⟩))
    · intro i hi g hg
      refine Submodule.mem_sup_right ?_
      exact le_iSup (fun j : {j : ι // j ≠ h} =>
          Ideal.span {x : S | ∃ g ∈ J, schemesCurvesDef_188 k ι S j.1 g = x}) ⟨i, hi⟩
        (Ideal.subset_span ⟨g, hg, rfl⟩)
  · refine sup_le (sup_le (ideal_le_lem_114 k _ J) ?_) ?_
    · rw [Ideal.span_le]
      rintro x ⟨g, hg, rfl⟩
      exact ideal_mem_lem_232 k ι S h J hg
    · refine iSup_le ?_
      rintro ⟨i, hi⟩
      rw [Ideal.span_le]
      rintro x ⟨g, hg, rfl⟩
      exact ideal_mem_lem_76 k ι S hi J hg

theorem ideal_abs_exists_lem_22 [Fintype ι] (h : ι) (J : Ideal S) :
    IsIdealAbsIdealExistsPred k (Ideal.span ({artinGaloisDef_50 k ι S h} : Set S)) J =
      Ideal.span ((J : Set S) ∪
        {x : S | ∃ g ∈ J, artinGaloisDef_50 k ι S h * schemesCurvesDef_188 k ι S h g = x} ∪
        {x : S | ∃ i : ι, i ≠ h ∧ ∃ g ∈ J, schemesCurvesDef_188 k ι S i g = x}) := by
  refine le_antisymm ?_ ?_
  · rw [schemes_curves_ne_of_ideal_lem]
    refine ⟨?_, ?_, ?_⟩
    · intro g hg
      exact Ideal.subset_span (Or.inl (Or.inl hg))
    · intro g hg
      exact Ideal.subset_span (Or.inl (Or.inr ⟨g, hg, rfl⟩))
    · intro i hi g hg
      exact Ideal.subset_span (Or.inr ⟨i, hi, g, hg, rfl⟩)
  · rw [Ideal.span_le]
    rintro x ((hx | ⟨g, hg, rfl⟩) | ⟨i, hi, g, hg, rfl⟩)
    · exact ideal_le_lem_114 k (Ideal.span ({artinGaloisDef_50 k ι S h} : Set S)) J hx
    · exact ideal_mem_lem_232 k ι S h J hg
    · exact ideal_mem_lem_76 k ι S hi J hg

end SchemesCurvesNs228

end SchemesCurvesNs936
