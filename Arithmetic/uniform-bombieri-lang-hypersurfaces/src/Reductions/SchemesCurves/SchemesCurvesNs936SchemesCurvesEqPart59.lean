import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdeal74
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeEq
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal20
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs178
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart16
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

private theorem schemes_curves_eq_of_ideal_scheme_lem_452 {F : ℕ → Scheme.{u}} (K : ∀ i : ℕ, (F i).IdealSheafData)
    {a b : ℕ} (h : a = b) : (K b).comap (eqToHom (congrArg F h)) = K a := by
  subst h
  exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id _

private theorem schemes_curves_prop_of_scheme_lem_814 {A B C D : Scheme.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {h : B ⟶ D} {k : C ⟶ D} (sq : IsPullback f g h k) [AlgebraicGeometry.Smooth k] :
    AlgebraicGeometry.Smooth f :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth) sq.flip inferInstance

private theorem schemes_curves_prop_of_scheme_lem_276 {A B C D : Scheme.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {h : B ⟶ D} {k : C ⟶ D} (sq : IsPullback f g h k) [AlgebraicGeometry.Flat k] :
    AlgebraicGeometry.Flat f :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Flat) sq.flip inferInstance

private theorem schemes_curves_prop_of_scheme_lem_538 {P A C B : Scheme.{u}} (e : P ⟶ A) [IsIso e]
    (ψ : A ⟶ C) (h : C ⟶ B) (φ : A ⟶ B) (hψ : ψ ≫ h = φ)
    (huniq : ∀ (T : Scheme.{u}) (v : T ⟶ A) (u : T ⟶ C), u ≫ h = v ≫ φ → u = v ≫ ψ) :
    IsPullback (e ≫ ψ) e h φ := by
  have w : (e ≫ ψ) ≫ h = e ≫ φ := by rw [Category.assoc, hψ]
  refine IsPullback.of_isLimit' ⟨w⟩
    (Limits.PullbackCone.IsLimit.mk w (fun s => s.snd ≫ inv e) ?_ ?_ ?_)
  · intro s
    have h1 := huniq s.pt s.snd s.fst s.condition
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    exact h1.symm
  · intro s
    simp
  · intro s m _ matrix_linear_eq_zero_lem_508
    rw [← matrix_linear_eq_zero_lem_508]
    simp

private theorem scheme_eq_lem_280 {A B : Scheme.{u}} (φ : A ⟶ B) (c : SchemesCurvesNs174 B)
    (hinv : ∀ i : ℕ, i < c.length → ∀ ψ : A ⟶ c.IsAbsEqPred4 i,
      ψ ≫ c.schemesCurvesDef_52 i = φ → (c.center i).comap ψ = ⊤) :
    ∀ i : ℕ, i ≤ c.length → ∃ ψ : A ⟶ c.IsAbsEqPred4 i, ψ ≫ c.schemesCurvesDef_52 i = φ ∧
      ∀ (T : Scheme.{u}) (v : T ⟶ A) (u : T ⟶ c.IsAbsEqPred4 i), u ≫ c.schemesCurvesDef_52 i = v ≫ φ →
        u = v ≫ ψ := by
  intro i
  induction i with
  | zero =>
    intro _
    have : IsIso (c.schemesCurvesDef_52 0) := by
      rw [SchemesCurvesNs174.schemes_curves_eq_lem_120]
      infer_instance
    refine ⟨φ ≫ CategoryTheory.inv (c.schemesCurvesDef_52 0), by simp, ?_⟩
    intro T v u h
    rw [← Category.assoc, ← h]
    simp
  | succ m ih =>
    intro hm
    obtain ⟨ψ, hψ, hu⟩ := ih (Nat.le_of_lt hm)
    have h_lt_hyp_2150 : m < c.length := hm
    have htop : (c.center m).comap ψ = ⊤ := hinv m h_lt_hyp_2150 ψ hψ
    have hbl : SchemesCurvesNs742 (c.schemesCurvesDef_78 m) (c.center m) := c.schemes_curves_prop_lem_1402 m h_lt_hyp_2150
    have h_step_hyp_53988 : SchemesCurvesNs714 ((c.center m).comap ψ) := by
      rw [htop]
      exact ideal_prop_of_scheme_lem_4 _
    have h2 : c.schemesCurvesDef_78 m ≫ c.schemesCurvesDef_52 m = c.schemesCurvesDef_52 (m + 1) := by
      rw [SchemesCurvesNs174.schemes_curves_eq_lem_2434]
      exact c.schemes_curves_eq_lem_1100 _
    refine ⟨hbl.lift ψ h_step_hyp_53988, ?_, ?_⟩
    · have h1 : hbl.lift ψ h_step_hyp_53988 ≫ c.schemesCurvesDef_78 m = ψ := hbl.closed_eq_of_scheme_lem ψ h_step_hyp_53988
      rw [← h2, ← Category.assoc, h1, hψ]
    · intro T v u h
      have h_step_hyp_8128 : u ≫ c.schemesCurvesDef_78 m = v ≫ ψ := by
        refine hu T v (u ≫ c.schemesCurvesDef_78 m) ?_
        rw [Category.assoc, h2]
        exact h
      have h_step_hyp_5698 : SchemesCurvesNs714 ((c.center m).comap (v ≫ ψ)) := by
        rw [Scheme.IdealSheafData.comap_comp, htop]
        exact ideal_prop_of_scheme_lem_8 v
      refine hbl.inj_eq_of_mvpoly_poly_lem h_step_hyp_5698 h_step_hyp_8128 ?_
      rw [Category.assoc, hbl.closed_eq_of_scheme_lem ψ h_step_hyp_53988]

private theorem schemes_curves_prop_of_ideal_scheme_lem_170 {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : SchemesCurvesNs174 X'}
    {t : SchemesCurvesNs174 X} (c : SchemesCurvesNs654 φ t' t)
    (K : ∀ i : ℕ, (t.IsAbsEqPred4 i).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.IsAbsEqPred4 i))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = idealIdealSchemeDef_4 (t.schemesCurvesDef_78 i) (t.center i) (K i))
    (j : ℕ) (hj : j ≤ t'.length) (i : ℕ) (hi : i < c.idx j)
    (h_step_hyp_49642 : ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i)
    (L : (t'.IsAbsEqPred4 j).IdealSheafData)
    (h : L = (K i).comap (c.schemesCurvesDef_638 j hj i (le_of_lt hi))) :
    L = (K (i + 1)).comap (c.schemesCurvesDef_638 j hj (i + 1) hi) := by
  have hilt : i < t.length := lt_of_lt_of_le hi (c.schemes_curves_le_lem_156 j hj)
  have : AlgebraicGeometry.IsNoetherian (t.IsAbsEqPred4 (i + 1)) := hN (i + 1) hilt
  have h_exists_hyp_110 : ((t.center i).comap (t.schemesCurvesDef_78 i)).comap (c.schemesCurvesDef_638 j hj (i + 1) hi) = ⊤ := by
    rw [← Scheme.IdealSheafData.comap_comp, ← c.schemes_curves_eq_lem_2194 j hj i hi]
    exact c.schemes_curves_eq_lem_1244 j hj i hi h_step_hyp_49642
  rw [h, hrec i hilt,
    SchemesCurvesNs936.schemes_curves_eq_of_ideal_scheme_lem_792 (t.schemesCurvesDef_78 i) (t.center i) (K i)
      (c.schemesCurvesDef_638 j hj (i + 1) hi) h_exists_hyp_110,
    ← Scheme.IdealSheafData.comap_comp, ← c.schemes_curves_eq_lem_2194 j hj i hi]

private theorem schemes_curves_prop_of_ideal_scheme_lem_242 {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : SchemesCurvesNs174 X'}
    {t : SchemesCurvesNs174 X} (c : SchemesCurvesNs654 φ t' t)
    (K : ∀ i : ℕ, (t.IsAbsEqPred4 i).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.IsAbsEqPred4 i))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = idealIdealSchemeDef_4 (t.schemesCurvesDef_78 i) (t.center i) (K i))
    (j : ℕ) (hj : j ≤ t'.length) (L : (t'.IsAbsEqPred4 j).IdealSheafData) (i₀ : ℕ) (hi₀ : i₀ ≤ c.idx j)
    (h_step_hyp_49642 : ∀ i : ℕ, i₀ ≤ i → i < c.idx j → ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i)
    (h : L = (K i₀).comap (c.schemesCurvesDef_638 j hj i₀ hi₀)) :
    ∀ i : ℕ, i₀ ≤ i → ∀ hi : i ≤ c.idx j, L = (K i).comap (c.schemesCurvesDef_638 j hj i hi) := by
  intro i hii
  induction i, hii using Nat.le_induction with
  | base => intro _; exact h
  | succ p hp ih =>
    intro hi
    have h_lt_hyp_2224 : p < c.idx j := hi
    exact schemes_curves_prop_of_ideal_scheme_lem_170 c K hN hrec j hj p h_lt_hyp_2224 (h_step_hyp_49642 p hp h_lt_hyp_2224) L (ih (le_of_lt h_lt_hyp_2224))

private theorem schemes_curves_prop_of_ideal_scheme_lem_364 {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : SchemesCurvesNs174 X'}
    {t : SchemesCurvesNs174 X} (c : SchemesCurvesNs654 φ t' t) [AlgebraicGeometry.Flat φ]
    (K : ∀ i : ℕ, (t.IsAbsEqPred4 i).IdealSheafData) (K' : ∀ j : ℕ, (t'.IsAbsEqPred4 j).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.IsAbsEqPred4 i))
    (hN' : ∀ j : ℕ, j ≤ t'.length → AlgebraicGeometry.IsNoetherian (t'.IsAbsEqPred4 j))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = idealIdealSchemeDef_4 (t.schemesCurvesDef_78 i) (t.center i) (K i))
    (h_step_hyp_4952 : ∀ j : ℕ, j < t'.length →
      K' (j + 1) = idealIdealSchemeDef_4 (t'.schemesCurvesDef_78 j) (t'.center j) (K' j))
    (j : ℕ) (hj : j < t'.length)
    (h : K' j = (K (c.idx j)).comap (c.map j (le_of_lt hj))) :
    K' (j + 1) = (K (c.idx (j + 1))).comap (c.map (j + 1) hj) := by
  have h_lt_hyp_1326 : c.idx j < t.length := c.prop_fld_948 j hj
  have : AlgebraicGeometry.IsNoetherian (t.IsAbsEqPred4 (c.idx j + 1)) := hN (c.idx j + 1) h_lt_hyp_1326
  have : AlgebraicGeometry.IsNoetherian (t'.IsAbsEqPred4 (j + 1)) := hN' (j + 1) hj
  have : AlgebraicGeometry.Flat (c.map j (le_of_lt hj)) := c.matrix_linear_eq_of_matrix_lem_1364 j (le_of_lt hj)
  have hsq := c.schemes_curves_prop_lem_522 j hj
  have key := SchemesCurvesNs936.schemes_curves_eq_of_ideal_scheme_lem_794
    (t.schemesCurvesDef_78 (c.idx j)) (c.map j (le_of_lt hj)) (t'.schemesCurvesDef_78 j)
    (c.schemesCurvesDef_638 (j + 1) hj (c.idx j + 1) (c.prop_fld_1242 j hj)) hsq
    (t.center (c.idx j)) (K (c.idx j)) (t.schemes_curves_prop_lem_1402 (c.idx j) h_lt_hyp_1326)
  have e1 : K (c.idx j + 1)
      = idealIdealSchemeDef_4 (t.schemesCurvesDef_78 (c.idx j)) (t.center (c.idx j)) (K (c.idx j)) :=
    hrec (c.idx j) h_lt_hyp_1326
  have e2 : K' (j + 1)
      = (K (c.idx j + 1)).comap (c.schemesCurvesDef_638 (j + 1) hj (c.idx j + 1) (c.prop_fld_1242 j hj)) := by
    rw [h_step_hyp_4952 j hj, e1, key, h, c.prop_fld_154 j hj]
  have h_step_hyp_49642 : ∀ i : ℕ, c.idx j + 1 ≤ i → i < c.idx (j + 1) →
      ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i :=
    fun i h1 h2 => c.schemes_curves_ne_lem_74 j hj i h1 h2
  have hfin := schemes_curves_prop_of_ideal_scheme_lem_242 c K hN hrec (j + 1) hj (K' (j + 1)) (c.idx j + 1)
    (c.prop_fld_1242 j hj) h_step_hyp_49642 e2 (c.idx (j + 1)) (c.prop_fld_1242 j hj) le_rfl
  rw [c.schemes_curves_eq_lem_1226 (j + 1) hj] at hfin
  exact hfin

private theorem schemes_curves_prop_of_ideal_scheme_lem_306 {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : SchemesCurvesNs174 X'}
    {t : SchemesCurvesNs174 X} (c : SchemesCurvesNs654 φ t' t) [AlgebraicGeometry.Flat φ]
    (K : ∀ i : ℕ, (t.IsAbsEqPred4 i).IdealSheafData) (K' : ∀ j : ℕ, (t'.IsAbsEqPred4 j).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.IsAbsEqPred4 i))
    (hN' : ∀ j : ℕ, j ≤ t'.length → AlgebraicGeometry.IsNoetherian (t'.IsAbsEqPred4 j))
    (witt_subspace_eq_zero_lem_174 : K' 0 = (K 0).comap (c.schemesCurvesDef_638 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = idealIdealSchemeDef_4 (t.schemesCurvesDef_78 i) (t.center i) (K i))
    (h_step_hyp_4952 : ∀ j : ℕ, j < t'.length →
      K' (j + 1) = idealIdealSchemeDef_4 (t'.schemesCurvesDef_78 j) (t'.center j) (K' j)) :
    K' t'.length = (K t.length).comap c.schemesCurvesDef_12 := by
  have main : ∀ (j : ℕ) (hj : j ≤ t'.length), K' j = (K (c.idx j)).comap (c.map j hj) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h_step_hyp_49642 : ∀ i : ℕ, 0 ≤ i → i < c.idx 0 → ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i :=
        fun i _ h2 => c.schemes_curves_ne_lem_36 i h2
      have hfin := schemes_curves_prop_of_ideal_scheme_lem_242 c K hN hrec 0 hj (K' 0) 0 (Nat.zero_le _) h_step_hyp_49642 witt_subspace_eq_zero_lem_174
        (c.idx 0) (Nat.zero_le _) le_rfl
      rw [c.schemes_curves_eq_lem_1226 0 hj] at hfin
      exact hfin
    | succ m ih =>
      intro hj
      exact schemes_curves_prop_of_ideal_scheme_lem_364 c K K' hN hN' hrec h_step_hyp_4952 m hj (ih (Nat.le_of_lt hj))
  have IsTensorLiouvillePropPred10 := main t'.length le_rfl
  have h_step_hyp_21848 : c.schemesCurvesDef_12 = c.map t'.length le_rfl ≫ eqToHom (congrArg t.IsAbsEqPred4 c.val_fld_276) := rfl
  rw [IsTensorLiouvillePropPred10, h_step_hyp_21848, Scheme.IdealSheafData.comap_comp, schemes_curves_eq_of_ideal_scheme_lem_452]
  exact c.val_fld_276

namespace SchemesCurvesNs654

section h_step_hyp_17016

variable {X X' : Scheme.{u}} {φ : X' ⟶ X}

theorem schemes_curves_prop_lem_1602 {s' : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X} (c : SchemesCurvesNs654 φ s' s)
    [AlgebraicGeometry.Smooth φ] (j : ℕ) (hj : j ≤ s'.length) :
    AlgebraicGeometry.Smooth (c.map j hj) :=
  schemes_curves_prop_of_scheme_lem_814 (c.isPullback j hj)

theorem schemes_curves_prop_lem_36 {s' : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X} (c : SchemesCurvesNs654 φ s' s)
    [AlgebraicGeometry.Smooth φ] : AlgebraicGeometry.Smooth c.schemesCurvesDef_12 :=
  schemes_curves_prop_of_scheme_lem_814 c.schemes_curves_prop_lem_648

theorem schemes_curves_prop_lem_820 {s' : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X} (c : SchemesCurvesNs654 φ s' s)
    [AlgebraicGeometry.Flat φ] : AlgebraicGeometry.Flat c.schemesCurvesDef_12 :=
  schemes_curves_prop_of_scheme_lem_276 c.schemes_curves_prop_lem_648

end h_step_hyp_17016

section CoreArithmeticNs2162

variable {k k' : Type u} [Field k] [Field k']
variable {X Y : Scheme.{u}}
variable {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')}
variable {g : Y ⟶ X}
variable {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m : ℕ}
variable {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}

abbrev IsIdealPropPred24 {S : SchemesCurvesNs590 p I m E} {S' : SchemesCurvesNs590 q I' m E'}
    (c : SchemesCurvesNs654 g S'.toSchemesCurvesNs174 S.toSchemesCurvesNs174)
    (K : ∀ i : ℕ, (S.IsAbsEqPred4 i).IdealSheafData) (K' : ∀ j : ℕ, (S'.IsAbsEqPred4 j).IdealSheafData)
    (j : ℕ) (hj : j ≤ S'.length) (i : ℕ) (hi : i ≤ c.idx j) : Prop :=
  K' j = (K i).comap (c.schemesCurvesDef_638 j hj i hi)

theorem schemes_curves_prop_of_ideal_lem_206 {s : SchemesCurvesDataNs p I m E} {s' : SchemesCurvesDataNs q I' m E'}
    (d : SchemesCurvesNs654 g s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    [AlgebraicGeometry.Flat g]
    (K : ∀ i : ℕ, (s.obj i).IdealSheafData) (K' : ∀ j : ℕ, (s'.obj j).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j))
    (witt_subspace_eq_zero_lem_174 : K' 0 = (K 0).comap (d.schemesCurvesDef_638 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
    (hrec : ∀ i : ℕ, i < s.length →
      K (i + 1) = idealIdealSchemeDef_4 (s.map i) (s.center i) (K i))
    (h_step_hyp_4952 : ∀ j : ℕ, j < s'.length →
      K' (j + 1) = idealIdealSchemeDef_4 (s'.map j) (s'.center j) (K' j)) :
    K' s'.length = (K s.length).comap d.schemesCurvesDef_12 := by
  refine schemes_curves_prop_of_ideal_scheme_lem_306 d K K' ?_ ?_ witt_subspace_eq_zero_lem_174 ?_ ?_
  · intro i hi
    exact hN i hi
  · intro j hj
    exact hN' j hj
  · intro i hi
    rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2978, SchemesCurvesDataNs.schemes_curves_eq_lem_2120]
    exact hrec i hi
  · intro j hj
    rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2978, SchemesCurvesDataNs.schemes_curves_eq_lem_2120]
    exact h_step_hyp_4952 j hj

end CoreArithmeticNs2162

end SchemesCurvesNs654

theorem schemes_curves_prop_of_scheme_lem_260 {A B : Scheme.{u}} (φ : A ⟶ B)
    (n : SchemesCurvesNs174 A) (c : SchemesCurvesNs174 B) (hn : n.length = 0)
    (hinv : ∀ i : ℕ, i < c.length → ∀ ψ : A ⟶ c.IsAbsEqPred4 i,
      ψ ≫ c.schemesCurvesDef_52 i = φ → (c.center i).comap ψ = ⊤) :
    SchemesCurvesNs566 φ n c := by
  obtain ⟨ψ, hψ, huniq⟩ := scheme_eq_lem_280 φ c hinv c.length le_rfl
  have hlt : ∀ j : ℕ, ¬ j < n.length := by
    intro j hj
    rw [hn] at hj
    exact Nat.not_lt_zero j hj
  refine SchemesCurvesNs654.schemes_curves_prop_lem_64
    { idx := fun _ => c.length
      map := fun j _ => n.schemesCurvesDef_52 j ≫ ψ
      val_fld_276 := rfl
      prop_fld_948 := fun j hj => absurd hj (hlt j)
      prop_fld_1242 := fun j hj => absurd hj (hlt j)
      isPullback := ?_
      step := fun j hj => absurd hj (hlt j)
      prop_fld_154 := fun j hj => absurd hj (hlt j)
      schemes_curves_ne_of_scheme_lem_2 := fun j hj => absurd hj (hlt j)
      omitted := ?_ }
  · intro j hj
    have hj0 : j = 0 := by
      rw [hn] at hj
      omega
    subst hj0
    have : IsIso (n.schemesCurvesDef_52 0) := by
      rw [SchemesCurvesNs174.schemes_curves_eq_lem_120]
      infer_instance
    exact schemes_curves_prop_of_scheme_lem_538 (n.schemesCurvesDef_52 0) ψ (c.schemesCurvesDef_52 c.length) φ hψ huniq
  · intro i hi _ z hz x' hcon
    obtain ⟨h_step_hyp_574, h_inj_hyp_124, h_step_hyp_8592⟩ := scheme_eq_lem_280 φ c hinv i (le_of_lt hi)
    have htop : (c.center i).comap h_step_hyp_574 = ⊤ := hinv i hi h_step_hyp_574 h_inj_hyp_124
    obtain ⟨w, hw1, core_arithmetic_exists_lem_718⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
        (f := c.schemesCurvesDef_52 i) (g := φ) (x := z) (y := x') hcon.symm
    have hfac : Limits.pullback.fst (c.schemesCurvesDef_52 i) φ
        = Limits.pullback.snd (c.schemesCurvesDef_52 i) φ ≫ h_step_hyp_574 :=
      h_step_hyp_8592 _ (Limits.pullback.snd (c.schemesCurvesDef_52 i) φ) (Limits.pullback.fst (c.schemesCurvesDef_52 i) φ)
        Limits.pullback.condition
    have hza : h_step_hyp_574.base ((Limits.pullback.snd (c.schemesCurvesDef_52 i) φ).base w) = z := by
      rw [← hw1]
      show (Limits.pullback.snd (c.schemesCurvesDef_52 i) φ ≫ h_step_hyp_574).base w
        = (Limits.pullback.fst (c.schemesCurvesDef_52 i) φ).base w
      rw [hfac]
    have key : (1 : ℕ∞) ≤ idealIdealDef_62 ((c.center i).comap h_step_hyp_574)
        ((Limits.pullback.snd (c.schemesCurvesDef_52 i) φ).base w) := by
      refine le_trans ?_ (schemes_curves_le_of_ideal_scheme_lem_180 h_step_hyp_574 (c.center i) _)
      show (1 : ℕ∞) ≤ idealIdealDef_62 (c.center i) (h_step_hyp_574.base _)
      rw [hza]
      exact (supp_iff_of_ideal_lem_12 _ _).2 hz
    rw [htop, ideal_eq_zero_lem_46] at key
    simp at key

namespace SchemesCurvesNs346

theorem schemes_curves_prop_of_ideal_scheme_lem_446 {k : Type u} [Field k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)} {g : Y ⟶ X}
    [AlgebraicGeometry.Flat g]
    {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}
    (s : SchemesCurvesDataNs p I m E) (s' : SchemesCurvesDataNs q I' m E')
    (d : SchemesCurvesNs654 g s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (H : X.IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j))
    (witt_subspace_eq_zero_lem_174 : idealAbsDef_30 s' (H.comap g) 0 =
      (idealAbsDef_30 s H 0).comap (d.schemesCurvesDef_638 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
    (hrec : ∀ i : ℕ, i < s.length →
      idealAbsDef_30 s H (i + 1) =
        idealIdealSchemeDef_4 (s.map i) (s.center i) (idealAbsDef_30 s H i))
    (h_step_hyp_4952 : ∀ j : ℕ, j < s'.length →
      idealAbsDef_30 s' (H.comap g) (j + 1) =
        idealIdealSchemeDef_4 (s'.map j) (s'.center j) (idealAbsDef_30 s' (H.comap g) j))
    (htop : idealIdealDef_58 s H = idealAbsDef_30 s H s.length)
    (h_mem_hyp_2526 : idealIdealDef_58 s' (H.comap g) = idealAbsDef_30 s' (H.comap g) s'.length) :
    idealIdealDef_58 s' (H.comap g) = (idealIdealDef_58 s H).comap d.schemesCurvesDef_12 := by
  rw [htop, h_mem_hyp_2526]
  exact SchemesCurvesNs654.schemes_curves_prop_of_ideal_lem_206 d (idealAbsDef_30 s H)
    (idealAbsDef_30 s' (H.comap g)) hN hN' witt_subspace_eq_zero_lem_174 hrec h_step_hyp_4952

end SchemesCurvesNs346

end SchemesCurvesNs936
