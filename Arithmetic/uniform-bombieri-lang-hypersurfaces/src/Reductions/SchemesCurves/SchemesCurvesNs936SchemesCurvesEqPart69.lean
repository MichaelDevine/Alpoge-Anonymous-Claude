import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1082
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart7
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart18
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemeSchemesCurvesMem
import Reductions.SchemesCurves.SchemesCurvesNs936ProdMemIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealMem34
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransport
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

variable {X : Scheme.{u}}

theorem schemes_curves_eq_of_ideal_lem_370 [IsLocallyNoetherian X]
    (M : X.IdealSheafData) (η : X) (a : ℕ)
    (hM : IsIdealPrimeAbsExistsPred4 M η = IsLocalRing.maximalIdeal ↥(X.presheaf.stalk η) ^ a)
    (hfin : idealIdealDef_62 M η ≠ ⊤) :
    idealIdealDef_62 M η = (a : ℕ∞) := by
  have h_step_hyp_30736 : IsNoetherianRing (X.presheaf.stalk η) := inferInstance
  have hbot : IsIdealPrimeAbsExistsPred4 M η ≠ ⊥ := fun h => hfin ((schemes_curves_iff_of_ideal_lem_16 M η).mpr h)
  have hle : (a : ℕ∞) ≤ idealIdealDef_62 M η := (ideal_iff_lem_20 M η a).mpr (le_of_eq hM)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  have h_step_hyp_54550 : idealIdealDef_62 M η = (n : ℕ∞) := hn.symm
  have han : a ≤ n := by
    rw [h_step_hyp_54550] at hle
    exact_mod_cast hle
  have hna : n ≤ a := by
    by_contra hc
    push Not at hc
    have hc' : a + 1 ≤ n := by omega
    have h1 : ((a + 1 : ℕ) : ℕ∞) ≤ idealIdealDef_62 M η := by
      rw [h_step_hyp_54550]
      exact_mod_cast hc'
    have h2 : IsIdealPrimeAbsExistsPred4 M η ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ (a + 1) :=
      (ideal_iff_lem_20 M η (a + 1)).mp h1
    have hps : IsLocalRing.maximalIdeal (X.presheaf.stalk η) •
        (IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a)
        = IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ (a + 1) := by
      rw [Ideal.smul_eq_mul, pow_succ, mul_comm]
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a) ≤
        IsLocalRing.maximalIdeal (X.presheaf.stalk η) •
          (IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a) := by
      rw [hps, ← hM]
      exact h2
    have hz : (IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot
        (IsLocalRing.maximalIdeal (X.presheaf.stalk η))
        (IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a)
        (IsNoetherian.noetherian _) polynomial_rings_eq_of_mvpoly_poly_lem_560
        (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
    exact hbot (by rw [hM, hz])
  rw [h_step_hyp_54550]
  exact_mod_cast le_antisymm hna han

def IsIdealPropPred30 (E : List X.IdealSheafData) (M : X.IdealSheafData) (U : X.Opens)
    (a : Fin E.length → ℕ) : Prop :=
  idealSchemeIdealDef_4 M U =
    ((List.finRange E.length).map (fun j => idealSchemeIdealDef_4 (E.get j) U ^ a j)).prod

theorem schemes_curves_iff_of_ideal_lem_18 (E : List X.IdealSheafData) (M : X.IdealSheafData) (U : X.Opens)
    (a : Fin E.length → ℕ) :
    IsIdealPropPred30 E M U a ↔
      idealSchemeIdealDef_4 M U =
        ((List.finRange E.length).map (fun j => idealSchemeIdealDef_4 (E.get j) U ^ a j)).prod :=
  Iff.rfl

private theorem ideal_eq_lem_164 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (L : List (Ideal R)) :
    Ideal.map f L.prod = (L.map (fun I => Ideal.map f I)).prod :=
  map_list_prod (Ideal.mapHom f) L

private theorem schemes_curves_eq_of_ideal_lem_292 {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (g : S →+* R) (hgf : ∀ z, g (f z) = z) {A B : Ideal R}
    (hAB : Ideal.map f A = Ideal.map f B) : A = B := by
  have hcomp : g.comp f = RingHom.id R := RingHom.ext hgf
  have hA : Ideal.map g (Ideal.map f A) = A := by rw [Ideal.map_map, hcomp, Ideal.map_id]
  have hB : Ideal.map g (Ideal.map f B) = B := by rw [Ideal.map_map, hcomp, Ideal.map_id]
  rw [← hA, ← hB, hAB]

private theorem schemes_curves_eq_lem_2252 {A B C : CommRingCat.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (k : A ⟶ C) (hk : f ≫ g = k) (z : A) : g.hom (f.hom z) = k.hom z := by
  rw [← hk, CommRingCat.hom_comp]
  rfl

private theorem schemes_curves_eq_lem_984 {A B : CommRingCat.{u}} (f : A ⟶ B) [IsIso f]
    (z : A) : (inv f).hom (f.hom z) = z := by
  rw [schemes_curves_eq_lem_2252 f (inv f) (𝟙 A) (IsIso.hom_inv_id f) z, CommRingCat.hom_id]
  rfl

theorem schemes_curves_eq_of_ideal_lem_536 (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (U : X.Opens) (a : Fin E.length → ℕ) (h : IsIdealPropPred30 E M U a) (x : X) (hx : x ∈ U) :
    IsIdealPrimeAbsExistsPred4 M x =
      ((List.finRange E.length).map (fun j => IsIdealPrimeAbsExistsPred4 (E.get j) x ^ a j)).prod := by
  have h' : idealSchemeIdealDef_4 M U
      = ((List.finRange E.length).map (fun j => idealSchemeIdealDef_4 (E.get j) U ^ a j)).prod := h
  have hxr : x ∈ Set.range (⇑U.ι.base) := by
    rw [Scheme.Opens.range_ι]
    exact hx
  obtain ⟨y, hy⟩ := hxr
  subst hy
  have hgf : ∀ z, (inv (U.ι.stalkMap y)).hom ((U.ι.stalkMap y).hom z) = z :=
    fun z => schemes_curves_eq_lem_984 (U.ι.stalkMap y) z
  refine schemes_curves_eq_of_ideal_lem_292 (U.ι.stalkMap y).hom (inv (U.ι.stalkMap y)).hom hgf ?_
  have hL : ((List.finRange E.length).map
        (fun j => IsIdealPrimeAbsExistsPred4 (E.get j) (U.ι.base y) ^ a j)).map
        (fun I => Ideal.map (U.ι.stalkMap y).hom I)
      = ((List.finRange E.length).map (fun j => idealSchemeIdealDef_4 (E.get j) U ^ a j)).map
        (fun I => IsIdealPrimeAbsExistsPred4 I y) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left ?_
    intro j _
    show Ideal.map (U.ι.stalkMap y).hom (IsIdealPrimeAbsExistsPred4 (E.get j) (U.ι.base y) ^ a j)
        = IsIdealPrimeAbsExistsPred4 (idealSchemeIdealDef_4 (E.get j) U ^ a j) y
    rw [schemes_curves_eq_of_ideal_lem_284, schemes_curves_eq_of_ideal_scheme_lem_962, schemes_curves_eq_of_ideal_scheme_lem_734, Ideal.map_pow]
  rw [ideal_eq_lem_164, hL, ← schemes_curves_eq_of_ideal_lem_402, ← h', schemes_curves_eq_of_ideal_scheme_lem_962,
    schemes_curves_eq_of_ideal_scheme_lem_734]

theorem irred_eq_of_ideal_lem_10 {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (h_step_hyp_50936 : SchemesCurvesNs108 p E) {I M N : X.IdealSheafData}
    (_hI : SchemesCurvesNs420 I) (hsplit : SchemesCurvesNs874 E I M N)
    {D : X.IdealSheafData} (hD : D ∈ E) {C : Set X} (hC : SchemesCurvesNs534 D C) :
    idealIdealDef_62 M hC.isIrreducible.genericPoint = idealIdealDef_62 I hC.isIrreducible.genericPoint := by
  have h_log_hyp_54 : ∀ C' : Set X, IsIrreducible C' → C' ⊆ (D.support : Set X) → C ⊆ C' → C' ⊆ C := by
    intro C' h1 h2 h3
    have he := hC.maximal C' h1 h3 h2
    intro y hy
    rw [he] at hy
    exact hy
  have h_ne_zero_hyp_828 : ¬ C ⊆ (N.support : Set X) :=
    hsplit.val_fld_4900 D hD C hC.isIrreducible hC.supp_subset_fld h_log_hyp_54
  have h_le_hyp_1516 : hC.isIrreducible.genericPoint ∉ N.support := by
    intro h
    refine h_ne_zero_hyp_828 ?_
    rw [← hC.irred_eq_lem]
    exact (N.support.2).closure_subset_iff.mpr (Set.singleton_subset_iff.mpr h)
  have h0 : idealIdealDef_62 N hC.isIrreducible.genericPoint = 0 :=
    (supp_iff_of_ideal_lem_4 N hC.isIrreducible.genericPoint).mpr h_le_hyp_1516
  rw [hsplit.eq_mul, schemes_curves_eq_of_ideal_scheme_lem_602 k p M N hC.isIrreducible.genericPoint, h0, add_zero]

theorem schemes_curves_prop_of_ideal_lem_316 {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (h_step_hyp_50936 : SchemesCurvesNs108 p E) {I M N : X.IdealSheafData}
    (hI : SchemesCurvesNs420 I) (hsplit : SchemesCurvesNs874 E I M N)
    (U : X.Opens) (a : Fin E.length → ℕ) (ha : IsIdealPropPred30 E M U a)
    (l : Fin E.length) {C' : Set X} (hC' : SchemesCurvesNs534 (E.get l) C')
    (x : X) (hxU : x ∈ U) (hxC : x ∈ C') :
    a l ≤ idealIrredIdealDef I hC'.isIrreducible := by
  have h_mem_hyp_2404 : x ∈ closure ({hC'.isIrreducible.genericPoint} : Set X) := by
    rw [hC'.irred_eq_lem]
    exact hxC
  have h_mem_hyp_1120 : hC'.isIrreducible.genericPoint ∈ U := by
    obtain ⟨z, h_mem_hyp_1992, hz⟩ := mem_closure_iff.mp h_mem_hyp_2404 (U : Set X) U.isOpen hxU
    rw [Set.mem_singleton_iff] at hz
    rw [← hz]
    exact h_mem_hyp_1992
  have mvpoly_poly_tot_deg_le_lem_206 : IsIdealPrimeAbsExistsPred4 M hC'.isIrreducible.genericPoint =
      ((List.finRange E.length).map
        (fun j => IsIdealPrimeAbsExistsPred4 (E.get j) hC'.isIrreducible.genericPoint ^ a j)).prod :=
    schemes_curves_eq_of_ideal_lem_536 E M U a ha hC'.isIrreducible.genericPoint h_mem_hyp_1120
  have hlen : (l : ℕ) <
      ((List.finRange E.length).map
        (fun j => IsIdealPrimeAbsExistsPred4 (E.get j) hC'.isIrreducible.genericPoint ^ a j)).length := by
    simp
  have h_eq_hyp_5016 : ((List.finRange E.length).map
        (fun j => IsIdealPrimeAbsExistsPred4 (E.get j) hC'.isIrreducible.genericPoint ^ a j))[(l : ℕ)]'hlen
      = IsIdealPrimeAbsExistsPred4 (E.get l) hC'.isIrreducible.genericPoint ^ a l := by
    simp
  have h1 : IsIdealPrimeAbsExistsPred4 M hC'.isIrreducible.genericPoint ≤
      IsIdealPrimeAbsExistsPred4 (E.get l) hC'.isIrreducible.genericPoint ^ a l := by
    rw [mvpoly_poly_tot_deg_le_lem_206, ← h_eq_hyp_5016]
    exact Ideal.schemes_curves_le_of_ideal_lem_106 _ _ hlen
  have hle : IsIdealPrimeAbsExistsPred4 (E.get l) hC'.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC'.isIrreducible.genericPoint) :=
    (ideal_supp_iff_lem (E.get l)
      hC'.isIrreducible.genericPoint).mp hC'.irred_supp_mem_lem
  have h2 : (a l : ℕ∞) ≤ idealIdealDef_62 M hC'.isIrreducible.genericPoint :=
    (ideal_iff_lem_20 M hC'.isIrreducible.genericPoint (a l)).mpr
      (h1.trans (Ideal.pow_right_mono hle (a l)))
  have hIM : I ≤ M := by
    rw [hsplit.eq_mul]
    refine (schemes_curves_le_of_ideal_scheme_lem_28 _ _).mpr (fun y => ?_)
    rw [schemes_curves_eq_of_ideal_lem_438]
    exact Ideal.mul_le_inf.trans inf_le_left
  have h3 : idealIdealDef_62 M hC'.isIrreducible.genericPoint ≤
      idealIdealDef_62 I hC'.isIrreducible.genericPoint :=
    schemes_curves_le_of_ideal_lem_88 hIM hC'.isIrreducible.genericPoint
  have h4 : (a l : ℕ∞) ≤ (idealIrredIdealDef I hC'.isIrreducible : ℕ∞) := by
    rw [irred_eq_of_ideal_lem hC' hI]
    exact h2.trans h3
  exact_mod_cast h4

private theorem schemes_curves_le_of_ideal_lem_144 {R : Type*} [CommRing R] (L : List (Ideal R)) :
    ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j →
      L.prod ≤ (L[i]'hi) * (L[j]'hj) := by
  induction L with
  | nil =>
      intro i _ hi _ _
      simp at hi
  | cons A L ih =>
      intro i j hi hj hij
      cases i with
      | zero =>
          cases j with
          | zero => exact absurd hij (lt_irrefl 0)
          | succ j' =>
              have hj' : j' < L.length := by simpa using hj
              simp only [List.prod_cons, List.getElem_cons_zero, List.getElem_cons_succ]
              exact Ideal.mul_mono le_rfl (Ideal.schemes_curves_le_of_ideal_lem_106 L j' hj')
      | succ i' =>
          cases j with
          | zero => exact absurd hij (Nat.not_lt_zero _)
          | succ j' =>
              have hi' : i' < L.length := by simpa using hi
              have hj' : j' < L.length := by simpa using hj
              simp only [List.prod_cons, List.getElem_cons_succ]
              exact le_trans (le_trans Ideal.mul_le_inf inf_le_right)
                (ih i' j' hi' hj' (by omega))

private theorem schemes_curves_le_of_ideal_lem_12 {R : Type*} [CommRing R] (L : List (Ideal R))
    (i j : ℕ) (hi : i < L.length) (hj : j < L.length) (hij : i ≠ j) :
    L.prod ≤ (L[i]'hi) * (L[j]'hj) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact schemes_curves_le_of_ideal_lem_144 L i j hi hj h
  · rw [mul_comm]
    exact schemes_curves_le_of_ideal_lem_144 L j i hj hi h

private theorem schemes_curves_le_of_ideal_lem_70 {R : Type*} [CommRing R] (m : Ideal R)
    (L : List (Ideal R)) (i j : ℕ) (hi : i < L.length) (hj : j < L.length) (hij : i ≠ j)
    (b c : ℕ) (matrix_linear_eq_lem_7622 : (L[i]'hi) ≤ m ^ b) (hcj : (L[j]'hj) ≤ m ^ c) :
    L.prod ≤ m ^ (b + c) := by
  refine le_trans (schemes_curves_le_of_ideal_lem_12 L i j hi hj hij) ?_
  rw [pow_add]
  exact Ideal.mul_mono matrix_linear_eq_lem_7622 hcj

theorem schemes_curves_prop_of_ideal_irred_lem_2 {k : Type u} [Field k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E) {I : X.IdealSheafData}
    (hI : SchemesCurvesNs420 I) {D D' : X.IdealSheafData} (hD : D ∈ E) (hD' : D' ∈ E)
    (coeff_ne_zero_of_val_lem : D ≠ D') {C C' : Set X} (hC : SchemesCurvesNs534 D C)
    (hC' : SchemesCurvesNs534 D' C') (hmem : hC.isIrreducible.genericPoint ∈ C') :
    idealIrredIdealDef I hC'.isIrreducible = 0 := by
  have h_step_hyp_39728 : IsIdealIdealExistsPred2 p D := schemes_curves_prop_of_ideal_lem_72 p E hE D hD
  have h_step_hyp_34050 : IsIdealIdealExistsPred2 p D' := schemes_curves_prop_of_ideal_lem_72 p E hE D' hD'
  have h_step_hyp_44744 : IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I D) hC.isIrreducible.genericPoint =
      IsIdealPrimeAbsExistsPred4 D hC.isIrreducible.genericPoint ^ idealIrredIdealDef I hC.isIrreducible :=
    irred_eq_of_ideal_lem_2 p I h_step_hyp_39728 hC hC.schemes_curves_exists_lem_304
  have h_step_hyp_22648 : IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I D') hC.isIrreducible.genericPoint =
      IsIdealPrimeAbsExistsPred4 D' hC.isIrreducible.genericPoint ^ idealIrredIdealDef I hC'.isIrreducible :=
    irred_eq_of_ideal_lem_2 p I h_step_hyp_34050 hC' hmem
  have h_prod_le_hyp_10 : IsIdealPrimeAbsExistsPred4 D hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    (ideal_supp_iff_lem D hC.isIrreducible.genericPoint).mp
      hC.irred_supp_mem_lem
  have h_irred_le_hyp : IsIdealPrimeAbsExistsPred4 D' hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    (ideal_supp_iff_lem D' hC.isIrreducible.genericPoint).mp
      (hC'.supp_subset_fld hmem)
  have h_step_hyp_39484 : IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I D) hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^
        idealIrredIdealDef I hC.isIrreducible := by
    rw [h_step_hyp_44744]
    exact Ideal.pow_right_mono h_prod_le_hyp_10 _
  have h_step_hyp_59344 : IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I D') hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^
        idealIrredIdealDef I hC'.isIrreducible := by
    rw [h_step_hyp_22648]
    exact Ideal.pow_right_mono h_irred_le_hyp _
  obtain ⟨i, hi, h_lt_hyp_2190⟩ := List.mem_iff_getElem.mp hD
  obtain ⟨j, hj, h_coeff_hyp_8⟩ := List.mem_iff_getElem.mp hD'
  have hij : i ≠ j := by
    intro h
    apply coeff_ne_zero_of_val_lem
    subst h
    exact h_lt_hyp_2190.symm.trans h_coeff_hyp_8
  have h_lt_hyp_494 : i < (E.map (fun complexAnalyticDef_62 => IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I complexAnalyticDef_62)
      hC.isIrreducible.genericPoint)).length := by simpa using hi
  have h_lt_hyp_2288 : j < (E.map (fun complexAnalyticDef_62 => IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I complexAnalyticDef_62)
      hC.isIrreducible.genericPoint)).length := by simpa using hj
  have hgi : (E.map (fun complexAnalyticDef_62 => IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I complexAnalyticDef_62)
      hC.isIrreducible.genericPoint))[i]'h_lt_hyp_494 =
      IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I D) hC.isIrreducible.genericPoint := by
    simp [h_lt_hyp_2190]
  have h_ne_zero_hyp_298 : (E.map (fun complexAnalyticDef_62 => IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I complexAnalyticDef_62)
      hC.isIrreducible.genericPoint))[j]'h_lt_hyp_2288 =
      IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I D') hC.isIrreducible.genericPoint := by
    simp [h_coeff_hyp_8]
  have h_abs_le_hyp_186 : IsIdealPrimeAbsExistsPred4 (idealIdealDef_24 E I) hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^
        (idealIrredIdealDef I hC.isIrreducible + idealIrredIdealDef I hC'.isIrreducible) := by
    rw [schemes_curves_eq_of_ideal_lem_96 E I hC.isIrreducible.genericPoint]
    refine schemes_curves_le_of_ideal_lem_70 _ _ i j h_lt_hyp_494 h_lt_hyp_2288 hij _ _ ?_ ?_
    · rw [hgi]
      exact h_step_hyp_39484
    · rw [h_ne_zero_hyp_298]
      exact h_step_hyp_59344
  have h_step_hyp_30152 : ((idealIrredIdealDef I hC.isIrreducible +
        idealIrredIdealDef I hC'.isIrreducible : ℕ) : ℕ∞) ≤
      idealIdealDef_62 (idealIdealDef_24 E I) hC.isIrreducible.genericPoint :=
    (ideal_iff_lem_20 (idealIdealDef_24 E I) hC.isIrreducible.genericPoint
      (idealIrredIdealDef I hC.isIrreducible + idealIrredIdealDef I hC'.isIrreducible)).mpr h_abs_le_hyp_186
  rw [irred_eq_of_ideal_lem_4 p E I hE hI hD hC] at h_step_hyp_30152
  have log_height_abs_le_lem : idealIrredIdealDef I hC.isIrreducible + idealIrredIdealDef I hC'.isIrreducible ≤
      idealIrredIdealDef I hC.isIrreducible := by exact_mod_cast h_step_hyp_30152
  omega

private theorem schemes_curves_eq_of_ideal_lem_58 {R : Type*} [CommRing R] {n : ℕ}
    (f : Fin n → Ideal R) (j : Fin n) (h : ∀ l : Fin n, l ≠ j → f l = ⊤) :
    ((List.finRange n).map f).prod = f j := by
  rw [← Fin.prod_univ_def]
  refine Finset.prod_eq_single j (fun l _ hl => ?_) (fun hj => absurd (Finset.mem_univ j) hj)
  rw [h l hl, Ideal.one_eq_top]

theorem schemes_curves_prop_of_ideal_lem_262 {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E) {I M N : X.IdealSheafData}
    (hI : SchemesCurvesNs420 I) (hsplit : SchemesCurvesNs874 E I M N)
    (U : X.Opens) (a : Fin E.length → ℕ) (ha : IsIdealPropPred30 E M U a)
    (j : Fin E.length) {C : Set X} (hC : SchemesCurvesNs534 (E.get j) C)
    (x : X) (hxU : x ∈ U) (hxC : x ∈ C) :
    a j = idealIrredIdealDef I hC.isIrreducible := by
  have hD : E.get j ∈ E := by simp
  have h_mem_hyp_2404 : x ∈ closure ({hC.isIrreducible.genericPoint} : Set X) := by
    rw [hC.irred_eq_lem]
    exact hxC
  have h_mem_hyp_1120 : hC.isIrreducible.genericPoint ∈ U := by
    obtain ⟨z, h_mem_hyp_1992, hz⟩ := mem_closure_iff.mp h_mem_hyp_2404 (U : Set X) U.isOpen hxU
    rw [Set.mem_singleton_iff] at hz
    rw [← hz]
    exact h_mem_hyp_1992
  have h_mem_hyp_2474 : hC.isIrreducible.genericPoint ∈ C := hC.schemes_curves_exists_lem_304
  have h_step_hyp_60286 : IsIdealIdealExistsPred2 p (E.get j) :=
    schemes_curves_prop_of_ideal_lem_72 p E hE (E.get j) hD
  have h_step_hyp_54116 : IsIdealPrimeAbsExistsPred4 (E.get j) hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    (ideal_supp_iff_lem (E.get j)
      hC.isIrreducible.genericPoint).mp hC.irred_supp_mem_lem
  have h_mem_hyp_2342 : IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I (E.get j)) hC.isIrreducible.genericPoint =
      IsIdealPrimeAbsExistsPred4 (E.get j) hC.isIrreducible.genericPoint ^
        idealIrredIdealDef I hC.isIrreducible :=
    irred_eq_of_ideal_lem_2 p I h_step_hyp_60286 hC h_mem_hyp_2474
  have hbj : IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I (E.get j)) hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^
        idealIrredIdealDef I hC.isIrreducible := by
    rw [h_mem_hyp_2342]
    exact Ideal.pow_right_mono h_step_hyp_54116 _
  have h_step_hyp_18908 : IsIdealPrimeAbsExistsPred4 (idealIdealDef_24 E I) hC.isIrreducible.genericPoint =
      (E.map (fun D => IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I D) hC.isIrreducible.genericPoint)).prod :=
    schemes_curves_eq_of_ideal_lem_96 E I hC.isIrreducible.genericPoint
  have h_step_hyp_61434 : idealIdealDef_62 (idealIdealDef_24 E I) hC.isIrreducible.genericPoint =
      (idealIrredIdealDef I hC.isIrreducible : ℕ∞) :=
    irred_eq_of_ideal_lem_4 p E I hE hI hD hC
  have witt_subspace_eq_zero_lem_174 : ∀ l : Fin E.length, l ≠ j →
      IsIdealPrimeAbsExistsPred4 (E.get l) hC.isIrreducible.genericPoint ^ a l = ⊤ := by
    intro l hlj
    by_cases hs : hC.isIrreducible.genericPoint ∈ ((E.get l).support : Set X)
    · have matrix_linear_ne_zero_lem_686 : a l = 0 := by
        obtain ⟨C', hC', h_step_hyp_47496⟩ :=
          schemes_curves_mem_of_ideal_supp_lem_2 (E.get l) hC.isIrreducible.genericPoint hs
        have h_discr_eq_hyp_4 : E.get l ∈ E := by simp
        have h_step_hyp_16208 : IsIdealIdealExistsPred2 p (E.get l) :=
          schemes_curves_prop_of_ideal_lem_72 p E hE (E.get l) h_discr_eq_hyp_4
        have hle : a l ≤ idealIrredIdealDef I hC'.isIrreducible :=
          schemes_curves_prop_of_ideal_lem_316 p E hE hI hsplit U a ha l hC'
            hC.isIrreducible.genericPoint h_mem_hyp_1120 h_step_hyp_47496
        have h_step_hyp_4986 : IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I (E.get l)) hC.isIrreducible.genericPoint =
            IsIdealPrimeAbsExistsPred4 (E.get l) hC.isIrreducible.genericPoint ^
              idealIrredIdealDef I hC'.isIrreducible :=
          irred_eq_of_ideal_lem_2 p I h_step_hyp_16208 hC' h_step_hyp_47496
        have h_step_hyp_1412 : IsIdealPrimeAbsExistsPred4 (E.get l) hC.isIrreducible.genericPoint ≤
            IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
          (ideal_supp_iff_lem (E.get l)
            hC.isIrreducible.genericPoint).mp hs
        have hbl : IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I (E.get l)) hC.isIrreducible.genericPoint ≤
            IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^ a l := by
          rw [h_step_hyp_4986]
          exact le_trans (Ideal.pow_right_mono h_step_hyp_1412 _) (Ideal.pow_le_pow_right hle)
        have h_lt_hyp_2288 : (j : ℕ) <
            (E.map (fun D => IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I D)
              hC.isIrreducible.genericPoint)).length := by
          simp
        have h_lt_hyp_596 : (l : ℕ) <
            (E.map (fun D => IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I D)
              hC.isIrreducible.genericPoint)).length := by
          simp
        have h_eq_hyp_7040 : (j : ℕ) ≠ (l : ℕ) := by
          intro core_arithmetic_eq_lem_15176
          apply hlj
          ext
          exact core_arithmetic_eq_lem_15176.symm
        have h_ne_zero_hyp_298 : (E.map (fun D => IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I D)
            hC.isIrreducible.genericPoint))[(j : ℕ)]'h_lt_hyp_2288 =
            IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I (E.get j)) hC.isIrreducible.genericPoint := by
          simp
        have hgl : (E.map (fun D => IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I D)
            hC.isIrreducible.genericPoint))[(l : ℕ)]'h_lt_hyp_596 =
            IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I (E.get l)) hC.isIrreducible.genericPoint := by
          simp
        have h_abs_le_hyp_186 : IsIdealPrimeAbsExistsPred4 (idealIdealDef_24 E I) hC.isIrreducible.genericPoint ≤
            IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^
              (idealIrredIdealDef I hC.isIrreducible + a l) := by
          rw [h_step_hyp_18908]
          refine schemes_curves_le_of_ideal_lem_70 _ _ (j : ℕ) (l : ℕ) h_lt_hyp_2288 h_lt_hyp_596 h_eq_hyp_7040 _ _ ?_ ?_
          · rw [h_ne_zero_hyp_298]
            exact hbj
          · rw [hgl]
            exact hbl
        have h_step_hyp_30152 : ((idealIrredIdealDef I hC.isIrreducible + a l : ℕ) : ℕ∞) ≤
            idealIdealDef_62 (idealIdealDef_24 E I) hC.isIrreducible.genericPoint :=
          (ideal_iff_lem_20 (idealIdealDef_24 E I) hC.isIrreducible.genericPoint
            (idealIrredIdealDef I hC.isIrreducible + a l)).mpr h_abs_le_hyp_186
        rw [h_step_hyp_61434] at h_step_hyp_30152
        have log_height_abs_le_lem : idealIrredIdealDef I hC.isIrreducible + a l ≤
            idealIrredIdealDef I hC.isIrreducible := by exact_mod_cast h_step_hyp_30152
        omega
      rw [matrix_linear_ne_zero_lem_686, pow_zero, Ideal.one_eq_top]
    · have hstop : IsIdealPrimeAbsExistsPred4 (E.get l) hC.isIrreducible.genericPoint = ⊤ := by
        by_contra hcon
        exact hs ((supp_iff_of_ideal_lem_14 (E.get l)
          hC.isIrreducible.genericPoint).mpr hcon)
      rw [hstop, ← Ideal.one_eq_top, one_pow]
  have mvpoly_poly_tot_deg_le_lem_206 : IsIdealPrimeAbsExistsPred4 M hC.isIrreducible.genericPoint =
      ((List.finRange E.length).map
        (fun i => IsIdealPrimeAbsExistsPred4 (E.get i) hC.isIrreducible.genericPoint ^ a i)).prod :=
    schemes_curves_eq_of_ideal_lem_536 E M U a ha hC.isIrreducible.genericPoint h_mem_hyp_1120
  have h_irred_hyp_32 : IsIdealPrimeAbsExistsPred4 M hC.isIrreducible.genericPoint =
      IsIdealPrimeAbsExistsPred4 (E.get j) hC.isIrreducible.genericPoint ^ a j := by
    rw [mvpoly_poly_tot_deg_le_lem_206]
    exact schemes_curves_eq_of_ideal_lem_58
      (fun i => IsIdealPrimeAbsExistsPred4 (E.get i) hC.isIrreducible.genericPoint ^ a i) j witt_subspace_eq_zero_lem_174
  have h_step_hyp_31664 : IsIdealPrimeAbsExistsPred4 (E.get j) hC.isIrreducible.genericPoint =
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    ideal_eq_of_irred_lem p (E.get j) h_step_hyp_60286 hC.isIrreducible
      hC.supp_subset_fld hC.maximal
  have hMI : idealIdealDef_62 M hC.isIrreducible.genericPoint =
      idealIdealDef_62 I hC.isIrreducible.genericPoint :=
    irred_eq_of_ideal_lem_10 p E hE hI hsplit hD hC
  have hfin : idealIdealDef_62 M hC.isIrreducible.genericPoint ≠ ⊤ := by
    rw [hMI]
    exact schemes_curves_ne_of_ideal_scheme_lem_12 I hI hC.isIrreducible.genericPoint
  have h_irred_hyp_58 : idealIdealDef_62 M hC.isIrreducible.genericPoint = (a j : ℕ∞) :=
    schemes_curves_eq_of_ideal_lem_370 M hC.isIrreducible.genericPoint (a j)
      (by rw [h_irred_hyp_32, h_step_hyp_31664]) hfin
  have matrix_linear_eq_lem_10524 : (idealIrredIdealDef I hC.isIrreducible : ℕ∞) =
      idealIdealDef_62 I hC.isIrreducible.genericPoint := irred_eq_of_ideal_lem hC hI
  have h_card_le_hyp_212 : ((a j : ℕ) : ℕ∞) = ((idealIrredIdealDef I hC.isIrreducible : ℕ) : ℕ∞) := by
    rw [← h_irred_hyp_58, hMI, ← matrix_linear_eq_lem_10524]
  exact_mod_cast h_card_le_hyp_212

private theorem schemes_curves_eq_lem_3154 {α : Type*} {β : Type*} (l : List α) (g : α → β) :
    (List.finRange l.length).map (fun j => g (l.get j)) = l.map g := by
  refine List.ext_getElem (by simp) ?_
  intro n h1 h2
  simp

theorem schemes_curves_eq_of_ideal_lem_272 {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E) {I M N : X.IdealSheafData}
    (hI : SchemesCurvesNs420 I) (hsplit : SchemesCurvesNs874 E I M N) (x : X) :
    IsIdealPrimeAbsExistsPred4 M x = IsIdealPrimeAbsExistsPred4 (idealIdealDef_24 E I) x := by
  obtain ⟨U, hxU, a, haU⟩ := hsplit.monomial x
  have h_step_hyp_18768 : IsIdealPropPred30 E M U a := by
    show M.comap U.ι
        = ((List.finRange E.length).map (fun j => (E.get j).comap U.ι ^ a j)).prod
    rw [haU, Fin.prod_univ_def]
  have core_arithmetic_exists_lem_630 : ∀ j : Fin E.length,
      IsIdealPrimeAbsExistsPred4 (E.get j) x ^ a j = IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I (E.get j)) x := by
    intro j
    have hmem : E.get j ∈ E := by simp
    by_cases hx : x ∈ ((E.get j).support : Set X)
    · obtain ⟨C, hC, hxC⟩ := schemes_curves_mem_of_ideal_supp_lem_2 (E.get j) x hx
      have hloc : IsIdealIdealExistsPred2 p (E.get j) :=
        schemes_curves_prop_of_ideal_lem_72 p E hE (E.get j) hmem
      rw [irred_eq_of_ideal_lem_2 p I hloc hC hxC,
        schemes_curves_prop_of_ideal_lem_262 p E hE hI hsplit U a h_step_hyp_18768 j hC x hxU hxC]
    · have h1 : IsIdealPrimeAbsExistsPred4 (E.get j) x = ⊤ := by
        by_contra coeff_ne_zero_of_val_lem
        exact hx ((supp_iff_of_ideal_lem_14 (E.get j) x).mpr coeff_ne_zero_of_val_lem)
      rw [schemes_curves_eq_of_ideal_supp_lem_8 I (E.get j) hx, h1,
        ← Ideal.one_eq_top, one_pow]
  have hlist : (List.finRange E.length).map (fun j => IsIdealPrimeAbsExistsPred4 (E.get j) x ^ a j)
      = E.map (fun D => IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I D) x) := by
    rw [← schemes_curves_eq_lem_3154 E (fun D => IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I D) x)]
    exact List.map_congr_left (fun j _ => core_arithmetic_exists_lem_630 j)
  rw [schemes_curves_eq_of_ideal_lem_536 E M U a h_step_hyp_18768 x hxU,
    schemes_curves_eq_of_ideal_lem_96 E I x, hlist]

theorem schemes_curves_eq_of_ideal_lem_146 {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E) {I M N : X.IdealSheafData}
    (hI : SchemesCurvesNs420 I) (hsplit : SchemesCurvesNs874 E I M N) :
    M = idealIdealDef_24 E I := by
  have h_step_hyp_11550 : ∀ x : X, IsIdealPrimeAbsExistsPred4 M x = IsIdealPrimeAbsExistsPred4 (idealIdealDef_24 E I) x :=
    fun x => schemes_curves_eq_of_ideal_lem_272 p E hE hI hsplit x
  refine le_antisymm ?_ ?_
  · exact (schemes_curves_le_of_ideal_scheme_lem_28 M (idealIdealDef_24 E I)).mpr
      (fun x => le_of_eq (h_step_hyp_11550 x))
  · exact (schemes_curves_le_of_ideal_scheme_lem_28 (idealIdealDef_24 E I) M).mpr
      (fun x => le_of_eq (h_step_hyp_11550 x).symm)

theorem schemes_curves_prop_of_ideal_lem_74 {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E) {I M N : X.IdealSheafData}
    (hI : SchemesCurvesNs420 I) (hsplit : SchemesCurvesNs874 E I M N) :
    SchemesCurvesNs714 M := by
  have h : M = idealIdealDef_24 E I := schemes_curves_eq_of_ideal_lem_146 p E hE hI hsplit
  rw [h]
  exact schemes_curves_prop_of_ideal_lem p E I hE

theorem schemes_curves_eq_of_ideal_lem_220 {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E) {I M N : X.IdealSheafData}
    (hI : SchemesCurvesNs420 I) (hsplit : SchemesCurvesNs874 E I M N) :
    N = idealIdealDef_72 E I := by
  have hM : M = idealIdealDef_24 E I := schemes_curves_eq_of_ideal_lem_146 p E hE hI hsplit
  have hF : SchemesCurvesNs714 (idealIdealDef_24 E I) :=
    schemes_curves_prop_of_ideal_lem p E I hE
  have hIM : I ≤ idealIdealDef_24 E I := by
    rw [← hM, hsplit.eq_mul]
    refine (schemes_curves_le_of_ideal_scheme_lem_28 _ _).mpr (fun y => ?_)
    rw [schemes_curves_eq_of_ideal_lem_438]
    exact Ideal.mul_le_inf.trans inf_le_left
  have hmul : idealIdealDef_24 E I * N
      = idealIdealDef_24 E I * idealIdealDef_72 E I := by
    rw [schemes_curves_eq_of_ideal_lem_414, hF.schemes_curves_eq_of_ideal_lem_152 hIM, ← hM]
    exact hsplit.eq_mul.symm
  exact hF.schemes_curves_eq_of_ideal_lem_188 hmul

theorem schemes_curves_eq_of_ideal_lem_512 {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E) {I M N M' N' : X.IdealSheafData}
    (hI : SchemesCurvesNs420 I) (hsplit : SchemesCurvesNs874 E I M N)
    (h_step_hyp_22218 : SchemesCurvesNs874 E I M' N') :
    M = M' ∧ N = N' :=
  ⟨(schemes_curves_eq_of_ideal_lem_146 p E hE hI hsplit).trans
      (schemes_curves_eq_of_ideal_lem_146 p E hE hI h_step_hyp_22218).symm,
    (schemes_curves_eq_of_ideal_lem_220 p E hE hI hsplit).trans
      (schemes_curves_eq_of_ideal_lem_220 p E hE hI h_step_hyp_22218).symm⟩

theorem ideal_eq_lem_410 {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E) {I M N M' N' : X.IdealSheafData}
    (hI : SchemesCurvesNs420 I) (hsplit : SchemesCurvesNs874 E I M N)
    (h_step_hyp_22218 : SchemesCurvesNs874 E I M' N') :
    ((M, N) : X.IdealSheafData × X.IdealSheafData) = (M', N') := by
  have hM : M = idealIdealDef_24 E I := schemes_curves_eq_of_ideal_lem_146 p E hE hI hsplit
  have hM' : M' = idealIdealDef_24 E I := schemes_curves_eq_of_ideal_lem_146 p E hE hI h_step_hyp_22218
  have hN : N = idealIdealDef_72 E I := schemes_curves_eq_of_ideal_lem_220 p E hE hI hsplit
  have hN' : N' = idealIdealDef_72 E I := schemes_curves_eq_of_ideal_lem_220 p E hE hI h_step_hyp_22218
  rw [hM, hM', hN, hN']

end SchemesCurvesNs936

end
