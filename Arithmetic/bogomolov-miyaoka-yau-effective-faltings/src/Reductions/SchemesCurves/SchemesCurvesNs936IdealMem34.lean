import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1082
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart7
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemeSchemesCurvesMem
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransport
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

private theorem ideal_mem_lem_34 {R : Type*} [CommRing R] (g h : R)
    (hcan : ∀ (n : ℕ) (z : R), h * z ∈ Ideal.span ({g ^ n} : Set R) →
      z ∈ Ideal.span ({g ^ n} : Set R)) (n m : ℕ) :
    ∀ z : R, h ^ m * z ∈ Ideal.span ({g ^ n} : Set R) → z ∈ Ideal.span ({g ^ n} : Set R) := by
  induction m with
  | zero =>
      intro z hz
      simpa using hz
  | succ m ih =>
      intro z hz
      refine ih z (hcan n (h ^ m * z) ?_)
      have hmul : h * (h ^ m * z) = h ^ (m + 1) * z := by ring
      rw [hmul]
      exact hz

private theorem ideal_mem_lem_224 {R : Type*} [CommRing R] {ι : Type*}
    (f : ι → R) (a : ι → ℕ) :
    ∀ (L : List ι), L.Nodup →
      (∀ i ∈ L, ∀ j ∈ L, i ≠ j → ∀ (n : ℕ) (z : R),
        f j * z ∈ Ideal.span ({f i ^ n} : Set R) → z ∈ Ideal.span ({f i ^ n} : Set R)) →
      ∀ x : R, (∀ i ∈ L, x ∈ Ideal.span ({f i ^ a i} : Set R)) →
        x ∈ Ideal.span ({(L.map (fun i => f i ^ a i)).prod} : Set R) := by
  intro L
  induction L with
  | nil =>
      intro _ _ x _
      rw [List.map_nil, List.prod_nil]
      exact Ideal.mem_span_singleton.mpr (one_dvd x)
  | cons i L ih =>
      intro hL h_step_hyp_41612 x hx
      have h_eq_hyp_8134 : i ∉ L := (List.nodup_cons.mp hL).1
      have hL' : L.Nodup := (List.nodup_cons.mp hL).2
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (hx i (List.mem_cons.mpr (Or.inl rfl)))
      have hy' : ∀ j ∈ L, y ∈ Ideal.span ({f j ^ a j} : Set R) := by
        intro j hj
        have hji : j ≠ i := by
          rintro rfl
          exact h_eq_hyp_8134 hj
        have hxj : x ∈ Ideal.span ({f j ^ a j} : Set R) :=
          hx j (List.mem_cons.mpr (Or.inr hj))
        rw [hy] at hxj
        exact ideal_mem_lem_34 (f j) (f i)
          (h_step_hyp_41612 j (List.mem_cons.mpr (Or.inr hj)) i (List.mem_cons.mpr (Or.inl rfl)) hji)
          (a j) (a i) y hxj
      have h_mem_hyp_510 := ih hL'
        (fun p hp q hq hpq => h_step_hyp_41612 p (List.mem_cons.mpr (Or.inr hp)) q
          (List.mem_cons.mpr (Or.inr hq)) hpq) y hy'
      have hdvd : (L.map (fun i => f i ^ a i)).prod ∣ y := Ideal.mem_span_singleton.mp h_mem_hyp_510
      have h_prod_dvd_hyp_2 : f i ^ a i * (L.map (fun i => f i ^ a i)).prod ∣ x := by
        rw [hy]
        exact mul_dvd_mul_left _ hdvd
      simp only [List.map_cons, List.prod_cons]
      exact Ideal.mem_span_singleton.mpr h_prod_dvd_hyp_2

theorem ideal_mem_lem_94 {R : Type*} [CommRing R] {ι : Type*} (f : ι → R)
    (a : ι → ℕ) (L : List ι) (hL : L.Nodup)
    (h_step_hyp_41612 : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → ∀ (n : ℕ) (z : R),
      f j * z ∈ Ideal.span ({f i ^ n} : Set R) → z ∈ Ideal.span ({f i ^ n} : Set R))
    (x : R) (hx : ∀ i ∈ L, x ∈ Ideal.span ({f i ^ a i} : Set R)) :
    x ∈ Ideal.span ({(L.map (fun i => f i ^ a i)).prod} : Set R) :=
  ideal_mem_lem_224 f a L hL h_step_hyp_41612 x hx

variable {X : Scheme.{u}}

theorem ideal_eq_lem_254 (x : X) : IsIdealPrimeAbsExistsPred4 (1 : X.IdealSheafData) x = ⊤ := by
  have h := schemes_curves_eq_of_ideal_lem_438 (1 : X.IdealSheafData) (⊤ : X.IdealSheafData) x
  rw [one_mul, ideal_eq_lem_360] at h
  refine le_antisymm le_top ?_
  rw [h]
  exact Ideal.mul_le.mpr (fun r hr s _ => Ideal.mul_mem_right s _ hr)

theorem schemes_curves_eq_of_ideal_lem_402 (L : List X.IdealSheafData) (x : X) :
    IsIdealPrimeAbsExistsPred4 L.prod x = (L.map (fun I => IsIdealPrimeAbsExistsPred4 I x)).prod := by
  induction L with
  | nil =>
      rw [List.prod_nil, List.map_nil, List.prod_nil, ideal_eq_lem_254 x, Ideal.one_eq_top]
  | cons J L ih =>
      rw [List.prod_cons, schemes_curves_eq_of_ideal_lem_438, ih, List.map_cons, List.prod_cons]

variable {k : Type u} [Field k]

@[reducible]
def IsIdealIdealExistsPred2 (p : X ⟶ Spec (CommRingCat.of k)) (D : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : SchemesCurvesNs632 p U n),
    idealSchemeIdealDef_4 D U = ⊤ ∨ ∃ j : Fin n, idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 {j}

theorem schemes_curves_prop_of_ideal_lem_72 (p : X ⟶ Spec (CommRingCat.of k))
    (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E) (D : X.IdealSheafData) (hD : D ∈ E) :
    IsIdealIdealExistsPred2 p D := by
  obtain ⟨i, hi, zmodZmodDef_138⟩ := List.getElem_of_mem hD
  obtain ⟨-, hpos⟩ := (schemes_curves_prop_of_ideal_scheme_lem_582 p E).mp hE
  intro x
  obtain ⟨U, hxU, m, c, a, -, hnone, hsome⟩ := SchemesCurvesNs908.convex_measure_exists_lem_112 (hpos x)
  refine ⟨U, hxU, m, c, ?_⟩
  cases hai : a i with
  | none =>
      left
      have h := hnone i hi hai
      rwa [zmodZmodDef_138] at h
  | some t =>
      right
      refine ⟨t, ?_⟩
      have h := hsome i hi t hai
      rwa [zmodZmodDef_138] at h

def idealIrredIdealDef (I : X.IdealSheafData) {C : Set X} (hC : IsIrreducible C) : ℕ :=
  (idealIdealDef_62 I hC.genericPoint).toNat

theorem schemes_curves_eq_of_ideal_irred_lem (I : X.IdealSheafData) {C : Set X} (hC : IsIrreducible C) :
    idealIrredIdealDef I hC = (idealIdealDef_62 I hC.genericPoint).toNat := rfl

theorem irred_eq_of_ideal_lem [IsLocallyNoetherian X] {D I : X.IdealSheafData} {C : Set X}
    (hC : SchemesCurvesNs534 D C) (hI : SchemesCurvesNs420 I) :
    (idealIrredIdealDef I hC.isIrreducible : ℕ∞) = idealIdealDef_62 I hC.isIrreducible.genericPoint := by
  have h : idealIdealDef_62 I hC.isIrreducible.genericPoint ≠ ⊤ :=
    hC.irred_ne_of_ideal_lem I hI
  rw [schemes_curves_eq_of_ideal_irred_lem, ENat.natCast_toNat h]

def idealIdealDef_66 (I D : X.IdealSheafData) (C : Set X) : X.IdealSheafData :=
  letI : Decidable (SchemesCurvesNs534 D C) := Classical.propDecidable _
  if h : SchemesCurvesNs534 D C then
    Scheme.IdealSheafData.vanishingIdeal (⟨C, h.closed_abs_mem_lem⟩ : TopologicalSpace.Closeds ↥X) ^
      idealIrredIdealDef I h.isIrreducible
  else ⊤

theorem schemes_curves_eq_of_ideal_lem_26 (I D : X.IdealSheafData) {C : Set X}
    (h : ¬ SchemesCurvesNs534 D C) : idealIdealDef_66 I D C = ⊤ :=
  @dif_neg (SchemesCurvesNs534 D C) (Classical.propDecidable (SchemesCurvesNs534 D C)) h
    X.IdealSheafData _ _

theorem ideal_irred_scheme_eq_lem (I D : X.IdealSheafData) {C : Set X}
    (h : SchemesCurvesNs534 D C) :
    idealIdealDef_66 I D C =
      Scheme.IdealSheafData.vanishingIdeal (⟨C, h.closed_abs_mem_lem⟩ : TopologicalSpace.Closeds ↥X) ^
        idealIrredIdealDef I h.isIrreducible := by
  unfold idealIdealDef_66
  exact dif_pos h

theorem schemes_curves_eq_of_ideal_lem_210 (I D : X.IdealSheafData) (C : Set X) {x : X}
    (hx : x ∉ C) : IsIdealPrimeAbsExistsPred4 (idealIdealDef_66 I D C) x = ⊤ := by
  by_cases hC : SchemesCurvesNs534 D C
  · have htop : IsIdealPrimeAbsExistsPred4 (Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hC.closed_abs_mem_lem⟩ : TopologicalSpace.Closeds ↥X)) x = ⊤ := by
      by_contra h
      have hmem : x ∈ ((Scheme.IdealSheafData.vanishingIdeal
          (⟨C, hC.closed_abs_mem_lem⟩ : TopologicalSpace.Closeds ↥X)).support : Set ↥X) :=
        (supp_iff_of_ideal_lem_14 _ x).mpr h
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hmem
      exact hx hmem
    rw [ideal_irred_scheme_eq_lem I D hC, schemes_curves_eq_of_ideal_lem_284, htop, ← Ideal.one_eq_top,
      one_pow]
  · rw [schemes_curves_eq_of_ideal_lem_26 I D hC, ideal_eq_lem_360]

theorem irred_eq_of_ideal_lem_8 [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) {D : X.IdealSheafData}
    (hD : IsIdealIdealExistsPred2 p D) {C : Set X} (hC : SchemesCurvesNs534 D C) {x : X}
    (hx : x ∈ C) :
    IsIdealPrimeAbsExistsPred4 (idealIdealDef_66 I D C) x =
      IsIdealPrimeAbsExistsPred4 D x ^ idealIrredIdealDef I hC.isIrreducible := by
  rw [ideal_irred_scheme_eq_lem I D hC, schemes_curves_eq_of_ideal_lem_284,
    hC.ideal_scheme_eq_lem_6 p hD x hx]

def idealDef_254 [TopologicalSpace.NoetherianSpace ↥X] (D : X.IdealSheafData) :
    Finset (Set X) :=
  (abs_finite_of_ideal_scheme_lem D).toFinset

def idealIdealDef_46 [TopologicalSpace.NoetherianSpace ↥X] (I D : X.IdealSheafData) :
    X.IdealSheafData :=
  (idealDef_254 D).inf (fun C => idealIdealDef_66 I D C)

theorem schemes_curves_eq_of_ideal_lem_174 [TopologicalSpace.NoetherianSpace ↥X] (I D : X.IdealSheafData) :
    idealIdealDef_46 I D = (idealDef_254 D).inf (fun C => idealIdealDef_66 I D C) := rfl

private theorem schemes_curves_le_of_ideal_scheme_lem_124 (a b : X.IdealSheafData) : a * b ≤ a := by
  rw [schemes_curves_le_of_ideal_scheme_lem_28]
  intro x
  rw [schemes_curves_eq_of_ideal_lem_438]
  exact Ideal.mul_le.mpr fun r hr s _ => Ideal.mul_mem_right s _ hr

private theorem schemes_curves_le_of_ideal_scheme_lem_14 (a b : X.IdealSheafData) : a * b ≤ b := by
  rw [schemes_curves_le_of_ideal_scheme_lem_28]
  intro x
  rw [schemes_curves_eq_of_ideal_lem_438]
  exact Ideal.mul_le.mpr fun r _ s hs => Ideal.mul_mem_left _ r hs

private theorem schemes_curves_eq_of_ideal_lem_24 (a b : X.IdealSheafData) (x : X)
    (ha : IsIdealPrimeAbsExistsPred4 a x = ⊤) (hb : IsIdealPrimeAbsExistsPred4 b x = ⊤) :
    IsIdealPrimeAbsExistsPred4 (a ⊓ b) x = ⊤ := by
  refine le_antisymm le_top ?_
  have hmono := schemes_curves_le_of_ideal_lem_36
    (le_inf (schemes_curves_le_of_ideal_scheme_lem_124 a b) (schemes_curves_le_of_ideal_scheme_lem_14 a b)) x
  rw [schemes_curves_eq_of_ideal_lem_438, ha, hb] at hmono
  have htop : (⊤ : Ideal (X.presheaf.stalk x)) * ⊤ = ⊤ := by
    rw [← Ideal.one_eq_top, one_mul]
  rwa [htop] at hmono

private theorem schemes_curves_mem_of_ideal_lem_2 {β : Type u} (f : β → X.IdealSheafData) (x : X)
    (s : Finset β) : (∀ b ∈ s, IsIdealPrimeAbsExistsPred4 (f b) x = ⊤) → IsIdealPrimeAbsExistsPred4 (s.inf f) x = ⊤ := by
  classical
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.inf_empty]
    exact ideal_eq_lem_360 x
  · intro a t ha ih hs
    rw [Finset.inf_insert]
    exact schemes_curves_eq_of_ideal_lem_24 _ _ x (hs a (Finset.mem_insert_self a t))
      (ih fun b hb => hs b (Finset.mem_insert_of_mem hb))

theorem schemes_curves_eq_of_ideal_supp_lem_8 [TopologicalSpace.NoetherianSpace ↥X]
    (I D : X.IdealSheafData) {x : X} (hx : x ∉ (D.support : Set X)) :
    IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I D) x = ⊤ := by
  rw [schemes_curves_eq_of_ideal_lem_174]
  refine schemes_curves_mem_of_ideal_lem_2 (fun C => idealIdealDef_66 I D C) x
    (idealDef_254 D) ?_
  intro C hC
  have h_poly_hyp_52 : SchemesCurvesNs534 D C :=
    (Set.Finite.mem_toFinset (abs_finite_of_ideal_scheme_lem D)).mp hC
  exact schemes_curves_eq_of_ideal_lem_210 I D C (fun hxC => hx (h_poly_hyp_52.supp_subset_fld hxC))

private theorem ideal_le_lem_104 :
    ∀ (L : List X.IdealSheafData) (a : X.IdealSheafData), a ∈ L → L.prod ≤ a := by
  intro L
  induction L with
  | nil =>
      intro a ha
      simp at ha
  | cons b L ih =>
      intro a ha
      rw [List.prod_cons]
      rcases List.mem_cons.mp ha with h | h
      · rw [h]
        exact schemes_curves_le_of_ideal_scheme_lem_124 _ _
      · exact le_trans (schemes_curves_le_of_ideal_scheme_lem_14 _ _) (ih a h)

private theorem schemes_curves_eq_lem_1178 {α : Type*} {M : Type*} [CommMonoid M]
    (g : α → M) (L : List α) (h : ∀ b ∈ L, g b = 1) : (L.map g).prod = 1 :=
  List.prod_eq_one fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact h a ha

private theorem schemes_curves_ne_lem_10 {α : Type*} {M : Type*} [CommMonoid M]
    (g : α → M) : ∀ (L : List α) (a : α), L.Nodup → a ∈ L →
      (∀ b ∈ L, b ≠ a → g b = 1) → (L.map g).prod = g a := by
  intro L
  induction L with
  | nil =>
      intro a _ ha _
      simp at ha
  | cons b L ih =>
      intro a hnd ha matrix_linear_le_lem_796
      rw [List.map_cons, List.prod_cons]
      rcases List.mem_cons.mp ha with h | h
      · have hL : (L.map g).prod = 1 := by
          refine schemes_curves_eq_lem_1178 g L ?_
          intro c hc
          refine matrix_linear_le_lem_796 c (List.mem_cons.mpr (Or.inr hc)) ?_
          intro hca
          exact absurd (show b ∈ L by rw [← h, ← hca]; exact hc) (List.nodup_cons.mp hnd).1
        rw [hL, mul_one, h]
      · have hb : g b = 1 := by
          refine matrix_linear_le_lem_796 b (List.mem_cons.mpr (Or.inl rfl)) ?_
          intro hba
          exact absurd (show b ∈ L by rw [hba]; exact h) (List.nodup_cons.mp hnd).1
        rw [hb, one_mul]
        exact ih a (List.nodup_cons.mp hnd).2 h
          (fun c hc => matrix_linear_le_lem_796 c (List.mem_cons.mpr (Or.inr hc)))

theorem irred_eq_of_ideal_lem_2 [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) {D : X.IdealSheafData}
    (hD : IsIdealIdealExistsPred2 p D) {C : Set X} (hC : SchemesCurvesNs534 D C) {x : X}
    (hx : x ∈ C) :
    IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I D) x = IsIdealPrimeAbsExistsPred4 D x ^ idealIrredIdealDef I hC.isIrreducible := by
  classical
  have h_step_hyp_9666 : ∀ C' : Set X, C' ∈ idealDef_254 D ↔ SchemesCurvesNs534 D C' := by
    intro C'
    simp only [idealDef_254, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hCS : C ∈ idealDef_254 D := (h_step_hyp_9666 C).mpr hC
  have h_step_hyp_55672 : IsIdealPrimeAbsExistsPred4 (idealIdealDef_66 I D C) x
      = IsIdealPrimeAbsExistsPred4 D x ^ idealIrredIdealDef I hC.isIrreducible :=
    irred_eq_of_ideal_lem_8 p I hD hC hx
  refine le_antisymm ?_ ?_
  · have h1 : idealIdealDef_46 I D ≤ idealIdealDef_66 I D C := by
      rw [schemes_curves_eq_of_ideal_lem_174]
      exact Finset.inf_le hCS
    have h2 := schemes_curves_le_of_ideal_lem_36 h1 x
    rwa [h_step_hyp_55672] at h2
  · have hle : ((idealDef_254 D).toList.map (fun C' => idealIdealDef_66 I D C')).prod
        ≤ idealIdealDef_46 I D := by
      rw [schemes_curves_eq_of_ideal_lem_174]
      refine Finset.le_inf ?_
      intro C' hC'
      exact ideal_le_lem_104 _ (idealIdealDef_66 I D C')
        (List.mem_map.mpr ⟨C', Finset.mem_toList.mpr hC', rfl⟩)
    have mvpoly_poly_tot_deg_le_lem_206 : IsIdealPrimeAbsExistsPred4
        ((idealDef_254 D).toList.map (fun C' => idealIdealDef_66 I D C')).prod x
        = IsIdealPrimeAbsExistsPred4 (idealIdealDef_66 I D C) x := by
      rw [schemes_curves_eq_of_ideal_lem_402, List.map_map]
      refine schemes_curves_ne_lem_10 (fun C' => IsIdealPrimeAbsExistsPred4 (idealIdealDef_66 I D C') x)
        ((idealDef_254 D).toList) C (Finset.nodup_toList _)
        (Finset.mem_toList.mpr hCS) ?_
      intro C' hC' coeff_ne_zero_of_val_lem
      show IsIdealPrimeAbsExistsPred4 (idealIdealDef_66 I D C') x = 1
      have h_mem_hyp_4326 : SchemesCurvesNs534 D C' := (h_step_hyp_9666 C').mp (Finset.mem_toList.mp hC')
      have hdisj : Disjoint C C' := hC.disjoint_eq_lem h_mem_hyp_4326 p hD (Ne.symm coeff_ne_zero_of_val_lem)
      have h_mem_hyp_1372 : x ∉ C' := Set.disjoint_left.mp hdisj hx
      rw [schemes_curves_eq_of_ideal_lem_210 I D C' h_mem_hyp_1372, Ideal.one_eq_top]
    have h3 := schemes_curves_le_of_ideal_lem_36 hle x
    rw [mvpoly_poly_tot_deg_le_lem_206, h_step_hyp_55672] at h3
    exact h3

def idealIdealDef_24 [TopologicalSpace.NoetherianSpace ↥X] (E : List X.IdealSheafData)
    (I : X.IdealSheafData) : X.IdealSheafData :=
  (E.map (fun D => idealIdealDef_46 I D)).prod

theorem schemes_curves_eq_of_ideal_lem_128 [TopologicalSpace.NoetherianSpace ↥X] (E : List X.IdealSheafData)
    (I : X.IdealSheafData) :
    idealIdealDef_24 E I = (E.map (fun D => idealIdealDef_46 I D)).prod := rfl

theorem schemes_curves_eq_of_ideal_lem_96 [TopologicalSpace.NoetherianSpace ↥X]
    (E : List X.IdealSheafData) (I : X.IdealSheafData) (x : X) :
    IsIdealPrimeAbsExistsPred4 (idealIdealDef_24 E I) x =
      (E.map (fun D => IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I D) x)).prod := by
  have h : idealIdealDef_24 E I = (E.map (fun D => idealIdealDef_46 I D)).prod := rfl
  rw [h, schemes_curves_eq_of_ideal_lem_402, List.map_map]
  rfl

private theorem schemes_curves_eq_of_ideal_lem_28 (I J : X.IdealSheafData) (W : X.affineOpens) :
    (I * J).ideal W = I.ideal W * J.ideal W := rfl

private theorem ideal_eq_of_scheme_lem_128 (W : X.affineOpens) :
    (⊤ : X.IdealSheafData).ideal W = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr (by simp)

private theorem ideal_eq_lem_248 (W : X.affineOpens) :
    (1 : X.IdealSheafData).ideal W = 1 := by
  rw [Ideal.one_eq_top]
  exact ideal_eq_of_scheme_lem_128 W

private theorem schemes_curves_eq_of_ideal_lem_186 (J : X.IdealSheafData) (n : ℕ)
    (W : X.affineOpens) : (J ^ n).ideal W = J.ideal W ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ideal_eq_lem_248 W
  | succ n ih => rw [pow_succ, pow_succ, schemes_curves_eq_of_ideal_lem_28, ih]

private theorem schemes_curves_eq_of_ideal_lem_76 (L : List X.IdealSheafData) (W : X.affineOpens) :
    L.prod.ideal W = (L.map (fun J => J.ideal W)).prod := by
  induction L with
  | nil => rw [List.prod_nil, List.map_nil, List.prod_nil]; exact ideal_eq_lem_248 W
  | cons J L ih =>
      rw [List.prod_cons, List.map_cons, List.prod_cons, schemes_curves_eq_of_ideal_lem_28, ih]

private theorem ideal_scheme_eq_of_closed_lem_4 (C : Set X) (h_subset_hyp_198 : IsClosed C) (W : X.affineOpens)
    (h : ∀ y : X, y ∈ (W : X.Opens) → y ∉ C) :
    (Scheme.IdealSheafData.vanishingIdeal
      (⟨C, h_subset_hyp_198⟩ : TopologicalSpace.Closeds ↥X)).ideal W = ⊤ := by
  refine (Ideal.eq_top_iff_one _).mpr ?_
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal]
  intro q hq
  have h_ne_zero_hyp_136 : (W.2.fromSpec).base q ∈ C := hq
  have h_step_hyp_62996 : (W.2.fromSpec).base q ∈ ((W : X.Opens) : Set ↥X) := by
    rw [← AlgebraicGeometry.IsAffineOpen.range_fromSpec W.2]
    exact Set.mem_range_self q
  have hmem : (W.2.fromSpec).base q ∈ (W : X.Opens) := h_step_hyp_62996
  exact absurd h_ne_zero_hyp_136 (h _ hmem)

private theorem schemes_curves_eq_of_ideal_lem_136 (I D : X.IdealSheafData) (C : Set X)
    (W : X.affineOpens) (h : ∀ y : X, y ∈ (W : X.Opens) → y ∉ C) :
    (idealIdealDef_66 I D C).ideal W = ⊤ := by
  by_cases hC : SchemesCurvesNs534 D C
  · rw [ideal_irred_scheme_eq_lem I D hC, schemes_curves_eq_of_ideal_lem_186,
      ideal_scheme_eq_of_closed_lem_4 C hC.closed_abs_mem_lem W h, ← Ideal.one_eq_top, one_pow]
  · rw [schemes_curves_eq_of_ideal_lem_26 I D hC]
    exact ideal_eq_of_scheme_lem_128 W

private theorem ideal_exists_lem_2 [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (I D : X.IdealSheafData)
    (hD : IsIdealIdealExistsPred2 p D) (x : X) :
    ∃ Ω : X.Opens, x ∈ Ω ∧ ∀ W : X.affineOpens, (W : X.Opens) ≤ Ω →
      ∃ g ∈ nonZeroDivisors Γ(X, (W : X.Opens)),
        (idealIdealDef_46 I D).ideal W = Ideal.span {g} := by
  classical
  have h_step_hyp_9666 : ∀ C' : Set X, C' ∈ idealDef_254 D ↔ SchemesCurvesNs534 D C' := by
    intro C'
    simp only [idealDef_254, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have h_le_hyp_14388 : ∀ W : X.affineOpens,
      (((idealDef_254 D).toList.map (fun C => idealIdealDef_66 I D C)).prod).ideal W
        ≤ (idealIdealDef_46 I D).ideal W := by
    intro W
    have hle : ((idealDef_254 D).toList.map (fun C => idealIdealDef_66 I D C)).prod
        ≤ idealIdealDef_46 I D := by
      rw [schemes_curves_eq_of_ideal_lem_174]
      refine Finset.le_inf ?_
      intro C' hC'
      exact ideal_le_lem_104 _ (idealIdealDef_66 I D C')
        (List.mem_map.mpr ⟨C', Finset.mem_toList.mpr hC', rfl⟩)
    exact hle W
  by_cases hx : ∃ C ∈ idealDef_254 D, x ∈ C
  · obtain ⟨C₀, h_step_hyp_17582, h_step_hyp_40916⟩ := hx
    have hC₀ : SchemesCurvesNs534 D C₀ := (h_step_hyp_9666 C₀).mp h_step_hyp_17582
    obtain ⟨V, hV, hxV, n, c, j, h_step_hyp_9514, h_step_hyp_25452, -, h_step_hyp_48690, -⟩ :=
      hC₀.ideal_supp_scheme_exists_lem p hD x h_step_hyp_40916
    refine ⟨V, hxV, ?_⟩
    intro W hWV
    refine ⟨(c.core_arithmetic_prop_of_inj_lem hWV).artinGaloisDef_50 j ^ idealIrredIdealDef I hC₀.isIrreducible,
      pow_mem (schemes_curves_mem_of_scheme_lem_6 W.2 (c.core_arithmetic_prop_of_inj_lem hWV) j) _, ?_⟩
    have hres : idealSchemeIdealDef_4 D (W : X.Opens) = (c.core_arithmetic_prop_of_inj_lem hWV).mvpolyPolyIdealDef_54 {j} :=
      schemes_curves_eq_of_ideal_lem_314 hWV c D {j} h_step_hyp_9514
    have h_step_hyp_6494 : D.ideal W = Ideal.span {(c.core_arithmetic_prop_of_inj_lem hWV).artinGaloisDef_50 j} := by
      have h1 := SchemesCurvesNs632.ideal_eq_lem_158 (c.core_arithmetic_prop_of_inj_lem hWV) W.2 D {j} hres
      simpa using h1
    have h_step_hyp_47956 : (idealIdealDef_66 I D C₀).ideal W
        = Ideal.span {(c.core_arithmetic_prop_of_inj_lem hWV).artinGaloisDef_50 j ^ idealIrredIdealDef I hC₀.isIrreducible} := by
      rw [ideal_irred_scheme_eq_lem I D hC₀, schemes_curves_eq_of_ideal_lem_186,
        h_step_hyp_48690 W hWV, h_step_hyp_6494, Ideal.span_singleton_pow]
    have h_step_hyp_4914 : ∀ C : Set X, C ∈ (idealDef_254 D).toList → C ≠ C₀ →
        (idealIdealDef_66 I D C).ideal W = ⊤ := by
      intro C h_poly_hyp_52 coeff_ne_zero_of_val_lem
      have h_step_hyp_61598 : SchemesCurvesNs534 D C := (h_step_hyp_9666 C).mp (Finset.mem_toList.mp h_poly_hyp_52)
      refine schemes_curves_eq_of_ideal_lem_136 I D C W ?_
      intro y hy h_step_hyp_36306
      have hyV : y ∈ V := hWV hy
      have h_mem_hyp_2138 : y ∈ (D.support : Set X) := h_step_hyp_61598.supp_subset_fld h_step_hyp_36306
      have h_mem_hyp_2490 : y ∈ C₀ := h_step_hyp_25452 y hyV h_mem_hyp_2138
      have hdisj : Disjoint C C₀ := h_step_hyp_61598.disjoint_eq_lem hC₀ p hD coeff_ne_zero_of_val_lem
      exact (Set.disjoint_left.mp hdisj h_step_hyp_36306) h_mem_hyp_2490
    have h_step_hyp_19312 : (((idealDef_254 D).toList.map
        (fun C => idealIdealDef_66 I D C)).prod).ideal W = (idealIdealDef_66 I D C₀).ideal W := by
      rw [schemes_curves_eq_of_ideal_lem_76, List.map_map]
      refine schemes_curves_ne_lem_10 (fun C => (idealIdealDef_66 I D C).ideal W)
        ((idealDef_254 D).toList) C₀ (Finset.nodup_toList _)
        (Finset.mem_toList.mpr h_step_hyp_17582) ?_
      intro C' hC' coeff_ne_zero_of_val_lem
      show (idealIdealDef_66 I D C').ideal W = 1
      rw [Ideal.one_eq_top]
      exact h_step_hyp_4914 C' hC' coeff_ne_zero_of_val_lem
    refine le_antisymm ?_ ?_
    · rw [← h_step_hyp_47956]
      have hle : idealIdealDef_46 I D ≤ idealIdealDef_66 I D C₀ := by
        rw [schemes_curves_eq_of_ideal_lem_174]
        exact Finset.inf_le h_step_hyp_17582
      exact hle W
    · rw [← h_step_hyp_47956, ← h_step_hyp_19312]
      exact h_le_hyp_14388 W
  · push Not at hx
    have hclosed : IsClosed (⋃ C ∈ (idealDef_254 D : Set (Set X)), C) := by
      refine Set.Finite.isClosed_biUnion (idealDef_254 D).finite_toSet ?_
      intro C hC
      exact ((h_step_hyp_9666 C).mp (Finset.mem_coe.mp hC)).closed_abs_mem_lem
    refine ⟨⟨(⋃ C ∈ (idealDef_254 D : Set (Set X)), C)ᶜ, hclosed.isOpen_compl⟩, ?_, ?_⟩
    · intro hmem
      rw [Set.mem_iUnion₂] at hmem
      obtain ⟨C, hC, hxC⟩ := hmem
      exact hx C (Finset.mem_coe.mp hC) hxC
    · intro W h_subset_hyp_130
      refine ⟨1, one_mem _, ?_⟩
      rw [Ideal.span_singleton_one]
      have core_arithmetic_eq_lem_7230 : ∀ C ∈ (idealDef_254 D).toList,
          (idealIdealDef_66 I D C).ideal W = 1 := by
        intro C hC
        rw [Ideal.one_eq_top]
        refine schemes_curves_eq_of_ideal_lem_136 I D C W ?_
        intro y hy h_step_hyp_36306
        have hyS : y ∈ (⋃ C' ∈ (idealDef_254 D : Set (Set X)), C') :=
          Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_toList.mp hC)) h_step_hyp_36306
        exact absurd hyS (h_subset_hyp_130 hy)
      have h_step_hyp_24124 : (((idealDef_254 D).toList.map
          (fun C => idealIdealDef_66 I D C)).prod).ideal W = ⊤ := by
        rw [schemes_curves_eq_of_ideal_lem_76, List.map_map, ← Ideal.one_eq_top]
        exact schemes_curves_eq_lem_1178 (fun C => (idealIdealDef_66 I D C).ideal W)
          ((idealDef_254 D).toList) core_arithmetic_eq_lem_7230
      refine le_antisymm le_top ?_
      rw [← h_step_hyp_24124]
      exact h_le_hyp_14388 W

private theorem ideal_exists_lem_20 [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (x : X) :
    ∀ L : List X.IdealSheafData, (∀ D ∈ L, IsIdealIdealExistsPred2 p D) →
      ∃ Ω : X.Opens, x ∈ Ω ∧ ∀ W : X.affineOpens, (W : X.Opens) ≤ Ω →
        ∃ g ∈ nonZeroDivisors Γ(X, (W : X.Opens)),
          ((L.map (fun D => idealIdealDef_46 I D)).prod).ideal W = Ideal.span {g} := by
  intro L
  induction L with
  | nil =>
      intro _
      refine ⟨⊤, trivial, ?_⟩
      intro W _
      refine ⟨1, one_mem _, ?_⟩
      rw [List.map_nil, List.prod_nil, Ideal.span_singleton_one]
      exact ideal_eq_of_scheme_lem_128 W
  | cons D L ih =>
      intro hmem
      obtain ⟨Ω₁, h_step_hyp_55356, h₁⟩ := ideal_exists_lem_2 p I D
        (hmem D (List.mem_cons.mpr (Or.inl rfl))) x
      obtain ⟨Ω₂, h_step_hyp_5534, h₂⟩ := ih (fun D' hD' => hmem D' (List.mem_cons.mpr (Or.inr hD')))
      refine ⟨Ω₁ ⊓ Ω₂, ⟨h_step_hyp_55356, h_step_hyp_5534⟩, ?_⟩
      intro W hW
      obtain ⟨g₁, hg₁, he₁⟩ := h₁ W (le_trans hW inf_le_left)
      obtain ⟨g₂, hg₂, he₂⟩ := h₂ W (le_trans hW inf_le_right)
      refine ⟨g₁ * g₂, mul_mem hg₁ hg₂, ?_⟩
      rw [List.map_cons, List.prod_cons, schemes_curves_eq_of_ideal_lem_28, he₁, he₂,
        Ideal.span_singleton_mul_span_singleton]

theorem schemes_curves_prop_of_ideal_lem [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (I : X.IdealSheafData)
    (hE : SchemesCurvesNs108 p E) : SchemesCurvesNs714 (idealIdealDef_24 E I) := by
  intro x
  obtain ⟨Ω, h_mem_hyp_2324, h_step_hyp_61992⟩ := ideal_exists_lem_20 p I x E
    (fun D hD => schemes_curves_prop_of_ideal_lem_72 p E hE D hD)
  obtain ⟨U, hxU⟩ := Scheme.schemes_curves_mem_of_scheme_lem_12 x
  have hU : IsAffineOpen (U : X.Opens) := U.2
  obtain ⟨f, h_val_hyp_300, hxf⟩ := hU.exists_basicOpen_le (⟨x, h_mem_hyp_2324⟩ : ↥Ω) hxU
  obtain ⟨g, hg, h_norm_hyp_92⟩ := h_step_hyp_61992 (X.affineBasicOpen f) h_val_hyp_300
  refine ⟨X.affineBasicOpen f, g, hxf, hg, ?_⟩
  rw [schemes_curves_eq_of_ideal_lem_128]
  exact h_norm_hyp_92

private theorem schemes_curves_le_lem_12 (n : ℕ) (b : ℕ∞) (h : ¬ b ≤ (n : ℕ∞)) :
    ((n + 1 : ℕ) : ℕ∞) ≤ b := by
  rw [Nat.cast_succ]
  exact ENat.natCast_add_one_le_iff.2 (not_le.mp h)

private theorem schemes_curves_ne_lem_30 {α : Type*} {M : Type*} [CommMonoid M] (g : α → M) :
    ∀ (L : List α) (i : ℕ) (hi : i < L.length),
      (∀ (j : ℕ) (hj : j < L.length), j ≠ i → g L[j] = 1) → (L.map g).prod = g L[i] := by
  intro L
  induction L with
  | nil =>
      intro i hi
      exact absurd hi (by simp only [List.length_nil]; omega)
  | cons b L ih =>
      intro i hi matrix_linear_le_lem_796
      cases i with
      | zero =>
          have h1 : (L.map g).prod = 1 := by
            refine schemes_curves_eq_lem_1178 g L ?_
            intro y hy
            obtain ⟨j, hj, h_step_hyp_25694⟩ := List.getElem_of_mem hy
            have h2 := matrix_linear_le_lem_796 (j + 1) (by simp only [List.length_cons]; omega) (by omega)
            rw [← h_step_hyp_25694]
            simpa using h2
          show (List.map g (b :: L)).prod = g b
          rw [List.map_cons, List.prod_cons, h1, mul_one]
      | succ i =>
          have hi' : i < L.length := by
            simp only [List.length_cons] at hi
            omega
          have hb : g b = 1 := by
            have h0 := matrix_linear_le_lem_796 0 (by simp only [List.length_cons]; omega) (by omega)
            simpa using h0
          have h_prod_mem_hyp_4 : (L.map g).prod = g L[i] := by
            refine ih i hi' ?_
            intro j hj hji
            have h2 := matrix_linear_le_lem_796 (j + 1) (by simp only [List.length_cons]; omega) (by omega)
            simpa using h2
          show (List.map g (b :: L)).prod = g L[i]
          rw [List.map_cons, List.prod_cons, hb, one_mul]
          exact h_prod_mem_hyp_4

private theorem schemes_curves_not_of_ideal_supp_lem_4 (p : X ⟶ Spec (CommRingCat.of k))
    {V : X.Opens} (hV : IsAffineOpen V) {m : ℕ} (c : SchemesCurvesNs632 p V m)
    {D D' : X.IdealSheafData} {t s : Fin m} (primeSpectrumIdealPrimeDef : t ≠ s)
    (h_step_hyp_9514 : idealSchemeIdealDef_4 D V = c.mvpolyPolyIdealDef_54 {t})
    (h_step_hyp_22624 : idealSchemeIdealDef_4 D' V = c.mvpolyPolyIdealDef_54 {s})
    {x : ↥X} (hx : x ∈ V)
    (hmax : IsIdealPrimeAbsExistsPred4 D x = IsLocalRing.maximalIdeal (X.presheaf.stalk x))
    (h_step_hyp_41392 : x ∈ D'.support) : False := by
  classical
  have h_step_hyp_63082 : IsIdealPrimeAbsExistsPred4 D x =
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.artinGaloisDef_50 t)} : Set (X.presheaf.stalk x)) :=
    ideal_eq_lem_428 p hV c t D h_step_hyp_9514 x hx
  have h_step_hyp_52094 : IsIdealPrimeAbsExistsPred4 D' x =
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.artinGaloisDef_50 s)} : Set (X.presheaf.stalk x)) :=
    ideal_eq_lem_428 p hV c s D' h_step_hyp_22624 x hx
  have hle : IsIdealPrimeAbsExistsPred4 D' x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    (ideal_supp_iff_lem D' x).mp h_step_hyp_41392
  have hmem : (X.presheaf.germ V x hx).hom (c.artinGaloisDef_50 s) ∈ IsIdealPrimeAbsExistsPred4 D x := by
    rw [hmax]
    refine hle ?_
    rw [h_step_hyp_52094]
    exact Ideal.mem_span_singleton_self _
  rw [h_step_hyp_63082, Ideal.mem_span_singleton'] at hmem
  obtain ⟨g, hg⟩ := hmem
  let : Algebra Γ(X, V) (X.presheaf.stalk x) := (X.presheaf.germ V x hx).hom.toAlgebra
  have h_step_hyp_18610 : IsLocalization (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) := hV.isLocalization_stalk ⟨x, hx⟩
  have halg : (algebraMap Γ(X, V) (X.presheaf.stalk x)) = (X.presheaf.germ V x hx).hom := rfl
  obtain ⟨w, hw⟩ := IsLocalization.surj
    (M := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl) g
  have hw' : g * (X.presheaf.germ V x hx).hom (w.2 : Γ(X, V))
      = (X.presheaf.germ V x hx).hom w.1 := by
    rw [← halg]
    exact hw
  have heq : (algebraMap Γ(X, V) (X.presheaf.stalk x)) ((w.2 : Γ(X, V)) * c.artinGaloisDef_50 s)
      = (algebraMap Γ(X, V) (X.presheaf.stalk x)) (w.1 * c.artinGaloisDef_50 t) := by
    rw [map_mul, map_mul, halg, ← hg, ← hw']
    ring
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v : (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl,
      (v : Γ(X, V)) * ((w.2 : Γ(X, V)) * c.artinGaloisDef_50 s)
        = (v : Γ(X, V)) * (w.1 * c.artinGaloisDef_50 t) :=
    (IsLocalization.eq_iff_exists (M := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)
      (S := X.presheaf.stalk x)).mp heq
  have h_mem_hyp_2074 : ((v : Γ(X, V)) * (w.2 : Γ(X, V))) ∈ Ideal.span ({c.artinGaloisDef_50 t} : Set Γ(X, V)) := by
    refine ideal_mem_lem_138 hV c primeSpectrumIdealPrimeDef ((v : Γ(X, V)) * (w.2 : Γ(X, V))) ?_
    have hmul : c.artinGaloisDef_50 s * ((v : Γ(X, V)) * (w.2 : Γ(X, V)))
        = ((v : Γ(X, V)) * w.1) * c.artinGaloisDef_50 t := by linear_combination core_arithmetic_eq_lem_15176
    rw [hmul]
    exact Ideal.mem_span_singleton'.mpr ⟨(v : Γ(X, V)) * w.1, rfl⟩
  have hunit : IsUnit ((X.presheaf.germ V x hx).hom ((v : Γ(X, V)) * (w.2 : Γ(X, V)))) := by
    rw [← halg, map_mul]
    exact (IsLocalization.map_units (X.presheaf.stalk x) v).mul
      (IsLocalization.map_units (X.presheaf.stalk x) w.2)
  have hfin : (X.presheaf.germ V x hx).hom ((v : Γ(X, V)) * (w.2 : Γ(X, V)))
      ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
    rw [← hmax, h_step_hyp_63082]
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp h_mem_hyp_2074
    refine Ideal.mem_span_singleton'.mpr ⟨(X.presheaf.germ V x hx).hom z, ?_⟩
    rw [← map_mul, hz]
  exact (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hfin)) hunit

private theorem irred_eq_of_ideal_lem_6 [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (I : X.IdealSheafData)
    (hE : SchemesCurvesNs108 p E) {D : X.IdealSheafData} (hD : D ∈ E) {C : Set X}
    (hC : SchemesCurvesNs534 D C) :
    IsIdealPrimeAbsExistsPred4 (idealIdealDef_24 E I) hC.isIrreducible.genericPoint =
      IsIdealPrimeAbsExistsPred4 D hC.isIrreducible.genericPoint ^ idealIrredIdealDef I hC.isIrreducible := by
  classical
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390, h_mem_hyp_184⟩ := List.getElem_of_mem hD
  have hloc : IsIdealIdealExistsPred2 p D := schemes_curves_prop_of_ideal_lem_72 p E hE D hD
  obtain ⟨-, hpos⟩ := (schemes_curves_prop_of_ideal_scheme_lem_582 p E).mp hE
  obtain ⟨U, h_mem_hyp_1120, m, c, a, hinj, hnone, hsome⟩ :=
    SchemesCurvesNs908.convex_measure_exists_lem_112 (hpos hC.isIrreducible.genericPoint)
  have h_irred_hyp_88 : IsIdealPrimeAbsExistsPred4 D hC.isIrreducible.genericPoint
      = IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    ideal_eq_of_irred_lem p D hloc hC.isIrreducible hC.supp_subset_fld hC.maximal
  have h_eq_hyp_2760 : hC.isIrreducible.genericPoint ∈ D.support := hC.irred_supp_mem_lem
  obtain ⟨t, hat⟩ : ∃ t : Fin m, a i0 = some t := by
    cases hai : a i0 with
    | none =>
        refine absurd h_eq_hyp_2760 (supp_prop_of_ideal_scheme_lem_2 D U ?_ _ h_mem_hyp_1120)
        rw [← h_mem_hyp_184]
        exact hnone i0 matrix_linear_eq_zero_lem_1390 hai
    | some t =>
        refine ⟨t, ?_⟩
        simp
  have h_step_hyp_40914 : idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 {t} := by
    rw [← h_mem_hyp_184]
    exact hsome i0 matrix_linear_eq_zero_lem_1390 t hat
  have h_step_hyp_4914 : ∀ (j : ℕ) (hj : j < E.length), j ≠ i0 →
      hC.isIrreducible.genericPoint ∉ (E[j].support : Set ↥X) := by
    intro j hj h_step_hyp_9842 hmem
    cases haj : a j with
    | none =>
        exact supp_prop_of_ideal_scheme_lem_2 E[j] U (hnone j hj haj) _ h_mem_hyp_1120 hmem
    | some s =>
        have primeSpectrumIdealPrimeDef : t ≠ s := by
          intro h
          exact h_step_hyp_9842 (hinj j hj i0 matrix_linear_eq_zero_lem_1390 t (by rw [haj, h]) hat)
        have h_mem_hyp_2002 : hC.isIrreducible.genericPoint ∈ E[j].support := hmem
        have h_ne_hyp_106 : hC.isIrreducible.genericPoint ∈ (⨆ W : X.affineOpens, (W : X.Opens)) := by
          rw [AlgebraicGeometry.iSup_affineOpens_eq_top X]
          trivial
        obtain ⟨W, h_mem_hyp_86⟩ := TopologicalSpace.Opens.mem_iSup.mp h_ne_hyp_106
        obtain ⟨f, hfU, h_mem_hyp_2476⟩ :=
          W.2.exists_basicOpen_le (⟨hC.isIrreducible.genericPoint, h_mem_hyp_1120⟩ : ↥U) h_mem_hyp_86
        have h_irred_mem_hyp_2 : hC.isIrreducible.genericPoint ∈ X.basicOpen f := h_mem_hyp_2476
        have h_step_hyp_28078 : IsAffineOpen (X.basicOpen f) := W.2.basicOpen f
        exact schemes_curves_not_of_ideal_supp_lem_4 p h_step_hyp_28078 (c.core_arithmetic_prop_of_inj_lem hfU) primeSpectrumIdealPrimeDef
          (schemes_curves_eq_of_ideal_lem_314 hfU c D {t} h_step_hyp_40914)
          (schemes_curves_eq_of_ideal_lem_314 hfU c E[j] {s} (hsome j hj s haj))
          h_irred_mem_hyp_2 h_irred_hyp_88 h_mem_hyp_2002
  have mvpoly_poly_tot_deg_le_lem_206 : (E.map (fun D' => IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I D') hC.isIrreducible.genericPoint)).prod
      = IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I E[i0]) hC.isIrreducible.genericPoint := by
    refine schemes_curves_ne_lem_30
      (fun D' => IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I D') hC.isIrreducible.genericPoint) E i0 matrix_linear_eq_zero_lem_1390 ?_
    intro j hj h_step_hyp_9842
    show IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I E[j]) hC.isIrreducible.genericPoint = 1
    have h1 : IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I E[j]) hC.isIrreducible.genericPoint = ⊤ :=
      schemes_curves_eq_of_ideal_supp_lem_8 I E[j] (h_step_hyp_4914 j hj h_step_hyp_9842)
    rw [h1, Ideal.one_eq_top]
  rw [schemes_curves_eq_of_ideal_lem_96, mvpoly_poly_tot_deg_le_lem_206, h_mem_hyp_184,
    irred_eq_of_ideal_lem_2 p I hloc hC hC.schemes_curves_exists_lem_304]

theorem irred_eq_of_ideal_lem_4 [TopologicalSpace.NoetherianSpace ↥X]
    [IsLocallyNoetherian X] (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (I : X.IdealSheafData) (hE : SchemesCurvesNs108 p E)
    (hI : SchemesCurvesNs420 I) {D : X.IdealSheafData} (hD : D ∈ E) {C : Set X}
    (hC : SchemesCurvesNs534 D C) :
    idealIdealDef_62 (idealIdealDef_24 E I) hC.isIrreducible.genericPoint =
      (idealIrredIdealDef I hC.isIrreducible : ℕ∞) := by
  classical
  have hloc : IsIdealIdealExistsPred2 p D := schemes_curves_prop_of_ideal_lem_72 p E hE D hD
  have h_irred_hyp_88 : IsIdealPrimeAbsExistsPred4 D hC.isIrreducible.genericPoint
      = IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    ideal_eq_of_irred_lem p D hloc hC.isIrreducible hC.supp_subset_fld hC.maximal
  have h_step_hyp_11550 : IsIdealPrimeAbsExistsPred4 (idealIdealDef_24 E I) hC.isIrreducible.genericPoint
      = IsIdealPrimeAbsExistsPred4 D hC.isIrreducible.genericPoint ^ idealIrredIdealDef I hC.isIrreducible :=
    irred_eq_of_ideal_lem_6 p E I hE hD hC
  have hmono : IsIdealPrimeAbsExistsPred4 (idealIdealDef_24 E I) hC.isIrreducible.genericPoint
      = IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint)
        ^ idealIrredIdealDef I hC.isIrreducible := by
    rw [h_step_hyp_11550, h_irred_hyp_88]
  have h_le_hyp_10178 : idealIdealDef_62 I hC.isIrreducible.genericPoint
      = ((idealIrredIdealDef I hC.isIrreducible : ℕ) : ℕ∞) :=
    (irred_eq_of_ideal_lem hC hI).symm
  have h3 : IsIdealPrimeAbsExistsPred4 I hC.isIrreducible.genericPoint
      ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint)
        ^ idealIrredIdealDef I hC.isIrreducible := by
    rw [← h_irred_hyp_88]
    exact schemes_curves_prop_of_ideal_irred_lem p D hloc hC.isIrreducible
      hC.supp_subset_fld hC.maximal I (idealIrredIdealDef I hC.isIrreducible)
      (le_of_eq h_le_hyp_10178.symm) hC.isIrreducible.genericPoint hC.schemes_curves_exists_lem_304
  refine le_antisymm ?_ ((ideal_iff_lem_20 _ _ _).mpr (le_of_eq hmono))
  by_contra hcon
  have h2 : ((idealIrredIdealDef I hC.isIrreducible + 1 : ℕ) : ℕ∞)
      ≤ idealIdealDef_62 (idealIdealDef_24 E I) hC.isIrreducible.genericPoint :=
    schemes_curves_le_lem_12 (idealIrredIdealDef I hC.isIrreducible) _ hcon
  rw [ideal_iff_lem_20, hmono] at h2
  exact schemes_curves_not_of_ideal_irred_lem p D hloc hC.isIrreducible hC.supp_subset_fld
    hC.maximal I (idealIrredIdealDef I hC.isIrreducible) h_le_hyp_10178
    (by rw [h_irred_hyp_88]; exact le_trans h3 h2)

def idealIdealDef_72 [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (E : List X.IdealSheafData) (I : X.IdealSheafData) : X.IdealSheafData :=
  idealIdealDef_34 I (idealIdealDef_24 E I)

theorem schemes_curves_eq_of_ideal_lem_414 [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (E : List X.IdealSheafData) (I : X.IdealSheafData) :
    idealIdealDef_72 E I = idealIdealDef_34 I (idealIdealDef_24 E I) := rfl

private theorem ideal_lt_lem_8 {R : Type*} [CommRing R] {α : Type*}
    (F : α → Ideal R) :
    ∀ (L : List α) (g : ℕ → R),
      (∀ (i : ℕ) (h : i < L.length), F L[i] = Ideal.span ({g i} : Set R)) →
      (∀ (i : ℕ), i < L.length → ∀ (j : ℕ), j < L.length → i ≠ j →
        ∀ (n : ℕ) (w : R), g j * w ∈ Ideal.span ({g i ^ n} : Set R) →
          w ∈ Ideal.span ({g i ^ n} : Set R)) →
      ∀ z : R, (∀ (i : ℕ), i < L.length → z ∈ Ideal.span ({g i} : Set R)) →
        z ∈ (L.map F).prod := by
  intro L
  induction L with
  | nil =>
      intro g _ _ z _
      rw [List.map_nil, List.prod_nil, Ideal.one_eq_top]
      exact Submodule.mem_top
  | cons b L ih =>
      intro g hF hcan z hz
      have polynomial_rings_eq_lem_496 : F b = Ideal.span ({g 0} : Set R) := by
        have h := hF 0 (by simp only [List.length_cons]; omega)
        simpa using h
      have h_step_hyp_21172 : z ∈ Ideal.span ({g 0} : Set R) :=
        hz 0 (by simp only [List.length_cons]; omega)
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp h_step_hyp_21172
      have hzy : z = g 0 * y := by rw [← hy]; ring
      have h_mem_hyp_510 : y ∈ (L.map F).prod := by
        refine ih (fun i => g (i + 1)) ?_ ?_ y ?_
        · intro i h
          have h2 := hF (i + 1) (by simp only [List.length_cons]; omega)
          simpa using h2
        · intro i hi j hj hij n w hw
          exact hcan (i + 1) (by simp only [List.length_cons]; omega) (j + 1)
            (by simp only [List.length_cons]; omega) (by omega) n w hw
        · intro i h
          have hzi : z ∈ Ideal.span ({g (i + 1)} : Set R) :=
            hz (i + 1) (by simp only [List.length_cons]; omega)
          have h_ideal_mem_hyp : g 0 * y ∈ Ideal.span ({g (i + 1) ^ 1} : Set R) := by
            rw [pow_one, ← hzy]
            exact hzi
          have h3 := hcan (i + 1) (by simp only [List.length_cons]; omega) 0
            (by simp only [List.length_cons]; omega) (by omega) 1 y h_ideal_mem_hyp
          rwa [pow_one] at h3
      have hg0 : g 0 ∈ F b := by
        rw [polynomial_rings_eq_lem_496]
        exact Ideal.mem_span_singleton_self _
      rw [List.map_cons, List.prod_cons, hzy]
      exact Ideal.mul_mem_mul hg0 h_mem_hyp_510

private theorem ideal_mem_lem_4 {S : Type*} [CommRing S] {q : Submonoid S}
    {A : Type*} [CommRing A] [Algebra S A] [IsLocalization q A] (b d : S)
    (hcan : ∀ w : S, b * w ∈ Ideal.span ({d} : Set S) → w ∈ Ideal.span ({d} : Set S))
    (z : A) (hz : algebraMap S A b * z ∈ Ideal.span ({algebraMap S A d} : Set A)) :
    z ∈ Ideal.span ({algebraMap S A d} : Set A) := by
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hz
  obtain ⟨⟨z₀, w₁⟩, hz₁⟩ := IsLocalization.surj (M := q) (S := A) z
  obtain ⟨⟨u₀, w₂⟩, hu₁⟩ := IsLocalization.surj (M := q) (S := A) u
  have key : algebraMap S A (b * z₀ * (w₂ : S)) = algebraMap S A (d * u₀ * (w₁ : S)) := by
    simp only [map_mul]
    linear_combination (-(algebraMap S A b) * algebraMap S A (w₂ : S)) * hz₁ +
      (algebraMap S A d * algebraMap S A (w₁ : S)) * hu₁ +
      (-(algebraMap S A (w₁ : S)) * algebraMap S A (w₂ : S)) * hu
  obtain ⟨cc, hcc⟩ := (IsLocalization.eq_iff_exists (M := q) (S := A)).mp key
  have hmem : b * (z₀ * (w₂ : S) * (cc : S)) ∈ Ideal.span ({d} : Set S) :=
    Ideal.mem_span_singleton'.mpr ⟨u₀ * (w₁ : S) * (cc : S), by linear_combination -hcc⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Ideal.mem_span_singleton'.mp (hcan _ hmem)
  have core_arithmetic_exists_lem_630 : z * algebraMap S A ((w₁ : S) * (w₂ : S) * (cc : S)) ∈
      Ideal.span ({algebraMap S A d} : Set A) := by
    refine Ideal.mem_span_singleton'.mpr ⟨algebraMap S A v, ?_⟩
    have core_arithmetic_eq_lem_23628 : algebraMap S A (z₀ * (w₂ : S) * (cc : S)) = algebraMap S A (v * d) := by rw [core_arithmetic_eq_lem_15176]
    simp only [map_mul] at core_arithmetic_eq_lem_23628 ⊢
    linear_combination -core_arithmetic_eq_lem_23628 - (algebraMap S A (w₂ : S) * algebraMap S A (cc : S)) * hz₁
  have hunit : IsUnit (algebraMap S A ((w₁ : S) * (w₂ : S) * (cc : S))) := by
    have h1 := IsLocalization.map_units (M := q) (S := A) w₁
    have h2 := IsLocalization.map_units (M := q) (S := A) w₂
    have h3 := IsLocalization.map_units (M := q) (S := A) cc
    rw [map_mul, map_mul]
    exact (h1.mul h2).mul h3
  obtain ⟨norm_sum_le_lem_4, h_submodule_mem_hyp_8⟩ := hunit
  have h7 := (Ideal.span ({algebraMap S A d} : Set A)).mul_mem_right ((norm_sum_le_lem_4⁻¹ : Aˣ) : A) core_arithmetic_exists_lem_630
  rw [mul_assoc, ← h_submodule_mem_hyp_8, Units.mul_inv, mul_one] at h7
  exact h7

private theorem ideal_mem_lem_58 (p : X ⟶ Spec (CommRingCat.of k))
    {V : X.Opens} (hV : IsAffineOpen V) {m : ℕ} (c : SchemesCurvesNs632 p V m) {x : X} (hx : x ∈ V)
    {i j : Fin m} (hij : i ≠ j) (N : ℕ) (z : X.presheaf.stalk x)
    (hz : (X.presheaf.germ V x hx).hom (c.artinGaloisDef_50 j) * z ∈
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.artinGaloisDef_50 i) ^ N} : Set (X.presheaf.stalk x))) :
    z ∈ Ideal.span ({(X.presheaf.germ V x hx).hom (c.artinGaloisDef_50 i) ^ N} :
      Set (X.presheaf.stalk x)) := by
  let : Algebra Γ(X, V) (X.presheaf.stalk x) := (X.presheaf.germ V x hx).hom.toAlgebra
  have : IsLocalization (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (X.presheaf.stalk x) :=
    hV.isLocalization_stalk ⟨x, hx⟩
  have mvpoly_poly_coeff_eq_lem_106 : ∀ y : Γ(X, V), algebraMap Γ(X, V) (X.presheaf.stalk x) y =
      (X.presheaf.germ V x hx).hom y := fun _ => rfl
  have deriv_coeff_nat_deg_le_lem_6 : algebraMap Γ(X, V) (X.presheaf.stalk x) (c.artinGaloisDef_50 i ^ N) =
      (X.presheaf.germ V x hx).hom (c.artinGaloisDef_50 i) ^ N := by
    rw [map_pow, mvpoly_poly_coeff_eq_lem_106]
  have h_eq_hyp_1326 := ideal_mem_lem_4
    (q := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl) (c.artinGaloisDef_50 j) (c.artinGaloisDef_50 i ^ N)
    (fun w hw => ideal_mem_lem_26 hV c hij N w hw) z
    (by rw [deriv_coeff_nat_deg_le_lem_6, mvpoly_poly_coeff_eq_lem_106]; exact hz)
  rwa [deriv_coeff_nat_deg_le_lem_6] at h_eq_hyp_1326

theorem schemes_curves_eq_of_ideal_lem_364 [TopologicalSpace.NoetherianSpace ↥X]
    [IsLocallyNoetherian X] (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (I : X.IdealSheafData) (hE : SchemesCurvesNs108 p E) :
    idealIdealDef_24 E I * idealIdealDef_72 E I = I := by
  have hM : SchemesCurvesNs714 (idealIdealDef_24 E I) :=
    schemes_curves_prop_of_ideal_lem p E I hE
  have hIM : I ≤ idealIdealDef_24 E I := by
    rw [schemes_curves_le_of_ideal_scheme_lem_28]
    intro x
    obtain ⟨-, h_step_hyp_24578⟩ := (schemes_curves_prop_of_ideal_scheme_lem_582 p E).mp hE
    obtain ⟨U, hxU, m, c, matrix_linear_eq_lem_2192, hinj, hnone, hsome⟩ := SchemesCurvesNs908.convex_measure_exists_lem_112 (h_step_hyp_24578 x)
    obtain ⟨V, h_step_hyp_28078, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hxU
    have h_step_hyp_17138 : ∀ i : ℕ, ∃ complexAnalyticDef_42 : X.presheaf.stalk x, ∀ h : i < E.length,
        IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I (E[i]'h)) x = Ideal.span ({complexAnalyticDef_42} : Set (X.presheaf.stalk x)) ∧
        IsIdealPrimeAbsExistsPred4 I x ≤ Ideal.span ({complexAnalyticDef_42} : Set (X.presheaf.stalk x)) ∧
        (complexAnalyticDef_42 = 1 ∨ ∃ (t : Fin m) (matrix_det_ne_zero_of_lin_indep_lem_4 : ℕ), matrix_linear_eq_lem_2192 i = some t ∧
          complexAnalyticDef_42 = (X.presheaf.germ V x hxV).hom ((c.core_arithmetic_prop_of_inj_lem hVU).artinGaloisDef_50 t) ^ matrix_det_ne_zero_of_lin_indep_lem_4) := by
      intro i
      by_cases hi : i < E.length
      · by_cases hxs : x ∈ (((E[i]'hi)).support : Set ↥X)
        · have h_step_hyp_19608 : IsIdealIdealExistsPred2 p (E[i]'hi) :=
            schemes_curves_prop_of_ideal_lem_72 p E hE (E[i]'hi) (List.getElem_mem hi)
          obtain ⟨C, hC, hxC⟩ := schemes_curves_mem_of_ideal_supp_lem_2 (E[i]'hi) x hxs
          have h_step_hyp_51478 : ∃ t : Fin m, matrix_linear_eq_lem_2192 i = some t := by
            by_contra hcon
            push Not at hcon
            have h_mem_hyp_3240 : matrix_linear_eq_lem_2192 i = none := by
              cases hca : matrix_linear_eq_lem_2192 i with
              | none => rfl
              | some t => exact absurd hca (hcon t)
            exact absurd hxs (supp_prop_of_ideal_scheme_lem_2 (E[i]'hi) U
              (hnone i hi h_mem_hyp_3240) x hxU)
          obtain ⟨t, prop_fld_1970⟩ := h_step_hyp_51478
          have h_step_hyp_40914 : idealSchemeIdealDef_4 (E[i]'hi) U = c.mvpolyPolyIdealDef_54 {t} := hsome i hi t prop_fld_1970
          have h_step_hyp_9514 : idealSchemeIdealDef_4 (E[i]'hi) V = (c.core_arithmetic_prop_of_inj_lem hVU).mvpolyPolyIdealDef_54 {t} :=
            schemes_curves_eq_of_ideal_lem_314 hVU c (E[i]'hi) {t} h_step_hyp_40914
          have hst : IsIdealPrimeAbsExistsPred4 (E[i]'hi) x =
              Ideal.span ({(X.presheaf.germ V x hxV).hom ((c.core_arithmetic_prop_of_inj_lem hVU).artinGaloisDef_50 t)} :
                Set (X.presheaf.stalk x)) :=
            ideal_eq_lem_428 p h_step_hyp_28078 (c.core_arithmetic_prop_of_inj_lem hVU) t (E[i]'hi) h_step_hyp_9514 x hxV
          have hA : IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I (E[i]'hi)) x =
              Ideal.span ({(X.presheaf.germ V x hxV).hom ((c.core_arithmetic_prop_of_inj_lem hVU).artinGaloisDef_50 t) ^
                idealIrredIdealDef I hC.isIrreducible} : Set (X.presheaf.stalk x)) := by
            rw [irred_eq_of_ideal_lem_2 p I h_step_hyp_19608 hC hxC, hst, Ideal.span_singleton_pow]
          have hB : IsIdealPrimeAbsExistsPred4 I x ≤
              Ideal.span ({(X.presheaf.germ V x hxV).hom ((c.core_arithmetic_prop_of_inj_lem hVU).artinGaloisDef_50 t) ^
                idealIrredIdealDef I hC.isIrreducible} : Set (X.presheaf.stalk x)) := by
            have hn : ((idealIrredIdealDef I hC.isIrreducible : ℕ) : ℕ∞) ≤
                idealIdealDef_62 I hC.isIrreducible.genericPoint := by
              rw [schemes_curves_eq_of_ideal_irred_lem]
              exact ENat.natCast_toNat_le_self _
            have hle := schemes_curves_prop_of_ideal_irred_lem p (E[i]'hi) h_step_hyp_19608
              hC.isIrreducible hC.supp_subset_fld hC.maximal I
              (idealIrredIdealDef I hC.isIrreducible) hn x hxC
            rwa [hst, Ideal.span_singleton_pow] at hle
          exact ⟨(X.presheaf.germ V x hxV).hom ((c.core_arithmetic_prop_of_inj_lem hVU).artinGaloisDef_50 t) ^
            idealIrredIdealDef I hC.isIrreducible,
            fun _ => ⟨hA, hB, Or.inr ⟨t, idealIrredIdealDef I hC.isIrreducible, prop_fld_1970, rfl⟩⟩⟩
        · have hA : IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I (E[i]'hi)) x =
              Ideal.span ({1} : Set (X.presheaf.stalk x)) := by
            rw [schemes_curves_eq_of_ideal_supp_lem_8 I (E[i]'hi) hxs,
              Ideal.span_singleton_one]
          have hB : IsIdealPrimeAbsExistsPred4 I x ≤ Ideal.span ({1} : Set (X.presheaf.stalk x)) := by
            rw [Ideal.span_singleton_one]
            exact le_top
          exact ⟨1, fun _ => ⟨hA, hB, Or.inl rfl⟩⟩
      · exact ⟨1, fun h => absurd h hi⟩
    choose complexAnalyticDef_42 hee using h_step_hyp_17138
    have hcan : ∀ (i : ℕ), i < E.length → ∀ (j : ℕ), j < E.length → i ≠ j →
        ∀ (n : ℕ) (w : X.presheaf.stalk x),
          complexAnalyticDef_42 j * w ∈ Ideal.span ({complexAnalyticDef_42 i ^ n} : Set (X.presheaf.stalk x)) →
            w ∈ Ideal.span ({complexAnalyticDef_42 i ^ n} : Set (X.presheaf.stalk x)) := by
      intro i hi j hj hij n w hw
      rcases (hee i hi).2.2 with hi1 | ⟨convexMeasureDef_126, bi, hai, coreArithmeticDef_1336⟩
      · rw [hi1, one_pow, Ideal.span_singleton_one]
        exact Submodule.mem_top
      · rcases (hee j hj).2.2 with hj1 | ⟨norm_abs_exists_lem_4, norm_exists_lem_166, haj, h_step_hyp_62094⟩
        · rw [hj1, one_mul] at hw
          exact hw
        · have htne : convexMeasureDef_126 ≠ norm_abs_exists_lem_4 := by
            intro h_ne_hyp_304
            refine hij ?_
            have h_step_hyp_16476 : matrix_linear_eq_lem_2192 j = some convexMeasureDef_126 := by rw [h_ne_hyp_304]; exact haj
            exact hinj i hi j hj convexMeasureDef_126 hai h_step_hyp_16476
          have h_prod_hyp_2 : ∀ (N : ℕ) (submoduleDef_176 : X.presheaf.stalk x),
              (X.presheaf.germ V x hxV).hom ((c.core_arithmetic_prop_of_inj_lem hVU).artinGaloisDef_50 norm_abs_exists_lem_4) * submoduleDef_176 ∈
                Ideal.span ({(X.presheaf.germ V x hxV).hom ((c.core_arithmetic_prop_of_inj_lem hVU).artinGaloisDef_50 convexMeasureDef_126) ^ N} :
                  Set (X.presheaf.stalk x)) →
              submoduleDef_176 ∈ Ideal.span ({(X.presheaf.germ V x hxV).hom ((c.core_arithmetic_prop_of_inj_lem hVU).artinGaloisDef_50 convexMeasureDef_126) ^ N} :
                  Set (X.presheaf.stalk x)) :=
            fun N submoduleDef_176 h_eq_hyp_7932 =>
              ideal_mem_lem_58 p h_step_hyp_28078 (c.core_arithmetic_prop_of_inj_lem hVU) hxV htne N submoduleDef_176 h_eq_hyp_7932
          rw [coreArithmeticDef_1336, h_step_hyp_62094] at hw
          rw [coreArithmeticDef_1336]
          rw [← pow_mul] at hw ⊢
          exact ideal_mem_lem_34 _ _ h_prod_hyp_2 (bi * n) norm_exists_lem_166 w hw
    rw [schemes_curves_eq_of_ideal_lem_96]
    intro z hz
    refine ideal_lt_lem_8 (fun D => IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I D) x) E complexAnalyticDef_42 ?_
      hcan z ?_
    · intro i h
      exact (hee i h).1
    · intro i h
      exact (hee i h).2.1 hz
  rw [schemes_curves_eq_of_ideal_lem_414]
  exact hM.schemes_curves_eq_of_ideal_lem_152 hIM

private theorem ideal_scheme_eq_lem_14 (Ω : X.Opens)
    (V : Ω.toScheme.affineOpens) :
    ∃ (W : X.affineOpens) (e : (V : Ω.toScheme.Opens) ≤
        (TopologicalSpace.Opens.map Ω.ι.base).obj (W : X.Opens)),
      (W : X.Opens) ≤ Ω ∧ ∀ A : X.IdealSheafData,
        (A.comap Ω.ι).ideal V
          = Ideal.map (Ω.ι.appLE (W : X.Opens) (V : Ω.toScheme.Opens) e).hom (A.ideal W) := by
  have h_step_hyp_45892 : IsAffineOpen (Ω.ι ''ᵁ (V : Ω.toScheme.Opens)) :=
    V.2.image_of_isOpenImmersion Ω.ι
  have he : (V : Ω.toScheme.Opens) ≤
      (TopologicalSpace.Opens.map Ω.ι.base).obj (Ω.ι ''ᵁ (V : Ω.toScheme.Opens)) := by
    intro y hy
    exact ⟨y, hy, rfl⟩
  have hle : (Ω.ι ''ᵁ (V : Ω.toScheme.Opens)) ≤ Ω := by
    rintro z ⟨y, -, rfl⟩
    exact y.2
  exact ⟨⟨_, h_step_hyp_45892⟩, he, hle, fun A =>
    Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 A Ω.ι ⟨_, h_step_hyp_45892⟩ V he⟩

private theorem schemes_curves_eq_of_ideal_lem_178 (A B : X.IdealSheafData) (Ω : X.Opens)
    (h : ∀ W : X.affineOpens, (W : X.Opens) ≤ Ω → A.ideal W = B.ideal W) :
    A.comap Ω.ι = B.comap Ω.ι := by
  refine le_antisymm ?_ ?_
  · intro V
    obtain ⟨W, e, hW, sumDef_264⟩ := ideal_scheme_eq_lem_14 Ω V
    rw [sumDef_264 A, sumDef_264 B, h W hW]
  · intro V
    obtain ⟨W, e, hW, sumDef_264⟩ := ideal_scheme_eq_lem_14 Ω V
    rw [sumDef_264 A, sumDef_264 B, h W hW]

private theorem ideal_eq_lem_468 (Ω : X.Opens) :
    (1 : X.IdealSheafData).comap Ω.ι = 1 := by
  rw [Scheme.IdealSheafData.one_eq_top]
  exact Scheme.IdealSheafData.comap_top _

private theorem prod_mem_of_ideal_scheme_lem_2 (Ω : X.Opens) :
    ∀ (n : ℕ) (J : Fin n → X.IdealSheafData),
      (∏ i, J i).comap Ω.ι = ∏ i, (J i).comap Ω.ι := by
  intro n
  induction n with
  | zero =>
      intro J
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact ideal_eq_lem_468 Ω
  | succ n ih =>
      intro J
      rw [Fin.prod_univ_succ, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502, ih (fun i => J i.succ),
        Fin.prod_univ_succ]

private theorem schemes_curves_le_of_ideal_lem_4 [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (I D : X.IdealSheafData)
    (hD : IsIdealIdealExistsPred2 p D) (x : X) :
    ∃ Ω : X.Opens, x ∈ Ω ∧ ∃ a : ℕ, ∀ W : X.affineOpens, (W : X.Opens) ≤ Ω →
      (idealIdealDef_46 I D).ideal W = (D ^ a).ideal W := by
  classical
  have h_step_hyp_9666 : ∀ C' : Set X, C' ∈ idealDef_254 D ↔ SchemesCurvesNs534 D C' := by
    intro C'
    simp only [idealDef_254, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have h_le_hyp_14388 : ∀ W : X.affineOpens,
      (((idealDef_254 D).toList.map (fun C => idealIdealDef_66 I D C)).prod).ideal W
        ≤ (idealIdealDef_46 I D).ideal W := by
    intro W
    have hle : ((idealDef_254 D).toList.map (fun C => idealIdealDef_66 I D C)).prod
        ≤ idealIdealDef_46 I D := by
      rw [schemes_curves_eq_of_ideal_lem_174]
      refine Finset.le_inf ?_
      intro C' hC'
      exact ideal_le_lem_104 _ (idealIdealDef_66 I D C')
        (List.mem_map.mpr ⟨C', Finset.mem_toList.mpr hC', rfl⟩)
    exact hle W
  by_cases hx : ∃ C ∈ idealDef_254 D, x ∈ C
  · obtain ⟨C₀, h_step_hyp_17582, h_step_hyp_40916⟩ := hx
    have hC₀ : SchemesCurvesNs534 D C₀ := (h_step_hyp_9666 C₀).mp h_step_hyp_17582
    obtain ⟨V, hV, hxV, n, c, j, h_step_hyp_9514, h_step_hyp_25452, -, h_step_hyp_48690, -⟩ :=
      hC₀.ideal_supp_scheme_exists_lem p hD x h_step_hyp_40916
    refine ⟨V, hxV, idealIrredIdealDef I hC₀.isIrreducible, ?_⟩
    intro W hWV
    have hres : idealSchemeIdealDef_4 D (W : X.Opens) = (c.core_arithmetic_prop_of_inj_lem hWV).mvpolyPolyIdealDef_54 {j} :=
      schemes_curves_eq_of_ideal_lem_314 hWV c D {j} h_step_hyp_9514
    have h_step_hyp_6494 : D.ideal W = Ideal.span {(c.core_arithmetic_prop_of_inj_lem hWV).artinGaloisDef_50 j} := by
      have h1 := SchemesCurvesNs632.ideal_eq_lem_158 (c.core_arithmetic_prop_of_inj_lem hWV) W.2 D {j} hres
      simpa using h1
    have h_step_hyp_47956 : (idealIdealDef_66 I D C₀).ideal W
        = Ideal.span {(c.core_arithmetic_prop_of_inj_lem hWV).artinGaloisDef_50 j ^ idealIrredIdealDef I hC₀.isIrreducible} := by
      rw [ideal_irred_scheme_eq_lem I D hC₀, schemes_curves_eq_of_ideal_lem_186,
        h_step_hyp_48690 W hWV, h_step_hyp_6494, Ideal.span_singleton_pow]
    have h_irred_hyp_24 : (D ^ idealIrredIdealDef I hC₀.isIrreducible).ideal W
        = Ideal.span {(c.core_arithmetic_prop_of_inj_lem hWV).artinGaloisDef_50 j ^ idealIrredIdealDef I hC₀.isIrreducible} := by
      rw [schemes_curves_eq_of_ideal_lem_186, h_step_hyp_6494, Ideal.span_singleton_pow]
    have h_step_hyp_4914 : ∀ C : Set X, C ∈ (idealDef_254 D).toList → C ≠ C₀ →
        (idealIdealDef_66 I D C).ideal W = ⊤ := by
      intro C h_poly_hyp_52 coeff_ne_zero_of_val_lem
      have h_step_hyp_61598 : SchemesCurvesNs534 D C := (h_step_hyp_9666 C).mp (Finset.mem_toList.mp h_poly_hyp_52)
      refine schemes_curves_eq_of_ideal_lem_136 I D C W ?_
      intro y hy h_step_hyp_36306
      have hyV : y ∈ V := hWV hy
      have h_mem_hyp_2138 : y ∈ (D.support : Set X) := h_step_hyp_61598.supp_subset_fld h_step_hyp_36306
      have h_mem_hyp_2490 : y ∈ C₀ := h_step_hyp_25452 y hyV h_mem_hyp_2138
      have hdisj : Disjoint C C₀ := h_step_hyp_61598.disjoint_eq_lem hC₀ p hD coeff_ne_zero_of_val_lem
      exact (Set.disjoint_left.mp hdisj h_step_hyp_36306) h_mem_hyp_2490
    have h_step_hyp_19312 : (((idealDef_254 D).toList.map
        (fun C => idealIdealDef_66 I D C)).prod).ideal W = (idealIdealDef_66 I D C₀).ideal W := by
      rw [schemes_curves_eq_of_ideal_lem_76, List.map_map]
      refine schemes_curves_ne_lem_10 (fun C => (idealIdealDef_66 I D C).ideal W)
        ((idealDef_254 D).toList) C₀ (Finset.nodup_toList _)
        (Finset.mem_toList.mpr h_step_hyp_17582) ?_
      intro C' hC' coeff_ne_zero_of_val_lem
      show (idealIdealDef_66 I D C').ideal W = 1
      rw [Ideal.one_eq_top]
      exact h_step_hyp_4914 C' hC' coeff_ne_zero_of_val_lem
    rw [h_irred_hyp_24, ← h_step_hyp_47956]
    refine le_antisymm ?_ ?_
    · have hle : idealIdealDef_46 I D ≤ idealIdealDef_66 I D C₀ := by
        rw [schemes_curves_eq_of_ideal_lem_174]
        exact Finset.inf_le h_step_hyp_17582
      exact hle W
    · rw [← h_step_hyp_19312]
      exact h_le_hyp_14388 W
  · push Not at hx
    have hclosed : IsClosed (⋃ C ∈ (idealDef_254 D : Set (Set X)), C) := by
      refine Set.Finite.isClosed_biUnion (idealDef_254 D).finite_toSet ?_
      intro C hC
      exact ((h_step_hyp_9666 C).mp (Finset.mem_coe.mp hC)).closed_abs_mem_lem
    refine ⟨⟨(⋃ C ∈ (idealDef_254 D : Set (Set X)), C)ᶜ, hclosed.isOpen_compl⟩,
      ?_, 0, ?_⟩
    · intro hmem
      rw [Set.mem_iUnion₂] at hmem
      obtain ⟨C, hC, hxC⟩ := hmem
      exact hx C (Finset.mem_coe.mp hC) hxC
    · intro W h_subset_hyp_130
      rw [pow_zero, ideal_eq_lem_248, Ideal.one_eq_top]
      have core_arithmetic_eq_lem_7230 : ∀ C ∈ (idealDef_254 D).toList,
          (idealIdealDef_66 I D C).ideal W = 1 := by
        intro C hC
        rw [Ideal.one_eq_top]
        refine schemes_curves_eq_of_ideal_lem_136 I D C W ?_
        intro y hy h_step_hyp_36306
        have hyS : y ∈ (⋃ C' ∈ (idealDef_254 D : Set (Set X)), C') :=
          Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_toList.mp hC)) h_step_hyp_36306
        exact absurd hyS (h_subset_hyp_130 hy)
      have h_step_hyp_24124 : (((idealDef_254 D).toList.map
          (fun C => idealIdealDef_66 I D C)).prod).ideal W = ⊤ := by
        rw [schemes_curves_eq_of_ideal_lem_76, List.map_map, ← Ideal.one_eq_top]
        exact schemes_curves_eq_lem_1178 (fun C => (idealIdealDef_66 I D C).ideal W)
          ((idealDef_254 D).toList) core_arithmetic_eq_lem_7230
      refine le_antisymm le_top ?_
      rw [← h_step_hyp_24124]
      exact h_le_hyp_14388 W

private theorem prod_le_of_ideal_lem_2
    [TopologicalSpace.NoetherianSpace ↥X] (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (x : X) :
    ∀ (n : ℕ) (g : Fin n → X.IdealSheafData), (∀ i, IsIdealIdealExistsPred2 p (g i)) →
      ∃ Ω : X.Opens, x ∈ Ω ∧ ∃ a : Fin n → ℕ, ∀ W : X.affineOpens, (W : X.Opens) ≤ Ω →
        ((List.ofFn fun i => idealIdealDef_46 I (g i)).prod).ideal W = (∏ i, g i ^ a i).ideal W := by
  intro n
  induction n with
  | zero =>
      intro g _
      refine ⟨⊤, trivial, Fin.elim0, ?_⟩
      intro W _
      simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.prod_empty]
  | succ n ih =>
      intro g hg
      obtain ⟨Ω₁, h_step_hyp_55356, a₀, h₁⟩ := schemes_curves_le_of_ideal_lem_4 p I (g 0) (hg 0) x
      obtain ⟨Ω₂, h_step_hyp_5534, a', h₂⟩ := ih (fun i => g i.succ) (fun i => hg i.succ)
      refine ⟨Ω₁ ⊓ Ω₂, ⟨h_step_hyp_55356, h_step_hyp_5534⟩, Fin.cons a₀ a', ?_⟩
      intro W hW
      have e1 := h₁ W (le_trans hW inf_le_left)
      have e2 := h₂ W (le_trans hW inf_le_right)
      simp only [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
      rw [schemes_curves_eq_of_ideal_lem_28, schemes_curves_eq_of_ideal_lem_28, e1, e2]
      simp only [Fin.cons_zero, Fin.cons_succ]

theorem ideal_prop_lem_16 [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (E : List X.IdealSheafData)
    (hE : SchemesCurvesNs108 p E) (I : X.IdealSheafData) (hI : SchemesCurvesNs420 I) :
    ∃ M N : X.IdealSheafData, SchemesCurvesNs874 E I M N := by
  classical
  have h_step_hyp_61168 : ∀ i : Fin E.length, IsIdealIdealExistsPred2 p (E.get i) := by
    intro i
    refine schemes_curves_prop_of_ideal_lem_72 p E hE _ ?_
    simp
  refine ⟨idealIdealDef_24 E I, idealIdealDef_72 E I, ?_, ?_, ?_, ?_⟩
  · exact (schemes_curves_eq_of_ideal_lem_364 p E I hE).symm
  · intro z hz
    by_contra hcon
    have hnot : ∀ D ∈ E, z ∉ (D.support : Set X) := by
      intro D hD hmem
      refine hcon ?_
      rw [Set.mem_iUnion₂]
      exact ⟨D, hD, hmem⟩
    have htop : IsIdealPrimeAbsExistsPred4 (idealIdealDef_24 E I) z = ⊤ := by
      rw [schemes_curves_eq_of_ideal_lem_96, ← Ideal.one_eq_top]
      refine schemes_curves_eq_lem_1178 (fun D => IsIdealPrimeAbsExistsPred4 (idealIdealDef_46 I D) z) E ?_
      intro D hD
      rw [schemes_curves_eq_of_ideal_supp_lem_8 I D (hnot D hD), Ideal.one_eq_top]
    have hz' : z ∈ (idealIdealDef_24 E I).support := hz
    exact (supp_iff_of_ideal_lem_14 (idealIdealDef_24 E I) z).mp hz' htop
  · intro x
    obtain ⟨Ω, h_mem_hyp_2324, a, ha⟩ :=
      prod_le_of_ideal_lem_2 p I x E.length E.get h_step_hyp_61168
    refine ⟨Ω, h_mem_hyp_2324, a, ?_⟩
    have hlist : (List.ofFn fun i : Fin E.length => idealIdealDef_46 I (E.get i))
        = E.map fun D => idealIdealDef_46 I D := by
      refine List.ext_getElem (by simp) ?_
      intro i h1 h2
      simp
    have h_integral_hyp_50 : (idealIdealDef_24 E I).comap Ω.ι
        = (∏ i : Fin E.length, E.get i ^ a i).comap Ω.ι := by
      refine schemes_curves_eq_of_ideal_lem_178 _ _ Ω ?_
      intro W hW
      have hW' := ha W hW
      rw [hlist] at hW'
      rw [schemes_curves_eq_of_ideal_lem_128]
      exact hW'
    rw [h_integral_hyp_50, prod_mem_of_ideal_scheme_lem_2 Ω E.length (fun i => E.get i ^ a i)]
    exact Finset.prod_congr rfl
      (fun i _ => Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36 (E.get i) Ω.ι (a i))
  · intro D hD C h_step_hyp_45642 h_subset_hyp_152 h_step_hyp_22746 h_det_le_hyp
    have hC : SchemesCurvesNs534 D C :=
      { isIrreducible := h_step_hyp_45642
        maximal := fun C' h1 h2 h3 => Set.Subset.antisymm (h_step_hyp_22746 C' h1 h3 h2) h2
        supp_subset_fld := h_subset_hyp_152 }
    have hloc : IsIdealIdealExistsPred2 p D := schemes_curves_prop_of_ideal_lem_72 p E hE D hD
    have h_irred_hyp_88 : IsIdealPrimeAbsExistsPred4 D hC.isIrreducible.genericPoint
        = IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
      ideal_eq_of_irred_lem p D hloc hC.isIrreducible hC.supp_subset_fld
        hC.maximal
    have h_step_hyp_34844 : IsIdealPrimeAbsExistsPred4 (idealIdealDef_24 E I) hC.isIrreducible.genericPoint
        = IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint)
          ^ idealIrredIdealDef I hC.isIrreducible := by
      rw [irred_eq_of_ideal_lem_6 p E I hE hD hC, h_irred_hyp_88]
    have hN : IsIdealPrimeAbsExistsPred4 (idealIdealDef_72 E I) hC.isIrreducible.genericPoint
        ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
      (ideal_supp_iff_lem _ _).mp (h_det_le_hyp hC.schemes_curves_exists_lem_304)
    have h_step_hyp_24160 : IsIdealPrimeAbsExistsPred4 I hC.isIrreducible.genericPoint
        = IsIdealPrimeAbsExistsPred4 (idealIdealDef_24 E I) hC.isIrreducible.genericPoint
          * IsIdealPrimeAbsExistsPred4 (idealIdealDef_72 E I) hC.isIrreducible.genericPoint := by
      rw [← schemes_curves_eq_of_ideal_lem_438, schemes_curves_eq_of_ideal_lem_364 p E I hE]
    have hle : IsIdealPrimeAbsExistsPred4 I hC.isIrreducible.genericPoint
        ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint)
          ^ (idealIrredIdealDef I hC.isIrreducible + 1) := by
      rw [h_step_hyp_24160, h_step_hyp_34844, pow_succ]
      exact Ideal.mul_mono le_rfl hN
    have h2 : ((idealIrredIdealDef I hC.isIrreducible + 1 : ℕ) : ℕ∞)
        ≤ idealIdealDef_62 I hC.isIrreducible.genericPoint :=
      (ideal_iff_lem_20 I _ _).mpr hle
    rw [← irred_eq_of_ideal_lem hC hI] at h2
    have h3 : idealIrredIdealDef I hC.isIrreducible + 1
        ≤ idealIrredIdealDef I hC.isIrreducible := by exact_mod_cast h2
    omega

end SchemesCurvesNs936

end
