import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule3
import Reductions.Scheme.SchemeSheafMvpolyEq11
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeISupMem
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafList6
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

private theorem ideal_mem_lem_8 {R : Type*} [CommRing R] (g h : R)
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

private theorem ideal_list_ne_lem {R : Type*} [CommRing R] {ι : Type*}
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
      intro hL h_step_36715 x hx
      have h_step_46687 : i ∉ L := (List.nodup_cons.mp hL).1
      have hL' : L.Nodup := (List.nodup_cons.mp hL).2
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (hx i (List.mem_cons.mpr (Or.inl rfl)))
      have hy' : ∀ j ∈ L, y ∈ Ideal.span ({f j ^ a j} : Set R) := by
        intro j hj
        have hji : j ≠ i := by
          rintro rfl
          exact h_step_46687 hj
        have hxj : x ∈ Ideal.span ({f j ^ a j} : Set R) :=
          hx j (List.mem_cons.mpr (Or.inr hj))
        rw [hy] at hxj
        exact ideal_mem_lem_8 (f j) (f i)
          (h_step_36715 j (List.mem_cons.mpr (Or.inr hj)) i (List.mem_cons.mpr (Or.inl rfl)) hji)
          (a j) (a i) y hxj
      have h_step_6122 := ih hL'
        (fun p hp q hq hpq => h_step_36715 p (List.mem_cons.mpr (Or.inr hp)) q
          (List.mem_cons.mpr (Or.inr hq)) hpq) y hy'
      have hdvd : (L.map (fun i => f i ^ a i)).prod ∣ y := Ideal.mem_span_singleton.mp h_step_6122
      have h_step_53786 : f i ^ a i * (L.map (fun i => f i ^ a i)).prod ∣ x := by
        rw [hy]
        exact mul_dvd_mul_left _ hdvd
      simp only [List.map_cons, List.prod_cons]
      exact Ideal.mem_span_singleton.mpr h_step_53786

theorem ideal_prod_mem_of_list_lem {R : Type*} [CommRing R] {ι : Type*} (f : ι → R)
    (a : ι → ℕ) (L : List ι) (hL : L.Nodup)
    (h_step_36715 : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → ∀ (n : ℕ) (z : R),
      f j * z ∈ Ideal.span ({f i ^ n} : Set R) → z ∈ Ideal.span ({f i ^ n} : Set R))
    (x : R) (hx : ∀ i ∈ L, x ∈ Ideal.span ({f i ^ a i} : Set R)) :
    x ∈ Ideal.span ({(L.map (fun i => f i ^ a i)).prod} : Set R) :=
  ideal_list_ne_lem f a L hL h_step_36715 x hx

variable {X : Scheme.{u}}

theorem sheaf_eq_lem_5 (x : X) : sheafIdealDef (1 : X.IdealSheafData) x = ⊤ := by
  have h := eq_of_sheaf_lem_50 (1 : X.IdealSheafData) (⊤ : X.IdealSheafData) x
  rw [one_mul, sheaf_eq_lem_6] at h
  refine le_antisymm le_top ?_
  rw [h]
  exact Ideal.mul_le.mpr (fun r hr s _ => Ideal.mul_mem_right s _ hr)

theorem prod_eq_of_sheaf_list_lem_3 (L : List X.IdealSheafData) (x : X) :
    sheafIdealDef L.prod x = (L.map (fun I => sheafIdealDef I x)).prod := by
  induction L with
  | nil =>
      rw [List.prod_nil, List.map_nil, List.prod_nil, sheaf_eq_lem_5 x, Ideal.one_eq_top]
  | cons J L ih =>
      rw [List.prod_cons, eq_of_sheaf_lem_50, ih, List.map_cons, List.prod_cons]

variable {k : Type u} [Field k]

@[reducible]
def schemeSheafDef_37 (p : X ⟶ Spec (CommRingCat.of k)) (D : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : AuxNs4495 p U n),
    schemeSheafComapDef_13 D U = ⊤ ∨ ∃ j : Fin n, schemeSheafComapDef_13 D U = c.finsetDef_119 {j}

theorem of_scheme_sheaf_lem_76 (p : X ⟶ Spec (CommRingCat.of k))
    (E : List X.IdealSheafData) (hE : AuxNs918 p E) (D : X.IdealSheafData) (hD : D ∈ E) :
    schemeSheafDef_37 p D := by
  obtain ⟨i, hi, aux_sym_5456⟩ := List.getElem_of_mem hD
  obtain ⟨-, hpos⟩ := (iff_of_scheme_sheaf_lem_39 p E).mp hE
  intro x
  obtain ⟨U, hxU, m, c, a, -, hnone, hsome⟩ := AuxNs6368.aux_lem_7012 (hpos x)
  refine ⟨U, hxU, m, c, ?_⟩
  cases hai : a i with
  | none =>
      left
      have h := hnone i hi hai
      rwa [aux_sym_5456] at h
  | some t =>
      right
      refine ⟨t, ?_⟩
      have h := hsome i hi t hai
      rwa [aux_sym_5456] at h

def sheafDef (I : X.IdealSheafData) {C : Set X} (hC : IsIrreducible C) : ℕ :=
  (aux_sym_9990 I hC.genericPoint).toNat

theorem eq_of_sheaf_lem_8 (I : X.IdealSheafData) {C : Set X} (hC : IsIrreducible C) :
    sheafDef I hC = (aux_sym_9990 I hC.genericPoint).toNat := rfl

theorem eq_of_sheaf_lem [IsLocallyNoetherian X] {D I : X.IdealSheafData} {C : Set X}
    (hC : AuxNs3751 D C) (hI : AuxNs2963 I) :
    (sheafDef I hC.isIrreducible : ℕ∞) = aux_sym_9990 I hC.isIrreducible.genericPoint := by
  have h : aux_sym_9990 I hC.isIrreducible.genericPoint ≠ ⊤ :=
    hC.ne_of_sheaf_lem_5 I hI
  rw [eq_of_sheaf_lem_8, ENat.natCast_toNat h]

def schemeSheafDef_78 (I D : X.IdealSheafData) (C : Set X) : X.IdealSheafData :=
  letI : Decidable (AuxNs3751 D C) := Classical.propDecidable _
  if h : AuxNs3751 D C then
    Scheme.IdealSheafData.vanishingIdeal (⟨C, h.aux_lem_288⟩ : TopologicalSpace.Closeds ↥X) ^
      sheafDef I h.isIrreducible
  else ⊤

theorem eq_of_sheaf_lem_5 (I D : X.IdealSheafData) {C : Set X}
    (h : ¬ AuxNs3751 D C) : schemeSheafDef_78 I D C = ⊤ :=
  @dif_neg (AuxNs3751 D C) (Classical.propDecidable (AuxNs3751 D C)) h
    X.IdealSheafData _ _

theorem scheme_sheaf_lem_17 (I D : X.IdealSheafData) {C : Set X}
    (h : AuxNs3751 D C) :
    schemeSheafDef_78 I D C =
      Scheme.IdealSheafData.vanishingIdeal (⟨C, h.aux_lem_288⟩ : TopologicalSpace.Closeds ↥X) ^
        sheafDef I h.isIrreducible := by
  unfold schemeSheafDef_78
  exact dif_pos h

theorem eq_of_sheaf_lem_27 (I D : X.IdealSheafData) (C : Set X) {x : X}
    (hx : x ∉ C) : sheafIdealDef (schemeSheafDef_78 I D C) x = ⊤ := by
  by_cases hC : AuxNs3751 D C
  · have htop : sheafIdealDef (Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hC.aux_lem_288⟩ : TopologicalSpace.Closeds ↥X)) x = ⊤ := by
      by_contra h
      have hmem : x ∈ ((Scheme.IdealSheafData.vanishingIdeal
          (⟨C, hC.aux_lem_288⟩ : TopologicalSpace.Closeds ↥X)).support : Set ↥X) :=
        (iff_of_sheaf_lem_13 _ x).mpr h
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hmem
      exact hx hmem
    rw [scheme_sheaf_lem_17 I D hC, eq_of_sheaf_lem_35, htop, ← Ideal.one_eq_top,
      one_pow]
  · rw [eq_of_sheaf_lem_5 I D hC, sheaf_eq_lem_6]

theorem of_scheme_sheaf_lem_188 [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) {D : X.IdealSheafData}
    (hD : schemeSheafDef_37 p D) {C : Set X} (hC : AuxNs3751 D C) {x : X}
    (hx : x ∈ C) :
    sheafIdealDef (schemeSheafDef_78 I D C) x =
      sheafIdealDef D x ^ sheafDef I hC.isIrreducible := by
  rw [scheme_sheaf_lem_17 I D hC, eq_of_sheaf_lem_35,
    hC.scheme_sheaf_eq_lem_4 p hD x hx]

def sheafFinsetDef [TopologicalSpace.NoetherianSpace ↥X] (D : X.IdealSheafData) :
    Finset (Set X) :=
  (of_scheme_sheaf_lem_78 D).toFinset

def sheafDef_25 [TopologicalSpace.NoetherianSpace ↥X] (I D : X.IdealSheafData) :
    X.IdealSheafData :=
  (sheafFinsetDef D).inf (fun C => schemeSheafDef_78 I D C)

theorem eq_of_sheaf_lem_23 [TopologicalSpace.NoetherianSpace ↥X] (I D : X.IdealSheafData) :
    sheafDef_25 I D = (sheafFinsetDef D).inf (fun C => schemeSheafDef_78 I D C) := rfl

private theorem le_of_sheaf_lem_24 (a b : X.IdealSheafData) : a * b ≤ a := by
  rw [iff_of_scheme_sheaf_lem_8]
  intro x
  rw [eq_of_sheaf_lem_50]
  exact Ideal.mul_le.mpr fun r hr s _ => Ideal.mul_mem_right s _ hr

private theorem le_of_sheaf_lem_3 (a b : X.IdealSheafData) : a * b ≤ b := by
  rw [iff_of_scheme_sheaf_lem_8]
  intro x
  rw [eq_of_sheaf_lem_50]
  exact Ideal.mul_le.mpr fun r _ s hs => Ideal.mul_mem_left _ r hs

private theorem eq_of_sheaf_lem_4 (a b : X.IdealSheafData) (x : X)
    (ha : sheafIdealDef a x = ⊤) (hb : sheafIdealDef b x = ⊤) :
    sheafIdealDef (a ⊓ b) x = ⊤ := by
  refine le_antisymm le_top ?_
  have hmono := le_of_sheaf_lem_7
    (le_inf (le_of_sheaf_lem_24 a b) (le_of_sheaf_lem_3 a b)) x
  rw [eq_of_sheaf_lem_50, ha, hb] at hmono
  have htop : (⊤ : Ideal (X.presheaf.stalk x)) * ⊤ = ⊤ := by
    rw [← Ideal.one_eq_top, one_mul]
  rwa [htop] at hmono

private theorem eq_of_sheaf_finset_lem {β : Type u} (f : β → X.IdealSheafData) (x : X)
    (s : Finset β) : (∀ b ∈ s, sheafIdealDef (f b) x = ⊤) → sheafIdealDef (s.inf f) x = ⊤ := by
  classical
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.inf_empty]
    exact sheaf_eq_lem_6 x
  · intro a t ha ih hs
    rw [Finset.inf_insert]
    exact eq_of_sheaf_lem_4 _ _ x (hs a (Finset.mem_insert_self a t))
      (ih fun b hb => hs b (Finset.mem_insert_of_mem hb))

theorem eq_of_sheaf_lem_9 [TopologicalSpace.NoetherianSpace ↥X]
    (I D : X.IdealSheafData) {x : X} (hx : x ∉ (D.support : Set X)) :
    sheafIdealDef (sheafDef_25 I D) x = ⊤ := by
  rw [eq_of_sheaf_lem_23]
  refine eq_of_sheaf_finset_lem (fun C => schemeSheafDef_78 I D C) x
    (sheafFinsetDef D) ?_
  intro C hC
  have h_step_27299 : AuxNs3751 D C :=
    (Set.Finite.mem_toFinset (of_scheme_sheaf_lem_78 D)).mp hC
  exact eq_of_sheaf_lem_27 I D C (fun hxC => hx (h_step_27299.fld_910 hxC))

private theorem sheaf_list_le_lem :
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
        exact le_of_sheaf_lem_24 _ _
      · exact le_trans (le_of_sheaf_lem_3 _ _) (ih a h)

private theorem prod_eq_of_list_lem_5 {α : Type*} {M : Type*} [CommMonoid M]
    (g : α → M) (L : List α) (h : ∀ b ∈ L, g b = 1) : (L.map g).prod = 1 :=
  List.prod_eq_one fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact h a ha

private theorem list_prod_ne_lem {α : Type*} {M : Type*} [CommMonoid M]
    (g : α → M) : ∀ (L : List α) (a : α), L.Nodup → a ∈ L →
      (∀ b ∈ L, b ≠ a → g b = 1) → (L.map g).prod = g a := by
  intro L
  induction L with
  | nil =>
      intro a _ ha _
      simp at ha
  | cons b L ih =>
      intro a hnd ha aux_sym_3753
      rw [List.map_cons, List.prod_cons]
      rcases List.mem_cons.mp ha with h | h
      · have hL : (L.map g).prod = 1 := by
          refine prod_eq_of_list_lem_5 g L ?_
          intro c hc
          refine aux_sym_3753 c (List.mem_cons.mpr (Or.inr hc)) ?_
          intro hca
          exact absurd (show b ∈ L by rw [← h, ← hca]; exact hc) (List.nodup_cons.mp hnd).1
        rw [hL, mul_one, h]
      · have hb : g b = 1 := by
          refine aux_sym_3753 b (List.mem_cons.mpr (Or.inl rfl)) ?_
          intro hba
          exact absurd (show b ∈ L by rw [hba]; exact h) (List.nodup_cons.mp hnd).1
        rw [hb, one_mul]
        exact ih a (List.nodup_cons.mp hnd).2 h
          (fun c hc => aux_sym_3753 c (List.mem_cons.mpr (Or.inr hc)))

theorem eq_of_scheme_sheaf_lem_33 [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) {D : X.IdealSheafData}
    (hD : schemeSheafDef_37 p D) {C : Set X} (hC : AuxNs3751 D C) {x : X}
    (hx : x ∈ C) :
    sheafIdealDef (sheafDef_25 I D) x = sheafIdealDef D x ^ sheafDef I hC.isIrreducible := by
  classical
  have h_step_8495 : ∀ C' : Set X, C' ∈ sheafFinsetDef D ↔ AuxNs3751 D C' := by
    intro C'
    simp only [sheafFinsetDef, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hCS : C ∈ sheafFinsetDef D := (h_step_8495 C).mpr hC
  have h_step_49298 : sheafIdealDef (schemeSheafDef_78 I D C) x
      = sheafIdealDef D x ^ sheafDef I hC.isIrreducible :=
    of_scheme_sheaf_lem_188 p I hD hC hx
  refine le_antisymm ?_ ?_
  · have h1 : sheafDef_25 I D ≤ schemeSheafDef_78 I D C := by
      rw [eq_of_sheaf_lem_23]
      exact Finset.inf_le hCS
    have h2 := le_of_sheaf_lem_7 h1 x
    rwa [h_step_49298] at h2
  · have hle : ((sheafFinsetDef D).toList.map (fun C' => schemeSheafDef_78 I D C')).prod
        ≤ sheafDef_25 I D := by
      rw [eq_of_sheaf_lem_23]
      refine Finset.le_inf ?_
      intro C' hC'
      exact sheaf_list_le_lem _ (schemeSheafDef_78 I D C')
        (List.mem_map.mpr ⟨C', Finset.mem_toList.mpr hC', rfl⟩)
    have aux_sym_8200 : sheafIdealDef
        ((sheafFinsetDef D).toList.map (fun C' => schemeSheafDef_78 I D C')).prod x
        = sheafIdealDef (schemeSheafDef_78 I D C) x := by
      rw [prod_eq_of_sheaf_list_lem_3, List.map_map]
      refine list_prod_ne_lem (fun C' => sheafIdealDef (schemeSheafDef_78 I D C') x)
        ((sheafFinsetDef D).toList) C (Finset.nodup_toList _)
        (Finset.mem_toList.mpr hCS) ?_
      intro C' hC' aux_sym_8036
      show sheafIdealDef (schemeSheafDef_78 I D C') x = 1
      have h_step_55538 : AuxNs3751 D C' := (h_step_8495 C').mp (Finset.mem_toList.mp hC')
      have hdisj : Disjoint C C' := hC.aux_lem_25 h_step_55538 p hD (Ne.symm aux_sym_8036)
      have h_step_16718 : x ∉ C' := Set.disjoint_left.mp hdisj hx
      rw [eq_of_sheaf_lem_27 I D C' h_step_16718, Ideal.one_eq_top]
    have h3 := le_of_sheaf_lem_7 hle x
    rw [aux_sym_8200, h_step_49298] at h3
    exact h3

def sheafListProdDef [TopologicalSpace.NoetherianSpace ↥X] (E : List X.IdealSheafData)
    (I : X.IdealSheafData) : X.IdealSheafData :=
  (E.map (fun D => sheafDef_25 I D)).prod

theorem prod_eq_of_sheaf_list_lem_2 [TopologicalSpace.NoetherianSpace ↥X] (E : List X.IdealSheafData)
    (I : X.IdealSheafData) :
    sheafListProdDef E I = (E.map (fun D => sheafDef_25 I D)).prod := rfl

theorem prod_of_sheaf_list_lem [TopologicalSpace.NoetherianSpace ↥X]
    (E : List X.IdealSheafData) (I : X.IdealSheafData) (x : X) :
    sheafIdealDef (sheafListProdDef E I) x =
      (E.map (fun D => sheafIdealDef (sheafDef_25 I D) x)).prod := by
  have h : sheafListProdDef E I = (E.map (fun D => sheafDef_25 I D)).prod := rfl
  rw [h, prod_eq_of_sheaf_list_lem_3, List.map_map]
  rfl

private theorem eq_of_sheaf_lem_6 (I J : X.IdealSheafData) (W : X.affineOpens) :
    (I * J).ideal W = I.ideal W * J.ideal W := rfl

private theorem sheaf_eq_lem_9 (W : X.affineOpens) :
    (⊤ : X.IdealSheafData).ideal W = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr (by simp)

private theorem sheaf_eq_lem_4 (W : X.affineOpens) :
    (1 : X.IdealSheafData).ideal W = 1 := by
  rw [Ideal.one_eq_top]
  exact sheaf_eq_lem_9 W

private theorem eq_of_sheaf_lem_25 (J : X.IdealSheafData) (n : ℕ)
    (W : X.affineOpens) : (J ^ n).ideal W = J.ideal W ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact sheaf_eq_lem_4 W
  | succ n ih => rw [pow_succ, pow_succ, eq_of_sheaf_lem_6, ih]

private theorem prod_eq_of_sheaf_list_lem (L : List X.IdealSheafData) (W : X.affineOpens) :
    L.prod.ideal W = (L.map (fun J => J.ideal W)).prod := by
  induction L with
  | nil => rw [List.prod_nil, List.map_nil, List.prod_nil]; exact sheaf_eq_lem_4 W
  | cons J L ih =>
      rw [List.prod_cons, List.map_cons, List.prod_cons, eq_of_sheaf_lem_6, ih]

private theorem scheme_sheaf_eq_lem_10 (C : Set X) (h_step_42087 : IsClosed C) (W : X.affineOpens)
    (h : ∀ y : X, y ∈ (W : X.Opens) → y ∉ C) :
    (Scheme.IdealSheafData.vanishingIdeal
      (⟨C, h_step_42087⟩ : TopologicalSpace.Closeds ↥X)).ideal W = ⊤ := by
  refine (Ideal.eq_top_iff_one _).mpr ?_
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal]
  intro q hq
  have h_step_4248 : (W.2.fromSpec).base q ∈ C := hq
  have h_step_55783 : (W.2.fromSpec).base q ∈ ((W : X.Opens) : Set ↥X) := by
    rw [← AlgebraicGeometry.IsAffineOpen.range_fromSpec W.2]
    exact Set.mem_range_self q
  have hmem : (W.2.fromSpec).base q ∈ (W : X.Opens) := h_step_55783
  exact absurd h_step_4248 (h _ hmem)

private theorem eq_of_sheaf_lem_19 (I D : X.IdealSheafData) (C : Set X)
    (W : X.affineOpens) (h : ∀ y : X, y ∈ (W : X.Opens) → y ∉ C) :
    (schemeSheafDef_78 I D C).ideal W = ⊤ := by
  by_cases hC : AuxNs3751 D C
  · rw [scheme_sheaf_lem_17 I D hC, eq_of_sheaf_lem_25,
      scheme_sheaf_eq_lem_10 C hC.aux_lem_288 W h, ← Ideal.one_eq_top, one_pow]
  · rw [eq_of_sheaf_lem_5 I D hC]
    exact sheaf_eq_lem_9 W

private theorem ideal_le_of_scheme_sheaf_lem [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (I D : X.IdealSheafData)
    (hD : schemeSheafDef_37 p D) (x : X) :
    ∃ Ω : X.Opens, x ∈ Ω ∧ ∀ W : X.affineOpens, (W : X.Opens) ≤ Ω →
      ∃ g ∈ nonZeroDivisors Γ(X, (W : X.Opens)),
        (sheafDef_25 I D).ideal W = Ideal.span {g} := by
  classical
  have h_step_8495 : ∀ C' : Set X, C' ∈ sheafFinsetDef D ↔ AuxNs3751 D C' := by
    intro C'
    simp only [sheafFinsetDef, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have h_step_52047 : ∀ W : X.affineOpens,
      (((sheafFinsetDef D).toList.map (fun C => schemeSheafDef_78 I D C)).prod).ideal W
        ≤ (sheafDef_25 I D).ideal W := by
    intro W
    have hle : ((sheafFinsetDef D).toList.map (fun C => schemeSheafDef_78 I D C)).prod
        ≤ sheafDef_25 I D := by
      rw [eq_of_sheaf_lem_23]
      refine Finset.le_inf ?_
      intro C' hC'
      exact sheaf_list_le_lem _ (schemeSheafDef_78 I D C')
        (List.mem_map.mpr ⟨C', Finset.mem_toList.mpr hC', rfl⟩)
    exact hle W
  by_cases hx : ∃ C ∈ sheafFinsetDef D, x ∈ C
  · obtain ⟨C₀, h_step_15502, h_step_36137⟩ := hx
    have hC₀ : AuxNs3751 D C₀ := (h_step_8495 C₀).mp h_step_15502
    obtain ⟨V, hV, hxV, n, c, j, h_step_8360, h_step_22515, -, h_step_43093, -⟩ :=
      hC₀.scheme_sheaf_le_lem_8 p hD x h_step_36137
    refine ⟨V, hxV, ?_⟩
    intro W hWV
    refine ⟨(c.aux_decl_105 hWV).aux_sym_271 j ^ sheafDef I hC₀.isIrreducible,
      pow_mem (aux_mem_lem_652 W.2 (c.aux_decl_105 hWV) j) _, ?_⟩
    have hres : schemeSheafComapDef_13 D (W : X.Opens) = (c.aux_decl_105 hWV).finsetDef_119 {j} :=
      eq_of_sheaf_finset_lem_3 hWV c D {j} h_step_8360
    have h_step_5674 : D.ideal W = Ideal.span {(c.aux_decl_105 hWV).aux_sym_271 j} := by
      have h1 := AuxNs4495.ideal_eq_of_sheaf_finset_lem (c.aux_decl_105 hWV) W.2 D {j} hres
      simpa using h1
    have h_step_42419 : (schemeSheafDef_78 I D C₀).ideal W
        = Ideal.span {(c.aux_decl_105 hWV).aux_sym_271 j ^ sheafDef I hC₀.isIrreducible} := by
      rw [scheme_sheaf_lem_17 I D hC₀, eq_of_sheaf_lem_25,
        h_step_43093 W hWV, h_step_5674, Ideal.span_singleton_pow]
    have h_step_4318 : ∀ C : Set X, C ∈ (sheafFinsetDef D).toList → C ≠ C₀ →
        (schemeSheafDef_78 I D C).ideal W = ⊤ := by
      intro C h_step_27299 aux_sym_8036
      have h_step_54506 : AuxNs3751 D C := (h_step_8495 C).mp (Finset.mem_toList.mp h_step_27299)
      refine eq_of_sheaf_lem_19 I D C W ?_
      intro y hy h_step_32025
      have hyV : y ∈ V := hWV hy
      have h_step_27721 : y ∈ (D.support : Set X) := h_step_54506.fld_910 h_step_32025
      have h_step_32155 : y ∈ C₀ := h_step_22515 y hyV h_step_27721
      have hdisj : Disjoint C C₀ := h_step_54506.aux_lem_25 hC₀ p hD aux_sym_8036
      exact (Set.disjoint_left.mp hdisj h_step_32025) h_step_32155
    have h_step_17080 : (((sheafFinsetDef D).toList.map
        (fun C => schemeSheafDef_78 I D C)).prod).ideal W = (schemeSheafDef_78 I D C₀).ideal W := by
      rw [prod_eq_of_sheaf_list_lem, List.map_map]
      refine list_prod_ne_lem (fun C => (schemeSheafDef_78 I D C).ideal W)
        ((sheafFinsetDef D).toList) C₀ (Finset.nodup_toList _)
        (Finset.mem_toList.mpr h_step_15502) ?_
      intro C' hC' aux_sym_8036
      show (schemeSheafDef_78 I D C').ideal W = 1
      rw [Ideal.one_eq_top]
      exact h_step_4318 C' hC' aux_sym_8036
    refine le_antisymm ?_ ?_
    · rw [← h_step_42419]
      have hle : sheafDef_25 I D ≤ schemeSheafDef_78 I D C₀ := by
        rw [eq_of_sheaf_lem_23]
        exact Finset.inf_le h_step_15502
      exact hle W
    · rw [← h_step_42419, ← h_step_17080]
      exact h_step_52047 W
  · push Not at hx
    have hclosed : IsClosed (⋃ C ∈ (sheafFinsetDef D : Set (Set X)), C) := by
      refine Set.Finite.isClosed_biUnion (sheafFinsetDef D).finite_toSet ?_
      intro C hC
      exact ((h_step_8495 C).mp (Finset.mem_coe.mp hC)).aux_lem_288
    refine ⟨⟨(⋃ C ∈ (sheafFinsetDef D : Set (Set X)), C)ᶜ, hclosed.isOpen_compl⟩, ?_, ?_⟩
    · intro hmem
      rw [Set.mem_iUnion₂] at hmem
      obtain ⟨C, hC, hxC⟩ := hmem
      exact hx C (Finset.mem_coe.mp hC) hxC
    · intro W h_step_24408
      refine ⟨1, one_mem _, ?_⟩
      rw [Ideal.span_singleton_one]
      have aux_sym_3246 : ∀ C ∈ (sheafFinsetDef D).toList,
          (schemeSheafDef_78 I D C).ideal W = 1 := by
        intro C hC
        rw [Ideal.one_eq_top]
        refine eq_of_sheaf_lem_19 I D C W ?_
        intro y hy h_step_32025
        have hyS : y ∈ (⋃ C' ∈ (sheafFinsetDef D : Set (Set X)), C') :=
          Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_toList.mp hC)) h_step_32025
        exact absurd hyS (h_step_24408 hy)
      have h_step_21373 : (((sheafFinsetDef D).toList.map
          (fun C => schemeSheafDef_78 I D C)).prod).ideal W = ⊤ := by
        rw [prod_eq_of_sheaf_list_lem, List.map_map, ← Ideal.one_eq_top]
        exact prod_eq_of_list_lem_5 (fun C => (schemeSheafDef_78 I D C).ideal W)
          ((sheafFinsetDef D).toList) aux_sym_3246
      refine le_antisymm le_top ?_
      rw [← h_step_21373]
      exact h_step_52047 W

private theorem sheaf_ideal_le_of_scheme_lem [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (x : X) :
    ∀ L : List X.IdealSheafData, (∀ D ∈ L, schemeSheafDef_37 p D) →
      ∃ Ω : X.Opens, x ∈ Ω ∧ ∀ W : X.affineOpens, (W : X.Opens) ≤ Ω →
        ∃ g ∈ nonZeroDivisors Γ(X, (W : X.Opens)),
          ((L.map (fun D => sheafDef_25 I D)).prod).ideal W = Ideal.span {g} := by
  intro L
  induction L with
  | nil =>
      intro _
      refine ⟨⊤, trivial, ?_⟩
      intro W _
      refine ⟨1, one_mem _, ?_⟩
      rw [List.map_nil, List.prod_nil, Ideal.span_singleton_one]
      exact sheaf_eq_lem_9 W
  | cons D L ih =>
      intro hmem
      obtain ⟨Ω₁, h_step_49014, h₁⟩ := ideal_le_of_scheme_sheaf_lem p I D
        (hmem D (List.mem_cons.mpr (Or.inl rfl))) x
      obtain ⟨Ω₂, h_step_4860, h₂⟩ := ih (fun D' hD' => hmem D' (List.mem_cons.mpr (Or.inr hD')))
      refine ⟨Ω₁ ⊓ Ω₂, ⟨h_step_49014, h_step_4860⟩, ?_⟩
      intro W hW
      obtain ⟨g₁, hg₁, he₁⟩ := h₁ W (le_trans hW inf_le_left)
      obtain ⟨g₂, hg₂, he₂⟩ := h₂ W (le_trans hW inf_le_right)
      refine ⟨g₁ * g₂, mul_mem hg₁ hg₂, ?_⟩
      rw [List.map_cons, List.prod_cons, eq_of_sheaf_lem_6, he₁, he₂,
        Ideal.span_singleton_mul_span_singleton]

theorem of_scheme_sheaf_lem_6 [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (I : X.IdealSheafData)
    (hE : AuxNs918 p E) : AuxNs5008 (sheafListProdDef E I) := by
  intro x
  obtain ⟨Ω, h_step_30220, h_step_54887⟩ := sheaf_ideal_le_of_scheme_lem p I x E
    (fun D hD => of_scheme_sheaf_lem_76 p E hE D hD)
  obtain ⟨U, hxU⟩ := Scheme.mem_of_scheme_lem_11 x
  have hU : IsAffineOpen (U : X.Opens) := U.2
  obtain ⟨f, h_step_48416, hxf⟩ := hU.exists_basicOpen_le (⟨x, h_step_30220⟩ : ↥Ω) hxU
  obtain ⟨g, hg, h_step_31969⟩ := h_step_54887 (X.affineBasicOpen f) h_step_48416
  refine ⟨X.affineBasicOpen f, g, hxf, hg, ?_⟩
  rw [prod_eq_of_sheaf_list_lem_2]
  exact h_step_31969

private theorem aux_le_lem_280 (n : ℕ) (b : ℕ∞) (h : ¬ b ≤ (n : ℕ∞)) :
    ((n + 1 : ℕ) : ℕ∞) ≤ b := by
  rw [Nat.cast_succ]
  exact ENat.natCast_add_one_le_iff.2 (not_le.mp h)

private theorem list_prod_lt_lem {α : Type*} {M : Type*} [CommMonoid M] (g : α → M) :
    ∀ (L : List α) (i : ℕ) (hi : i < L.length),
      (∀ (j : ℕ) (hj : j < L.length), j ≠ i → g L[j] = 1) → (L.map g).prod = g L[i] := by
  intro L
  induction L with
  | nil =>
      intro i hi
      exact absurd hi (by simp only [List.length_nil]; omega)
  | cons b L ih =>
      intro i hi aux_sym_3753
      cases i with
      | zero =>
          have h1 : (L.map g).prod = 1 := by
            refine prod_eq_of_list_lem_5 g L ?_
            intro y hy
            obtain ⟨j, hj, h_step_22707⟩ := List.getElem_of_mem hy
            have h2 := aux_sym_3753 (j + 1) (by simp only [List.length_cons]; omega) (by omega)
            rw [← h_step_22707]
            simpa using h2
          show (List.map g (b :: L)).prod = g b
          rw [List.map_cons, List.prod_cons, h1, mul_one]
      | succ i =>
          have hi' : i < L.length := by
            simp only [List.length_cons] at hi
            omega
          have hb : g b = 1 := by
            have h0 := aux_sym_3753 0 (by simp only [List.length_cons]; omega) (by omega)
            simpa using h0
          have h_step_12352 : (L.map g).prod = g L[i] := by
            refine ih i hi' ?_
            intro j hj hji
            have h2 := aux_sym_3753 (j + 1) (by simp only [List.length_cons]; omega) (by omega)
            simpa using h2
          show (List.map g (b :: L)).prod = g L[i]
          rw [List.map_cons, List.prod_cons, hb, one_mul]
          exact h_step_12352

private theorem of_scheme_sheaf_lem_205 (p : X ⟶ Spec (CommRingCat.of k))
    {V : X.Opens} (hV : IsAffineOpen V) {m : ℕ} (c : AuxNs4495 p V m)
    {D D' : X.IdealSheafData} {t s : Fin m} (aux_sym_1270 : t ≠ s)
    (h_step_8360 : schemeSheafComapDef_13 D V = c.finsetDef_119 {t})
    (h_step_20008 : schemeSheafComapDef_13 D' V = c.finsetDef_119 {s})
    {x : ↥X} (hx : x ∈ V)
    (hmax : sheafIdealDef D x = IsLocalRing.maximalIdeal (X.presheaf.stalk x))
    (h_step_36541 : x ∈ D'.support) : False := by
  classical
  have h_step_55850 : sheafIdealDef D x =
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.aux_sym_271 t)} : Set (X.presheaf.stalk x)) :=
    ideal_of_sheaf_lem_4 p hV c t D h_step_8360 x hx
  have h_step_46129 : sheafIdealDef D' x =
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.aux_sym_271 s)} : Set (X.presheaf.stalk x)) :=
    ideal_of_sheaf_lem_4 p hV c s D' h_step_20008 x hx
  have hle : sheafIdealDef D' x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    (local_ring_iff_of_sheaf_lem D' x).mp h_step_36541
  have hmem : (X.presheaf.germ V x hx).hom (c.aux_sym_271 s) ∈ sheafIdealDef D x := by
    rw [hmax]
    refine hle ?_
    rw [h_step_46129]
    exact Ideal.mem_span_singleton_self _
  rw [h_step_55850, Ideal.mem_span_singleton'] at hmem
  obtain ⟨g, hg⟩ := hmem
  let : Algebra Γ(X, V) (X.presheaf.stalk x) := (X.presheaf.germ V x hx).hom.toAlgebra
  have h_step_16442 : IsLocalization (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) := hV.isLocalization_stalk ⟨x, hx⟩
  have halg : (algebraMap Γ(X, V) (X.presheaf.stalk x)) = (X.presheaf.germ V x hx).hom := rfl
  obtain ⟨w, hw⟩ := IsLocalization.surj
    (M := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl) g
  have hw' : g * (X.presheaf.germ V x hx).hom (w.2 : Γ(X, V))
      = (X.presheaf.germ V x hx).hom w.1 := by
    rw [← halg]
    exact hw
  have heq : (algebraMap Γ(X, V) (X.presheaf.stalk x)) ((w.2 : Γ(X, V)) * c.aux_sym_271 s)
      = (algebraMap Γ(X, V) (X.presheaf.stalk x)) (w.1 * c.aux_sym_271 t) := by
    rw [map_mul, map_mul, halg, ← hg, ← hw']
    ring
  obtain ⟨v, aux_sym_6589⟩ : ∃ v : (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl,
      (v : Γ(X, V)) * ((w.2 : Γ(X, V)) * c.aux_sym_271 s)
        = (v : Γ(X, V)) * (w.1 * c.aux_sym_271 t) :=
    (IsLocalization.eq_iff_exists (M := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)
      (S := X.presheaf.stalk x)).mp heq
  have h_step_26873 : ((v : Γ(X, V)) * (w.2 : Γ(X, V))) ∈ Ideal.span ({c.aux_sym_271 t} : Set Γ(X, V)) := by
    refine ideal_mem_lem_29 hV c aux_sym_1270 ((v : Γ(X, V)) * (w.2 : Γ(X, V))) ?_
    have hmul : c.aux_sym_271 s * ((v : Γ(X, V)) * (w.2 : Γ(X, V)))
        = ((v : Γ(X, V)) * w.1) * c.aux_sym_271 t := by linear_combination aux_sym_6589
    rw [hmul]
    exact Ideal.mem_span_singleton'.mpr ⟨(v : Γ(X, V)) * w.1, rfl⟩
  have hunit : IsUnit ((X.presheaf.germ V x hx).hom ((v : Γ(X, V)) * (w.2 : Γ(X, V)))) := by
    rw [← halg, map_mul]
    exact (IsLocalization.map_units (X.presheaf.stalk x) v).mul
      (IsLocalization.map_units (X.presheaf.stalk x) w.2)
  have hfin : (X.presheaf.germ V x hx).hom ((v : Γ(X, V)) * (w.2 : Γ(X, V)))
      ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
    rw [← hmax, h_step_55850]
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp h_step_26873
    refine Ideal.mem_span_singleton'.mpr ⟨(X.presheaf.germ V x hx).hom z, ?_⟩
    rw [← map_mul, hz]
  exact (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hfin)) hunit

private theorem of_scheme_sheaf_lem_172 [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (I : X.IdealSheafData)
    (hE : AuxNs918 p E) {D : X.IdealSheafData} (hD : D ∈ E) {C : Set X}
    (hC : AuxNs3751 D C) :
    sheafIdealDef (sheafListProdDef E I) hC.isIrreducible.genericPoint =
      sheafIdealDef D hC.isIrreducible.genericPoint ^ sheafDef I hC.isIrreducible := by
  classical
  obtain ⟨i0, aux_sym_8999, h_step_2086⟩ := List.getElem_of_mem hD
  have hloc : schemeSheafDef_37 p D := of_scheme_sheaf_lem_76 p E hE D hD
  obtain ⟨-, hpos⟩ := (iff_of_scheme_sheaf_lem_39 p E).mp hE
  obtain ⟨U, h_step_14036, m, c, a, hinj, hnone, hsome⟩ :=
    AuxNs6368.aux_lem_7012 (hpos hC.isIrreducible.genericPoint)
  have h_step_49261 : sheafIdealDef D hC.isIrreducible.genericPoint
      = IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    local_ring_of_sheaf_lem p D hloc hC.isIrreducible hC.fld_910 hC.maximal
  have h_step_15859 : hC.isIrreducible.genericPoint ∈ D.support := hC.aux_mem_lem_2178
  obtain ⟨t, hat⟩ : ∃ t : Fin m, a i0 = some t := by
    cases hai : a i0 with
    | none =>
        refine absurd h_step_15859 (of_scheme_sheaf_lem_19 D U ?_ _ h_step_14036)
        rw [← h_step_2086]
        exact hnone i0 aux_sym_8999 hai
    | some t =>
        refine ⟨t, ?_⟩
        simp
  have h_step_36136 : schemeSheafComapDef_13 D U = c.finsetDef_119 {t} := by
    rw [← h_step_2086]
    exact hsome i0 aux_sym_8999 t hat
  have h_step_4318 : ∀ (j : ℕ) (hj : j < E.length), j ≠ i0 →
      hC.isIrreducible.genericPoint ∉ (E[j].support : Set ↥X) := by
    intro j hj h_step_8660 hmem
    cases haj : a j with
    | none =>
        exact of_scheme_sheaf_lem_19 E[j] U (hnone j hj haj) _ h_step_14036 hmem
    | some s =>
        have aux_sym_1270 : t ≠ s := by
          intro h
          exact h_step_8660 (hinj j hj i0 aux_sym_8999 t (by rw [haj, h]) hat)
        have h_step_25680 : hC.isIrreducible.genericPoint ∈ E[j].support := hmem
        have h_step_12858 : hC.isIrreducible.genericPoint ∈ (⨆ W : X.affineOpens, (W : X.Opens)) := by
          rw [AlgebraicGeometry.iSup_affineOpens_eq_top X]
          trivial
        obtain ⟨W, h_step_980⟩ := TopologicalSpace.Opens.mem_iSup.mp h_step_12858
        obtain ⟨f, hfU, h_step_31929⟩ :=
          W.2.exists_basicOpen_le (⟨hC.isIrreducible.genericPoint, h_step_14036⟩ : ↥U) h_step_980
        have h_step_45160 : hC.isIrreducible.genericPoint ∈ X.basicOpen f := h_step_31929
        have h_step_24819 : IsAffineOpen (X.basicOpen f) := W.2.basicOpen f
        exact of_scheme_sheaf_lem_205 p h_step_24819 (c.aux_decl_105 hfU) aux_sym_1270
          (eq_of_sheaf_finset_lem_3 hfU c D {t} h_step_36136)
          (eq_of_sheaf_finset_lem_3 hfU c E[j] {s} (hsome j hj s haj))
          h_step_45160 h_step_49261 h_step_25680
  have aux_sym_8200 : (E.map (fun D' => sheafIdealDef (sheafDef_25 I D') hC.isIrreducible.genericPoint)).prod
      = sheafIdealDef (sheafDef_25 I E[i0]) hC.isIrreducible.genericPoint := by
    refine list_prod_lt_lem
      (fun D' => sheafIdealDef (sheafDef_25 I D') hC.isIrreducible.genericPoint) E i0 aux_sym_8999 ?_
    intro j hj h_step_8660
    show sheafIdealDef (sheafDef_25 I E[j]) hC.isIrreducible.genericPoint = 1
    have h1 : sheafIdealDef (sheafDef_25 I E[j]) hC.isIrreducible.genericPoint = ⊤ :=
      eq_of_sheaf_lem_9 I E[j] (h_step_4318 j hj h_step_8660)
    rw [h1, Ideal.one_eq_top]
  rw [prod_of_sheaf_list_lem, aux_sym_8200, h_step_2086,
    eq_of_scheme_sheaf_lem_33 p I hloc hC hC.aux_mem_lem_2726]

theorem of_scheme_sheaf_lem_162 [TopologicalSpace.NoetherianSpace ↥X]
    [IsLocallyNoetherian X] (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (I : X.IdealSheafData) (hE : AuxNs918 p E)
    (hI : AuxNs2963 I) {D : X.IdealSheafData} (hD : D ∈ E) {C : Set X}
    (hC : AuxNs3751 D C) :
    aux_sym_9990 (sheafListProdDef E I) hC.isIrreducible.genericPoint =
      (sheafDef I hC.isIrreducible : ℕ∞) := by
  classical
  have hloc : schemeSheafDef_37 p D := of_scheme_sheaf_lem_76 p E hE D hD
  have h_step_49261 : sheafIdealDef D hC.isIrreducible.genericPoint
      = IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    local_ring_of_sheaf_lem p D hloc hC.isIrreducible hC.fld_910 hC.maximal
  have h_step_10145 : sheafIdealDef (sheafListProdDef E I) hC.isIrreducible.genericPoint
      = sheafIdealDef D hC.isIrreducible.genericPoint ^ sheafDef I hC.isIrreducible :=
    of_scheme_sheaf_lem_172 p E I hE hD hC
  have hmono : sheafIdealDef (sheafListProdDef E I) hC.isIrreducible.genericPoint
      = IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint)
        ^ sheafDef I hC.isIrreducible := by
    rw [h_step_10145, h_step_49261]
  have h_step_36292 : aux_sym_9990 I hC.isIrreducible.genericPoint
      = ((sheafDef I hC.isIrreducible : ℕ) : ℕ∞) :=
    (eq_of_sheaf_lem hC hI).symm
  have h3 : sheafIdealDef I hC.isIrreducible.genericPoint
      ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint)
        ^ sheafDef I hC.isIrreducible := by
    rw [← h_step_49261]
    exact le_of_sheaf_lem_2 p D hloc hC.isIrreducible
      hC.fld_910 hC.maximal I (sheafDef I hC.isIrreducible)
      (le_of_eq h_step_36292.symm) hC.isIrreducible.genericPoint hC.aux_mem_lem_2726
  refine le_antisymm ?_ ((local_ring_iff_of_sheaf_lem_2 _ _ _).mpr (le_of_eq hmono))
  by_contra hcon
  have h2 : ((sheafDef I hC.isIrreducible + 1 : ℕ) : ℕ∞)
      ≤ aux_sym_9990 (sheafListProdDef E I) hC.isIrreducible.genericPoint :=
    aux_le_lem_280 (sheafDef I hC.isIrreducible) _ hcon
  rw [local_ring_iff_of_sheaf_lem_2, hmono] at h2
  exact le_of_sheaf_lem_4 p D hloc hC.isIrreducible hC.fld_910
    hC.maximal I (sheafDef I hC.isIrreducible) h_step_36292
    (by rw [h_step_49261]; exact le_trans h3 h2)

def sheafListDef_16 [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (E : List X.IdealSheafData) (I : X.IdealSheafData) : X.IdealSheafData :=
  sheafDef_17 I (sheafListProdDef E I)

theorem eq_of_sheaf_list_lem_27 [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (E : List X.IdealSheafData) (I : X.IdealSheafData) :
    sheafListDef_16 E I = sheafDef_17 I (sheafListProdDef E I) := rfl

private theorem ideal_list_lt_lem {R : Type*} [CommRing R] {α : Type*}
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
      have aux_sym_989 : F b = Ideal.span ({g 0} : Set R) := by
        have h := hF 0 (by simp only [List.length_cons]; omega)
        simpa using h
      have h_step_18726 : z ∈ Ideal.span ({g 0} : Set R) :=
        hz 0 (by simp only [List.length_cons]; omega)
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp h_step_18726
      have hzy : z = g 0 * y := by rw [← hy]; ring
      have h_step_6122 : y ∈ (L.map F).prod := by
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
          have h_step_1589 : g 0 * y ∈ Ideal.span ({g (i + 1) ^ 1} : Set R) := by
            rw [pow_one, ← hzy]
            exact hzi
          have h3 := hcan (i + 1) (by simp only [List.length_cons]; omega) 0
            (by simp only [List.length_cons]; omega) (by omega) 1 y h_step_1589
          rwa [pow_one] at h3
      have hg0 : g 0 ∈ F b := by
        rw [aux_sym_989]
        exact Ideal.mem_span_singleton_self _
      rw [List.map_cons, List.prod_cons, hzy]
      exact Ideal.mul_mem_mul hg0 h_step_6122

private theorem ideal_alg_hom_mem_of_localization_lem {S : Type*} [CommRing S] {q : Submonoid S}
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
  obtain ⟨v, aux_sym_6589⟩ := Ideal.mem_span_singleton'.mp (hcan _ hmem)
  have aux_sym_5024 : z * algebraMap S A ((w₁ : S) * (w₂ : S) * (cc : S)) ∈
      Ideal.span ({algebraMap S A d} : Set A) := by
    refine Ideal.mem_span_singleton'.mpr ⟨algebraMap S A v, ?_⟩
    have aux_sym_10106 : algebraMap S A (z₀ * (w₂ : S) * (cc : S)) = algebraMap S A (v * d) := by rw [aux_sym_6589]
    simp only [map_mul] at aux_sym_10106 ⊢
    linear_combination -aux_sym_10106 - (algebraMap S A (w₂ : S) * algebraMap S A (cc : S)) * hz₁
  have hunit : IsUnit (algebraMap S A ((w₁ : S) * (w₂ : S) * (cc : S))) := by
    have h1 := IsLocalization.map_units (M := q) (S := A) w₁
    have h2 := IsLocalization.map_units (M := q) (S := A) w₂
    have h3 := IsLocalization.map_units (M := q) (S := A) cc
    rw [map_mul, map_mul]
    exact (h1.mul h2).mul h3
  obtain ⟨aux_sym_538, h_step_8547⟩ := hunit
  have h7 := (Ideal.span ({algebraMap S A d} : Set A)).mul_mem_right ((aux_sym_538⁻¹ : Aˣ) : A) aux_sym_5024
  rw [mul_assoc, ← h_step_8547, Units.mul_inv, mul_one] at h7
  exact h7

private theorem ideal_mem_of_scheme_lem_2 (p : X ⟶ Spec (CommRingCat.of k))
    {V : X.Opens} (hV : IsAffineOpen V) {m : ℕ} (c : AuxNs4495 p V m) {x : X} (hx : x ∈ V)
    {i j : Fin m} (hij : i ≠ j) (N : ℕ) (z : X.presheaf.stalk x)
    (hz : (X.presheaf.germ V x hx).hom (c.aux_sym_271 j) * z ∈
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.aux_sym_271 i) ^ N} : Set (X.presheaf.stalk x))) :
    z ∈ Ideal.span ({(X.presheaf.germ V x hx).hom (c.aux_sym_271 i) ^ N} :
      Set (X.presheaf.stalk x)) := by
  let : Algebra Γ(X, V) (X.presheaf.stalk x) := (X.presheaf.germ V x hx).hom.toAlgebra
  have : IsLocalization (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (X.presheaf.stalk x) :=
    hV.isLocalization_stalk ⟨x, hx⟩
  have aux_sym_5060 : ∀ y : Γ(X, V), algebraMap Γ(X, V) (X.presheaf.stalk x) y =
      (X.presheaf.germ V x hx).hom y := fun _ => rfl
  have aux_sym_5406 : algebraMap Γ(X, V) (X.presheaf.stalk x) (c.aux_sym_271 i ^ N) =
      (X.presheaf.germ V x hx).hom (c.aux_sym_271 i) ^ N := by
    rw [map_pow, aux_sym_5060]
  have h_step_7688 := ideal_alg_hom_mem_of_localization_lem
    (q := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl) (c.aux_sym_271 j) (c.aux_sym_271 i ^ N)
    (fun w hw => ideal_mem_lem_6 hV c hij N w hw) z
    (by rw [aux_sym_5406, aux_sym_5060]; exact hz)
  rwa [aux_sym_5406] at h_step_7688

theorem eq_of_scheme_sheaf_lem_254 [TopologicalSpace.NoetherianSpace ↥X]
    [IsLocallyNoetherian X] (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (I : X.IdealSheafData) (hE : AuxNs918 p E) :
    sheafListProdDef E I * sheafListDef_16 E I = I := by
  have hM : AuxNs5008 (sheafListProdDef E I) :=
    of_scheme_sheaf_lem_6 p E I hE
  have hIM : I ≤ sheafListProdDef E I := by
    rw [iff_of_scheme_sheaf_lem_8]
    intro x
    obtain ⟨-, h_step_21759⟩ := (iff_of_scheme_sheaf_lem_39 p E).mp hE
    obtain ⟨U, hxU, m, c, aux_sym_1895, hinj, hnone, hsome⟩ := AuxNs6368.aux_lem_7012 (h_step_21759 x)
    obtain ⟨V, h_step_24819, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hxU
    have h_step_15124 : ∀ i : ℕ, ∃ aux_sym_2758 : X.presheaf.stalk x, ∀ h : i < E.length,
        sheafIdealDef (sheafDef_25 I (E[i]'h)) x = Ideal.span ({aux_sym_2758} : Set (X.presheaf.stalk x)) ∧
        sheafIdealDef I x ≤ Ideal.span ({aux_sym_2758} : Set (X.presheaf.stalk x)) ∧
        (aux_sym_2758 = 1 ∨ ∃ (t : Fin m) (aux_sym_1749 : ℕ), aux_sym_1895 i = some t ∧
          aux_sym_2758 = (X.presheaf.germ V x hxV).hom ((c.aux_decl_105 hVU).aux_sym_271 t) ^ aux_sym_1749) := by
      intro i
      by_cases hi : i < E.length
      · by_cases hxs : x ∈ (((E[i]'hi)).support : Set ↥X)
        · have h_step_17366 : schemeSheafDef_37 p (E[i]'hi) :=
            of_scheme_sheaf_lem_76 p E hE (E[i]'hi) (List.getElem_mem hi)
          obtain ⟨C, hC, hxC⟩ := mem_of_scheme_sheaf_lem_8 (E[i]'hi) x hxs
          have h_step_45595 : ∃ t : Fin m, aux_sym_1895 i = some t := by
            by_contra hcon
            push Not at hcon
            have h_step_41922 : aux_sym_1895 i = none := by
              cases hca : aux_sym_1895 i with
              | none => rfl
              | some t => exact absurd hca (hcon t)
            exact absurd hxs (of_scheme_sheaf_lem_19 (E[i]'hi) U
              (hnone i hi h_step_41922) x hxU)
          obtain ⟨t, aux_sym_9233⟩ := h_step_45595
          have h_step_36136 : schemeSheafComapDef_13 (E[i]'hi) U = c.finsetDef_119 {t} := hsome i hi t aux_sym_9233
          have h_step_8360 : schemeSheafComapDef_13 (E[i]'hi) V = (c.aux_decl_105 hVU).finsetDef_119 {t} :=
            eq_of_sheaf_finset_lem_3 hVU c (E[i]'hi) {t} h_step_36136
          have hst : sheafIdealDef (E[i]'hi) x =
              Ideal.span ({(X.presheaf.germ V x hxV).hom ((c.aux_decl_105 hVU).aux_sym_271 t)} :
                Set (X.presheaf.stalk x)) :=
            ideal_of_sheaf_lem_4 p h_step_24819 (c.aux_decl_105 hVU) t (E[i]'hi) h_step_8360 x hxV
          have hA : sheafIdealDef (sheafDef_25 I (E[i]'hi)) x =
              Ideal.span ({(X.presheaf.germ V x hxV).hom ((c.aux_decl_105 hVU).aux_sym_271 t) ^
                sheafDef I hC.isIrreducible} : Set (X.presheaf.stalk x)) := by
            rw [eq_of_scheme_sheaf_lem_33 p I h_step_17366 hC hxC, hst, Ideal.span_singleton_pow]
          have hB : sheafIdealDef I x ≤
              Ideal.span ({(X.presheaf.germ V x hxV).hom ((c.aux_decl_105 hVU).aux_sym_271 t) ^
                sheafDef I hC.isIrreducible} : Set (X.presheaf.stalk x)) := by
            have hn : ((sheafDef I hC.isIrreducible : ℕ) : ℕ∞) ≤
                aux_sym_9990 I hC.isIrreducible.genericPoint := by
              rw [eq_of_sheaf_lem_8]
              exact ENat.natCast_toNat_le_self _
            have hle := le_of_sheaf_lem_2 p (E[i]'hi) h_step_17366
              hC.isIrreducible hC.fld_910 hC.maximal I
              (sheafDef I hC.isIrreducible) hn x hxC
            rwa [hst, Ideal.span_singleton_pow] at hle
          exact ⟨(X.presheaf.germ V x hxV).hom ((c.aux_decl_105 hVU).aux_sym_271 t) ^
            sheafDef I hC.isIrreducible,
            fun _ => ⟨hA, hB, Or.inr ⟨t, sheafDef I hC.isIrreducible, aux_sym_9233, rfl⟩⟩⟩
        · have hA : sheafIdealDef (sheafDef_25 I (E[i]'hi)) x =
              Ideal.span ({1} : Set (X.presheaf.stalk x)) := by
            rw [eq_of_sheaf_lem_9 I (E[i]'hi) hxs,
              Ideal.span_singleton_one]
          have hB : sheafIdealDef I x ≤ Ideal.span ({1} : Set (X.presheaf.stalk x)) := by
            rw [Ideal.span_singleton_one]
            exact le_top
          exact ⟨1, fun _ => ⟨hA, hB, Or.inl rfl⟩⟩
      · exact ⟨1, fun h => absurd h hi⟩
    choose aux_sym_2758 hee using h_step_15124
    have hcan : ∀ (i : ℕ), i < E.length → ∀ (j : ℕ), j < E.length → i ≠ j →
        ∀ (n : ℕ) (w : X.presheaf.stalk x),
          aux_sym_2758 j * w ∈ Ideal.span ({aux_sym_2758 i ^ n} : Set (X.presheaf.stalk x)) →
            w ∈ Ideal.span ({aux_sym_2758 i ^ n} : Set (X.presheaf.stalk x)) := by
      intro i hi j hj hij n w hw
      rcases (hee i hi).2.2 with hi1 | ⟨aux_sym_1530, bi, hai, aux_sym_5070⟩
      · rw [hi1, one_pow, Ideal.span_singleton_one]
        exact Submodule.mem_top
      · rcases (hee j hj).2.2 with hj1 | ⟨aux_sym_2646, aux_sym_8152, haj, h_step_54970⟩
        · rw [hj1, one_mul] at hw
          exact hw
        · have htne : aux_sym_1530 ≠ aux_sym_2646 := by
            intro h_step_36891
            refine hij ?_
            have h_step_14513 : aux_sym_1895 j = some aux_sym_1530 := by rw [h_step_36891]; exact haj
            exact hinj i hi j hj aux_sym_1530 hai h_step_14513
          have h_step_13455 : ∀ (N : ℕ) (aux_sym_5578 : X.presheaf.stalk x),
              (X.presheaf.germ V x hxV).hom ((c.aux_decl_105 hVU).aux_sym_271 aux_sym_2646) * aux_sym_5578 ∈
                Ideal.span ({(X.presheaf.germ V x hxV).hom ((c.aux_decl_105 hVU).aux_sym_271 aux_sym_1530) ^ N} :
                  Set (X.presheaf.stalk x)) →
              aux_sym_5578 ∈ Ideal.span ({(X.presheaf.germ V x hxV).hom ((c.aux_decl_105 hVU).aux_sym_271 aux_sym_1530) ^ N} :
                  Set (X.presheaf.stalk x)) :=
            fun N aux_sym_5578 h_step_45611 =>
              ideal_mem_of_scheme_lem_2 p h_step_24819 (c.aux_decl_105 hVU) hxV htne N aux_sym_5578 h_step_45611
          rw [aux_sym_5070, h_step_54970] at hw
          rw [aux_sym_5070]
          rw [← pow_mul] at hw ⊢
          exact ideal_mem_lem_8 _ _ h_step_13455 (bi * n) aux_sym_8152 w hw
    rw [prod_of_sheaf_list_lem]
    intro z hz
    refine ideal_list_lt_lem (fun D => sheafIdealDef (sheafDef_25 I D) x) E aux_sym_2758 ?_
      hcan z ?_
    · intro i h
      exact (hee i h).1
    · intro i h
      exact (hee i h).2.1 hz
  rw [eq_of_sheaf_list_lem_27]
  exact hM.eq_of_sheaf_lem_22 hIM

private theorem sheaf_ideal_le_lem (Ω : X.Opens)
    (V : Ω.toScheme.affineOpens) :
    ∃ (W : X.affineOpens) (e : (V : Ω.toScheme.Opens) ≤
        (TopologicalSpace.Opens.map Ω.ι.base).obj (W : X.Opens)),
      (W : X.Opens) ≤ Ω ∧ ∀ A : X.IdealSheafData,
        (A.comap Ω.ι).ideal V
          = Ideal.map (Ω.ι.appLE (W : X.Opens) (V : Ω.toScheme.Opens) e).hom (A.ideal W) := by
  have h_step_40528 : IsAffineOpen (Ω.ι ''ᵁ (V : Ω.toScheme.Opens)) :=
    V.2.image_of_isOpenImmersion Ω.ι
  have he : (V : Ω.toScheme.Opens) ≤
      (TopologicalSpace.Opens.map Ω.ι.base).obj (Ω.ι ''ᵁ (V : Ω.toScheme.Opens)) := by
    intro y hy
    exact ⟨y, hy, rfl⟩
  have hle : (Ω.ι ''ᵁ (V : Ω.toScheme.Opens)) ≤ Ω := by
    rintro z ⟨y, -, rfl⟩
    exact y.2
  exact ⟨⟨_, h_step_40528⟩, he, hle, fun A =>
    Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 A Ω.ι ⟨_, h_step_40528⟩ V he⟩

private theorem comap_eq_of_sheaf_lem_9 (A B : X.IdealSheafData) (Ω : X.Opens)
    (h : ∀ W : X.affineOpens, (W : X.Opens) ≤ Ω → A.ideal W = B.ideal W) :
    A.comap Ω.ι = B.comap Ω.ι := by
  refine le_antisymm ?_ ?_
  · intro V
    obtain ⟨W, e, hW, aux_sym_4336⟩ := sheaf_ideal_le_lem Ω V
    rw [aux_sym_4336 A, aux_sym_4336 B, h W hW]
  · intro V
    obtain ⟨W, e, hW, aux_sym_4336⟩ := sheaf_ideal_le_lem Ω V
    rw [aux_sym_4336 A, aux_sym_4336 B, h W hW]

private theorem sheaf_comap_eq_lem_4 (Ω : X.Opens) :
    (1 : X.IdealSheafData).comap Ω.ι = 1 := by
  rw [Scheme.IdealSheafData.one_eq_top]
  exact Scheme.IdealSheafData.comap_top _

private theorem comap_prod_eq_lem (Ω : X.Opens) :
    ∀ (n : ℕ) (J : Fin n → X.IdealSheafData),
      (∏ i, J i).comap Ω.ι = ∏ i, (J i).comap Ω.ι := by
  intro n
  induction n with
  | zero =>
      intro J
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact sheaf_comap_eq_lem_4 Ω
  | succ n ih =>
      intro J
      rw [Fin.prod_univ_succ, Scheme.IdealSheafData.aux_sym_10190, ih (fun i => J i.succ),
        Fin.prod_univ_succ]

private theorem le_of_scheme_sheaf_lem_9 [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (I D : X.IdealSheafData)
    (hD : schemeSheafDef_37 p D) (x : X) :
    ∃ Ω : X.Opens, x ∈ Ω ∧ ∃ a : ℕ, ∀ W : X.affineOpens, (W : X.Opens) ≤ Ω →
      (sheafDef_25 I D).ideal W = (D ^ a).ideal W := by
  classical
  have h_step_8495 : ∀ C' : Set X, C' ∈ sheafFinsetDef D ↔ AuxNs3751 D C' := by
    intro C'
    simp only [sheafFinsetDef, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have h_step_52047 : ∀ W : X.affineOpens,
      (((sheafFinsetDef D).toList.map (fun C => schemeSheafDef_78 I D C)).prod).ideal W
        ≤ (sheafDef_25 I D).ideal W := by
    intro W
    have hle : ((sheafFinsetDef D).toList.map (fun C => schemeSheafDef_78 I D C)).prod
        ≤ sheafDef_25 I D := by
      rw [eq_of_sheaf_lem_23]
      refine Finset.le_inf ?_
      intro C' hC'
      exact sheaf_list_le_lem _ (schemeSheafDef_78 I D C')
        (List.mem_map.mpr ⟨C', Finset.mem_toList.mpr hC', rfl⟩)
    exact hle W
  by_cases hx : ∃ C ∈ sheafFinsetDef D, x ∈ C
  · obtain ⟨C₀, h_step_15502, h_step_36137⟩ := hx
    have hC₀ : AuxNs3751 D C₀ := (h_step_8495 C₀).mp h_step_15502
    obtain ⟨V, hV, hxV, n, c, j, h_step_8360, h_step_22515, -, h_step_43093, -⟩ :=
      hC₀.scheme_sheaf_le_lem_8 p hD x h_step_36137
    refine ⟨V, hxV, sheafDef I hC₀.isIrreducible, ?_⟩
    intro W hWV
    have hres : schemeSheafComapDef_13 D (W : X.Opens) = (c.aux_decl_105 hWV).finsetDef_119 {j} :=
      eq_of_sheaf_finset_lem_3 hWV c D {j} h_step_8360
    have h_step_5674 : D.ideal W = Ideal.span {(c.aux_decl_105 hWV).aux_sym_271 j} := by
      have h1 := AuxNs4495.ideal_eq_of_sheaf_finset_lem (c.aux_decl_105 hWV) W.2 D {j} hres
      simpa using h1
    have h_step_42419 : (schemeSheafDef_78 I D C₀).ideal W
        = Ideal.span {(c.aux_decl_105 hWV).aux_sym_271 j ^ sheafDef I hC₀.isIrreducible} := by
      rw [scheme_sheaf_lem_17 I D hC₀, eq_of_sheaf_lem_25,
        h_step_43093 W hWV, h_step_5674, Ideal.span_singleton_pow]
    have h_step_9761 : (D ^ sheafDef I hC₀.isIrreducible).ideal W
        = Ideal.span {(c.aux_decl_105 hWV).aux_sym_271 j ^ sheafDef I hC₀.isIrreducible} := by
      rw [eq_of_sheaf_lem_25, h_step_5674, Ideal.span_singleton_pow]
    have h_step_4318 : ∀ C : Set X, C ∈ (sheafFinsetDef D).toList → C ≠ C₀ →
        (schemeSheafDef_78 I D C).ideal W = ⊤ := by
      intro C h_step_27299 aux_sym_8036
      have h_step_54506 : AuxNs3751 D C := (h_step_8495 C).mp (Finset.mem_toList.mp h_step_27299)
      refine eq_of_sheaf_lem_19 I D C W ?_
      intro y hy h_step_32025
      have hyV : y ∈ V := hWV hy
      have h_step_27721 : y ∈ (D.support : Set X) := h_step_54506.fld_910 h_step_32025
      have h_step_32155 : y ∈ C₀ := h_step_22515 y hyV h_step_27721
      have hdisj : Disjoint C C₀ := h_step_54506.aux_lem_25 hC₀ p hD aux_sym_8036
      exact (Set.disjoint_left.mp hdisj h_step_32025) h_step_32155
    have h_step_17080 : (((sheafFinsetDef D).toList.map
        (fun C => schemeSheafDef_78 I D C)).prod).ideal W = (schemeSheafDef_78 I D C₀).ideal W := by
      rw [prod_eq_of_sheaf_list_lem, List.map_map]
      refine list_prod_ne_lem (fun C => (schemeSheafDef_78 I D C).ideal W)
        ((sheafFinsetDef D).toList) C₀ (Finset.nodup_toList _)
        (Finset.mem_toList.mpr h_step_15502) ?_
      intro C' hC' aux_sym_8036
      show (schemeSheafDef_78 I D C').ideal W = 1
      rw [Ideal.one_eq_top]
      exact h_step_4318 C' hC' aux_sym_8036
    rw [h_step_9761, ← h_step_42419]
    refine le_antisymm ?_ ?_
    · have hle : sheafDef_25 I D ≤ schemeSheafDef_78 I D C₀ := by
        rw [eq_of_sheaf_lem_23]
        exact Finset.inf_le h_step_15502
      exact hle W
    · rw [← h_step_17080]
      exact h_step_52047 W
  · push Not at hx
    have hclosed : IsClosed (⋃ C ∈ (sheafFinsetDef D : Set (Set X)), C) := by
      refine Set.Finite.isClosed_biUnion (sheafFinsetDef D).finite_toSet ?_
      intro C hC
      exact ((h_step_8495 C).mp (Finset.mem_coe.mp hC)).aux_lem_288
    refine ⟨⟨(⋃ C ∈ (sheafFinsetDef D : Set (Set X)), C)ᶜ, hclosed.isOpen_compl⟩,
      ?_, 0, ?_⟩
    · intro hmem
      rw [Set.mem_iUnion₂] at hmem
      obtain ⟨C, hC, hxC⟩ := hmem
      exact hx C (Finset.mem_coe.mp hC) hxC
    · intro W h_step_24408
      rw [pow_zero, sheaf_eq_lem_4, Ideal.one_eq_top]
      have aux_sym_3246 : ∀ C ∈ (sheafFinsetDef D).toList,
          (schemeSheafDef_78 I D C).ideal W = 1 := by
        intro C hC
        rw [Ideal.one_eq_top]
        refine eq_of_sheaf_lem_19 I D C W ?_
        intro y hy h_step_32025
        have hyS : y ∈ (⋃ C' ∈ (sheafFinsetDef D : Set (Set X)), C') :=
          Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_toList.mp hC)) h_step_32025
        exact absurd hyS (h_step_24408 hy)
      have h_step_21373 : (((sheafFinsetDef D).toList.map
          (fun C => schemeSheafDef_78 I D C)).prod).ideal W = ⊤ := by
        rw [prod_eq_of_sheaf_list_lem, List.map_map, ← Ideal.one_eq_top]
        exact prod_eq_of_list_lem_5 (fun C => (schemeSheafDef_78 I D C).ideal W)
          ((sheafFinsetDef D).toList) aux_sym_3246
      refine le_antisymm le_top ?_
      rw [← h_step_21373]
      exact h_step_52047 W

private theorem sheaf_list_le_of_scheme_lem
    [TopologicalSpace.NoetherianSpace ↥X] (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (x : X) :
    ∀ (n : ℕ) (g : Fin n → X.IdealSheafData), (∀ i, schemeSheafDef_37 p (g i)) →
      ∃ Ω : X.Opens, x ∈ Ω ∧ ∃ a : Fin n → ℕ, ∀ W : X.affineOpens, (W : X.Opens) ≤ Ω →
        ((List.ofFn fun i => sheafDef_25 I (g i)).prod).ideal W = (∏ i, g i ^ a i).ideal W := by
  intro n
  induction n with
  | zero =>
      intro g _
      refine ⟨⊤, trivial, Fin.elim0, ?_⟩
      intro W _
      simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.prod_empty]
  | succ n ih =>
      intro g hg
      obtain ⟨Ω₁, h_step_49014, a₀, h₁⟩ := le_of_scheme_sheaf_lem_9 p I (g 0) (hg 0) x
      obtain ⟨Ω₂, h_step_4860, a', h₂⟩ := ih (fun i => g i.succ) (fun i => hg i.succ)
      refine ⟨Ω₁ ⊓ Ω₂, ⟨h_step_49014, h_step_4860⟩, Fin.cons a₀ a', ?_⟩
      intro W hW
      have e1 := h₁ W (le_trans hW inf_le_left)
      have e2 := h₂ W (le_trans hW inf_le_right)
      simp only [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
      rw [eq_of_sheaf_lem_6, eq_of_sheaf_lem_6, e1, e2]
      simp only [Fin.cons_zero, Fin.cons_succ]

theorem sheaf_exists_of_scheme_list_lem [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (E : List X.IdealSheafData)
    (hE : AuxNs918 p E) (I : X.IdealSheafData) (hI : AuxNs2963 I) :
    ∃ M N : X.IdealSheafData, AuxNs6137 E I M N := by
  classical
  have h_step_54123 : ∀ i : Fin E.length, schemeSheafDef_37 p (E.get i) := by
    intro i
    refine of_scheme_sheaf_lem_76 p E hE _ ?_
    simp
  refine ⟨sheafListProdDef E I, sheafListDef_16 E I, ?_, ?_, ?_, ?_⟩
  · exact (eq_of_scheme_sheaf_lem_254 p E I hE).symm
  · intro z hz
    by_contra hcon
    have hnot : ∀ D ∈ E, z ∉ (D.support : Set X) := by
      intro D hD hmem
      refine hcon ?_
      rw [Set.mem_iUnion₂]
      exact ⟨D, hD, hmem⟩
    have htop : sheafIdealDef (sheafListProdDef E I) z = ⊤ := by
      rw [prod_of_sheaf_list_lem, ← Ideal.one_eq_top]
      refine prod_eq_of_list_lem_5 (fun D => sheafIdealDef (sheafDef_25 I D) z) E ?_
      intro D hD
      rw [eq_of_sheaf_lem_9 I D (hnot D hD), Ideal.one_eq_top]
    have hz' : z ∈ (sheafListProdDef E I).support := hz
    exact (iff_of_sheaf_lem_13 (sheafListProdDef E I) z).mp hz' htop
  · intro x
    obtain ⟨Ω, h_step_30220, a, ha⟩ :=
      sheaf_list_le_of_scheme_lem p I x E.length E.get h_step_54123
    refine ⟨Ω, h_step_30220, a, ?_⟩
    have hlist : (List.ofFn fun i : Fin E.length => sheafDef_25 I (E.get i))
        = E.map fun D => sheafDef_25 I D := by
      refine List.ext_getElem (by simp) ?_
      intro i h1 h2
      simp
    have h_step_54194 : (sheafListProdDef E I).comap Ω.ι
        = (∏ i : Fin E.length, E.get i ^ a i).comap Ω.ι := by
      refine comap_eq_of_sheaf_lem_9 _ _ Ω ?_
      intro W hW
      have hW' := ha W hW
      rw [hlist] at hW'
      rw [prod_eq_of_sheaf_list_lem_2]
      exact hW'
    rw [h_step_54194, comap_prod_eq_lem Ω E.length (fun i => E.get i ^ a i)]
    exact Finset.prod_congr rfl
      (fun i _ => Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2 (E.get i) Ω.ι (a i))
  · intro D hD C h_step_40295 h_step_30178 h_step_20122 h_step_12645
    have hC : AuxNs3751 D C :=
      { isIrreducible := h_step_40295
        maximal := fun C' h1 h2 h3 => Set.Subset.antisymm (h_step_20122 C' h1 h3 h2) h2
        fld_910 := h_step_30178 }
    have hloc : schemeSheafDef_37 p D := of_scheme_sheaf_lem_76 p E hE D hD
    have h_step_49261 : sheafIdealDef D hC.isIrreducible.genericPoint
        = IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
      local_ring_of_sheaf_lem p D hloc hC.isIrreducible hC.fld_910
        hC.maximal
    have h_step_30712 : sheafIdealDef (sheafListProdDef E I) hC.isIrreducible.genericPoint
        = IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint)
          ^ sheafDef I hC.isIrreducible := by
      rw [of_scheme_sheaf_lem_172 p E I hE hD hC, h_step_49261]
    have hN : sheafIdealDef (sheafListDef_16 E I) hC.isIrreducible.genericPoint
        ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
      (local_ring_iff_of_sheaf_lem _ _).mp (h_step_12645 hC.aux_mem_lem_2726)
    have h_step_21403 : sheafIdealDef I hC.isIrreducible.genericPoint
        = sheafIdealDef (sheafListProdDef E I) hC.isIrreducible.genericPoint
          * sheafIdealDef (sheafListDef_16 E I) hC.isIrreducible.genericPoint := by
      rw [← eq_of_sheaf_lem_50, eq_of_scheme_sheaf_lem_254 p E I hE]
    have hle : sheafIdealDef I hC.isIrreducible.genericPoint
        ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint)
          ^ (sheafDef I hC.isIrreducible + 1) := by
      rw [h_step_21403, h_step_30712, pow_succ]
      exact Ideal.mul_mono le_rfl hN
    have h2 : ((sheafDef I hC.isIrreducible + 1 : ℕ) : ℕ∞)
        ≤ aux_sym_9990 I hC.isIrreducible.genericPoint :=
      (local_ring_iff_of_sheaf_lem_2 I _ _).mpr hle
    rw [← eq_of_sheaf_lem hC hI] at h2
    have h3 : sheafDef I hC.isIrreducible + 1
        ≤ sheafDef I hC.isIrreducible := by exact_mod_cast h2
    omega

end AuxNs6572

end
