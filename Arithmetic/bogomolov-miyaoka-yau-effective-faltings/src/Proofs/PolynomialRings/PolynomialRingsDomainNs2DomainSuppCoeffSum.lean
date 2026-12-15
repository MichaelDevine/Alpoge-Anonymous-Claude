import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs440CardEq534
import Proofs.PolynomialRings.PolynomialRingsNs1244PolynomialRingsEq
import Proofs.MatrixLinear.MatrixLinearNs1668MvpolyPolyDeg
import Proofs.PolynomialRings.PolynomialRingsNs1202PolynomialRingsEq

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsDomainNs2

open Arithmetic2.MilnorWood.PolynomialRingsNs482

variable {R : Type} [CommRing R]

def suppCoeffSumDef_6 (F : PolynomialRingsNs232 R) (i k : ℕ) : R :=
  ∑ m ∈ F.support.filter (fun m => m 0 = i ∧ m 2 = k), F.coeff m

lemma polynomial_rings_eq_lem_1692 {R' : Type} [CommRing R'] (φ : R →+* R') (F : PolynomialRingsNs232 R) (i k : ℕ) :
    suppCoeffSumDef_6 (map φ F) i k = φ (suppCoeffSumDef_6 F i k) := by
  unfold suppCoeffSumDef_6
  rw [map_sum]
  have hsub : (map φ F).support.filter (fun m => m 0 = i ∧ m 2 = k) ⊆
      F.support.filter (fun m => m 0 = i ∧ m 2 = k) :=
    Finset.filter_subset_filter _ (support_map_subset φ F)
  rw [Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun m _ => coeff_map φ F m
  · intro m polynomial_rings_exists_lem_126 hm
    by_contra h
    exact hm (Finset.mem_filter.mpr ⟨mem_support_iff.mpr h, (Finset.mem_filter.mp polynomial_rings_exists_lem_126).2⟩)

def absDef_100 (δ : ℕ) : Fin (genus δ) ≃ ((Finset.range δ).sigma fun k => Finset.Ioo 0 k) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, ConvexMeasureNs1032.MatrixLinearNs8.CombinatoricsGraphNs440.card_eq_lem_534])).symm



def wittSubspaceDef_866 (D : ℕ) (m : Fin 3 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (m 0) + Finsupp.single 1 (D - m 0 - m 2) + Finsupp.single 2 (m 2)

lemma polynomial_rings_eq_lem_4892 (D : ℕ) (m : Fin 3 →₀ ℕ) :
    wittSubspaceDef_866 D m 0 = m 0 ∧ wittSubspaceDef_866 D m 1 = D - m 0 - m 2 ∧ wittSubspaceDef_866 D m 2 = m 2 := by
  simp [wittSubspaceDef_866]

def mvpolyPolyDef_10 (D : ℕ) (F : PolynomialRingsNs232 R) : PolynomialRingsNs232 R :=
  ∑ m ∈ F.support, monomial (wittSubspaceDef_866 D m) (F.coeff m)

lemma deg_eq_lem_78 {D : ℕ} {m : Fin 3 →₀ ℕ} (h : m 0 + m 2 ≤ D) : (wittSubspaceDef_866 D m).degree = D := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  obtain ⟨h0, h1, h2⟩ := polynomial_rings_eq_lem_4892 D m
  rw [h0, h1, h2]
  omega

lemma polynomial_rings_le_of_mvpoly_poly_lem_96 {F : PolynomialRingsNs232 R} {m : Fin 3 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 2 ≤ F.totalDegree := by
  have := le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at this
  omega

lemma polynomial_rings_le_of_poly_lem {F : PolynomialRingsNs232 R} {D : ℕ} (hD : F.totalDegree ≤ D) :
    (mvpolyPolyDef_10 D F).IsHomogeneous D := by
  apply IsHomogeneous.sum
  intro m hm
  apply isHomogeneous_monomial
  exact deg_eq_lem_78 ((polynomial_rings_le_of_mvpoly_poly_lem_96 hm).trans hD)

lemma artin_galois_eq_of_mvpoly_poly_lem_270 {X : Fin 3 → R⸨X⸩} (h1 : X 1 = 1) (D : ℕ) (F : PolynomialRingsNs232 R) :
    aeval X (mvpolyPolyDef_10 D F) = aeval X F := by
  conv_rhs => rw [F.as_sum]
  simp only [mvpolyPolyDef_10, map_sum, aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_three]
  refine Finset.sum_congr rfl fun m _ => ?_
  obtain ⟨h0, h_eq_hyp_8490, h2⟩ := polynomial_rings_eq_lem_4892 D m
  rw [h0, h_eq_hyp_8490, h2, h1]
  simp

lemma deg_iff_lem_8 (D : ℕ) (m t : Fin 3 →₀ ℕ) : wittSubspaceDef_866 D m = wittSubspaceDef_866 D t ↔ m 0 = t 0 ∧ m 2 = t 2 := by
  constructor
  · intro h
    exact ⟨by simpa [(polynomial_rings_eq_lem_4892 D m).1, (polynomial_rings_eq_lem_4892 D t).1] using congrArg (· 0) h,
      by simpa [(polynomial_rings_eq_lem_4892 D m).2.2, (polynomial_rings_eq_lem_4892 D t).2.2] using congrArg (· 2) h⟩
  · rintro ⟨h0, h2⟩
    simp only [wittSubspaceDef_866, h0, h2]

lemma deg_lt_lem_24 {F : PolynomialRingsNs232 R} {δ D : ℕ} (hF : degreeOf 2 F < δ) :
    degreeOf 2 (mvpolyPolyDef_10 D F) < δ := by
  have hδ : 0 < δ := lt_of_le_of_lt (Nat.zero_le _) hF
  rw [degreeOf_lt_iff hδ] at hF ⊢
  intro b hb
  obtain ⟨m, hm, hb'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hb)
  rw [Finset.mem_singleton.mp (support_monomial_subset hb'), (polynomial_rings_eq_lem_4892 D m).2.2]
  exact hF m hm

lemma coeff_eq_lem (D : ℕ) (F : PolynomialRingsNs232 R) (t : Fin 3 →₀ ℕ) :
    (mvpolyPolyDef_10 D F).coeff (wittSubspaceDef_866 D t) = suppCoeffSumDef_6 F (t 0) (t 2) := by
  simp only [mvpolyPolyDef_10, coeff_sum, coeff_monomial, deg_iff_lem_8, suppCoeffSumDef_6]
  rw [Finset.sum_filter]

lemma polynomial_rings_eq_zero_of_deg_lem_4 {D' : Type} [CommRing D'] [IsDomain D'] (hK : IsMvpolyPolySumExistsPred2) {δ : ℕ} {G : PolynomialRingsNs232 D'}
    {X : Fin 3 → D'⸨X⸩} (hP : IsCoeffExistsPred28 δ G X) {F : PolynomialRingsNs232 D'} (hF : degreeOf 2 F < δ)
    (h0 : aeval X F = 0) (i k : ℕ) : suppCoeffSumDef_6 F i k = 0 := by
  set D := F.totalDegree + i + k
  have hH := polynomial_rings_le_of_poly_lem (F := F) (D := D) (by omega)
  have hz := ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsNs1244.polynomial_rings_eq_zero_of_mvpoly_poly_lem_2 hK hP hH (deg_lt_lem_24 hF)
    (by rw [artin_galois_eq_of_mvpoly_poly_lem_270 hP.2.2.2.2.1, h0])
  have := coeff_eq_lem D F (Finsupp.single 0 i + Finsupp.single 2 k)
  rw [hz, AddMonoidAlgebra.coeff_zero] at this
  simpa using this.symm




def IsPolynomialRingsExistsPred24 {δ : ℕ} {G : PolynomialRingsNs232 R} {X : Fin 3 → R⸨X⸩} (hP : IsCoeffExistsPred28 δ G X) (M : ℕ) : PolynomialRingsNs232 R :=
  if hM : 1 ≤ M then Classical.choose ((Classical.choose_spec (ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsNs1202.ideal_exists_lem_106 hP hM)).1 :
    ∃ F : PolynomialRingsNs232 R, aeval X F = _) else 1

def IsPolynomialRingsLtPred6 {δ : ℕ} {G : PolynomialRingsNs232 R} {X : Fin 3 → R⸨X⸩} (hP : IsCoeffExistsPred28 δ G X) (M : ℕ) : PolynomialRingsNs232 R :=
  if hδ : 0 < δ then Classical.choose (Classical.choose_spec (ConvexMeasureNs1032.MatrixLinearNs8.MatrixLinearNs1668.nat_deg_exists_of_matrix_det_lem hδ hP.1
    hP.2.2.1 (polynomial_rings_le_of_poly_lem (F := IsPolynomialRingsExistsPred24 hP M) le_rfl))) else 0


lemma polynomial_rings_eq_lem_5742 (hB : PolynomialRingsNs634) {δ : ℕ} {G : PolynomialRingsNs232 R} {X : Fin 3 → R⸨X⸩} (hP : IsCoeffExistsPred28 δ G X)
    {R' : Type} [CommRing R'] (φ : R →+* R') :
    IsCoeffExistsPred28 δ (map φ G) (fun i => (X i).map φ) := by
  obtain ⟨hG, hS, h1, h_step_hyp_61424, hX1, ρ, hρ⟩ := hP
  refine ⟨hG.map φ, ?_, ?_, ?_, ?_, ρ.map φ, ?_⟩
  · intro L _ ψ x hx hd
    apply hS L (ψ.comp φ) x
    · simpa [eval₂_map] using hx
    · intro i
      simpa [eval₂_map, pderiv_map] using hd i
  · simp [coeff_map, h1]
  · show (X 0).map φ = _
    rw [h_step_hyp_61424]
    exact (HahnSeries.map_single (f := (φ : R →+* R').toMonoidWithZeroHom.toZeroHom)).trans (by simp)
  · show (X 1).map φ = _
    rw [hX1]
    exact HahnSeries.map_one (φ : R →+* R').toMonoidWithZeroHom
  · have := (hB δ R G hG).2 _ _ _ hρ |>.2.1 R' φ
    convert this using 2
    funext i
    fin_cases i <;> simp


section Domain

variable {D : Type} [CommRing D] [IsDomain D]

def IsDegExistsPred6 (δ : ℕ) (X : Fin 3 → D⸨X⸩) (E : ℕ → PolynomialRingsNs232 D) : Prop := ∀ n, degreeOf 2 (E n) < δ ∧
  (∃ u ∈ (aeval X : PolynomialRingsNs232 D →ₐ[D] D⸨X⸩).range, 1 - aeval X (E n) = X 2 ^ (n + 1) * u) ∧
  (∃ w ∈ (aeval X : PolynomialRingsNs232 D →ₐ[D] D⸨X⸩).range, X 2 ^ (n + 1) * aeval X (E n) = X 0 ^ (n + 1) * w) ∧
  (∃ t ∈ (aeval X : PolynomialRingsNs232 D →ₐ[D] D⸨X⸩).range, aeval X (E n) * X 2 = X 0 * t)

def IsPolynomialRingsLePred156 {S : Type} [CommRing S] (δ : ℕ) (E : ℕ → PolynomialRingsNs232 S) (n : ℕ) : Fin (genus δ) → S :=
  fun ι => if (absDef_100 δ ι).1.2 ≤ n + 1 then suppCoeffSumDef_6 (E n) (n + 1 - (absDef_100 δ ι).1.2) (absDef_100 δ ι).1.1 else 0

end Domain

def polynomialRingsDef_936 {R' : Type} [CommRing R'] (φ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun x := x.map φ
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul (φ : R →ₙ+* R')
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

lemma polynomial_rings_eq_lem_7432 {R' : Type} [CommRing R'] (φ : R →+* R') (x : R⸨X⸩) : polynomialRingsDef_936 φ x = x.map φ := rfl

lemma polynomial_rings_eq_lem_1994 {R' : Type} [CommRing R'] (φ : R →+* R') (X : Fin 3 → R⸨X⸩) (F : PolynomialRingsNs232 R) :
    aeval (fun i => (X i).map φ) (map φ F) = polynomialRingsDef_936 φ (aeval X F) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp only [map_C, aeval_C]
    ext n
    rw [polynomial_rings_eq_lem_7432]
    simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [HahnSeries.map_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul (map φ), map_X, map_mul, hp, aeval_X, map_mul (aeval X), aeval_X, map_mul]
    rfl

lemma polynomial_rings_mem_lem_192 {R' : Type} [CommRing R'] (φ : R →+* R') {X : Fin 3 → R⸨X⸩} {u : R⸨X⸩}
    (hu : u ∈ (aeval X : PolynomialRingsNs232 R →ₐ[R] R⸨X⸩).range) :
    polynomialRingsDef_936 φ u ∈ (aeval (fun i => (X i).map φ) : PolynomialRingsNs232 R' →ₐ[R'] R'⸨X⸩).range := by
  obtain ⟨U, rfl⟩ := hu
  exact ⟨map φ U, polynomial_rings_eq_lem_1994 φ X U⟩

lemma deg_le_lem_62 {R' : Type} [CommRing R'] (φ : R →+* R') (F : PolynomialRingsNs232 R) :
    degreeOf 2 (map φ F) ≤ degreeOf 2 F := by
  rw [degreeOf_def, degreeOf_def]
  exact Multiset.count_le_of_le _ (by
    simp only [degrees_def]
    exact Finset.sup_mono (support_map_subset φ F))

lemma polynomial_rings_exists_lem_586 {δ : ℕ} {G : PolynomialRingsNs232 R} {X : Fin 3 → R⸨X⸩} (hP : IsCoeffExistsPred28 δ G X) {M : ℕ} (hM : 1 ≤ M) :
    (∃ u ∈ (aeval X : PolynomialRingsNs232 R →ₐ[R] R⸨X⸩).range, 1 - aeval X (IsPolynomialRingsExistsPred24 hP M) = X 2 ^ M * u) ∧
    (∃ w ∈ (aeval X : PolynomialRingsNs232 R →ₐ[R] R⸨X⸩).range, X 2 ^ M * aeval X (IsPolynomialRingsExistsPred24 hP M) = X 0 ^ M * w) ∧
    (∃ t ∈ (aeval X : PolynomialRingsNs232 R →ₐ[R] R⸨X⸩).range, aeval X (IsPolynomialRingsExistsPred24 hP M) * X 2 = X 0 * t) := by
  have hspec := Classical.choose_spec (ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsNs1202.ideal_exists_lem_106 hP hM)
  have zmodDef_48 : aeval X (IsPolynomialRingsExistsPred24 hP M) = Classical.choose
      (ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsNs1202.ideal_exists_lem_106 hP hM) := by
    unfold IsPolynomialRingsExistsPred24
    rw [dif_pos hM]
    exact Classical.choose_spec (hspec.1 : ∃ F : PolynomialRingsNs232 R, aeval X F = _)
  rw [zmodDef_48]
  exact hspec.2

lemma deg_tot_deg_exists_lem {δ : ℕ} {G : PolynomialRingsNs232 R} {X : Fin 3 → R⸨X⸩} (hP : IsCoeffExistsPred28 δ G X) (hδ : 0 < δ) (M : ℕ) :
    degreeOf 2 (IsPolynomialRingsLtPred6 hP M) < δ ∧ ∃ Q, mvpolyPolyDef_10 (IsPolynomialRingsExistsPred24 hP M).totalDegree (IsPolynomialRingsExistsPred24 hP M) =
      G * Q + IsPolynomialRingsLtPred6 hP M := by
  unfold IsPolynomialRingsLtPred6
  rw [dif_pos hδ]
  have hspec := Classical.choose_spec (Classical.choose_spec (ConvexMeasureNs1032.MatrixLinearNs8.MatrixLinearNs1668.nat_deg_exists_of_matrix_det_lem hδ hP.1
    hP.2.2.1 (polynomial_rings_le_of_poly_lem (F := IsPolynomialRingsExistsPred24 hP M) le_rfl)))
  exact ⟨hspec.2.1, _, hspec.2.2⟩

lemma deg_lt_lem_46 {δ : ℕ} {G : PolynomialRingsNs232 R} {X : Fin 3 → R⸨X⸩} (hP : IsCoeffExistsPred28 δ G X) (hδ : 0 < δ)
    (M : ℕ) : degreeOf 2 (IsPolynomialRingsLtPred6 hP M) < δ := (deg_tot_deg_exists_lem hP hδ M).1

lemma polynomial_rings_eq_lem_6536 {δ : ℕ} {G : PolynomialRingsNs232 R} {X : Fin 3 → R⸨X⸩} (hP : IsCoeffExistsPred28 δ G X) (hδ : 0 < δ) (M : ℕ) :
    aeval X (IsPolynomialRingsLtPred6 hP M) = aeval X (IsPolynomialRingsExistsPred24 hP M) := by
  obtain ⟨Q, hQ⟩ := (deg_tot_deg_exists_lem hP hδ M).2
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  have := congrArg (aeval X) hQ
  rw [artin_galois_eq_of_mvpoly_poly_lem_270 hP.2.2.2.2.1, map_add, map_mul, hρ.1, zero_mul, zero_add] at this
  exact this.symm

lemma polynomial_rings_eq_lem_2790 (hB : PolynomialRingsNs634) {δ : ℕ} {G : PolynomialRingsNs232 R} {X : Fin 3 → R⸨X⸩} (hP : IsCoeffExistsPred28 δ G X)
    {R' : Type} [CommRing R'] [IsDomain R'] (φ : R →+* R') :
    IsDegExistsPred6 δ (fun i => (X i).map φ) (fun n => map φ (IsPolynomialRingsLtPred6 hP (n + 1))) := by
  have hδ : 0 < δ := by
    by_contra prop_fld_1244
    obtain rfl : δ = 0 := by omega
    have h_step_hyp_48100 : (1 : R) = 0 := by
      have hc : G.coeff 0 = 1 := by simpa using hP.2.2.1
      rcases eq_or_ne G 0 with h_ne_zero_hyp_1506 | h_ne_zero_hyp_1506
      · simp [h_ne_zero_hyp_1506] at hc
        exact hc.symm
      · have ht := hP.1.totalDegree h_ne_zero_hyp_1506
        have val_fld_656 : G = C 1 := by
          rw [totalDegree_eq_zero_iff_eq_C] at ht
          rw [ht, hc]
        obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
        have h0 := hρ.1
        rw [val_fld_656, aeval_C, map_one] at h0
        simpa using congrArg (fun x : R⸨X⸩ => x.coeff 0) h0
    have := φ.map_one
    rw [h_step_hyp_48100, map_zero] at this
    exact zero_ne_one this
  intro n
  have hM : 1 ≤ n + 1 := by omega
  obtain ⟨hu, hw, ht⟩ := polynomial_rings_exists_lem_586 hP hM
  have zmodDef_48 : aeval (fun i => (X i).map φ) (map φ (IsPolynomialRingsLtPred6 hP (n + 1))) =
      polynomialRingsDef_936 φ (aeval X (IsPolynomialRingsExistsPred24 hP (n + 1))) := by
    rw [polynomial_rings_eq_lem_1994, polynomial_rings_eq_lem_6536 hP hδ]
  have hX : ∀ i, (X i).map φ = polynomialRingsDef_936 φ (X i) := fun i => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (deg_le_lem_62 φ _) (deg_lt_lem_46 hP hδ _)
  · obtain ⟨u, hu, he⟩ := hu
    refine ⟨polynomialRingsDef_936 φ u, polynomial_rings_mem_lem_192 φ hu, ?_⟩
    beta_reduce
    rw [zmodDef_48, hX, ← map_one (polynomialRingsDef_936 φ), ← map_sub, he, map_mul, map_pow]
  · obtain ⟨w, hw, he⟩ := hw
    refine ⟨polynomialRingsDef_936 φ w, polynomial_rings_mem_lem_192 φ hw, ?_⟩
    beta_reduce
    rw [zmodDef_48, hX, hX, ← map_pow, ← map_mul, he, map_mul, map_pow]
  · obtain ⟨t, ht, he⟩ := ht
    refine ⟨polynomialRingsDef_936 φ t, polynomial_rings_mem_lem_192 φ ht, ?_⟩
    beta_reduce
    rw [zmodDef_48, hX, hX, ← map_mul, he, map_mul]

lemma polynomial_rings_eq_lem_4866 {δ : ℕ} {G : PolynomialRingsNs232 R} {X : Fin 3 → R⸨X⸩} (hP : IsCoeffExistsPred28 δ G X)
    {R' : Type} [CommRing R'] (φ : R →+* R') (n : ℕ) :
    IsPolynomialRingsLePred156 δ (fun n => map φ (IsPolynomialRingsLtPred6 hP (n + 1))) n = φ ∘ IsPolynomialRingsLePred156 δ (fun n => IsPolynomialRingsLtPred6 hP (n + 1)) n := by
  funext ι
  simp only [IsPolynomialRingsLePred156, Function.comp_apply]
  split_ifs
  · exact polynomial_rings_eq_lem_1692 φ _ _ _
  · exact (map_zero φ).symm

end Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsDomainNs2
