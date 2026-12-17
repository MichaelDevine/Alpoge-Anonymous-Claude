import Proofs.General.AuxLemmas912
import Proofs.Finset.FinsetCardEq2
import Proofs.MvPolynomial.MvpolyLaurentFinsuppEqZero
import Proofs.MvPolynomial.MvpolyPolyAlgHom33
import Proofs.Derivation.DerivationMvpolyPolyEq21

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs41.MvpolyPowerSeriesNs

open aux_sym_5167.aux_sym_7962.AuxNs1513

variable {R : Type} [CommRing R]

def coeffSumDef_6 (F : AuxNs781 R) (i k : ℕ) : R :=
  ∑ m ∈ F.support.filter (fun m => m 0 = i ∧ m 2 = k), F.coeff m

lemma eq_of_ring_hom_lem_123 {R' : Type} [CommRing R'] (φ : R →+* R') (F : AuxNs781 R) (i k : ℕ) :
    coeffSumDef_6 (map φ F) i k = φ (coeffSumDef_6 F i k) := by
  unfold coeffSumDef_6
  rw [map_sum]
  have hsub : (map φ F).support.filter (fun m => m 0 = i ∧ m 2 = k) ⊆
      F.support.filter (fun m => m 0 = i ∧ m 2 = k) :=
    Finset.filter_subset_filter _ (support_map_subset φ F)
  rw [Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun m _ => coeff_map φ F m
  · intro m aux_sym_1617 hm
    by_contra h
    exact hm (Finset.mem_filter.mpr ⟨mem_support_iff.mpr h, (Finset.mem_filter.mp aux_sym_1617).2⟩)

def aux_sym_1882 (δ : ℕ) : Fin (aux_sym_2928 δ) ≃ ((Finset.range δ).sigma fun k => Finset.Ioo 0 k) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, AuxNs3344.AuxNs41.FinsetCardNs8.finset_card_eq_lem_33])).symm



def auxDef_11622 (D : ℕ) (m : Fin 3 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (m 0) + Finsupp.single 1 (D - m 0 - m 2) + Finsupp.single 2 (m 2)

lemma aux_eq_lem_10959 (D : ℕ) (m : Fin 3 →₀ ℕ) :
    auxDef_11622 D m 0 = m 0 ∧ auxDef_11622 D m 1 = D - m 0 - m 2 ∧ auxDef_11622 D m 2 = m 2 := by
  simp [auxDef_11622]

def aux_sym_45 (D : ℕ) (F : AuxNs781 R) : AuxNs781 R :=
  ∑ m ∈ F.support, monomial (auxDef_11622 D m) (F.coeff m)

lemma aux_eq_lem_11450 {D : ℕ} {m : Fin 3 →₀ ℕ} (h : m 0 + m 2 ≤ D) : (auxDef_11622 D m).degree = D := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  obtain ⟨h0, h1, h2⟩ := aux_eq_lem_10959 D m
  rw [h0, h1, h2]
  omega

lemma aux_le_lem_5949 {F : AuxNs781 R} {m : Fin 3 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 2 ≤ F.totalDegree := by
  have := le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at this
  omega

lemma aux_sym_301 {F : AuxNs781 R} {D : ℕ} (hD : F.totalDegree ≤ D) :
    (aux_sym_45 D F).IsHomogeneous D := by
  apply IsHomogeneous.sum
  intro m hm
  apply isHomogeneous_monomial
  exact aux_eq_lem_11450 ((aux_le_lem_5949 hm).trans hD)

lemma aeval_eq_lem_106 {X : Fin 3 → R⸨X⸩} (h1 : X 1 = 1) (D : ℕ) (F : AuxNs781 R) :
    aeval X (aux_sym_45 D F) = aeval X F := by
  conv_rhs => rw [F.as_sum]
  simp only [aux_sym_45, map_sum, aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_three]
  refine Finset.sum_congr rfl fun m _ => ?_
  obtain ⟨h0, h_step_48525, h2⟩ := aux_eq_lem_10959 D m
  rw [h0, h_step_48525, h2, h1]
  simp

lemma aux_iff_lem_734 (D : ℕ) (m t : Fin 3 →₀ ℕ) : auxDef_11622 D m = auxDef_11622 D t ↔ m 0 = t 0 ∧ m 2 = t 2 := by
  constructor
  · intro h
    exact ⟨by simpa [(aux_eq_lem_10959 D m).1, (aux_eq_lem_10959 D t).1] using congrArg (· 0) h,
      by simpa [(aux_eq_lem_10959 D m).2.2, (aux_eq_lem_10959 D t).2.2] using congrArg (· 2) h⟩
  · rintro ⟨h0, h2⟩
    simp only [auxDef_11622, h0, h2]

lemma aux_lt_lem_613 {F : AuxNs781 R} {δ D : ℕ} (hF : degreeOf 2 F < δ) :
    degreeOf 2 (aux_sym_45 D F) < δ := by
  have hδ : 0 < δ := lt_of_le_of_lt (Nat.zero_le _) hF
  rw [degreeOf_lt_iff hδ] at hF ⊢
  intro b hb
  obtain ⟨m, hm, hb'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hb)
  rw [Finset.mem_singleton.mp (support_monomial_subset hb'), (aux_eq_lem_10959 D m).2.2]
  exact hF m hm

lemma coeff_eq_lem (D : ℕ) (F : AuxNs781 R) (t : Fin 3 →₀ ℕ) :
    (aux_sym_45 D F).coeff (auxDef_11622 D t) = coeffSumDef_6 F (t 0) (t 2) := by
  simp only [aux_sym_45, coeff_sum, coeff_monomial, aux_iff_lem_734, coeffSumDef_6]
  rw [Finset.sum_filter]

lemma eq_zero_of_laurent_aeval_lem {D' : Type} [CommRing D'] [IsDomain D'] (hK : auxDef_277) {δ : ℕ} {G : AuxNs781 D'}
    {X : Fin 3 → D'⸨X⸩} (hP : laurentCoeffFinsuppDef δ G X) {F : AuxNs781 D'} (hF : degreeOf 2 F < δ)
    (h0 : aeval X F = 0) (i k : ℕ) : coeffSumDef_6 F i k = 0 := by
  set D := F.totalDegree + i + k
  have hH := aux_sym_301 (F := F) (D := D) (by omega)
  have hz := AuxNs3344.AuxNs41.MvpolyLaurentNs7.eq_zero_of_aeval_lem hK hP hH (aux_lt_lem_613 hF)
    (by rw [aeval_eq_lem_106 hP.2.2.2.2.1, h0])
  have := coeff_eq_lem D F (Finsupp.single 0 i + Finsupp.single 2 k)
  rw [hz, AddMonoidAlgebra.coeff_zero] at this
  simpa using this.symm




def laurentAevalDef {δ : ℕ} {G : AuxNs781 R} {X : Fin 3 → R⸨X⸩} (hP : laurentCoeffFinsuppDef δ G X) (M : ℕ) : AuxNs781 R :=
  if hM : 1 ≤ M then Classical.choose ((Classical.choose_spec (AuxNs3344.AuxNs41.DerivationMvpolyNs20.aux_lem_31491 hP hM)).1 :
    ∃ F : AuxNs781 R, aeval X F = _) else 1

def laurentDef_3 {δ : ℕ} {G : AuxNs781 R} {X : Fin 3 → R⸨X⸩} (hP : laurentCoeffFinsuppDef δ G X) (M : ℕ) : AuxNs781 R :=
  if hδ : 0 < δ then Classical.choose (Classical.choose_spec (AuxNs3344.AuxNs41.MvpolyPolyNs55.aux_lem_21029 hδ hP.1
    hP.2.2.1 (aux_sym_301 (F := laurentAevalDef hP M) le_rfl))) else 0


lemma of_laurent_ring_hom_lem_6 (hB : AuxNs1996) {δ : ℕ} {G : AuxNs781 R} {X : Fin 3 → R⸨X⸩} (hP : laurentCoeffFinsuppDef δ G X)
    {R' : Type} [CommRing R'] (φ : R →+* R') :
    laurentCoeffFinsuppDef δ (map φ G) (fun i => (X i).map φ) := by
  obtain ⟨hG, hS, h1, h_step_54353, hX1, ρ, hρ⟩ := hP
  refine ⟨hG.map φ, ?_, ?_, ?_, ?_, ρ.map φ, ?_⟩
  · intro L _ ψ x hx hd
    apply hS L (ψ.comp φ) x
    · simpa [eval₂_map] using hx
    · intro i
      simpa [eval₂_map, pderiv_map] using hd i
  · simp [coeff_map, h1]
  · show (X 0).map φ = _
    rw [h_step_54353]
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

def laurentAlgHomAevalDef (δ : ℕ) (X : Fin 3 → D⸨X⸩) (E : ℕ → AuxNs781 D) : Prop := ∀ n, degreeOf 2 (E n) < δ ∧
  (∃ u ∈ (aeval X : AuxNs781 D →ₐ[D] D⸨X⸩).range, 1 - aeval X (E n) = X 2 ^ (n + 1) * u) ∧
  (∃ w ∈ (aeval X : AuxNs781 D →ₐ[D] D⸨X⸩).range, X 2 ^ (n + 1) * aeval X (E n) = X 0 ^ (n + 1) * w) ∧
  (∃ t ∈ (aeval X : AuxNs781 D →ₐ[D] D⸨X⸩).range, aeval X (E n) * X 2 = X 0 * t)

def auxDef_10865 {S : Type} [CommRing S] (δ : ℕ) (E : ℕ → AuxNs781 S) (n : ℕ) : Fin (aux_sym_2928 δ) → S :=
  fun ι => if (aux_sym_1882 δ ι).1.2 ≤ n + 1 then coeffSumDef_6 (E n) (n + 1 - (aux_sym_1882 δ ι).1.2) (aux_sym_1882 δ ι).1.1 else 0

end Domain

def ring_hom_aux_2 {R' : Type} [CommRing R'] (φ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun x := x.map φ
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul (φ : R →ₙ+* R')
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

lemma eq_of_laurent_ring_hom_lem_25 {R' : Type} [CommRing R'] (φ : R →+* R') (x : R⸨X⸩) : ring_hom_aux_2 φ x = x.map φ := rfl

lemma aeval_eq_of_laurent_ring_hom_lem {R' : Type} [CommRing R'] (φ : R →+* R') (X : Fin 3 → R⸨X⸩) (F : AuxNs781 R) :
    aeval (fun i => (X i).map φ) (map φ F) = ring_hom_aux_2 φ (aeval X F) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp only [map_C, aeval_C]
    ext n
    rw [eq_of_laurent_ring_hom_lem_25]
    simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [HahnSeries.map_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul (map φ), map_X, map_mul, hp, aeval_X, map_mul (aeval X), aeval_X, map_mul]
    rfl

lemma laurent_alg_hom_mem_of_ring_hom_lem {R' : Type} [CommRing R'] (φ : R →+* R') {X : Fin 3 → R⸨X⸩} {u : R⸨X⸩}
    (hu : u ∈ (aeval X : AuxNs781 R →ₐ[R] R⸨X⸩).range) :
    ring_hom_aux_2 φ u ∈ (aeval (fun i => (X i).map φ) : AuxNs781 R' →ₐ[R'] R'⸨X⸩).range := by
  obtain ⟨U, rfl⟩ := hu
  exact ⟨map φ U, aeval_eq_of_laurent_ring_hom_lem φ X U⟩

lemma le_of_ring_hom_lem_9 {R' : Type} [CommRing R'] (φ : R →+* R') (F : AuxNs781 R) :
    degreeOf 2 (map φ F) ≤ degreeOf 2 F := by
  rw [degreeOf_def, degreeOf_def]
  exact Multiset.count_le_of_le _ (by
    simp only [degrees_def]
    exact Finset.sup_mono (support_map_subset φ F))

lemma laurent_alg_hom_eq_lem_23 {δ : ℕ} {G : AuxNs781 R} {X : Fin 3 → R⸨X⸩} (hP : laurentCoeffFinsuppDef δ G X) {M : ℕ} (hM : 1 ≤ M) :
    (∃ u ∈ (aeval X : AuxNs781 R →ₐ[R] R⸨X⸩).range, 1 - aeval X (laurentAevalDef hP M) = X 2 ^ M * u) ∧
    (∃ w ∈ (aeval X : AuxNs781 R →ₐ[R] R⸨X⸩).range, X 2 ^ M * aeval X (laurentAevalDef hP M) = X 0 ^ M * w) ∧
    (∃ t ∈ (aeval X : AuxNs781 R →ₐ[R] R⸨X⸩).range, aeval X (laurentAevalDef hP M) * X 2 = X 0 * t) := by
  have hspec := Classical.choose_spec (AuxNs3344.AuxNs41.DerivationMvpolyNs20.aux_lem_31491 hP hM)
  have aux_sym_1515 : aeval X (laurentAevalDef hP M) = Classical.choose
      (AuxNs3344.AuxNs41.DerivationMvpolyNs20.aux_lem_31491 hP hM) := by
    unfold laurentAevalDef
    rw [dif_pos hM]
    exact Classical.choose_spec (hspec.1 : ∃ F : AuxNs781 R, aeval X F = _)
  rw [aux_sym_1515]
  exact hspec.2

lemma mvpoly_lt_of_laurent_lem {δ : ℕ} {G : AuxNs781 R} {X : Fin 3 → R⸨X⸩} (hP : laurentCoeffFinsuppDef δ G X) (hδ : 0 < δ) (M : ℕ) :
    degreeOf 2 (laurentDef_3 hP M) < δ ∧ ∃ Q, aux_sym_45 (laurentAevalDef hP M).totalDegree (laurentAevalDef hP M) =
      G * Q + laurentDef_3 hP M := by
  unfold laurentDef_3
  rw [dif_pos hδ]
  have hspec := Classical.choose_spec (Classical.choose_spec (AuxNs3344.AuxNs41.MvpolyPolyNs55.aux_lem_21029 hδ hP.1
    hP.2.2.1 (aux_sym_301 (F := laurentAevalDef hP M) le_rfl)))
  exact ⟨hspec.2.1, _, hspec.2.2⟩

lemma lt_of_laurent_lem_3 {δ : ℕ} {G : AuxNs781 R} {X : Fin 3 → R⸨X⸩} (hP : laurentCoeffFinsuppDef δ G X) (hδ : 0 < δ)
    (M : ℕ) : degreeOf 2 (laurentDef_3 hP M) < δ := (mvpoly_lt_of_laurent_lem hP hδ M).1

lemma aeval_eq_of_laurent_lem_3 {δ : ℕ} {G : AuxNs781 R} {X : Fin 3 → R⸨X⸩} (hP : laurentCoeffFinsuppDef δ G X) (hδ : 0 < δ) (M : ℕ) :
    aeval X (laurentDef_3 hP M) = aeval X (laurentAevalDef hP M) := by
  obtain ⟨Q, hQ⟩ := (mvpoly_lt_of_laurent_lem hP hδ M).2
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  have := congrArg (aeval X) hQ
  rw [aeval_eq_lem_106 hP.2.2.2.2.1, map_add, map_mul, hρ.1, zero_mul, zero_add] at this
  exact this.symm

lemma of_laurent_ring_hom_lem_2 (hB : AuxNs1996) {δ : ℕ} {G : AuxNs781 R} {X : Fin 3 → R⸨X⸩} (hP : laurentCoeffFinsuppDef δ G X)
    {R' : Type} [CommRing R'] [IsDomain R'] (φ : R →+* R') :
    laurentAlgHomAevalDef δ (fun i => (X i).map φ) (fun n => map φ (laurentDef_3 hP (n + 1))) := by
  have hδ : 0 < δ := by
    by_contra aux_sym_6035
    obtain rfl : δ = 0 := by omega
    have h_step_42554 : (1 : R) = 0 := by
      have hc : G.coeff 0 = 1 := by simpa using hP.2.2.1
      rcases eq_or_ne G 0 with h_step_41509 | h_step_41509
      · simp [h_step_41509] at hc
        exact hc.symm
      · have ht := hP.1.totalDegree h_step_41509
        have aux_sym_1388 : G = C 1 := by
          rw [totalDegree_eq_zero_iff_eq_C] at ht
          rw [ht, hc]
        obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
        have h0 := hρ.1
        rw [aux_sym_1388, aeval_C, map_one] at h0
        simpa using congrArg (fun x : R⸨X⸩ => x.coeff 0) h0
    have := φ.map_one
    rw [h_step_42554, map_zero] at this
    exact zero_ne_one this
  intro n
  have hM : 1 ≤ n + 1 := by omega
  obtain ⟨hu, hw, ht⟩ := laurent_alg_hom_eq_lem_23 hP hM
  have aux_sym_1515 : aeval (fun i => (X i).map φ) (map φ (laurentDef_3 hP (n + 1))) =
      ring_hom_aux_2 φ (aeval X (laurentAevalDef hP (n + 1))) := by
    rw [aeval_eq_of_laurent_ring_hom_lem, aeval_eq_of_laurent_lem_3 hP hδ]
  have hX : ∀ i, (X i).map φ = ring_hom_aux_2 φ (X i) := fun i => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (le_of_ring_hom_lem_9 φ _) (lt_of_laurent_lem_3 hP hδ _)
  · obtain ⟨u, hu, he⟩ := hu
    refine ⟨ring_hom_aux_2 φ u, laurent_alg_hom_mem_of_ring_hom_lem φ hu, ?_⟩
    beta_reduce
    rw [aux_sym_1515, hX, ← map_one (ring_hom_aux_2 φ), ← map_sub, he, map_mul, map_pow]
  · obtain ⟨w, hw, he⟩ := hw
    refine ⟨ring_hom_aux_2 φ w, laurent_alg_hom_mem_of_ring_hom_lem φ hw, ?_⟩
    beta_reduce
    rw [aux_sym_1515, hX, hX, ← map_pow, ← map_mul, he, map_mul, map_pow]
  · obtain ⟨t, ht, he⟩ := ht
    refine ⟨ring_hom_aux_2 φ t, laurent_alg_hom_mem_of_ring_hom_lem φ ht, ?_⟩
    beta_reduce
    rw [aux_sym_1515, hX, hX, ← map_mul, he, map_mul]

lemma eq_of_laurent_ring_hom_lem_18 {δ : ℕ} {G : AuxNs781 R} {X : Fin 3 → R⸨X⸩} (hP : laurentCoeffFinsuppDef δ G X)
    {R' : Type} [CommRing R'] (φ : R →+* R') (n : ℕ) :
    auxDef_10865 δ (fun n => map φ (laurentDef_3 hP (n + 1))) n = φ ∘ auxDef_10865 δ (fun n => laurentDef_3 hP (n + 1)) n := by
  funext ι
  simp only [auxDef_10865, Function.comp_apply]
  split_ifs
  · exact eq_of_ring_hom_lem_123 φ _ _ _
  · exact (map_zero φ).symm

end aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs41.MvpolyPowerSeriesNs
