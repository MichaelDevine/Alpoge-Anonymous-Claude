module

public import Proofs.PolynomialRings.PolynomialRingsBezoutNs2MvpolyPoly1122
public import Proofs.PolynomialRings.ArtinGaloisNs1256BoundedMvpolyPolyLe
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.RationalRoot

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsBezoutNs2.PolynomialRingsBezoutNs

open Arithmetic2.V.EffectiveForm ArtinGaloisNs1256.MatrixLinearNs158

section Bezout
open Polynomial

variable {R : Type} [CommRing R]

theorem coeff_sum_eq_zero_of_nat_deg_lem_2 (f g : R[X]) {m n : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (hm : 0 < m) :
    ∃ p q : R[X], f * p + g * q = C (f.resultant g m n) ∧ q.natDegree < m ∧
      ∀ k, ∃ c : Fin (m + n) → R, (∀ i, c i = 0 ∨ c i = 1) ∧
        q.coeff k = ∑ i, (sylvester f g m n).adjugate i ⟨0, by omega⟩ * c i := by
  classical
  let one : R[X]_(m + n) := degreeLT.basis R (m + n) ⟨0, by omega⟩
  have matrix_linear_le_lem_796 : (one : R[X]) = 1 := by simp [one]
  let V := adjSylvester (m := m) (n := n) f g one
  have hV : V = ∑ i, (sylvester f g m n).adjugate i ⟨0, by omega⟩ • degreeLT.basisProd R m n i := by
    simp only [V, adjSylvester, one, Matrix.toLin_self]
    rfl
  have coreArithmeticDef_2274 : f * (V.2 : R[X]) + g * (V.1 : R[X]) = C (f.resultant g m n) := by
    have h := congr(($(sylveserMap_comp_adjSylvester f g hf hg) one).1)
    simpa [V, matrix_linear_le_lem_796, Algebra.smul_def] using h
  refine ⟨V.2, V.1, coreArithmeticDef_2274, ?_, fun k => ⟨fun i => ((degreeLT.basisProd R m n i).1 : R[X]).coeff k, fun i => ?_, ?_⟩⟩
  · have h1 := V.1.2
    rw [mem_degreeLT] at h1
    by_cases h0 : (V.1 : R[X]) = 0
    · rw [h0, natDegree_zero]; exact hm
    · exact (natDegree_lt_iff_degree_lt h0).2 h1
  · induction i using Fin.addCases with
    | left j =>
      simp only [degreeLT.basisProd_castAdd, degreeLT.basis_val, coeff_X_pow]
      split_ifs <;> simp
    | right j => simp [degreeLT.basisProd_natAdd]
  · rw [hV]
    simp only [Prod.fst_sum, Prod.smul_fst, Submodule.coe_sum, Submodule.coe_smul, finset_sum_coeff, coeff_smul,
      smul_eq_mul]

end Bezout

open MvPolynomial

section ConvexMeasureNs2232
variable {σ : Type}

theorem card_sum_mem_of_mvpoly_poly_lem_10 {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + s.card) (∑ i ∈ s, f i) :=
  ((combinatorics_graph_eq_lem_6106 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

theorem witt_subspace_prop_of_mvpoly_poly_lem_18 {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)} (hq : PolynomialRingsNs1488 g q) :
    PolynomialRingsNs1488 g' q :=
  ⟨hq.1.trans h, fun k => mvpoly_poly_le_lem_296 h (hq.2 k)⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_614 {g g' : ℕ} {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : PolynomialRingsNs1488 g P)
    (hQ : PolynomialRingsNs1488 g' Q) : PolynomialRingsNs1488 (2 * (g + g') + 1) (P * Q) := by
  classical
  have IsPolyCoeffNatDegLePred6 : (P * Q).natDegree ≤ g + g' := Polynomial.natDegree_mul_le.trans (add_le_add hP.1 hQ.1)
  refine ⟨IsPolyCoeffNatDegLePred6.trans (by omega), fun k => ?_⟩
  by_cases hk : k ≤ g + g'
  · rw [Polynomial.coeff_mul]
    refine mvpoly_poly_le_lem_296 ?_ (card_sum_mem_of_mvpoly_poly_lem_10 _ _ fun x _ => polynomial_rings_prop_of_mvpoly_poly_lem_300 (hP.2 x.1) (hQ.2 x.2))
    rw [Finset.Nat.card_antidiagonal]
    omega
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact mvpoly_poly_le_lem_90 _

theorem polynomial_rings_prop_of_mvpoly_poly_lem_572 {g : ℕ} {φ : MvPolynomial σ ℤ} (h : Bounded2 g φ) (j : ℕ) :
    Bounded2 g (homogeneousComponent j φ) := by
  classical
  have hs : (homogeneousComponent j φ).support ⊆ φ.support := by
    rw [support_homogeneousComponent]; exact Finset.filter_subset _ _
  refine ⟨le_trans ?_ h.1, le_trans ?_ h.2⟩
  · unfold totalDegree; exact Finset.sup_mono hs
  · calc ∑ a ∈ (homogeneousComponent j φ).support, ((homogeneousComponent j φ).coeff a).natAbs
        ≤ ∑ a ∈ (homogeneousComponent j φ).support, (φ.coeff a).natAbs :=
          Finset.sum_le_sum fun a _ => by rw [coeff_homogeneousComponent]; split_ifs <;> simp
      _ ≤ _ := Finset.sum_le_sum_of_subset hs

theorem card_prop_of_mvpoly_poly_lem_14 {τ : Type} [Fintype τ] [DecidableEq τ] {b : ℕ} (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, Bounded2 b (M i j)) (i j : τ) :
    Bounded2 (Fintype.card τ * (b + Fintype.card τ)) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine det_card_prop_of_mvpoly_poly_lem_8 _ fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using mvpoly_poly_tot_deg_le_lem_60 (σ := σ) (g := b) 1 (by simpa using Nat.one_le_two_pow)
    · exact mvpoly_poly_le_lem_90 _
  · exact h _ _

end ConvexMeasureNs2232

section Expansion
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]

theorem matrix_linear_eq_of_mvpoly_poly_lem_186 {A : Type} [CommRing A] {P : MvPolynomial σ ℤ} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (z : σ → A) : aeval (fun j => a * z j) P = a ^ d * aeval z P := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at hw
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hw]
  ring

theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {P : MvPolynomial σ ℤ} {d : ℕ} (hP : P.IsHomogeneous d) (T : L)
    (κ : σ → K) : aeval (fun j => T * algebraMap K L (κ j)) P = T ^ d * algebraMap K L (aeval κ P) := by
  rw [matrix_linear_eq_of_mvpoly_poly_lem_186 hP, show (fun j => algebraMap K L (κ j)) = algebraMap K L ∘ κ from rfl,
    aeval_algebraMap_apply]

def sum_exists_lem_8 (κ : σ → K) (N : MvPolynomial σ ℤ) : Polynomial K :=
  ∑ m ∈ Finset.range (N.totalDegree + 1), Polynomial.C (aeval κ (homogeneousComponent m N)) * Polynomial.X ^ m

theorem coeff_eq_of_mvpoly_poly_lem_2 (κ : σ → K) (N : MvPolynomial σ ℤ) (k : ℕ) :
    (sum_exists_lem_8 κ N).coeff k = aeval κ (homogeneousComponent k N) := by
  classical
  simp only [sum_exists_lem_8, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]

theorem poly_eq_of_mvpoly_lem (T : L) (κ : σ → K) (N : MvPolynomial σ ℤ) :
    Polynomial.aeval T (sum_exists_lem_8 κ N) = aeval (fun j => T * algebraMap K L (κ j)) N := by
  conv_rhs => rw [← sum_homogeneousComponent N]
  simp only [sum_exists_lem_8, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_662 (homogeneousComponent_isHomogeneous m N)]
  ring

def mvpolyPolyCoeffDef_18 (κ : σ → K) (c : K) (wt : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) : Polynomial K :=
  ∑ i ∈ Finset.range (Q.natDegree + 1), sum_exists_lem_8 κ (Q.coeff i) * Polynomial.C (c ^ i) * Polynomial.X ^ (wt * i)

theorem poly_eq_of_mvpoly_lem_130 (T : L) (κ : σ → K) (c : K) (wt : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) :
    Polynomial.aeval T (mvpolyPolyCoeffDef_18 κ c wt Q) =
      Q.eval₂ (aeval (fun j => T * algebraMap K L (κ j))).toRingHom (algebraMap K L c * T ^ wt) := by
  rw [Polynomial.eval₂_eq_sum_range, mvpolyPolyCoeffDef_18, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, poly_eq_of_mvpoly_lem, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, mul_pow, ← pow_mul]
  ring

def IsMvpolyPolyCoeffLePred (wt j : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) : Polynomial (MvPolynomial σ ℤ) :=
  ∑ i ∈ (Finset.range (Q.natDegree + 1)).filter (fun i => wt * i ≤ j),
    Polynomial.monomial i (homogeneousComponent (j - wt * i) (Q.coeff i))

theorem coeff_le_of_mvpoly_poly_lem_68 (wt j : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) (i : ℕ) :
    (IsMvpolyPolyCoeffLePred wt j Q).coeff i = if wt * i ≤ j then homogeneousComponent (j - wt * i) (Q.coeff i) else 0 := by
  classical
  simp only [IsMvpolyPolyCoeffLePred, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_range]
  by_cases h : i < Q.natDegree + 1
  · simp [h]
  · simp [h, Polynomial.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i by omega)]

theorem coeff_eq_of_mvpoly_poly_lem_320 (T : L) (κ : σ → K) (c : K) (wt j : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) :
    (IsMvpolyPolyCoeffLePred wt j Q).eval₂ (aeval (fun k => T * algebraMap K L (κ k))).toRingHom (algebraMap K L c * T ^ wt) =
      T ^ j * algebraMap K L ((mvpolyPolyCoeffDef_18 κ c wt Q).coeff j) := by
  classical
  have hcoeff : (mvpolyPolyCoeffDef_18 κ c wt Q).coeff j = ∑ i ∈ (Finset.range (Q.natDegree + 1)).filter (fun i => wt * i ≤ j),
      aeval κ (homogeneousComponent (j - wt * i) (Q.coeff i)) * c ^ i := by
    rw [Finset.sum_filter, mvpolyPolyCoeffDef_18, Polynomial.finset_sum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C, coeff_eq_of_mvpoly_poly_lem_2]
  rw [hcoeff, IsMvpolyPolyCoeffLePred, Polynomial.eval₂_finset_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : wt * i ≤ j := (Finset.mem_filter.1 hi).2
  have hT : T ^ j = T ^ (j - wt * i) * T ^ (wt * i) := by rw [← pow_add, Nat.sub_add_cancel hle]
  rw [Polynomial.eval₂_monomial]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_662 (homogeneousComponent_isHomogeneous _ _), map_mul, map_pow, mul_pow, ← pow_mul,
    hT]
  ring

end Expansion

section Cone
variable {ι α β : Type} [Fintype α] [Fintype β] {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {T : L}

open Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1946

theorem polynomial_rings_eq_lem_1786 {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') {m : ℕ} (ℓ : Fin m → β × α × α → ℤ)
    (ρ : ℕ) (θ : α → ι) (u : β → ι) (x : Option ι → S) (j : Fin m) :
    φ (forms ℓ ρ θ u x j) = forms ℓ ρ θ u (φ ∘ x) j := by
  simp [forms, schemesCurvesDef_318, map_sum, map_mul, map_pow, map_intCast]

theorem polynomial_rings_eq_lem_1910 (C : PolynomialRingsNs1946.Cone s ρ w θ u T n) (j : Fin (n + 2)) :
    mvpolyPolyDef_1122 C j = T * algebraMap K L (forms C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j) := by
  have h := polynomial_rings_eq_lem_1786 (algebraMap K L) C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j
  rw [h, mvpolyPolyDef_1122, forms, forms, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [schemesCurvesDef_318, IsCardAbsSumLePred2, Function.comp, Option.elim, map_one]
  ring

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_2 (C : PolynomialRingsNs1946.Cone s ρ w θ u T n) {Δ : MvPolynomial (Fin (n + 2)) ℤ}
    (hΔ : Δ ≠ 0) : aeval (mvpolyPolyDef_1122 C) Δ ≠ 0 := by
  have h : aeval (mvpolyPolyDef_1122 C) Δ = aeval (R := ℚ) (mvpolyPolyDef_1122 C) (map (Int.castRingHom ℚ) Δ) := by
    rw [show (Int.castRingHom ℚ) = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]
  rw [h]
  intro h0
  apply hΔ
  have h1 : map (Int.castRingHom ℚ) Δ = 0 := C.indep.eq_zero_of_aeval_eq_zero _ h0
  exact MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int (by rw [h1, map_zero])

theorem polynomial_rings_eq_of_mvpoly_poly_lem_234 (C : PolynomialRingsNs1946.Cone s ρ w θ u T n) (P Q : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) :
    abelianHeightsDef_36 C (P * Q) = abelianHeightsDef_36 C P * abelianHeightsDef_36 C Q := Polynomial.eval₂_mul _ _

theorem polynomial_rings_eq_of_mvpoly_poly_lem_814 (C : PolynomialRingsNs1946.Cone s ρ w θ u T n) (P Q : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) :
    abelianHeightsDef_36 C (P + Q) = abelianHeightsDef_36 C P + abelianHeightsDef_36 C Q := Polynomial.eval₂_add _ _

theorem poly_eq_of_mvpoly_lem_74 (C : PolynomialRingsNs1946.Cone s ρ w θ u T n) (a : MvPolynomial (Fin (n + 2)) ℤ) :
    abelianHeightsDef_36 C (Polynomial.C a) = aeval (mvpolyPolyDef_1122 C) a := by simp [abelianHeightsDef_36]

theorem prime_eq_lem_200 (C : PolynomialRingsNs1946.Cone s ρ w θ u T n) : Prime C.F := by
  refine ⟨C.monic.ne_zero, fun hu => ?_, fun a b hab => ?_⟩
  · have h1 := (C.minimal 1).2 hu.dvd
    simp at h1
  · have h := (C.minimal (a * b)).2 hab
    rw [Polynomial.eval₂_mul, mul_eq_zero] at h
    exact h.imp (C.minimal a).1 (C.minimal b).1

theorem nat_deg_lt_lem_20 (C : PolynomialRingsNs1946.Cone s ρ w θ u T n) : 0 < C.F.natDegree := by
  by_contra h
  have hF : C.F = 1 := Polynomial.eq_one_of_monic_natDegree_zero C.monic (by omega)
  exact (prime_eq_lem_200 C).not_unit (by rw [hF]; exact isUnit_one)

theorem nat_deg_ne_zero_of_mvpoly_poly_lem (C : PolynomialRingsNs1946.Cone s ρ w θ u T n) (P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ))
    (hP : abelianHeightsDef_36 C P ≠ 0) : C.F.resultant P C.F.natDegree P.natDegree ≠ 0 := by
  classical
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin (n + 2)) ℤ)
      (FractionRing (MvPolynomial (Fin (n + 2)) ℤ))) := IsFractionRing.injective _ _
  have hirr : Irreducible (C.F.map (algebraMap (MvPolynomial (Fin (n + 2)) ℤ)
      (FractionRing (MvPolynomial (Fin (n + 2)) ℤ)))) :=
    (C.monic.irreducible_iff_irreducible_map_fraction_map).1 (prime_eq_lem_200 C).irreducible
  have hnd : ¬ C.F ∣ P := fun h => hP ((C.minimal P).2 h)
  have hcop := hirr.coprime_iff_not_dvd.2 fun h => hnd ((Polynomial.map_dvd_map _ hinj C.monic).1 h)
  have h := Polynomial.resultant_ne_zero _ _ hcop
  rw [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.resultant_map_map] at h
  exact fun h0 => h (by rw [h0, map_zero])

def bound (g : ℕ) : ℕ := (11 * g + 3) * (21 * g + 6) + 14 * g + 3

theorem polynomial_rings_le_lem_68 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (g : ℕ) : bound g ≤ G^[2000] g := by
  have h2 : g + 2 ≤ G^[2] g := hG.up (i := 1) (by simpa using hG.witt_subspace_le_lem_236 g) (by norm_num)
  have h3 : 1000 * (g + 2) ≤ G^[3] g := hG.tensor_liouville_le_lem_8 (hG.core_arithmetic_le_lem_2840 g) h2
  have h4 : 1000 * (g + 2) * (g + 2) ≤ G^[4] g := hG.tensor_liouville_le_lem_8 h3 (hG.up h2 (by norm_num))
  refine le_trans ?_ (hG.up h4 (by norm_num))
  unfold bound
  nlinarith

theorem matrix_linear_prop_of_matrix_lem (hT : Transcendental K T) (C : PolynomialRingsNs1946.Cone s ρ w θ u T n) (c0 : K)
    (hy : C.y = algebraMap K L c0 * T ^ C.wt) {g : ℕ} (hF : PolynomialRingsNs1488 g C.F)
    (D : MvPolynomial (Fin (n + 2)) ℤ) (num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ))
    (h_step_hyp_52604 : Bounded2 g D) (hnum : ∀ o, PolynomialRingsNs1488 g (num o)) (hD0 : D ≠ 0)
    (h_eq_hyp_6942 : D.IsHomogeneous D.totalDegree) (heval : ∀ o, abelianHeightsDef_36 C (num o) = aeval (mvpolyPolyDef_1122 C) D * IsCardAbsSumLePred2 T w o)
    (a b : ι) (ha : w a ≠ 0) (hb : w b ≠ 0) :
    ∃ (D' : MvPolynomial (Fin (n + 2)) ℤ) (p : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
      Bounded2 (bound g) D' ∧ PolynomialRingsNs1488 (bound g) p ∧ D' ≠ 0 ∧ D'.IsHomogeneous D'.totalDegree ∧
      abelianHeightsDef_36 C p * (IsCardAbsSumLePred2 T w none * IsCardAbsSumLePred2 T w (some a) * IsCardAbsSumLePred2 T w (some b)) = aeval (mvpolyPolyDef_1122 C) D' := by
  classical
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin (n + 2) → K, ∀ j, mvpolyPolyDef_1122 C j = T * algebraMap K L (κ j) := ⟨_, polynomial_rings_eq_lem_1910 C⟩
  have ht : mvpolyPolyDef_1122 C = fun j => T * algebraMap K L (κ j) := funext hκ
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ Q, abelianHeightsDef_36 C Q =
      Q.eval₂ (aeval (fun j => T * algebraMap K L (κ j))).toRingHom (algebraMap K L c0 * T ^ C.wt) := fun Q => by
    rw [abelianHeightsDef_36, ht, hy]
  have h_step_hyp_62560 : IsCardAbsSumLePred2 T w none * IsCardAbsSumLePred2 T w (some a) * IsCardAbsSumLePred2 T w (some b) = T * algebraMap K L (w a * w b) := by
    simp only [IsCardAbsSumLePred2, Option.elim, map_mul]; ring
  have hD : aeval (mvpolyPolyDef_1122 C) D = T ^ D.totalDegree * algebraMap K L (aeval κ D) := by
    rw [ht, polynomial_rings_eq_of_mvpoly_poly_lem_662 h_eq_hyp_6942]
  let P := num none * num (some a) * num (some b)
  have h_step_hyp_38010 : abelianHeightsDef_36 C P = aeval (mvpolyPolyDef_1122 C) D ^ 3 * (T * algebraMap K L (w a * w b)) := by
    rw [← h_step_hyp_62560]; simp only [P, polynomial_rings_eq_of_mvpoly_poly_lem_234, heval]; ring
  have h_ne_hyp_196 : abelianHeightsDef_36 C P ≠ 0 := by
    rw [h_step_hyp_38010]
    exact mul_ne_zero (pow_ne_zero _ (polynomial_rings_ne_zero_of_mvpoly_poly_lem_2 C hD0))
      (mul_ne_zero hT.ne_zero ((map_ne_zero _).2 (mul_ne_zero ha hb)))
  have hN := nat_deg_ne_zero_of_mvpoly_poly_lem C P h_ne_hyp_196
  obtain ⟨p1, q, coreArithmeticDef_2274, h_nat_deg_hyp_38, hqc⟩ := coeff_sum_eq_zero_of_nat_deg_lem_2 C.F P le_rfl le_rfl (nat_deg_lt_lem_20 C)
  have h_lt_hyp_644 : abelianHeightsDef_36 C C.F = 0 := (C.minimal C.F).2 dvd_rfl
  have h_step_hyp_47464 : aeval (mvpolyPolyDef_1122 C) (C.F.resultant P C.F.natDegree P.natDegree) = abelianHeightsDef_36 C q * abelianHeightsDef_36 C P := by
    have h := congrArg (abelianHeightsDef_36 C) coreArithmeticDef_2274
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_814, polynomial_rings_eq_of_mvpoly_poly_lem_234, polynomial_rings_eq_of_mvpoly_poly_lem_234, h_lt_hyp_644, poly_eq_of_mvpoly_lem_74] at h
    rw [← h]; ring
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : sum_exists_lem_8 κ (C.F.resultant P C.F.natDegree P.natDegree) = mvpolyPolyCoeffDef_18 κ c0 C.wt q *
      Polynomial.C (aeval κ D ^ 3 * (w a * w b)) * Polynomial.X ^ (3 * D.totalDegree + 1) := by
    refine sub_eq_zero.1 (transcendental_iff.1 hT _ ?_)
    rw [map_sub, poly_eq_of_mvpoly_lem, ← ht, h_step_hyp_47464, map_mul, map_mul, poly_eq_of_mvpoly_lem_130, ← matrix_linear_eq_of_mvpoly_poly_lem_12, h_step_hyp_38010, hD]
    simp only [Polynomial.aeval_C, map_pow, Polynomial.aeval_X, map_mul]
    ring
  obtain ⟨k, hk⟩ : ∃ k, homogeneousComponent k (C.F.resultant P C.F.natDegree P.natDegree) ≠ 0 := by
    by_contra h
    push_neg at h
    apply hN
    rw [← sum_homogeneousComponent (C.F.resultant P C.F.natDegree P.natDegree)]
    exact Finset.sum_eq_zero fun i _ => h i
  have h_step_hyp_9254 : aeval κ (homogeneousComponent k (C.F.resultant P C.F.natDegree P.natDegree)) ≠ 0 := by
    intro h0
    apply polynomial_rings_ne_zero_of_mvpoly_poly_lem_2 C hk
    rw [ht, polynomial_rings_eq_of_mvpoly_poly_lem_662 (homogeneousComponent_isHomogeneous _ _), h0, map_zero, mul_zero]
  have h_eq_hyp_9468 := congrArg (fun f => Polynomial.coeff f k) matrix_linear_eq_of_mvpoly_poly_lem_444
  simp only [coeff_eq_of_mvpoly_poly_lem_2, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C] at h_eq_hyp_9468
  have prop_fld_1940 : 3 * D.totalDegree + 1 ≤ k := by
    by_contra h
    rw [if_neg h] at h_eq_hyp_9468
    exact h_step_hyp_9254 h_eq_hyp_9468
  obtain ⟨j, rfl⟩ : ∃ j, k = j + (3 * D.totalDegree + 1) := ⟨k - (3 * D.totalDegree + 1), by omega⟩
  rw [if_pos prop_fld_1940, Nat.add_sub_cancel] at h_eq_hyp_9468
  have hP : PolynomialRingsNs1488 (10 * g + 3) P :=
    witt_subspace_prop_of_mvpoly_poly_lem_18 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_614 (polynomial_rings_prop_of_mvpoly_poly_lem_614 (hnum none) (hnum (some a))) (hnum (some b)))
  have hS : C.F.natDegree + P.natDegree ≤ 11 * g + 3 := by have := hF.1; have := hP.1; omega
  have h_step_hyp_1538 : ∀ i i', Bounded2 (10 * g + 3) (Polynomial.sylvester C.F P C.F.natDegree P.natDegree i i') := by
    intro i i'
    rcases poly_coeff_exists_lem_12 C.F P C.F.natDegree P.natDegree i i' with h | ⟨k', h⟩ | ⟨k', h⟩ <;> rw [h]
    · exact mvpoly_poly_le_lem_90 _
    · exact mvpoly_poly_le_lem_296 (by omega) (hF.2 k')
    · exact hP.2 k'
  have h_nat_deg_hyp_62 : (C.F.natDegree + P.natDegree) * (10 * g + 3 + (C.F.natDegree + P.natDegree)) ≤
      (11 * g + 3) * (21 * g + 6) := Nat.mul_le_mul hS (by omega)
  have h_le_hyp_4398 : Bounded2 ((11 * g + 3) * (21 * g + 6)) (C.F.resultant P C.F.natDegree P.natDegree) := by
    have h1 := det_card_prop_of_mvpoly_poly_lem_8 _ h_step_hyp_1538
    rw [Fintype.card_fin] at h1
    exact mvpoly_poly_le_lem_296 h_nat_deg_hyp_62 h1
  have hqb : ∀ i, Bounded2 ((11 * g + 3) * (21 * g + 6) + (11 * g + 3)) (q.coeff i) := by
    intro i
    obtain ⟨c, h_le_hyp_6492, hc⟩ := hqc i
    rw [hc]
    have h0 : 0 < C.F.natDegree + P.natDegree := by have := nat_deg_lt_lem_20 C; omega
    have h1 := card_sum_mem_of_mvpoly_poly_lem_10 (g := (C.F.natDegree + P.natDegree) * (10 * g + 3 + (C.F.natDegree + P.natDegree)))
      (Finset.univ : Finset (Fin (C.F.natDegree + P.natDegree)))
      (fun i' => (Polynomial.sylvester C.F P C.F.natDegree P.natDegree).adjugate i' ⟨0, h0⟩ * c i') fun i' _ => by
        have h2 := card_prop_of_mvpoly_poly_lem_14 _ h_step_hyp_1538 i' ⟨0, h0⟩
        rw [Fintype.card_fin] at h2
        rcases h_le_hyp_6492 i' with h3 | h3 <;> simp only [h3, mul_zero, mul_one]
        · exact mvpoly_poly_le_lem_90 _
        · exact h2
    rw [Finset.card_univ, Fintype.card_fin] at h1
    exact mvpoly_poly_le_lem_296 (by linarith) h1
  refine ⟨homogeneousComponent (j + (3 * D.totalDegree + 1)) (C.F.resultant P C.F.natDegree P.natDegree),
    IsMvpolyPolyCoeffLePred C.wt j q * Polynomial.C (D ^ 3), ?_, ?_, hk, ?_, ?_⟩
  · exact mvpoly_poly_le_lem_296 (by unfold bound; linarith) (polynomial_rings_prop_of_mvpoly_poly_lem_572 h_le_hyp_4398 _)
  · refine ⟨?_, fun i => ?_⟩
    · refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
      refine (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_).trans ((h_nat_deg_hyp_38.le.trans hF.1).trans
        (by unfold bound; nlinarith))
      rw [coeff_le_of_mvpoly_poly_lem_68, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), map_zero, ite_self]
    · rw [Polynomial.coeff_mul_C, coeff_le_of_mvpoly_poly_lem_68]
      have val_fld_3162 := polynomial_rings_prop_of_mvpoly_poly_lem_318 h_step_hyp_52604 3
      split_ifs
      · exact mvpoly_poly_le_lem_296 (by unfold bound; linarith) (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_572 (hqb i) _) val_fld_3162)
      · rw [zero_mul]; exact mvpoly_poly_le_lem_90 _
  · rw [(homogeneousComponent_isHomogeneous _ _).totalDegree hk]
    exact homogeneousComponent_isHomogeneous _ _
  · rw [polynomial_rings_eq_of_mvpoly_poly_lem_234, poly_eq_of_mvpoly_lem_74, map_pow, hD, matrix_linear_eq_of_mvpoly_poly_lem_12, coeff_eq_of_mvpoly_poly_lem_320, h_step_hyp_62560, ht,
      polynomial_rings_eq_of_mvpoly_poly_lem_662 (homogeneousComponent_isHomogeneous _ _), h_eq_hyp_9468, pow_add]
    simp only [map_mul, map_pow]
    ring

end Cone

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsBezoutNs2.PolynomialRingsBezoutNs

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsBezoutNs2

open Arithmetic2.V.EffectiveForm ArtinGaloisNs1256.MatrixLinearNs158 PolynomialRingsBezoutNs

public theorem inverse : PolynomialRingsBezoutNs := by
  intro hW G hG _ E s g ρ n ι α β L _ _ _ _ _ _ w θ u T _ _ hsg hT C D num h_step_hyp_52604 hnum hD0 h_eq_hyp_6942 _ heval a b ha hb
  obtain ⟨c0, hy⟩ := hW E.K L s ρ n ι α β w θ u T hT C
  have hF : PolynomialRingsNs1488 g C.F := ⟨C.size.2.1.1.trans hsg, fun k => mvpoly_poly_le_lem_296 hsg (C.size.2.1.2 k)⟩
  obtain ⟨D', p, h1, h2, h3, h4, h5⟩ := matrix_linear_prop_of_matrix_lem hT C c0 hy hF D num h_step_hyp_52604 hnum hD0 h_eq_hyp_6942 heval a b ha hb
  exact ⟨D', p, mvpoly_poly_le_lem_296 (polynomial_rings_le_lem_68 hG g) h1, witt_subspace_prop_of_mvpoly_poly_lem_18 (polynomial_rings_le_lem_68 hG g) h2, h3, h4, h5⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsBezoutNs2
