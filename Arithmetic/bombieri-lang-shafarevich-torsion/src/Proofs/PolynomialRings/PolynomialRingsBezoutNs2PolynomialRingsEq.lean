module

public import Proofs.PolynomialRings.PolynomialRingsBezoutNs2MvpolyPoly1122
public import Proofs.PolynomialRings.ArtinGaloisNs1256BoundedMvpolyPolyLe
public import Proofs.CombinatoricsGraph.PolynomialRingsBezoutNs2MatrixLinearEq
public import Proofs.MatrixLinear.PolynomialRingsBezoutNs2CardAbsSum
public import Proofs.PolynomialRings.PolynomialRingsBezoutNsBezoutCoeffSumEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsBezoutNs2

open MvPolynomial Arithmetic2.V.EffectiveForm Fintype Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1946

section h_step_hyp_1688
variable {ι α β : Type} [Fintype α] [Fintype β]

theorem polynomial_rings_eq_lem_1786 {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') {m : ℕ} (ℓ : Fin m → β × α × α → ℤ)
    (ρ : ℕ) (θ : α → ι) (u : β → ι) (x : Option ι → S) (j : Fin m) :
    φ (forms ℓ ρ θ u x j) = forms ℓ ρ θ u (φ ∘ x) j := by
  simp [forms, schemesCurvesDef_318, map_sum, map_mul, map_pow, map_intCast]

def mvpolyPolyDef_582 {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) :
    Fin m → MvPolynomial (Option ι) ℤ :=
  forms ℓ ρ θ u X

def mvpolyPolyDef_1136 {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) : Fin m → MvPolynomial ι ℤ :=
  forms ℓ ρ θ u fun o => o.elim 1 X

def mvpolyPolyMvpolyDef_150 {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) (den : MvPolynomial ι ℤ)
    (Δ : MvPolynomial (Fin m) ℤ) : MvPolynomial ι ℤ :=
  den * aeval (mvpolyPolyDef_1136 ℓ ρ θ u) Δ

def IsMvpolyPolySuppNeZeroPred {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) (Y : MvPolynomial (Option ι) ℤ)
    (den : MvPolynomial ι ℤ) (P : Polynomial (MvPolynomial (Fin m) ℤ)) (d : ℕ) : MvPolynomial (Option ι) ℤ :=
  ∑ i ∈ Finset.range (d + 1), aeval (mvpolyPolyDef_582 ℓ ρ θ u) (P.coeff i) * Y ^ i * rename some den ^ (d - i)

theorem polynomial_rings_eq_lem_1792 {A : Type} [CommRing A] {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι)
    (u : β → ι) (f : Option ι → A) (j : Fin m) : aeval f (mvpolyPolyDef_582 ℓ ρ θ u j) = forms ℓ ρ θ u f j := by
  have h := polynomial_rings_eq_lem_1786 (aeval (R := ℤ) f).toRingHom ℓ ρ θ u X j
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [mvpolyPolyDef_582, h]
  congr 1
  funext o
  simp

theorem prod_eq_of_mvpoly_poly_lem_8 {A : Type} [CommRing A] {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι)
    (u : β → ι) (Y : MvPolynomial (Option ι) ℤ) (den : MvPolynomial ι ℤ) (P : Polynomial (MvPolynomial (Fin m) ℤ))
    {d : ℕ} (hd : P.natDegree ≤ d) (f : Option ι → A) (artinGaloisDef_864 : A)
    (hY : aeval f Y = aeval f (rename some den) * artinGaloisDef_864) :
    aeval f (IsMvpolyPolySuppNeZeroPred ℓ ρ θ u Y den P d) =
      aeval f (rename some den) ^ d * P.eval₂ (aeval (forms ℓ ρ θ u f)).toRingHom artinGaloisDef_864 := by
  rw [IsMvpolyPolySuppNeZeroPred, map_sum, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc : aeval f (aeval (mvpolyPolyDef_582 ℓ ρ θ u) (P.coeff i)) = aeval (forms ℓ ρ θ u f) (P.coeff i) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval,
      show (fun j => aeval f (mvpolyPolyDef_582 ℓ ρ θ u j)) = forms ℓ ρ θ u f from funext (polynomial_rings_eq_lem_1792 ℓ ρ θ u f)]
  simp only [map_mul, map_pow, hc, hY, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hp : aeval f (rename some den) ^ d = aeval f (rename some den) ^ i * aeval f (rename some den) ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi']
  rw [hp]
  ring

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_146 {K L L' : Type} [Field K] [Field L] [Algebra K L] [CommRing L'] {w : ι → K} {T : L}
    (hT : Transcendental K T) {x : ι → L'} (hx : Specialises w x) {P : MvPolynomial (Option ι) ℤ}
    (hP : aeval (PolynomialRingsNs1946.IsCardAbsSumLePred2 T w) P = 0) : aeval (fun o : Option ι => o.elim 1 x) P = 0 := by
  set Q := optionEquivLeft ℤ ι P with hQ
  have h1 : aeval (PolynomialRingsNs1946.IsCardAbsSumLePred2 T w) P = Q.eval₂ (aeval (R := ℤ) fun i => algebraMap K L (w i)).toRingHom T :=
    ArtinGaloisNs1256.MatrixLinearNs158.polynomial_rings_eq_of_mvpoly_poly_lem_1284 _ T P
  have hq : Polynomial.aeval T (Q.map (aeval (R := ℤ) w).toRingHom) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← hP, h1]
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp
  have witt_subspace_eq_zero_lem_174 := (transcendental_iff.mp hT) _ hq
  have hc : ∀ k, aeval x (Q.coeff k) = 0 := fun k => hx _ (by
    have := congrArg (fun p => Polynomial.coeff p k) witt_subspace_eq_zero_lem_174
    simpa [Polynomial.coeff_map] using this)
  rw [ArtinGaloisNs1256.MatrixLinearNs158.polynomial_rings_eq_of_mvpoly_poly_lem_1284, Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_eq_zero fun k _ => by simp [← hQ, hc k]


theorem artin_galois_eq_of_mvpoly_poly_lem_102 {σ A : Type} [CommRing A] {P : MvPolynomial σ ℤ} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (z : σ → A) : aeval (fun j => a * z j) P = a ^ d * aeval z P := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at hw
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hw]
  ring

variable {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] {s ρ n : ℕ} {w : ι → K} {θ : α → ι}
  {u : β → ι} {T : L}

theorem polynomial_rings_eq_lem_916 {A : Type} [CommRing A] {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι)
    (u : β → ι) (x : ι → A) (j : Fin m) :
    aeval x (mvpolyPolyDef_1136 ℓ ρ θ u j) = forms ℓ ρ θ u (fun o : Option ι => o.elim 1 x) j := by
  have h := polynomial_rings_eq_lem_1786 (aeval (R := ℤ) x).toRingHom ℓ ρ θ u (fun o : Option ι => o.elim 1 X) j
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [mvpolyPolyDef_1136, h]
  congr 1
  funext o
  cases o <;> simp

theorem polynomial_rings_eq_of_mvpoly_poly_lem_592 {A : Type} [CommRing A] {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι)
    (u : β → ι) (den : MvPolynomial ι ℤ) (Δ : MvPolynomial (Fin m) ℤ) (x : ι → A) :
    aeval x (mvpolyPolyMvpolyDef_150 ℓ ρ θ u den Δ) = aeval x den * aeval (forms ℓ ρ θ u fun o : Option ι => o.elim 1 x) Δ := by
  rw [mvpolyPolyMvpolyDef_150, map_mul, ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
    show (fun j => aeval x (mvpolyPolyDef_1136 ℓ ρ θ u j)) = forms ℓ ρ θ u (fun o : Option ι => o.elim 1 x) from
      funext (polynomial_rings_eq_lem_916 ℓ ρ θ u x)]

theorem polynomial_rings_eq_lem_1910 (C : PolynomialRingsNs1946.Cone s ρ w θ u T n) (j : Fin (n + 2)) :
    mvpolyPolyDef_1122 C j = T * algebraMap K L (forms C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j) := by
  have h := polynomial_rings_eq_lem_1786 (algebraMap K L) C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j
  rw [h, mvpolyPolyDef_1122, forms, forms, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [schemesCurvesDef_318, PolynomialRingsNs1946.IsCardAbsSumLePred2, Function.comp, Option.elim, map_one]
  ring

omit [CharZero L] in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_156 (den : MvPolynomial ι ℤ) :
    aeval (PolynomialRingsNs1946.IsCardAbsSumLePred2 T w) (rename some den) = algebraMap K L (aeval w den) := by
  rw [aeval_rename]
  exact aeval_algebraMap_apply L w den

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_2 (C : PolynomialRingsNs1946.Cone s ρ w θ u T n) {Δ : MvPolynomial (Fin (n + 2)) ℤ}
    (hΔ : Δ ≠ 0) : aeval (mvpolyPolyDef_1122 C) Δ ≠ 0 := by
  have h : aeval (mvpolyPolyDef_1122 C) Δ = aeval (R := ℚ) (mvpolyPolyDef_1122 C) (map (Int.castRingHom ℚ) Δ) := by
    rw [show (Int.castRingHom ℚ) = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]
  rw [h]
  intro h0
  apply hΔ
  have h1 : map (Int.castRingHom ℚ) Δ = 0 := C.indep.eq_zero_of_aeval_eq_zero _ h0
  exact MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int (by rw [h1, map_zero])

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_64 (C : PolynomialRingsNs1946.Cone s ρ w θ u T n) {Δ : MvPolynomial (Fin (n + 2)) ℤ}
    (hΔ : Δ ≠ 0) (hh : Δ.IsHomogeneous Δ.totalDegree) : aeval w (mvpolyPolyMvpolyDef_150 C.ℓ ρ θ u C.den Δ) ≠ 0 := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_592]
  refine mul_ne_zero C.ne_zero.2.2 fun h0 => polynomial_rings_ne_zero_of_mvpoly_poly_lem_2 C hΔ ?_
  rw [show mvpolyPolyDef_1122 C = fun j => T * algebraMap K L (forms C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j) from
    funext (polynomial_rings_eq_lem_1910 C), artin_galois_eq_of_mvpoly_poly_lem_102 hh,
    show (fun j => algebraMap K L (forms C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j)) =
      algebraMap K L ∘ forms C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) from rfl,
    aeval_algebraMap_apply, h0, map_zero, mul_zero]

theorem polynomial_rings_exists_of_mvpoly_poly_lem_32 (hT : Transcendental K T) (C : PolynomialRingsNs1946.Cone s ρ w θ u T n)
    (Δ : MvPolynomial (Fin (n + 2)) ℤ) (num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ))
    (hnum : ∀ o, abelianHeightsDef_36 C (num o) = aeval (mvpolyPolyDef_1122 C) Δ * PolynomialRingsNs1946.IsCardAbsSumLePred2 T w o) (L' : Type) [Field L'] (x : ι → L')
    (hx : Specialises w x) (hoff : aeval x (mvpolyPolyMvpolyDef_150 C.ℓ ρ θ u C.den Δ) ≠ 0) :
    ∃ (t : Fin (n + 2) → L') (y : L'), aeval t Δ ≠ 0 ∧ C.F.eval₂ (aeval t).toRingHom y = 0 ∧
      ∀ o, (num o).eval₂ (aeval t).toRingHom y = aeval t Δ * o.elim 1 x := by
  set f : Option ι → L' := fun o => o.elim 1 x with hf
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_592] at hoff
  obtain ⟨core_arithmetic_exists_lem_828, h_le_hyp_10234⟩ := mul_ne_zero_iff.mp hoff
  have hdx : aeval f (rename some C.den) = aeval x C.den := by rw [aeval_rename]; rfl
  have hY : aeval f C.Y = aeval f (rename some C.den) * (aeval f C.Y / aeval x C.den) := by
    rw [hdx, mul_div_cancel₀ _ core_arithmetic_exists_lem_828]
  have h_le_hyp_12244 : aeval (PolynomialRingsNs1946.IsCardAbsSumLePred2 T w) C.Y = aeval (PolynomialRingsNs1946.IsCardAbsSumLePred2 T w) (rename some C.den) * C.y := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_156, C.contDef_14.1]
  have deriv_coeff_nat_deg_le_lem_6 : aeval f (rename some C.den) ^ C.F.natDegree ≠ 0 := by rw [hdx]; exact pow_ne_zero _ core_arithmetic_exists_lem_828
  refine ⟨forms C.ℓ ρ θ u f, aeval f C.Y / aeval x C.den, h_le_hyp_10234, ?_, fun o => ?_⟩
  · have hL := prod_eq_of_mvpoly_poly_lem_8 C.ℓ ρ θ u C.Y C.den C.F le_rfl (PolynomialRingsNs1946.IsCardAbsSumLePred2 T w) C.y h_le_hyp_12244
    have hF : abelianHeightsDef_36 C C.F = 0 := (C.minimal C.F).mpr dvd_rfl
    rw [show C.F.eval₂ (aeval (forms C.ℓ ρ θ u (PolynomialRingsNs1946.IsCardAbsSumLePred2 T w))).toRingHom C.y = abelianHeightsDef_36 C C.F from rfl, hF,
      mul_zero] at hL
    have h1 := polynomial_rings_eq_zero_of_mvpoly_poly_lem_146 hT hx hL
    rw [prod_eq_of_mvpoly_poly_lem_8 C.ℓ ρ θ u C.Y C.den C.F le_rfl f _ hY] at h1
    exact (mul_eq_zero.mp h1).resolve_left deriv_coeff_nat_deg_le_lem_6
  · set d := (num o).natDegree
    have h_step_hyp_44362 : ∀ g : Option ι → L', aeval g (aeval (mvpolyPolyDef_582 C.ℓ ρ θ u) Δ) = aeval (forms C.ℓ ρ θ u g) Δ :=
      fun g => by
        rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval,
          show (fun j => aeval g (mvpolyPolyDef_582 C.ℓ ρ θ u j)) = forms C.ℓ ρ θ u g from funext (polynomial_rings_eq_lem_1792 _ ρ θ u g)]
    have h_witt_ne_zero_hyp : aeval (PolynomialRingsNs1946.IsCardAbsSumLePred2 T w) (aeval (mvpolyPolyDef_582 C.ℓ ρ θ u) Δ) = aeval (mvpolyPolyDef_1122 C) Δ := by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval,
        show (fun j => aeval (PolynomialRingsNs1946.IsCardAbsSumLePred2 T w) (mvpolyPolyDef_582 C.ℓ ρ θ u j)) = mvpolyPolyDef_1122 C from
          funext (polynomial_rings_eq_lem_1792 _ ρ θ u (PolynomialRingsNs1946.IsCardAbsSumLePred2 T w))]
    have hL : aeval (PolynomialRingsNs1946.IsCardAbsSumLePred2 T w) (IsMvpolyPolySuppNeZeroPred C.ℓ ρ θ u C.Y C.den (num o) d -
        aeval (mvpolyPolyDef_582 C.ℓ ρ θ u) Δ * X o * rename some C.den ^ d) = 0 := by
      rw [map_sub, prod_eq_of_mvpoly_poly_lem_8 C.ℓ ρ θ u C.Y C.den (num o) le_rfl (PolynomialRingsNs1946.IsCardAbsSumLePred2 T w) C.y h_le_hyp_12244,
        show (num o).eval₂ (aeval (forms C.ℓ ρ θ u (PolynomialRingsNs1946.IsCardAbsSumLePred2 T w))).toRingHom C.y = abelianHeightsDef_36 C (num o) from rfl,
        hnum o, map_mul, map_mul, map_pow, h_witt_ne_zero_hyp, aeval_X]
      ring
    have h1 := polynomial_rings_eq_zero_of_mvpoly_poly_lem_146 hT hx hL
    rw [map_sub, prod_eq_of_mvpoly_poly_lem_8 C.ℓ ρ θ u C.Y C.den (num o) le_rfl f _ hY, map_mul, map_mul, map_pow,
      h_step_hyp_44362, aeval_X, sub_eq_zero] at h1
    have hp : aeval f (rename some C.den) ^ d ≠ 0 := by rw [hdx]; exact pow_ne_zero _ core_arithmetic_exists_lem_828
    have h2 : aeval f (rename some C.den) ^ d * (num o).eval₂ (aeval (forms C.ℓ ρ θ u f)).toRingHom
        (aeval f C.Y / aeval x C.den) = aeval f (rename some C.den) ^ d * (aeval (forms C.ℓ ρ θ u f) Δ * f o) := by
      rw [h1]; ring
    exact mul_left_cancel₀ hp h2

end h_step_hyp_1688


section WittSubspaceWeightNs6
open ArtinGaloisNs1256.MatrixLinearNs158

theorem polynomial_rings_prop_of_mvpoly_poly_lem_250 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : g ≤ g')
    (hq : PolynomialRingsNs1488 g q) : PolynomialRingsNs1488 g' q :=
  ⟨hq.1.trans h, fun k => mvpoly_poly_le_lem_296 h (hq.2 k)⟩

theorem poly_prop_of_mvpoly_lem_14 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hP : Bounded2 g P) (hq : PolynomialRingsNs1488 g' q) : PolynomialRingsNs1488 (g + g') (Polynomial.C P * q) :=
  ⟨(Polynomial.natDegree_C_mul_le _ _).trans (hq.1.trans (Nat.le_add_left _ _)), fun k => by
    rw [Polynomial.coeff_C_mul]; exact polynomial_rings_prop_of_mvpoly_poly_lem_300 hP (hq.2 k)⟩

theorem mvpoly_poly_eq_lem_414 {ι : Type} (o : Option ι) :
    Bounded2 1 ((fun o : Option ι => o.elim (1 : MvPolynomial ι ℤ) X) o) := by
  cases o with
  | none => exact (by simpa using (mvpoly_poly_tot_deg_le_lem_60 (σ := ι) (g := 1) 1 (by norm_num)))
  | some i => exact mvpoly_poly_inj_le_lem_8 i

theorem card_prop_lem_30 {ι α β : Type} [Fintype α] [Fintype β] {m s : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ)
    (θ : α → ι) (u : β → ι) (hℓ : ∀ j q, (ℓ j q).natAbs ≤ s) (j : Fin m) :
    Bounded2 (s + (1 + 1 + ρ * 1 + 1) + (Finset.univ : Finset (β × α × α)).card) (mvpolyPolyDef_1136 ℓ ρ θ u j) := by
  have h_abs_hyp_36 : ∀ q ∈ (Finset.univ : Finset (β × α × α)), Bounded2 (s + (1 + 1 + ρ * 1 + 1))
      (((ℓ j q : ℤ) : MvPolynomial ι ℤ) * schemesCurvesDef_318 ρ θ u (fun o : Option ι => o.elim 1 X) q) := fun q _ => by
    have hC : Bounded2 s (((ℓ j q : ℤ) : MvPolynomial ι ℤ)) := by
      have := mvpoly_poly_tot_deg_le_lem_60 (σ := ι) (ℓ j q) ((hℓ j q).trans (Nat.lt_two_pow_self).le)
      simpa using this
    exact polynomial_rings_prop_of_mvpoly_poly_lem_300 hC (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_eq_lem_414 none)
      (mvpoly_poly_eq_lem_414 _)) (polynomial_rings_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_eq_lem_414 _) ρ)) (mvpoly_poly_eq_lem_414 _))
  exact ((combinatorics_graph_eq_lem_6106 ι (β × α × α) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _ h_abs_hyp_36).1

theorem polynomial_rings_eq_lem_4202 (hW : CoreArithmeticNs88) (hI : ArtinGaloisNs54) (hL : CoreArithmeticNs2822) (hV : PolynomialRingsBezoutNs) : PolynomialRingsBezoutNs2 := by
  intro G hG hT E s ρ n ι α β γ L _ _ _ _ _ _ w θ u v X hw hcard hu core_arithmetic_eq_lem_15176 hX C
  obtain ⟨D₁, N, complex_analytic_eq_lem_98, eqn, base, product, rel, h_step_hyp_32308, h_le_hyp_11480, hh₁, hsep, h_mem_hyp_2504, hbase, mvpoly_poly_tot_deg_le_lem_206, witt_subspace_prop_of_mvpoly_poly_lem_138, hrel, hclosed⟩ :=
    hI hW G hG hT E s ρ n ι α β L w θ u X hw hcard hX C
  obtain ⟨D₂, num, hb₂, hnb, h_le_hyp_440, hh₂, h_eq_hyp_2362, hnum⟩ := hL hW G hG hT E s ρ n ι α β L w θ u X hw hcard hX C
  obtain ⟨i, hi⟩ : ∃ i, w (u i) ≠ 0 := by
    by_contra h; exact hu (funext fun i => not_not.mp fun coeff_ne_zero_of_val_lem => h ⟨i, coeff_ne_zero_of_val_lem⟩)
  obtain ⟨j, hj⟩ : ∃ j, w (v j) ≠ 0 := by
    by_contra h; exact core_arithmetic_eq_lem_15176 (funext fun j => not_not.mp fun coeff_ne_zero_of_val_lem => h ⟨j, coeff_ne_zero_of_val_lem⟩)
  obtain ⟨D₃, p, h_ideal_exists_hyp, hpb, h_le_hyp_740, h_mem_hyp_2574, hp⟩ := hV hW G hG hT E s (G^[2000] s) ρ n ι α β L w θ u X hw hcard
    (hG.core_arithmetic_le_lem_262 _ _) hX C D₂ num hb₂ hnb h_le_hyp_440 hh₂ h_eq_hyp_2362 hnum (u i) (v j) hi hj
  have hle : ∀ {a b : ℕ}, a ≤ b → G^[a] s ≤ G^[b] s := fun h => hG.core_arithmetic_le_lem_2330 h le_rfl
  have det_eq_lem_132 : G^[2000] (G^[2000] s) = G^[4000] s := by rw [← Function.iterate_add_apply]
  rw [det_eq_lem_132] at h_ideal_exists_hyp hpb
  have hS : ∀ {x : ℕ}, x ≤ G^[4007] s → x ≤ G^[99 ^ 2] s := fun h => hG.up h (by norm_num)
  have hsB : s ≤ G^[4000] s := hG.core_arithmetic_le_lem_262 _ _
  have h_eq_hyp_7468 : ρ ≤ G^[4000] s := le_trans (by omega) hsB
  have h_step_hyp_61214 : card α ≤ G^[4000] s := le_trans (by omega) hsB
  have h_le_hyp_13302 : card β ≤ G^[4000] s := le_trans (by omega) hsB
  have h3 : 3 ≤ G^[4001] s := le_trans (by norm_num) ((hG.core_arithmetic_le_lem_2840 s).trans (hle (by norm_num)))
  have h1B : G^[2000] s ≤ G^[4000] s := hle (by norm_num)
  have hs1 : G^[2000] s ≤ G^[4007] s := hle (by norm_num)
  have h2B : G^[2000] s + G^[4000] s + G^[2000] s ≤ G^[4002] s :=
    hG.log_le_lem_14 (hG.up (hG.log_le_lem_14 h1B le_rfl) le_rfl) (hG.up h1B (by norm_num))
  have h_step_hyp_30862 : G^[2000] s + G^[2000] s + G^[4000] s ≤ G^[4002] s :=
    hG.log_le_lem_14 (hG.up (hG.log_le_lem_14 h1B h1B) le_rfl) (hG.up le_rfl (by norm_num))
  have hc : (Finset.univ : Finset (β × α × α)).card ≤ G^[4002] s := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod]
    exact hG.tensor_liouville_le_lem_8 (hG.up h_le_hyp_13302 (by norm_num)) (hG.tensor_liouville_le_lem_8 h_step_hyp_61214 h_step_hyp_61214)
  have constantH : s + (1 + 1 + ρ * 1 + 1) + (Finset.univ : Finset (β × α × α)).card ≤ G^[4003] s := by
    have e : s + ρ + 3 ≤ G^[4002] s := hG.log_le_lem_14 (hG.log_le_lem_14 hsB h_eq_hyp_7468) h3
    have e' : s + (1 + 1 + ρ * 1 + 1) ≤ G^[4002] s := by omega
    exact hG.log_le_lem_14 e' hc
  set Δ := D₁ * D₂ * D₃ with hΔ
  set t := mvpolyPolyDef_1122 C with ht
  have h_le_hyp_10234 : Δ ≠ 0 := mul_ne_zero (mul_ne_zero h_le_hyp_11480 h_le_hyp_440) h_le_hyp_740
  have IsPolyCoeffNatDegLePred6 : Δ.totalDegree = D₁.totalDegree + D₂.totalDegree + D₃.totalDegree :=
    ((hh₁.mul hh₂).mul h_mem_hyp_2574).totalDegree h_le_hyp_10234
  have h_tot_deg_hyp_6 : Δ.IsHomogeneous Δ.totalDegree := by rw [IsPolyCoeffNatDegLePred6]; exact (hh₁.mul hh₂).mul h_mem_hyp_2574
  have ht₁ : aeval t D₁ ≠ 0 := polynomial_rings_ne_zero_of_mvpoly_poly_lem_2 C h_le_hyp_11480
  have ht₂ : aeval t D₂ ≠ 0 := polynomial_rings_ne_zero_of_mvpoly_poly_lem_2 C h_le_hyp_440
  have ht₃ : aeval t D₃ ≠ 0 := polynomial_rings_ne_zero_of_mvpoly_poly_lem_2 C h_le_hyp_740
  have zmodDef_48 : ∀ k, (Polynomial.C (D₂ * D₃) * complex_analytic_eq_lem_98 k).eval₂ (aeval t).toRingHom C.y / aeval t Δ =
      abelianHeightsDef_36 C (complex_analytic_eq_lem_98 k) / aeval t D₁ := fun k => by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
    change aeval t (D₂ * D₃) * abelianHeightsDef_36 C (complex_analytic_eq_lem_98 k) / aeval t (D₁ * D₂ * D₃) = _
    simp only [map_mul]
    field_simp
  have h_mem_hyp_3568 : ∀ o, abelianHeightsDef_36 C (Polynomial.C (D₁ * D₃) * num o) = aeval t Δ * PolynomialRingsNs1946.IsCardAbsSumLePred2 X w o := fun o => by
    change (Polynomial.C (D₁ * D₃) * num o).eval₂ (aeval t).toRingHom C.y = _
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
    change aeval t (D₁ * D₃) * abelianHeightsDef_36 C (num o) = _
    rw [hnum o]
    simp only [hΔ, map_mul]
    ring
  have h_step_hyp_18734 : Bounded2 (s + ((G^[2000] s + G^[2000] s + G^[4000] s) + (G^[2000] s + G^[2000] s + G^[4000] s) *
      (s + (1 + 1 + ρ * 1 + 1) + (Finset.univ : Finset (β × α × α)).card))) (mvpolyPolyMvpolyDef_150 C.ℓ ρ θ u C.den Δ) :=
    polynomial_rings_prop_of_mvpoly_poly_lem_300 C.size.2.2.2.2 ((combinatorics_graph_eq_lem_6106 (Fin (n + 2)) ι _ _ Δ Δ).2.2.2.2.2.2.2.2.2.2.2.1
      (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 h_step_hyp_32308.1 hb₂) h_ideal_exists_hyp) _ (card_prop_lem_30 C.ℓ ρ θ u C.size.2.2.1))
  have h_step_hyp_11754 : s + ((G^[2000] s + G^[2000] s + G^[4000] s) + (G^[2000] s + G^[2000] s + G^[4000] s) *
      (s + (1 + 1 + ρ * 1 + 1) + (Finset.univ : Finset (β × α × α)).card)) ≤ G^[4007] s := by
    have e1 := hG.tensor_liouville_le_lem_8 (hG.up h_step_hyp_30862 (by norm_num)) constantH
    have e2 := hG.log_le_lem_14 (hG.up h_step_hyp_30862 (by norm_num)) e1
    have matrix_linear_eq_lem_9940 := hG.log_le_lem_14 (hG.up hsB (by norm_num)) e2
    exact hG.up matrix_linear_eq_lem_9940 (by norm_num)
  refine ⟨⟨C.wt, C.F, Δ, fun o => Polynomial.C (D₁ * D₃) * num o, C.ℓ, C.lead, N,
    fun k => Polynomial.C (D₂ * D₃) * complex_analytic_eq_lem_98 k, eqn, base, product, rel, mvpolyPolyMvpolyDef_150 C.ℓ ρ θ u C.den Δ, C.y,
    ?_, ⟨C.ne_zero.1, C.ne_zero.2.1, h_le_hyp_10234, polynomial_rings_ne_zero_of_mvpoly_poly_lem_64 C h_le_hyp_10234 h_tot_deg_hyp_6⟩, ⟨C.monic, h_mem_hyp_2504⟩, ?_, ?_, C.indep,
    C.minimal, h_mem_hyp_3568, ?_, ?_, ?_, ?_, ?_, fun L' _ x hx hoff => polynomial_rings_exists_of_mvpoly_poly_lem_32 hX C Δ _ h_mem_hyp_3568 L' x hx hoff⟩⟩
  · have hsS : s ≤ G^[99 ^ 2] s := hG.core_arithmetic_le_lem_262 _ _
    refine ⟨C.size.1.trans hsS, polynomial_rings_prop_of_mvpoly_poly_lem_250 hsS C.size.2.1,
      mvpoly_poly_le_lem_296 (hS (h_step_hyp_30862.trans (hle (by norm_num)))) (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 h_step_hyp_32308.1 hb₂) h_ideal_exists_hyp),
      fun o => polynomial_rings_prop_of_mvpoly_poly_lem_250 (hS (h2B.trans (hle (by norm_num))))
        (poly_prop_of_mvpoly_lem_14 (polynomial_rings_prop_of_mvpoly_poly_lem_300 h_step_hyp_32308.1 h_ideal_exists_hyp) (hnb o)),
      fun j q => (C.size.2.2.1 j q).trans hsS,
      mvpoly_poly_le_lem_296 (hS h_step_hyp_11754) h_step_hyp_18734, h_step_hyp_32308.2.1.trans (hS hs1),
      fun k => ⟨polynomial_rings_prop_of_mvpoly_poly_lem_250 (hS (h2B.trans (hle (by norm_num))))
        (poly_prop_of_mvpoly_lem_14 (polynomial_rings_prop_of_mvpoly_poly_lem_300 hb₂ h_ideal_exists_hyp) (h_step_hyp_32308.2.2.1 k).1),
        polynomial_rings_prop_of_mvpoly_poly_lem_250 (hS hs1) (h_step_hyp_32308.2.2.1 k).2⟩,
      fun k => mvpoly_poly_le_lem_296 (hS hs1) (h_step_hyp_32308.2.2.2.1 k), fun k hk => h_step_hyp_32308.2.2.2.2 k (le_trans (hS hs1) hk)⟩
  · refine ⟨h_tot_deg_hyp_6, C.homogeneous, fun o k => ?_⟩
    simp only [Polynomial.coeff_C_mul]
    rcases h_eq_hyp_2362 o k with h | ⟨d, hd, h_nat_deg_le_hyp_12⟩
    · left; rw [h, mul_zero]
    · right
      refine ⟨D₁.totalDegree + D₃.totalDegree + d, ?_, (hh₁.mul h_mem_hyp_2574).mul h_nat_deg_le_hyp_12⟩
      rw [IsPolyCoeffNatDegLePred6]
      generalize k * C.wt = a at hd ⊢
      omega
  · change Polynomial.C (D₁ * D₂ * D₃) ∈ _
    rw [mul_assoc, Polynomial.C_mul]
    exact Ideal.mul_mem_right _ _ hsep
  · refine ⟨i, j, Polynomial.C (D₁ * D₂) * p, 1, ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, pow_one]
    change aeval t (D₁ * D₂) * abelianHeightsDef_36 C p * _ = aeval t (D₁ * D₂ * D₃)
    rw [mul_assoc, hp, map_mul (aeval t) (D₁ * D₂) D₃]
  · refine ⟨fun k => ?_, fun q => ?_⟩
    · change (Polynomial.C (D₂ * D₃) * complex_analytic_eq_lem_98 (base k)).eval₂ (aeval t).toRingHom C.y = aeval t Δ * t k
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      change aeval t (D₂ * D₃) * abelianHeightsDef_36 C (complex_analytic_eq_lem_98 (base k)) = _
      rw [hbase k]
      simp only [hΔ, map_mul]
      ring
    · change (Polynomial.C (D₂ * D₃) * complex_analytic_eq_lem_98 (product q)).eval₂ (aeval t).toRingHom C.y = aeval t Δ * _
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      change aeval t (D₂ * D₃) * abelianHeightsDef_36 C (complex_analytic_eq_lem_98 (product q)) = _
      rw [mvpoly_poly_tot_deg_le_lem_206 q]
      simp only [hΔ, map_mul]
      ring
  · intro k
    have h := witt_subspace_prop_of_mvpoly_poly_lem_138 k
    rw [← zmodDef_48 k] at h
    exact h
  · have h := hrel
    rw [← funext zmodDef_48] at h
    exact h
  · have h := hclosed
    rw [← funext zmodDef_48] at h
    exact h

end WittSubspaceWeightNs6

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsBezoutNs2
