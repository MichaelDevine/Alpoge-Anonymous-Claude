module
public import Proofs.PolynomialRings.LogCotangentMvpolyPolyTot
public import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic2.V.EffectiveForm

section General
variable {e : ℕ} {ι τ E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1048 {R σ A : Type} [CommRing R] [CommRing A] [Algebra R A] (a : A) (v : σ → A)
    (P : MvPolynomial (Option σ) R) :
    aeval (fun o : Option σ => o.elim a v) P = (optionEquivLeft R σ P).eval₂ (aeval v).toRingHom a := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem General.mono {e' : ℕ} {W : ι → Ω} {T : Finset ι} {w : ι → E} (h : General e W T w) (he : e' ≤ e) :
    General e' W T w :=
  ⟨h.1, fun hx => h.2 (hx.mono he)⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_750 [CharZero E] {W : ι → Ω} {T : Finset ι} {w : ι → E} (hs : PolynomialRingsNs808 E W w)
    (hind : AlgebraicIndependent E fun t : T => W t)
    (h : ∀ H : MvPolynomial ι ℤ, Bounded2 e H → aeval W H ≠ 0 → aeval w H ≠ 0) : General e W T w := by
  refine ⟨hs, ?_⟩
  rintro ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_24646⟩
  refine h (rename Subtype.val H) (h_step_hyp_60686.rename _) ?_ ?_
  · rw [aeval_rename]
    intro h0
    apply h_ne_zero_hyp_280
    have h1 : aeval (fun t : T => W t) (MvPolynomial.map (algebraMap ℤ E) H) = 0 := by
      rw [aeval_map_algebraMap]; exact h0
    have h2 := algebraicIndependent_iff.1 hind _ h1
    exact MvPolynomial.map_injective _ (RingHom.injective_int _) (by rw [h2, map_zero])
  · rw [aeval_rename]; exact h_step_hyp_24646

theorem PolynomialRingsNs808.polynomial_rings_eq_of_mvpoly_poly_lem_1050 {W : ι → Ω} {w : ι → E} (hs : PolynomialRingsNs808 E W w) (B : MvPolynomial ι E)
    (hB : aeval w B ≠ 0) :
    PolynomialRingsNs808 E (fun o : Option ι => o.elim (aeval W B)⁻¹ W) (fun o : Option ι => o.elim (aeval w B)⁻¹ w) := by
  classical
  have hB' : aeval W B ≠ 0 := fun h0 => hB (hs B h0)
  intro Q hQ
  obtain ⟨p, hp⟩ : ∃ p, p = optionEquivLeft E ι Q := ⟨_, rfl⟩
  have key : ∀ {A : Type} [Field A] [Algebra E A] (v : ι → A), aeval v B ≠ 0 →
      aeval (fun o : Option ι => o.elim (aeval v B)⁻¹ v) Q * aeval v B ^ p.natDegree =
        aeval v (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * B ^ (p.natDegree - i)) := by
    intro A _ _ v core_arithmetic_eq_lem_15176
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1048, ← hp, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self _), Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have convexMeasureDef_912 : i ≤ p.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [map_mul, map_pow]
    change aeval v (p.coeff i) * ((aeval v) B)⁻¹ ^ i * (aeval v) B ^ p.natDegree = _
    rw [mul_assoc, inv_pow, pow_sub₀ _ core_arithmetic_eq_lem_15176 convexMeasureDef_912, mul_comm (_⁻¹)]
  have h1 := key W hB'
  rw [hQ, zero_mul] at h1
  have h2 := key w hB
  rw [hs _ h1.symm] at h2
  exact (mul_eq_zero.1 h2).resolve_right (pow_ne_zero _ hB)

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_24 [CharZero E] {W : ι → Ω} {w : ι → E} (hs : PolynomialRingsNs808 E W w) (j : τ → ι)
    (hind : AlgebraicIndependent E (W ∘ j)) (hw : ¬ Exceptional e (w ∘ j)) (A : MvPolynomial ι E)
    (hA : AlgOfSize e (W ∘ j) (aeval W A)) (h0 : aeval W A ≠ 0) : aeval w A ≠ 0 := by
  classical
  intro h_eq_hyp_822
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_24646⟩ := hA
  obtain ⟨p, hp⟩ : ∃ p, p = optionEquivLeft ℤ τ H := ⟨_, rfl⟩
  have hp0 : p ≠ 0 := fun h => h_ne_zero_hyp_280 ((optionEquivLeft ℤ τ).injective (by rw [← hp, h, map_zero]))
  obtain ⟨m, hm⟩ : ∃ m, m = p.natTrailingDegree := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : Polynomial.X ^ m ∣ p :=
    Polynomial.X_pow_dvd_iff.2 fun _ hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hm ▸ hd)
  have polynomial_rings_eq_lem_1442 : q.coeff 0 = p.trailingCoeff := by
    rw [Polynomial.trailingCoeff, ← hm, hq]
    simp [Polynomial.coeff_X_pow_mul']
  have hqa : q.eval₂ (aeval (W ∘ j)).toRingHom (aeval W A) = 0 := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1048, ← hp, hq, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h_step_hyp_24646
    exact (mul_eq_zero.1 h_step_hyp_24646).resolve_left (pow_ne_zero _ h0)
  have key : ∀ {B : Type} [CommRing B] [Algebra E B] (v : ι → B),
      aeval v ((q.map ((MvPolynomial.map (algebraMap ℤ E)).comp (rename j).toRingHom)).eval A) =
        q.eval₂ (aeval (v ∘ j)).toRingHom (aeval v A) := by
    intro B _ _ v
    rw [Polynomial.eval, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    congr 1
    exact MvPolynomial.ringHom_ext (fun r => by simp) fun i => by simp
  have h1 := hs _ ((key W).trans hqa)
  rw [key, h_eq_hyp_822, Polynomial.eval₂_at_zero, polynomial_rings_eq_lem_1442] at h1
  refine hw ⟨p.trailingCoeff, mt Polynomial.trailingCoeff_eq_zero.1 hp0, ?_, h1⟩
  rw [Polynomial.trailingCoeff, hp]
  exact h_step_hyp_60686.coeff_eq_of_mvpoly_poly_lem_288 _

theorem General.polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 [CharZero E] {W : ι → Ω} {T : Finset ι} {w : ι → E} (h : General e W T w)
    (hind : AlgebraicIndependent E fun t : T => W t) {a : Ω} (A B : MvPolynomial ι E) (hB : aeval w B ≠ 0)
    (ha : a * aeval W B = aeval W A) (hsize : AlgOfSize e (fun t : T => W t) a) (h0 : a ≠ 0) :
    aeval w A ≠ 0 := by
  have hB' : aeval W B ≠ 0 := fun h0 => hB (h.1 B h0)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ {F : Type} [Field F] [Algebra E F] (v : ι → F) (u : F),
      aeval (fun o : Option ι => o.elim u v) (X none * rename some A) = u * aeval v A := by
    intro F _ _ v u
    rw [map_mul, aeval_X, aeval_rename]
    rfl
  have ha' : aeval (fun o : Option ι => o.elim (aeval W B)⁻¹ W) (X none * rename some A) = a := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, ← ha]
    field_simp
  have key := polynomial_rings_ne_zero_of_mvpoly_poly_lem_24 (h.1.polynomial_rings_eq_of_mvpoly_poly_lem_1050 B hB) (fun t : T => some (t : ι)) hind h.2
    (X none * rename some A) (by rw [ha']; exact hsize) (by rw [ha']; exact h0)
  exact fun hA => key (by rw [matrix_linear_eq_of_mvpoly_poly_lem_12, hA, mul_zero])

end General

theorem PolynomialRingsNs2214.mono {g g' : ℕ} {E : Type} [Field E] {V : Finset E} (h : PolynomialRingsNs2214 g V) (hg : g ≤ g') :
    PolynomialRingsNs2214 g' V :=
  ⟨h.1.trans hg, fun t ht => (h.2 t ht).mono hg⟩

theorem PolynomialRingsNs2214.convex_measure_prop_of_measurable_lem {g g' : ℕ} {E : Type} [Field E] [DecidableEq E] {V V' : Finset E} (h : PolynomialRingsNs2214 g V)
    (h' : PolynomialRingsNs2214 g' V') : PolynomialRingsNs2214 (g + g') (V ∪ V') := by
  refine ⟨(Finset.card_union_le V V').trans (Nat.add_le_add h.1 h'.1), fun t ht => ?_⟩
  rcases Finset.mem_union.1 ht with ht | ht
  · exact (h.2 t ht).mono (Nat.le_add_right g g')
  · exact (h'.2 t ht).mono (Nat.le_add_left g' g)

namespace MatrixLinearNs708

theorem PolynomialRingsNs1340.mono {S : MatrixLinearNs708} {g g' : ℕ} {θ : S.k} (h : S.PolynomialRingsNs1340 g θ) (hg : g ≤ g') : S.PolynomialRingsNs1340 g' θ := by
  obtain ⟨hι, hD, hL⟩ := h
  obtain ⟨h1, ⟨μ, hμ, hb, hz⟩, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98⟩ := hD
  refine ⟨hι, ⟨h1, ⟨μ, hμ, hb.mono hg, hz⟩, h3.trans hg, h4.trans hg, h5.trans hg, core_arithmetic_eq_lem_23628.trans hg, fun i => ?_,
    fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨q, hq, e⟩ := h7 i; exact ⟨q, hq.mono hg, e⟩
  · obtain ⟨q, hq, e⟩ := h_dvd_hyp_98 a b l; exact ⟨q, hq.mono hg, e⟩
  · obtain ⟨q, hq, e⟩ := hL j l; exact ⟨q, hq.mono hg, e⟩

theorem PolynomialRingsNs1212.mono {S : MatrixLinearNs708} {g g' : ℕ} {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    {δ : S.G.CoreArithmeticNs62 L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L} {T : Finset (Fin (S.r + 1))}
    (h : S.PolynomialRingsNs1212 g δ o b T) (hg : g ≤ g') : S.PolynomialRingsNs1212 g' δ o b T :=
  ⟨h.1, h.2.1, h.2.2.1, fun l => (h.2.2.2 l).mono hg⟩

theorem PolynomialRingsNs20.mono {S : MatrixLinearNs708} {g g' : ℕ} {θ : S.k} (h : S.PolynomialRingsNs20 g θ) (hg : g ≤ g') : S.PolynomialRingsNs20 g' θ := by
  obtain ⟨hS, hΛ, K₀, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792, Z, h_eq_hyp_7248, ζ, T₀, IsConvexMeasureExistsPred82, hloc⟩ := h
  exact ⟨hS.mono hg, hΛ, K₀, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792, Z, h_eq_hyp_7248, ζ, T₀, IsConvexMeasureExistsPred82.mono hg, hloc⟩

def PolynomialRingsNs368.mono {S : MatrixLinearNs708} {g g' : ℕ} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {P : S.G.CoreArithmeticNs62 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (Ψ : S.PolynomialRingsNs368 g P o ξ T) (hg : g ≤ g') : S.PolynomialRingsNs368 g' P o ξ T where
  H := Ψ.H
  Q := Ψ.Q
  η := Ψ.η
  p := Ψ.p
  lam := Ψ.lam
  n := Ψ.n
  V := Ψ.V
  sized := Ψ.sized.mono hg
  basis := Ψ.basis
  convex_measure_prop_lem_1812 := ⟨Ψ.convex_measure_prop_lem_1812.1, Ψ.convex_measure_prop_lem_1812.2.1, fun l => (Ψ.convex_measure_prop_lem_1812.2.2 l).mono hg⟩
  val_fld_3694 := Ψ.val_fld_3694
  combinatorics_graph_le_lem_2338 := by obtain ⟨o', b, T', h⟩ := Ψ.combinatorics_graph_le_lem_2338; exact ⟨o', b, T', h.mono hg⟩
  le := Ψ.le
  schemes_curves_exists_lem_46 := Ψ.schemes_curves_exists_lem_46
  index := ⟨Ψ.index.1, Ψ.index.2.1.trans hg, Ψ.index.2.2⟩
  constants := ⟨Ψ.constants.1.mono hg, Ψ.constants.2.1.trans hg, Ψ.constants.2.2⟩
  frame := Ψ.frame
  val_fld_412 := Ψ.val_fld_412
  artin_galois_prop_of_submodule_lem_10 := Ψ.artin_galois_prop_of_submodule_lem_10

end MatrixLinearNs708
end Corollaries.LogCotangent
