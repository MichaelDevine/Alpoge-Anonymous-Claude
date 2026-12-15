module
public import Proofs.PolynomialRings.PolynomialRingsNs1982PolynomialRingsNe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2394
open MvPolynomial Arithmetic2.V.EffectiveForm

namespace ArtinGaloisNs24

theorem artin_galois_prop_lem_2228 {E C : Type} [Field E] [CharZero E] [Field C] [CharZero C] [Algebra E C]
    [Algebra.IsAlgebraic ℚ E] {κ : Type} (y : κ → C) (c : C)
    (hD : ∀ D : Derivation E C C, (∀ l, D (y l) = 0) → D c = 0) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) c := by
  set F := IntermediateField.adjoin ℚ (Set.range y)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  by_contra hc
  have hi : AlgebraicIndependent F (fun _ : Unit => c) := algebraicIndependent_unique_type_iff.mpr hc
  obtain ⟨D, hD1⟩ := MatrixLinearNs1930.matrix_linear_eq_lem_168 (E := F) (C := C) (K := C) hi fun _ => (1 : C)
  let D' : Derivation ℚ C C := D.restrictScalars ℚ
  have hE : ∀ e : E, D' (algebraMap E C e) = 0 := fun e =>
    MatrixLinearNs1930.schemes_curves_eq_zero_lem_154 (E := ℚ) (K := C) D'
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) e).algHom (algebraMap E C).toRatAlgHom)
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := MatrixLinearNs1930.prime_spectrum_ideal_prop_lem (E := ℚ) (C := E) (K := C) D' hE
  have h0 : v c = 0 := hD v fun l => by
    rw [core_arithmetic_eq_lem_15176]
    exact D.map_algebraMap (⟨y l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩ : F)
  have h1 : v c = 1 := (core_arithmetic_eq_lem_15176 c).trans (hD1 ())
  rw [h0] at h1
  exact zero_ne_one h1

theorem sum_eq_zero_lem_64 {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {n p p' : ℕ} (lam : Fin p → Fin n → E)
    (h_step_hyp_60558 : Fin p' → Fin n → E)
    (h : ∀ v : Fin n → E, (∀ i, ∑ a, lam i a * v a = 0) → ∀ i, ∑ a, h_step_hyp_60558 i a * v a = 0) (w : Fin n → Ω)
    (hw : ∀ i, ∑ a, lam i a • w a = 0) (j : Fin p') : ∑ a, h_step_hyp_60558 j a • w a = 0 := by
  classical
  let L : Fin p → (Fin n → E) →ₗ[E] E := fun i => ∑ a, lam i a • LinearMap.proj a
  let L' : (Fin n → E) →ₗ[E] E := ∑ a, h_step_hyp_60558 j a • LinearMap.proj a
  have hL : ∀ i v, L i v = ∑ a, lam i a * v a := fun i v => by simp [L]
  have hL' : ∀ v, L' v = ∑ a, h_step_hyp_60558 j a * v a := fun v => by simp [L']
  have hmem : L' ∈ Submodule.span E (Set.range L) := mem_span_of_iInf_ker_le_ker fun v core_arithmetic_eq_lem_15176 => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at core_arithmetic_eq_lem_15176
    rw [LinearMap.mem_ker, hL']
    exact h v (fun i => (hL i v) ▸ core_arithmetic_eq_lem_15176 i) j
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hmem
  have h_step_hyp_40776 : ∀ a, h_step_hyp_60558 j a = ∑ i, c i * lam i a := fun a => by
    have := congrArg (fun f : (Fin n → E) →ₗ[E] E => f (Pi.single a 1)) hc
    simp [hL, hL', Pi.single_apply] at this
    exact this.symm
  calc ∑ a, h_step_hyp_60558 j a • w a = ∑ a, ∑ i, (c i * lam i a) • w a := by simp_rw [h_step_hyp_40776, Finset.sum_smul]
    _ = ∑ i, c i • ∑ a, lam i a • w a := by
      rw [Finset.sum_comm]
      simp_rw [Finset.smul_sum, mul_smul]
    _ = 0 := by simp [hw]

end ArtinGaloisNs24

open PolynomialRingsNs1982.PolynomialRingsNs1280

theorem mvpoly_poly_exists_of_card_lem_2 {G : ℕ → ℕ} (hG : PolynomialRingsNs10.CoreArithmeticNs134 G) (h_step_hyp_55074 : CoreArithmeticNs3170 G) {E C : Type} [Field E] [CharZero E]
    [Field C] [CharZero C] [Algebra E C] [Algebra.IsAlgebraic ℚ E] {a : ℕ} (u : Fin a → C)
    (hu : AlgebraicIndependent ℚ u) {κ : Type} [Fintype κ] (y : κ → C) {g : ℕ}
    (hcard : a + Fintype.card κ + 1 ≤ g) (hy : ∀ l, AlgOfSize g u (y l)) (c : C) (hc : AlgOfSize g u c)
    (hD : ∀ D : Derivation E C C, (∀ l, D (y l) = 0) → D c = 0) :
    ∃ R : Polynomial (MvPolynomial κ ℤ), PolynomialRingsNs1488 (G (G g)) R ∧ (∃ k, aeval y (R.coeff k) ≠ 0) ∧
      R.eval₂ (aeval y).toRingHom c = 0 := by
  classical
  have h_step_hyp_51144 : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) c :=
    IntermediateField.isAlgebraic_adjoin_iff.1 (ArtinGaloisNs24.artin_galois_prop_lem_2228 y c hD)
  obtain ⟨t, val_prod_le_lem_4⟩ := (AlgebraicIndependent.matroid ℚ C).exists_isBasis (Set.range y)
  obtain ⟨hind, h_step_hyp_46168, -⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 val_prod_le_lem_4
  have hct : IsAlgebraic (Algebra.adjoin ℚ t) c :=
    (AlgebraicIndependent.isAlgebraic_adjoin_iff_of_matroid_isBasis val_prod_le_lem_4).2 h_step_hyp_51144
  have hti : AlgebraicIndependent ℚ (Subtype.val : t → C) := hind
  have : Fintype t := ((Set.finite_range y).subset h_step_hyp_46168).fintype
  choose e he using fun s : t => h_step_hyp_46168 s.2
  have h_inj_hyp_146 : Function.Injective e := fun s s' h => Subtype.ext (by rw [← he s, ← he s', h])
  let z : Option t → C := fun o => o.elim c Subtype.val
  let EB : ArtinGaloisNs758 := ⟨C, Fin a, u, hu⟩
  have sumDef_588 : EB.ConvexMeasureNs1988 g z := by
    refine ⟨by simp only [EB, Fintype.card_fin]; omega, ?_, ?_⟩
    · rw [Fintype.card_option]
      have := Fintype.card_le_of_injective e h_inj_hyp_146
      omega
    · rintro (_ | s)
      · exact hc
      · change AlgOfSize g u (s : C)
        rw [← he s]
        exact hy _
  have h_lin_indep_not_hyp : ¬ AlgebraicIndependent ℚ z := by
    rw [hti.option_iff_transcendental]
    intro matrix_linear_mem_lem_1702
    refine matrix_linear_mem_lem_1702 ?_
    rw [Subtype.range_coe]
    exact hct
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_24646⟩ := hG.2.2.1 EB g (Option t) z sumDef_588 h_lin_indep_not_hyp
  have h_le_hyp_13138 : G g ≤ G (G g) := by
    refine h_step_hyp_55074.1 ?_
    have h1 := h_step_hyp_55074.2 g
    have h2 : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    omega
  have hP0 : optionEquivLeft ℤ t H ≠ 0 := fun h => h_ne_zero_hyp_280 ((optionEquivLeft ℤ t).injective (h.trans (map_zero _).symm))
  have hPb := ArtinGaloisNs1558.combinatorics_graph_prop_of_mvpoly_poly_lem_118 h_step_hyp_60686
  have h_step_hyp_28484 : (y ∘ e) = Subtype.val := funext he
  refine ⟨(optionEquivLeft ℤ t H).map (rename e).toRingHom, ⟨(Polynomial.natDegree_map_le).trans
    (hPb.1.trans h_le_hyp_13138), fun k => ?_⟩, ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    obtain ⟨-, -, -, -, -, -, -, -, -, h_eq_hyp_9790, -⟩ := combinatorics_graph_eq_lem_6106 t κ (G (G g)) 0 ((optionEquivLeft ℤ t H).coeff k) 0
    exact h_eq_hyp_9790 (ArtinGaloisNs1558.witt_subspace_prop_of_mvpoly_poly_lem_190 h_le_hyp_13138 (hPb.2 k)) e
  · obtain ⟨k, hk⟩ : ∃ k, (optionEquivLeft ℤ t H).coeff k ≠ 0 := by
      by_contra core_arithmetic_eq_lem_7230
      push Not at core_arithmetic_eq_lem_7230
      exact hP0 (Polynomial.ext fun k => by rw [core_arithmetic_eq_lem_7230 k, Polynomial.coeff_zero])
    refine ⟨k, ?_⟩
    rw [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename, h_step_hyp_28484]
    exact polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 hti hk
  · rw [Polynomial.eval₂_map]
    have hcomp : (aeval y).toRingHom.comp (rename e).toRingHom =
        ((aeval (Subtype.val : t → C) : MvPolynomial t ℤ →ₐ[ℤ] C) : MvPolynomial t ℤ →+* C) := by
      ext p
      · simp
      · simp [h_step_hyp_28484.symm]
    rw [hcomp, ArtinGaloisNs1558.polynomial_rings_eq_of_mvpoly_poly_lem_666]
    exact h_step_hyp_24646

theorem sum_iff_lem_18 {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {n p p' : ℕ} (lam : Fin p → Fin n → E)
    (h_step_hyp_60558 : Fin p' → Fin n → E)
    (h : ∀ v : Fin n → E, (∀ i, ∑ a, lam i a * v a = 0) ↔ ∀ i, ∑ a, h_step_hyp_60558 i a * v a = 0) (w : Fin n → Ω) :
    (∀ i, ∑ a, lam i a • w a = 0) ↔ ∀ i, ∑ a, h_step_hyp_60558 i a • w a = 0 := by
  exact ⟨fun hw => ArtinGaloisNs24.sum_eq_zero_lem_64 lam h_step_hyp_60558 (fun v => (h v).1) w hw,
    fun hw => ArtinGaloisNs24.sum_eq_zero_lem_64 h_step_hyp_60558 lam (fun v => (h v).2) w hw⟩

end Corollaries.LogCotangent.ArtinGaloisNs2394
