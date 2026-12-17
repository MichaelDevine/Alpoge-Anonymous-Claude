import Proofs.Derivation.DerivationMvpolyLaurentEq2
import Proofs.MvPolynomial.MvpolyLaurentMatrixEq2

noncomputable section

open MvPolynomial Matrix
open scoped LaurentSeries
open HahnSeries (single)

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.MvpolyLaurentNs14
open AuxNs3968

variable {R : Type} [CommRing R]

private lemma coeff_eq_of_laurent_lem (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    Ring.choose_one_right, zsmul_eq_mul]

private lemma coeff_eq_zero_of_laurent_lem_7 {x y : R⸨X⸩} (hx : ∀ m < 0, x.coeff m = 0)
    (hy : ∀ m < 0, y.coeff m = 0) : ∀ m < 0, (x * y).coeff m = 0 := by
  intro m hm
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun aux_sym_9412 hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : aux_sym_9412.1 < 0
  · rw [hx _ h, zero_mul]
  · rw [hy aux_sym_9412.2 (by omega), mul_zero]

private lemma coeff_eq_lem_89 {x y : R⸨X⸩} (hx : ∀ m < 0, x.coeff m = 0)
    (hy : ∀ m < 0, y.coeff m = 0) : (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  rw [HahnSeries.coeff_mul, Finset.sum_eq_single ((0 : ℤ), (0 : ℤ))]
  · intro aux_sym_9412 hij aux_sym_8036
    rw [Finset.mem_antidiagonal] at hij
    by_cases h : aux_sym_9412.1 < 0
    · rw [hx _ h, zero_mul]
    · by_cases h' : aux_sym_9412.2 < 0
      · rw [hy _ h', mul_zero]
      · exact absurd (Prod.ext (by omega) (by omega)) aux_sym_8036
  · intro h
    by_cases hx0 : x.coeff 0 = 0
    · rw [hx0, zero_mul]
    by_cases hy0 : y.coeff 0 = 0
    · rw [hy0, mul_zero]
    exact absurd (Finset.mem_antidiagonal.mpr (by simp [hx0, hy0])) h

private def aux_decl_402 {R' : Type} [CommRing R'] (φ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map φ
  map_one' := by
    ext n
    rw [HahnSeries.map_coeff]
    by_cases hn : n = 0 <;> simp [hn, HahnSeries.coeff_one]
  map_mul' x y := by
    have e : ∀ z : R⸨X⸩, z.map φ = z.map (φ : R →ₙ+* R') := fun z => by ext; rfl
    rw [e (x * y), e x, e y]
    exact HahnSeries.map_mul _
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private lemma coeff_eq_of_laurent_ring_hom_lem_5 {R' : Type} [CommRing R'] (φ : R →+* R') (y : R⸨X⸩) (n : ℤ) :
    (aux_decl_402 φ y).coeff n = φ (y.coeff n) := rfl

private lemma eq_of_laurent_ring_hom_lem_3 {R' : Type} [CommRing R'] (φ : R →+* R') (y : R⸨X⸩) :
    y.map φ = aux_decl_402 φ y := rfl

private lemma laurent_eq_of_ring_hom_lem_3 {R' : Type} [CommRing R'] (φ : R →+* R') (y : R⸨X⸩) :
    LaurentSeries.derivative R' (aux_decl_402 φ y) = aux_decl_402 φ (LaurentSeries.derivative R y) := by
  ext n
  rw [coeff_eq_of_laurent_lem, coeff_eq_of_laurent_ring_hom_lem_5, coeff_eq_of_laurent_ring_hom_lem_5, coeff_eq_of_laurent_lem, map_mul, map_intCast]

private lemma aeval_eq_of_mvpoly_laurent_lem_3 {R' : Type} [CommRing R'] (φ : R →+* R') {σ : Type}
    (v : σ → R⸨X⸩) (P : MvPolynomial σ R) :
    aeval (fun i => aux_decl_402 φ (v i)) (map φ P) = aux_decl_402 φ (aeval v P) := by
  rw [aeval_def, aeval_def, eval₂_map, eval₂_comp_left]
  congr 1
  ext r n
  rw [RingHom.comp_apply, RingHom.comp_apply, coeff_eq_of_laurent_ring_hom_lem_5, AuxNs3968.laurent_alg_hom_eq_lem_28,
    AuxNs3968.laurent_alg_hom_eq_lem_28, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

theorem of_laurent_ring_hom_lem_5 {G : AuxNs781 R} {x : Fin 3 → R} {X : Fin 3 → R⸨X⸩} {ρ : R⸨X⸩} (h : laurentDef_15 G x X ρ)
    (R' : Type) [CommRing R'] (φ : R →+* R') :
    laurentDef_15 (map φ G) (φ ∘ x) (fun i => (X i).map φ) (ρ.map φ) := by
  obtain ⟨h0, hc, hρ, hu, h_step_9400⟩ := h
  have e : ∀ y : R⸨X⸩, y.map φ = aux_decl_402 φ y := eq_of_laurent_ring_hom_lem_3 φ
  refine ⟨?_, fun i => ⟨by simp [(hc i).1], fun n hn => by simp [(hc i).2 n hn]⟩,
    fun n hn => by simp [hρ n hn], by simpa using hu.map φ, ?_⟩
  · simp only [e]
    rw [aeval_eq_of_mvpoly_laurent_lem_3, h0, map_zero]
  · have hg : ∀ j, aux_sym_5438 (map φ G) (fun i => aux_decl_402 φ (X i)) j = aux_decl_402 φ (aux_sym_5438 G X j) := by
      intro j
      simp only [aux_sym_5438, pderiv_map]
      exact aeval_eq_of_mvpoly_laurent_lem_3 φ X _
    have hd : ∀ i, LaurentSeries.derivative R' (aux_decl_402 φ (X i)) =
        aux_decl_402 φ (LaurentSeries.derivative R (X i)) := fun i => laurent_eq_of_ring_hom_lem_3 φ (X i)
    simp only [e]
    funext j
    have hj := congrArg (aux_decl_402 φ) (congrFun h_step_9400 j)
    fin_cases j <;> simpa [cross_apply, hg, hd, map_sub, map_mul] using hj

private lemma aeval_eq_of_mvpoly_alg_hom_lem_16 {σ : Type} (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) (v : σ → R⸨X⸩) (P : MvPolynomial σ R) :
    Φ (aeval v P) = aeval (fun i => Φ (v i)) P := by
  rw [aeval_def, aeval_def, ← AlgHom.coe_toRingHom, eval₂_comp_left]
  congr 1
  ext r
  simp

theorem laurent_alg_hom_eq_lem_24 {G : AuxNs781 R} {x : Fin 3 → R} {X : Fin 3 → R⸨X⸩} {ρ : R⸨X⸩}
    (h : laurentDef_15 G x X ρ) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : auxDef_8378 μ Φ) :
    (aux_decl_46 X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = aux_decl_46 (Φ ∘ X) ∧
      ∃ ρ', laurentDef_15 G x (Φ ∘ X) ρ' ∧ ρ'.coeff 0 = μ * ρ.coeff 0 := by
  obtain ⟨h0, hc, hρ, hu, h_step_9400⟩ := h
  have h_step_6692 : ∀ y : R⸨X⸩, (∀ m < 0, y.coeff m = 0) →
      (∀ m < 0, (Φ y).coeff m = 0) ∧ (Φ y).coeff 0 = y.coeff 0 := by
    intro y hy
    obtain ⟨h1, h2⟩ := hΦ 0 y hy
    exact ⟨h1, by rw [h2]; simp⟩
  refine ⟨MvpolyLaurentNs15.laurent_alg_hom_eq_of_coeff_lem_2 X Φ fun i => (h_step_6692 _ (hc i).2).2, ?_⟩
  set t := Φ (single 1 1) with ht
  have aux_sym_799 := hΦ 1 (single 1 1) (fun m hm => by rw [HahnSeries.coeff_single_of_ne (by omega)])
  have hdt : ∀ m < 0, (LaurentSeries.derivative R t).coeff m = 0 := fun m hm => by
    rw [coeff_eq_of_laurent_lem, aux_sym_799.1 (m + 1) (by omega), mul_zero]
  have h_step_25103 : (LaurentSeries.derivative R t).coeff 0 = μ := by
    rw [coeff_eq_of_laurent_lem, zero_add, aux_sym_799.2]
    simp
  obtain ⟨h_step_36804, h_step_18911⟩ := h_step_6692 ρ hρ
  have aux_sym_1515 : (Φ ρ * LaurentSeries.derivative R t).coeff 0 = μ * ρ.coeff 0 := by
    rw [coeff_eq_lem_89 h_step_36804 hdt, h_step_18911, h_step_25103, mul_comm]
  have hg : ∀ j, aux_sym_5438 G (Φ ∘ X) j = Φ (aux_sym_5438 G X j) := fun j => by
    simp only [aux_sym_5438]
    exact (aeval_eq_of_mvpoly_alg_hom_lem_16 (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) X _).symm
  have hd : ∀ i, LaurentSeries.derivative R (Φ (X i)) =
      Φ (LaurentSeries.derivative R (X i)) * LaurentSeries.derivative R t := fun i =>
    aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs1996.DerivationMvpolyNs41.laurent_of_alg_hom_lem hΦ (X i)
  refine ⟨Φ ρ * LaurentSeries.derivative R t, ⟨?_, fun i => ⟨?_, ?_⟩,
    coeff_eq_zero_of_laurent_lem_7 h_step_36804 hdt, ?_, ?_⟩, aux_sym_1515⟩
  · have := aeval_eq_of_mvpoly_alg_hom_lem_16 (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) X G
    rw [h0, map_zero] at this
    exact this.symm
  · exact (h_step_6692 _ (hc i).2).2.trans (hc i).1
  · exact (h_step_6692 _ (hc i).2).1
  · rw [aux_sym_1515]
    exact μ.isUnit.mul hu
  · funext j
    have hj := congrArg Φ (congrFun h_step_9400 j)
    fin_cases j <;>
    · simp only [cross_apply, Pi.smul_apply, smul_eq_mul, hg, hd, Function.comp_apply] at hj ⊢
      simp only [map_sub, map_mul, Fin.reduceFinMk, Matrix.cons_val, Fin.isValue] at hj ⊢
      linear_combination LaurentSeries.derivative R t * hj

end aux_sym_5167.aux_sym_7962.AuxNs1513.MvpolyLaurentNs14
