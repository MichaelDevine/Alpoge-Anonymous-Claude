import Proofs.PolynomialRings.YArtinGaloisNs2734
import Proofs.PolynomialRings.YCoreArithmeticEq
import Proofs.ArtinGalois.MatrixLinearNs2212Mono

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.CoreArithmeticNs510.Y
open MvPolynomial Filter
open DynamicalSetting (ArtinGaloisStruct462)
open MatrixLinearNs2212 (CoreArithmeticNs930 U ArtinGaloisNs164 PolynomialRingsNs8)
open ArtinGaloisNs3042 (polyIdealPrimeDef)
open Fintype (card)

variable {ι K : Type} [Fintype ι] [Field K] [Algebra ArtinGaloisStruct462 K]
abbrev PolynomialRingsNs782 (ι : Type) := MvPolynomial ι ArtinGaloisStruct462

def CoreArithmeticNs3984 (G : ℕ → ℕ) (c k : ℕ) : ℕ := (U 30 ∘ G)^[k] c

theorem polynomial_rings_eq_lem_2372 (G : ℕ → ℕ) (c k : ℕ) : CoreArithmeticNs3984 G c (k + 1) = U 30 (G (CoreArithmeticNs3984 G c k)) := Function.iterate_succ_apply' _ _ _

def PolynomialRingsNs2168 (g : ℕ) (t : ι → K) : Set (PolynomialRingsNs782 ι) := {P | PolynomialRingsNs8 g P ∧ aeval t P = 0}

theorem mvpoly_poly_submodule_eq_zero_lem {g : ℕ} {t : ι → K} {P : PolynomialRingsNs782 ι} : P ∈ PolynomialRingsNs2168 g t ↔ PolynomialRingsNs8 g P ∧ aeval t P = 0 := Iff.rfl

theorem prime_iff_lem_52 {t : ι → K} {P : PolynomialRingsNs782 ι} : P ∈ polyIdealPrimeDef ArtinGaloisStruct462 t ↔ aeval t P = 0 := RingHom.mem_ker

theorem ideal_prime_le_lem (t : ι → K) : (polyIdealPrimeDef ArtinGaloisStruct462 t).IsPrime := RingHom.ker_isPrime _

theorem polynomial_rings_le_of_ideal_prime_lem_4 (p : Ideal (PolynomialRingsNs782 ι)) [p.IsPrime] : p.height ≤ (card ι : ℕ∞) := by
  have h := Ideal.height_le_ringKrullDim_of_isPrime (I := p)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, zero_add,
    Nat.card_eq_fintype_card] at h
  first
  | exact_mod_cast h
  | exact WithBot.coe_le_coe.mp h

theorem ideal_prime_le_lem_18 (h_step_hyp_45510 : MatrixLinearNs2212.IsMvpolyPolyIdealExistsPred58) {G : ℕ → ℕ} (hG : ∀ n, n ≤ G n) {t : ι → K} {m : ℕ} (hm : card ι ≤ m) {I : Ideal (PolynomialRingsNs782 ι)}
    (hI : ArtinGaloisNs164 (G m) I) (ht : I ≤ polyIdealPrimeDef ArtinGaloisStruct462 t) :
    ∃ q : Ideal (PolynomialRingsNs782 ι), q.IsPrime ∧ I ≤ q ∧ ArtinGaloisNs164 (U 30 (G m)) q ∧ q ≤ polyIdealPrimeDef ArtinGaloisStruct462 t := by
  haveI := ideal_prime_le_lem t
  obtain ⟨q, hq, hqt⟩ := Ideal.exists_minimalPrimes_le ht
  have hc : card ι + card Empty ≤ G m := by rw [Fintype.card_empty, add_zero]; exact hm.trans (hG m)
  exact ⟨q, hq.1.1, hq.1.2, ((h_step_hyp_45510 K ι Empty (G m) hc).2.1 I hI q hq).mono (MatrixLinearNs2212.core_arithmetic_le_lem_1444 (by omega) le_rfl), hqt⟩

theorem core_arithmetic_eq_lem_22208 (h_step_hyp_45510 : MatrixLinearNs2212.IsMvpolyPolyIdealExistsPred58) : UniformPoints2.Y.IsPolynomialRingsExistsPred142 := by
  intro K ι _ _ _ _ _ G h_measurable_hyp_90 hG t
  have : Countable ArtinGaloisStruct462 := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ ArtinGaloisStruct462).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  have h_le_hyp_4490 : ∀ k, card ι ≤ CoreArithmeticNs3984 G (card ι) k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [polynomial_rings_eq_lem_2372]; exact ih.trans ((hG _).trans (MatrixLinearNs2212.core_arithmetic_le_lem_1462 _ _))
  have card_le_lem_1152 : ∀ k : ℕ, (∃ n ≤ CoreArithmeticNs3984 G (card ι) k, ∃ ξ : ι → K, CoreArithmeticNs930 n ξ ∧ MatrixLinearNs2212.CoreArithmeticNs4008 (G n) (polyIdealPrimeDef ArtinGaloisStruct462 ξ) t) ∨
      ∃ p : Ideal (PolynomialRingsNs782 ι), p.IsPrime ∧ ArtinGaloisNs164 (CoreArithmeticNs3984 G (card ι) (k + 1)) p ∧ p ≤ polyIdealPrimeDef ArtinGaloisStruct462 t ∧ ((k : ℕ) : ℕ∞) ≤ p.height := by
    intro k
    induction k with
    | zero =>
      right
      obtain ⟨q, hq, -, h_step_hyp_25696, hqt⟩ := ideal_prime_le_lem_18 h_step_hyp_45510 hG (h_le_hyp_4490 0) (I := Ideal.span (PolynomialRingsNs2168 (G (CoreArithmeticNs3984 G (card ι) 0)) t))
        (MatrixLinearNs2212.ArtinGaloisNs164.convexMeasureDef_16 rfl fun P hP => (mvpoly_poly_submodule_eq_zero_lem.1 hP).1) (Ideal.span_le.2 fun P hP => prime_iff_lem_52.2 (mvpoly_poly_submodule_eq_zero_lem.1 hP).2)
      refine ⟨q, hq, ?_, hqt, by simp⟩
      rw [polynomial_rings_eq_lem_2372]; exact h_step_hyp_25696
    | succ k ih =>
      rcases ih with ⟨n, hn, h⟩ | ⟨p, hp, hpI, matrix_linear_exists_lem_288, hk⟩
      · refine Or.inl ⟨n, hn.trans ?_, h⟩
        rw [polynomial_rings_eq_lem_2372]; exact (hG _).trans (MatrixLinearNs2212.core_arithmetic_le_lem_1462 _ _)
      · haveI := hp
        by_cases hg : MatrixLinearNs2212.CoreArithmeticNs4008 (G (CoreArithmeticNs3984 G (card ι) (k + 1))) p t
        · obtain ⟨η, hη⟩ : ∃ η : ι → K, polyIdealPrimeDef ArtinGaloisStruct462 η = p := gen ArtinGaloisStruct462 K p
          refine Or.inl ⟨CoreArithmeticNs3984 G (card ι) (k + 1), le_rfl, η, And.intro (h_le_hyp_4490 _) (by rw [hη]; exact hpI), ?_⟩
          show MatrixLinearNs2212.CoreArithmeticNs4008 _ (polyIdealPrimeDef ArtinGaloisStruct462 η) t
          rw [hη]; exact hg
        · obtain ⟨P, hP, h_step_hyp_29500, hPp⟩ : ∃ P : PolynomialRingsNs782 ι, PolynomialRingsNs8 (G (CoreArithmeticNs3984 G (card ι) (k + 1))) P ∧ aeval t P = 0 ∧ P ∉ p := by
            by_contra hc
            push_neg at hc
            exact hg (And.intro matrix_linear_exists_lem_288 fun P hP h0 => hc P hP h0)
          have hp' : p = Ideal.span {P ∈ p | PolynomialRingsNs8 (CoreArithmeticNs3984 G (card ι) (k + 1)) P} := hpI
          have hI : ArtinGaloisNs164 (G (CoreArithmeticNs3984 G (card ι) (k + 1))) (p ⊔ Ideal.span (PolynomialRingsNs2168 (G (CoreArithmeticNs3984 G (card ι) (k + 1))) t)) :=
            MatrixLinearNs2212.ArtinGaloisNs164.convexMeasureDef_16 ((congrArg (· ⊔ Ideal.span (PolynomialRingsNs2168 (G (CoreArithmeticNs3984 G (card ι) (k + 1))) t)) hp').trans
              (Ideal.span_union _ _).symm) (by
                rintro Q (hQ | hQ)
                · exact hQ.2.mono (hG _)
                · exact (mvpoly_poly_submodule_eq_zero_lem.1 hQ).1)
          obtain ⟨q, hq, hIq, h_step_hyp_25696, hqt⟩ := ideal_prime_le_lem_18 h_step_hyp_45510 hG (h_le_hyp_4490 (k + 1)) hI
            (sup_le matrix_linear_exists_lem_288 (Ideal.span_le.2 fun Q hQ => prime_iff_lem_52.2 (mvpoly_poly_submodule_eq_zero_lem.1 hQ).2))
          haveI := hq
          have hlt : p < q := lt_of_le_of_ne (le_sup_left.trans hIq) fun e =>
            hPp (by rw [e]; exact hIq (Ideal.mem_sup_right (Ideal.subset_span (mvpoly_poly_submodule_eq_zero_lem.2 ⟨hP, h_step_hyp_29500⟩))))
          have hh := Ideal.height_add_one_le_of_lt_of_isPrime hlt
          refine Or.inr ⟨q, hq, ?_, hqt, ?_⟩
          · rw [polynomial_rings_eq_lem_2372]; exact h_step_hyp_25696
          · push_cast
            exact (add_le_add hk (le_refl 1)).trans hh
  rcases card_le_lem_1152 (card ι + 1) with ⟨n, hn, h⟩ | ⟨p, hp, -, -, hk⟩
  · exact ⟨n, hn, h⟩
  · haveI := hp
    exact absurd (hk.trans (polynomial_rings_le_of_ideal_prime_lem_4 p)) (by norm_cast <;> omega)

end UniformPoints2.CoreArithmeticNs510.Y
