import Mathlib
import Proofs.PolynomialRings.UMatrixLinear486
import Proofs.PolynomialRings.PolynomialRingsNs1888PolynomialRingsNs1076
import Proofs.CoreArithmetic.CoreArithmeticEqPart16
import Proofs.MatrixLinear.FIdealIffMvpoly
import Proofs.PolynomialRings.FClosureMvpolyPolyEq
import Proofs.PolynomialRings.FPolynomialRingsIff
import Proofs.CoreArithmetic.FCoreArithmeticSubset
import Proofs.MatrixLinear.FRelationsMvpolyPoly630
import Proofs.PolynomialRings.PolynomialRingsEqPart7
import Proofs.PolynomialRings.FInj86
import Proofs.MatrixLinear.FMvpolyPolyEqPart3

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.U.CoreArithmeticNs16
open PureShimura MvPolynomial Function

section
variable {D E : PureShimura.PolynomialRingsNs280} {j : ℕ} (e : Fin j × Fin D.n ≃ Fin E.n)

def polynomialRingsDef_954 (i : Fin j) (z : IsPolynomialRingsEqPred490 E.n ℝ) : IsPolynomialRingsEqPred490 D.n ℝ := fun a => z (e (i, a))

theorem polynomial_rings_eq_lem_268 (z : IsPolynomialRingsEqPred490 E.n ℝ) : PureShimuraBounds.U.matrixLinearDef_486 e (fun i => polynomialRingsDef_954 e i z) = z := by
  funext k
  simp [PureShimuraBounds.U.matrixLinearDef_486, polynomialRingsDef_954]

theorem polynomial_rings_iff_lem_10 (p : Fin j → IsPolynomialRingsEqPred490 D.n ℝ) (i : Fin j) : polynomialRingsDef_954 e i (PureShimuraBounds.U.matrixLinearDef_486 e p) = p i := by
  funext a
  simp [PureShimuraBounds.U.matrixLinearDef_486, polynomialRingsDef_954]

theorem matrix_linear_eventually_of_ideal_lem (tensorPower : PureShimuraBounds.U.PolynomialRingsNs922 e) (z : IsPolynomialRingsEqPred490 E.n ℝ) : z ∈ E.X ↔ ∀ i, polynomialRingsDef_954 e i z ∈ D.X := by
  conv_lhs => rw [← polynomial_rings_eq_lem_268 e z]
  exact tensorPower.2.1 _

theorem prod_eq_lem_472 {κ : Type} (f : Fin j → κ → ℂ) (c d : Fin j → κ) (i : Fin j) :
    (∏ l, f l (c l)) * ∏ l, f l (d l) = (∏ l, f l (update c i (d i) l)) * ∏ l, f l (update d i (c i) l) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases h : l = i
  · subst h
    simp [mul_comm]
  · simp [update_of_ne h]

theorem polynomial_rings_prop_lem_1614 (tensorPower : PureShimuraBounds.U.PolynomialRingsNs922 e) {κ : Type} [Fintype κ] (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ))
    (m : MatrixLinearNs2372.F.ArtinGaloisNs80 D.X θ 𝒯) : ∃ h_step_hyp_59978 : Finset (Finset (Fin j → κ)), MatrixLinearNs2372.F.ArtinGaloisNs80 E.X (PureShimuraBounds.U.sumDef_8 e θ) h_step_hyp_59978 := by
  classical
  refine ⟨(Fintype.piFinset fun _ : Fin j => 𝒯).image Fintype.piFinset, ?_, ?_, ?_⟩
  · intro z hz h0
    have h := (matrix_linear_eventually_of_ideal_lem e tensorPower z).1 hz
    have hc : ∀ i, ∃ t, θ (polynomialRingsDef_954 e i z) t ≠ 0 := fun i => Function.ne_iff.1 (m.ne _ (h i))
    choose c hc using hc
    have h1 : (∏ i, θ (polynomialRingsDef_954 e i z) (c i)) = 0 := congrFun h0 c
    exact Finset.prod_ne_zero_iff.2 (fun i _ => hc i) h1
  · intro z hz
    have h := (matrix_linear_eventually_of_ideal_lem e tensorPower z).1 hz
    choose T hT hT' using fun i => m.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ (h i)
    refine ⟨Fintype.piFinset T, Finset.mem_image.2 ⟨T, Fintype.mem_piFinset.2 hT, rfl⟩, ?_⟩
    refine Finset.prod_ne_zero_iff.2 fun c hc => ?_
    show (∏ i, θ (polynomialRingsDef_954 e i z) (c i)) ≠ 0
    exact Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.1 (hT' i) _ (Fintype.mem_piFinset.1 hc i)
  · rintro x hx0 ⟨T', h_scheme_eq_hyp_4, h_eq_hyp_9052⟩ hrel
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 h_scheme_eq_hyp_4
    have hT := Fintype.mem_piFinset.1 hT
    obtain ⟨c0, hc0, h_norm_hyp_100⟩ : ∃ c0 : Fin j → κ, x c0 ≠ 0 ∧
        ∀ i, ∃ S ∈ 𝒯, ∏ t ∈ S, x (update c0 i t) ≠ 0 := by
      by_cases hE : ∃ l, T l = ∅
      · obtain ⟨l, hl⟩ := hE
        obtain ⟨c0, hc0⟩ := Function.ne_iff.1 hx0
        have hemp : (∅ : Finset κ) ∈ 𝒯 := by
          rw [← hl]
          exact hT l
        exact ⟨c0, hc0, fun _ => ⟨∅, hemp, by simp⟩⟩
      · push_neg at hE
        have coeff_ne_zero_of_val_lem : ∀ l, (T l).Nonempty := fun l => by simpa [Finset.nonempty_iff_ne_empty] using hE l
        have hmem : ∀ c ∈ Fintype.piFinset T, x c ≠ 0 := fun c hc => Finset.prod_ne_zero_iff.1 h_eq_hyp_9052 c hc
        refine ⟨fun l => (coeff_ne_zero_of_val_lem l).choose, hmem _ (Fintype.mem_piFinset.2 fun l => (coeff_ne_zero_of_val_lem l).choose_spec),
          fun i => ⟨T i, hT i, Finset.prod_ne_zero_iff.2 fun t ht => hmem _ (Fintype.mem_piFinset.2 fun l => ?_)⟩⟩
        by_cases h : l = i
        · subst h
          simpa using ht
        · rw [update_of_ne h]
          exact (coeff_ne_zero_of_val_lem l).choose_spec
    have artin_galois_exists_lem_240 : ∀ c d : Fin j → κ, ∀ i, x c * x d = x (update c i (d i)) * x (update d i (c i)) := by
      intro c d i
      have h := hrel (1 + 1) (X c * X d - X (update c i (d i)) * X (update d i (c i)))
        (((isHomogeneous_X ℂ c).mul (isHomogeneous_X ℂ d)).sub
          ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))) (fun τ _ => by
          simp only [eval_sub, eval_mul, eval_X]
          exact sub_eq_zero.2 (prod_eq_lem_472 (fun l => θ (polynomialRingsDef_954 e l τ)) c d i))
      simp only [eval_sub, eval_mul, eval_X] at h
      exact sub_eq_zero.1 h
    have dec : ∀ c : Fin j → κ, ∀ s : Finset (Fin j), x c * x c0 ^ s.card =
        x (fun l => if l ∈ s then c0 l else c l) * ∏ i ∈ s, x (update c0 i (c i)) := by
      intro c s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.card_insert_of_notMem hi, pow_succ, ← mul_assoc, ih, Finset.prod_insert hi]
        have h := artin_galois_exists_lem_240 (fun l => if l ∈ s then c0 l else c l) c0 i
        have h1 : update (fun l => if l ∈ s then c0 l else c l) i (c0 i) =
            fun l => if l ∈ insert i s then c0 l else c l := by
          funext l
          by_cases hl : l = i
          · subst hl
            simp
          · simp [update_of_ne hl, Finset.mem_insert, hl]
        rw [h1] at h
        simp only [hi, ↓reduceIte] at h
        linear_combination (∏ i ∈ s, x (update c0 i (c i))) * h
    have h_step_hyp_10170 : ∀ i (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ τ ∈ D.X, eval (θ τ) P = 0) →
        eval (fun t => x (update c0 i t)) P = 0 := by
      intro i k P hP hV
      have h := hrel k (rename (fun t => update c0 i t) P) hP.rename_isHomogeneous (fun τ hτ => by
        have hs := (matrix_linear_eventually_of_ideal_lem e tensorPower τ).1 hτ
        rw [eval_rename]
        have h3 : (PureShimuraBounds.U.sumDef_8 e θ τ ∘ fun t => update c0 i t) =
            fun t => (∏ l ∈ Finset.univ.erase i, θ (polynomialRingsDef_954 e l τ) (c0 l)) * θ (polynomialRingsDef_954 e i τ) t := by
          funext t
          show (∏ l, θ (polynomialRingsDef_954 e l τ) (update c0 i t l)) = _
          rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), update_self,
            Finset.prod_congr rfl fun l hl => by rw [update_of_ne (Finset.ne_of_mem_erase hl)]]
        rw [h3, CoreArithmeticNs1418.U.PolynomialRingsNs1888.tensorLiouvilleDef_6 hP, hV _ (hs i), mul_zero])
      rw [eval_rename] at h
      exact h
    have h_step_hyp_58280 : ∀ i, (fun t => x (update c0 i t)) ≠ 0 := fun i h => hc0 (by
      have := congrFun h (c0 i)
      simpa using this)
    choose τ hτ coreArithmeticDef_1500 using fun i => m.image _ (h_step_hyp_58280 i) (h_norm_hyp_100 i) (h_step_hyp_10170 i)
    choose s hs0 hs using fun i => show ∃ s : ℂ, s ≠ 0 ∧ (fun t => x (update c0 i t)) = s • θ (τ i) from coreArithmeticDef_1500 i
    refine ⟨PureShimuraBounds.U.matrixLinearDef_486 e τ, (tensorPower.2.1 τ).2 hτ, ?_⟩
    show ∃ s : ℂ, s ≠ 0 ∧ x = s • PureShimuraBounds.U.sumDef_8 e θ (PureShimuraBounds.U.matrixLinearDef_486 e τ)
    refine ⟨x c0 * (x c0 ^ j)⁻¹ * ∏ i, s i,
      mul_ne_zero (mul_ne_zero hc0 (inv_ne_zero (pow_ne_zero _ hc0))) (Finset.prod_ne_zero_iff.2 fun i _ => hs0 i), ?_⟩
    funext c
    have hd := dec c Finset.univ
    simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin] at hd
    have hu : ∏ i, x (update c0 i (c i)) = (∏ i, s i) * ∏ i, θ (τ i) (c i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have := congrFun (hs i) (c i)
      simpa using this
    rw [Pi.smul_apply, smul_eq_mul]
    show x c = _ * ∏ i, θ (polynomialRingsDef_954 e i (PureShimuraBounds.U.matrixLinearDef_486 e τ)) (c i)
    simp only [polynomial_rings_iff_lem_10]
    rw [← mul_inv_cancel_right₀ (pow_ne_zero j hc0) (x c), hd, hu]
    ring

end

theorem abelian_heights_exists_lem_14 : PureShimuraBounds.U.PolynomialRingsNs1888 := by
  intro D E j e C tensorPower W K hK h_le_hyp_14488 hW
  have hM := (C.base 3 (by norm_num) (by norm_num)).1.model
  obtain ⟨h_step_hyp_59978, hM'⟩ := polynomial_rings_prop_lem_1614 e tensorPower (C.θ 3) (C.𝒯 3) hM
  have linear_recurrence_eq_lem_486 := MatrixLinearNs2372.F.artin_galois_eq_lem_4496 MatrixLinearNs2372.F.core_arithmetic_eq_lem_14016
  have tensorKronecker := MatrixLinearNs2372.F.polynomial_rings_eq_lem_5948 linear_recurrence_eq_lem_486 MatrixLinearNs2372.F.artin_galois_eq_lem_3040
  have p2 := MatrixLinearNs2372.F.matrix_linear_eq_lem_11892 linear_recurrence_eq_lem_486 MatrixLinearNs2372.F.artin_galois_eq_lem_3040 tensorKronecker MatrixLinearNs2372.F.core_arithmetic_eq_lem_10318 (MatrixLinearNs2372.F.polynomial_rings_eq_lem_3976 MatrixLinearNs2372.F.polynomial_rings_eq_lem_770)
  have n1 := (MatrixLinearNs2372.F.core_arithmetic_eq_lem_21844 _ _ _ (tensorKronecker _ _ _ _ _ hM).1).2.2.2.2
  have polynomial_rings_not_lem_24 := (MatrixLinearNs2372.F.core_arithmetic_eq_lem_21844 _ _ _ (tensorKronecker _ _ _ _ _ hM').1).2.2.2
  have H : CoreArithmeticNs1418.U.PolynomialRingsNs1888.PolynomialRingsNs2228 D.X (C.θ 3) E.X (PureShimuraBounds.U.sumDef_8 e (C.θ 3)) (MatrixLinearNs2372.F.Subvariety D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 (C.θ 3)))
      (MatrixLinearNs2372.F.dim D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 (C.θ 3))) (MatrixLinearNs2372.F.Subvariety E.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 (PureShimuraBounds.U.sumDef_8 e (C.θ 3))))
      (MatrixLinearNs2372.F.dim E.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 (PureShimuraBounds.U.sumDef_8 e (C.θ 3)))) (PureShimuraBounds.U.matrixLinearDef_486 e) id := by
    refine ⟨fun W K a b => ((p2 _ _ _ _ _ hM).1 W K a b).imp fun p c => ⟨c.1, fun τ h => (c.2 h).2⟩,
      fun W a => ⟨a.2.1, a.1⟩, fun W d a b => ?_, hM.ne, (MatrixLinearNs2372.F.artin_galois_eq_lem_3040 _ _ _ _ _ hM').1,
      fun W W' a => (polynomial_rings_not_lem_24.2 W a).2 W', fun τ h => ⟨(tensorPower.2.1 τ).2 h, fun c => ?_⟩, Function.surjective_id⟩
    · have h := (n1 W a).1.1
      rw [b] at h
      obtain ⟨c, c1, c2⟩ := h
      exact ⟨c (Fin.last d).castSucc, (c2 _).1, lt_of_lt_of_le (c1 (Fin.castSucc_lt_last _)) (c2 _).2,
        (n1 _ (c2 _).1).1.2 ⟨c ∘ Fin.castSucc, c1.comp Fin.strictMono_castSucc, fun i =>
          ⟨(c2 _).1, c1.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))⟩⟩⟩
    · show (∏ i, C.θ 3 (polynomialRingsDef_954 e i (PureShimuraBounds.U.matrixLinearDef_486 e τ)) (c i)) = _
      simp only [polynomial_rings_iff_lem_10, id]
  obtain ⟨p, h1, h2, Y, h3, h4⟩ := H.ideal_exists_of_prime_lem hW K
  exact ⟨p, h1, h2, h4.trans (polynomial_rings_not_lem_24.1 _ _ h3)⟩

end PureShimuraBounds.U.CoreArithmeticNs16
