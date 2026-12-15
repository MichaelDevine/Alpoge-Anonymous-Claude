import Proofs.CoreArithmetic.CoreArithmeticNs1486MatrixLinearLe
import Proofs.ArtinGalois.CoreArithmeticNs3740LogCardExists

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.CoreArithmeticNs1486
open Matrix NumberField Finset
open W (coreArithmeticDef_224 IsMatrixPrimeNormExistsPred4)
open PolynomialRingsNs606 (IsSumExistsPred4)
variable {D D' : PolynomialRingsNs280} {i : ArtinGaloisNs846 D D'} {c q c₁ C C' q₁ : ℕ} {s : CoreArithmeticNs1540 i c q} {τ : CoreArithmeticNs1994 s}
set_option maxHeartbeats 800000 in
def IsMvpolyPolyCardExistsPred10 {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def coreArithmeticDef_1958 {X : Prop} {α β : Type} {γ : β → Type} {P : α → ∀ b, γ b → Prop} (_ : X → ∃ a b c, P a b c) := P
def IsCoreArithmeticEqPred2918 [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.Sized2 PolynomialRingsNs280] (S : WittSubspaceNs1120) : Prop := ∀ D D' : PolynomialRingsNs280, CoreArithmeticNs3740.ArtinGaloisNs72 D → PureShimuraBounds.T.WittSubspaceNs304 ((PureShimuraBounds.T.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D')) (PureShimuraBounds.T.convex_measure_le_lem_54 8) PureShimuraBounds.T.CoreArithmeticNs3798 fun c₁ : ℕ =>
  ∀ mvpolyPolyDef_574 r z, coreArithmeticDef_1958 (fun h : CoreArithmeticNs3740.IsLogCardExistsPred10 S ∧ CoreArithmeticNs3740.ArtinGaloisNs72 D => h.1 D h.2 c₁) mvpolyPolyDef_574 r z → PureShimuraBounds.T.WittSubspaceNs304 ((PureShimuraBounds.T.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D')) (PureShimuraBounds.T.convex_measure_le_lem_54 8) PureShimuraBounds.T.CoreArithmeticNs3798 fun n : ℕ =>
    ∀ j : ℕ, PureShimuraBounds.T.WittSubspaceNs304 ((((PureShimuraBounds.T.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D')).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 mvpolyPolyDef_574)).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 j)) (PureShimuraBounds.T.convex_measure_le_lem_54 8) PureShimuraBounds.T.CoreArithmeticNs3798
      (IsMvpolyPolyCardExistsPred10 fun h : IsMvpolyPolyCardExistsPred10 (fun h : PolynomialRingsNs606.IsPolynomialRingsLePred174 ∧ CoreArithmeticNs3740.ArtinGaloisNs72 D => h.1 D D' h.2) n => h j)
theorem core_arithmetic_eq_lem_22454 [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.Sized2 PolynomialRingsNs280] [CombinatoricsGraphNs140] : ∀ S, T.IsArtinGaloisExistsPred562 → T.IsCoreArithmeticExistsPred42 → T.IsFinrankExistsPred100 → MatrixLinearStruct202 → T.IsAbsProdExistsPred10 → IsLogCardLePred2 → T.IsMatrixLinearMemPred56 → T.IsMatrixLinearExistsPred246 → T.IsMatrixLinearEventuallyPred32 → T.IsCardLePred102 → IsCoreArithmeticEqPred2918 S := by
  intro S mvpoly_poly_ideal_mem_lem_34 h_step_hyp_31318 core_arithmetic_eq_lem_6578 tac_step_26 combinatorics_graph_eq_lem_610 set det_eq_lem_142 core_arithmetic_eq_lem_25080 mvpoly_poly_ideal_mem_lem_2 artin_galois_exists_lem_586 D D' cr
  have h_step_hyp_36044 : W.IsPolynomialRingsNeZeroPred D := let ⟨_, _, _, _, _, _, _, _, h⟩ := cr; h.cut.matrix_linear_eq_lem_14106.1
  obtain ⟨a₁, mvpoly_poly_ideal_mem_lem_34⟩ := mvpoly_poly_ideal_mem_lem_34 D D' h_step_hyp_36044
  obtain ⟨a₂, h_step_hyp_31318⟩ := h_step_hyp_31318 D D'
  obtain ⟨a₃, det_eq_lem_142⟩ := det_eq_lem_142 D D'
  obtain ⟨c, hc⟩ : ∃ c, c = a₁ + a₂ + a₃ := ⟨_, rfl⟩
  have h_eq_hyp_4090 := PureShimuraBounds.T.ArtinGaloisNs1958.polynomial_rings_prop_lem_664 hc.le
  obtain ⟨n, LinearRecurrenceNs138, mvpoly_poly_ideal_mem_lem_34⟩ := mvpoly_poly_ideal_mem_lem_34 c (by omega) (20 * c ^ 6)
  obtain ⟨CoreArithmeticNs3552, h_step_hyp_31318⟩ := h_step_hyp_31318 c (by omega)
  obtain ⟨C₃, det_eq_lem_142⟩ := det_eq_lem_142 c (by omega)
  obtain ⟨c₁, b₁, core_arithmetic_eq_lem_6578⟩ := core_arithmetic_eq_lem_6578 D D' c n
  obtain ⟨b₂, core_arithmetic_eq_lem_25080⟩ := core_arithmetic_eq_lem_25080 C₃ c c₁
  obtain ⟨b₃, mvpoly_poly_ideal_mem_lem_2⟩ := mvpoly_poly_ideal_mem_lem_2 c c₁
  obtain ⟨C', core_arithmetic_eq_lem_6578⟩ := core_arithmetic_eq_lem_6578 (b₁ + b₂ + b₃) (by omega)
  obtain ⟨k₁, core_arithmetic_eq_lem_25080⟩ := core_arithmetic_eq_lem_25080 (b₁ + b₂ + b₃) C' (by omega)
  obtain ⟨k₂, mvpoly_poly_ideal_mem_lem_2⟩ := mvpoly_poly_ideal_mem_lem_2 (b₁ + b₂ + b₃) C' (by omega)
  obtain ⟨matrix_deriv_coeff_eq_lem, combinatorics_graph_eq_lem_610⟩ := combinatorics_graph_eq_lem_610 c₁
  have h_step_hyp_31138 : PureShimuraBounds.T.ArtinGaloisNs1958 ((PureShimuraBounds.T.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D')) (PureShimuraBounds.T.CoreArithmeticNs3798 c) (Nat.mul (Nat.pow 1000 1) (PureShimuraBounds.T.convex_measure_le_lem_54 7)) := inferInstance
  have h_step_hyp_54032 : PureShimuraBounds.T.ArtinGaloisNs1958 ((PureShimuraBounds.T.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D')) (PureShimuraBounds.T.CoreArithmeticNs3798 n) (Nat.mul (Nat.pow 1000 2) (PureShimuraBounds.T.convex_measure_le_lem_54 7)) := inferInstance
  have h_step_hyp_49802 : PureShimuraBounds.T.ArtinGaloisNs1958 ((PureShimuraBounds.T.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D')) (PureShimuraBounds.T.CoreArithmeticNs3798 LinearRecurrenceNs138) (Nat.mul (Nat.pow 1000 3) (PureShimuraBounds.T.convex_measure_le_lem_54 7)) := inferInstance
  have h_step_hyp_38922 : PureShimuraBounds.T.ArtinGaloisNs1958 ((PureShimuraBounds.T.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D')) (PureShimuraBounds.T.CoreArithmeticNs3798 CoreArithmeticNs3552) (Nat.mul (Nat.pow 1000 4) (PureShimuraBounds.T.convex_measure_le_lem_54 7)) := inferInstance
  have h_step_hyp_27322 : PureShimuraBounds.T.ArtinGaloisNs1958 ((PureShimuraBounds.T.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D')) (PureShimuraBounds.T.CoreArithmeticNs3798 C₃) (Nat.mul (Nat.pow 1000 5) (PureShimuraBounds.T.convex_measure_le_lem_54 7)) := inferInstance
  have h_step_hyp_39836 : PureShimuraBounds.T.ArtinGaloisNs1958 ((PureShimuraBounds.T.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D')) (PureShimuraBounds.T.CoreArithmeticNs3798 c₁) (Nat.mul (Nat.pow 1000 6) (PureShimuraBounds.T.convex_measure_le_lem_54 7)) := inferInstance
  have h_step_hyp_32812 : PureShimuraBounds.T.ArtinGaloisNs1958 ((PureShimuraBounds.T.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D')) (PureShimuraBounds.T.CoreArithmeticNs3798 b₁) (Nat.mul (Nat.pow 1000 7) (PureShimuraBounds.T.convex_measure_le_lem_54 7)) := inferInstance
  have h_step_hyp_49564 : PureShimuraBounds.T.ArtinGaloisNs1958 ((PureShimuraBounds.T.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D')) (PureShimuraBounds.T.CoreArithmeticNs3798 b₂) (Nat.mul (Nat.pow 1000 8) (PureShimuraBounds.T.convex_measure_le_lem_54 7)) := inferInstance
  have h_step_hyp_47914 : PureShimuraBounds.T.ArtinGaloisNs1958 ((PureShimuraBounds.T.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D')) (PureShimuraBounds.T.CoreArithmeticNs3798 b₃) (Nat.mul (Nat.pow 1000 9) (PureShimuraBounds.T.convex_measure_le_lem_54 7)) := inferInstance
  have h_step_hyp_52492 : PureShimuraBounds.T.ArtinGaloisNs1958 ((PureShimuraBounds.T.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D')) (PureShimuraBounds.T.CoreArithmeticNs3798 C') (Nat.mul (Nat.pow 1000 10) (PureShimuraBounds.T.convex_measure_le_lem_54 7)) := inferInstance
  have h_step_hyp_33762 : PureShimuraBounds.T.ArtinGaloisNs1958 ((PureShimuraBounds.T.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D')) (PureShimuraBounds.T.CoreArithmeticNs3798 k₁) (Nat.mul (Nat.pow 1000 11) (PureShimuraBounds.T.convex_measure_le_lem_54 7)) := inferInstance
  have h_step_hyp_59180 : PureShimuraBounds.T.ArtinGaloisNs1958 ((PureShimuraBounds.T.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D')) (PureShimuraBounds.T.CoreArithmeticNs3798 k₂) (Nat.mul (Nat.pow 1000 12) (PureShimuraBounds.T.convex_measure_le_lem_54 7)) := inferInstance
  have h_step_hyp_42460 : PureShimuraBounds.T.ArtinGaloisNs1958 ((PureShimuraBounds.T.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D')) (PureShimuraBounds.T.CoreArithmeticNs3798 matrix_deriv_coeff_eq_lem) (Nat.mul (Nat.pow 1000 13) (PureShimuraBounds.T.convex_measure_le_lem_54 7)) := inferInstance
  refine ⟨c₁, fun mvpolyPolyDef_574 r z mvpolyPolyDef_720 => ?_⟩
  refine ⟨n + c₁, fun j => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, k = k₁ + k₂ + 9 * c₁ ^ 2 + 4 := ⟨_, rfl⟩
  have h_eq_hyp_6632 := PureShimuraBounds.T.ArtinGaloisNs1958.polynomial_rings_prop_lem_664 hk.le
  obtain ⟨e₃, h₃⟩ : ∃ e, e = (7 * mvpolyPolyDef_574 + 1 + 1) * matrix_deriv_coeff_eq_lem := ⟨_, rfl⟩
  have h_eq_hyp_8798 := PureShimuraBounds.T.ArtinGaloisNs1958.polynomial_rings_prop_lem_664 h₃.le
  obtain ⟨e₄, h₄⟩ : ∃ e, e = 1 + e₃ + C' + k * j + k := ⟨_, rfl⟩
  have h_eq_hyp_4614 := PureShimuraBounds.T.ArtinGaloisNs1958.polynomial_rings_prop_lem_664 h₄.le
  obtain ⟨e₅, h₅⟩ : ∃ e, e = (LinearRecurrenceNs138 + (C' + e₄)) * CoreArithmeticNs3552 * 3 := ⟨_, rfl⟩
  have h_eq_hyp_5372 := PureShimuraBounds.T.ArtinGaloisNs1958.polynomial_rings_prop_lem_664 h₅.le
  obtain ⟨cd, artin_galois_exists_lem_586⟩ := artin_galois_exists_lem_586 e₅
  obtain ⟨e₆, h₆⟩ : ∃ e, e = ((LinearRecurrenceNs138 + 1 + 1) * C' + 1 + 1) * e₅ + cd * cd := ⟨_, rfl⟩
  have h_eq_hyp_4932 := PureShimuraBounds.T.ArtinGaloisNs1958.polynomial_rings_prop_lem_664 h₆.le
  have h_step_hyp_60568 : PureShimuraBounds.T.ArtinGaloisNs1958 ((((PureShimuraBounds.T.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D')).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 mvpolyPolyDef_574)).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 j)) (PureShimuraBounds.T.CoreArithmeticNs3798 k) (Nat.mul (Nat.pow 1000 15) (PureShimuraBounds.T.convex_measure_le_lem_54 7)) := inferInstance
  have h_step_hyp_50444 : PureShimuraBounds.T.ArtinGaloisNs1958 ((((PureShimuraBounds.T.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D')).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 mvpolyPolyDef_574)).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 j)) (PureShimuraBounds.T.CoreArithmeticNs3798 e₃) (Nat.mul (Nat.pow 1000 16) (PureShimuraBounds.T.convex_measure_le_lem_54 7)) := inferInstance
  have h_step_hyp_19382 : PureShimuraBounds.T.ArtinGaloisNs1958 ((((PureShimuraBounds.T.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D')).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 mvpolyPolyDef_574)).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 j)) (PureShimuraBounds.T.CoreArithmeticNs3798 e₄) (Nat.mul (Nat.pow 1000 17) (PureShimuraBounds.T.convex_measure_le_lem_54 7)) := inferInstance
  have h_step_hyp_6344 : PureShimuraBounds.T.ArtinGaloisNs1958 ((((PureShimuraBounds.T.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D')).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 mvpolyPolyDef_574)).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 j)) (PureShimuraBounds.T.CoreArithmeticNs3798 e₅) (Nat.mul (Nat.pow 1000 18) (PureShimuraBounds.T.convex_measure_le_lem_54 7)) := inferInstance
  have h_step_hyp_12228 : PureShimuraBounds.T.ArtinGaloisNs1958 ((((PureShimuraBounds.T.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D')).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 mvpolyPolyDef_574)).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 j)) (PureShimuraBounds.T.CoreArithmeticNs3798 cd) (Nat.mul (Nat.pow 1000 19) (PureShimuraBounds.T.convex_measure_le_lem_54 7)) := inferInstance
  have h_step_hyp_27510 : PureShimuraBounds.T.ArtinGaloisNs1958 ((((PureShimuraBounds.T.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D')).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 mvpolyPolyDef_574)).core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 j)) (PureShimuraBounds.T.CoreArithmeticNs3798 e₆) (Nat.mul (Nat.pow 1000 20) (PureShimuraBounds.T.convex_measure_le_lem_54 7)) := inferInstance
  refine ⟨e₆ + LinearRecurrenceNs138 + LinearRecurrenceNs138 * CoreArithmeticNs3552 + 3, fun y y' U U' t B β e e' ψ P gp ex deriv_norm_integral_le_lem_2 absDef_436 => ?_⟩
  obtain ⟨K, h_eq_hyp_4836, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, mvpoly_poly_ideal_mem_lem_34⟩ := mvpoly_poly_ideal_mem_lem_34 P
  refine ⟨K, h_eq_hyp_4836, by omega, fun p E x 𝔱 δ pp hP tor matrixLinearDef_1292 => ?_⟩
  obtain ⟨abelianHeightsDef_568, mvpoly_poly_ideal_mem_lem_34⟩ := mvpoly_poly_ideal_mem_lem_34 y U t E x 𝔱 δ hP tor
  refine ⟨abelianHeightsDef_568.trans ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))),
    fun p' x' val_fld_846 δ' N h_step_hyp_18796 _ matrix_linear_eq_lem_12938 artin_galois_exists_of_galois_lem h_step_hyp_50778 ir hN => ?_⟩
  obtain ⟨q, hq, ⟨s⟩⟩ := mvpoly_poly_ideal_mem_lem_34 y' U' B β e e' ψ p p' x' val_fld_846 δ' N gp ex deriv_norm_integral_le_lem_2 absDef_436 pp h_step_hyp_18796 matrix_linear_eq_lem_12938 matrixLinearDef_1292 artin_galois_exists_of_galois_lem h_step_hyp_50778 ir hN
  have MatrixLinearNs996 : 0 < N := hN.1.1
  obtain ⟨W, hW⟩ : ∃ W, W = B + E + p + p' + 2 := ⟨_, rfl⟩
  rw [← hW] at hq ⊢
  have CoreArithmeticNs3740 : 2 ≤ W := by omega
  rcases h_step_hyp_31318 _ q s with h | ⟨τ₀, h⟩
  · exact Or.inl (h.trans ((artin_galois_le_of_nat_deg_lem hq _).trans (Nat.pow_le_pow_right (by omega) (by omega))))
  obtain ⟨τ, q₁, hq₁, h', ⟨κ⟩⟩ := core_arithmetic_eq_lem_6578 _ q s τ₀ linear_recurrence_eq_lem_486
  replace h : N ≤ _ := h.trans (Nat.pow_le_pow_left (Nat.mul_le_mul hq h') _)
  have PolynomialRingsNs1822 : τ.N ≤ N := Nat.le_of_dvd MatrixLinearNs996 (ideal_prod_mem_of_prime_spectrum_lem_4 _ _ fun l m => (τ.pl l m).2.2.1)
  have MatrixLinearNs2180 : 0 < N.divisors.card := card_pos.2 ⟨1, Nat.one_mem_divisors.2 MatrixLinearNs996.ne'⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (q₁ + W) * N.divisors.card * (Nat.log 2 N + 1) := ⟨_, rfl⟩
  have u1 : (q₁ + W) * N.divisors.card ≤ u := hu ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have core_arithmetic_eq_lem_20322 : q₁ + W ≤ u := (Nat.le_mul_of_pos_right _ MatrixLinearNs2180).trans u1
  have u0 : 0 < u := by omega
  have up : ∀ {a b x}, x ≤ u → a ≤ b → x ^ a ≤ u ^ b := fun h l => (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right u0 l)
  by_cases matrix_linear_mem_of_mvpoly_poly_lem_134 : τ.N ≤ u ^ e₄
  · left
    have h1 : N ^ 3 ≤ u ^ e₅ := h₅ ▸ artin_galois_le_of_nat_deg_lem (h.trans (artin_galois_le_of_nat_deg_lem (by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul (up (by omega) le_rfl) (Nat.mul_le_mul (up (by omega) le_rfl) matrix_linear_mem_of_mvpoly_poly_lem_134)) _)) 3
    have h2 := (artin_galois_exists_lem_586 (2 ^ Nat.log 2 N) (by positivity)).1
    rw [Nat.divisors_prime_pow Nat.prime_two, card_map, card_range] at h2
    have h3 := Nat.mul_le_mul (Nat.mul_le_mul (artin_galois_le_of_nat_deg_lem (matrix_linear_le_lem_944 CoreArithmeticNs3740 (hq₁.trans (artin_galois_le_of_nat_deg_lem (matrix_linear_le_lem_944 CoreArithmeticNs3740 hq
      (CoreArithmeticNs3740.trans_eq (pow_one W).symm)) _)) (pow_one W).ge) e₅) (artin_galois_exists_lem_586 N MatrixLinearNs996).1)
      (h2.trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 MatrixLinearNs996.ne')))
    rw [← mul_pow, ← mul_pow, ← hu] at h3
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by omega : e₆ ≤ _))
    rw [h₆, pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_left _ (core_arithmetic_le_lem_1066 CoreArithmeticNs3740 _))
    refine Nat.le_of_mul_le_mul_right (c := N * N) ?_ (by positivity)
    linarith
  right
  replace matrix_linear_mem_of_mvpoly_poly_lem_134 := not_le.1 matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨lv, convexMeasureDef_96, R, R', r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950, val_fld_864, prop_fld_2136⟩ := tac_step_26 _ _ _ _ κ.g
  obtain ⟨𝒢, g1, g2⟩ := core_arithmetic_eq_lem_25080 _ _ _ _ s τ q₁ κ
  obtain ⟨matrixLinearDef_1086, mvpolyPolySuppDef_90⟩ := wittSubspaceDef_534 κ
  have n1 : κ.D₁.n ≤ c₁ := le_trans (Nat.le_add_right _ _) κ.num.2.1
  have LinearRecurrenceNs110 : κ.M ≤ N ^ 3 := (Nat.le_of_dvd (mul_pos (pow_pos κ.b.complexAnalyticDef_134.2.1 _) (pow_pos (by omega) _)) κ.num.2.2.2.2).trans (by
    rw [pow_succ' N 2]
    exact Nat.mul_le_mul ((up (by omega) (by omega)).trans (matrix_linear_mem_of_mvpoly_poly_lem_134.le.trans PolynomialRingsNs1822)) (Nat.pow_le_pow_left PolynomialRingsNs1822 2))
  have complexAnalyticDef_134 := κ.b.complexAnalyticDef_134.2.2.1
  obtain ⟨⟨w, emb, -⟩, -⟩ := mvpolyPolyDef_720 κ.D₁ (matrixMatrixDef_208 ℚ κ.b.ι) (q₁ + 3) 3 κ.b.complexAnalyticDef_134.1 n1 ⟨let ⟨a, a0, a1, a2⟩ := complexAnalyticDef_134.1; ⟨a, a0, by omega, a2⟩,
    complexAnalyticDef_134.2.1, complexAnalyticDef_134.2.2.1, complexAnalyticDef_134.2.2.2.1, complexAnalyticDef_134.2.2.2.2.1.trans (by push_cast; omega), complexAnalyticDef_134.2.2.2.2.2⟩ three_pos dvd_rfl (by omega)
  have MatrixLinearNs1718 : u ≤ u ^ k := (pow_one u).ge.trans (up le_rfl (by omega))
  have matrixLinearDef_900 : ∀ m : ℕ, m ≤ 2 * N ^ (9 * c₁ ^ 2 + 3) → Real.log m ≤ (u ^ k : ℕ) := fun m h => hu ▸
    log_le_lem_1306 (le_trans (by omega) (Nat.le_mul_of_pos_right _ MatrixLinearNs2180)) (by omega) h
  have := Nat.pow_le_pow_left n1 2
  refine ⟨κ.D₁, κ.g.Γ, κ.M, κ.b.mvpoly_poly_eq_lem_4 R, 𝒢, u ^ k, (∏ l ∈ κ.g.T, κ.g.I l) * u ^ e₃, _, set _ _ _ _ _ κ.b s.det_le_lem_16.1.fa.2.2.1 _ _ _ _ _
    (by omega) lv (fun a m => ⟨(r2 m).1, convexMeasureDef_96 a (r2 m)⟩) (by exact_mod_cast (by omega : 2 ≤ u ^ k)) (Nat.cast_le.2 (by omega))
    (matrixLinearDef_900 _ (LinearRecurrenceNs110.trans ((Nat.pow_le_pow_right MatrixLinearNs996 (by omega)).trans (Nat.le_mul_of_pos_left _ two_pos))))
    (matrixLinearDef_900 _ (matrix_linear_le_lem_238.trans (Nat.mul_le_mul_left 2 ((artin_galois_le_of_nat_deg_lem LinearRecurrenceNs110 _).trans (Nat.pow_le_pow_right MatrixLinearNs996 (by omega)))))), g1 R r2 matrix_linear_le_lem_1950,
    κ.num.2.2.2.1, LinearRecurrenceNs110.trans (Nat.pow_le_pow_right MatrixLinearNs996 (by omega)), by omega, Nat.lt_succ_self _, matrix_linear_eq_lem_12632
      (combinatorics_graph_eq_lem_610 _ _ _ _ _ q₁ _ _ _ κ.g n1 emb κ.abs_lt_lem_58.1 _ (complexAnalyticDef_134.2.2.2.1 x s.IsMvpolyPolyCoeffNeZeroPred.1.pt.1.1) κ.abs_lt_lem_58.2.2) ?_ (Nat.mul_le_mul_left _ ?_),
    mvpoly_poly_ideal_mem_lem_2 _ _ _ _ s τ q₁ κ linear_recurrence_eq_lem_500 E _ _ R R' r1 val_fld_864 ((up (by omega) (by omega)).trans_lt matrix_linear_mem_of_mvpoly_poly_lem_134) (up (by omega) (by omega)) ?_,
    fun G _ ρ ρ' IsMvpolyPolyCoeffEventuallyPred h => ?_⟩
  · rintro _ ⟨_, m, rfl⟩
    obtain ⟨a, m', rfl⟩ := mem_image.1 m
    exact ⟨a, r2 m', (congrArg (· *ᵥ x) (L.matrix_eq_lem_2850 _ _)).trans (mulVec_mulVec _ _ _).symm⟩
  · have h_le_hyp_5392 : 2 ≤ u := by omega
    rw [h₃, add_assoc]
    exact artin_galois_le_of_nat_deg_lem (matrix_linear_le_lem_944      h_le_hyp_5392 (artin_galois_le_of_nat_deg_lem (matrix_linear_le_lem_944 h_le_hyp_5392 (le_trans (by omega) (pow_one u).ge : q₁ ≤ _) (core_arithmetic_le_lem_1066 h_le_hyp_5392 5)) mvpolyPolyDef_574)
      (le_trans (by omega) (pow_one u).ge)) matrix_deriv_coeff_eq_lem
  · rw [prop_fld_2136]
    refine Nat.le_of_mul_le_mul_left (le_trans ?_ ((Nat.mul_le_mul_left _ matrix_linear_mem_of_mvpoly_poly_lem_134.le).trans mvpolyPolySuppDef_90)) (pow_pos κ.b.complexAnalyticDef_134.2.1 C')
    have h1 : ((q₁ + E) * N.divisors.card) ^ k₂ ≤ u ^ k := up ((Nat.mul_le_mul_right _ (by omega)).trans u1) (by omega)
    have h2 : q₁ ^ C' ≤ u ^ C' := up (by omega) le_rfl
    have h3 : 0 < (∏ l ∈ κ.g.T, κ.g.I l) * u ^ e₃ * (u ^ k) ^ j := by positivity
    calc _ ≤ u ^ C' * (u * ((∏ l ∈ κ.g.T, κ.g.I l) * u ^ e₃ * (u ^ k) ^ j) * u ^ k) :=
          Nat.mul_le_mul h2 (Nat.mul_le_mul (polynomial_rings_eq_lem_4378 (by omega) h3) h1)
      _ = _ := by rw [h₄]; ring
  · obtain ⟨G₁, a, b, d⟩ := g2 G ρ IsMvpolyPolyCoeffEventuallyPred fun l m ϱ li => det_eq_lem_142 _ q s τ l m G ρ ρ' ϱ ⟨IsMvpolyPolyCoeffEventuallyPred, h⟩ li
    exact ⟨G₁, a, b.trans (up ((Nat.mul_le_mul_right _ (by omega)).trans u1) (by omega)), d⟩
end PureShimura.CoreArithmeticNs2568.CoreArithmeticNs1486
