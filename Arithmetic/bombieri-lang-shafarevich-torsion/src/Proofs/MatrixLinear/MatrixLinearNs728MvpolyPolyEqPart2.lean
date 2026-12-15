import Proofs.PolynomialRings.CoreArithmeticNs1970PolynomialRingsExists
import Proofs.MatrixLinear.MatrixLinearNs728PolynomialRingsIff
import Proofs.PolynomialRings.MatrixLinearNs728MvpolyPolyEq
import Proofs.PolynomialRings.GMvpolyPolyIdeal
set_option autoImplicit false

namespace MatrixLinearNs2554.MatrixLinearNs728
end MatrixLinearNs2554.MatrixLinearNs728
namespace CoreArithmeticNs1970.MatrixLinearNs728
open MatrixLinearNs2554 MatrixLinearNs2554.MatrixLinearNs728
variable [MatrixLinearNs16]
open MvPolynomial Matrix ArtinGaloisNs3042 PolynomialRingsNs MatrixLinearNs2160 MatrixLinearNs2160.TensorLiouvilleTellNs PolynomialRingsNs1172 Submodule
open Fintype (card)
attribute [local irreducible] PolynomialRingsNs1172.absDef_436
theorem mvpoly_poly_eq_lem_10 {ι κ Q L : Type} [Field Q] [Field L] [Algebra Q L] (w : ι → L) (y : κ → Q) :
    (aeval w : MvPolynomial ι Q →ₐ[Q] L) ∘ C ∘ y = algebraMap Q L ∘ y := _root_.funext fun _ => aeval_C _ _

theorem matrix_linear_le_lem_12 {e δ t j : ℕ} (he : e ≤ j) (hd : δ ≤ j) (ht : t ≤ T 6 j) : e + 1 + (0 : Fin 2) + (e + 1 + (1 : Fin 2)) +
    δ * (e + 1 + (1 : Fin 2)) + (t + δ) * (e + 1 + (1 : Fin 2)) ≤ T 10 j := by
  have r : ∀ i a, a ≤ j + 2 → Le i (T 6 j) a := fun i a h => .coreArithmeticDef_56 (h.trans ((Nat.add_le_add_left (by omega) j).trans (core_arithmetic_le_lem_5336 6 _)))
  rw [Fin.val_zero, Fin.val_one]
  have a := r 0 (e + 1 + 1) (by omega)
  have b := r 0 δ (by omega)
  exact tensorLiouvilleDef_134 3 6 ((((r 0 (e + 1 + 0) (by omega)).add a).add (b.mul a)).add (((Le.coreArithmeticDef_56 (j := 0) ht).add b).mul (a.mono (k := 1))))
theorem matrix_linear_le_lem_368 {ι : Type} [Fintype ι] [DecidableEq ι] {t j : ℕ} (n1 : card ι ≤ T 14 j) (ht : t ≤ T 14 j) :
    card (ι × (Fin t → ι)) + card (ι × ι × (Fin t → ι)) * T 20 (T 14 j) + 2 ≤ T 40 j := by
  have r : Le 3 (T 14 j) (card (ι × (Fin t → ι))) := .core_arithmetic_le_lem_78 (Fintype.card_prod _ _).le ((Le.coreArithmeticDef_56 n1).mul
    (.core_arithmetic_le_lem_78 (mvpolyPolyDef_574 n1 ht (lt_of_lt_of_le (by norm_num) (core_arithmetic_le_lem_6122 14 j))) ((Le.coreArithmeticDef_56 (j := 0) le_rfl).pow (.coreArithmeticDef_56 le_rfl))))
  exact tensorLiouvilleDef_134 24 14 (Le.add (r.mono.add ((Le.core_arithmetic_le_lem_78 (Fintype.card_prod _ _).le ((Le.coreArithmeticDef_56 n1).mul r)).mono.mul ((Le.coreArithmeticDef_56 (j := 0) le_rfl).T 20))) Le.abelian_heights_le_lem_14)

set_option maxHeartbeats 800000 in
theorem matrix_linear_eq_lem_166 (matrix_linear_eq_lem_3490 : IsSubmoduleExistsPred104) : IsPolynomialRingsEqPred1350 := fun M κ δ D k G ok j ε polynomial_rings_le_lem_1506 h_eq_hyp_1880 IsMatrixLinearLePred76 ⟨A, B, Y, le, abelianHeightsDef_244, h_le_hyp_2858, deriv_norm_integral_le_lem_2, hY⟩ => by
  have e1 := MatrixLinearNs16.one.trans h_eq_hyp_1880
  obtain ⟨t, ht, G', hG⟩ := matrix_linear_eq_lem_3490 M κ δ D k G ok
  have two := D.two
  have abs_exists_lem_148 := ok.le
  obtain ⟨L, _, _, x, φ, hx, top, hφ⟩ := IsAbsExistsPred358 D.prime (F := D.F) fun P =>
    ⟨TensorLiouvilleTellNs.matrix_linear_prop_of_mvpoly_poly_lem_2 D.prime D.hom D.artin_galois_eq_lem_1890 (by omega) D.maps D.nd, D.maps P⟩
  obtain ⟨τ, t0, hτ⟩ : ∃ τ : (ArtinGaloisNs1316 M ArtinGaloisStruct462 ⧸ D.I) →ₗ[ArtinGaloisStruct462] L, LinearMap.ker τ = ⊥ ∧ ∀ P, τ (Ideal.Quotient.mk D.I P) = aeval x P :=
    ⟨(Ideal.Quotient.liftₐ D.I (aeval x) fun P => (hx P).2).toLinearMap, LinearMap.ker_eq_bot'.2 fun a z => by
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((hx P).1 z), fun _ => rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ∀ a, Fin (A.r a) → ArtinGaloisNs1316 M ArtinGaloisStruct462, ∀ a i, Ψ a i = matrix_linear_mem_lem_244 (B a i) (A.P a) := ⟨_, fun _ _ => rfl⟩
  have hom : ∀ a i, (Ψ a i).IsHomogeneous (A.e + 1 + a) := fun a i => hΨ a i ▸ mvpoly_poly_sum_eq_lem_94 _ (A.hom a)
  have c : ∀ a, LinearIndependent ArtinGaloisStruct462 (aeval x ∘ Ψ a) ∧
      span ArtinGaloisStruct462 (Set.range (aeval x ∘ Ψ a)) = span ArtinGaloisStruct462 (Set.range fun i => aeval x (A.P a i)) := fun a => by
    have := (A.ind a).map' τ t0
    simp only [Function.comp_def, hτ, hΨ, mvpoly_poly_sum_eq_lem_66] at this ⊢
    exact polynomial_rings_prop_of_matrix_det_lem_6 (h_le_hyp_2858 a) this
  have hm : span ArtinGaloisStruct462 (Set.range (aeval x ∘ Ψ 1)) = card_abs_prod_le_lem ArtinGaloisStruct462 x (aeval x ∘ Ψ 0) := by
    have := congrArg (Submodule.map τ) A.mul
    simp only [map_span, ← Set.range_comp, Function.comp_def, hτ] at this
    simp only [map_mul, aeval_X] at this
    rw [supp_sum_mem_lem, (c 0).2, (c 1).2, ← supp_sum_mem_lem, this]
  have h0 := (c 0).1.ne_zero ⟨0, A.ne⟩
  have primeDef_258 : LinearIndependent ArtinGaloisStruct462 x := Fintype.linearIndependent_iff.2 fun v z i => by
    have := congrArg (eval (Pi.single i 1)) (IsMatrixLinearLePred76.1 (matrix_linear_mem_lem_244 v X) ((hx _).1 (by simpa only [mvpoly_poly_sum_eq_lem_66, aeval_X] using z))
      (mvpoly_poly_sum_eq_lem_94 _ (isHomogeneous_X ArtinGaloisStruct462)))
    simpa [artin_galois_eq_lem_6328] using this
  have polynomialRingsDef_452 : ∀ i, φ (x i) = aeval x (D.F i) := fun i => by simpa using hφ (X i)
  choose f hf using fun i => mvpoly_poly_mem_lem_96 (D.artin_galois_eq_lem_1890 i) x
  choose g' hg' using fun i l => mvpoly_poly_mem_lem_96 ((hG i).2 l) x
  simp only [← polynomialRingsDef_452] at hf
  have artin_galois_eq_lem_8370 : ∀ (y : CoreArithmeticNs1252 (Fin (M + 1)) (Fin (A.r 0)) (Fin (A.r 1)) δ t → ArtinGaloisStruct462) k,
      E ⟨0, A.ne⟩ (algebraMap ArtinGaloisStruct462 L ∘ y) (aeval x ∘ Ψ 0) (aeval x ∘ Ψ 1) (φ ∘ aeval x ∘ Ψ 1) k = 0 ↔ ∀ z : Y,
        E ⟨0, A.ne⟩ y (aeval z.1 ∘ Ψ 0) (aeval z.1 ∘ Ψ 1) (aeval (matrix_linear_exists_lem_20 D.F z.1) ∘ Ψ 1) k = 0 := fun y k => by
    obtain ⟨e, l, h⟩ := matrix_linear_exists_of_mvpoly_poly_lem_76 ⟨0, A.ne⟩ y (hom 0) (hom 1) (q' := bind₁ D.F ∘ Ψ 1) (fun i => (hom 1 i).aeval _ D.artin_galois_eq_lem_1890) k
    have a : ∀ z : MatrixLinearStruct196 M, E ⟨0, A.ne⟩ y (aeval z ∘ Ψ 0) (aeval z ∘ Ψ 1) (aeval (matrix_linear_exists_lem_20 D.F z) ∘ Ψ 1) k =
        aeval z (E ⟨0, A.ne⟩ (C ∘ y) (Ψ 0) (Ψ 1) (bind₁ D.F ∘ Ψ 1) k) := fun z => by
      rw [abs_lt_lem_440, mvpoly_poly_eq_lem_10]
      congr 1
      exact _root_.funext fun i => (aeval_bind₁ _ _ _).symm
    rw [show φ ∘ aeval x ∘ Ψ 1 = aeval x ∘ bind₁ D.F ∘ Ψ 1 from _root_.funext fun i => hφ _, ← mvpoly_poly_eq_lem_10 x, ← abs_lt_lem_440, hx]
    refine ⟨fun m z => (a z).trans ((hY z z.2).1 m), fun m => by_contra fun n => ?_⟩
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := deriv_norm_integral_le_lem_2 _ ⟨n, e, l.trans (matrix_linear_le_lem_12 (by omega) (by omega) (core_arithmetic_le_lem_1264 ht)), h⟩
    exact matrix_linear_ne_zero_lem_38 ((a z).symm.trans (m ⟨z, matrix_linear_mem_lem_1776⟩))
  obtain ⟨y₀, a0, a1⟩ := ex φ h0 (c 1).1 primeDef_258 hm hf (G := g') fun i => by
    simpa only [map_sub, map_pow, map_sum, map_mul, aeval_X, sub_eq_zero, hg', polynomialRingsDef_452] using (hx _).2 (hG i).1
  have hh : ∀ (z : Y) a, ∀ w ∈ ({z.1, matrix_linear_exists_lem_20 D.F z.1} : Set (MatrixLinearStruct196 M)), affineHeight (aeval w ∘ Ψ a) ≤ ε := fun z a w m =>
    (congrArg affineHeight (_root_.funext fun i => (congrArg (eval w) (hΨ a i)).trans (artin_galois_eq_of_mvpoly_poly_lem_378 _ _ _))).trans_le ((hY z z.2).2 a w m)
  have n0 : 0 < T 14 j := lt_of_lt_of_le (by norm_num) (core_arithmetic_le_lem_6122 14 j)
  have n1 : card (Fin (M + 1)) ≤ T 14 j := (Fintype.card_fin _).trans_le (core_arithmetic_le_lem_5026 14)
  obtain ⟨y, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := ExpStruct28 (σ := Y) ⟨0, A.ne⟩ n1 ((Fintype.card_fin _).trans_le (core_arithmetic_le_lem_5026 14)) ((Fintype.card_fin _).trans_le (core_arithmetic_le_lem_5026 14))
    (core_arithmetic_le_lem_5026 14) (core_arithmetic_le_lem_1264 ht) ((Fintype.card_coe Y).trans_le abelianHeightsDef_244) n0 e1 (fun z => hh z 0 _ (.inl rfl)) (fun z => hh z 1 _ (.inl rfl))
    (fun z => hh z 1 _ (.inr rfl)) a0 fun z k => (artin_galois_eq_lem_8370 y₀ k).1 (a1 k) z
  obtain ⟨g, s, u, matrixLinearDef_936, s0, hu⟩ := matrix_linear_prop_of_matrix_lem φ h0 (c 1).1 hm hf (fun V => IsMatrixLinearLePred76.2 L x φ V (Ideal.ext hx) top (_root_.funext polynomialRingsDef_452)) matrix_linear_eq_lem_4104
    fun k => (artin_galois_eq_lem_8370 y k).2 fun z => mvpoly_poly_eq_lem_1986 z k
  have U : aeval x ∘ (fun i => matrix_linear_mem_lem_244 (g i) X) = u := _root_.funext fun i => by
    simpa only [Function.comp_apply, mvpoly_poly_sum_eq_lem_66, aeval_X] using (hu i).1
  have U' : ∀ z : MatrixLinearStruct196 M, aeval z ∘ (fun i => matrix_linear_mem_lem_244 (g i) X) = g *ᵥ z := fun z => _root_.funext fun i => artin_galois_eq_lem_6328 _ _
  have key : ∀ z : MatrixLinearStruct196 M, D.I ≤ polyIdealPrimeDef ArtinGaloisStruct462 z → δ * affineHeight (g *ᵥ z) + 2 * MatrixLinearNs16.ω ≤ (T 40 j : ℕ) * ε + affineHeight (g *ᵥ matrix_linear_exists_lem_20 D.F z) := fun z hz => by
    have tr : ∀ P P' : ArtinGaloisNs1316 M ArtinGaloisStruct462, aeval x P = aeval x P' → aeval z P = aeval z P' := fun P P' h =>
      sub_eq_zero.1 ((map_sub _ _ _).symm.trans (hz ((hx _).1 ((map_sub _ _ _).trans (sub_eq_zero.2 h)))))
    have linear_recurrence_eq_lem_486 : g *ᵥ matrix_linear_exists_lem_20 D.F z = s • artin_galois_prop_of_ideal_lem_22 y (g *ᵥ z) := _root_.funext fun i => by
      have := tr (bind₁ D.F (matrix_linear_mem_lem_244 (g i) X)) (C s * artin_galois_prop_of_ideal_lem_22 (C ∘ y) (fun i => matrix_linear_mem_lem_244 (g i) X) i) (by
        rw [← hφ, map_mul, matrix_linear_eq_lem_7094, mvpoly_poly_eq_lem_10, U, aeval_C, ← (hu i).2.1, ← U]; rfl)
      rw [aeval_bind₁, map_mul, matrix_linear_eq_lem_7094, mvpoly_poly_eq_lem_10, U', aeval_C] at this
      exact (congrFun (U' _) i).symm.trans this
    have linear_recurrence_eq_lem_500 := matrix_linear_eq_lem_192 polynomial_rings_eq_lem_4406 (u := g *ᵥ z) (v := artin_galois_prop_of_ideal_lem_22 y (g *ᵥ z)) fun i => by
      have := tr (matrix_linear_mem_lem_244 (g i) X ^ (t + δ)) (∑ l, absSumAbsDef (C ∘ y) (fun i => matrix_linear_mem_lem_244 (g i) X) i l * artin_galois_prop_of_ideal_lem_22 (C ∘ y) (fun i => matrix_linear_mem_lem_244 (g i) X) l) (by
        simp only [map_pow, map_sum, map_mul, matrix_linear_eq_lem_7094, matrix_linear_eq_lem_12022, mvpoly_poly_eq_lem_10, U]
        exact (congrArg (· ^ (t + δ)) (congrFun U i)).trans (hu i).2.2)
      simp only [map_pow, map_sum, map_mul, matrix_linear_eq_lem_7094, matrix_linear_eq_lem_12022, mvpoly_poly_eq_lem_10, U'] at this
      exact (congrArg (· ^ (t + δ)) (congrFun (U' z) i)).symm.trans this
    have linear_recurrence_eq_lem_320 := matrix_linear_le_lem_368 n1 (core_arithmetic_le_lem_1264 ht)
    have linear_recurrence_eq_lem_844 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 linear_recurrence_eq_lem_320) (zero_le_one.trans e1)
    have core_arithmetic_le_of_matrix_zmod_lem := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (card (Fin (M + 1) × (Fin t → Fin (M + 1))))) e1
    rw [linear_recurrence_eq_lem_486, witt_subspace_eq_lem_554 _ s0]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, add_mul, add_mul, mul_assoc, Nat.cast_ofNat] at linear_recurrence_eq_lem_844
    linarith
  obtain ⟨C, hC⟩ := MatrixLinearNs2554.G.mvpoly_poly_ideal_exists_lem_42 (fun i => matrix_linear_mem_lem_244 (g i) X) fun i => mvpoly_poly_sum_eq_lem_94 _ (isHomogeneous_X ArtinGaloisStruct462)
  refine ⟨g, matrixLinearDef_936, fun z ⟨_, hz, _, sl⟩ => ?_⟩
  obtain ⟨n, h | h⟩ := sl.abelian_heights_le_lem_94 two (fun v => affineHeight (g *ᵥ v)) fun v => (congrArg affineHeight (U' v)).ge.trans (hC v)
  · exact h.trans (mul_le_mul (Nat.ofNat_le_cast.2 (le_trans (by norm_num) (core_arithmetic_le_lem_6122 40 j))) h_eq_hyp_1880 (zero_le_one.trans MatrixLinearNs16.one) (Nat.cast_nonneg _))
  refine le_of_add_le_add_right (h.trans (key _ ?_))
  clear h
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun P h => (aeval_bind₁ _ _ _).symm.trans (ih (D.maps P h))

end CoreArithmeticNs1970.MatrixLinearNs728
