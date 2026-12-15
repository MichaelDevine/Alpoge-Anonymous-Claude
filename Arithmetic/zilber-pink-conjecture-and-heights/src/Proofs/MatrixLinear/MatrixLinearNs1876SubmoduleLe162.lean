import Mathlib
import Proofs.CoreArithmetic.MatrixLinearNs1876ArtinGaloisExists
import Proofs.MatrixLinear.MatrixLinearNs1450SubmoduleAbsMem
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1876
open PureShimura PureShimura.L Matrix

theorem submodule_le_lem_162 {n : ℕ} {U : MatrixLinearNs1520 n} {X X' : ℕ} (h : MatrixLinearNs806.MatrixLinearNs1724 U X) (l : X ≤ X') : MatrixLinearNs806.MatrixLinearNs1724 U X' :=
  h.trans (Submodule.span_mono (by
    rintro _ ⟨m, a, rfl, b⟩
    exact ⟨m, a, rfl, fun i => (b i).trans (by exact_mod_cast l)⟩))

theorem matrix_linear_le_lem_632 {R c : ℕ} (B : ContainsSpecialLinear R) (hc : c ≤ A 3 R) : (A 1 R + 2) ^ c ≤ A 9 R := by
  have p : A 1 R + 2 ≤ A 3 R := by
    have h1 : A 1 R + 2 ≤ A 2 R := by
      rw [ArtinGaloisNs2270.core_arithmetic_eq_lem_4466 (j := 1)]
      have := add_lt_ack 6 (A 1 R)
      omega
    exact h1.trans (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by norm_num))
  exact (ArtinGaloisNs2270.tensorPower B p hc).trans (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by norm_num))

theorem prod_eq_lem_368 {n : ℕ} (r : Fin n → ℚ) (i : Fin n) :
    ∃ m : ℤ, ((∏ j, (r j).den : ℕ) : ℚ) * r i = m := by
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j => (r j).den) (Finset.mem_univ i)
  refine ⟨k * (r i).num, ?_⟩
  rw [hk]
  push_cast
  rw [show ((r i).den : ℚ) * k * r i = k * (r i * (r i).den) by ring, Rat.mul_den_eq_num]

theorem matrix_linear_eq_lem_6580 : IsCoreArithmeticLePred84 := by
  intro D R z hB hn hz hab
  have h_step_hyp_54426 : IsArtinGaloisEqPred1018 ℂ R (mvpoly_poly_eq_lem_10 z) := fun j => by
    have h0 : PolynomialRingsNs410 R (z j.1) := hz (j.1, ())
    exact PureShimuraBounds.K.MatrixLinearNs2644.coeff_ne_zero_lem_18 Complex.ofRealHom h0
  obtain ⟨hL, -⟩ := PureShimuraBounds.K.CoreArithmeticNs186.core_arithmetic_eq_lem_4304 (Fin D.n) R {mvpoly_poly_eq_lem_10 z} hB (by simpa using hn) (by
    rintro l rfl
    exact h_step_hyp_54426)
  let MatrixLinearNs466 : Set (IsPolynomialRingsEqPred490 D.n ℤ) := {a | (∀ i, |a i| ≤ (A 1 R : ℤ)) ∧ ∑ i, (a i : ℝ) * z i = 0}
  obtain ⟨T, hT⟩ : ∃ T : MatrixLinearNs1520 D.n, ∀ w, w ∈ T ↔ ∀ a ∈ MatrixLinearNs466, submoduleDef_248 a ⬝ᵥ w = 0 :=
    ⟨⨅ a ∈ MatrixLinearNs466, MatrixLinearNs806.MatrixLinearNs1450.sum_eq_lem_42 (submoduleDef_248 a), fun w => by simp only [Submodule.mem_iInf]; rfl⟩
  have h_eq_hyp_4572 : MatrixLinearNs806.MatrixLinearNs1450.CutOutInWeight T (A 1 R) := ⟨MatrixLinearNs466, fun s hs i => hs.1 i, fun x =>
    (hT x).trans (forall₂_congr fun a _ => by rw [dotProduct_comm])⟩
  obtain ⟨c, hc, hk⟩ := MatrixLinearNs806.MatrixLinearNs1450.submodule_abs_mem_of_card_lem hB hn
  have mvpoly_poly_submodule_exists_lem_6 := hk T (A 1 R) h_eq_hyp_4572
  have h_mem_hyp_794 : z ∈ matrixLinearDef_666 (D.submoduleDef_14 z) := submodule_iff_lem_170.2 fun _ h => h.2
  have hTm : T ≤ D.submoduleDef_14 z := by
    intro x hx
    by_contra hxn
    obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hxn inferInstance
    have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
    set r : IsPolynomialRingsEqPred490 D.n ℚ := fun i => f fun j => if i = j then 1 else 0 with hr
    have hr0 : ∀ u ∈ D.submoduleDef_14 z, u ⬝ᵥ r = 0 := fun u hu =>
      (e u).trans ((Submodule.mem_bot ℚ).1 (f2.le (Submodule.mem_map_of_mem hu)))
    have hW : matrixLinearDef_666 (D.submoduleDef_14 z) ≤ LinearMap.ker (dotProductBilin ℝ ℝ (matrix_linear_prop_of_prime_lem_26 r)) := submodule_iff_lem_198.2 fun u hu => by
      show matrix_linear_prop_of_prime_lem_26 r ⬝ᵥ matrix_linear_prop_of_prime_lem_26 u = 0
      have h1 : matrix_linear_prop_of_prime_lem_26 r ⬝ᵥ matrix_linear_prop_of_prime_lem_26 u = ((u ⬝ᵥ r : ℚ) : ℝ) := by
        simp only [matrix_linear_prop_of_prime_lem_26, dotProduct]
        push_cast
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [h1, hr0 u hu, Rat.cast_zero]
    have h_ne_zero_hyp_1034 : matrix_linear_prop_of_prime_lem_26 r ⬝ᵥ z = 0 := hW h_mem_hyp_794
    set d : ℕ := ∏ j, (r j).den with hd
    have d0 : (d : ℚ) ≠ 0 := by
      exact Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => (r j).den_nz)
    choose m hm using prod_eq_lem_368 r
    have hxU : ((d : ℚ) • r) ∈ {x : Fin D.n → ℚ | ∀ l ∈ ({mvpoly_poly_eq_lem_10 z} : Set (Fin D.n → ℂ)), l ⬝ᵥ (fun i => (x i : ℂ)) = 0} := by
      rintro l rfl
      have h2 : ((matrix_linear_prop_of_prime_lem_26 r ⬝ᵥ z : ℝ) : ℂ) = 0 := by rw [h_ne_zero_hyp_1034, Complex.ofReal_zero]
      have h3 : mvpoly_poly_eq_lem_10 z ⬝ᵥ (fun i => (((d : ℚ) • r) i : ℂ)) = (d : ℂ) * ((matrix_linear_prop_of_prime_lem_26 r ⬝ᵥ z : ℝ) : ℂ) := by
        simp only [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, dotProduct, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast
        ring
      rw [h3, h2, mul_zero]
    have hden : ∀ i, (((d : ℚ) • r) i).den = 1 := fun i => by
      rw [Pi.smul_apply, smul_eq_mul, hm i]
      simp
    have polynomial_rings_eq_lem_148 := hL _ hxU hden
    have core_arithmetic_eq_lem_23628 : ((d : ℚ) • r) ⬝ᵥ x = 0 := by
      refine AddSubgroup.closure_induction (p := fun y _ => y ⬝ᵥ x = 0) ?_ ?_ ?_ ?_ polynomial_rings_eq_lem_148
      · intro s hs
        obtain ⟨hsU, det_eq_lem_132⟩ := hs
        have hsa : s = submoduleDef_248 (fun i => (s i).num) := funext fun i => by
          simp only [submoduleDef_248]
          exact ((Rat.den_eq_one_iff _).1 (det_eq_lem_132 i).1).symm
        have h5 : ∑ i, (z i : ℂ) * ((s i : ℚ) : ℂ) = 0 := by simpa [mvpoly_poly_eq_lem_10, dotProduct] using hsU (mvpoly_poly_eq_lem_10 z) rfl
        have ha : (fun i => (s i).num) ∈ MatrixLinearNs466 := by
          refine ⟨fun i => ?_, ?_⟩
          · have h4 := (det_eq_lem_132 i).2
            rw [← (Rat.den_eq_one_iff _).1 (det_eq_lem_132 i).1] at h4
            exact_mod_cast h4
          · apply Complex.ofReal_injective
            push_cast
            rw [← h5]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hq : ((s i : ℚ) : ℂ) = ((s i).num : ℂ) := by
              rw [← Rat.cast_intCast (α := ℂ)]
              exact congrArg _ ((Rat.den_eq_one_iff _).1 (det_eq_lem_132 i).1).symm
            rw [hq]
            ring
        show s ⬝ᵥ x = 0
        rw [hsa]
        exact (hT x).1 hx _ ha
      · exact zero_dotProduct _
      · intro a b _ _ ha hb
        show (a + b) ⬝ᵥ x = 0
        rw [add_dotProduct, ha, hb, add_zero]
      · intro a _ ha
        show (-a) ⬝ᵥ x = 0
        rw [neg_dotProduct, ha, neg_zero]
    rw [smul_dotProduct, smul_eq_mul, dotProduct_comm, e x] at core_arithmetic_eq_lem_23628
    exact f1 ((mul_eq_zero.1 core_arithmetic_eq_lem_23628).resolve_left d0)
  have hsub : D.Sub T := fun x hx x' hx' => by
    have h7 : ad D.L ℚ x *ᵥ x' ∈ D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 z) := Submodule.subset_span ⟨x, hTm hx, x', hTm hx', rfl⟩
    rw [hab, Submodule.mem_bot] at h7
    rw [h7]
    exact T.zero_mem
  have h_eq_hyp_6356 : z ∈ matrixLinearDef_666 T := matrix_linear_iff_lem_1258.2 fun φ => (hT _).2 fun a ha => by
    have h1 : ∑ i, ((a i : ℚ)) • z i = 0 := by
      rw [← ha.2]
      exact Finset.sum_congr rfl fun i _ => by rw [Rat.smul_def, Rat.cast_intCast]
    calc submoduleDef_248 a ⬝ᵥ (φ ∘ z) = φ (∑ i, ((a i : ℚ)) • z i) := by
          simp only [submoduleDef_248, dotProduct, Function.comp_apply, map_sum, map_smul, smul_eq_mul]
      _ = 0 := by rw [h1, map_zero]
  have e : D.submoduleDef_14 z = T := le_antisymm (sInf_le ⟨hsub, h_eq_hyp_6356⟩) hTm
  rw [e]
  exact submodule_le_lem_162 mvpoly_poly_submodule_exists_lem_6 (matrix_linear_le_lem_632 hB hc)

end PureShimuraBounds.MatrixLinearNs1876
