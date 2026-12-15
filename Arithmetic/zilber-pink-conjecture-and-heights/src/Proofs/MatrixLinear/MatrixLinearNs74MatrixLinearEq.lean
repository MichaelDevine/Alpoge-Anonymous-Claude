import Proofs.MatrixLinear.ComplexAnalyticNs108LinIndepSubmodule
import Proofs.ArtinGalois.MatrixLinearNs790SubmoduleMatrixCard
import Proofs.MatrixLinear.MatrixLinearNs74MatrixAbsIff
import Proofs.MatrixLinear.MatrixLinearNs74MatrixAbsMatrix
import Proofs.MatrixLinear.MatrixLinearNs1842MatrixLinearLt
import Proofs.CombinatoricsGraph.MatrixLinearNs1842CombinatoricsGraphDvd
import Proofs.ArtinGalois.MatrixLinearNs1842ArtinGaloisExists
import Proofs.ComplexAnalytic.OptimalSubvarietiesArtinGaloisNs1316
set_option autoImplicit false
noncomputable section
section
namespace OptimalSubvarieties.MatrixLinearNs74
open Matrix OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840
theorem matrix_linear_eq_lem_3376 (hC : OptimalSubvarieties.SubmoduleCardAbsStruct4) : IsNcardAbsExistsPred44 := by
  intro m n _ _ R₀ hR₀ hd₀
  classical
  obtain ⟨e₁, k₁, he₁⟩ := hC (m × n) R₀ hR₀ (by rwa [Fintype.card_prod])
  set d := Fintype.card m * Fintype.card n with hd
  refine ⟨e₁ + 2 * d * d + 1, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 10) k₁)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 10 hd₀)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 10) hR₀ ?_)
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), fun N => ⟨?_, ?_⟩⟩
  · refine ⟨(Fintype.piFinset fun _ : Fin d => IsMatrixAbsIffPred (m := m) (n := n) N).image
      (fun f => Submodule.span ℚ (Set.range fun k => (f k).map (Int.cast : ℤ → ℚ))), ?_, ?_⟩
    · calc _ ≤ (Fintype.piFinset fun _ : Fin d => IsMatrixAbsIffPred (m := m) (n := n) N).card := Finset.card_image_le
        _ = (IsMatrixAbsIffPred (m := m) (n := n) N).card ^ d := by simp [Fintype.card_piFinset]
        _ ≤ ((N + 2) ^ (2 * d)) ^ d := by gcongr; exact card_le_lem_404 N
        _ = (N + 2) ^ (2 * d * d) := by rw [← pow_mul]
        _ ≤ (N + 2) ^ (e₁ + 2 * d * d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    · intro U hU
      let F := (IsMatrixAbsIffPred (m := m) (n := n) N).filter (fun B => B.map (Int.cast : ℤ → ℚ) ∈ U)
      let v : F → Matrix m n ℚ := fun B => B.1.map (Int.cast : ℤ → ℚ)
      have h_le_hyp_3910 : U = Submodule.span ℚ (Set.range v) := by
        apply le_antisymm
        · refine hU.trans (Submodule.span_mono ?_)
          rintro A ⟨hA, B, hB, rfl⟩
          exact ⟨⟨B, Finset.mem_filter.2 ⟨abs_iff_of_matrix_lem_2.2 hB, hA⟩⟩, rfl⟩
        · rw [Submodule.span_le]; rintro _ ⟨B, rfl⟩; exact (Finset.mem_filter.1 B.2).2
      obtain ⟨b, hbv, hbs, matrix_linear_eq_lem_7622⟩ := exists_linearIndependent ℚ (Set.range v)
      have h_supp_eq_hyp_14 : b.Finite := (Set.finite_range v).subset hbv
      letI : Fintype b := h_supp_eq_hyp_14.fintype
      let bs := b.toFinset
      have hfr : Module.finrank ℚ (Matrix m n ℚ) = d := by
        first
          | simp [hd, Module.finrank_matrix]
          | simp [hd, Module.finrank_pi, Module.finrank_fintype_fun_eq_card]
      have hcard : bs.card ≤ d := by
        rw [← hfr]
        first
          | exact (finrank_span_set_eq_card matrix_linear_eq_lem_7622).symm.le.trans (Submodule.finrank_le _)
          | exact (finrank_span_set_eq_card (s := b) matrix_linear_eq_lem_7622).symm.le.trans (Submodule.finrank_le _)
      let l := bs.toList
      have hl : l.length = bs.card := Finset.length_toList bs
      let lift : Matrix m n ℚ → Matrix m n ℤ := fun A => if h : ∃ B : F, v B = A then (Classical.choose h).1 else 0
      have h_mem_hyp_1970 : ∀ A, lift A ∈ IsMatrixAbsIffPred (m := m) (n := n) N := by
        intro A; simp only [lift]; split_ifs with h
        · exact (Finset.mem_filter.1 (Classical.choose h).2).1
        · exact abs_iff_of_matrix_lem_2.2 (by simp)
      have h_mem_hyp_4256 : ∀ A ∈ b, (lift A).map (Int.cast : ℤ → ℚ) = A := by
        intro A hA
        have h : ∃ B : F, v B = A := hbv hA
        simp only [lift, dif_pos h]; exact Classical.choose_spec h
      let f : Fin d → Matrix m n ℤ := fun k => if h : k.val < l.length then lift (l[k.val]'h) else 0
      have h_mem_hyp_3412 : ∀ k, f k ∈ IsMatrixAbsIffPred (m := m) (n := n) N := by
        intro k; simp only [f]; split_ifs
        · exact h_mem_hyp_1970 _
        · exact abs_iff_of_matrix_lem_2.2 (by simp)
      have hrange : ∀ k, (f k).map (Int.cast : ℤ → ℚ) = 0 ∨ (f k).map (Int.cast : ℤ → ℚ) ∈ b := by
        intro k; simp only [f]; split_ifs with h
        · right
          have hm : l[k.val]'h ∈ b := by
            have : l[k.val]'h ∈ bs := (Finset.mem_toList).1 (List.getElem_mem h)
            exact Set.mem_toFinset.1 this
          rw [h_mem_hyp_4256 _ hm]; exact hm
        · left; simp
      have hsurj : ∀ A ∈ b, ∃ k, (f k).map (Int.cast : ℤ → ℚ) = A := by
        intro A hA
        have h_coeff_nat_deg_eq_hyp : A ∈ l := Finset.mem_toList.2 (Set.mem_toFinset.2 hA)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h_coeff_nat_deg_eq_hyp
        refine ⟨⟨i, by omega⟩, ?_⟩
        simp only [f, dif_pos hi]
        exact h_mem_hyp_4256 _ hA
      refine Finset.mem_image.2 ⟨f, Fintype.mem_piFinset.2 h_mem_hyp_3412, ?_⟩
      apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
        show (f k).map (Int.cast : ℤ → ℚ) ∈ U
        rcases hrange k with h0 | hb
        · rw [h0]; exact U.zero_mem
        · rw [h_le_hyp_3910, ← hbs]; exact Submodule.subset_span hb
      · rw [h_le_hyp_3910, ← hbs]; apply Submodule.span_mono
        intro A hA; obtain ⟨k, hk⟩ := hsurj A hA; exact ⟨k, hk⟩
  · intro U x hU hx
    let ι := {B : Matrix m n ℤ // B ∈ IsMatrixAbsIffPred (m := m) (n := n) N ∧ B.map (Int.cast : ℤ → ℚ) ∈ U}
    let A : ι → m × n → ℤ := fun B k => B.1 k.1 k.2
    obtain ⟨det_exists_lem_30, -⟩ := he₁ ι N A (fun _ => 0) (fun i => ⟨by simp, fun k => (abs_iff_of_matrix_lem_2.1 i.2.1) k.1 k.2⟩)
    have hq : U.mkQ x ≠ 0 := by
      rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]; exact hx
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ (Matrix m n ℚ ⧸ U), φ (U.mkQ x) ≠ 0 := by
      by_contra h; push_neg at h; exact hq ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 h)
    let f : Module.Dual ℚ (Matrix m n ℚ) := φ.comp U.mkQ
    have hfU : ∀ y ∈ U, f y = 0 := by
      intro y hy
      simp only [f, LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).2 hy, map_zero]
    let artinGaloisDef_864 : m × n → ℚ := fun k => f (single k.1 k.2 1)
    have hyk : ∀ i, ∑ k, (A i k : ℚ) * artinGaloisDef_864 k = 0 := by
      intro i
      have h := sum_eq_of_matrix_lem_162 f (i.1.map (Int.cast : ℤ → ℚ))
      simp only [Matrix.map_apply] at h
      rw [Fintype.sum_prod_type]
      simp only [A, artinGaloisDef_864]
      rw [← h]; exact hfU _ i.2.2
    have h_mem_hyp_2074 := det_exists_lem_30 artinGaloisDef_864 hyk
    by_contra hno
    push_neg at hno
    have h_mem_hyp_1406 : ∀ y ∈ Submodule.span ℚ {y | ∃ z : m × n → ℤ, (∀ k, |z k| ≤ ((N : ℤ) + 2) ^ e₁) ∧
        (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}, ∑ k, y k * x k.1 k.2 = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨z, hzb, matrix_linear_eq_lem_8390, rfl⟩ := hy
        let l : Matrix m n ℤ := fun a b => z (a, b)
        have h_step_hyp_16512 : MatrixLinearNs2372.ComplexAnalyticNs108.AbelianHeightsNs314 (((N : ℝ) + 2) ^ (e₁ + 2 * d * d + 1)) l := by
          intro a b
          have h1 : (|z (a, b)| : ℝ) ≤ ((N : ℝ) + 2) ^ e₁ := by exact_mod_cast hzb (a, b)
          have h2 : ((N : ℝ) + 2) ^ e₁ ≤ ((N : ℝ) + 2) ^ (e₁ + 2 * d * d + 1) :=
            pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) (by omega)
          simp only [l, Int.norm_eq_abs]; push_cast; linarith
        have h_mem_hyp_2832 : ∀ y ∈ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N) ∧
            B.map (Int.cast : ℤ → ℚ) = A}, card_abs_prod_le_lem l y = 0 := by
          intro y hy
          induction hy using Submodule.span_induction with
          | mem y hy =>
            obtain ⟨hyU, B, hB, rfl⟩ := hy
            have h0 := matrix_linear_eq_lem_8390 ⟨B, abs_iff_of_matrix_lem_2.2 hB, hyU⟩
            simp only [A] at h0
            have : card_abs_prod_le_lem l (B.map (Int.cast : ℤ → ℚ)) = ((∑ k, B k.1 k.2 * z k : ℤ) : ℚ) := by
              simp [card_abs_prod_le_lem, l, Fintype.sum_prod_type, mul_comm]
            rw [this, h0]; simp
          | zero => simp [card_abs_prod_le_lem]
          | add y₁ y₂ _ _ h₁ h₂ => rw [matrix_eq_lem_2280, h₁, h₂, add_zero]
          | smul c y _ h => rw [matrix_linear_eq_lem_4934, h, mul_zero]
        have hpx : card_abs_prod_le_lem l x = 0 := by
          by_contra coeff_ne_zero_of_val_lem
          obtain ⟨y, hy, hy'⟩ := hno l h_step_hyp_16512 coeff_ne_zero_of_val_lem
          exact hy' (h_mem_hyp_2832 y (hU hy))
        have hsum : ∑ k, (z k : ℚ) * x k.1 k.2 = card_abs_prod_le_lem l x := by simp [card_abs_prod_le_lem, l, Fintype.sum_prod_type]
        show ∑ k, (z k : ℚ) * x k.1 k.2 = 0
        rw [hsum]; exact hpx
      | zero => simp
      | add y₁ y₂ _ _ h₁ h₂ =>
        rw [show ∑ k, (y₁ + y₂) k * x k.1 k.2 = ∑ k, y₁ k * x k.1 k.2 + ∑ k, y₂ k * x k.1 k.2 by
          simp [add_mul, Finset.sum_add_distrib], h₁, h₂, add_zero]
      | smul c y _ h =>
        rw [show ∑ k, (c • y) k * x k.1 k.2 = c * ∑ k, y k * x k.1 k.2 by
          simp [Finset.mul_sum, mul_assoc], h, mul_zero]
    have h1 := h_mem_hyp_1406 artinGaloisDef_864 h_mem_hyp_2074
    have hfx : f x = ∑ k, artinGaloisDef_864 k * x k.1 k.2 := by
      rw [sum_eq_of_matrix_lem_162 f x, Fintype.sum_prod_type]; simp only [artinGaloisDef_864]; simp [mul_comm]
    apply hφ
    change f x = 0
    rw [hfx]; exact h1
end OptimalSubvarieties.MatrixLinearNs74
end
section
namespace OptimalSubvarieties.MatrixLinearNs74
open Matrix OptimalSubvarieties MatrixLinearNs2372
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem matrix_linear_eq_lem_5432 (h1 : OptimalSubvarieties.IsMatrixLinearIffPred110) (h2 : OptimalSubvarieties.IsMatrixLinearIffPred122) : OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840.IsSubmoduleExistsPred58 := by
  intro g r R₀ hF₀
  have h_eq_hyp_5132 := (h1 g r).1 ℚ
  have artin_galois_eq_lem_782 := (h1 g r).2.2.2
  obtain ⟨-, h_step_hyp_31274, h_step_hyp_1648⟩ := (h2 g r).1 ℚ
  have matrix_linear_eq_lem_13418 : linearRecurrenceDef (0 : ℚ) (0 : AbelianHeightsNs14 g ℚ) (0 : MatrixLinearNs2262 g r ℚ) 0 = 0 := by
    have := (h_eq_hyp_5132 0 0 1 0 0 0 0 0 0).1; simpa using this
  have matrix_linear_eq_lem_9388 : ∀ (t c : ℚ) (a : AbelianHeightsNs14 g ℚ) (v : MatrixLinearNs2262 g r ℚ) (S : MatrixLinearNs1734 r ℚ), t • linearRecurrenceDef c a v S = linearRecurrenceDef (t * c) (t • a) (t • v) (t • S) := by
    intro t c a v S
    have := (h_eq_hyp_5132 0 c t 0 a 0 v 0 S).1; rw [matrix_linear_eq_lem_13418, zero_add] at this; simpa using this
  have matrix_linear_eq_lem_9472 : ∀ (c c' : ℚ) (a a' : AbelianHeightsNs14 g ℚ) (v v' : MatrixLinearNs2262 g r ℚ) (S S' : MatrixLinearNs1734 r ℚ), linearRecurrenceDef c a v S + linearRecurrenceDef c' a' v' S' = linearRecurrenceDef (c + c') (a + a') (v + v') (S + S') := by
    intro c c' a a' v v' S S'
    have := (h_eq_hyp_5132 c c' 1 a a' v v' S S').1; simpa using this
  set C := 2 * (g + r) + 2 with hC
  refine ⟨(C + 1) * 8, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 hF₀.s)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hF₀.matrix_linear_mem_of_mvpoly_poly_lem_134 ?_)
    rw [hC]
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), ?_, ?_⟩
  ·
    intro N q V₀ S₀ 𝔥 MatrixLinearNs540 L 𝔮 hG
    obtain ⟨polynomial_rings_eq_lem_1442, h_dvd_hyp_110, -, h_step_hyp_53970, h_eq_hyp_2056, h_eq_hyp_688, h_mem_hyp_1386, h_iff_hyp_74, val_fld_3706, hL⟩ := hG
    set Y : ℤ := (C : ℤ) * ((N : ℤ) + 2) with hY
    have val_fld_4070 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    have val_fld_1540 : (2 : ℤ) ≤ C := by simp [hC]; omega
    have h_mem_hyp_2608 : 0 ≤ Y := by positivity
    have h_le_hyp_11368 : 1 ≤ Y := by nlinarith
    have h_mem_hyp_2592 : 2 ≤ Y := by nlinarith
    have h_ideal_eq_hyp_24 : (N : ℤ) ≤ Y := by nlinarith
    have h_le_hyp_11268 : (q : ℤ) ≤ N := by exact_mod_cast h_dvd_hyp_110
    have h_step_hyp_23164 : (0 : ℤ) < q := by exact_mod_cast polynomial_rings_eq_lem_1442
    have h_step_hyp_18246 : 2 * (N : ℤ) ≤ Y := by nlinarith
    have h_step_hyp_6388 : (2 * g + 1 : ℤ) ≤ Y := by simp only [hY, hC]; push_cast; nlinarith
    have hcard : (Fintype.card (artinGaloisDef_1040 g) : ℤ) ≤ Y := by
      simp only [artinGaloisDef_1040, Fintype.card_sum, Fintype.card_fin]; simp only [hY, hC]; push_cast; nlinarith
    have matrix_eq_zero_lem_168 : IsMatrixAbsMatrixLePred (Y ^ 0) (J (Fin g) ℤ) := by rw [pow_zero]; exact matrix_abs_lt_lem_78
    have h_step_hyp_33798 : IsMatrixAbsMatrixLePred (Y ^ 1) V₀ := fun i j => by rw [pow_one]; exact (h_step_hyp_53970 i j).trans h_ideal_eq_hyp_24
    have h_step_hyp_29332 : IsMatrixAbsMatrixLePred (Y ^ 1) S₀ := fun i j => by rw [pow_one]; exact (h_eq_hyp_2056 i j).trans h_ideal_eq_hyp_24
    have h_step_hyp_4534 : (q : ℚ) ≠ 0 := by exact_mod_cast polynomial_rings_eq_lem_1442.ne'
    set b : MatrixLinearNs2262 g r ℚ := OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840.matrixMatrixDef_222 q V₀ with hb
    set c : MatrixLinearNs1734 r ℚ := OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840.matrixMatrixDef_222 q S₀ with hc
    have h_step_hyp_15584 : V₀.map (Int.cast : ℤ → ℚ) = (q : ℚ) • b := by
      rw [hb, OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840.matrixMatrixDef_222, smul_smul, mul_inv_cancel₀ h_step_hyp_4534, one_smul]
    have hSc : S₀.map (Int.cast : ℤ → ℚ) = (q : ℚ) • c := by
      rw [hc, OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840.matrixMatrixDef_222, smul_smul, mul_inv_cancel₀ h_step_hyp_4534, one_smul]
    obtain ⟨-, mvpoly_poly_tot_deg_le_lem_206, hconj⟩ := h_step_hyp_1648 1 (one_mem _) b c
    have h_step_hyp_14612 : combinatorics_graph_eq_lem_20 1 b c * combinatorics_graph_eq_lem_20 1 (-b) (-c) = 1 := by
      rw [mvpoly_poly_tot_deg_le_lem_206]; simp [matrixLinearDef_962, h_step_hyp_31274]
    have h_step_hyp_52614 : combinatorics_graph_eq_lem_20 1 (-b) (-c) * combinatorics_graph_eq_lem_20 1 b c = 1 := by
      obtain ⟨-, h_step_hyp_43992, -⟩ := h_step_hyp_1648 1 (one_mem _) (-b) (-c)
      rw [h_step_hyp_43992]; simp [matrixLinearDef_962, h_step_hyp_31274]
    have hinv : (combinatorics_graph_eq_lem_20 1 b c)⁻¹ = combinatorics_graph_eq_lem_20 1 (-b) (-c) := Matrix.inv_eq_right_inv h_step_hyp_14612
    have hφ : ∀ (t : ℚ) (a : AbelianHeightsNs14 g ℚ) (v : MatrixLinearNs2262 g r ℚ) (S : MatrixLinearNs1734 r ℚ), PolynomialRingsNs660 a → combinatorics_graph_eq_lem_20 1 b c * linearRecurrenceDef t a v S * (combinatorics_graph_eq_lem_20 1 b c)⁻¹ =
        linearRecurrenceDef t a (v - a * b + t • b) (S + matrixLinearDef_962 b v - (2 : ℚ)⁻¹ • matrixLinearDef_962 b (a * b) + (2 * t) • c) := by
      intro t a v S ha
      rw [hconj t a v S ha, Matrix.mul_assoc, hinv, h_step_hyp_14612, Matrix.mul_one]
      simp
    have h_le_hyp_13740 := (artin_galois_eq_lem_782 true 𝔥 MatrixLinearNs540 L h_eq_hyp_688).1
    have h_step_hyp_49390 : ∀ (t : ℚ) (a : AbelianHeightsNs14 g ℚ) (v : MatrixLinearNs2262 g r ℚ) (S : MatrixLinearNs1734 r ℚ), a ∈ 𝔥 → v ∈ MatrixLinearNs540 → S ∈ L →
        combinatorics_graph_eq_lem_20 1 b c * linearRecurrenceDef t a v S * (combinatorics_graph_eq_lem_20 1 b c)⁻¹ ∈ 𝔮.toSubmodule := by
      intro t a v S ha core_arithmetic_eq_lem_15176 hS
      exact (h_mem_hyp_1386 _).1 ((h_le_hyp_13740 _).2 ⟨t, by simp, a, ha, v, core_arithmetic_eq_lem_15176, S, hS, rfl⟩)
    have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ {k : ℕ} (M : AbelianHeightsNs14 (g + r) ℤ), k ≤ 8 → IsMatrixAbsMatrixLePred (Y ^ k) M →
        ∀ i j, |M i j| ≤ (((N + 2) ^ ((C + 1) * 8) : ℕ) : ℤ) :=
      fun M hk h i j => (h i j).trans (matrix_linear_le_lem_1064 g r N hk)
    have h_step_hyp_512 : ∀ P Q : AbelianHeightsNs14 (g + r) ℚ, combinatorics_graph_eq_lem_20 1 b c * (P + Q) * (combinatorics_graph_eq_lem_20 1 b c)⁻¹ =
        combinatorics_graph_eq_lem_20 1 b c * P * (combinatorics_graph_eq_lem_20 1 b c)⁻¹ + combinatorics_graph_eq_lem_20 1 b c * Q * (combinatorics_graph_eq_lem_20 1 b c)⁻¹ := by
      intro P Q; simp [Matrix.mul_add, Matrix.add_mul]
    have conj_smul : ∀ (t : ℚ) (P : AbelianHeightsNs14 (g + r) ℚ), combinatorics_graph_eq_lem_20 1 b c * (t • P) * (combinatorics_graph_eq_lem_20 1 b c)⁻¹ =
        t • (combinatorics_graph_eq_lem_20 1 b c * P * (combinatorics_graph_eq_lem_20 1 b c)⁻¹) := by
      intro t P; simp [Matrix.mul_smul, Matrix.smul_mul]
    have artin_galois_eq_zero_lem_368 : combinatorics_graph_eq_lem_20 1 b c * (0 : AbelianHeightsNs14 (g + r) ℚ) * (combinatorics_graph_eq_lem_20 1 b c)⁻¹ = 0 := by simp
    intro A hA
    have h_step_hyp_31534 : combinatorics_graph_eq_lem_20 1 b c * (combinatorics_graph_eq_lem_20 1 (-b) (-c) * A * combinatorics_graph_eq_lem_20 1 b c) * (combinatorics_graph_eq_lem_20 1 b c)⁻¹ = A := by
      rw [hinv]; simp only [← Matrix.mul_assoc]; rw [h_step_hyp_14612, Matrix.one_mul, Matrix.mul_assoc, h_step_hyp_14612, Matrix.mul_one]
    have h_le_hyp_15196 : combinatorics_graph_eq_lem_20 1 (-b) (-c) * A * combinatorics_graph_eq_lem_20 1 b c ∈ mk true 𝔥 MatrixLinearNs540 L := (h_mem_hyp_1386 _).2 (by rw [h_step_hyp_31534]; exact hA)
    obtain ⟨t, -, a, ha, v, core_arithmetic_eq_lem_15176, S, hS, hXe⟩ := (h_le_hyp_13740 _).1 h_le_hyp_15196
    have h_exists_hyp_268 : linearRecurrenceDef t a v S = t • linearRecurrenceDef 1 0 0 0 + linearRecurrenceDef 0 a 0 0 + linearRecurrenceDef 0 0 v 0 + linearRecurrenceDef 0 0 0 S := by
      rw [matrix_linear_eq_lem_9388, matrix_linear_eq_lem_9472, matrix_linear_eq_lem_9472, matrix_linear_eq_lem_9472]; simp
    rw [← h_step_hyp_31534, hXe, h_exists_hyp_268, h_step_hyp_512, h_step_hyp_512, h_step_hyp_512, conj_smul]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_) ?_) ?_
    ·
      refine submodule_matrix_abs_exists_lem_2 (q : ℚ) h_step_hyp_4534 (h_step_hyp_49390 1 0 0 0 𝔥.zero_mem MatrixLinearNs540.zero_mem L.zero_mem) (matrixLinearDef_1142 q 0 V₀ ((2 : ℤ) • S₀)) ?_ ?_
      · have h_step_hyp_6958 : IsMatrixAbsMatrixLePred (Y ^ 2) ((2 : ℤ) • S₀) := matrix_linear_prop_of_matrix_abs_lem_8 h_mem_hyp_2608 2 (by rw [pow_one]; norm_num; linarith) h_step_hyp_29332
        refine supp_coeff_le_of_mvpoly_poly_lem_80 _ (show 3 ≤ 8 by norm_num) (matrix_linear_prop_of_abs_lem_6 h_mem_hyp_2608 h_step_hyp_6388 ?_ (matrix_abs_le_lem_8 (pow_nonneg h_mem_hyp_2608 2)) (matrix_le_lem_18 h_le_hyp_11368 h_step_hyp_33798 (by norm_num)) h_step_hyp_6958)
        rw [abs_of_pos h_step_hyp_23164]; nlinarith
      · rw [matrix_linear_eq_lem_5534, hφ 1 0 0 0 matrix_linear_le_lem_1696, matrix_linear_eq_lem_9388, h_step_hyp_15584, matrix_eq_lem_2622, hSc]
        congr 1 <;> simp [matrixLinearDef_962] <;> module
    ·
      refine submodule_mem_lem_42 _ (fun a => combinatorics_graph_eq_lem_20 1 b c * linearRecurrenceDef 0 a 0 0 * (combinatorics_graph_eq_lem_20 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ a (h_iff_hyp_74 ha)
      · beta_reduce; rw [matrix_linear_eq_lem_13418]; exact artin_galois_eq_zero_lem_368
      · intro x y; beta_reduce; rw [← h_step_hyp_512, matrix_linear_eq_lem_9472]; simp
      · intro s x; beta_reduce; rw [← conj_smul, matrix_linear_eq_lem_9388]; simp
      rintro a₀ ⟨ha₀, A₀, hA₀, rfl⟩
      have h_step_hyp_54282 : IsMatrixAbsMatrixLePred (Y ^ 1) A₀ := fun i j => by rw [pow_one]; exact (hA₀ i j).trans h_ideal_eq_hyp_24
      refine submodule_matrix_abs_exists_lem_2 (2 * (q : ℚ) ^ 2) (by positivity) (h_step_hyp_49390 0 _ 0 0 ha₀ MatrixLinearNs540.zero_mem L.zero_mem)
        (matrixLinearDef_1142 0 ((2 * (q : ℤ) ^ 2) • A₀) (-((2 * (q : ℤ)) • (A₀ * V₀))) (-matrixLinearDef_748 V₀ (A₀ * V₀))) ?_ ?_
      · have h_step_hyp_1986 : IsMatrixAbsMatrixLePred (Y ^ 3) (A₀ * V₀) := matrix_linear_prop_of_matrix_card_lem_4 h_mem_hyp_2608 hcard h_step_hyp_54282 h_step_hyp_33798
        have h_eq_hyp_8490 : IsMatrixAbsMatrixLePred (Y ^ 7) ((2 * (q : ℤ) ^ 2) • A₀) := matrix_le_lem_18 h_le_hyp_11368 (matrix_linear_prop_of_matrix_abs_lem_8 h_mem_hyp_2608 _ (by
          rw [abs_of_pos (by positivity)]; nlinarith) h_step_hyp_54282 : IsMatrixAbsMatrixLePred (Y ^ (2 + 1)) _) (by norm_num)
        have h2' : IsMatrixAbsMatrixLePred (Y ^ 7) (-((2 * (q : ℤ)) • (A₀ * V₀))) := matrix_eq_lem_726 (matrix_le_lem_18 h_le_hyp_11368 (matrix_linear_prop_of_matrix_abs_lem_8 h_mem_hyp_2608 _ (by
          rw [pow_one, abs_of_pos (by positivity)]; nlinarith) h_step_hyp_1986 : IsMatrixAbsMatrixLePred (Y ^ (1 + 3)) _) (by norm_num))
        have h_ideal_hyp_152 : IsMatrixAbsMatrixLePred (Y ^ 6) ((A₀ * V₀)ᵀ * J (Fin g) ℤ * V₀) :=
          matrix_linear_prop_of_matrix_card_lem_4 h_mem_hyp_2608 hcard (matrix_linear_prop_of_matrix_card_lem_4 h_mem_hyp_2608 hcard (matrix_eq_lem_1546 h_step_hyp_1986) matrix_eq_zero_lem_168) h_step_hyp_33798
        have h_step_hyp_9642 : IsMatrixAbsMatrixLePred (Y ^ 6) (V₀ᵀ * J (Fin g) ℤ * (A₀ * V₀)) :=
          matrix_linear_prop_of_matrix_card_lem_4 h_mem_hyp_2608 hcard (matrix_linear_prop_of_matrix_card_lem_4 h_mem_hyp_2608 hcard (matrix_eq_lem_1546 h_step_hyp_33798) matrix_eq_zero_lem_168) h_step_hyp_1986
        have h_eq_hyp_9622 : IsMatrixAbsMatrixLePred (Y ^ 7) (-matrixLinearDef_748 V₀ (A₀ * V₀)) := matrix_eq_lem_726 (matrix_linear_prop_of_matrix_lem_72 h_mem_hyp_2592 h_ideal_hyp_152 h_step_hyp_9642)
        exact supp_coeff_le_of_mvpoly_poly_lem_80 _ (show 8 ≤ 8 by norm_num) (matrix_linear_prop_of_abs_lem_6 h_mem_hyp_2608 h_step_hyp_6388 (by simp; positivity) h_eq_hyp_8490 h2' h_eq_hyp_9622)
      · rw [matrix_linear_eq_lem_5534, hφ 0 _ 0 0 (h_eq_hyp_688.1 _ ha₀), matrix_linear_eq_lem_9388, matrix_eq_lem_2622, matrix_eq_lem_756, matrix_eq_lem_2622, matrix_linear_eq_of_matrix_lem_1034, matrix_eq_lem_756,
          matrix_eq_lem_806, matrix_linear_eq_of_matrix_lem_1034, h_step_hyp_15584]
        congr 1
        · simp
        · push_cast; rfl
        · erw [Matrix.mul_smul]; push_cast; module
        · erw [Matrix.mul_smul]; rw [matrix_eq_zero_lem_96, matrix_linear_eq_zero_lem_1008]; push_cast; module
    ·
      refine submodule_mem_lem_42 _ (fun v => combinatorics_graph_eq_lem_20 1 b c * linearRecurrenceDef 0 0 v 0 * (combinatorics_graph_eq_lem_20 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ v (val_fld_3706 core_arithmetic_eq_lem_15176)
      · beta_reduce; rw [matrix_linear_eq_lem_13418]; exact artin_galois_eq_zero_lem_368
      · intro x y; beta_reduce; rw [← h_step_hyp_512, matrix_linear_eq_lem_9472]; simp
      · intro s x; beta_reduce; rw [← conj_smul, matrix_linear_eq_lem_9388]; simp
      rintro v₁ ⟨hv₁, V₁, hV₁, rfl⟩
      have h_step_hyp_24804 : IsMatrixAbsMatrixLePred (Y ^ 1) V₁ := fun i j => by rw [pow_one]; exact (hV₁ i j).trans h_ideal_eq_hyp_24
      refine submodule_matrix_abs_exists_lem_2 (q : ℚ) h_step_hyp_4534 (h_step_hyp_49390 0 0 _ 0 𝔥.zero_mem hv₁ L.zero_mem) (matrixLinearDef_1142 0 0 ((q : ℤ) • V₁) (matrixLinearDef_748 V₀ V₁)) ?_ ?_
      · have h_eq_hyp_8490 : IsMatrixAbsMatrixLePred (Y ^ 5) ((q : ℤ) • V₁) := matrix_le_lem_18 h_le_hyp_11368 (matrix_linear_prop_of_matrix_abs_lem_8 h_mem_hyp_2608 _ (by
          rw [pow_one, abs_of_pos h_step_hyp_23164]; linarith) h_step_hyp_24804 : IsMatrixAbsMatrixLePred (Y ^ (1 + 1)) _) (by norm_num)
        have h_ideal_hyp_152 : IsMatrixAbsMatrixLePred (Y ^ 4) (V₁ᵀ * J (Fin g) ℤ * V₀) := matrix_linear_prop_of_matrix_card_lem_4 h_mem_hyp_2608 hcard (matrix_linear_prop_of_matrix_card_lem_4 h_mem_hyp_2608 hcard (matrix_eq_lem_1546 h_step_hyp_24804) matrix_eq_zero_lem_168) h_step_hyp_33798
        have h_step_hyp_9642 : IsMatrixAbsMatrixLePred (Y ^ 4) (V₀ᵀ * J (Fin g) ℤ * V₁) := matrix_linear_prop_of_matrix_card_lem_4 h_mem_hyp_2608 hcard (matrix_linear_prop_of_matrix_card_lem_4 h_mem_hyp_2608 hcard (matrix_eq_lem_1546 h_step_hyp_33798) matrix_eq_zero_lem_168) h_step_hyp_24804
        exact supp_coeff_le_of_mvpoly_poly_lem_80 _ (show 6 ≤ 8 by norm_num) (matrix_linear_prop_of_abs_lem_6 h_mem_hyp_2608 h_step_hyp_6388 (by simp; positivity) (matrix_abs_le_lem_8 (pow_nonneg h_mem_hyp_2608 5)) h_eq_hyp_8490
          (matrix_linear_prop_of_matrix_lem_72 h_mem_hyp_2592 h_ideal_hyp_152 h_step_hyp_9642))
      · rw [matrix_linear_eq_lem_5534, hφ 0 0 _ 0 matrix_linear_le_lem_1696, matrix_linear_eq_lem_9388, matrix_eq_lem_2622, matrix_eq_lem_806, h_step_hyp_15584]
        congr 1
        · simp
        · simp
        · simp
        · rw [← one_smul ℚ (V₁.map (Int.cast : ℤ → ℚ)), matrix_eq_zero_lem_96]; simp [matrixLinearDef_962]
    ·
      refine submodule_mem_lem_42 _ (fun S => combinatorics_graph_eq_lem_20 1 b c * linearRecurrenceDef 0 0 0 S * (combinatorics_graph_eq_lem_20 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ S (hL hS)
      · beta_reduce; rw [matrix_linear_eq_lem_13418]; exact artin_galois_eq_zero_lem_368
      · intro x y; beta_reduce; rw [← h_step_hyp_512, matrix_linear_eq_lem_9472]; simp
      · intro s x; beta_reduce; rw [← conj_smul, matrix_linear_eq_lem_9388]; simp
      rintro S₁ ⟨hS₁, S₂, hS₂, rfl⟩
      have h_step_hyp_56436 : IsMatrixAbsMatrixLePred (Y ^ 1) S₂ := fun i j => by rw [pow_one]; exact (hS₂ i j).trans h_ideal_eq_hyp_24
      refine submodule_matrix_abs_exists_lem_2 1 one_ne_zero (h_step_hyp_49390 0 0 0 _ 𝔥.zero_mem MatrixLinearNs540.zero_mem hS₁) (matrixLinearDef_1142 0 0 0 S₂) ?_ ?_
      · exact supp_coeff_le_of_mvpoly_poly_lem_80 _ (show 2 ≤ 8 by norm_num) (matrix_linear_prop_of_abs_lem_6 h_mem_hyp_2608 h_step_hyp_6388 (by rw [abs_zero]; exact pow_nonneg h_mem_hyp_2608 _) (matrix_abs_le_lem_8 (pow_nonneg h_mem_hyp_2608 1))
          (matrix_abs_le_lem_8 (pow_nonneg h_mem_hyp_2608 1)) h_step_hyp_56436)
      · rw [matrix_linear_eq_lem_5534, hφ 0 0 0 _ matrix_linear_le_lem_1696, one_smul]; simp [matrixLinearDef_962]
  ·
    intro N γ 𝔮 val_fld_1926 hγ h_eq_hyp_1808 h_mem_hyp_1386 hS'
    set Y : ℤ := (C : ℤ) * ((N : ℤ) + 2) with hY
    have val_fld_4070 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    have val_fld_1540 : (2 : ℤ) ≤ C := by simp [hC]; omega
    have h_mem_hyp_2608 : 0 ≤ Y := by positivity
    have h_ideal_eq_hyp_24 : (N : ℤ) ≤ Y := by nlinarith
    have hcard : (Fintype.card (artinGaloisDef_1040 (g + r)) : ℤ) ≤ Y := by
      simp only [artinGaloisDef_1040, Fintype.card_sum, Fintype.card_fin]; push_cast; simp only [hC] at hY ⊢; push_cast at hY ⊢; nlinarith
    have h_step_hyp_49466 : IsMatrixAbsMatrixLePred (Y ^ 1) γ.1 := fun i j => by
      have := hγ i j; rw [Int.norm_eq_abs] at this
      have : |γ.1 i j| ≤ (N : ℤ) := by exact_mod_cast this
      rw [pow_one]; exact this.trans h_ideal_eq_hyp_24
    have h_step_hyp_51846 : IsMatrixAbsMatrixLePred (Y ^ 1) γ⁻¹.1 := fun i j => by
      have := h_eq_hyp_1808 i j; rw [Int.norm_eq_abs] at this
      have : |γ⁻¹.1 i j| ≤ (N : ℤ) := by exact_mod_cast this
      rw [pow_one]; exact this.trans h_ideal_eq_hyp_24
    have IsConvexMeasureExistsPred82 : γ⁻¹.1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
    have h_zmod_eq_hyp_20 : combinatoricsGraphDef_32 γ⁻¹.1 * combinatoricsGraphDef_32 γ.1 = 1 := by
      rw [show combinatoricsGraphDef_32 γ⁻¹.1 * combinatoricsGraphDef_32 γ.1 = (γ⁻¹.1 * γ.1).map (Int.cast : ℤ → ℚ) from (matrix_linear_eq_of_matrix_lem_1034 _ _).symm, IsConvexMeasureExistsPred82]
      ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    have hZ' : γ.1 * γ⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
    have h_step_hyp_8310 : combinatoricsGraphDef_32 γ.1 * combinatoricsGraphDef_32 γ⁻¹.1 = 1 := by
      rw [show combinatoricsGraphDef_32 γ.1 * combinatoricsGraphDef_32 γ⁻¹.1 = (γ.1 * γ⁻¹.1).map (Int.cast : ℤ → ℚ) from (matrix_linear_eq_of_matrix_lem_1034 _ _).symm, hZ']
      ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    have hinv : (combinatoricsGraphDef_32 γ.1)⁻¹ = combinatoricsGraphDef_32 γ⁻¹.1 := Matrix.inv_eq_left_inv h_zmod_eq_hyp_20
    intro A hA
    have hA' : combinatoricsGraphDef_32 γ.1 * A * (combinatoricsGraphDef_32 γ.1)⁻¹ ∈ val_fld_1926.toSubmodule := (h_mem_hyp_1386 A).1 hA
    have h_step_hyp_16948 : combinatoricsGraphDef_32 γ⁻¹.1 * (combinatoricsGraphDef_32 γ.1 * A * (combinatoricsGraphDef_32 γ.1)⁻¹) * combinatoricsGraphDef_32 γ.1 = A := by
      rw [hinv]; simp only [← Matrix.mul_assoc]; rw [h_zmod_eq_hyp_20, Matrix.one_mul, Matrix.mul_assoc, h_zmod_eq_hyp_20, Matrix.mul_one]
    rw [← h_step_hyp_16948]
    refine submodule_mem_lem_42 _ (fun X => combinatoricsGraphDef_32 γ⁻¹.1 * X * combinatoricsGraphDef_32 γ.1) _
      (by simp) (fun x y => by simp [Matrix.mul_add, Matrix.add_mul])
      (fun t x => by simp [Matrix.mul_smul, Matrix.smul_mul]) ?_ _ (hS' hA')
    · rintro X ⟨hX, B, hB, rfl⟩
      have val_fld_1154 : IsMatrixAbsMatrixLePred (Y ^ 1) B := fun i j => by rw [pow_one]; exact (hB i j).trans h_ideal_eq_hyp_24
      refine submodule_matrix_abs_exists_lem_2 1 one_ne_zero ?_ (γ⁻¹.1 * B * γ.1) ?_ ?_
      · show _ ∈ 𝔮
        refine (h_mem_hyp_1386 _).2 ?_
        rw [hinv]; simp only [← Matrix.mul_assoc]; rw [h_step_hyp_8310, Matrix.one_mul, Matrix.mul_assoc, h_step_hyp_8310, Matrix.mul_one]
        exact hX
      · intro i j
        have hb := matrix_linear_prop_of_matrix_card_lem_4 h_mem_hyp_2608 hcard (matrix_linear_prop_of_matrix_card_lem_4 h_mem_hyp_2608 hcard h_step_hyp_51846 val_fld_1154) h_step_hyp_49466 i j
        exact hb.trans (matrix_linear_le_lem_1064 g r N (by norm_num))
      · rw [one_smul, matrix_linear_eq_of_matrix_lem_1034, matrix_linear_eq_of_matrix_lem_1034]; rfl
end OptimalSubvarieties.MatrixLinearNs74
end
section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix MatrixLinearNs2372
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314)
open OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840 (MatrixLinearNs98 IsSubmoduleExistsPred94 ArtinGaloisStruct484)
open OptimalSubvarieties.MatrixLinearNs1842.G (coreArithmeticDef_926 submodule_matrix_mem_lem_40 matrix_linear_mem_of_submodule_matrix_lem_44 matrix_linear_mem_of_submodule_matrix_lem_12 matrix_eq_lem_2582 matrix_linear_eq_of_matrix_lem_498 abs_lt_lem_436)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem matrix_linear_eq_lem_656 (l1 : coefficientNorm) (e1 : MatrixLinearNs790.SubmoduleMatrixCardStruct4) : MatrixLinearNs1840.IsSubmoduleExistsPred48 := by
  intro g r R₀ hF₀
  obtain ⟨c, k₁, e1⟩ := e1 (artinGaloisDef_1040 g × Fin r) R₀ hF₀.matrix_linear_mem_of_mvpoly_poly_lem_134 (by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hF₀.c (by omega) (by omega))
  refine ⟨2 * c, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 1) k₁)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 1) hF₀.matrix_linear_mem_of_mvpoly_poly_lem_134 ?_)
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), fun 𝔥 B τ X hX h_iff_hyp_74 hb hB => ?_⟩
  obtain ⟨a1, a2, a3, -⟩ := (l1 g).1 τ h_iff_hyp_74.1
  have matrixDef_724 : ∀ (R : Type) [CommRing R], J (Fin g) R ⊗ₖ (1 : Matrix (Fin r) (Fin r) R) * J (Fin g) R ⊗ₖ 1 = -1 :=
    fun R _ => by rw [matrix_eq_lem_2986, J_squared, matrix_eq_lem_2278, one_kronecker_one]
  have MatrixLinearNs2500 : (J (Fin g) ℤ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℤ)).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ ⊗ₖ 1 :=
    (matrix_eq_lem_2608 (Int.castRingHom ℝ) _).trans (congrArg (· ⊗ₖ 1) (map_J _ (Int.castRingHom ℝ)))
  have prop_fld_1170 : ∀ (A : Matrix (artinGaloisDef_1040 g × Fin r) (artinGaloisDef_1040 g × Fin r) ℝ) x y,
      MatrixLinearNs790.artinGaloisDef_26 (J (Fin g) ℤ ⊗ₖ 1) (A *ᵥ x) y = x ⬝ᵥ (Aᵀ * J (Fin g) ℝ ⊗ₖ 1) *ᵥ y := fun A x y => by
    rw [MatrixLinearNs790.artinGaloisDef_26, MatrixLinearNs2500, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  have witt_subspace_eq_lem_336 : (artinGaloisDef_132 τ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ * J (Fin g) ℝ ⊗ₖ 1 = matrixMatrixDef_250 τ ⊗ₖ 1 := by
    rw [matrix_eq_lem_2860, matrix_eq_lem_2986, eq_neg_of_add_eq_zero_left a2]; rfl
  have core_arithmetic_exists_lem_182 := a3.kronecker (PosDef.one (n := Fin r) (R := ℝ))
  have keep : ∀ Y ∈ matrixLinearDef_666 𝔥, ∀ y ∈ submoduleMatrixSubmoduleDef ℝ B, Y * y ∈ submoduleMatrixSubmoduleDef ℝ B := fun Y hY y hy =>
    MatrixLinearNs2372.CoreArithmeticNs3844.submodule_mem_lem_272 (⟨⟨(· * y), fun _ _ => Matrix.add_mul _ _ _⟩, fun _ _ => Matrix.smul_mul _ _ _⟩ : AbelianHeightsNs14 g ℝ →ₗ[ℝ] _) hY (by
      rintro _ ⟨A, hA, rfl⟩
      exact matrix_linear_mem_of_submodule_matrix_lem_44 ⟨⟨(coreArithmeticDef_926 ℝ A * ·), fun _ _ => Matrix.mul_add _ _ _⟩, fun _ _ => Matrix.mul_smul _ _ _⟩ _
        (fun b hb => (matrix_eq_lem_2582 (K := ℝ) A b).subst (motive := (· ∈ submoduleMatrixSubmoduleDef ℝ B)) (submodule_matrix_mem_lem_40 (hB A hA b hb))) y hy)
  have h_step_hyp_62730 : ∀ Y ∈ matrixLinearDef_666 𝔥, ∀ x ∈ (submoduleMatrixSubmoduleDef ℝ B).comap (prodDef_68 g r ℝ).toLinearMap,
      (Y ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ x ∈ (submoduleMatrixSubmoduleDef ℝ B).comap (prodDef_68 g r ℝ).toLinearMap := fun Y hY x hx => by
    show prodDef_68 g r ℝ _ ∈ submoduleMatrixSubmoduleDef ℝ B
    rw [matrix_eq_lem_326]; exact keep Y hY _ hx
  obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70, -, core_arithmetic_iff_lem_736⟩ := e1 (J (Fin g) ℤ ⊗ₖ 1) (artinGaloisDef_132 τ ⊗ₖ 1) ((submoduleMatrixSubmoduleDef ℝ B).comap (prodDef_68 g r ℝ).toLinearMap) X
    ⟨by rw [matrix_eq_lem_2860, J_transpose, matrix_eq_lem_2278], isUnit_det_of_left_inverse (B := -(J (Fin g) ℤ ⊗ₖ 1)) (by rw [neg_mul, matrixDef_724, neg_neg]),
      by rw [matrix_eq_lem_2986, a1, matrix_eq_lem_2278, one_kronecker_one], fun x y => by
        rw [prop_fld_1170, prop_fld_1170, witt_subspace_eq_lem_336, dotProduct_mulVec, ← mulVec_transpose, (isHermitian_iff_isSymm.1 core_arithmetic_exists_lem_182.1).eq, dotProduct_comm],
      fun x hx => by rw [MatrixLinearNs790.matrixNormSumDef, prop_fld_1170, witt_subspace_eq_lem_336]; simpa using core_arithmetic_exists_lem_182.dotProduct_mulVec_pos hx⟩
    ⟨matrixDef_724 ℤ, by rintro ⟨p | p, j⟩ ⟨q | q, k⟩ <;> simp [J, Matrix.one_apply] <;> split_ifs <;> simp⟩
    (fun a b => by
      simp only [kroneckerMap_apply, Matrix.one_apply]
      split_ifs
      · rw [mul_one]; exact hb _ _
      · rw [mul_zero, abs_zero]; linarith)
    (fun x hx => matrix_linear_mem_of_submodule_matrix_lem_44 (prodDef_68 g r ℝ).symm.toLinearMap _ (fun b hb => by
      obtain ⟨F, hF, z, hz⟩ := PolynomialRingsNs244.prod_exists_lem_4 fun p : artinGaloisDef_1040 g × Fin r => b p.1 p.2
      have e : MatrixLinearNs790.artinGaloisDef_98 z = (F : ℝ) • (prodDef_68 g r ℝ).symm (coreArithmeticDef_926 ℝ b) := funext fun p => by
        show (z p : ℝ) = F * (b p.1 p.2 : ℝ)
        exact_mod_cast (hz p).symm
      refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hF.ne' : (F : ℝ) ≠ 0)).1 (Submodule.subset_span ⟨?_, z, e.symm⟩)
      exact Submodule.smul_mem _ _ (submodule_matrix_mem_lem_40 (K := ℝ) hb)) _ hx) (h_step_hyp_62730 _ h_iff_hyp_74.2.2)
  have cast : ∀ x : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ, coreArithmeticDef_926 ℝ (MatrixLinearNs98 (fun j k => of fun p q => P (p, j) (q, k)) x) =
      prodDef_68 g r ℝ (MatrixLinearNs790.submoduleMatrixMatrixDef_2 P *ᵥ (prodDef_68 g r ℝ).symm (coreArithmeticDef_926 ℝ x)) := fun x => by
    rw [show x = prodDef_68 g r ℚ ((prodDef_68 g r ℚ).symm x) from rfl, matrix_linear_eq_of_matrix_lem_356]
    ext p j
    exact RingHom.map_mulVec (Rat.castHom ℝ) P _ (p, j)
  refine ⟨fun j k => of fun p q => P (p, j) (q, k), fun x => matrix_linear_mem_of_submodule_matrix_lem_12 (K := ℝ) (by rw [cast]; exact p1 _),
    fun x hx => matrix_linear_eq_of_matrix_lem_498 (K := ℝ) ?_, fun j k => ⟨fun p q => ?_, fun A hA => ?_⟩⟩
  · rw [cast, p2 _ (submodule_matrix_mem_lem_40 (K := ℝ) hx)]; rfl
  · rw [← Rat.norm_cast_real, pow_mul]
    exact (core_arithmetic_iff_lem_736 _ _).trans (pow_le_pow_left₀ (by linarith) (by nlinarith) c)
  have s1 : (MatrixLinearNs790.submoduleMatrixMatrixDef_2 P)ᵀ * J (Fin g) ℝ ⊗ₖ 1 = J (Fin g) ℝ ⊗ₖ 1 * MatrixLinearNs790.submoduleMatrixMatrixDef_2 P := ext_iff_mulVec.2 fun y =>
    dotProduct_eq _ _ fun x => by
      rw [dotProduct_comm, ← prop_fld_1170, core_arithmetic_ne_zero_lem_70, MatrixLinearNs790.artinGaloisDef_26, MatrixLinearNs2500, mulVec_mulVec, dotProduct_comm]
  have s2 : (coreArithmeticDef_926 ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ * J (Fin g) ℝ ⊗ₖ 1 = -(J (Fin g) ℝ ⊗ₖ 1 * coreArithmeticDef_926 ℝ A ⊗ₖ 1) := by
    have := congrArg (coreArithmeticDef_926 ℝ) (eq_neg_of_add_eq_zero_left (h_iff_hyp_74.2.1 A hA))
    rw [← neg_mul, matrix_eq_lem_2582, matrix_eq_lem_2582, ← J_transpose, coreArithmeticDef_926, coreArithmeticDef_926, coreArithmeticDef_926, transpose_map, transpose_map] at this
    rw [matrix_eq_lem_2860, matrix_eq_lem_2986, matrix_eq_lem_2986, ← matrix_eq_lem_2278, ← neg_mul, ← J_transpose, ← abs_lt_lem_436 (K := ℝ)]
    exact congrArg (· ⊗ₖ 1) this
  have witt_subspace_eq_lem_2272 : MatrixLinearNs790.submoduleMatrixMatrixDef_2 P * (coreArithmeticDef_926 ℝ A ⊗ₖ 1 * MatrixLinearNs790.submoduleMatrixMatrixDef_2 P) = coreArithmeticDef_926 ℝ A ⊗ₖ 1 * MatrixLinearNs790.submoduleMatrixMatrixDef_2 P := ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact p2 _ (h_step_hyp_62730 _ (Submodule.subset_span ⟨A, hA, rfl⟩) _ (p1 x))
  have witt_subspace_eq_lem_3180 := congrArg transpose witt_subspace_eq_lem_2272
  have witt_subspace_le_lem_560 := matrixDef_724 ℝ
  simp only [transpose_mul] at witt_subspace_eq_lem_3180
  have core_arithmetic_eq_lem_5898 : coreArithmeticDef_926 ℝ A ⊗ₖ 1 * MatrixLinearNs790.submoduleMatrixMatrixDef_2 P = MatrixLinearNs790.submoduleMatrixMatrixDef_2 P * coreArithmeticDef_926 ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) := by
    generalize coreArithmeticDef_926 ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) = a at *
    generalize J (Fin g) ℝ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) = E at *
    generalize MatrixLinearNs790.submoduleMatrixMatrixDef_2 P = p at *
    have t1 : E * (p * (a * p)) = E * (p * a) := by
      linear_combination (norm := noncomm_ring) -(witt_subspace_eq_lem_3180 * E) + pᵀ * aᵀ * s1 + pᵀ * s2 * p - s1 * (a * p) - pᵀ * s2 + s1 * a
    rw [witt_subspace_eq_lem_2272] at t1
    linear_combination (norm := noncomm_ring) -(E * t1) + witt_subspace_le_lem_560 * (a * p) - witt_subspace_le_lem_560 * (p * a)
  refine matrix_linear_eq_of_matrix_lem_498 (K := ℝ) ?_
  rw [matrix_eq_lem_2582, matrix_eq_lem_2582]
  ext p q
  simpa [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := artinGaloisDef_1040 g), Matrix.one_apply, MatrixLinearNs790.submoduleMatrixMatrixDef_2, -Fintype.sum_sum_type] using
    congrFun (congrFun core_arithmetic_eq_lem_5898 (p, j)) (q, k)
end OptimalSubvarieties.MatrixLinearNs1842
end
section
namespace OptimalSubvarieties.MatrixLinearNs1842
open MatrixLinearNs2372 MatrixLinearNs2372.ComplexAnalyticNs108
theorem matrix_linear_eq_lem_13968 (pos : MatrixStruct18) (gram : LinIndepSubmoduleCardStruct) : PrimeCardAbsStruct := by
  classical
  intro p _ R₀ hR₀ hd₀
  obtain ⟨c₀, k₁, hc₀⟩ := gram p R₀ hR₀ hd₀
  refine ⟨(Fintype.card p + 1) * Fintype.card p + 1 + c₀ + Fintype.card p, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 1) k₁)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 hd₀)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 1) hR₀ ?_)
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), fun G _ y A K B hA hy hB hb => ?_⟩
  obtain ⟨w, hw, hs⟩ := pos G p _ A K hA hy
  set ℓ := ((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p with hℓ
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB' : 2 ≤ B ^ (ℓ + 1) := hB.trans (le_self_pow₀ hB1 (Nat.succ_ne_zero _))
  have h1 := fun s : Finset (Fin K) => (hc₀ _ hB').2 ((fun j => y (w j)) '' s) (by
    rintro _ ⟨j, _, rfl⟩ a
    exact hb _ _ (hw j) a)
  choose Δ h0 hle hΔ using h1
  refine ⟨∏ s ∈ Finset.univ.powersetCard (Fintype.card p), Δ s, Finset.prod_pos fun s _ => h0 s, ?_, ?_⟩
  · rw [Nat.cast_prod]
    refine le_trans (b := ∏ _s ∈ (Finset.univ : Finset (Fin K)).powersetCard (Fintype.card p), (B ^ (ℓ + 1)) ^ c₀)
      (by gcongr with s; exact hle s) ?_
    rw [Finset.prod_const, ← pow_mul, ← pow_mul, ← mul_assoc]
    refine pow_le_pow_right₀ hB1 (le_trans (Nat.mul_le_mul_left _ ?_) (combinatorics_graph_le_lem_1966 K _ c₀))
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  intro l hl hN φ
  refine or_iff_not_imp_left.2 fun hφ => ?_
  have ex : ∃ j : ℕ, ¬ ∀ γ, (l : ℤ) ^ (j + 1) ∣ φ (y γ) := by
    obtain ⟨γ, hγ⟩ := not_forall.1 hφ
    refine ⟨(φ (y γ)).natAbs, fun h => hγ (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h γ) ?_)⟩
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact (Nat.lt_succ_self _).trans (Nat.lt_pow_self hl.one_lt)
  obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ : ∃ j : ℕ, (¬ ∀ γ, (l : ℤ) ^ (j + 1) ∣ φ (y γ)) ∧ ∀ γ, (l : ℤ) ^ j ∣ φ (y γ) := by
    refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
    rcases h : Nat.find ex with _ | j
    · simp
    · exact not_not.1 (Nat.find_min ex (m := j) (by omega))
  refine ⟨j, w, fun γ => le_trans ?_ (Nat.le_add_left _ _)⟩
  by_contra hγ
  rw [Set.ncard_eq_toFinset_card'] at hγ
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq (not_le.1 hγ).le
  have core_arithmetic_eq_of_prime_lem_4 : ∀ (k : ℕ) (x : ℤ), (l : ℤ) ^ k ∣ Δ s * x → (l : ℤ) ^ k ∣ x := fun k x =>
    (Nat.prime_iff_prime_int.1 hl).pow_dvd_of_dvd_mul_left k fun h => hN ((Int.natCast_dvd_natCast.1 h).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩)))
  have sp : ∀ ε, matrix_linear_prop_of_prime_lem_26 (y ε) ∈ Submodule.span ℚ (matrix_linear_prop_of_prime_lem_26 '' ((fun j => y (w j)) '' s)) := fun ε => by
    rw [Set.image_image]; exact hs s hcard.ge _
  obtain ⟨M, hM⟩ := hy γ
  let ψ : (p → ℤ) →+ ℤ := φ.comp (AddMonoidHom.id _ + 4 • M)
  have hψ : ∀ ε, ψ (y ε) = φ (y (γ * ε)) := fun ε => by
    rw [hM]
    rfl
  refine mvpolyPolyDef_950 fun δ => core_arithmetic_eq_of_prime_lem_4 _ _ ?_
  have h4 := combinatorics_graph_dvd_of_submodule_lem ψ (m := (l : ℤ) ^ (j + 1)) ?_ (hΔ s _ (sp (γ⁻¹ * δ)))
  · rwa [map_zsmul, hψ, mul_inv_cancel_left, smul_eq_mul] at h4
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨γ', t, a1, a2⟩ := Set.mem_toFinset.1 (hsub hi)
  choose z hz using a1
  have e1 : y (γ * w i) = t • y γ' + (l : ℤ) • z := funext fun a => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hz a]
  have e2 : matrix_linear_prop_of_prime_lem_26 z = (l : ℚ)⁻¹ • (matrix_linear_prop_of_prime_lem_26 (y (γ * w i)) - (t : ℚ) • matrix_linear_prop_of_prime_lem_26 (y γ')) := funext fun a => by
    have : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
    simp only [matrix_linear_prop_of_prime_lem_26, e1, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  have a3 := combinatorics_graph_dvd_of_submodule_lem φ (m := (l : ℤ) ^ j) (by rintro _ ⟨i, -, rfl⟩; exact core_arithmetic_eq_lem_9840 _)
    (hΔ s z (e2 ▸ Submodule.smul_mem _ _ (sub_mem (sp _) (Submodule.smul_mem _ _ (sp _)))))
  rw [map_zsmul, smul_eq_mul] at a3
  rw [hψ, e1, map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, pow_succ']
  exact dvd_add (pow_succ' (l : ℤ) j ▸ a2.mul_left t) (mul_dvd_mul_left _ (core_arithmetic_eq_of_prime_lem_4 _ _ a3))
end OptimalSubvarieties.MatrixLinearNs1842
end
