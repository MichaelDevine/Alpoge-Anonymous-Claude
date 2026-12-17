import Proofs.MvPolynomial.MvpolyMatrixTrace6
import Proofs.IntermediateField.IntermediateFieldMatrixTrace
import Proofs.Matrix.MatrixFinrankSubmodule44
import Proofs.Matrix.MatrixSubmoduleFinset2
import Proofs.Matrix.MatrixTraceSubmoduleLt4
import Proofs.Submodule.SubmoduleFinsetCard4
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly158
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleDefs
set_option autoImplicit false
noncomputable section
section
namespace aux_sym_2832.AuxNs233
open Matrix aux_sym_2832.aux_sym_7288.aux_sym_7279
theorem aux_lem_7968 (hC : aux_sym_2832.submoduleCardSumDef_3) : auxDef_13299 := by
  intro m n _ _ R₀ hR₀ hd₀
  classical
  obtain ⟨e₁, k₁, he₁⟩ := hC (m × n) R₀ hR₀ (by rwa [Fintype.card_prod])
  set d := Fintype.card m * Fintype.card n with hd
  refine ⟨e₁ + 2 * d * d + 1, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 10) k₁)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 10 hd₀)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 10) hR₀ ?_)
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), fun N => ⟨?_, ?_⟩⟩
  · refine ⟨(Fintype.piFinset fun _ : Fin d => matrixFinsetDef_3 (m := m) (n := n) N).image
      (fun f => Submodule.span ℚ (Set.range fun k => (f k).map (Int.cast : ℤ → ℚ))), ?_, ?_⟩
    · calc _ ≤ (Fintype.piFinset fun _ : Fin d => matrixFinsetDef_3 (m := m) (n := n) N).card := Finset.card_image_le
        _ = (matrixFinsetDef_3 (m := m) (n := n) N).card ^ d := by simp [Fintype.card_piFinset]
        _ ≤ ((N + 2) ^ (2 * d)) ^ d := by gcongr; exact card_le_lem_152 N
        _ = (N + 2) ^ (2 * d * d) := by rw [← pow_mul]
        _ ≤ (N + 2) ^ (e₁ + 2 * d * d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    · intro U hU
      let F := (matrixFinsetDef_3 (m := m) (n := n) N).filter (fun B => B.map (Int.cast : ℤ → ℚ) ∈ U)
      let v : F → Matrix m n ℚ := fun B => B.1.map (Int.cast : ℤ → ℚ)
      have h_step_14318 : U = Submodule.span ℚ (Set.range v) := by
        apply le_antisymm
        · refine hU.trans (Submodule.span_mono ?_)
          rintro A ⟨hA, B, hB, rfl⟩
          exact ⟨⟨B, Finset.mem_filter.2 ⟨iff_of_matrix_lem_38.2 hB, hA⟩⟩, rfl⟩
        · rw [Submodule.span_le]; rintro _ ⟨B, rfl⟩; exact (Finset.mem_filter.1 B.2).2
      obtain ⟨b, hbv, hbs, aux_sym_6026⟩ := exists_linearIndependent ℚ (Set.range v)
      have h_step_11911 : b.Finite := (Set.finite_range v).subset hbv
      letI : Fintype b := h_step_11911.fintype
      let bs := b.toFinset
      have hfr : Module.finrank ℚ (Matrix m n ℚ) = d := by
        first
          | simp [hd, Module.finrank_matrix]
          | simp [hd, Module.finrank_pi, Module.finrank_fintype_fun_eq_card]
      have hcard : bs.card ≤ d := by
        rw [← hfr]
        first
          | exact (finrank_span_set_eq_card aux_sym_6026).symm.le.trans (Submodule.finrank_le _)
          | exact (finrank_span_set_eq_card (s := b) aux_sym_6026).symm.le.trans (Submodule.finrank_le _)
      let l := bs.toList
      have hl : l.length = bs.card := Finset.length_toList bs
      let lift : Matrix m n ℚ → Matrix m n ℤ := fun A => if h : ∃ B : F, v B = A then (Classical.choose h).1 else 0
      have h_step_25130 : ∀ A, lift A ∈ matrixFinsetDef_3 (m := m) (n := n) N := by
        intro A; simp only [lift]; split_ifs with h
        · exact (Finset.mem_filter.1 (Classical.choose h).2).1
        · exact iff_of_matrix_lem_38.2 (by simp)
      have h_step_54730 : ∀ A ∈ b, (lift A).map (Int.cast : ℤ → ℚ) = A := by
        intro A hA
        have h : ∃ B : F, v B = A := hbv hA
        simp only [lift, dif_pos h]; exact Classical.choose_spec h
      let f : Fin d → Matrix m n ℤ := fun k => if h : k.val < l.length then lift (l[k.val]'h) else 0
      have h_step_44428 : ∀ k, f k ∈ matrixFinsetDef_3 (m := m) (n := n) N := by
        intro k; simp only [f]; split_ifs
        · exact h_step_25130 _
        · exact iff_of_matrix_lem_38.2 (by simp)
      have hrange : ∀ k, (f k).map (Int.cast : ℤ → ℚ) = 0 ∨ (f k).map (Int.cast : ℤ → ℚ) ∈ b := by
        intro k; simp only [f]; split_ifs with h
        · right
          have hm : l[k.val]'h ∈ b := by
            have : l[k.val]'h ∈ bs := (Finset.mem_toList).1 (List.getElem_mem h)
            exact Set.mem_toFinset.1 this
          rw [h_step_54730 _ hm]; exact hm
        · left; simp
      have hsurj : ∀ A ∈ b, ∃ k, (f k).map (Int.cast : ℤ → ℚ) = A := by
        intro A hA
        have h_step_7740 : A ∈ l := Finset.mem_toList.2 (Set.mem_toFinset.2 hA)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h_step_7740
        refine ⟨⟨i, by omega⟩, ?_⟩
        simp only [f, dif_pos hi]
        exact h_step_54730 _ hA
      refine Finset.mem_image.2 ⟨f, Fintype.mem_piFinset.2 h_step_44428, ?_⟩
      apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
        show (f k).map (Int.cast : ℤ → ℚ) ∈ U
        rcases hrange k with h0 | hb
        · rw [h0]; exact U.zero_mem
        · rw [h_step_14318, ← hbs]; exact Submodule.subset_span hb
      · rw [h_step_14318, ← hbs]; apply Submodule.span_mono
        intro A hA; obtain ⟨k, hk⟩ := hsurj A hA; exact ⟨k, hk⟩
  · intro U x hU hx
    let ι := {B : Matrix m n ℤ // B ∈ matrixFinsetDef_3 (m := m) (n := n) N ∧ B.map (Int.cast : ℤ → ℚ) ∈ U}
    let A : ι → m × n → ℤ := fun B k => B.1 k.1 k.2
    obtain ⟨aux_sym_5181, -⟩ := he₁ ι N A (fun _ => 0) (fun i => ⟨by simp, fun k => (iff_of_matrix_lem_38.1 i.2.1) k.1 k.2⟩)
    have hq : U.mkQ x ≠ 0 := by
      rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]; exact hx
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ (Matrix m n ℚ ⧸ U), φ (U.mkQ x) ≠ 0 := by
      by_contra h; push_neg at h; exact hq ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 h)
    let f : Module.Dual ℚ (Matrix m n ℚ) := φ.comp U.mkQ
    have hfU : ∀ y ∈ U, f y = 0 := by
      intro y hy
      simp only [f, LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).2 hy, map_zero]
    let aux_sym_5721 : m × n → ℚ := fun k => f (single k.1 k.2 1)
    have hyk : ∀ i, ∑ k, (A i k : ℚ) * aux_sym_5721 k = 0 := by
      intro i
      have h := sum_eq_of_matrix_lem_42 f (i.1.map (Int.cast : ℤ → ℚ))
      simp only [Matrix.map_apply] at h
      rw [Fintype.sum_prod_type]
      simp only [A, aux_sym_5721]
      rw [← h]; exact hfU _ i.2.2
    have h_step_26873 := aux_sym_5181 aux_sym_5721 hyk
    by_contra hno
    push_neg at hno
    have h_step_17180 : ∀ y ∈ Submodule.span ℚ {y | ∃ z : m × n → ℤ, (∀ k, |z k| ≤ ((N : ℤ) + 2) ^ e₁) ∧
        (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}, ∑ k, y k * x k.1 k.2 = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨z, hzb, aux_sym_6646, rfl⟩ := hy
        let l : Matrix m n ℤ := fun a b => z (a, b)
        have h_step_14542 : aux_sym_9078.aux_sym_6091.aux_sym_5701 (((N : ℝ) + 2) ^ (e₁ + 2 * d * d + 1)) l := by
          intro a b
          have h1 : (|z (a, b)| : ℝ) ≤ ((N : ℝ) + 2) ^ e₁ := by exact_mod_cast hzb (a, b)
          have h2 : ((N : ℝ) + 2) ^ e₁ ≤ ((N : ℝ) + 2) ^ (e₁ + 2 * d * d + 1) :=
            pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) (by omega)
          simp only [l, Int.norm_eq_abs]; push_cast; linarith
        have h_step_36671 : ∀ y ∈ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N) ∧
            B.map (Int.cast : ℤ → ℚ) = A}, aux_sym_297 l y = 0 := by
          intro y hy
          induction hy using Submodule.span_induction with
          | mem y hy =>
            obtain ⟨hyU, B, hB, rfl⟩ := hy
            have h0 := aux_sym_6646 ⟨B, iff_of_matrix_lem_38.2 hB, hyU⟩
            simp only [A] at h0
            have : aux_sym_297 l (B.map (Int.cast : ℤ → ℚ)) = ((∑ k, B k.1 k.2 * z k : ℤ) : ℚ) := by
              simp [aux_sym_297, l, Fintype.sum_prod_type, mul_comm]
            rw [this, h0]; simp
          | zero => simp [aux_sym_297]
          | add y₁ y₂ _ _ h₁ h₂ => rw [eq_of_matrix_lem_696, h₁, h₂, add_zero]
          | smul c y _ h => rw [aux_eq_lem_5864, h, mul_zero]
        have hpx : aux_sym_297 l x = 0 := by
          by_contra aux_sym_8036
          obtain ⟨y, hy, hy'⟩ := hno l h_step_14542 aux_sym_8036
          exact hy' (h_step_36671 y (hU hy))
        have hsum : ∑ k, (z k : ℚ) * x k.1 k.2 = aux_sym_297 l x := by simp [aux_sym_297, l, Fintype.sum_prod_type]
        show ∑ k, (z k : ℚ) * x k.1 k.2 = 0
        rw [hsum]; exact hpx
      | zero => simp
      | add y₁ y₂ _ _ h₁ h₂ =>
        rw [show ∑ k, (y₁ + y₂) k * x k.1 k.2 = ∑ k, y₁ k * x k.1 k.2 + ∑ k, y₂ k * x k.1 k.2 by
          simp [add_mul, Finset.sum_add_distrib], h₁, h₂, add_zero]
      | smul c y _ h =>
        rw [show ∑ k, (c • y) k * x k.1 k.2 = c * ∑ k, y k * x k.1 k.2 by
          simp [Finset.mul_sum, mul_assoc], h, mul_zero]
    have h1 := h_step_17180 aux_sym_5721 h_step_26873
    have hfx : f x = ∑ k, aux_sym_5721 k * x k.1 k.2 := by
      rw [sum_eq_of_matrix_lem_42 f x, Fintype.sum_prod_type]; simp only [aux_sym_5721]; simp [mul_comm]
    apply hφ
    change f x = 0
    rw [hfx]; exact h1
end aux_sym_2832.AuxNs233
end
section
namespace aux_sym_2832.AuxNs233
open Matrix aux_sym_2832 aux_sym_9078
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem aux_lem_12926 (h1 : aux_sym_2832.auxDef_11792) (h2 : aux_sym_2832.auxDef_12460) : aux_sym_2832.aux_sym_7288.aux_sym_7279.auxDef_6230 := by
  intro g r R₀ hF₀
  have h_step_29778 := (h1 g r).1 ℚ
  have aux_sym_1068 := (h1 g r).2.2.2
  obtain ⟨-, h_step_27596, h_step_1427⟩ := (h2 g r).1 ℚ
  have aux_sym_10532 : aux_sym_241 (0 : ℚ) (0 : AuxNs196 g ℚ) (0 : aux_sym_8656 g r ℚ) 0 = 0 := by
    have := (h_step_29778 0 0 1 0 0 0 0 0 0).1; simpa using this
  have aux_sym_7385 : ∀ (t c : ℚ) (a : AuxNs196 g ℚ) (v : aux_sym_8656 g r ℚ) (S : AuxNs4330 r ℚ), t • aux_sym_241 c a v S = aux_sym_241 (t * c) (t • a) (t • v) (t • S) := by
    intro t c a v S
    have := (h_step_29778 0 c t 0 a 0 v 0 S).1; rw [aux_sym_10532, zero_add] at this; simpa using this
  have aux_sym_7463 : ∀ (c c' : ℚ) (a a' : AuxNs196 g ℚ) (v v' : aux_sym_8656 g r ℚ) (S S' : AuxNs4330 r ℚ), aux_sym_241 c a v S + aux_sym_241 c' a' v' S' = aux_sym_241 (c + c') (a + a') (v + v') (S + S') := by
    intro c c' a a' v v' S S'
    have := (h_step_29778 c c' 1 a a' v v' S S').1; simpa using this
  set C := 2 * (g + r) + 2 with hC
  refine ⟨(C + 1) * 8, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 hF₀.s)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 0) hF₀.aux_sym_7269 ?_)
    rw [hC]
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), ?_, ?_⟩
  ·
    intro N q V₀ S₀ 𝔥 aux_sym_1872 L 𝔮 hG
    obtain ⟨aux_sym_2439, h_step_23624, -, h_step_47763, h_step_11691, h_step_4223, h_step_16956, h_step_39911, aux_sym_6184, hL⟩ := hG
    set Y : ℤ := (C : ℤ) * ((N : ℤ) + 2) with hY
    have aux_sym_6804 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    have aux_sym_2752 : (2 : ℤ) ≤ C := by simp [hC]; omega
    have h_step_33655 : 0 ≤ Y := by positivity
    have h_step_40752 : 1 ≤ Y := by nlinarith
    have h_step_33477 : 2 ≤ Y := by nlinarith
    have h_step_21492 : (N : ℤ) ≤ Y := by nlinarith
    have h_step_40341 : (q : ℤ) ≤ N := by exact_mod_cast h_step_23624
    have h_step_20504 : (0 : ℤ) < q := by exact_mod_cast aux_sym_2439
    have h_step_16116 : 2 * (N : ℤ) ≤ Y := by nlinarith
    have h_step_5591 : (2 * g + 1 : ℤ) ≤ Y := by simp only [hY, hC]; push_cast; nlinarith
    have hcard : (Fintype.card (aux_sym_6975 g) : ℤ) ≤ Y := by
      simp only [aux_sym_6975, Fintype.card_sum, Fintype.card_fin]; simp only [hY, hC]; push_cast; nlinarith
    have aux_sym_5952 : aux_sym_8581 (Y ^ 0) (J (Fin g) ℤ) := by rw [pow_zero]; exact aux_lem_33454
    have h_step_29770 : aux_sym_8581 (Y ^ 1) V₀ := fun i j => by rw [pow_one]; exact (h_step_47763 i j).trans h_step_21492
    have h_step_25908 : aux_sym_8581 (Y ^ 1) S₀ := fun i j => by rw [pow_one]; exact (h_step_11691 i j).trans h_step_21492
    have h_step_3981 : (q : ℚ) ≠ 0 := by exact_mod_cast aux_sym_2439.ne'
    set b : aux_sym_8656 g r ℚ := aux_sym_2832.aux_sym_7288.aux_sym_7279.aux_sym_8277 q V₀ with hb
    set c : AuxNs4330 r ℚ := aux_sym_2832.aux_sym_7288.aux_sym_7279.aux_sym_8277 q S₀ with hc
    have h_step_13759 : V₀.map (Int.cast : ℤ → ℚ) = (q : ℚ) • b := by
      rw [hb, aux_sym_2832.aux_sym_7288.aux_sym_7279.aux_sym_8277, smul_smul, mul_inv_cancel₀ h_step_3981, one_smul]
    have hSc : S₀.map (Int.cast : ℤ → ℚ) = (q : ℚ) • c := by
      rw [hc, aux_sym_2832.aux_sym_7288.aux_sym_7279.aux_sym_8277, smul_smul, mul_inv_cancel₀ h_step_3981, one_smul]
    obtain ⟨-, aux_sym_8200, hconj⟩ := h_step_1427 1 (one_mem _) b c
    have h_step_12877 : aux_sym_175 1 b c * aux_sym_175 1 (-b) (-c) = 1 := by
      rw [aux_sym_8200]; simp [aux_sym_6869, h_step_27596]
    have h_step_46583 : aux_sym_175 1 (-b) (-c) * aux_sym_175 1 b c = 1 := by
      obtain ⟨-, h_step_38865, -⟩ := h_step_1427 1 (one_mem _) (-b) (-c)
      rw [h_step_38865]; simp [aux_sym_6869, h_step_27596]
    have hinv : (aux_sym_175 1 b c)⁻¹ = aux_sym_175 1 (-b) (-c) := Matrix.inv_eq_right_inv h_step_12877
    have hφ : ∀ (t : ℚ) (a : AuxNs196 g ℚ) (v : aux_sym_8656 g r ℚ) (S : AuxNs4330 r ℚ), aux_sym_2941 a → aux_sym_175 1 b c * aux_sym_241 t a v S * (aux_sym_175 1 b c)⁻¹ =
        aux_sym_241 t a (v - a * b + t • b) (S + aux_sym_6869 b v - (2 : ℚ)⁻¹ • aux_sym_6869 b (a * b) + (2 * t) • c) := by
      intro t a v S ha
      rw [hconj t a v S ha, Matrix.mul_assoc, hinv, h_step_12877, Matrix.mul_one]
      simp
    have h_step_49767 := (aux_sym_1068 true 𝔥 aux_sym_1872 L h_step_4223).1
    have h_step_43720 : ∀ (t : ℚ) (a : AuxNs196 g ℚ) (v : aux_sym_8656 g r ℚ) (S : AuxNs4330 r ℚ), a ∈ 𝔥 → v ∈ aux_sym_1872 → S ∈ L →
        aux_sym_175 1 b c * aux_sym_241 t a v S * (aux_sym_175 1 b c)⁻¹ ∈ 𝔮.toSubmodule := by
      intro t a v S ha aux_sym_6589 hS
      exact (h_step_16956 _).1 ((h_step_49767 _).2 ⟨t, by simp, a, ha, v, aux_sym_6589, S, hS, rfl⟩)
    have aux_sym_7917 : ∀ {k : ℕ} (M : AuxNs196 (g + r) ℤ), k ≤ 8 → aux_sym_8581 (Y ^ k) M →
        ∀ i j, |M i j| ≤ (((N + 2) ^ ((C + 1) * 8) : ℕ) : ℤ) :=
      fun M hk h i j => (h i j).trans (aux_le_lem_4572 g r N hk)
    have h_step_411 : ∀ P Q : AuxNs196 (g + r) ℚ, aux_sym_175 1 b c * (P + Q) * (aux_sym_175 1 b c)⁻¹ =
        aux_sym_175 1 b c * P * (aux_sym_175 1 b c)⁻¹ + aux_sym_175 1 b c * Q * (aux_sym_175 1 b c)⁻¹ := by
      intro P Q; simp [Matrix.mul_add, Matrix.add_mul]
    have conj_smul : ∀ (t : ℚ) (P : AuxNs196 (g + r) ℚ), aux_sym_175 1 b c * (t • P) * (aux_sym_175 1 b c)⁻¹ =
        t • (aux_sym_175 1 b c * P * (aux_sym_175 1 b c)⁻¹) := by
      intro t P; simp [Matrix.mul_smul, Matrix.smul_mul]
    have aux_sym_4425 : aux_sym_175 1 b c * (0 : AuxNs196 (g + r) ℚ) * (aux_sym_175 1 b c)⁻¹ = 0 := by simp
    intro A hA
    have h_step_27813 : aux_sym_175 1 b c * (aux_sym_175 1 (-b) (-c) * A * aux_sym_175 1 b c) * (aux_sym_175 1 b c)⁻¹ = A := by
      rw [hinv]; simp only [← Matrix.mul_assoc]; rw [h_step_12877, Matrix.one_mul, Matrix.mul_assoc, h_step_12877, Matrix.mul_one]
    have h_step_55233 : aux_sym_175 1 (-b) (-c) * A * aux_sym_175 1 b c ∈ mk true 𝔥 aux_sym_1872 L := (h_step_16956 _).2 (by rw [h_step_27813]; exact hA)
    obtain ⟨t, -, a, ha, v, aux_sym_6589, S, hS, hXe⟩ := (h_step_49767 _).1 h_step_55233
    have h_step_31253 : aux_sym_241 t a v S = t • aux_sym_241 1 0 0 0 + aux_sym_241 0 a 0 0 + aux_sym_241 0 0 v 0 + aux_sym_241 0 0 0 S := by
      rw [aux_sym_7385, aux_sym_7463, aux_sym_7463, aux_sym_7463]; simp
    rw [← h_step_27813, hXe, h_step_31253, h_step_411, h_step_411, h_step_411, conj_smul]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_) ?_) ?_
    ·
      refine aux_lem_3944 (q : ℚ) h_step_3981 (h_step_43720 1 0 0 0 𝔥.zero_mem aux_sym_1872.zero_mem L.zero_mem) (auxDef_9971 q 0 V₀ ((2 : ℤ) • S₀)) ?_ ?_
      · have h_step_6083 : aux_sym_8581 (Y ^ 2) ((2 : ℤ) • S₀) := of_matrix_lem_221 h_step_33655 2 (by rw [pow_one]; norm_num; linarith) h_step_25908
        refine aux_sym_7917 _ (show 3 ≤ 8 by norm_num) (aux_lem_4500 h_step_33655 h_step_5591 ?_ (matrix_lem_43 (pow_nonneg h_step_33655 2)) (of_matrix_lem_29 h_step_40752 h_step_29770 (by norm_num)) h_step_6083)
        rw [abs_of_pos h_step_20504]; nlinarith
      · rw [aux_eq_lem_6546, hφ 1 0 0 0 aux_lem_22873, aux_sym_7385, h_step_13759, eq_of_matrix_lem_815, hSc]
        congr 1 <;> simp [aux_sym_6869] <;> module
    ·
      refine submodule_mem_lem_6 _ (fun a => aux_sym_175 1 b c * aux_sym_241 0 a 0 0 * (aux_sym_175 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ a (h_step_39911 ha)
      · beta_reduce; rw [aux_sym_10532]; exact aux_sym_4425
      · intro x y; beta_reduce; rw [← h_step_411, aux_sym_7463]; simp
      · intro s x; beta_reduce; rw [← conj_smul, aux_sym_7385]; simp
      rintro a₀ ⟨ha₀, A₀, hA₀, rfl⟩
      have h_step_48066 : aux_sym_8581 (Y ^ 1) A₀ := fun i j => by rw [pow_one]; exact (hA₀ i j).trans h_step_21492
      refine aux_lem_3944 (2 * (q : ℚ) ^ 2) (by positivity) (h_step_43720 0 _ 0 0 ha₀ aux_sym_1872.zero_mem L.zero_mem)
        (auxDef_9971 0 ((2 * (q : ℤ) ^ 2) • A₀) (-((2 * (q : ℤ)) • (A₀ * V₀))) (-auxDef_6759 V₀ (A₀ * V₀))) ?_ ?_
      · have h_step_1720 : aux_sym_8581 (Y ^ 3) (A₀ * V₀) := of_matrix_card_lem_7 h_step_33655 hcard h_step_48066 h_step_29770
        have h_step_48525 : aux_sym_8581 (Y ^ 7) ((2 * (q : ℤ) ^ 2) • A₀) := of_matrix_lem_29 h_step_40752 (of_matrix_lem_221 h_step_33655 _ (by
          rw [abs_of_pos (by positivity)]; nlinarith) h_step_48066 : aux_sym_8581 (Y ^ (2 + 1)) _) (by norm_num)
        have h2' : aux_sym_8581 (Y ^ 7) (-((2 * (q : ℤ)) • (A₀ * V₀))) := of_matrix_lem_89 (of_matrix_lem_29 h_step_40752 (of_matrix_lem_221 h_step_33655 _ (by
          rw [pow_one, abs_of_pos (by positivity)]; nlinarith) h_step_1720 : aux_sym_8581 (Y ^ (1 + 3)) _) (by norm_num))
        have h_step_55603 : aux_sym_8581 (Y ^ 6) ((A₀ * V₀)ᵀ * J (Fin g) ℤ * V₀) :=
          of_matrix_card_lem_7 h_step_33655 hcard (of_matrix_card_lem_7 h_step_33655 hcard (of_matrix_lem_202 h_step_1720) aux_sym_5952) h_step_29770
        have h_step_8476 : aux_sym_8581 (Y ^ 6) (V₀ᵀ * J (Fin g) ℤ * (A₀ * V₀)) :=
          of_matrix_card_lem_7 h_step_33655 hcard (of_matrix_card_lem_7 h_step_33655 hcard (of_matrix_lem_202 h_step_29770) aux_sym_5952) h_step_1720
        have h_step_54981 : aux_sym_8581 (Y ^ 7) (-auxDef_6759 V₀ (A₀ * V₀)) := of_matrix_lem_89 (of_matrix_lem_123 h_step_33477 h_step_55603 h_step_8476)
        exact aux_sym_7917 _ (show 8 ≤ 8 by norm_num) (aux_lem_4500 h_step_33655 h_step_5591 (by simp; positivity) h_step_48525 h2' h_step_54981)
      · rw [aux_eq_lem_6546, hφ 0 _ 0 0 (h_step_4223.1 _ ha₀), aux_sym_7385, eq_of_matrix_lem_815, eq_of_matrix_lem_231, eq_of_matrix_lem_815, eq_of_matrix_lem_672, eq_of_matrix_lem_231,
          aux_eq_lem_4336, eq_of_matrix_lem_672, h_step_13759]
        congr 1
        · simp
        · push_cast; rfl
        · erw [Matrix.mul_smul]; push_cast; module
        · erw [Matrix.mul_smul]; rw [aux_eq_lem_4821, aux_eq_zero_lem_1303]; push_cast; module
    ·
      refine submodule_mem_lem_6 _ (fun v => aux_sym_175 1 b c * aux_sym_241 0 0 v 0 * (aux_sym_175 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ v (aux_sym_6184 aux_sym_6589)
      · beta_reduce; rw [aux_sym_10532]; exact aux_sym_4425
      · intro x y; beta_reduce; rw [← h_step_411, aux_sym_7463]; simp
      · intro s x; beta_reduce; rw [← conj_smul, aux_sym_7385]; simp
      rintro v₁ ⟨hv₁, V₁, hV₁, rfl⟩
      have h_step_21954 : aux_sym_8581 (Y ^ 1) V₁ := fun i j => by rw [pow_one]; exact (hV₁ i j).trans h_step_21492
      refine aux_lem_3944 (q : ℚ) h_step_3981 (h_step_43720 0 0 _ 0 𝔥.zero_mem hv₁ L.zero_mem) (auxDef_9971 0 0 ((q : ℤ) • V₁) (auxDef_6759 V₀ V₁)) ?_ ?_
      · have h_step_48525 : aux_sym_8581 (Y ^ 5) ((q : ℤ) • V₁) := of_matrix_lem_29 h_step_40752 (of_matrix_lem_221 h_step_33655 _ (by
          rw [pow_one, abs_of_pos h_step_20504]; linarith) h_step_21954 : aux_sym_8581 (Y ^ (1 + 1)) _) (by norm_num)
        have h_step_55603 : aux_sym_8581 (Y ^ 4) (V₁ᵀ * J (Fin g) ℤ * V₀) := of_matrix_card_lem_7 h_step_33655 hcard (of_matrix_card_lem_7 h_step_33655 hcard (of_matrix_lem_202 h_step_21954) aux_sym_5952) h_step_29770
        have h_step_8476 : aux_sym_8581 (Y ^ 4) (V₀ᵀ * J (Fin g) ℤ * V₁) := of_matrix_card_lem_7 h_step_33655 hcard (of_matrix_card_lem_7 h_step_33655 hcard (of_matrix_lem_202 h_step_29770) aux_sym_5952) h_step_21954
        exact aux_sym_7917 _ (show 6 ≤ 8 by norm_num) (aux_lem_4500 h_step_33655 h_step_5591 (by simp; positivity) (matrix_lem_43 (pow_nonneg h_step_33655 5)) h_step_48525
          (of_matrix_lem_123 h_step_33477 h_step_55603 h_step_8476))
      · rw [aux_eq_lem_6546, hφ 0 0 _ 0 aux_lem_22873, aux_sym_7385, eq_of_matrix_lem_815, aux_eq_lem_4336, h_step_13759]
        congr 1
        · simp
        · simp
        · simp
        · rw [← one_smul ℚ (V₁.map (Int.cast : ℤ → ℚ)), aux_eq_lem_4821]; simp [aux_sym_6869]
    ·
      refine submodule_mem_lem_6 _ (fun S => aux_sym_175 1 b c * aux_sym_241 0 0 0 S * (aux_sym_175 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ S (hL hS)
      · beta_reduce; rw [aux_sym_10532]; exact aux_sym_4425
      · intro x y; beta_reduce; rw [← h_step_411, aux_sym_7463]; simp
      · intro s x; beta_reduce; rw [← conj_smul, aux_sym_7385]; simp
      rintro S₁ ⟨hS₁, S₂, hS₂, rfl⟩
      have h_step_49944 : aux_sym_8581 (Y ^ 1) S₂ := fun i j => by rw [pow_one]; exact (hS₂ i j).trans h_step_21492
      refine aux_lem_3944 1 one_ne_zero (h_step_43720 0 0 0 _ 𝔥.zero_mem aux_sym_1872.zero_mem hS₁) (auxDef_9971 0 0 0 S₂) ?_ ?_
      · exact aux_sym_7917 _ (show 2 ≤ 8 by norm_num) (aux_lem_4500 h_step_33655 h_step_5591 (by rw [abs_zero]; exact pow_nonneg h_step_33655 _) (matrix_lem_43 (pow_nonneg h_step_33655 1))
          (matrix_lem_43 (pow_nonneg h_step_33655 1)) h_step_49944)
      · rw [aux_eq_lem_6546, hφ 0 0 0 _ aux_lem_22873, one_smul]; simp [aux_sym_6869]
  ·
    intro N γ 𝔮 h_step_15204 hγ h_step_10321 h_step_16956 hS'
    set Y : ℤ := (C : ℤ) * ((N : ℤ) + 2) with hY
    have aux_sym_6804 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    have aux_sym_2752 : (2 : ℤ) ≤ C := by simp [hC]; omega
    have h_step_33655 : 0 ≤ Y := by positivity
    have h_step_21492 : (N : ℤ) ≤ Y := by nlinarith
    have hcard : (Fintype.card (aux_sym_6975 (g + r)) : ℤ) ≤ Y := by
      simp only [aux_sym_6975, Fintype.card_sum, Fintype.card_fin]; push_cast; simp only [hC] at hY ⊢; push_cast at hY ⊢; nlinarith
    have h_step_43789 : aux_sym_8581 (Y ^ 1) γ.1 := fun i j => by
      have := hγ i j; rw [Int.norm_eq_abs] at this
      have : |γ.1 i j| ≤ (N : ℤ) := by exact_mod_cast this
      rw [pow_one]; exact this.trans h_step_21492
    have h_step_45907 : aux_sym_8581 (Y ^ 1) γ⁻¹.1 := fun i j => by
      have := h_step_10321 i j; rw [Int.norm_eq_abs] at this
      have : |γ⁻¹.1 i j| ≤ (N : ℤ) := by exact_mod_cast this
      rw [pow_one]; exact this.trans h_step_21492
    have aux_sym_5944 : γ⁻¹.1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
    have h_step_15938 : aux_sym_345 γ⁻¹.1 * aux_sym_345 γ.1 = 1 := by
      rw [show aux_sym_345 γ⁻¹.1 * aux_sym_345 γ.1 = (γ⁻¹.1 * γ.1).map (Int.cast : ℤ → ℚ) from (eq_of_matrix_lem_672 _ _).symm, aux_sym_5944]
      ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    have hZ' : γ.1 * γ⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
    have h_step_7300 : aux_sym_345 γ.1 * aux_sym_345 γ⁻¹.1 = 1 := by
      rw [show aux_sym_345 γ.1 * aux_sym_345 γ⁻¹.1 = (γ.1 * γ⁻¹.1).map (Int.cast : ℤ → ℚ) from (eq_of_matrix_lem_672 _ _).symm, hZ']
      ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    have hinv : (aux_sym_345 γ.1)⁻¹ = aux_sym_345 γ⁻¹.1 := Matrix.inv_eq_left_inv h_step_15938
    intro A hA
    have hA' : aux_sym_345 γ.1 * A * (aux_sym_345 γ.1)⁻¹ ∈ h_step_15204.toSubmodule := (h_step_16956 A).1 hA
    have h_step_14939 : aux_sym_345 γ⁻¹.1 * (aux_sym_345 γ.1 * A * (aux_sym_345 γ.1)⁻¹) * aux_sym_345 γ.1 = A := by
      rw [hinv]; simp only [← Matrix.mul_assoc]; rw [h_step_15938, Matrix.one_mul, Matrix.mul_assoc, h_step_15938, Matrix.mul_one]
    rw [← h_step_14939]
    refine submodule_mem_lem_6 _ (fun X => aux_sym_345 γ⁻¹.1 * X * aux_sym_345 γ.1) _
      (by simp) (fun x y => by simp [Matrix.mul_add, Matrix.add_mul])
      (fun t x => by simp [Matrix.mul_smul, Matrix.smul_mul]) ?_ _ (hS' hA')
    · rintro X ⟨hX, B, hB, rfl⟩
      have aux_sym_2192 : aux_sym_8581 (Y ^ 1) B := fun i j => by rw [pow_one]; exact (hB i j).trans h_step_21492
      refine aux_lem_3944 1 one_ne_zero ?_ (γ⁻¹.1 * B * γ.1) ?_ ?_
      · show _ ∈ 𝔮
        refine (h_step_16956 _).2 ?_
        rw [hinv]; simp only [← Matrix.mul_assoc]; rw [h_step_7300, Matrix.one_mul, Matrix.mul_assoc, h_step_7300, Matrix.mul_one]
        exact hX
      · intro i j
        have hb := of_matrix_card_lem_7 h_step_33655 hcard (of_matrix_card_lem_7 h_step_33655 hcard h_step_45907 aux_sym_2192) h_step_43789 i j
        exact hb.trans (aux_le_lem_4572 g r N (by norm_num))
      · rw [one_smul, eq_of_matrix_lem_672, eq_of_matrix_lem_672]; rfl
end aux_sym_2832.AuxNs233
end
section
namespace aux_sym_2832.aux_sym_7288
open Matrix aux_sym_9078
open aux_sym_9078.aux_sym_6091 (aux_sym_5701)
open aux_sym_2832.aux_sym_7288.aux_sym_7279 (AuxNs283 submoduleDef_124 auxDef_10392)
open aux_sym_2832.aux_sym_7288.G (aux_sym_3549 aux_sym_8489 mem_of_matrix_submodule_lem_21 mem_of_matrix_submodule_lem_8 aux_sym_9370 aux_lem_11776 aux_eq_lem_13394)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem aux_lem_1648 (l1 : AuxNs382) (e1 : aux_sym_2859.matrixSubmoduleCardDef_2) : aux_sym_7279.auxDef_4697 := by
  intro g r R₀ hF₀
  obtain ⟨c, k₁, e1⟩ := e1 (aux_sym_6975 g × Fin r) R₀ hF₀.aux_sym_7269 (by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hF₀.c (by omega) (by omega))
  refine ⟨2 * c, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 1) k₁)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 1) hF₀.aux_sym_7269 ?_)
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), fun 𝔥 B τ X hX h_step_39911 hb hB => ?_⟩
  obtain ⟨a1, a2, a3, -⟩ := (l1 g).1 τ h_step_39911.1
  have aux_sym_8258 : ∀ (R : Type) [CommRing R], J (Fin g) R ⊗ₖ (1 : Matrix (Fin r) (Fin r) R) * J (Fin g) R ⊗ₖ 1 = -1 :=
    fun R _ => by rw [aux_eq_lem_16406, J_squared, matrix_eq_lem_262, one_kronecker_one]
  have aux_sym_9407 : (J (Fin g) ℤ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℤ)).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ ⊗ₖ 1 :=
    (aux_eq_lem_14174 (Int.castRingHom ℝ) _).trans (congrArg (· ⊗ₖ 1) (map_J _ (Int.castRingHom ℝ)))
  have aux_sym_5643 : ∀ (A : Matrix (aux_sym_6975 g × Fin r) (aux_sym_6975 g × Fin r) ℝ) x y,
      aux_sym_2859.aux_sym_165 (J (Fin g) ℤ ⊗ₖ 1) (A *ᵥ x) y = x ⬝ᵥ (Aᵀ * J (Fin g) ℝ ⊗ₖ 1) *ᵥ y := fun A x y => by
    rw [aux_sym_2859.aux_sym_165, aux_sym_9407, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  have aux_sym_1323 : (aux_sym_822 τ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ * J (Fin g) ℝ ⊗ₖ 1 = aux_sym_9137 τ ⊗ₖ 1 := by
    rw [matrix_eq_lem_327, aux_eq_lem_16406, eq_neg_of_add_eq_zero_left a2]; rfl
  have aux_sym_1492 := a3.kronecker (PosDef.one (n := Fin r) (R := ℝ))
  have keep : ∀ Y ∈ aux_sym_4713 𝔥, ∀ y ∈ aux_sym_9204 ℝ B, Y * y ∈ aux_sym_9204 ℝ B := fun Y hY y hy =>
    aux_sym_9078.aux_sym_10572.aux_lem_20155 (⟨⟨(· * y), fun _ _ => Matrix.add_mul _ _ _⟩, fun _ _ => Matrix.smul_mul _ _ _⟩ : AuxNs196 g ℝ →ₗ[ℝ] _) hY (by
      rintro _ ⟨A, hA, rfl⟩
      exact mem_of_matrix_submodule_lem_21 ⟨⟨(aux_sym_3549 ℝ A * ·), fun _ _ => Matrix.mul_add _ _ _⟩, fun _ _ => Matrix.mul_smul _ _ _⟩ _
        (fun b hb => (aux_sym_9370 (K := ℝ) A b).subst (motive := (· ∈ aux_sym_9204 ℝ B)) (aux_sym_8489 (hB A hA b hb))) y hy)
  have h_step_55530 : ∀ Y ∈ aux_sym_4713 𝔥, ∀ x ∈ (aux_sym_9204 ℝ B).comap (aux_decl_679 g r ℝ).toLinearMap,
      (Y ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ x ∈ (aux_sym_9204 ℝ B).comap (aux_decl_679 g r ℝ).toLinearMap := fun Y hY x hx => by
    show aux_decl_679 g r ℝ _ ∈ aux_sym_9204 ℝ B
    rw [matrix_eq_lem_44]; exact keep Y hY _ hx
  obtain ⟨P, p1, p2, aux_sym_838, -, aux_sym_7726⟩ := e1 (J (Fin g) ℤ ⊗ₖ 1) (aux_sym_822 τ ⊗ₖ 1) ((aux_sym_9204 ℝ B).comap (aux_decl_679 g r ℝ).toLinearMap) X
    ⟨by rw [matrix_eq_lem_327, J_transpose, matrix_eq_lem_262], isUnit_det_of_left_inverse (B := -(J (Fin g) ℤ ⊗ₖ 1)) (by rw [neg_mul, aux_sym_8258, neg_neg]),
      by rw [aux_eq_lem_16406, a1, matrix_eq_lem_262, one_kronecker_one], fun x y => by
        rw [aux_sym_5643, aux_sym_5643, aux_sym_1323, dotProduct_mulVec, ← mulVec_transpose, (isHermitian_iff_isSymm.1 aux_sym_1492.1).eq, dotProduct_comm],
      fun x hx => by rw [aux_sym_2859.aux_sym_1914, aux_sym_5643, aux_sym_1323]; simpa using aux_sym_1492.dotProduct_mulVec_pos hx⟩
    ⟨aux_sym_8258 ℤ, by rintro ⟨p | p, j⟩ ⟨q | q, k⟩ <;> simp [J, Matrix.one_apply] <;> split_ifs <;> simp⟩
    (fun a b => by
      simp only [kroneckerMap_apply, Matrix.one_apply]
      split_ifs
      · rw [mul_one]; exact hb _ _
      · rw [mul_zero, abs_zero]; linarith)
    (fun x hx => mem_of_matrix_submodule_lem_21 (aux_decl_679 g r ℝ).symm.toLinearMap _ (fun b hb => by
      obtain ⟨F, hF, z, hz⟩ := aux_sym_918.aux_lem_739 fun p : aux_sym_6975 g × Fin r => b p.1 p.2
      have e : aux_sym_2859.aux_sym_529 z = (F : ℝ) • (aux_decl_679 g r ℝ).symm (aux_sym_3549 ℝ b) := funext fun p => by
        show (z p : ℝ) = F * (b p.1 p.2 : ℝ)
        exact_mod_cast (hz p).symm
      refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hF.ne' : (F : ℝ) ≠ 0)).1 (Submodule.subset_span ⟨?_, z, e.symm⟩)
      exact Submodule.smul_mem _ _ (aux_sym_8489 (K := ℝ) hb)) _ hx) (h_step_55530 _ h_step_39911.2.2)
  have cast : ∀ x : aux_sym_2832.aux_sym_8656 g r ℚ, aux_sym_3549 ℝ (AuxNs283 (fun j k => of fun p q => P (p, j) (q, k)) x) =
      aux_decl_679 g r ℝ (aux_sym_2859.aux_sym_4062 P *ᵥ (aux_decl_679 g r ℝ).symm (aux_sym_3549 ℝ x)) := fun x => by
    rw [show x = aux_decl_679 g r ℚ ((aux_decl_679 g r ℚ).symm x) from rfl, aux_eq_lem_3732]
    ext p j
    exact RingHom.map_mulVec (Rat.castHom ℝ) P _ (p, j)
  refine ⟨fun j k => of fun p q => P (p, j) (q, k), fun x => mem_of_matrix_submodule_lem_8 (K := ℝ) (by rw [cast]; exact p1 _),
    fun x hx => aux_lem_11776 (K := ℝ) ?_, fun j k => ⟨fun p q => ?_, fun A hA => ?_⟩⟩
  · rw [cast, p2 _ (aux_sym_8489 (K := ℝ) hx)]; rfl
  · rw [← Rat.norm_cast_real, pow_mul]
    exact (aux_sym_7726 _ _).trans (pow_le_pow_left₀ (by linarith) (by nlinarith) c)
  have s1 : (aux_sym_2859.aux_sym_4062 P)ᵀ * J (Fin g) ℝ ⊗ₖ 1 = J (Fin g) ℝ ⊗ₖ 1 * aux_sym_2859.aux_sym_4062 P := ext_iff_mulVec.2 fun y =>
    dotProduct_eq _ _ fun x => by
      rw [dotProduct_comm, ← aux_sym_5643, aux_sym_838, aux_sym_2859.aux_sym_165, aux_sym_9407, mulVec_mulVec, dotProduct_comm]
  have s2 : (aux_sym_3549 ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ * J (Fin g) ℝ ⊗ₖ 1 = -(J (Fin g) ℝ ⊗ₖ 1 * aux_sym_3549 ℝ A ⊗ₖ 1) := by
    have := congrArg (aux_sym_3549 ℝ) (eq_neg_of_add_eq_zero_left (h_step_39911.2.1 A hA))
    rw [← neg_mul, aux_sym_9370, aux_sym_9370, ← J_transpose, aux_sym_3549, aux_sym_3549, aux_sym_3549, transpose_map, transpose_map] at this
    rw [matrix_eq_lem_327, aux_eq_lem_16406, aux_eq_lem_16406, ← matrix_eq_lem_262, ← neg_mul, ← J_transpose, ← aux_eq_lem_13394 (K := ℝ)]
    exact congrArg (· ⊗ₖ 1) this
  have aux_sym_7098 : aux_sym_2859.aux_sym_4062 P * (aux_sym_3549 ℝ A ⊗ₖ 1 * aux_sym_2859.aux_sym_4062 P) = aux_sym_3549 ℝ A ⊗ₖ 1 * aux_sym_2859.aux_sym_4062 P := ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact p2 _ (h_step_55530 _ (Submodule.subset_span ⟨A, hA, rfl⟩) _ (p1 x))
  have aux_sym_9858 := congrArg transpose aux_sym_7098
  have aux_sym_4813 := aux_sym_8258 ℝ
  simp only [transpose_mul] at aux_sym_9858
  have aux_sym_2697 : aux_sym_3549 ℝ A ⊗ₖ 1 * aux_sym_2859.aux_sym_4062 P = aux_sym_2859.aux_sym_4062 P * aux_sym_3549 ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) := by
    generalize aux_sym_3549 ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) = a at *
    generalize J (Fin g) ℝ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) = E at *
    generalize aux_sym_2859.aux_sym_4062 P = p at *
    have t1 : E * (p * (a * p)) = E * (p * a) := by
      linear_combination (norm := noncomm_ring) -(aux_sym_9858 * E) + pᵀ * aᵀ * s1 + pᵀ * s2 * p - s1 * (a * p) - pᵀ * s2 + s1 * a
    rw [aux_sym_7098] at t1
    linear_combination (norm := noncomm_ring) -(E * t1) + aux_sym_4813 * (a * p) - aux_sym_4813 * (p * a)
  refine aux_lem_11776 (K := ℝ) ?_
  rw [aux_sym_9370, aux_sym_9370]
  ext p q
  simpa [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := aux_sym_6975 g), Matrix.one_apply, aux_sym_2859.aux_sym_4062, -Fintype.sum_sum_type] using
    congrFun (congrFun aux_sym_2697 (p, j)) (q, k)
end aux_sym_2832.aux_sym_7288
end
section
namespace aux_sym_2832.aux_sym_7288
open aux_sym_9078 aux_sym_9078.aux_sym_6091
theorem aux_lem_33081 (pos : auxDef_2938) (gram : submoduleLinIndepCardDef) : submonoidPrimeCardDef := by
  classical
  intro p _ R₀ hR₀ hd₀
  obtain ⟨c₀, k₁, hc₀⟩ := gram p R₀ hR₀ hd₀
  refine ⟨(Fintype.card p + 1) * Fintype.card p + 1 + c₀ + Fintype.card p, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 1) k₁)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 1 hd₀)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 1) hR₀ ?_)
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), fun G _ y A K B hA hy hB hb => ?_⟩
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
    refine pow_le_pow_right₀ hB1 (le_trans (Nat.mul_le_mul_left _ ?_) (aux_le_lem_6662 K _ c₀))
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  intro l hl hN φ
  refine or_iff_not_imp_left.2 fun hφ => ?_
  have ex : ∃ j : ℕ, ¬ ∀ γ, (l : ℤ) ^ (j + 1) ∣ φ (y γ) := by
    obtain ⟨γ, hγ⟩ := not_forall.1 hφ
    refine ⟨(φ (y γ)).natAbs, fun h => hγ (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h γ) ?_)⟩
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact (Nat.lt_succ_self _).trans (Nat.lt_pow_self hl.one_lt)
  obtain ⟨j, aux_sym_7167, aux_sym_4350⟩ : ∃ j : ℕ, (¬ ∀ γ, (l : ℤ) ^ (j + 1) ∣ φ (y γ)) ∧ ∀ γ, (l : ℤ) ^ j ∣ φ (y γ) := by
    refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
    rcases h : Nat.find ex with _ | j
    · simp
    · exact not_not.1 (Nat.find_min ex (m := j) (by omega))
  refine ⟨j, w, fun γ => le_trans ?_ (Nat.le_add_left _ _)⟩
  by_contra hγ
  rw [Set.ncard_eq_toFinset_card'] at hγ
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq (not_le.1 hγ).le
  have aux_sym_1175 : ∀ (k : ℕ) (x : ℤ), (l : ℤ) ^ k ∣ Δ s * x → (l : ℤ) ^ k ∣ x := fun k x =>
    (Nat.prime_iff_prime_int.1 hl).pow_dvd_of_dvd_mul_left k fun h => hN ((Int.natCast_dvd_natCast.1 h).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩)))
  have sp : ∀ ε, aux_sym_8218 (y ε) ∈ Submodule.span ℚ (aux_sym_8218 '' ((fun j => y (w j)) '' s)) := fun ε => by
    rw [Set.image_image]; exact hs s hcard.ge _
  obtain ⟨M, hM⟩ := hy γ
  let ψ : (p → ℤ) →+ ℤ := φ.comp (AddMonoidHom.id _ + 4 • M)
  have hψ : ∀ ε, ψ (y ε) = φ (y (γ * ε)) := fun ε => by
    rw [hM]
    rfl
  refine aux_sym_7167 fun δ => aux_sym_1175 _ _ ?_
  have h4 := of_submodule_lem_2 ψ (m := (l : ℤ) ^ (j + 1)) ?_ (hΔ s _ (sp (γ⁻¹ * δ)))
  · rwa [map_zsmul, hψ, mul_inv_cancel_left, smul_eq_mul] at h4
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨γ', t, a1, a2⟩ := Set.mem_toFinset.1 (hsub hi)
  choose z hz using a1
  have e1 : y (γ * w i) = t • y γ' + (l : ℤ) • z := funext fun a => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hz a]
  have e2 : aux_sym_8218 z = (l : ℚ)⁻¹ • (aux_sym_8218 (y (γ * w i)) - (t : ℚ) • aux_sym_8218 (y γ')) := funext fun a => by
    have : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
    simp only [aux_sym_8218, e1, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  have a3 := of_submodule_lem_2 φ (m := (l : ℤ) ^ j) (by rintro _ ⟨i, -, rfl⟩; exact aux_sym_4350 _)
    (hΔ s z (e2 ▸ Submodule.smul_mem _ _ (sub_mem (sp _) (Submodule.smul_mem _ _ (sp _)))))
  rw [map_zsmul, smul_eq_mul] at a3
  rw [hψ, e1, map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, pow_succ']
  exact dvd_add (pow_succ' (l : ℤ) j ▸ a2.mul_left t) (mul_dvd_mul_left _ (aux_sym_1175 _ _ a3))
end aux_sym_2832.aux_sym_7288
end
