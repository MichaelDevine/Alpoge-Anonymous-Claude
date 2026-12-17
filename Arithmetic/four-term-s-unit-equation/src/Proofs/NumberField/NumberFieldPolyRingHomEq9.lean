import Proofs.NumberField.NumberFieldPlaceValuation20
import Proofs.NumberField.NumberFieldPolyFinrank30

noncomputable section

namespace aux_sym_5167.AuxNs2095

open NumberField IsDedekindDomain Height Module aux_sym_5167.aux_sym_6426 aux_sym_5167.aux_sym_6426.Field aux_sym_5167.AuxNs899 aux_sym_5167.AuxNs1900

namespace AuxNs5334

theorem aux_sym_196 {k M : Type} [Field k] [IsAlgClosed k] [Field M] (ψ : k →+* M) {n : ℕ} (hn : 0 < n)
    (s : k) (x c : M) (h : x ^ n = ψ s * c ^ n) : ∃ ζ : k, ζ ^ n = s ∧ x = ψ ζ * c := by
  by_cases hc : c = 0
  · obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq s hn
    refine ⟨ζ, hζ, ?_⟩
    subst hc
    rw [zero_pow hn.ne', mul_zero] at h
    rw [mul_zero]
    exact (pow_eq_zero_iff hn.ne').mp h
  · have hp : (Polynomial.X ^ n - Polynomial.C s : Polynomial k) ≠ 0 :=
      Polynomial.X_pow_sub_C_ne_zero hn s
    have aux_sym_7077 : c ^ n ≠ 0 := pow_ne_zero _ hc
    have hr : ((Polynomial.X ^ n - Polynomial.C s).map ψ).IsRoot (x / c) := by
      simp only [Polynomial.IsRoot, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, div_pow, h]
      field_simp
      ring
    obtain ⟨ζ, hζ⟩ := RingHom.mem_range.mp ((IsAlgClosed.splits _).mem_range_of_isRoot hp hr)
    refine ⟨ζ, ?_, ?_⟩
    · apply ψ.injective
      rw [map_pow, hζ, div_pow, h]
      field_simp
    · rw [hζ]
      field_simp

theorem aux_sym_1413 {k L : Type} [Field k] [Field L] [Algebra k L] (y : Fin 4 → L) (z0 aux_sym_7014 aux_sym_619 aux_sym_2634 α : k)
    (hα : α ^ 4 = 2) (h0 : z0 ^ 8 = 1) (h1 : aux_sym_7014 ^ 8 = 1) (h2 : aux_sym_619 ^ 8 = -1) (h3 : aux_sym_2634 ^ 8 = -1)
    (e1 : (algebraMap k L z0 * y 0) ^ 2 + (algebraMap k L aux_sym_7014 * y 1) ^ 2 =
      algebraMap k L α * (algebraMap k L aux_sym_619 * y 2) * (algebraMap k L aux_sym_2634 * y 3))
    (e2 : (algebraMap k L aux_sym_619 * y 2) ^ 2 + (algebraMap k L aux_sym_2634 * y 3) ^ 2 =
      algebraMap k L α * (algebraMap k L z0 * y 0) * (algebraMap k L aux_sym_7014 * y 1)) :
    ∃ δ β γ : k, δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧ auxDef_7056 δ β γ y := by
  refine ⟨α ^ 2 * aux_sym_619 ^ 4 * z0 ^ 4, α * aux_sym_619 * aux_sym_2634 * z0 ^ 6, -(α * z0 * aux_sym_7014 * aux_sym_619 ^ 6),
    ?_, ?_, ?_, ?_⟩
  · rw [show (α ^ 2 * aux_sym_619 ^ 4 * z0 ^ 4) ^ 2 = α ^ 4 * aux_sym_619 ^ 8 * z0 ^ 8 by ring, hα, h2, h0]
    norm_num
  · rw [show (α * aux_sym_619 * aux_sym_2634 * z0 ^ 6) ^ 8 = (α ^ 4) ^ 2 * aux_sym_619 ^ 8 * aux_sym_2634 ^ 8 * (z0 ^ 8) ^ 6 by ring,
      hα, h2, h3, h0]
    norm_num
  · rw [show (-(α * z0 * aux_sym_7014 * aux_sym_619 ^ 6)) ^ 8 = (α ^ 4) ^ 2 * z0 ^ 8 * aux_sym_7014 ^ 8 * (aux_sym_619 ^ 8) ^ 6 by ring,
      hα, h0, h1, h2]
    norm_num
  · have H0 : (algebraMap k L z0) ^ 8 = 1 := by rw [← map_pow, h0, map_one]
    have H2 : (algebraMap k L aux_sym_619) ^ 8 = -1 := by rw [← map_pow, h2, map_neg, map_one]
    simp only [auxDef_7056, Algebra.smul_def, map_mul, map_pow, map_neg]
    set a := algebraMap k L α
    set aux_sym_6643 := algebraMap k L z0
    set aux_sym_3055 := algebraMap k L aux_sym_7014
    set aux_sym_2416 := algebraMap k L aux_sym_619
    set aux_sym_9490 := algebraMap k L aux_sym_2634
    constructor
    · linear_combination (a ^ 2 * aux_sym_2416 ^ 4 * aux_sym_6643 ^ 4) * aux_sym_6643 ^ 6 * e1
        + (-(a ^ 2 * aux_sym_2416 ^ 4 * aux_sym_6643 ^ 4 * y 0 ^ 2) - a ^ 2 * aux_sym_6643 ^ 2 * aux_sym_3055 ^ 2 * aux_sym_2416 ^ 4 * y 1 ^ 2) * H0
        + (-(a ^ 2 * aux_sym_6643 ^ 2 * aux_sym_3055 ^ 2 * aux_sym_2416 ^ 4 * y 1 ^ 2)) * H2
    · linear_combination (-(a ^ 2 * aux_sym_2416 ^ 4 * aux_sym_6643 ^ 4) * aux_sym_2416 ^ 6) * e2
        + (a ^ 2 * aux_sym_2416 ^ 2 * aux_sym_9490 ^ 2 * aux_sym_6643 ^ 4 * y 3 ^ 2) * H0
        + (a ^ 2 * aux_sym_2416 ^ 4 * aux_sym_6643 ^ 4 * y 2 ^ 2 + a ^ 2 * aux_sym_2416 ^ 2 * aux_sym_9490 ^ 2 * aux_sym_6643 ^ 4 * y 3 ^ 2) * H2

end AuxNs5334

namespace AuxNs5334

theorem aux_sym_216 {k L : Type} [Field k] [Field L] [Algebra k L] (a : Fin 4 → L) (p1 p2 aux_sym_838 : Fin 4)
    (n1 : p1 ≠ 0) (aux_sym_6544 : p2 ≠ 0) (aux_sym_1186 : aux_sym_838 ≠ 0) (h_step_46777 : p1 ≠ p2) (h_step_48573 : p1 ≠ aux_sym_838) (h_step_51309 : p2 ≠ aux_sym_838)
    (z0 aux_sym_7014 aux_sym_619 aux_sym_2634 α : k)
    (hα : α ^ 4 = 2) (h0 : z0 ^ 8 = 1) (h1 : aux_sym_7014 ^ 8 = 1) (h2 : aux_sym_619 ^ 8 = -1) (h3 : aux_sym_2634 ^ 8 = -1)
    (e1 : (algebraMap k L z0 * a 0) ^ 2 + (algebraMap k L aux_sym_7014 * a p1) ^ 2 =
      algebraMap k L α * (algebraMap k L aux_sym_619 * a p2) * (algebraMap k L aux_sym_2634 * a aux_sym_838))
    (e2 : (algebraMap k L aux_sym_619 * a p2) ^ 2 + (algebraMap k L aux_sym_2634 * a aux_sym_838) ^ 2 =
      algebraMap k L α * (algebraMap k L z0 * a 0) * (algebraMap k L aux_sym_7014 * a p1)) :
    ∃ (j : Fin 3) (δ β γ : k), δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧
      auxDef_7056 δ β γ (a ∘ aux_sym_71 j) := by
  have c1 : p1 = 1 ∨ p1 = 2 ∨ p1 = 3 := by omega
  have c2 : p2 = 1 ∨ p2 = 2 ∨ p2 = 3 := by omega
  have aux_sym_10146 : aux_sym_838 = 1 ∨ aux_sym_838 = 2 ∨ aux_sym_838 = 3 := by omega
  rcases c1 with rfl | rfl | rfl <;> rcases c2 with rfl | rfl | rfl <;>
    rcases aux_sym_10146 with rfl | rfl | rfl
  all_goals first
    | (exfalso; revert n1 aux_sym_6544 aux_sym_1186 h_step_46777 h_step_48573 h_step_51309; decide)
    | (refine ⟨0, aux_sym_1413 _ z0 aux_sym_7014 aux_sym_619 aux_sym_2634 α hα h0 h1 h2 h3 ?_ ?_⟩ <;>
        simp [aux_sym_71, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨0, aux_sym_1413 _ z0 aux_sym_7014 aux_sym_2634 aux_sym_619 α hα h0 h1 h3 h2 ?_ ?_⟩ <;>
        simp [aux_sym_71, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨1, aux_sym_1413 _ z0 aux_sym_7014 aux_sym_619 aux_sym_2634 α hα h0 h1 h2 h3 ?_ ?_⟩ <;>
        simp [aux_sym_71, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨1, aux_sym_1413 _ z0 aux_sym_7014 aux_sym_2634 aux_sym_619 α hα h0 h1 h3 h2 ?_ ?_⟩ <;>
        simp [aux_sym_71, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨2, aux_sym_1413 _ z0 aux_sym_7014 aux_sym_619 aux_sym_2634 α hα h0 h1 h2 h3 ?_ ?_⟩ <;>
        simp [aux_sym_71, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨2, aux_sym_1413 _ z0 aux_sym_7014 aux_sym_2634 aux_sym_619 α hα h0 h1 h3 h2 ?_ ?_⟩ <;>
        simp [aux_sym_71, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)

theorem sym {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (a : Fin 4 → L)
    (p0 p1 p2 aux_sym_838 : Fin 4) (h_step_18781 : p0 ≠ p1) (h_step_27219 : p0 ≠ p2) (h_step_29933 : p0 ≠ aux_sym_838) (h_step_46777 : p1 ≠ p2)
    (h_step_48573 : p1 ≠ aux_sym_838) (h_step_51309 : p2 ≠ aux_sym_838) (z0 aux_sym_7014 aux_sym_619 aux_sym_2634 α : k)
    (hα : α ^ 4 = 2) (h0 : z0 ^ 8 = 1) (h1 : aux_sym_7014 ^ 8 = 1) (h2 : aux_sym_619 ^ 8 = -1) (h3 : aux_sym_2634 ^ 8 = -1)
    (e1 : (algebraMap k L z0 * a p0) ^ 2 + (algebraMap k L aux_sym_7014 * a p1) ^ 2 =
      algebraMap k L α * (algebraMap k L aux_sym_619 * a p2) * (algebraMap k L aux_sym_2634 * a aux_sym_838))
    (e2 : (algebraMap k L aux_sym_619 * a p2) ^ 2 + (algebraMap k L aux_sym_2634 * a aux_sym_838) ^ 2 =
      algebraMap k L α * (algebraMap k L z0 * a p0) * (algebraMap k L aux_sym_7014 * a p1)) :
    ∃ (j : Fin 3) (δ β γ : k), δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧
      auxDef_7056 δ β γ (a ∘ aux_sym_71 j) := by
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (by norm_num : 0 < 8)
  have hz : p0 = 0 ∨ p1 = 0 ∨ p2 = 0 ∨ aux_sym_838 = 0 := by omega
  have aux_sym_6713 : (ω * z0) ^ 8 = -1 := by rw [mul_pow, hω, h0]; ring
  have g1 : (ω * aux_sym_7014) ^ 8 = -1 := by rw [mul_pow, hω, h1]; ring
  have g2 : (ω * aux_sym_619) ^ 8 = 1 := by rw [mul_pow, hω, h2]; ring
  have aux_sym_8244 : (ω * aux_sym_2634) ^ 8 = 1 := by rw [mul_pow, hω, h3]; ring
  rcases hz with rfl | rfl | rfl | rfl
  · exact aux_sym_216 a p1 p2 aux_sym_838 h_step_18781.symm h_step_27219.symm h_step_29933.symm h_step_46777 h_step_48573 h_step_51309 z0 aux_sym_7014 aux_sym_619 aux_sym_2634 α hα h0 h1 h2 h3
      e1 e2
  · exact aux_sym_216 a p0 p2 aux_sym_838 h_step_18781 h_step_46777.symm h_step_48573.symm h_step_27219 h_step_29933 h_step_51309 aux_sym_7014 z0 aux_sym_619 aux_sym_2634 α hα h1 h0 h2 h3
      (by linear_combination e1) (by linear_combination e2)
  · exact aux_sym_216 a aux_sym_838 p0 p1 h_step_51309.symm h_step_27219 h_step_46777 h_step_29933.symm h_step_48573.symm h_step_18781 (ω * aux_sym_619) (ω * aux_sym_2634) (ω * z0)
      (ω * aux_sym_7014) α hα g2 aux_sym_8244 aux_sym_6713 g1
      (by simp only [map_mul]; linear_combination (algebraMap k L ω) ^ 2 * e2)
      (by simp only [map_mul]; linear_combination (algebraMap k L ω) ^ 2 * e1)
  · exact aux_sym_216 a p2 p0 p1 h_step_51309 h_step_29933 h_step_48573 h_step_27219.symm h_step_46777.symm h_step_18781 (ω * aux_sym_2634) (ω * aux_sym_619) (ω * z0)
      (ω * aux_sym_7014) α hα aux_sym_8244 g2 aux_sym_6713 g1
      (by simp only [map_mul]; linear_combination (algebraMap k L ω) ^ 2 * e2)
      (by simp only [map_mul]; linear_combination (algebraMap k L ω) ^ 2 * e1)

end AuxNs5334

theorem AuxNs5334 : AuxNs285 := by
  intro k L _ _ _ _ _ a h
  obtain ⟨σ, α', A, B, C, E, hα, hA, hB, hC, hE, e1, e2⟩ := h
  beta_reduce at hA hB hC hE
  let ψ : k →+* AlgebraicClosure L := (algebraMap L (AlgebraicClosure L)).comp (algebraMap k L)
  have hψ : ∀ s : k, ψ s = algebraMap L (AlgebraicClosure L) (algebraMap k L s) := fun _ => rfl
  obtain ⟨α, hα', rfl⟩ := AuxNs5334.aux_sym_196 ψ (n := 4) (by norm_num) 2 α' 1 (by
    rw [hα, map_ofNat]; ring)
  obtain ⟨z0, h0, rfl⟩ := AuxNs5334.aux_sym_196 ψ (n := 8) (by norm_num) 1 A
    (algebraMap L (AlgebraicClosure L) (a (σ 0))) (by rw [hA, map_one ψ, one_mul, map_pow])
  obtain ⟨aux_sym_7014, h1, rfl⟩ := AuxNs5334.aux_sym_196 ψ (n := 8) (by norm_num) 1 B
    (algebraMap L (AlgebraicClosure L) (a (σ 1))) (by rw [hB, map_one ψ, one_mul, map_pow])
  obtain ⟨aux_sym_619, h2, rfl⟩ := AuxNs5334.aux_sym_196 ψ (n := 8) (by norm_num) (-1) C
    (algebraMap L (AlgebraicClosure L) (a (σ 2))) (by rw [hC, map_neg ψ, map_one ψ, map_pow]; ring)
  obtain ⟨aux_sym_2634, h3, rfl⟩ := AuxNs5334.aux_sym_196 ψ (n := 8) (by norm_num) (-1) E
    (algebraMap L (AlgebraicClosure L) (a (σ 3))) (by rw [hE, map_neg ψ, map_one ψ, map_pow]; ring)
  apply AuxNs5334.sym a (σ 0) (σ 1) (σ 2) (σ 3) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) z0 aux_sym_7014 aux_sym_619 aux_sym_2634 α hα' h0 h1 h2 h3
  · apply (algebraMap L (AlgebraicClosure L)).injective
    simp only [hψ, map_add, map_mul, map_pow, mul_one] at e1 ⊢
    linear_combination e1
  · apply (algebraMap L (AlgebraicClosure L)).injective
    simp only [hψ, map_add, map_mul, map_pow, mul_one] at e2 ⊢
    linear_combination e2

end aux_sym_5167.AuxNs2095
