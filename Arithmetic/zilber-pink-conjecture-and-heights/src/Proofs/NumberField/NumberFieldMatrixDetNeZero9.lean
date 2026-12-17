import Proofs.Measure.MeasurableMeasureIntermediateField
import Proofs.Matrix.MatrixComplexFinsetNeZero3
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixNeZero2
import Proofs.NumberField.NumberFieldMatrixSubmodule7
import Proofs.Matrix.MatrixDetFinrankLe9
set_option autoImplicit false
noncomputable section
section
namespace aux_sym_2832.aux_sym_2594.I
open Matrix Complex aux_sym_2832.aux_sym_7288
open aux_sym_2859 (aux_sym_165 aux_sym_529 aux_sym_53 aux_sym_1065 aux_sym_4578 auxDef_13887 aux_sym_8482)
variable {ι κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype κ'] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
  {θ : (ι → ℝ) → ℂ}
theorem aux_lem_30881 (tr : sumDef_161) (aux_sym_4960 : auxDef_5618) : ∃ e : ℕ, e ≤ 6 ∧ ∀ {E : Matrix ι ι ℤ} {J θ g H c₀}, aux_sym_4578 E J θ → auxDef_13887 g E θ → aux_sym_1148 θ → 0 < H →
    aux_decl_224 E θ (4 * H) 0 c₀ ≠ 0 → ∀ (P Q : ι → ℝ) (n : ℕ), 0 < n → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ]
      (ν : ℂ →*₀ Γ) t, AuxNs5604 ν t → ∀ C w, C = t ^ 2 ^ Fintype.card ι * aux_sym_225 ν ![1, 1 / 2] ^ g * aux_sym_225 ν (aux_sym_638 (aux_decl_224 E θ (4 * H) 0)) →
      w = wt ν E θ (aux_decl_224 E θ (4 * H) 0 c₀) →
      (w (4 * H) (P + Q) * w (4 * H) (P - Q) ≤ C ^ e * (w (4 * H) P * w (4 * H) Q) ^ 2 ∧
        (w (4 * H) P * w (4 * H) Q) ^ 2 ≤ C ^ e * (w (4 * H) (P + Q) * w (4 * H) (P - Q))) ∧
      w (4 * H) P ^ n ^ 2 ≤ C ^ (e * (n ^ 2 + 1)) * w (4 * H) (n • P) ∧ w (4 * H * n) P ≤ C ^ e * w (4 * H) P := by
  obtain ⟨e, β, h⟩ := tr
  refine ⟨e, β, fun {E J θ g H c₀} T q nz H0 h0 P Q n n0 Γ _ ν t p C w hC hw => ?_⟩
  have v : ∀ m : Fin 2 → ℤ, (of fun i => ![P i, Q i]) *ᵥ aux_sym_529 m = (m 0 : ℝ) • P + (m 1 : ℝ) • Q := fun m =>
    funext fun i => by simp [mulVec, dotProduct, aux_sym_529, mul_comm]
  have s := aux_sym_4960 ι E J θ g H n 2 (of fun i => ![P i, Q i]) 0 c₀ T q nz H0 n0 h0 Γ ν t p
  obtain ⟨φ, ψ, s1, s2, aux_sym_7098, aux_sym_9858⟩ : ∃ φ ψ, aux_sym_9112 (n • AddMonoidHom.inl (ι → ℤ) (Fin 2 → ℤ)) (2 * H)
      (t ^ 2 ^ Fintype.card ι * aux_sym_225 ν ![1, 1 / 2] ^ g) (aux_sym_225 ν (aux_sym_638 (aux_decl_224 E θ (4 * H) 0))) φ ψ ∧ (∀ a, ψ a ≠ 0) ∧
      (∀ m, ψ (0, m) = w (4 * H) ((m 0 : ℝ) • P + (m 1 : ℝ) • Q)) ∧
      ∀ a, ν ((aux_decl_224 E θ (4 * H) 0 c₀)⁻¹ * aux_sym_1065 E (aux_sym_53 (4 * H * n) a) θ P) = φ (a, ![1, 0]) :=
    ⟨_, _, s.1, s.2, fun m => hw ▸ congrArg (aux_sym_225 ν) (funext fun c => by
      rw [Prod.mk_add_mk, zero_add, add_zero, aux_decl_79, v, zero_mulVec, dotProduct_zero, exp_zero, mul_one,
        div_eq_inv_mul, show aux_sym_53 (4 * H * n) (fun i => ((n * c i : ℕ) : ℤ)) = aux_sym_53 (4 * H) fun i => ((c i : ℕ) : ℤ) from
          funext fun i => by
            have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n0.ne'
            simp only [aux_sym_53]
            push_cast
            rw [mul_comm (n : ℝ), mul_div_mul_right _ _ this]]
      rfl), fun a => by simp only [aux_decl_79, v]; simp [div_eq_inv_mul]⟩
  obtain ⟨t1, t2, aux_sym_9222, -⟩ := h _ _ _ _ _ _ _ _ _ s1 s2
  rw [← hC] at t1 t2 aux_sym_9222
  refine ⟨by simpa [aux_sym_7098, sub_eq_add_neg] using t1 (0, ![1, 0]) (0, ![0, 1]),
    by simpa [aux_sym_7098, Nat.cast_smul_eq_nsmul] using (aux_sym_9222 (0, ![1, 0]) n).1, (congrFun₂ hw _ _).trans_le
      (aux_lem_18451 fun c => (aux_sym_9858 _).trans_le ?_)⟩
  have a := s1.le (fun i => ((c i : ℕ) : ℤ), ![1, 0]) 0
  have b := t2 (0, ![1, 0]) (fun i => ((c i : ℕ) : ℤ), 0) n n0 ⟨_, rfl⟩
  rw [map_zero, add_zero] at a
  rw [Prod.mk_add_mk, zero_add, add_zero, aux_sym_7098] at b
  simpa using a.trans b
theorem aux_lem_15198 : auxDef_6 → AuxNs474 → sumDef_161 → auxDef_5618 → matrixDef_173 → matrixSubmoduleCardDef_3 := by
  rintro h0 h1 tr aux_sym_4960 nz ι _ _ _ ⟨H, rfl⟩ M0 R₀ hB₀ β β'
  obtain ⟨e, h_step_39726, lc⟩ := aux_lem_30881 (ι := ι) tr aux_sym_4960
  replace h_step_39726 : e ≤ R₀ := h_step_39726.trans (le_trans (by norm_num) hB₀)
  have h_step_6302 : e * (Fintype.card ι + Fintype.card (ι → Fin (4 * H)) + 2 ^ Fintype.card ι) ≤ aux_sym_3620.E 1 R₀ := (aux_sym_3620.aux_sym_302 (k := 0) hB₀ (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54 | apply aux_sym_3620.Le.aux_sym_53)))
  refine ⟨e * (Fintype.card ι + Fintype.card (ι → Fin (4 * H)) + (2 ^ Fintype.card ι : ℕ)),
    by exact_mod_cast h_step_6302, fun E J θ g T q hg a0 => ?_⟩
  clear β β' h_step_39726 h_step_6302 hB₀
  replace nz := nz ι E J θ g T q
  obtain ⟨c₀, s0⟩ := Function.ne_iff.1 (complex_ne_zero_lem_8 a0).1
  replace lc := fun P Q n n0 Γ (_ : LinearOrderedCommGroupWithZero Γ) ν t p =>
    lc T q nz (by omega) s0 P Q n n0 Γ ν t p _ _ rfl rfl
  have : Nonempty (ι → Fin (4 * H)) := ⟨c₀⟩
  have p0 : 0 ≤ complexDef_631 (aux_decl_224 E θ (4 * H) 0) := a0.elim fun t h => ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  obtain ⟨r1, r2⟩ := aux_lem_13630 h1 a0 p0
  obtain ⟨aux_sym_1252, aux_sym_8663⟩ := aux_sym_6074 h1 a0
  obtain ⟨aux_sym_1726, aux_sym_9842⟩ := (h1.2.1 _ _ aux_sym_1252).2 g
  obtain ⟨aux_sym_6830, aux_sym_10713⟩ := h1.2.2 _ _ _ _ aux_sym_1726 r1
  have key : ∀ {α β : Type} [Fintype α] [Fintype β] [Nonempty β] {x : α → ℂ} {y : β → ℂ} {k : ℕ},
      (∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, AuxNs5604 ν t → aux_sym_225 ν x ≤ (t ^ 2 ^ Fintype.card ι *
        aux_sym_225 ν ![1, 1 / 2] ^ g * aux_sym_225 ν (aux_sym_638 (aux_decl_224 E θ (4 * H) 0))) ^ k * aux_sym_225 ν y) → aux_sym_9507 y → x ≠ 0 → aux_sym_9507 x ∧ complexDef_631 x ≤ complexDef_631 y + k *
          (Fintype.card ι + Fintype.card (ι → Fin (4 * H)) + (2 ^ Fintype.card ι : ℕ)) * (complexDef_631 (aux_decl_224 E θ (4 * H) 0) + 1) :=
    fun {α β} _ _ _ x y k h hy x0 => by
      obtain ⟨aux_sym_8407, aux_sym_6691⟩ := (h1.2.1 _ _ aux_sym_6830).2 k
      obtain ⟨aux_sym_5404, aux_sym_9087⟩ := h1.2.2 _ _ _ _ aux_sym_8407 hy
      refine ((h1.1 _ _ x _ (2 ^ Fintype.card ι * k) fun Γ _ ν t p => ?_).2 aux_sym_5404 x0).imp_right fun b => b.trans ?_
      · rw [aux_lem_15299, aux_lem_21317, aux_lem_15299, aux_lem_21317, pow_mul, ← mul_assoc, ← mul_pow, ← mul_assoc]
        exact h Γ ν t p
      · rw [aux_sym_9087, aux_sym_6691, aux_sym_10713, aux_sym_9842, Nat.cast_mul, add_comm _ (complexDef_631 y), add_assoc, mul_comm _ (k : ℝ), ← mul_add, mul_assoc]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ k.cast_nonneg)
        have := (mul_le_of_le_one_right g.cast_nonneg aux_sym_8663).trans (Nat.cast_le.2 hg)
        have := mul_nonneg (add_nonneg (Fintype.card ι).cast_nonneg (2 ^ Fintype.card ι : ℕ).cast_nonneg) p0
        have := (Fintype.card (ι → Fin (4 * H))).cast_nonneg (α := ℝ)
        linarith
  have sc : ∀ {N P}, aux_sym_9507 ((aux_decl_224 E θ (4 * H) 0 c₀)⁻¹ • aux_decl_224 E θ N P) → aux_sym_9507 (aux_decl_224 E θ N P) := fun h =>
    smul_inv_smul₀ s0 (aux_decl_224 E θ _ _) ▸ ((h1.2.1 _ _ h).1 _ s0).1
  have sc' := fun {N P} (h : aux_sym_9507 (aux_decl_224 E θ N P)) => (h1.2.1 _ _ h).1 _ (inv_ne_zero s0)
  have ne := fun {N} h h2 P => smul_ne_zero (inv_ne_zero s0) (aux_ne_zero_lem_634 T nz (N := N) h h2 P)
  have aux_sym_9071 := ne M0 (Dvd.dvd.mul_right (by norm_num) H)
  have aux_sym_4826 : ∀ P Q, (fun p : _ × _ => ((aux_decl_224 E θ (4 * H) 0 c₀)⁻¹ • aux_decl_224 E θ (4 * H) P) p.1 *
      ((aux_decl_224 E θ (4 * H) 0 c₀)⁻¹ • aux_decl_224 E θ (4 * H) Q) p.2) ≠ 0 := fun P Q => (Function.ne_iff.1 (aux_sym_9071 P)).elim fun i hi =>
    (Function.ne_iff.1 (aux_sym_9071 Q)).elim fun j hj => Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩
  have aux_sym_10535 : ∀ {α : Type} {x : α → ℂ} (k : ℕ), x ≠ 0 → x ^ k ≠ 0 := fun k h =>
    Function.ne_iff.2 ((Function.ne_iff.1 h).imp fun i => pow_ne_zero k)
  have pr := fun P Q (a : aux_sym_9507 (aux_decl_224 E θ (4 * H) P)) (b : aux_sym_9507 (aux_decl_224 E θ (4 * H) Q)) => key (fun Γ _ ν t p => by
    rw [aux_lem_15299, aux_lem_21317, aux_lem_15299]
    exact (lc P Q 1 one_pos Γ _ ν t p).1.1) ((h1.2.1 _ _ (h1.2.2 _ _ _ _ (sc' a).1 (sc' b).1).1).2 2).1
      (aux_sym_4826 (P + Q) (P - Q))
  have pm := fun P Q a b => (aux_decl_115 h0 (aux_sym_9071 _) (aux_sym_9071 _) (pr P Q a b).1).imp sc sc
  let G : AddSubgroup (ι → ℝ) :=
    { carrier := {P | aux_sym_9507 (aux_decl_224 E θ (4 * H) P)}
      zero_mem' := a0
      add_mem' := fun a b => (pm _ _ a b).1
      neg_mem' := fun {P} a => zero_sub P ▸ (pm _ _ a0 a).2 }
  refine ⟨{ G with smul_mem' := fun x P a => sc ((h0.1 _ _).2.1.2 ⟨aux_sym_9071 _, fun i j => ?_⟩) }, fun _ => Iff.rfl,
    fun a => ((h1.1 _ _ _ _ 0 (aux_lem_17471 fun c => ?_)).2 a0 (aux_ne_zero_lem_634 T nz M0 (by omega) _)).1, fun P a => ⟨?_, fun Q b => ?_⟩⟩
  · have := G.zsmul_mem a x.num
    rw [← Int.cast_smul_eq_zsmul ℚ, ← Rat.den_mul_eq_num, mul_smul, Nat.cast_smul_eq_nsmul] at this
    refine .of_pow (pow_pos x.den_pos 2) ?_
    rw [div_pow]
    exact ((h0.1 _ _).2.1.1 (key (fun Γ _ ν t p => by
      rw [aux_lem_21317]
      exact (lc (x • P) 0 x.den x.den_pos Γ _ ν t p).2.1) (sc' this).1 (aux_sym_10535 _ (aux_sym_9071 _))).1).2 i j
  · obtain ⟨z, d, aux_sym_7014, k⟩ := complex_eq_lem_469 T M0 ((fun i => ((c i : ℕ) : ℤ)) + (4 * H) • a)
    have r := aux_sym_2859.D.aux_eq_lem_15002 E M0 one_pos (fun i => ((c i : ℕ) : ℤ)) a
    rw [mul_one, aux_lem_32901] at r
    refine ⟨_ * z, 2 * (4 * H), d, by omega, (mul_pow _ _ _).trans (by rw [r, aux_sym_7014, mul_one]), ?_⟩
    rw [mul_assoc, ← k, aux_eq_lem_16499, aux_eq_lem_6825 M0, aux_decl_224, aux_sym_1065, aux_sym_1065, add_comm (aux_sym_529 a)]
    simp [aux_sym_165, aux_eq_lem_14222]
  · rintro _ aux_sym_3759 ⟨n, rfl⟩
    have := key (fun Γ _ ν t p => (lc P 0 n (pos_of_mul_pos_right aux_sym_3759 M0.le) Γ _ ν t p).2.2) (sc' a).1
      (ne aux_sym_3759 (Dvd.dvd.mul_right (by omega) n) P)
    exact ⟨sc this.1, (sc' (sc this.1)).2 ▸ (sc' a).2 ▸ this.2⟩
  · obtain ⟨c1, c2⟩ := pm P Q a b
    obtain ⟨d1, d2⟩ := h1.2.2 _ _ _ _ (sc' a).1 (sc' b).1
    obtain ⟨d3, aux_sym_5663⟩ := h1.2.2 _ _ _ _ (sc' c1).1 (sc' c2).1
    have aux_sym_6133 := ((h1.2.1 _ _ d1).2 2).2
    have aux_sym_7310 := (pr P Q a b).2
    have h_step_52562 := (key (fun Γ _ ν t p => by
      rw [aux_lem_15299, aux_lem_21317, aux_lem_15299]
      exact (lc P Q 1 one_pos Γ _ ν t p).1.2) d3 (aux_sym_10535 2 (aux_sym_4826 P Q))).2
    rw [aux_sym_6133, d2, aux_sym_5663, (sc' a).2, (sc' b).2, (sc' c1).2, (sc' c2).2, Nat.cast_ofNat] at aux_sym_7310 h_step_52562
    exact abs_le.2 ⟨by linarith, by linarith⟩
end aux_sym_2832.aux_sym_2594.I
end
section
namespace aux_sym_2832.aux_sym_2594
open Matrix Complex NumberField aux_sym_2832.aux_sym_7288
open aux_sym_2859 (aux_sym_165 aux_sym_1914 aux_sym_529 aux_sym_53 aux_sym_1065 aux_sym_4578 aux_sym_7951 Std auxDef_13887 aux_sym_8482 IsRat aux_sym_3395 aux_sym_4062 aux_decl_845 aux_sym_270 aux_sym_27)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}
theorem aux_lem_20106 (h1 : AuxNs474) (p1 : aux_sym_918) (aux_sym_1323 : aux_sym_4884) : numberFieldMatrixFinrankDef_8 := by
  refine fun ι _ _ R₀ hB₀ β => ⟨12 * 2 ^ Fintype.card (Option ι) + 2, (aux_sym_3620.aux_sym_302 (k := 0) hB₀ (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54 | apply aux_sym_3620.Le.aux_sym_53))), fun E J θ k _ η N' R w => ?_⟩
  clear β hB₀
  rw [show 4 * R + 3 = 2 * (2 * R + 1) + 1 by ring]
  intro y T aux_sym_3759 h_step_17050 hw G A lo num n
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ n * N' := ⟨_, rfl⟩
  have n0 : 0 < N := hN ▸ by positivity
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  have sj : ∀ {P : (ι → ZMod (2 * N ^ 2)) → Prop}, (∀ x, P (aux_sym_2058 N x)) → ∀ x, P x := fun h x => aux_eq_lem_833 n0 x ▸ h _
  have aux_sym_3409 : ∀ j : ℤ, j ∈ Finset.Icc (-(R * 2 ^ n : ℤ)) (R * 2 ^ n) ↔ |(j : ℝ) / 2 ^ n| ≤ R := fun j => by
    rw [Finset.mem_Icc, ← abs_le, abs_div, div_le_iff₀ (by positivity), abs_of_pos (a := (2 : ℝ) ^ n) (by positivity)]
    norm_cast
  replace A : ∀ j : Finset.Icc (-(R * 2 ^ n : ℤ)) (R * 2 ^ n), aux_sym_9507 (aux_decl_224 E θ N (((j : ℝ) / 2 ^ n) • w)) ∧
      complexDef_631 (aux_decl_224 E θ N (((j : ℝ) / 2 ^ n) • w)) ≤ η := fun j => by
    have := A N n0 (hN ▸ dvd_mul_left _ _) (j / 2 ^ n) (by exact_mod_cast (aux_sym_3409 j).1 j.2)
    exact_mod_cast this
  choose t t0 ht using fun j => (complex_ne_zero_lem_8 (A j).1).2
  have f1 : ∀ a : ι → ℤ, aux_sym_53 N (2 ^ n • a) = aux_sym_53 N' a := fun a => hN ▸ aux_eq_lem_14646 (by positivity) N' a
  have f2 : ∀ a : ι → ℤ, aux_sym_53 N (N • a) = aux_sym_529 a := aux_eq_lem_6825 n0
  have aux_sym_4826 : ∀ x a p, ‖aux_sym_10417 E θ N (aux_sym_2058 N (2 ^ n • a - x)) (aux_sym_2058 N x) p‖ = ‖aux_sym_1065 E (aux_sym_53 N' a) θ p‖ := fun x a p => by
    rw [aux_eq_lem_5189 T n0, eq_of_complex_lem_1000, ← aux_eq_lem_16499, add_sub_cancel, f1, Pi.smul_apply, norm_smul, norm_eq_lem_101, one_mul]
  let ψ : ℤ × (ι → ℤ) →+ ZMod (2 * N ^ 2) × (ι → ZMod (2 * N ^ 2)) :=
    .prodMap (2 ^ n • Int.castAddHom _) (N • N' • aux_sym_2058 N)
  have hψ : ∀ i z, ψ (i, z) = (((2 ^ n * i : ℤ) : ZMod _), aux_sym_2058 N (N • N' • z)) := fun i z =>
    Prod.ext (by simp [ψ]) (by rw [map_nsmul, map_nsmul]; rfl)
  clear_value ψ
  refine (complex_sum_ne_zero_of_number_field_lem_2 aux_sym_1323 k ψ.range (1, 0) n (2 ^ Fintype.card (Option ι)) (2 * R + 1)
    (fun b : Finset.Icc (-(R * 2 ^ n : ℤ)) (R * 2 ^ n) × _ => ((b.1 : ℤ), b.2))
    (fun a b => t b.1 * aux_sym_10417 E θ N a b.2 (((b.1 : ℝ) / 2 ^ n) • w)) η (Real.exp (η - R / 2)) (fun i => aux_sym_2058 N (2 ^ n • y i))
    ⟨(1, 0), by clear * - hψ; simp [hψ]⟩ ?_ (by linarith) (Real.exp_pos _) (fun ⟨j, x⟩ => ?_) (fun σ hσ => ?_) (fun a ξ ⟨j₀, x⟩ j h => ?_)
    ?_ ?_).imp fun ξ ⟨h_step_55555, H⟩ => ⟨h_step_55555, fun j hj a => ?_⟩
  rotate_right
  · have := H (⟨j, Finset.mem_Icc.2 (abs_le.1 hj)⟩, aux_sym_2058 N (N • N' • a)) j ⟨(0, a), by clear * - hψ; simp [hψ]⟩
    simp only [aux_eq_lem_5189 T n0, f1, f2] at this
    simp only [aux_eq_lem_8984 (aux_sym_529 _), mul_left_comm (ξ _), ← Finset.mul_sum] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (t0 _))).resolve_left (aux_ne_zero_lem_412 _)
  · refine le_trans (Nat.card_le_card_of_injective (fun x => ⟨fun o => o.elim x.1.1 x.1.2, funext fun o => by
      cases o
      exacts [congrArg Prod.fst x.2, congrFun (congrArg Prod.snd x.2) _]⟩) fun x y h => ?_)
      ((aux_sym_2859.aux_lem_13189 (Option ι)).2 N n0)
    have := congrFun (congrArg Subtype.val h)
    exact Subtype.ext (Prod.ext (this none) (funext fun i => this (some i)))
  · induction x using sj with | _ x => ?_
    have le := h1.1 _ _ (fun a => t j * aux_sym_10417 E θ N a (aux_sym_2058 N x) (((j : ℝ) / 2 ^ n) • w)) _ 0
      (aux_lem_17471 (y := t j • aux_decl_224 E θ N (((j : ℝ) / 2 ^ n) • w)) (sj fun a => by
        obtain ⟨z, c, aux_sym_7014, e⟩ := complex_eq_lem_469 T n0 (x + a)
        refine ⟨aux_sym_2859.aux_sym_2758 (aux_sym_165 E (aux_sym_53 N a) (aux_sym_53 N x) / 2) * z, 2 * (N * N), c, by positivity, by
          rw [mul_pow, aux_sym_2859.D.aux_eq_lem_15002 E n0 n0, ← mul_assoc, pow_mul, aux_sym_7014, one_pow, one_mul], ?_⟩
        rw [aux_eq_lem_5189 T n0, eq_of_complex_lem_1000, ← aux_eq_lem_16499, Pi.smul_apply, e, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring))
    obtain ⟨z, hz⟩ := Function.ne_iff.1 T.ne
    obtain ⟨a, ha⟩ := lo (((j : ℝ) / 2 ^ n) • w) z
    have ne : (fun a => t j * aux_sym_10417 E θ N a (aux_sym_2058 N x) (((j : ℝ) / 2 ^ n) • w)) ≠ 0 := fun h => by
      rw [← aux_sym_4826 x, (mul_eq_zero.1 (congrFun h _)).resolve_left (t0 j), norm_zero, mul_zero] at ha
      exact hz (norm_le_zero_iff.1 ha)
    have s := (h1.2.1 _ _ (A j).1).1 _ (t0 j)
    exact ⟨le.1 (ht j), ne, (le.2 s.1 ne).2.trans (by rw [s.2, Nat.cast_zero, add_zero]; exact (A j).2)⟩
  · obtain ⟨u, b, H⟩ := G σ hσ N n0
    obtain ⟨U, hU⟩ := of_complex_lem_2 T n0 H
    let φ := ((LinearEquiv.refl _ (ZMod (2 * N ^ 2))).skewProd U
      (LinearMap.toSpanSingleton _ _ (aux_sym_2058 N (N' • N' • b)))).restrictScalars ℤ
    have hφ : ∀ (j : ℤ) x, φ (j, aux_sym_2058 N x) = ((j : ZMod _), aux_sym_2058 N ((j * N') • N' • b + u *ᵥ x)) := fun j x => by
      simp only [φ, LinearEquiv.restrictScalars_apply, LinearEquiv.skewProd_apply, LinearEquiv.refl_apply, hU,
        LinearMap.toSpanSingleton_apply, Int.cast_smul_eq_zsmul, map_add, mul_smul, natCast_zsmul, map_zsmul, add_comm]
    refine ⟨φ, ?_, U.toEquiv, Equiv.prodCongrRight fun j => U.toEquiv.trans (Equiv.addRight
      (((j : ℤ) : ZMod (2 * N ^ 2)) • aux_sym_2058 N (N' • N' • b))), fun ⟨j, x⟩ => ⟨rfl, ?_⟩⟩
    · rintro _ ⟨⟨i, z⟩, rfl⟩
      refine ⟨(i, i • b + u *ᵥ z), ?_⟩
      rw [hψ, hψ, hφ, mulVec_smul, mulVec_smul, smul_add, smul_add]
      congr 3
      ext l
      simp [hN]
      ring
    · induction x using sj with | _ x => ?_
      obtain ⟨s, hs⟩ := exists_of_ring_hom_complex_lem_7 T n0 H (j * N') x
      rw [show (((j * N' : ℤ) : ℝ) / N) = j / 2 ^ n by
        rw [hN]; push_cast; exact mul_div_mul_right _ _ (by positivity)] at hs
      refine ⟨σ (t j) * s / t j, sj fun a => ?_⟩
      change _ = _ * (t j * aux_sym_10417 E θ N (U _) (φ (j, aux_sym_2058 N x)).2 (((j : ℝ) / 2 ^ n) • w))
      rw [map_mul, hs, hU, hφ, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (t0 j)]
  · induction x using sj with | _ x => ?_
    obtain ⟨-, a2, a3⟩ := aux_sym_2859.aux_lem_1878 ι E J
    have aux_sym_5862 := norm_pos_iff.2 (t0 j₀)
    have := p1 ι E J _ (Real.exp η * ((∑ i, ‖ξ i‖) * ⨆ a, ‖t j₀ * aux_sym_10417 E θ N a (aux_sym_2058 N x) (((j₀ : ℝ) / 2 ^ n) • w)‖))
      ((j₀ - j) / 2 ^ n) 0 w R (a3 _ (fun i => ξ i * t j₀) (fun i => aux_sym_10417 E θ N (a i) (aux_sym_2058 N x)) fun i => a2 _ _ (a2 _ _ T.aux_sym_5811))
      (fun z => ?_) ((eq_or_ne w 0).elim (by rintro rfl; simp [aux_sym_1914, aux_sym_165]) fun h => (T.aux_sym_5331.pos w h).le) hw
      (fun i hi => ?_) _ ((aux_sym_3409 _).1 j₀.2)
    · simp only [zero_add, mul_assoc] at this
      exact this.trans_eq (by rw [sub_eq_add_neg, Real.exp_add]; ring)
    · rw [Finset.sum_mul, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [mul_assoc, norm_mul, mul_left_comm, norm_mul, aux_sym_10417, aux_sym_1065, aux_sym_1065, norm_mul, norm_mul, norm_eq_lem_101, norm_eq_lem_101, one_mul, one_mul]
      obtain ⟨c, hc⟩ := lo (((j₀ : ℝ) / 2 ^ n) • w) (z + _ + _)
      refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hc aux_sym_5862.le).trans ?_) (norm_nonneg _)
      rw [mul_left_comm, ← aux_sym_4826 x, ← norm_mul]
      exact mul_le_mul_of_nonneg_left (Finite.le_ciSup (fun a => ‖t j₀ * aux_sym_10417 E θ N a (aux_sym_2058 N x) _‖) _) (Real.exp_pos _).le
    · have e : ((j₀ : ℝ) - j) / 2 ^ n + i = (j₀ - j + 2 ^ n * i : ℤ) / 2 ^ n := by
        push_cast
        field_simp
      rw [e] at hi ⊢
      have := h (⟨_, (aux_sym_3409 _).2 hi⟩, aux_sym_2058 N x) ⟨(i, 0), by clear * - hψ; simp [hψ]⟩
      simp only [mul_left_comm (ξ _), ← Finset.mul_sum] at this
      simp only [zero_add, mul_assoc, mul_left_comm (ξ _), ← Finset.mul_sum]
      exact mul_eq_zero_of_right _ ((mul_eq_zero.1 this).resolve_left (t0 _))
  · classical
    refine ⟨Finset.univ.filter fun b => 2 ^ n ∣ (b.1 : ℤ) ∧ b.2 = 0, (Finset.card_le_card_of_injOn
      (t := Finset.Icc (-R : ℤ) R) (fun b => (b.1 : ℤ) / 2 ^ n) ?_ ?_).trans (by simp; omega), ?_⟩
    · rintro ⟨⟨_, h⟩, _⟩ hb
      obtain ⟨⟨i, rfl⟩, -⟩ := (Finset.mem_filter.1 hb).2
      have := (aux_sym_3409 _).1 h
      rw [Int.cast_mul, Int.cast_pow, Int.cast_two, mul_div_cancel_left₀ _ (by positivity)] at this
      simpa [← abs_le] using (show |i| ≤ R by exact_mod_cast this)
    · intro b hb c hc e
      have hb := (Finset.mem_filter.1 hb).2
      have hc := (Finset.mem_filter.1 hc).2
      exact Prod.ext (Subtype.ext ((Int.ediv_left_inj hb.1 hc.1).1 e)) (hb.2.trans hc.2.symm)
    · rintro ⟨j, x⟩ ⟨⟨i, z⟩, e⟩
      rw [hψ, Prod.mk.injEq, ZMod.intCast_eq_intCast_iff_dvd_sub] at e
      obtain ⟨e, rfl⟩ := e
      obtain ⟨c, hc⟩ := (aux_sym_2859.aux_decl_742 aux_sym_2859.aux_lem_1878 ι E J θ T).2.1 (AddSubgroup.zmultiples (N' • z))
        (((j : ℝ) / 2 ^ n) • w) _ (AddSubgroup.mem_zmultiples _)
      refine ⟨(j, 0), Finset.mem_filter.2 ⟨Finset.mem_univ _, (dvd_sub_left (dvd_mul_right _ i)).1
        (Dvd.dvd.trans ⟨2 * N' * N, by rw [hN]; push_cast; ring⟩ e), rfl⟩,
        aux_sym_2859.aux_sym_2758 (aux_sym_165 E (aux_sym_529 (N' • z)) (((j : ℝ) / 2 ^ n) • w) / 2) * c, fun l => ?_⟩
      rw [← map_zero (aux_sym_2058 N), ← smul_zero (A := ι → ℤ) N]
      simp only [aux_eq_lem_5189 T n0, f1, f2]
      rw [aux_eq_lem_8984 (aux_sym_529 _), aux_eq_lem_8984 (aux_sym_529 0), show aux_sym_529 (0 : ι → ℤ) = 0 from funext fun _ => Int.cast_zero, hc,
        show ∀ p, aux_sym_165 E 0 p = 0 from fun _ => zero_dotProduct _, zero_div, aux_eq_lem_14222, add_zero]
      · ring
      · rintro _ ⟨m, rfl⟩
        refine ⟨y l ⬝ᵥ E *ᵥ (m • z), ?_⟩
        simp only [aux_sym_165, aux_sym_53, aux_sym_529, dotProduct, mulVec, map_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        simp only [nsmul_eq_mul]
        push_cast
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by field_simp
  · have d1 : (1 : ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast Module.finrank_pos
    have aux_sym_7933 : 0 ≤ Real.log (R + 1) := Real.log_nonneg (by simp)
    have l1 : Real.log (2 * (2 * R + 1 : ℕ) + 1) ≤ 2 + Real.log (R + 1) := by
      rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log (by positivity)]
      push_cast
      nlinarith [Real.quadratic_le_exp_of_nonneg zero_le_two, Nat.cast_nonneg (α := ℝ) R]
    rw [Real.log_exp]
    push_cast at num l1 ⊢
    have v0 : (0 : ℝ) ≤ 2 ^ Fintype.card (Option ι) * Module.finrank ℚ k := by positivity
    nlinarith [mul_le_mul_of_nonneg_left l1 v0, mul_nonneg v0 aux_sym_7933, mul_nonneg v0 (sub_nonneg.2 h_step_17050),
      mul_nonneg (sub_nonneg.2 d1) (add_nonneg (zero_le_one.trans h_step_17050) aux_sym_7933)]
end aux_sym_2832.aux_sym_2594
end
section
namespace aux_sym_2832.aux_sym_2594
open Matrix
open aux_sym_2859 (aux_sym_165 aux_sym_1914 aux_sym_7951 Std aux_sym_3395 aux_decl_845 aux_sym_270)
theorem aux_lem_17704 : matrixSubmoduleCardDef := by
  intro ι _ _ R₀ hB₀ β
  have h_step_39726 : Module.finrank ℚ (Matrix ι ι ℚ) ≤ aux_sym_3620.E 1 R₀ := (aux_sym_3620.aux_sym_302 (k := 0) hB₀ (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54 | apply aux_sym_3620.Le.aux_sym_53)))
  have h_step_6302 : Module.finrank ℚ (Matrix (ι × Fin 2) (ι × Fin 2) ℚ) + 1 ≤ aux_sym_3620.E 1 R₀ := (aux_sym_3620.aux_sym_302 (k := 0) hB₀ (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54 | apply aux_sym_3620.Le.aux_sym_53)))
  have h_step_31205 : Fintype.card (ι × Fin 2) ≤ aux_sym_3620.E 1 R₀ := (aux_sym_3620.aux_sym_302 (k := 0) hB₀ (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54 | apply aux_sym_3620.Le.aux_sym_53)))
  set n := Fintype.card ι with hn
  set m := Module.finrank ℚ (Matrix (ι × Fin 2) (ι × Fin 2) ℚ) + 1 with hm
  set K := Fintype.card (ι × Fin 2) with hK
  refine ⟨Module.finrank ℚ (Matrix ι ι ℚ) * m, 3 * (K.factorial * (1 + m * (n * n + 1)) ^ K) + K, (aux_sym_3620.aux_sym_302 (k := 1) hB₀ (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54 | apply aux_sym_3620.Le.aux_sym_53))),
    (aux_sym_3620.aux_sym_302 (k := 1) hB₀ (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54 | apply aux_sym_3620.Le.aux_sym_53))), fun E J X P S hX hs => ?_⟩
  clear β h_step_39726 h_step_6302 h_step_31205 hB₀
  obtain ⟨f, h1, h2⟩ := finrank_submodule_le_lem_6 {x | x ∈ aux_decl_845 J ∧ ∃ z : Matrix ι ι ℤ, x = aux_sym_3395 z ∧ ∀ i j, (|z i j| : ℝ) ≤ X}
    ⟨show aux_sym_3395 0 ∈ aux_decl_845 J from iff_of_matrix_lem_48.2 (by simp), 0, rfl, by simpa using fun _ _ => hX⟩
  choose h3 φ h4 h5 using h1
  obtain rfl : f = fun i => aux_sym_3395 (φ i) := funext h4
  let t := fun i => matrixDef_358 (φ i) (E * (φ i)ᵀ * E)
  have hF : (0 : ℤ) ≤ ⌊X⌋ := Int.floor_nonneg.2 hX
  have aux_sym_10106 : ∀ i p q, |t i p q| ≤ (n * n + 1) * ⌊X⌋ := fun i ⟨a, p⟩ ⟨b, q⟩ => by
    have h7 : ∀ a b, |φ i a b| ≤ ⌊X⌋ := fun a b => Int.le_floor.2 (by exact_mod_cast h5 i a b)
    have h_step_21241 : ∀ (A B : Matrix ι ι ℤ) (x y : ℤ), (∀ a b, |A a b| ≤ x) → (∀ a b, |B a b| ≤ y) → ∀ a b,
        |(A * B) a b| ≤ n * (x * y) := fun A B x y hA hB a b => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (x * y) fun c _ => ?_).trans_eq (by simp [hn]))
      rw [abs_mul]
      exact mul_le_mul (hA _ _) (hB _ _) (abs_nonneg _) ((abs_nonneg _).trans (hA a c))
    have h_step_256 := h_step_21241 _ _ _ _ (h_step_21241 _ (φ i)ᵀ _ _ S.2 fun a b => h7 b a) S.2 a b
    have h_step_42554 : (0 : ℤ) ≤ n * n * ⌊X⌋ := by positivity
    fin_cases p <;> fin_cases q
    · exact abs_zero.trans_le (by positivity)
    · exact (h7 a b).trans (by linarith)
    · exact h_step_256.trans (by linarith)
    · exact abs_zero.trans_le (by positivity)
  have h7 : ∀ i (e : Fin m), _ := fun i e => matrix_det_ne_zero_lem_27 (t := ((e : ℕ) + 1 : ℤ) • t i) (aux_lem_15216 P)
    (by rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_neg, (eq_of_matrix_lem_209 P S (h3 i)).1])
    (iff_of_matrix_lem_48.2 (by rw [map_zsmul, smul_mul_assoc, mul_smul_comm, iff_of_matrix_lem_48.1 (eq_of_matrix_lem_209 P S (h3 i)).2]))
  have h_step_21241 : ∀ i (e : Fin m), _ := fun i e => matrix_det_le_lem_32 (t := ((e : ℕ) + 1 : ℤ) • t i) (Y := 1 + m * ((n * n + 1) * ⌊X⌋))
    (le_add_of_nonneg_right (by positivity)) fun p q => by
      rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      refine (abs_sub _ _).trans (add_le_add (by rw [Matrix.one_apply]; split_ifs <;> simp) ?_)
      rw [abs_mul]
      exact mul_le_mul (by have := e.2; rw [abs_of_nonneg (by positivity)]; omega) (aux_sym_10106 i p q) (abs_nonneg _) (by positivity)
  have h_step_256 : ∀ z : ℤ, |z| ≤ 3 * (K.factorial * (1 + m * ((n * n + 1) * ⌊X⌋)) ^ K) →
      |(z : ℝ)| ≤ (X + 2) ^ (3 * (K.factorial * (1 + m * (n * n + 1)) ^ K) + K) := fun z hz => by
    have hz : |(z : ℝ)| ≤ 3 * (K.factorial * (1 + m * ((n * n + 1) * ⌊X⌋)) ^ K) := by exact_mod_cast hz
    have a1 : (1 + m * ((n * n + 1) * ⌊X⌋) : ℝ) ≤ (1 + m * (n * n + 1)) * (X + 2) := by
      have : (m * (n * n + 1) : ℝ) * ⌊X⌋ ≤ m * (n * n + 1) * (X + 2) :=
        mul_le_mul_of_nonneg_left ((Int.floor_le X).trans (by linarith)) (by positivity)
      linarith
    have a2 : ∀ a : ℕ, (a : ℝ) ≤ (X + 2) ^ a := fun a =>
      le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (by linarith) a)
    have a3 : (0 : ℝ) ≤ ⌊X⌋ := by exact_mod_cast hF
    rw [pow_add]
    refine hz.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (a2 _) (by positivity)))
    push_cast
    rw [mul_assoc, mul_assoc, ← mul_pow]
    gcongr
  refine ⟨fun l => (1 + ((l.modNat : ℕ) + 1 : ℤ) • t l.divNat) * (1 - ((l.modNat : ℕ) + 1 : ℤ) • t l.divNat).adjugate,
    fun l => (1 - ((l.modNat : ℕ) + 1 : ℤ) • t l.divNat).det.natAbs, fun l => ⟨⟨Int.natAbs_pos.2 (h7 _ _).1,
      by rw [Int.natCast_natAbs, sq_abs]; exact (h7 _ _).2.1, (h7 _ _).2.2⟩,
      by rw [Nat.cast_natAbs, Int.cast_abs]; exact h_step_256 _ (h_step_21241 _ _).2.1,
      iff_of_matrix_lem_48.2 ((eq_of_matrix_lem_887 J _ 0 1).symm.trans ((congrArg (matrixDef_291 · 0 1) (iff_of_matrix_lem_48.1 (h7 _ _).2.2)).trans (eq_of_matrix_lem_465 J _ 0 1))),
      fun p q => h_step_256 _ ((h_step_21241 _ _).2.2 p q)⟩, hs.trans (h2.trans (Submodule.span_le.2 ?_))⟩
  rintro _ ⟨i, rfl⟩
  let z : Matrix (ι × Fin 2) (ι × Fin 2) ℤ →+* Matrix (ι × Fin 2) (ι × Fin 2) ℚ := (Int.castRingHom ℚ).mapMatrix
  have hd : ∀ e : Fin m, (((1 - ((e : ℕ) + 1 : ℤ) • t i).det : ℤ) : ℚ) ≠ 0 := fun e => Int.cast_ne_zero.2 (h7 i e).1
  obtain ⟨c, hc⟩ := sum_eq_of_finrank_lem_2 (z (t i))
    (fun e : Fin m => (((1 - ((e : ℕ) + 1 : ℤ) • t i).det : ℤ) : ℚ)⁻¹ • z (1 - ((e : ℕ) + 1 : ℤ) • t i).adjugate)
    (fun e => (((e : ℕ) + 1 : ℤ) : ℚ)⁻¹) (fun e e' h => Fin.ext (by simpa using h)) (fun e => by positivity) fun e => by
      have := congrArg z (mul_adjugate (1 - ((e : ℕ) + 1 : ℤ) • t i))
      rw [map_mul, map_sub, map_zsmul, map_zsmul, map_one] at this
      exact aux_eq_lem_15273 _ _ _ _ (by positivity) (hd e) this
  have : aux_sym_3395 (φ i) = ∑ e : Fin m, (c e * (((1 - ((e : ℕ) + 1 : ℤ) • t i).det : ℤ) : ℚ)⁻¹ / 2) •
      aux_sym_3395 (aux_sym_4933 ((1 + ((e : ℕ) + 1 : ℤ) • t i) * (1 - ((e : ℕ) + 1 : ℤ) • t i).adjugate)) := by
    ext a b
    refine (congrFun₂ hc (a, 0) (b, 1)).trans ?_
    rw [Matrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [(h_step_21241 i e).1]
    simp only [z, aux_sym_3395, aux_sym_4933, Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, of_apply, RingHom.mapMatrix_apply, smul_eq_mul, eq_intCast,
      Matrix.one_apply_ne (show ((a, 0) : ι × Fin 2) ≠ (b, 1) by simp)]
    push_cast
    ring
  show aux_sym_3395 (φ i) ∈ _
  rw [this]
  exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨finProdFinEquiv (i, e), by
    have := finProdFinEquiv.symm_apply_apply (i, e)
    simp only [show (finProdFinEquiv (i, e)).divNat = i from congrArg Prod.fst this,
      show (finProdFinEquiv (i, e)).modNat = e from congrArg Prod.snd this]⟩)
end aux_sym_2832.aux_sym_2594
end
section
namespace aux_sym_2832.aux_sym_2594
open Matrix Complex NumberField aux_sym_2832.aux_sym_7288
open aux_sym_2859 (aux_sym_165 aux_sym_1914 aux_sym_529 aux_sym_53 aux_sym_1065 aux_sym_4578 aux_sym_27)
theorem aux_lem_27819 (f1 : aux_sym_2859.aux_sym_5369) : auxDef_4532 := by
  intro ι _ _ R₀ hB₀ β
  refine ⟨3 * (Fintype.card ι * Fintype.card ι + Fintype.card ι + 1), (aux_sym_3620.aux_sym_302 (k := 0) hB₀ (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54 | apply aux_sym_3620.Le.aux_sym_53))), fun E J θ k _ w N T h hσ => ?_⟩
  clear β hB₀
  classical
  haveI : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  let G : (ι → ℤ) → (ι → ℤ) → ℂ := fun y b => aux_sym_2859.aux_sym_2758 (aux_sym_165 E (aux_sym_53 N y) (aux_sym_53 N b) / 2) * aux_sym_1065 E (aux_sym_53 N (b + y)) θ w
  let F : (ι → ι → ZMod (2 * N ^ 2)) × (ι → ZMod (2 * N ^ 2)) → (ι → Fin N) → ℂ := fun p a =>
    G ((of fun i j => ((p.1 i j).cast : ℤ)) *ᵥ fun i => ((a i : ℕ) : ℤ)) fun i => (p.2 i).cast
  obtain ⟨k', h1, h2, h3, h4⟩ := f1 k _ (fun p : (ι → Fin N) × (ι → Fin N) => aux_decl_224 E θ N w p.1 / aux_decl_224 E θ N w p.2)
    (insert 0 (Finset.univ.image fun p q => F p q.1 / F p q.2)) fun σ hk => by
      obtain ⟨u, b, H, -⟩ := hσ σ hk
      obtain ⟨s, hs⟩ := H N
      rw [Int.cast_natCast, div_self (Nat.cast_ne_zero.2 h.ne'), one_smul, one_smul] at hs
      have e : ∀ a, σ (aux_decl_224 E θ N w a) = s / aux_sym_2859.aux_sym_2758 (aux_sym_165 E (aux_sym_529 b) w / 2) * F (fun i j => u i j, aux_sym_27 N (N • b)) a := fun a => by
        have e1 := congrFun (eq_of_complex_lem_1000 (E := E) (aux_sym_53 N (N • b)) (aux_sym_53 N (u *ᵥ fun i => ((a i : ℕ) : ℤ))) θ) w
        have r1 : aux_sym_27 N (u *ᵥ fun i => ((a i : ℕ) : ℤ)) =
            aux_sym_27 N ((of fun i j => ((u i j : ZMod (2 * N ^ 2)).cast : ℤ)) *ᵥ fun i => ((a i : ℕ) : ℤ)) := funext fun i => by
          simp only [aux_sym_27, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, of_apply, ZMod.intCast_zmod_cast]
        have r2 : aux_sym_27 N (N • b) = aux_sym_27 N fun i => (aux_sym_27 N (N • b) i).cast := funext fun i => (ZMod.intCast_zmod_cast _).symm
        rw [← aux_eq_lem_16499, aux_eq_lem_10951 h r1 r2, aux_lem_20501 T h (a := N • b + u *ᵥ fun i => ((a i : ℕ) : ℤ)) (a' := (fun i => (aux_sym_27 N (N • b) i).cast) +
          (of fun i j => ((u i j : ZMod (2 * N ^ 2)).cast : ℤ)) *ᵥ fun i => ((a i : ℕ) : ℤ)) (funext fun i =>
            (Int.cast_add _ _).trans ((congrArg₂ (· + ·) (congrFun r2 i) (congrFun r1 i)).trans (Int.cast_add _ _).symm)),
          aux_eq_lem_6825 h] at e1
        rw [aux_decl_224, hs, div_mul_eq_mul_div, mul_div_assoc]
        exact congrArg _ (eq_div_of_mul_eq (aux_ne_zero_lem_412 _) ((mul_comm _ _).trans e1))
      simp only [map_div₀, e]
      by_cases h0 : s / aux_sym_2859.aux_sym_2758 (aux_sym_165 E (aux_sym_529 b) w / 2) = 0
      · exact Finset.mem_insert.2 (.inl (funext fun q => by simp [h0]))
      · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, Finset.mem_univ _, funext fun q => (mul_div_mul_left _ _ h0).symm⟩)
  refine ⟨k', h1, h2, h3.trans (Nat.mul_le_mul_left _ ((Finset.card_insert_le _ _).trans
    ((Nat.succ_le_succ Finset.card_image_le).trans ?_))), fun i j => h4 (i, j)⟩
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card, ← pow_mul, ← pow_add]
  rw [pow_mul, pow_succ ((N + 2) ^ 3)]
  have h5 : 2 * N ^ 2 ≤ (N + 2) ^ 3 := by nlinarith [Nat.zero_le (N ^ 3)]
  have aux_sym_10106 := Nat.pow_le_pow_left h5 (Fintype.card ι * Fintype.card ι + Fintype.card ι)
  have h7 : 0 < ((N + 2) ^ 3) ^ (Fintype.card ι * Fintype.card ι + Fintype.card ι) := by positivity
  have h_step_21241 : 2 ≤ (N + 2) ^ 3 := by nlinarith [Nat.zero_le (N ^ 3), Nat.zero_le (N ^ 2)]
  exact (Nat.add_le_add aux_sym_10106 h7).trans ((mul_two _).ge.trans (Nat.mul_le_mul_left _ h_step_21241))
end aux_sym_2832.aux_sym_2594
end
section
namespace aux_sym_2832.aux_sym_2594
open Matrix Complex NumberField aux_sym_2832.aux_sym_7288
open aux_sym_2859 (aux_sym_165 aux_sym_1914 aux_sym_529 aux_sym_53 aux_sym_1065 aux_sym_4578 aux_sym_7951 Std auxDef_13887 aux_sym_8482 IsRat aux_sym_3395 aux_sym_4062 aux_decl_845 aux_sym_270 aux_sym_27)
theorem aux_sym_5032 (h0 : auxDef_6) (h1 : AuxNs474) (n1 : matrixSubmoduleCardDef_3) (aux_sym_6544 : AuxNs197) (nz : matrixDef_173) (aux_sym_2364 : aux_sym_2948) (aux_sym_1492 : numberFieldMatrixFinrankDef_8) (aux_sym_4257 : aux_sym_10036) : numberFieldMatrixFinrankDef_15 := by
  intro ι _ _ M r aux_sym_3185 M0 R₀ hB₀ β β' h_step_31829
  obtain ⟨c₁, h_step_39726, n1⟩ := n1 ι M aux_sym_3185 M0 R₀ hB₀ β β'
  obtain ⟨A, h_step_6302, hA⟩ : ∃ A : ℕ, A ≤ aux_sym_3620.E 1 R₀ ∧ c₁ ≤ A := ⟨_, le_rfl, h_step_39726⟩
  obtain ⟨c₂, h_step_31205, aux_sym_1492⟩ := aux_sym_1492 ι R₀ hB₀ β
  obtain ⟨c₃, h_step_55954, rel⟩ := MeasurableMeasureNs65.aux_lem_20735 r R₀ hB₀ h_step_31829
  obtain ⟨η, hη⟩ : ∃ η : ℕ → ℕ, η = fun x => 1 + 2 * (A * (x + 1)) + x := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℕ, R = fun x => (c₂ * x * (η x + 4) + 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨N', hN⟩ : ∃ N' : ℕ → ℕ, N' = fun x => M * (2 * (4 * R x + 3)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → ℕ, Q = fun x => (60 * R x * (Fintype.card ι ^ 3 * x) + 1) * N' x := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℕ, Y = fun x => R x * N' x * Q x ^ Fintype.card ι + η x := ⟨_, rfl⟩
  obtain ⟨c, h_step_25527, hc⟩ := aux_sym_2723.aux_lem_29 (k := 1) hB₀ (f := fun x => (Y x + 1) ^ c₃ + Y x) (by subst hY hQ hN hR hη; beta_reduce; repeat' first | (with_reducible first | exact aux_sym_2832.aux_sym_2723.aux_decl_6 | apply aux_sym_2832.aux_sym_2723.const | apply aux_sym_2832.aux_sym_2723.add | apply aux_sym_2832.aux_sym_2723.mul | apply aux_sym_2832.aux_sym_2723.pow) | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54 | apply aux_sym_3620.Le.aux_sym_53))
  refine ⟨c, h_step_25527, fun E J θ g k _ X v T aux_sym_9422 aux_sym_8265 hE dX aux_sym_5952 aux_sym_2105 hX aux_sym_6589 lo G => AuxNs297.mono ?_ (hc X ((Nat.cast_nonneg _).trans dX))⟩
  clear β β' h_step_31829 h_step_39726 h_step_6302 h_step_31205 h_step_55954 h_step_25527 hB₀
  have aux_sym_3582 := Nat.le_ceil X
  replace hη := congrFun hη ⌈X⌉₊
  replace hR := congrFun hR ⌈X⌉₊
  replace hN := congrFun hN ⌈X⌉₊
  replace hQ := congrFun hQ ⌈X⌉₊
  replace hY := congrFun hY ⌈X⌉₊
  beta_reduce at *
  clear hc
  generalize η ⌈X⌉₊ = η at *
  generalize R ⌈X⌉₊ = R at *
  generalize N' ⌈X⌉₊ = N' at *
  generalize Q ⌈X⌉₊ = Q at *
  generalize Y ⌈X⌉₊ = Y at *
  generalize ⌈X⌉₊ = x at *
  have aux_sym_7579 : 0 < R := hR ▸ by positivity
  have aux_sym_3759 : 0 < N' := hN ▸ by positivity
  have aux_sym_9284 : 0 < Q := hQ ▸ by positivity
  have p0 : ∀ {P}, aux_sym_9507 (aux_decl_224 E θ M P) → 0 ≤ complexDef_631 (aux_decl_224 E θ M P) := fun ⟨t, h⟩ =>
    ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  obtain ⟨𝒜, a1, a2, a3⟩ := n1 E J θ g T aux_sym_9422 aux_sym_8265 aux_sym_2105
  have hC : c₁ * (complexDef_631 (aux_decl_224 E θ M 0) + 1) ≤ A * (x + 1) :=
    mul_le_mul hA (by linarith) (by linarith [p0 aux_sym_2105]) (Nat.cast_nonneg _)
  have C0 : (0 : ℝ) ≤ A * (x + 1) := by positivity
  have x0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  replace hη : (η : ℝ) = 1 + 2 * (A * (x + 1)) + x := by exact_mod_cast hη
  obtain ⟨B, aux_sym_4960, hB⟩ := aux_sym_6544 𝒜 (fun P => complexDef_631 (aux_decl_224 E θ M P)) _ (fun P => p0 ((a1 _).1 P.2)) fun P P' =>
    ((a3 _ P.2).2 _ P'.2).trans hC
  have aux_sym_5846 : ∀ (l : ι → ℤ) y, B ⟨aux_sym_529 l, a2 l⟩ y = 0 := fun l y => by
    suffices B ⟨aux_sym_529 l, a2 l⟩ ⟨aux_sym_529 l, a2 l⟩ = 0 by simpa [this] using aux_sym_3169 aux_sym_4960 (fun x => (hB x).1) ⟨aux_sym_529 l, a2 l⟩ y
    refine ((hB _).1.eq_or_lt.resolve_right fun h => ?_).symm
    obtain ⟨t, ht⟩ := exists_nat_gt (η / B ⟨aux_sym_529 l, a2 l⟩ ⟨aux_sym_529 l, a2 l⟩)
    have e : (⟨aux_sym_529 (t • l), a2 _⟩ : 𝒜) = t • ⟨aux_sym_529 l, a2 l⟩ := Subtype.ext (funext fun i => by simp [aux_sym_529])
    have aux_sym_8407 := (abs_le.1 (hB ⟨aux_sym_529 (t • l), a2 _⟩).2).2
    have aux_sym_6691 := ((h1.1 _ _ (aux_decl_224 E θ M (aux_sym_529 (t • l))) _ 0 (aux_lem_17471 fun a => by
      obtain ⟨z, c, aux_sym_7014, e⟩ := complex_eq_lem_469 T M0 (M • t • l + fun i => ((a i : ℕ) : ℤ))
      refine ⟨aux_sym_2859.aux_sym_2758 (aux_sym_165 E (aux_sym_53 M fun i => (a i : ℕ)) (aux_sym_53 1 (t • l)) / 2) * z, 2 * (M * 1), c, by positivity, by
        rw [mul_pow, aux_sym_2859.D.aux_eq_lem_15002 E M0 one_pos, mul_one, aux_sym_7014, one_mul], ?_⟩
      rw [mul_assoc, ← e 0, aux_eq_lem_16499, aux_eq_lem_6825 M0, aux_lem_32901]
      simp [aux_decl_224, aux_sym_1065, aux_sym_165, aux_eq_lem_14222])).2 aux_sym_2105 (complex_ne_zero_lem_8 ((a1 _).1 (a2 _))).1).2
    rw [div_lt_iff₀ h] at ht
    nth_rw 1 2 [e] at aux_sym_8407
    simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_zero, add_zero] at aux_sym_8407 aux_sym_6691
    nlinarith [mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ t * t by exact_mod_cast Nat.le_mul_self t) h.le]
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin r → ℤ) →ₗ[ℤ] 𝒜, ∀ n, (φ n : ι → ℝ) = v *ᵥ aux_sym_529 n :=
    ⟨Fintype.linearCombination ℤ fun j => ⟨vᵀ j, (a1 _).2 (aux_sym_6589 j).1⟩, fun n => funext fun i => by
      simp [Fintype.linearCombination_apply, mulVec, dotProduct, aux_sym_529, mul_comm]⟩
  have tor : ∀ n (e : ℕ) a, 0 < e → e • (v *ᵥ aux_sym_529 n) = aux_sym_529 a → √(B (φ n) (φ n)) = 0 := fun n e a e0 h => by
    have := aux_sym_5846 a (φ n)
    rw [show (⟨aux_sym_529 a, a2 a⟩ : 𝒜) = e • φ n from Subtype.ext (h.symm.trans (by rw [← hφ]; rfl)), map_nsmul, LinearMap.smul_apply,
      smul_eq_zero] at this
    rw [this.resolve_left e0.ne', Real.sqrt_zero]
  have aux_sym_10411 : ∀ n, √(B (φ n) (φ n)) * Y < 1 → ∃ (e : ℕ) (a : ι → ℤ), 0 < e ∧ e ≤ Y ∧ e • (v *ᵥ aux_sym_529 n) = aux_sym_529 a := by
    intro n hn
    obtain ⟨q, l, q0, h_step_49388, hq⟩ := aux_sym_2223 (v *ᵥ aux_sym_529 n) aux_sym_9284
    refine ⟨q, -l, q0, h_step_49388.trans (hY ▸ (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_right _ _)), ?_⟩
    obtain ⟨c1, c2, aux_sym_10146⟩ := aux_sym_4257 ι E J θ T
    obtain ⟨W, hW⟩ := aux_sym_10146 ((N' : ℝ) • ((q : ℝ) • v *ᵥ aux_sym_529 n + aux_sym_529 l))
    by_contra ne
    obtain ⟨y, hy⟩ := c2 (nz ι E J θ g T aux_sym_9422) W (4 * R + 3) hW.1.1 (by
      rintro rfl
      refine ne ?_
      rw [← Nat.cast_smul_eq_nsmul ℝ, eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 hW.1.2.2).resolve_left (by positivity))]
      exact funext fun i => (Int.cast_neg _).symm)
    have aux_sym_6486 := aux_sym_1492 E J θ k η N' R ((N' : ℝ) • ((q : ℝ) • v *ᵥ aux_sym_529 n + aux_sym_529 l)) (fun i => M • y i) T aux_sym_3759 (by linarith) ?_
      (fun σ hσ N aux_sym_3759 => ?_) (fun N aux_sym_3759 aux_sym_2809 t ht => ?_) (fun P z => ?_) ?_
    · obtain ⟨ξ, h_step_55555, h⟩ := aux_sym_2364 ι E J _ _ (nsmulAddMonoidHom N').range N' _ W aux_sym_3759 (fun a => ⟨a, rfl⟩)
        (fun i => (aux_sym_2859.aux_lem_1878 ι E J).2.1 _ _ T.aux_sym_5811) hW fun m => (aux_sym_6486 m).imp fun ξ h => ⟨h.1, by
          rintro j hj _ ⟨a, rfl⟩
          exact h.2 j (hj.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast aux_sym_7579))) a⟩
      exact h_step_55555 (hy ξ (by simpa only [hN, aux_eq_lem_14646 M0] using h))
    · have b := aux_le_lem_837 hE (fun i j => (aux_sym_5952 i j).trans aux_sym_3582) (b := 1 / (60 * R * (Fintype.card ι ^ 3 * x) + 1))
        (w := (N' : ℝ) • ((q : ℝ) • v *ᵥ aux_sym_529 n + aux_sym_529 l)) fun i => by
          rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, le_div_iff₀ (by positivity)]
          refine le_of_eq_of_le ?_ (hq i)
          rw [hQ]
          push_cast
          ring
      refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
      rw [← mul_assoc, div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
      nlinarith [show (0 : ℝ) ≤ 60 * R * (Fintype.card ι ^ 3 * x) by positivity]
    · obtain ⟨u, c, h⟩ := G σ hσ N aux_sym_3759 n
      refine ⟨u, (q : ℤ) • c + (u *ᵥ l - l), ?_⟩
      simpa [show aux_sym_529 (0 : ι → ℤ) = 0 from funext fun _ => Int.cast_zero, -nsmul_eq_mul, -zsmul_eq_mul, -smul_add] using
        c1 N σ u _ _ aux_sym_3759 (c1 N σ u _ c aux_sym_3759 h q l) N' 0
    · have e : (t : ℝ) • (N' : ℝ) • ((q : ℝ) • v *ᵥ aux_sym_529 n + aux_sym_529 l) = (t • N' • (q • φ n + ⟨aux_sym_529 l, a2 l⟩) : 𝒜) := by
        simp [← hφ, Rat.cast_smul_eq_qsmul, Nat.cast_smul_eq_nsmul, -nsmul_eq_mul]
      rw [e]
      refine ((a3 _ (Subtype.prop _)).1 N aux_sym_3759 ((hN ▸ dvd_mul_right _ _).trans aux_sym_2809)).imp_right fun h => h.trans ?_
      have aux_sym_8407 := (abs_le.1 (hB (t • N' • (q • φ n + ⟨aux_sym_529 l, a2 l⟩))).2).1
      generalize complexDef_631 (aux_decl_224 E θ M (Subtype.val _)) = z at aux_sym_8407 ⊢
      simp only [map_smul, map_nsmul, map_add, LinearMap.smul_apply, LinearMap.add_apply, aux_sym_5846, aux_sym_4960 _ ⟨aux_sym_529 l, _⟩,
        nsmul_eq_mul, Rat.smul_def, add_zero, mul_zero] at aux_sym_8407
      have aux_sym_6691 : |(t : ℝ)| * N' * q ≤ Y := by
        exact_mod_cast (show |t| * N' * q ≤ R * N' * (Q ^ Fintype.card ι : ℕ) by gcongr).trans (by exact_mod_cast hY ▸ Nat.le_add_right _ _)
      have aux_sym_5404 := pow_le_one₀ (n := 2) (by positivity) ((mul_le_mul_of_nonneg_left aux_sym_6691 (Real.sqrt_nonneg _)).trans hn.le)
      rw [mul_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (hB _).1] at aux_sym_5404
      nlinarith
    · obtain ⟨a, ha⟩ := lo P z
      refine ⟨(2 * (4 * R + 3)) • fun i => ((a i : ℕ) : ℤ), ha.trans ?_⟩
      rw [hN, mul_comm M, aux_eq_lem_14646 (by positivity)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (norm_nonneg _)
    · have := log_lt_lem_14 (a := c₂ * x) (η := η)
      rw [← hR, Nat.cast_mul] at this
      refine lt_of_le_of_lt ?_ this
      have := Real.log_nonneg (show (1 : ℝ) ≤ R + 1 by simp)
      gcongr
      exact_mod_cast dX.trans aux_sym_3582
  clear n1 aux_sym_1492 a3 hR hN hQ lo G p0 aux_sym_5846
  have aux_sym_7699 : (η : ℝ) ≤ Y := by exact_mod_cast hY ▸ Nat.le_add_left _ _
  rintro n ⟨e, a, e0, he⟩
  refine (rel (fun n => √(B (φ n) (φ n))) Y (by linarith) (fun a b => ?_) (fun t a => ?_) (fun j => ?_)
    (fun n h => (aux_sym_10411 n h).elim fun e ⟨a, h⟩ => tor n e a h.1 h.2.2) n (tor n e a e0 he)).imp fun q h =>
      ⟨h.1, Submodule.span_mono (fun b hb => ?_) h.2⟩
  · rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt (hB _).1, Real.sq_sqrt (hB _).1, mul_assoc,
      ← Real.sqrt_mul (hB _).1]
    simp only [map_add, LinearMap.add_apply, aux_sym_4960 (φ b) (φ a)]
    linarith [Real.le_sqrt_of_sq_le (aux_sym_3169 aux_sym_4960 (fun x => (hB x).1) (φ a) (φ b))]
  · simp only [map_zsmul, LinearMap.smul_apply]
    rw [zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self_eq_abs]
  · have aux_sym_8407 := (abs_le.1 (hB (φ (Pi.single j 1))).2).2
    rw [hφ, show v *ᵥ aux_sym_529 (Pi.single j 1) = vᵀ j from funext fun i => by
      simp [mulVec, dotProduct, aux_sym_529, Pi.single_apply]] at aux_sym_8407
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [(aux_sym_6589 j).2]
  · obtain ⟨e, a, e0, h⟩ := aux_sym_10411 b (by rw [hb.1, zero_mul]; exact one_pos)
    exact ⟨fun j => (hb.2 j).trans (by push_cast; linarith), e, a, e0,
      by exact_mod_cast h.1.trans (Nat.le_add_left _ _), h.2⟩
end aux_sym_2832.aux_sym_2594
end
