import Proofs.MvPolynomial.MvpolyPolyMatrix230
import Proofs.MvPolynomial.MvpolyPolyComplexLe8
import Proofs.Polynomial.PolyMatrixSubmodule17
import Proofs.Matrix.MatrixSubmoduleLinearMapLe12

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_2639.aux_sym_4937
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_5562

theorem aux_decl_33 {n : ℕ} {V : aux_sym_5898 n} (p : aux_sym_3583 n ℤ → Prop) (h : V ≤ Submodule.span ℚ (aux_sym_7755 '' {a | p a})) : ∃ (m : ℕ) (g : Fin m → aux_sym_3583 n ℤ),
    m ≤ n ∧ (∀ l, p (g l)) ∧ LinearIndependent ℚ (fun l => aux_sym_7755 (g l)) ∧ V ≤ Submodule.span ℚ (Set.range fun l => aux_sym_7755 (g l)) := by
  obtain ⟨f, f1, f2, aux_sym_2616⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (aux_sym_7755 '' {a | p a})
  choose g g1 g2 using f1
  obtain rfl : (fun l => aux_sym_7755 (g l)) = f := funext g2
  exact ⟨_, g, (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℚ), g1, aux_sym_2616, h.trans f2.ge⟩

open Polynomial in
theorem aux_sym_8198 : auxDef_1770 := fun D => by
  obtain ⟨t₀, h0⟩ := aux_sym_8566.aux_sym_4985 D
  obtain ⟨c₁, pj⟩ := aux_sym_3763 t₀
  obtain ⟨A, -, hA⟩ := aux_sym_298.aux_sym_3719.aux_sym_8406 (toBilin' (aux_sym_9261 D.L ℝ))
  obtain ⟨K, hK⟩ := exists_nat_ge A
  obtain ⟨c, H⟩ := aux_decl_11 ((C K * (C D.n * (X * X)) + 1) * (X + 2) ^ c₁ + C D.n * (X * X))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at H
  refine ⟨c, fun V y B κ P h sp aux_sym_2935 ⟨a, a1, a2⟩ => ?_⟩
  replace sp := mono sp (Nat.le_add_right B κ)
  replace aux_sym_2935 := aux_sym_2935.trans (Nat.le_add_left κ B)
  rw [← Nat.cast_add]
  generalize B + κ = Y at sp aux_sym_2935 ⊢
  obtain ⟨l, w, aux_sym_7933, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := pj V y Y h sp
  obtain ⟨m, g, aux_sym_6281, g1, -, g2⟩ := aux_decl_33 (fun a => aux_sym_7755 a ∈ V ∧ ∀ i, |a i| ≤ Y) (aux_sym_294 sp fun a u v => Submodule.subset_span ⟨a, ⟨u, v⟩, rfl⟩)
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z, Z = D.n * (Y * Y) := ⟨_, rfl⟩
  replace H := H Y
  rw [← aux_sym_5944] at H
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (g2 (sub_mem a1 (V.smul_mem ((K * Z + 1 : ℕ) : ℚ) aux_sym_3055)))
  obtain ⟨ν, n1, aux_sym_6544⟩ : ∃ ν : Fin m → ℕ, (∀ l, ν l ≤ Y) ∧
      MvPolynomial.eval (((K * Z + 1 : ℕ) : ℚ) • aux_sym_7755 w + ∑ l, (ν l : ℚ) • aux_sym_7755 (g l)) P ≠ 0 := by
    by_contra! z
    have := aux_eq_zero_lem_1655 _ _ aux_sym_2935 z r
    rw [hr, add_sub_cancel] at this
    exact a2 this
  obtain ⟨s, s1, s2⟩ : ∃ s : aux_sym_3583 D.n ℤ, ∑ l, (ν l : ℚ) • aux_sym_7755 (g l) = aux_sym_7755 s ∧ ∀ i, |s i| ≤ Z :=
    ⟨fun i => ∑ l, (ν l : ℤ) * g l i, funext fun i => by simp [aux_sym_7755, Finset.sum_apply], fun i =>
      (aux_sym_2926 (fun l => (Nat.abs_cast _).trans_le (Int.ofNat_le.2 (n1 l))) fun l => (g1 l).2 i).trans
        (Int.ofNat_le.2 (aux_sym_5944 ▸ Nat.mul_le_mul_right _ aux_sym_6281))⟩
  have aux_sym_7098 : aux_sym_7755 s ∈ V := s1 ▸ sum_mem fun l _ => V.smul_mem _ (g1 l).1
  rw [s1] at aux_sym_6544
  have e : ∀ (k : ℤ) (u : aux_sym_3583 D.n ℤ), aux_sym_7755 (k • u + s) = (k : ℚ) • aux_sym_7755 u + aux_sym_7755 s := fun k u => funext fun i => by simp [aux_sym_7755]
  have pr : ∀ x ∈ D.X, ‖x‖ ≤ -aux_decl_12 D (aux_sym_8218 (aux_sym_7755 (((K * Z + 1 : ℕ) * l : ℤ) • t₀ + s))) x := fun x hx => by
    have e' : aux_sym_8218 (aux_sym_7755 (((K * Z + 1 : ℕ) * l : ℤ) • t₀ + s)) = ((K * Z + 1) * l : ℝ) • aux_sym_8218 (aux_sym_7755 t₀) + aux_sym_8218 (aux_sym_7755 s) :=
      funext fun i => by simp [aux_sym_8218, aux_sym_7755]
    have aux_sym_8407 := hA (aux_sym_8218 (aux_sym_7755 s)) x
    have aux_sym_6691 : ‖aux_sym_8218 (aux_sym_7755 s)‖ ≤ Z := (pi_norm_le_iff_of_nonneg Z.cast_nonneg).2 fun i => by
      rw [Real.norm_eq_abs, aux_sym_8218, aux_sym_7755, Rat.cast_intCast]; exact_mod_cast s2 i
    have aux_sym_5404 := mul_le_mul_of_nonneg_right (mul_le_mul hK aux_sym_6691 (norm_nonneg _) K.cast_nonneg) (norm_nonneg x)
    have aux_sym_9087 := h0 x hx
    have aux_sym_7089 := mul_le_mul_of_nonneg_left (mul_le_mul (by exact_mod_cast aux_sym_7933 : (1 : ℝ) ≤ l) aux_sym_9087 (norm_nonneg x) (by positivity))
      (by positivity : (0 : ℝ) ≤ K * Z + 1)
    rw [toBilin'_apply', Real.norm_eq_abs] at aux_sym_8407
    rw [aux_decl_12] at aux_sym_7089
    rw [e', aux_decl_12, add_dotProduct, smul_dotProduct, smul_eq_mul]
    linarith [le_abs_self (aux_sym_8218 (aux_sym_7755 s) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x)]
  obtain ⟨x, x1, aux_sym_9368⟩ := aux_lem_31283 (t := ((K * Z + 1 : ℕ) : ℤ) • w + s) pr h
    (by rw [e]; exact add_mem (V.smul_mem _ aux_sym_3055) aux_sym_7098) fun x hx => by
      rw [e, e, add_sub_add_right_eq_sub, Int.cast_mul, mul_smul, ← smul_sub, smul_dotProduct, aux_sym_2416 x hx, smul_zero]
  · refine ⟨_, x, x1, aux_sym_9368, by rwa [e, Int.cast_natCast], fun i => (abs_add_le _ _).trans (le_trans (add_le_add ?_ (s2 i))
      (by exact_mod_cast H : (((K * Z + 1) * (Y + 2) ^ c₁ : ℕ) : ℤ) + Z ≤ _))⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul (K * Z + 1)]
    exact mul_le_mul_of_nonneg_left (aux_sym_9490 i) (Int.natCast_nonneg _)

end aux_sym_6671.aux_sym_2639.aux_sym_4937
