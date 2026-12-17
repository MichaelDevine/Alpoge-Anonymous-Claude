import Proofs.NumberField.NumberFieldPolyPowerSeries3
import Mathlib.NumberTheory.Ostrowski
import Mathlib.Topology.Algebra.Ring.Basic

section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs276
open Polynomial aux_sym_5167.One

namespace AuxNs2562

variable {L : Type} [Field L]

theorem power_series_coeff_eq_zero_of_poly_lem {P : (PowerSeries L)[X]} {n : ℕ} (hP : P.Monic)
    (hd : P.natDegree = n + 1)
    (h : ∀ k ≤ n, PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0) (k : ℕ) :
    PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0 := by
  rcases Nat.lt_trichotomy k (n + 1) with hk | rfl | hk
  · exact h k (by omega)
  · intro h0
    have h1 : P.coeff (n + 1) = 1 := by rw [← hd]; exact hP
    rw [h1, PowerSeries.coeff_zero_one] at h0
    exact absurd h0 one_ne_zero
  · intro _
    exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem aux_sym_10724 (n : ℕ) (g : (PowerSeries L)[X]) [CharZero L] :
    derivative g = C ((n : PowerSeries L) + 1) * polyDef_59 n g := by
  ext k
  rw [coeff_C_mul, polyDef_59, coeff_smul, Algebra.smul_def, ← mul_assoc]
  have : ((n : PowerSeries L) + 1) * algebraMap ℚ (PowerSeries L) ((n + 1 : ℚ)⁻¹) = 1 := by
    rw [← map_natCast (algebraMap ℚ (PowerSeries L)), ← map_one (algebraMap ℚ (PowerSeries L)),
        ← map_add, ← map_mul]
    congr 1
    have : (n + 1 : ℚ) ≠ 0 := by positivity
    field_simp
  rw [this, one_mul]

variable [CharZero L]

theorem poly_eq_lem_153 {g : (PowerSeries L)[X]} {n : ℕ} (hg : g.Monic)
    (hd : g.natDegree = n + 1) :
    (polyDef_59 n g).Monic ∧ (polyDef_59 n g).natDegree = n := by
  have hn : ((n : PowerSeries L) + 1) ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    rw [map_add, map_natCast, map_one, map_zero] at this
    exact Nat.cast_add_one_ne_zero n this
  have hc : ∀ k, g.coeff (k + 1) * ((k : PowerSeries L) + 1) =
      ((n : PowerSeries L) + 1) * (polyDef_59 n g).coeff k := by
    intro k; rw [← coeff_derivative, aux_sym_10724 n g, coeff_C_mul]
  have hle : (polyDef_59 n g).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have h0 : g.coeff (k + 1) = 0 := coeff_eq_zero_of_natDegree_lt
        (by rw [hd]; exact_mod_cast Nat.succ_lt_succ hk)
    have := hc k
    rw [h0, zero_mul] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hn
  have h1 : (polyDef_59 n g).coeff n = 1 := by
    have := hc n
    rw [← hd, hg.coeff_natDegree, one_mul] at this
    exact (mul_eq_left₀ hn).mp this.symm
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n hle h1,
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [h1]; exact one_ne_zero)⟩

theorem coeff_mem_of_power_series_lem {g : (PowerSeries L)[X]} {n k : ℕ} (hk : k ≤ n) :
    g.coeff k ∈ aux_decl_197 (n + 1) g := by
  simp only [aux_decl_197, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl ⟨k, by omega, rfl⟩)

theorem mem_of_power_series_lem_3 {g : (PowerSeries L)[X]} {n : ℕ} {s : PowerSeries L}
    (hs : s ∈ aux_decl_197 n (polyDef_59 n g)) : s ∈ aux_decl_197 (n + 1) g := by
  simp only [aux_decl_197, List.mem_append]
  exact Or.inl (Or.inr hs)

theorem mem_of_power_series_lem {g : (PowerSeries L)[X]} {n k : ℕ} (hk : k ≤ n)
    {s : PowerSeries L}
    (hs : s ∈ aux_decl_197 n (polyAevalDef_10 n k g)) : s ∈ aux_decl_197 (n + 1) g := by
  simp only [aux_decl_197, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨k, by omega, hs⟩

end AuxNs2562

open AuxNs2562 in
theorem aux_lem_13249 : AuxNs2562 := by
  intro hS hC hU L _ _ _ w n g x hg hd hsym hx
  classical
  obtain ⟨aux_sym_6094, hpd⟩ := poly_eq_lem_153 hg hd
  obtain ⟨b, hpb, -, -⟩ := hS L n (polyDef_59 n g) aux_sym_6094 hpd
    (fun s hs => hsym s (mem_of_power_series_lem_3 hs))
  have h_step_8070 : ∀ k, polyAevalDef_10 n k g = ∏ i, (X - C ((hasseDeriv k g).eval (b i))) := by
    intro k
    rw [polyAevalDef_10, hpb]
    exact hC _ n b _
  have h_step_23331 : ∀ k ≤ n, ∀ i, PowerSeries.coeff 0 ((hasseDeriv k g).eval (b i)) = 0 →
      (hasseDeriv k g).eval (b i) = 0 := by
    intro k hk i
    obtain ⟨e, he, he0, -⟩ := hS L n (polyAevalDef_10 n k g) (Matrix.charpoly_monic _)
      (by rw [polyAevalDef_10, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
      (fun s hs => hsym s (mem_of_power_series_lem hk hs))
    have aux_sym_5102 : (polyAevalDef_10 n k g).eval ((hasseDeriv k g).eval (b i)) = 0 := by
      rw [h_step_8070 k, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [he, eval_prod, Finset.prod_eq_zero_iff] at aux_sym_5102
    obtain ⟨j, -, hj⟩ := aux_sym_5102
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
    rw [hj]
    exact he0 j
  obtain ⟨a, haS, aux_sym_2099⟩ := Finset.exists_min_image (insert 0 (Finset.univ.image b))
    (fun a => w (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a)) ⟨0, Finset.mem_insert_self _ _⟩
  have ha : a = 0 ∨ ∃ j, b j = a := by simpa using haS
  have h_step_16576 : (taylor a g).Monic := by
    rw [Monic, leadingCoeff_taylor]
    exact hg
  have hzu : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 →
      (hasseDeriv k g).eval a = 0 := by
    intro k
    rw [← taylor_coeff]
    refine power_series_coeff_eq_zero_of_poly_lem h_step_16576 (by rw [natDegree_taylor, hd]) (fun k hk => ?_) k
    rcases ha with rfl | ⟨j, rfl⟩
    · rw [taylor_zero]
      exact hsym _ (coeff_mem_of_power_series_lem hk)
    · rw [taylor_coeff]
      exact h_step_23331 k hk j
  refine ⟨a, ?_, ?_, ?_, ?_, hzu, ?_⟩
  · rcases ha with rfl | ⟨j, rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ?_
      rw [hpb, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  · by_cases hxa : x - a = 0
    · exact Or.inl hxa
    · refine Or.inr (hU L (taylor a g) (x - a) h_step_16576
          (fun k => by rw [taylor_coeff]; exact hzu k) ?_ hxa)
      rw [taylor_eval, sub_add_cancel, hx]
  · rw [map_sub]
    simpa using aux_sym_2099 0 (Finset.mem_insert_self _ _)
  · intro c hc
    have aux_sym_2511 : derivative (g.map PowerSeries.constantCoeff) =
        C ((n : L) + 1) * ∏ i, (X - C (PowerSeries.constantCoeff (b i))) := by
      rw [derivative_map, aux_sym_10724 n g, hpb, Polynomial.map_mul, map_C, Polynomial.map_prod]
      simp
    rw [aux_sym_2511, eval_mul, eval_C, eval_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at hc
    rcases hc with hc | ⟨i, -, hi⟩
    · exact absurd hc (Nat.cast_add_one_ne_zero n)
    · rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
      rw [map_sub, hi, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact aux_sym_2099 (b i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  · intro ha0 k hk
    rcases ha with rfl | ⟨j, rfl⟩
    · exact absurd rfl ha0
    · rw [h_step_8070 k, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs276

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs276

namespace AuxNs3707

variable {L : Type} [Field L] [CharZero L] (w : AbsoluteValue L ℝ)

theorem aux_lt_lem_1197 (m : ℕ) : 0 < w (m.factorial : L) :=
  w.pos (Nat.cast_ne_zero.mpr m.factorial_ne_zero)

omit [CharZero L] in
theorem aux_le_lem_5853 (h : ∀ n : ℕ, w (n : L) ≤ 1) {m d : ℕ} (h_step_23904 : m ≤ d) :
    w (d.factorial : L) ≤ w (m.factorial : L) := by
  obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial h_step_23904
  rw [hk, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (w.nonneg _) (h k)

theorem aux_le_lem_5005 (h : ¬ ∀ n : ℕ, w (n : L) ≤ 1) {n : ℕ} (hn : 0 < n) : 1 ≤ w (n : L) := by
  rcases Nat.lt_or_ge 1 n with hn1 | hn1
  · have hq : ¬ ∀ k : ℕ, (w.comp (Rat.castHom L).injective) (k : ℚ) ≤ 1 := by
      simpa using h
    simpa using (Rat.AbsoluteValue.one_lt_of_not_bounded hq hn1).le
  · obtain rfl : n = 1 := by omega
    simp

theorem aux_le_lem_10668 (h : ¬ ∀ n : ℕ, w (n : L) ≤ 1) (m : ℕ) :
    1 ≤ w (m.factorial : L) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, map_mul]
    exact one_le_mul_of_one_le_of_one_le (aux_le_lem_5005 w h k.succ_pos) ih

end AuxNs3707

open AuxNs3707 in
theorem aux_lem_17598 : AuxNs3707 := by
  intro L _ _ w m d h_step_23904
  by_cases h : ∀ n : ℕ, w (n : L) ≤ 1
  · exact max_le_max le_rfl
      (inv_anti₀ (aux_lt_lem_1197 w d) (aux_le_lem_5853 w h h_step_23904))
  · rw [max_eq_left (inv_le_one_of_one_le₀ (aux_le_lem_10668 w h m)),
      max_eq_left (inv_le_one_of_one_le₀ (aux_le_lem_10668 w h d))]

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs276

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs276
namespace AuxNs6629
open Polynomial

variable {L : Type} [Field L]

theorem eq_of_poly_lem_183 (g : L[X]) (a t : L) :
    g.comp (C a + C t * X) = (taylor a g).comp (C t * X) := by
  rw [taylor_apply, comp_assoc]
  congr 1
  simp only [add_comp, X_comp, C_comp]
  ring

theorem coeff_eval_eq_of_poly_lem_6 (g : L[X]) (a t : L) (k : ℕ) :
    (g.comp (C a + C t * X)).coeff k = (hasseDeriv k g).eval a * t ^ k := by
  rw [eq_of_poly_lem_183, comp_C_mul_X_coeff, taylor_coeff]

theorem eval_eq_of_poly_lem_9 (g : L[X]) (a t b : L) :
    (derivative (g.comp (C a + C t * X))).eval b = t * (derivative g).eval (a + t * b) := by
  simp [derivative_comp, eval_comp]

theorem eval_eq_of_poly_lem_13 (g : L[X]) (x a : L) :
    (g.comp (C a + C (x - a) * X)).eval 1 = g.eval x := by
  simp [eval_comp]

end AuxNs6629

open Polynomial AuxNs6629 in
theorem aux_lem_15126 : AuxNs6629 := by
  intro L _ w g x a hx hax h_step_42453
  have ht : x - a ≠ 0 := sub_ne_zero.mpr hax.symm
  have hwt : 0 < w (x - a) := w.pos ht
  refine ⟨by rw [eval_eq_of_poly_lem_13, hx], ?_, ?_, ?_, coeff_eval_eq_of_poly_lem_6 g a (x - a)⟩
  · rw [eval_eq_of_poly_lem_9]
    congr 2
    ring
  · intro h
    have := h_step_42453 x h
    rw [sub_self, map_zero] at this
    exact absurd this (not_le.mpr hwt)
  · intro b hb
    rw [eval_eq_of_poly_lem_9] at hb
    have aux_sym_9539 : (derivative g).eval (a + (x - a) * b) = 0 := (mul_eq_zero.mp hb).resolve_left ht
    have h := h_step_42453 _ aux_sym_9539
    have hx' : x - (a + (x - a) * b) = (x - a) * (1 - b) := by ring
    rw [hx', map_mul, w.map_sub 1 b] at h
    exact (le_mul_iff_one_le_right hwt).mp (by simpa using h)

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs276

end

end
