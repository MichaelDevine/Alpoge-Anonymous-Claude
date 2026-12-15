import Proofs.WittSubspace.FieldWittSubspace646
import Proofs.AbelianHeights.PlaneOcticCoreArithmeticNs2126

noncomputable section

namespace Arithmetic2.PlaneOctic

open NumberField IsDedekindDomain Height Module Arithmetic2.LevelSeven Arithmetic2.LevelSeven.Field Arithmetic2.ArtinGaloisNs304 Arithmetic2.ArtinGaloisNs780

namespace CoreArithmeticNs1254

open Arithmetic2.CoreArithmeticNs2070

theorem artin_galois_ne_zero_lem_252 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : IsPolynomialRingsIffPred48 (x * y) = IsPolynomialRingsIffPred48 x + IsPolynomialRingsIffPred48 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [IsPolynomialRingsIffPred48, ← WithZero.coe_mul, WithZero.coe_ne_zero, ↓reduceDIte,
    WithZero.unzero_coe, toAdd_mul]
  change -((ofLex (Multiplicative.toAdd a)).2 + (ofLex (Multiplicative.toAdd b)).2) = _
  ring

theorem abs_ne_zero_lem_230 {x : Γ} (hx : x ≠ 0) (n : ℕ) : IsPolynomialRingsIffPred48 (x ^ n) = n * IsPolynomialRingsIffPred48 x := by
  induction n with
  | zero => simp [IsPolynomialRingsIffPred48]; rfl
  | succ n ih =>
    rw [pow_succ, artin_galois_ne_zero_lem_252 (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

theorem core_arithmetic_le_lem_2500 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h_step_hyp_15620 : matrixLinearDef_900 x = 0) (h_step_hyp_21018 : matrixLinearDef_900 y = 0)
    (h : x ≤ y) : IsPolynomialRingsIffPred48 y ≤ IsPolynomialRingsIffPred48 x := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at h_step_hyp_15620 h_step_hyp_21018
  simp only [IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | h
  · linarith
  · linarith [h.2]

theorem polynomial_rings_eq_lem_398 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin 4 → R) :
    f (abelianHeightsDef_30 u) = abelianHeightsDef_30 (f ∘ u) := by
  simp [abelianHeightsDef_30, sum_eq_lem_856, map_ofNat]

end CoreArithmeticNs1254

theorem CoreArithmeticNs1254 : IsAbelianHeightsEqPred8 := by
  intro h_step_hyp_48764 h_step_hyp_24344 L _ _ N a hN hC hg hM hP
  obtain ⟨hsum, coeff_ne_zero_of_val_lem, hoff⟩ := hP
  have ha : ∀ i, a i ≠ 0 := fun i h => coeff_ne_zero_of_val_lem i (by simp [h]; omega)
  have key := h_step_hyp_48764 L (fun i => a i ^ N) hC hg hsum coeff_ne_zero_of_val_lem hoff ?_ ?_
  · obtain ⟨j, hj⟩ := h_step_hyp_24344 _ _ key
    refine ⟨j, ?_⟩
    apply (algebraMap L (AlgebraicClosure L)).injective
    rw [map_zero, CoreArithmeticNs1254.polynomial_rings_eq_lem_398]
    exact hj
  · obtain ⟨i, j, h⟩ := hM
    exact ⟨i, j, by rw [← div_pow]; exact h.pow (by omega)⟩
  · intro v core_arithmetic_eq_lem_15176 _ i
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v (a i ^ N))
    have hle : v (a i ^ N) ≤ v (a m ^ N) := hm ▸ Finset.le_sup (f := fun i => v (a i ^ N))
      (Finset.mem_univ i)
    have abs_sum_le_lem_246 : ∀ k, v (a k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).mpr (ha k)
    have h1 := CoreArithmeticNs1254.core_arithmetic_le_lem_2500 (by rw [map_pow]; exact pow_ne_zero _ (abs_sum_le_lem_246 i))
      (by rw [map_pow]; exact pow_ne_zero _ (abs_sum_le_lem_246 m)) (core_arithmetic_eq_lem_15176.1 _) (core_arithmetic_eq_lem_15176.1 _) hle
    rw [map_pow, map_pow, CoreArithmeticNs1254.abs_ne_zero_lem_230 (abs_sum_le_lem_246 i), CoreArithmeticNs1254.abs_ne_zero_lem_230 (abs_sum_le_lem_246 m)] at h1
    have he : nat_deg_exists_lem v (fun i => a i ^ N) i =
        N * (CoreArithmeticNs2070.IsPolynomialRingsIffPred48 (v (a i)) - CoreArithmeticNs2070.IsPolynomialRingsIffPred48 (v (a m))) := by
      show CoreArithmeticNs2070.IsPolynomialRingsIffPred48 (v (a i ^ N)) - CoreArithmeticNs2070.IsPolynomialRingsIffPred48 (Finset.univ.sup fun k => v (a k ^ N)) = _
      rw [hm, map_pow, map_pow, CoreArithmeticNs1254.abs_ne_zero_lem_230 (abs_sum_le_lem_246 i), CoreArithmeticNs1254.abs_ne_zero_lem_230 (abs_sum_le_lem_246 m)]
      ring
    have hN' : (7 : ℤ) ≤ N := by exact_mod_cast hN
    have hd : 0 ≤ CoreArithmeticNs2070.IsPolynomialRingsIffPred48 (v (a i)) - CoreArithmeticNs2070.IsPolynomialRingsIffPred48 (v (a m)) := by nlinarith
    show nat_deg_exists_lem v (fun i => a i ^ N) i = 0 ∨ 7 ≤ nat_deg_exists_lem v (fun i => a i ^ N) i
    rw [he]
    rcases hd.eq_or_lt with h | h
    · left; rw [← h, mul_zero]
    · right; nlinarith

end Arithmetic2.PlaneOctic
