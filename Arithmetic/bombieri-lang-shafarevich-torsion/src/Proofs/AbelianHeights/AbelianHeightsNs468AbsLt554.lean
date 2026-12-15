import Mathlib
import Proofs.AbelianHeights.UAbelianHeights652
import Proofs.AbelianHeights.AbelianHeightsLogDerivNsLogDerivInjNeZero
import Proofs.MatrixLinear.AbelianHeightsNs468MatrixLinearEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468

open Polynomial WeierstrassCurve.Affine AbelianHeightsNs446.MatrixLinearNs1640.U

noncomputable section

example (l : ℂ) (P : (CoreArithmeticNs2748 l).toAffine.Point) : ((CoreArithmeticNs2748 l).toAffine⁄ℂ).Point := P

theorem abs_lt_lem_554 (l : ℂ) (T : (CoreArithmeticNs2748 l).toAffine.Point) : AbelianHeightsNs446.V.complexAnalyticDef_134 l ℂ T = T := by
  rcases T with _ | ⟨x, y, h⟩ <;> rfl

section ArtinGaloisNs2456

variable (l : ℂ) (L : PeriodPair)

theorem artin_galois_mem_lem_1346 (matrix_linear_le_lem_250 : ∀ a b : ℂ, abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) (a + b) =
      abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) a + abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) b) (a b : ℂ) :
    abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) (a - b) = abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) a - abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) b := by
  have := matrix_linear_le_lem_250 (a - b) b
  rw [sub_add_cancel] at this
  rw [this]; abel

theorem abelian_heights_eq_lem_126 (det_exists_lem_30 : ∀ z : ℂ, abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z = 0 ↔ z ∈ L.lattice) (z : ℂ)
    (hz : z ∉ L.lattice) :
    ∃ h : (CoreArithmeticNs2748 l).toAffine.Nonsingular (abelianHeightsDef_238 L (polynomial_rings_le_lem_2 l) z) (derivDef_122 L z),
      abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z = .some _ _ h := by
  have coeff_ne_zero_of_val_lem : abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z ≠ 0 := fun h0 => hz ((det_exists_lem_30 z).mp h0)
  unfold abelianHeightsDef_532 at coeff_ne_zero_of_val_lem ⊢
  split_ifs at coeff_ne_zero_of_val_lem ⊢ with hc
  · exact ⟨hc.2, rfl⟩
  · exact absurd rfl coeff_ne_zero_of_val_lem

theorem abelian_heights_eq_lem_698 (det_exists_lem_30 : ∀ z : ℂ, abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z = 0 ↔ z ∈ L.lattice) (z : ℂ)
    (hz : z ∉ L.lattice) : wittSubspaceDef_1026 (abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z) = abelianHeightsDef_238 L (polynomial_rings_le_lem_2 l) z ∧
      AbelianHeightsNs446.V.absDef_186 (abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z) = derivDef_122 L z := by
  obtain ⟨h, e⟩ := abelian_heights_eq_lem_126 l L det_exists_lem_30 z hz
  rw [e]; exact ⟨rfl, rfl⟩

theorem deriv_eq_zero_lem_44 (w : ℂ) (hw : w ∈ L.lattice) : PeriodPair.derivWeierstrassP L (w / 2) = 0 := by
  have h1 := PeriodPair.derivWeierstrassP_sub_coe L (w / 2) ⟨w, hw⟩
  have h2 := PeriodPair.derivWeierstrassP_neg L (w / 2)
  have e : w / 2 - w = -(w / 2) := by ring
  simp only at h1
  rw [e, h2] at h1
  linear_combination -h1 / 2

theorem abelian_heights_ne_zero_lem_84 (x : ℂ) (h : (CoreArithmeticNs2748 l).toAffine.Nonsingular x 0) :
    x * (x - 1) * (x - l) = 0 ∧ 3 * x ^ 2 - 2 * (1 + l) * x + l ≠ 0 := by
  rw [nonsingular_iff'] at h
  obtain ⟨he, hn⟩ := h
  rw [equation_iff] at he
  simp only [CoreArithmeticNs2748, polynomial_rings_le_lem_2] at he hn
  refine ⟨by linear_combination -he, ?_⟩
  rcases hn with hn | hn
  · intro h0; apply hn; linear_combination -h0
  · simp at hn

theorem abelian_heights_ne_zero_lem_288 (matrix_linear_le_lem_250 : ∀ a b : ℂ, abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) (a + b) =
      abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) a + abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) b)
    (det_exists_lem_30 : ∀ z : ℂ, abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z = 0 ↔ z ∈ L.lattice) : l ≠ 0 ∧ l ≠ 1 := by
  have det_eq_lem_278 : ∀ a b : ℚ, (a.den = 1 → False) ∨ (b.den = 1 → False) →
      ((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂) ∉ L.lattice := by
    intro a b hab hm
    rw [PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice] at hm
    rcases hab with h | h
    · exact h hm.1
    · exact h hm.2
  have hden : ((1 : ℚ) / 2).den = 1 → False := by norm_num
  have h_le_hyp_9414 : ((-1 : ℚ) / 2).den = 1 → False := by norm_num
  have h_ne_zero_hyp_1164 : ((0 : ℚ)).den = 1 := rfl
  set u1 : ℂ := ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((0 : ℚ) : ℂ) * L.ω₂
  set core_arithmetic_eq_lem_20322 : ℂ := ((0 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂
  set wittMvpolyPolyDef_84 : ℂ := ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂
  have n1 : u1 ∉ L.lattice := det_eq_lem_278 _ _ (Or.inl hden)
  have polynomial_rings_not_lem_24 : core_arithmetic_eq_lem_20322 ∉ L.lattice := det_eq_lem_278 _ _ (Or.inr hden)
  have convexMeasureDef_106 : wittMvpolyPolyDef_84 ∉ L.lattice := det_eq_lem_278 _ _ (Or.inl hden)
  have polynomial_rings_eq_lem_5398 : u1 - core_arithmetic_eq_lem_20322 ∉ L.lattice := by
    have := det_eq_lem_278 (1 / 2) (-1 / 2) (Or.inl hden); intro hm; apply this; convert hm using 1
    simp only [u1, core_arithmetic_eq_lem_20322]; push_cast; ring
  have h_step_hyp_6212 : u1 - wittMvpolyPolyDef_84 ∉ L.lattice := by
    have := det_eq_lem_278 0 (-1 / 2) (Or.inr h_le_hyp_9414); intro hm; apply this; convert hm using 1
    simp only [u1, wittMvpolyPolyDef_84]; push_cast; ring
  have h_step_hyp_27486 : core_arithmetic_eq_lem_20322 - wittMvpolyPolyDef_84 ∉ L.lattice := by
    have := det_eq_lem_278 (-1 / 2) 0 (Or.inl h_le_hyp_9414); intro hm; apply this; convert hm using 1
    simp only [core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84]; push_cast; ring
  have sumDef_200 : ∀ u : ℂ, u ∉ L.lattice → (∃ w ∈ L.lattice, u = w / 2) → derivDef_122 L u = 0 := by
    rintro u - ⟨w, hw, rfl⟩
    simp [derivDef_122, deriv_eq_zero_lem_44 L w hw]
  have tot_deg_le_lem_164 : ∃ w ∈ L.lattice, u1 = w / 2 := ⟨L.ω₁, L.ω₁_mem_lattice, by simp [u1]; ring⟩
  have matrixDef_140 : ∃ w ∈ L.lattice, core_arithmetic_eq_lem_20322 = w / 2 := ⟨L.ω₂, L.ω₂_mem_lattice, by simp [core_arithmetic_eq_lem_20322]; ring⟩
  have inj_eq_lem_154 : ∃ w ∈ L.lattice, wittMvpolyPolyDef_84 = w / 2 :=
    ⟨L.ω₁ + L.ω₂, add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice, by simp [wittMvpolyPolyDef_84]; ring⟩
  have pt : ∀ u : ℂ, u ∉ L.lattice → (∃ w ∈ L.lattice, u = w / 2) →
      abelianHeightsDef_238 L (polynomial_rings_le_lem_2 l) u * (abelianHeightsDef_238 L (polynomial_rings_le_lem_2 l) u - 1) * (abelianHeightsDef_238 L (polynomial_rings_le_lem_2 l) u - l) = 0 ∧
      3 * abelianHeightsDef_238 L (polynomial_rings_le_lem_2 l) u ^ 2 - 2 * (1 + l) * abelianHeightsDef_238 L (polynomial_rings_le_lem_2 l) u + l ≠ 0 := by
    intro u hu hw
    obtain ⟨h, -⟩ := abelian_heights_eq_lem_126 l L det_exists_lem_30 u hu
    rw [sumDef_200 u hu hw] at h
    exact abelian_heights_ne_zero_lem_84 l _ h
  have dist : ∀ u v : ℂ, u ∉ L.lattice → v ∉ L.lattice → u - v ∉ L.lattice →
      (∃ w ∈ L.lattice, u = w / 2) → (∃ w ∈ L.lattice, v = w / 2) →
      abelianHeightsDef_238 L (polynomial_rings_le_lem_2 l) u ≠ abelianHeightsDef_238 L (polynomial_rings_le_lem_2 l) v := by
    intro u v hu core_arithmetic_eq_lem_15176 huv hwu hwv he
    apply huv
    rw [← det_exists_lem_30, artin_galois_mem_lem_1346 l L matrix_linear_le_lem_250]
    obtain ⟨h1, e1⟩ := abelian_heights_eq_lem_126 l L det_exists_lem_30 u hu
    obtain ⟨h2, e2⟩ := abelian_heights_eq_lem_126 l L det_exists_lem_30 v core_arithmetic_eq_lem_15176
    rw [e1, e2, sub_eq_zero]
    simp only [sumDef_200 u hu hwu, sumDef_200 v core_arithmetic_eq_lem_15176 hwv] at h1 h2 ⊢
    congr 1
  obtain ⟨p1, witt_subspace_eq_lem_336⟩ := pt u1 n1 tot_deg_le_lem_164
  obtain ⟨p2, core_arithmetic_exists_lem_182⟩ := pt core_arithmetic_eq_lem_20322 polynomial_rings_not_lem_24 matrixDef_140
  obtain ⟨core_arithmetic_ne_zero_lem_70, matrix_linear_ne_zero_lem_334⟩ := pt wittMvpolyPolyDef_84 convexMeasureDef_106 inj_eq_lem_154
  have matrix_linear_eq_lem_13658 := dist u1 core_arithmetic_eq_lem_20322 n1 polynomial_rings_not_lem_24 polynomial_rings_eq_lem_5398 tot_deg_le_lem_164 matrixDef_140
  have h_eq_hyp_456 := dist u1 wittMvpolyPolyDef_84 n1 convexMeasureDef_106 h_step_hyp_6212 tot_deg_le_lem_164 inj_eq_lem_154
  have h_eq_hyp_592 := dist core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 polynomial_rings_not_lem_24 convexMeasureDef_106 h_step_hyp_27486 matrixDef_140 inj_eq_lem_154
  generalize abelianHeightsDef_238 L (polynomial_rings_le_lem_2 l) u1 = x1 at *
  generalize abelianHeightsDef_238 L (polynomial_rings_le_lem_2 l) core_arithmetic_eq_lem_20322 = core_arithmetic_le_lem_5742 at *
  generalize abelianHeightsDef_238 L (polynomial_rings_le_lem_2 l) wittMvpolyPolyDef_84 = core_arithmetic_le_lem_5916 at *
  constructor
  · rintro rfl
    have c : ∀ x : ℂ, x * (x - 1) * (x - 0) = 0 → 3 * x ^ 2 - 2 * (1 + 0) * x + 0 ≠ 0 → x = 1 := by
      intro x hx hx'
      rcases mul_eq_zero.mp hx with hx | hx
      · rcases mul_eq_zero.mp hx with hx | hx
        · exact absurd (by rw [hx]; ring) hx'
        · linear_combination hx
      · exact absurd (by rw [sub_zero] at hx; rw [hx]; ring) hx'
    exact matrix_linear_eq_lem_13658 ((c x1 p1 witt_subspace_eq_lem_336).trans (c core_arithmetic_le_lem_5742 p2 core_arithmetic_exists_lem_182).symm)
  · rintro rfl
    have c : ∀ x : ℂ, x * (x - 1) * (x - 1) = 0 → 3 * x ^ 2 - 2 * (1 + 1) * x + 1 ≠ 0 → x = 0 := by
      intro x hx hx'
      rcases mul_eq_zero.mp hx with hx | hx
      · rcases mul_eq_zero.mp hx with hx | hx
        · exact hx
        · exact absurd (by rw [sub_eq_zero.mp hx]; ring) hx'
      · exact absurd (by rw [sub_eq_zero.mp hx]; ring) hx'
    exact matrix_linear_eq_lem_13658 ((c x1 p1 witt_subspace_eq_lem_336).trans (c core_arithmetic_le_lem_5742 p2 core_arithmetic_exists_lem_182).symm)

def abelianHeightsDef_426 (matrix_linear_le_lem_250 : ∀ a b : ℂ, abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) (a + b) =
      abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) a + abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) b) : ℂ →+ (CoreArithmeticNs2748 l).toAffine.Point :=
  AddMonoidHom.mk' (abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l)) matrix_linear_le_lem_250

variable (L' : PeriodPair)

theorem abelian_heights_eq_lem_128 (matrix_linear_le_lem_250 : ∀ a b : ℂ, abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) (a + b) =
      abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) a + abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) b) :
    abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) = L'.lattice.toAddSubgroup.map (abelianHeightsDef_426 l L matrix_linear_le_lem_250) := by
  unfold abelianHeightsDef_624
  have : abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) '' (L'.lattice : Set ℂ) =
      ((L'.lattice.toAddSubgroup.map (abelianHeightsDef_426 l L matrix_linear_le_lem_250) : AddSubgroup _) : Set _) := by
    rw [AddSubgroup.coe_map]; rfl
  rw [this, AddSubgroup.closure_eq]

theorem abelian_heights_iff_lem_44 (matrix_linear_le_lem_250 : ∀ a b : ℂ, abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) (a + b) =
      abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) a + abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) b) (T : (CoreArithmeticNs2748 l).toAffine.Point) :
    T ∈ abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) ↔ ∃ w ∈ L'.lattice, abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) w = T := by
  rw [abelian_heights_eq_lem_128 l L L' matrix_linear_le_lem_250, AddSubgroup.mem_map]
  rfl

theorem abelian_heights_lt_lem_36 (h_finrank_le_hyp_46 : L.lattice ≤ L'.lattice) :
    ∃ d : ℕ, 0 < d ∧ ∀ w ∈ L'.lattice, (d : ℂ) * w ∈ L.lattice := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (h_finrank_le_hyp_46 L.ω₁_mem_lattice)
  obtain ⟨c, e, hce⟩ := PeriodPair.mem_lattice.mp (h_finrank_le_hyp_46 L.ω₂_mem_lattice)
  set M : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; c, e]
  have h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂ := by simp [M, hab]
  have h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂ := by simp [M, hce]
  have hd := lin_indep_det_exists_of_matrix_lem L L' M h0 h1
  have hm := det_mem_of_matrix_lem_22 L L' M h0 h1 1 one_ne_zero M (fun i j => by simp)
  refine ⟨M.det.natAbs, Int.natAbs_pos.mpr hd, fun w hw => ?_⟩
  have := hm w hw
  rw [one_mul] at this
  rcases Int.natAbs_eq M.det with h | h
  · have e1 : ((M.det.natAbs : ℕ) : ℂ) = ((M.det : ℤ) : ℂ) := by
      rw [← Int.cast_natCast]; congr 1; omega
    rw [e1]; exact this
  · have e1 : ((M.det.natAbs : ℕ) : ℂ) = -((M.det : ℤ) : ℂ) := by
      rw [← Int.cast_natCast, ← Int.cast_neg]; congr 1; omega
    rw [e1, neg_mul]; exact L.lattice.neg_mem this

theorem abelian_heights_iff_lem_36 (matrix_linear_le_lem_250 : ∀ a b : ℂ, abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) (a + b) =
      abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) a + abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) b)
    (det_exists_lem_30 : ∀ z : ℂ, abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z = 0 ↔ z ∈ L.lattice) (a b : ℂ) :
    abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) a = abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) b ↔ a - b ∈ L.lattice := by
  rw [← det_exists_lem_30, artin_galois_mem_lem_1346 l L matrix_linear_le_lem_250, sub_eq_zero]

theorem abelian_heights_finite_lem_2 (matrix_linear_le_lem_250 : ∀ a b : ℂ, abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) (a + b) =
      abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) a + abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) b)
    (det_exists_lem_30 : ∀ z : ℂ, abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z = 0 ↔ z ∈ L.lattice) (h_finrank_le_hyp_46 : L.lattice ≤ L'.lattice) :
    Finite (abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l)) := by
  obtain ⟨d, hd, hdm⟩ := abelian_heights_lt_lem_36 L L' h_finrank_le_hyp_46
  have hsub : (abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) : Set _) ⊆
      (fun p : ℕ × ℕ => abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) ((p.1 : ℂ) * L'.ω₁ + (p.2 : ℂ) * L'.ω₂)) ''
        ((Finset.range d ×ˢ Finset.range d : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro T hT
    obtain ⟨w, hw, rfl⟩ := (abelian_heights_iff_lem_44 l L L' matrix_linear_le_lem_250 T).mp hT
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
    have hd' : (0 : ℤ) < d := by exact_mod_cast hd
    refine ⟨((m % d).toNat, (n % d).toNat), ?_, ?_⟩
    · simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      have a1 := Int.emod_lt_of_pos m hd'
      have a2 := Int.emod_lt_of_pos n hd'
      have mvpoly_poly_eq_lem_1986 := Int.emod_nonneg m (show (d : ℤ) ≠ 0 by omega)
      have polynomial_rings_eq_lem_4406 := Int.emod_nonneg n (show (d : ℤ) ≠ 0 by omega)
      constructor <;> omega
    · simp only
      rw [abelian_heights_iff_lem_36 l L matrix_linear_le_lem_250 det_exists_lem_30]
      have em : (((m % d).toNat : ℕ) : ℂ) = ((m % d : ℤ) : ℂ) := by
        rw [← Int.cast_natCast]; congr 1; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      have en : (((n % d).toNat : ℕ) : ℂ) = ((n % d : ℤ) : ℂ) := by
        rw [← Int.cast_natCast]; congr 1; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      rw [em, en]
      have := hdm ((-(m / d) : ℤ) * L'.ω₁ + (-(n / d) : ℤ) * L'.ω₂)
        (PeriodPair.mem_lattice.mpr ⟨_, _, rfl⟩)
      convert this using 1
      have hm' : ((m % d : ℤ) : ℂ) = (m : ℂ) - (d : ℂ) * ((m / d : ℤ) : ℂ) := by
        rw [Int.emod_def]; push_cast; ring
      have hn' : ((n % d : ℤ) : ℂ) = (n : ℂ) - (d : ℂ) * ((n / d : ℤ) : ℂ) := by
        rw [Int.emod_def]; push_cast; ring
      rw [hm', hn']; push_cast; ring
  exact Set.finite_coe_iff.mpr (((Finset.range d ×ˢ Finset.range d).finite_toSet.image _).subset hsub)

open Classical in
def rep (T : (CoreArithmeticNs2748 l).toAffine.Point) : ℂ :=
  if h : ∃ w ∈ L'.lattice, abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) w = T then h.choose else 0

theorem abelian_heights_mem_lem (matrix_linear_le_lem_250 : ∀ a b : ℂ, abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) (a + b) =
      abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) a + abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) b) (T : (CoreArithmeticNs2748 l).toAffine.Point)
    (hT : T ∈ abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l)) :
    rep l L L' T ∈ L'.lattice ∧ abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) (rep l L L' T) = T := by
  have h := (abelian_heights_iff_lem_44 l L L' matrix_linear_le_lem_250 T).mp hT
  unfold rep
  rw [dif_pos h]
  exact h.choose_spec

theorem abelian_heights_prop_of_has_sum_sum_lem (matrix_linear_le_lem_250 : ∀ a b : ℂ, abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) (a + b) =
      abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) a + abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) b)
    (det_exists_lem_30 : ∀ z : ℂ, abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z = 0 ↔ z ∈ L.lattice) (h_finrank_le_hyp_46 : L.lattice ≤ L'.lattice)
    (hfin : (abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) : Set (CoreArithmeticNs2748 l).toAffine.Point).Finite)
    (F : ℂ → ℂ) (a : ℂ) (hF : HasSum (fun w : L'.lattice => F w) a) :
    a = ∑ T ∈ hfin.toFinset, ∑' u : L.lattice, F (rep l L L' T + u) := by
  classical
  have h1 := hF.tsum_fiberwise (fun w : L'.lattice => abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) w)
  have hG : ∀ T, (∑' b : (fun w : L'.lattice => abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) w) ⁻¹' {T}, F b) =
      if T ∈ abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) then ∑' u : L.lattice, F (rep l L L' T + u) else 0 := by
    intro T
    split_ifs with hT
    · obtain ⟨hw, hψ⟩ := abelian_heights_mem_lem l L L' matrix_linear_le_lem_250 T hT
      let e : L.lattice ≃ ((fun w : L'.lattice => abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) w) ⁻¹' {T}) :=
        { toFun := fun u => ⟨⟨rep l L L' T + u, L'.lattice.add_mem hw (h_finrank_le_hyp_46 u.2)⟩, by
              simp only [Set.mem_preimage, Set.mem_singleton_iff]
              rw [matrix_linear_le_lem_250, hψ, (det_exists_lem_30 _).mpr u.2, add_zero]⟩
          invFun := fun b => ⟨(b : ℂ) - rep l L L' T, by
              rw [← abelian_heights_iff_lem_36 l L matrix_linear_le_lem_250 det_exists_lem_30, hψ]
              exact b.2⟩
          left_inv := fun u => by ext; simp
          right_inv := fun b => by ext; simp }
      rw [← e.tsum_eq]
      rfl
    · have : IsEmpty ((fun w : L'.lattice => abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) w) ⁻¹' {T}) :=
        ⟨fun b => hT ((abelian_heights_iff_lem_44 l L L' matrix_linear_le_lem_250 T).mpr ⟨b.1.1, b.1.2, b.2⟩)⟩
      exact tsum_empty
  have h2 : HasSum (fun T => if T ∈ abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) then
      ∑' u : L.lattice, F (rep l L L' T + u) else 0) a := by
    have h_eq_hyp_9734 : (fun T => if T ∈ abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) then
        ∑' u : L.lattice, F (rep l L L' T + u) else 0) =
        fun c => ∑' b : (fun w : L'.lattice => abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) w) ⁻¹' {c}, F b :=
      funext fun T => (hG T).symm
    rw [h_eq_hyp_9734]; exact h1
  have h3 : HasSum (fun T =>
      if T ∈ abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) then ∑' u : L.lattice, F (rep l L L' T + u) else 0)
      (∑ T ∈ hfin.toFinset, if T ∈ abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) then
        ∑' u : L.lattice, F (rep l L L' T + u) else 0) :=
    hasSum_sum_of_ne_finset_zero (fun T hT => by rw [if_neg]; simpa using hT)
  rw [h2.unique h3]
  apply Finset.sum_congr rfl
  intro T hT
  rw [if_pos (by simpa using hT)]

omit L' in
theorem abelian_heights_eq_of_sum_lem_12 (z w : ℂ) :
    ∑' u : L.lattice, (1 / (z - (w + u)) ^ 2 - 1 / (w + u) ^ 2) =
      PeriodPair.weierstrassP L (z - w) - PeriodPair.weierstrassP L w := by
  have h1 := L.hasSum_weierstrassP (z - w)
  have h2 := L.hasSum_weierstrassP (-w)
  have h3 := h1.sub h2
  rw [PeriodPair.weierstrassP_neg] at h3
  have h_eq_hyp_9734 : (fun u : L.lattice => (1 / (z - (w + u)) ^ 2 - 1 / (w + u) ^ 2)) =
      fun b : L.lattice => 1 / (z - w - b) ^ 2 - 1 / (b : ℂ) ^ 2 - (1 / (-w - b) ^ 2 - 1 / (b : ℂ) ^ 2) := by
    funext u
    have e1 : z - (w + u) = z - w - u := by ring
    have e2 : (w + (u : ℂ)) ^ 2 = (-w - u) ^ 2 := by ring
    rw [e1, e2]
    ring
  rw [h_eq_hyp_9734]
  exact h3.tsum_eq

omit L' in
theorem deriv_eq_of_sum_lem_2 (z w : ℂ) :
    ∑' u : L.lattice, (-2 / (z - (w + u)) ^ 3) = PeriodPair.derivWeierstrassP L (z - w) := by
  have h1 := L.hasSum_derivWeierstrassP (z - w)
  have h_eq_hyp_9734 : (fun u : L.lattice => (-2 / (z - (w + u)) ^ 3)) =
      fun b : L.lattice => -2 / (z - w - b) ^ 3 := by
    funext u; rw [sub_sub]
  rw [h_eq_hyp_9734]
  exact h1.tsum_eq

end ArtinGaloisNs2456

end

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468
