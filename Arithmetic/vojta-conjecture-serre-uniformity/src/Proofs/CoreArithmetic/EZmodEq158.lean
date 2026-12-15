module

public import Proofs.CombinatoricsGraph.CorollariesAnalyticCombinatoricsGraph522
public import Proofs.MatrixLinear.EAbsLe2442

@[expose] public section

namespace AbelianHeightsNs304.E
open Corollaries hiding primeDef_196 CoreArithmeticNs3226 injDegDef prodZmodDef sumZmodDef_16 sumZmodDef_18 sumZmodDef combinatoricsGraphDef_172 combinatoricsGraphDef_58
  sumDef_356 discrDef_4 combinatoricsGraphDef_222 combinatoricsGraphDef_288 combinatoricsGraphDef_574 sumZmodDef_20 mvpolyPolyMvpolyDef_148 detSumZmodDef ComplexAnalyticNs148

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : primeDef_196 p}
  {F : CoreArithmeticNs30 p → matrixZmodDef_32 p → ℍ → ℂ} {ψ : CoreArithmeticNs30 p}

private lemma zmod_eq_lem_158 (b : ZMod p) :
    (matrixZmodPrimeDef p).subtype (zmodPrimeDef_14 p ^ b.val) = ZMod.stdAddChar b := by
  rw [map_pow]
  change (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ b.val = _
  rw [← AddChar.map_nsmul_eq_pow]
  simp

private lemma core_arithmetic_eq_of_zmod_lem_124 (σ : matrixZmodPrimeDef p ≃+* matrixZmodPrimeDef p) {s : ZMod p}
    (hσ : σ (zmodPrimeDef_14 p) = zmodPrimeDef_14 p ^ s.val) (b : ZMod p) :
    σ.toRingHom (zmodPrimeDef_14 p ^ b.val) = zmodPrimeDef_14 p ^ (s * b).val := by
  apply (matrixZmodPrimeDef p).subtype_injective
  change (matrixZmodPrimeDef p).subtype (σ (zmodPrimeDef_14 p ^ b.val)) = _
  rw [map_pow σ, hσ, map_pow, zmod_eq_lem_158, zmod_eq_lem_158,
    ← AddChar.map_nsmul_eq_pow]
  simp [mul_comm]

private noncomputable def primeZmodZmodDef (x : ℕ × ZMod p × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (x.1 + 1) + Finsupp.single 1 (x.2.2 + 1)

omit [Fact p.Prime] in
private lemma core_arithmetic_eq_of_zmod_lem_240 {M : Type*} [CommMonoid M] (y : Fin 2 → M)
    (x : ℕ × ZMod p × ℕ) :
    prodDef_122 y (primeZmodZmodDef x) = y 0 ^ (x.1 + 1) * y 1 ^ (x.2.2 + 1) := by
  simp [prodDef_122, primeZmodZmodDef]

omit [Fact p.Prime] in
private lemma zmod_ne_zero_lem_100 (x : ℕ × ZMod p × ℕ) : primeZmodZmodDef x ≠ 0 := fun h => by
  simpa [primeZmodZmodDef] using DFunLike.congr_fun h 0

private noncomputable def zmodDef_176 (c : primeDef_196 p) (ψ : CoreArithmeticNs30 p) (x : ℕ × ZMod p × ℕ) :
    MvPowerSeries (Fin 2) (matrixZmodPrimeDef p) :=
  combinatoricsGraphDef_378 (zmodPrimeDef_14 p ^ x.2.1.val) (primeZmodZmodDef x)
    (24 * injDegDef c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)))

private lemma core_arithmetic_exists_lem_1324 (c : primeDef_196 p) (ψ : CoreArithmeticNs30 p) :
    ∃ P, CombinatoricsGraphAnalyticNs2 (zmodDef_176 c ψ) P ∧ MvPowerSeries.constantCoeff P = 1 := by
  refine combinatorics_graph_exists_of_abs_lem_2 zmod_ne_zero_lem_100 (fun e => ?_)
    fun x e h => combinatorics_graph_mem_lem_150 _ _ h
  refine ((Set.finite_Iic (e 0)).prod
    ((Set.toFinite (Set.univ : Set (ZMod p))).prod (Set.finite_Iic (e 1)))).subset fun x hx => ?_
  have h₀ : primeZmodZmodDef x 0 ≤ e 0 := hx 0
  have h₁ : primeZmodZmodDef x 1 ≤ e 1 := hx 1
  simp [primeZmodZmodDef] at h₀ h₁
  simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, true_and]
  omega

private lemma core_arithmetic_eq_lem_21008 {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    Summable (prodDef_122 fun _ : Fin 2 => ρ) := by
  have hg := summable_geometric_of_lt_one h0 h1
  refine (finTwoArrowEquiv' ℕ).symm.summable_iff.1 ?_
  convert hg.mul_of_nonneg hg (fun _ => by positivity) (fun _ => by positivity) using 2 with x
  simp [prodDef_122]

private lemma has_prod_sum_eq_of_norm_abs_lem {ι : Type*} {y : ι → ℂ} {n : ι → ℤ} {r : ι → ℝ}
    (hy : ∀ i, ‖y i‖ ≤ r i) (hr : ∀ i, r i ≤ 1 / 2) (hs : Summable fun i => |(n i : ℝ)| * r i) :
    HasProd (fun i => (1 - y i) ^ n i) (Complex.exp (∑' i, n i * Complex.log (1 - y i))) := by
  have h : Summable fun i => (n i : ℂ) * Complex.log (1 - y i) := by
    refine Summable.of_norm_bounded (hs.mul_left (3 / 2)) fun i => ?_
    have := Complex.norm_log_one_add_half_le_self (z := -y i) (by simpa using (hy i).trans (hr i))
    rw [norm_neg, ← sub_eq_add_neg] at this
    rw [norm_mul, Complex.norm_intCast, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [hy i]) (abs_nonneg _)
  convert h.hasSum.cexp using 2 with i
  have h1 : 1 - y i ≠ 0 := fun h0 => by
    have := (hy i).trans (hr i)
    rw [← sub_eq_zero.1 h0, norm_one] at this
    norm_num at this
  rw [Function.comp_apply, Complex.exp_int_mul, Complex.exp_log h1]

private lemma CoreArithmeticNs3226.abs_zmod_eq_of_det_lem (H : CoreArithmeticNs3226 t N₀ m₀ c F) (hψ : ψ.ArtinGaloisNs846 t) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 / 2 ∧ Summable fun x : ℕ × ZMod p × ℕ =>
      |((24 * injDegDef c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)) : ℤ) : ℝ)| *
        prodDef_122 (fun _ => R) (primeZmodZmodDef x) := by
  obtain ⟨C, K, hC⟩ := H.det_abs_le_lem_2
  have hK : exp (-|K|) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg K))
  refine ⟨exp (-|K|) / 2, by positivity, by linarith, ?_⟩
  have hg := summable_geometric_two
  have h₁ : Summable fun x : ZMod p × ℕ => (1 : ℝ) * (1 / 2 : ℝ) ^ x.2 :=
    Summable.mul_of_nonneg (f := fun _ : ZMod p => (1 : ℝ)) .of_finite hg
      (fun _ => zero_le_one) fun _ => by positivity
  have h₂ := Summable.mul_of_nonneg hg h₁ (fun _ => by positivity) fun _ => by positivity
  refine (h₂.mul_left (24 * |C|)).of_nonneg_of_le
    (fun x => mul_nonneg (abs_nonneg _) (combinatorics_graph_le_lem_2158 (by positivity) _)) ?_
  rintro ⟨a, b, d⟩
  have h₃ := hC ψ hψ (-(((a + 1 : ℕ) : ℤ) * -((d + 1 : ℕ) : ℤ)))
    (zmodZmodDef_224 (a + 1 : ℕ) b (-((d + 1 : ℕ) : ℤ)))
  have h₄ : √((-(((a + 1 : ℕ) : ℤ) * -((d + 1 : ℕ) : ℤ)) : ℤ) : ℝ) ≤
      ((a + 1 + (d + 1) : ℕ) : ℝ) := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    push_cast
    nlinarith [a.cast_nonneg (α := ℝ), d.cast_nonneg (α := ℝ)]
  have h₅ := h₃.trans (mul_le_mul (le_abs_self C) (exp_le_exp.2
    (mul_le_mul (le_abs_self K) h₄ (sqrt_nonneg _) (abs_nonneg K))) (exp_pos _).le (abs_nonneg C))
  rw [core_arithmetic_eq_of_zmod_lem_240, ← pow_add, Int.cast_mul, abs_mul, injDegDef]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₅ (abs_nonneg _))
    (by positivity)).trans ?_
  have h₆ : exp (|K| * ((a + 1 + (d + 1) : ℕ) : ℝ)) * exp (-|K|) ^ (a + 1 + (d + 1)) = 1 := by
    rw [← exp_nat_mul, ← exp_add, ← exp_zero]
    congr 1
    ring
  have h₇ : (0 : ℝ) ≤ |C| * ((1 / 2) ^ a * (1 / 2) ^ d) := by positivity
  calc _ = 24 * |C| * (exp (|K| * ((a + 1 + (d + 1) : ℕ) : ℝ)) *
        exp (-|K|) ^ (a + 1 + (d + 1))) * (1 / 2) ^ (a + 1 + (d + 1)) := by
        rw [div_eq_mul_one_div, mul_pow]
        norm_num
        ring
    _ = 6 * (|C| * ((1 / 2) ^ a * (1 / 2) ^ d)) := by rw [h₆]; ring
    _ ≤ _ := by nlinarith

theorem CoreArithmeticNs3226.det_has_sum_coeff_exists_lem (H : CoreArithmeticNs3226 t N₀ m₀ c F) :
    ∃ P : CoreArithmeticNs30 p → MvPowerSeries (Fin 2) (matrixZmodPrimeDef p),
      (∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t → MvPowerSeries.constantCoeff (P ψ) = 1 ∧
        ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im →
          HasSum (fun e : Fin 2 →₀ ℕ => ((MvPowerSeries.coeff e (P ψ) : matrixZmodPrimeDef p) : ℂ) *
            qParam p τ₁ ^ e 0 * qParam p τ₂ ^ e 1) (Complex.exp (24 * sumZmodDef_16 c ψ τ₁ τ₂))) ∧
      ∀ (σ : matrixZmodPrimeDef p ≃+* matrixZmodPrimeDef p) (s : ZMod p), s ≠ 0 →
        σ (zmodPrimeDef_14 p) = zmodPrimeDef_14 p ^ s.val → ∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t →
          MvPowerSeries.map σ.toRingHom (P ψ) = P (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) := by
  choose P hP hP1 using core_arithmetic_exists_lem_1324 c
  refine ⟨P, fun ψ hψ => ⟨hP1 ψ, ?_⟩, fun σ s hs hσ ψ hψ => ?_⟩
  · obtain ⟨R, h_step_hyp_14068, hR, hsum⟩ := H.abs_zmod_eq_of_det_lem hψ
    have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    refine ⟨-(p * log (1 / 2 * R)) / (2 * π), fun τ₁ τ₂ h₁ h₂ => ?_⟩
    have hq : ∀ τ : ℍ, -(p * log (1 / 2 * R)) / (2 * π) < τ.im → ‖qParam p τ‖ ≤ 1 / 2 * R := by
      intro τ hτ
      refine ((norm_qParam_lt_iff hp _ _).2 hτ).le.trans_eq ?_
      rw [← exp_log (x := 1 / 2 * R) (by positivity), log_exp]
      congr 1
      field_simp
    have hx : ∀ j, ‖![qParam p τ₁, qParam p τ₂] j‖ ≤ 1 / 2 * R :=
      Fin.forall_fin_two.2 ⟨hq τ₁ h₁, hq τ₂ h₂⟩
    have hxR : ∀ j, ‖![qParam p τ₁, qParam p τ₂] j‖ ≤ R := fun j => (hx j).trans (by linarith)
    have ha : ∀ b : ZMod p, ‖(matrixZmodPrimeDef p).subtype (zmodPrimeDef_14 p ^ b.val)‖ ≤ 1 := fun b => by
      rw [zmod_eq_lem_158, AddChar.norm_apply]
    have hV := has_prod_sum_eq_of_norm_abs_lem (y := fun x : ℕ × ZMod p × ℕ =>
        (matrixZmodPrimeDef p).subtype (zmodPrimeDef_14 p ^ x.2.1.val) *
          prodDef_122 ![qParam p τ₁, qParam p τ₂] (primeZmodZmodDef x)) (fun x => by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (ha _)).trans (norm_le_lem_524 hxR _))
      (fun x => (combinatorics_graph_le_lem_402 h_step_hyp_14068.le (by linarith) (zmod_ne_zero_lem_100 x)).trans hR) hsum
    have h := (hP ψ).has_sum_coeff_eq_of_has_prod_norm_lem h_step_hyp_14068 (by norm_num) (by norm_num)
      (core_arithmetic_eq_lem_21008 (by norm_num) (by norm_num)) hx
      (fun x => div_nonneg (mul_nonneg (abs_nonneg _) (combinatorics_graph_le_lem_2158 h_step_hyp_14068.le _))
        (by linarith)) (hsum.div_const (1 - R))
      (fun x => abs_eq_of_norm_lem h_step_hyp_14068.le (by linarith) hxR (ha _) (zmod_ne_zero_lem_100 x) _) hV
    convert h using 2 with e
    · simp [prodDef_122, mul_assoc]
    · rw [sumZmodDef_16, ← tsum_mul_left]
      refine tsum_congr fun x => ?_
      rw [zmod_eq_lem_158, core_arithmetic_eq_of_zmod_lem_240]
      simp [mul_assoc]
  · let u : ℕ × ZMod p × ℕ ≃ ℕ × ZMod p × ℕ :=
      (Equiv.refl ℕ).prodCongr ((Equiv.mulLeft₀ s hs).prodCongr (Equiv.refl ℕ))
    refine ((hP ψ).map σ.toRingHom).convex_measure_mem_lem_14 ?_
    convert (hP _).artin_galois_eq_lem_134 u using 2 with x
    obtain ⟨a, b, d⟩ := x
    let g : GL (Fin 2) (ZMod p) := ⟨!![1, 0; 0, s⁻¹], !![1, 0; 0, s],
      by simp [hs, ← Matrix.one_fin_two], by simp [hs, ← Matrix.one_fin_two]⟩
    have hc := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.2 g (-(((a + 1 : ℕ) : ℤ) * -((d + 1 : ℕ) : ℤ)))
      (zmodZmodDef_224 (a + 1 : ℕ) b (-((d + 1 : ℕ) : ℤ)))
    have hm : (!![1, 0; 0, s⁻¹] : matrixZmodDef_32 p) * zmodZmodDef_224 (a + 1 : ℕ) b (-((d + 1 : ℕ) : ℤ)) *
        !![1, 0; 0, s] = zmodZmodDef_224 (a + 1 : ℕ) (s * b) (-((d + 1 : ℕ) : ℤ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [zmodZmodDef_224, mul_comm]
      field_simp
    change c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) _ (!![1, 0; 0, s⁻¹] * _ * !![1, 0; 0, s]) = _
      at hc
    rw [hm] at hc
    rw [zmodDef_176, combinatorics_graph_eq_lem_620, core_arithmetic_eq_of_zmod_lem_124 σ hσ, injDegDef, ← hc]
    rfl

end AbelianHeightsNs304.E
