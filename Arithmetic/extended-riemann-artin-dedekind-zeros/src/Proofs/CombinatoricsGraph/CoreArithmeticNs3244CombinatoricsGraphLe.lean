module
public import Proofs.CoreArithmetic.CoreArithmeticNs3244CardLePred124
public import Proofs.CoreArithmetic.ConvexMeasureNs80CoreArithmetic1222
public import Proofs.CombinatoricsGraph.CoreArithmeticNs3244CardIff8

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244

open AnalyticZeroFree ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs80

open Classical

theorem combinatorics_graph_le_lem_1506 {h η β : ℝ} {r : ℕ} (hh : 0 < h) (l : ℕ) : CoreArithmeticNs3006 h η β r l = CoreArithmeticNs3006 1 η β r l :=
  core_arithmetic_eq_lem_7662 hh η β r l

theorem combinatorics_graph_le_lem_1164 (η β : ℝ) (r h₀ : ℕ) (x : Fin (convexMeasureDef_68 β r + 1) × Fin (2 ^ h₀)) (k : ℤ) :
    IsCardLePred124 η β r h₀ x k ≤ r := by
  unfold IsCardLePred124
  exact (Finset.card_filter_le _ _).trans (Finset.card_range r).le

theorem combinatorics_graph_le_lem_1668 (η β : ℝ) (r h₀ : ℕ) {Φ : Type} (α : CoreArithmeticStruct498 Φ β r h₀) (k : ℤ) :
    coreArithmeticDef_1922 η β r h₀ α k ≤ r :=
  combinatorics_graph_le_lem_1164 η β r h₀ α.2.1 k

theorem combinatorics_graph_prop_lem_1124 {h η β : ℝ} {r h₀ : ℕ} {Φ : Type} (hh : 0 < h) (hβ : 0 < β) (hβ' : β ≤ 1 / 20) (φ : Φ)
    (i : Fin (r + 1))
    (x : CoreArithmeticStruct448 β r h₀) :
    IsCoreArithmeticLePred38 h₀ (convexMeasureDef_854 (Φ := Φ) (β := β) (r := r) h η) (((φ, i), x.1.1), x.1.2) =
      convexMeasureDef_310 r (coreArithmeticDef_1922 η β r h₀) (coreArithmeticDef_1580 φ i x) :=
  combinatorics_graph_prop_lem_514 hh (by linarith) φ i x

theorem combinatorics_graph_prop_lem_1532 {η β : ℝ} {r h₀ : ℕ} {Φ : Type} (hη : 0 < η) (hβ : 0 < β) (hβ' : β ≤ 1 / 20) :
    ConvexMeasureNs1968 η (coreArithmeticDef_1922 η β r h₀ (Φ := Φ)) := by
  intro ℓ k coeff_ne_zero_of_val_lem
  obtain ⟨h1, h2⟩ := exp_le_lem_464 hβ' (combinatorics_graph_prop_lem_932 coeff_ne_zero_of_val_lem)
  exact ⟨core_arithmetic_le_of_exp_lem_6 hη (by norm_num at h1; linarith), by norm_num at h2 ⊢; linarith⟩

theorem combinatorics_graph_prop_lem_598 {η : ℝ} {r h₀ : ℕ} {Φ : Type} (hη : 0 < η) (val_fld_128 : η ≤ 1 / 10 ^ 4) (hr : 1 ≤ r) :
    IsExpNeZeroPred6 (1 / 500) r η (coreArithmeticDef_1922 η (1 / 20) r h₀ (Φ := Φ)) := by
  refine ⟨fun ℓ k schemes_curves_mem_lem_272 core_arithmetic_eq_lem_1694 => ?_, fun ℓ k coeff_ne_zero_of_val_lem => exp_le_lem_464 (by norm_num) (combinatorics_graph_prop_lem_932 coeff_ne_zero_of_val_lem)⟩
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hl : ((ℓ.2.1.1 : ℕ) : ℝ) ≤ 3 * r := by
    have := ℓ.2.2.1
    have hR : ((convexMeasureDef_68 (1 / 20) r : ℕ) : ℝ) = 1200 * r := by rw [exp_le_lem_336]; push_cast; ring
    linarith
  have hlv : ((ℓ.2.1.2 : ℕ) : ℝ) + 1 ≤ 2 ^ h₀ / 1400 := by
    have := ℓ.2.2.2
    linarith
  have hsub : Finset.range ⌈(r : ℝ) / 500⌉₊ ⊆ (Finset.range r).filter fun ν =>
      ((ℓ.2.1.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * CoreArithmeticNs3006 1 η (1 / 20) r (ℓ.2.1.1 : ℕ) ν k := by
    intro ν hν
    have h_eq_hyp_9204 : (ν : ℝ) < r / 500 := Nat.lt_ceil.mp (Finset.mem_range.mp hν)
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by have : (ν : ℝ) < r := by linarith
               exact_mod_cast this, ?_⟩
    rw [← NNReal.coe_le_coe]
    push_cast
    have hP := combinatorics_graph_le_of_exp_lem_2 hη hr hl h_eq_hyp_9204 schemes_curves_mem_lem_272 core_arithmetic_eq_lem_1694
    have h2 : (0 : ℝ) < 2 ^ h₀ := by positivity
    nlinarith
  show (1 / 500) * (r : ℝ) ≤ (IsCardLePred124 η (1 / 20) r h₀ ℓ.2.1 k : ℝ)
  unfold IsCardLePred124
  have hc := Finset.card_le_card hsub
  rw [Finset.card_range] at hc
  have hc' := (Nat.cast_le (α := ℝ)).mpr hc
  have := Nat.le_ceil ((r : ℝ) / 500)
  linarith

theorem combinatorics_graph_prop_lem_146 {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η) (hβ : 0 < β) (hβ' : β ≤ 1 / 20)
    (hr : 1 ≤ r) (hk₀ : k₀ ≤ 0) (x : ArtinGaloisNs1314 Φ β r) :
    (convexMeasureDef_854 (Φ := Φ) (β := β) (r := r) h η x).ConvexMeasureSitesNs2 r k₀ (logDef_50 η) := by
  have hl : (x.2 : ℕ) ≤ convexMeasureDef_68 β r := Nat.lt_succ_iff.mp x.2.isLt
  have h_lt_hyp_2202 : β ≤ 4 := by linarith
  unfold AbelianHeightsNs136.ConvexMeasureSitesNs2 convexMeasureDef_854
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · exact core_arithmetic_eq_lem_9576 hh η β r hl k (by omega)
  · exact core_arithmetic_le_lem_6430 hh η h_lt_hyp_2202 r hl _ k
  · exact core_arithmetic_eq_zero_lem_484 hh η h_lt_hyp_2202 r _ (by omega) k
  · obtain ⟨h1, h2⟩ := exp_le_lem_464 hβ' ((core_arithmetic_iff_lem_234 hh η β k).1 (exp_le_lem_512 coeff_ne_zero_of_val_lem))
    exact ⟨hk₀.trans (core_arithmetic_le_of_exp_lem_6 hη (by norm_num at h1; linarith)),
      log_lt_of_exp_lem hη (by norm_num at h2 ⊢; linarith)⟩

theorem combinatorics_graph_prop_lem_820 {η : ℝ} {r h₀ : ℕ} {Φ : Type} {k₀ : ℤ} (hη : 0 < η) (val_fld_128 : η ≤ 1 / 10 ^ 4)
    (hk₀ : k₀ ≤ 0) (α : CoreArithmeticStruct498 Φ (1 / 20) r h₀ × Fin (r + 1)) :
    (convexMeasureDef_310 r (coreArithmeticDef_1922 η (1 / 20) r h₀) α).ConvexMeasureSitesNs2 r k₀ (logDef_50 η) := by
  obtain ⟨ℓ, s⟩ := α
  have hf := fun k => combinatorics_graph_le_lem_1668 η (1 / 20) r h₀ ℓ k
  have hs := s.isLt
  unfold AbelianHeightsNs136.ConvexMeasureSitesNs2 convexMeasureDef_310 AbelianHeightsNs136.IsCoreArithmeticLtPred22 convexMeasureDef_848
  dsimp only
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · dsimp only
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  · split_ifs <;> simp
  · have := hf k
    split_ifs with h'
    · exfalso; omega
    · rfl
  · split_ifs at coeff_ne_zero_of_val_lem with hj
    · have hne' : coreArithmeticDef_1922 η (1 / 20) r h₀ ℓ k ≠ 0 := by omega
      obtain ⟨h1, h2⟩ := combinatorics_graph_prop_lem_1532 hη (by norm_num) (by    norm_num) ℓ k hne'
      exact ⟨hk₀.trans h1, log_lt_of_exp_lem hη (by norm_num       at h2 ⊢; linarith)⟩
    · exact absurd rfl coeff_ne_zero_of_val_lem

theorem card_le_lem_310 (Φ : Type) [Fintype Φ] (β : ℝ) (r h₀ : ℕ) :
    Fintype.card (CoreArithmeticStruct498 Φ β r h₀) ≤ Fintype.card Φ * ((convexMeasureDef_68 β r + 1) * 2 ^ h₀) := by
  rw [Fintype.card_prod]
  apply Nat.mul_le_mul_left
  have := Fintype.card_le_of_injective (fun x : CoreArithmeticStruct448 β r h₀ => x.1) (fun a b h => Subtype.ext h)
  simpa [Fintype.card_prod, Fintype.card_fin] using this


theorem card_le_lem_572 {r h₀ : ℕ} (hh : (10 : ℝ) ^ 5 ≤ 2 ^ h₀) :
    ((convexMeasureDef_68 (1 / 20) r + 1 : ℕ) : ℝ) * 2 ^ h₀ ≤ 640000 * Fintype.card (CoreArithmeticStruct448 (1 / 20) r h₀) := by
  have hR := exp_le_lem_336 r
  have h_step_hyp_16228 : ((2 ^ h₀ / 1400 : ℕ) : ℝ) * 1400 ≤ (2 : ℝ) ^ h₀ := by
    exact_mod_cast Nat.div_mul_le_self (2 ^ h₀) 1400
  let f : Fin (3 * r + 1) × Fin (2 ^ h₀ / 1400) → CoreArithmeticStruct448 (1 / 20) r h₀ := fun y =>
    ⟨(⟨y.1, by have := y.1.isLt; rw [hR]; omega⟩,
      ⟨y.2, lt_of_lt_of_le y.2.isLt (Nat.div_le_self _ _)⟩), by
      constructor
      · show ((y.1 : ℕ) : ℝ) ≤ 1 / 20 * ((convexMeasureDef_68 (1 / 20) r : ℕ) : ℝ) / 20
        rw [hR]; push_cast
        have : ((y.1 : ℕ) : ℝ) ≤ 3 * r := by exact_mod_cast Nat.lt_succ_iff.mp y.1.isLt
        linarith
      · show ((y.2 : ℕ) : ℝ) + 1 ≤ 1 / 20 * 2 ^ h₀ / 70
        have : ((y.2 : ℕ) : ℝ) + 1 ≤ ((2 ^ h₀ / 1400 : ℕ) : ℝ) := by exact_mod_cast y.2.isLt
        linarith⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 := congrArg (fun z : CoreArithmeticStruct448 (1 / 20) r h₀ => (z.1.1 : ℕ)) hab
    have h2 := congrArg (fun z : CoreArithmeticStruct448 (1 / 20) r h₀ => (z.1.2 : ℕ)) hab
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hc := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_prod, Fintype.card_fin] at hc
  have hc' : ((3 * r + 1 : ℕ) : ℝ) * ((2 ^ h₀ / 1400 : ℕ) : ℝ) ≤ Fintype.card (CoreArithmeticStruct448 (1 / 20) r h₀) := by
    exact_mod_cast hc
  have absDef_164 : 2 ^ h₀ ≤ 1400 * (2 ^ h₀ / 1400) + 1399 := by
    have := Nat.div_add_mod (2 ^ h₀) 1400
    have := Nat.mod_lt (2 ^ h₀) (show 0 < 1400 by norm_num)
    omega
  have h_lt_hyp_1252 : (2 : ℝ) ^ h₀ ≤ 1400 * ((2 ^ h₀ / 1400 : ℕ) : ℝ) + 1399 := by exact_mod_cast absDef_164
  rw [hR]
  push_cast at hc' ⊢
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hh),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * r + 1) (by linarith : (0 : ℝ) ≤ 1400 * ((2 ^ h₀ / 1400 : ℕ) : ℝ) + 1399 - 2 ^ h₀)]

theorem combinatorics_graph_eq_lem_782 {r h₀ : ℕ} (hh : (10 : ℝ) ^ 5 ≤ 2 ^ h₀) : Nonempty (CoreArithmeticStruct448 (1 / 20) r h₀) := by
  have h := card_le_lem_572 (r := r) hh
  have h0 : (0 : ℝ) < ((convexMeasureDef_68 (1 / 20) r + 1 : ℕ) : ℝ) * 2 ^ h₀ := by positivity
  have : (0 : ℝ) < Fintype.card (CoreArithmeticStruct448 (1 / 20) r h₀) := by linarith
  exact Fintype.card_pos_iff.mp (by exact_mod_cast this)

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244
