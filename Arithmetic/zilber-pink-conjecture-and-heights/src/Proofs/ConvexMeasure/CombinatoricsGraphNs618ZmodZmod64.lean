module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree
namespace ConvexMeasureNs540
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 MeasureTheory

variable (P Ω : ℕ) {q D : ℕ}

def zmodZmodDef_64 (a : ZMod q) : ℕ := a.val % Ω / P

def zmodZmodDef_244 (a : ZMod q) (b : ZMod D) : ZMod q := a - ((P * b.val : ℕ) : ZMod q)

def zmodZmodDef_110 (a : ZMod q) (b : ZMod D) : ZMod D := b - ((zmodZmodDef_64 P Ω a : ℕ) : ZMod D)

def abelianHeightsDef_4 (a : ZMod q) (b : ZMod D) : ℕ := P * (zmodZmodDef_110 P Ω a b).val / Ω

def zmodZmodDef_160 (a : ZMod q) (b : ZMod D) : ZMod D := b + ((zmodZmodDef_64 P Ω (zmodZmodDef_244 P a b) : ℕ) : ZMod D)

def CoreArithmeticNs3170 (a : ZMod q) (b : ZMod D) : Prop :=
  P * b.val ≤ a.val ∧ zmodZmodDef_64 P Ω a ≤ b.val ∧ P ≤ P * (zmodZmodDef_110 P Ω a b).val % Ω ∧
    b.val + zmodZmodDef_64 P Ω (zmodZmodDef_244 P a b) < D

def polynomial_rings_prop_of_has_deriv_lem (c : ZMod q × ℕ) : ZMod P × ℕ × ZMod D :=
  ((c.1.val : ZMod P), c.1.val / Ω - 1 - c.2,
    (((c.1.val - (c.1.val / Ω - 1 - c.2) * Ω) / P : ℕ) : ZMod D))

def abs_le_of_sum_lem (c : ZMod P × ℕ × ZMod D) : ℕ :=
  c.2.1 * Ω + (c.1 - ((c.2.1 * Ω : ℕ) : ZMod P)).val + P * c.2.2.val

def deriv_coeff_eq_zero_of_diff_has_deriv_lem (c : ZMod P × ℕ × ZMod D) : ZMod q × ℕ :=
  ((abs_le_of_sum_lem P Ω c : ZMod q), abs_le_of_sum_lem P Ω c / Ω - 1 - c.2.1)

theorem convex_measure_le_lem_1376 {n y : ℕ} (hP : 0 < P) (h_step_hyp_61992 : 0 < Ω) (ha : P * y ≤ n) (hb : n % Ω / P ≤ y)
    (hd : P ≤ P * (y - n % Ω / P) % Ω) :
    (n - P * y) / Ω = n / Ω - 1 - P * (y - n % Ω / P) / Ω ∧ P * (y - n % Ω / P) / Ω + 1 ≤ n / Ω := by
  have PolynomialRingsNs1186 := Nat.div_add_mod n Ω
  have MatrixLinearNs1124 := Nat.div_add_mod (n % Ω) P
  have PolynomialRingsNs2176 : n % Ω % P < P := Nat.mod_lt _ hP
  have PolynomialRingsNs692 := Nat.div_add_mod (P * (y - n % Ω / P)) Ω
  have PolynomialRingsNs1472 : P * (y - n % Ω / P) % Ω < Ω := Nat.mod_lt _ h_step_hyp_61992
  have CoreArithmeticNs2980 : P * (y - n % Ω / P) + P * (n % Ω / P) = P * y := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hb]
  have hCA : Ω * (P * (y - n % Ω / P) / Ω) < Ω * (n / Ω) := by omega
  have h_eq_hyp_6434 := Nat.lt_of_mul_lt_mul_left hCA
  refine ⟨?_, by omega⟩
  obtain ⟨V, hV⟩ : ∃ V, V = n / Ω - 1 - P * (y - n % Ω / P) / Ω := ⟨_, rfl⟩
  have hA : n / Ω = V + P * (y - n % Ω / P) / Ω + 1 := by omega
  have h_mem_hyp_4028 : Ω * (n / Ω) = Ω * V + Ω * (P * (y - n % Ω / P) / Ω) + Ω := by rw [hA]; ring
  rw [← hV]
  have h1 : (n - P * y - Ω * V) + Ω * V = n - P * y := by omega
  have h2 : n - P * y - Ω * V < Ω := by omega
  exact ((Nat.div_mod_unique h_step_hyp_61992).2 ⟨h1, h2⟩).1

theorem zmod_eq_lem_476 [NeZero q] [NeZero D] (hP : 0 < P) (h_step_hyp_61992 : 0 < Ω) {a : ZMod q} {b : ZMod D}
    (h : CoreArithmeticNs3170 P Ω a b) :
    polynomial_rings_prop_of_has_deriv_lem P Ω (a, abelianHeightsDef_4 P Ω a b) = (((zmodZmodDef_244 P a b).val : ZMod P), (zmodZmodDef_244 P a b).val / Ω, zmodZmodDef_160 P Ω a b) ∧
      deriv_coeff_eq_zero_of_diff_has_deriv_lem P Ω (((zmodZmodDef_244 P a b).val : ZMod P), (zmodZmodDef_244 P a b).val / Ω, zmodZmodDef_160 P Ω a b) = (a, abelianHeightsDef_4 P Ω a b) := by
  obtain ⟨ha, hb, hd, hc⟩ := h
  have hb' : a.val % Ω / P ≤ b.val := hb
  have hx : (zmodZmodDef_244 P a b).val = a.val - P * b.val := by
    have h1 : zmodZmodDef_244 P a b = ((a.val - P * b.val : ℕ) : ZMod q) := by
      unfold zmodZmodDef_244
      rw [Nat.cast_sub ha, ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt a))]
  have polynomial_rings_le_lem_1006 : (zmodZmodDef_110 P Ω a b).val = b.val - a.val % Ω / P := by
    have h1 : zmodZmodDef_110 P Ω a b = ((b.val - a.val % Ω / P : ℕ) : ZMod D) := by
      unfold zmodZmodDef_110 zmodZmodDef_64
      rw [Nat.cast_sub hb', ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt b))]
  have hs : zmodZmodDef_64 P Ω (zmodZmodDef_244 P a b) = (a.val - P * b.val) % Ω / P := by
    unfold zmodZmodDef_64
    rw [hx]
  have hny : (zmodZmodDef_160 P Ω a b).val = b.val + (a.val - P * b.val) % Ω / P := by
    have hc' : b.val + (a.val - P * b.val) % Ω / P < D := by rw [← hs]; exact hc
    have h1 : zmodZmodDef_160 P Ω a b = ((b.val + (a.val - P * b.val) % Ω / P : ℕ) : ZMod D) := by
      unfold zmodZmodDef_160
      rw [hs, Nat.cast_add, ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt hc']
  have hcell : abelianHeightsDef_4 P Ω a b = P * (b.val - a.val % Ω / P) / Ω := by
    unfold abelianHeightsDef_4
    rw [polynomial_rings_le_lem_1006]
  have hd' : P ≤ P * (b.val - a.val % Ω / P) % Ω := by rw [← polynomial_rings_le_lem_1006]; exact hd
  obtain ⟨hV, hCA⟩ := convex_measure_le_lem_1376 P Ω hP h_step_hyp_61992 ha hb' hd'
  rw [hcell]
  rw [hx]
  generalize hxv : a.val - P * b.val = convexMeasureDef_152 at hV hny hs
  have ArtinGaloisNs934 : a.val = convexMeasureDef_152 + P * b.val := by omega
  have MatrixLinearNs2844 := Nat.div_add_mod convexMeasureDef_152 Ω
  have PolynomialRingsNs556 := Nat.div_add_mod (convexMeasureDef_152 % Ω) P
  have MatrixLinearNs2768 : convexMeasureDef_152 % Ω % P < P := Nat.mod_lt _ hP
  generalize hC : P * (b.val - a.val % Ω / P) / Ω = C at hV hCA
  refine ⟨?_, ?_⟩
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show ((a.val : ℕ) : ZMod P) = ((convexMeasureDef_152 : ℕ) : ZMod P)
      rw [ArtinGaloisNs934, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    · show a.val / Ω - 1 - C = convexMeasureDef_152 / Ω
      exact hV.symm
    · show (((a.val - (a.val / Ω - 1 - C) * Ω) / P : ℕ) : ZMod D) = zmodZmodDef_160 P Ω a b
      have zmodDef_306 : a.val - convexMeasureDef_152 / Ω * Ω = convexMeasureDef_152 % Ω % P + P * (convexMeasureDef_152 % Ω / P + b.val) := by
        have hmul : P * (convexMeasureDef_152 % Ω / P + b.val) = P * (convexMeasureDef_152 % Ω / P) + P * b.val := Nat.mul_add _ _ _
        have hcomm : convexMeasureDef_152 / Ω * Ω = Ω * (convexMeasureDef_152 / Ω) := Nat.mul_comm _ _
        omega
      rw [← hV, zmodDef_306, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt MatrixLinearNs2768, Nat.zero_add]
      unfold zmodZmodDef_160
      rw [hs, Nat.cast_add, ZMod.natCast_zmod_val, add_comm]
  · have hsub : convexMeasureDef_152 - convexMeasureDef_152 / Ω * Ω = convexMeasureDef_152 % Ω := by
      have hcomm : convexMeasureDef_152 / Ω * Ω = Ω * (convexMeasureDef_152 / Ω) := Nat.mul_comm _ _
      omega
    have hle : convexMeasureDef_152 / Ω * Ω ≤ convexMeasureDef_152 := Nat.div_mul_le_self convexMeasureDef_152 Ω
    have hw : (((convexMeasureDef_152 : ℕ) : ZMod P) - ((convexMeasureDef_152 / Ω * Ω : ℕ) : ZMod P)).val = convexMeasureDef_152 % Ω % P := by
      rw [← Nat.cast_sub hle, hsub, ZMod.val_natCast]
    have h_step_hyp_16948 : abs_le_of_sum_lem P Ω (((convexMeasureDef_152 : ℕ) : ZMod P), convexMeasureDef_152 / Ω, zmodZmodDef_160 P Ω a b) = a.val := by
      unfold abs_le_of_sum_lem
      simp only
      rw [hw, hny]
      have hmul : P * (b.val + convexMeasureDef_152 % Ω / P) = P * b.val + P * (convexMeasureDef_152 % Ω / P) := Nat.mul_add _ _ _
      have hcomm : convexMeasureDef_152 / Ω * Ω = Ω * (convexMeasureDef_152 / Ω) := Nat.mul_comm _ _
      omega
    unfold deriv_coeff_eq_zero_of_diff_has_deriv_lem
    rw [h_step_hyp_16948, ZMod.natCast_zmod_val]
    refine Prod.ext rfl ?_
    show a.val / Ω - 1 - convexMeasureDef_152 / Ω = C
    omega

theorem convex_measure_le_lem_3416 {A B : towerBound → Prop} (h : ∀ ω, A ω → B ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B := by
  unfold card_abs_prod_le_lem
  exact measureReal_mono (fun ω hω => h ω hω)

theorem convex_measure_ne_lem_36 (A B : towerBound → Prop) : card_abs_prod_le_lem (fun ω => A ω ∨ B ω) ≤ card_abs_prod_le_lem A + card_abs_prod_le_lem B := by
  unfold card_abs_prod_le_lem
  rw [Set.setOf_or]
  exact measureReal_union_le _ _

theorem card_le_lem_816 {Γ : Type} [Fintype Γ] {E : towerBound → Γ} (hE : MatrixLinearNs1134 E) (p : Γ → Prop) (N : ℕ)
    (h : ∀ [DecidablePred p], (Finset.univ.filter p).card ≤ N) :
    card_abs_prod_le_lem (fun ω => p (E ω)) ≤ (N : ℝ) / Fintype.card Γ := by
  classical
  rw [CombinatoricsGraphNs104.convex_measure_eq_lem_1192 hE p]
  unfold ComplexAnalyticNs196.card_abs_prod_le_lem
  gcongr
  exact_mod_cast (@h _)

end ConvexMeasureNs540
end AnalyticZeroFree
