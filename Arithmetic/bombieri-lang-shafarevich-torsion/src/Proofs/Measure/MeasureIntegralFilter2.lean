module

public import Proofs.Measure.MeasureIntegrableIntegral25
public import Proofs.Measure.MeasureIntegralFilterEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

namespace aux_sym_10033.AuxNs2652
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {z : M.F} {r r' : ℕ}

theorem aux_sym_7862 (h : AuxNs2652 z r) : z.AuxNs381 r where
  low a ha := top_le_iff.1 (h.2.1.ge.trans (z.anti ha))
  high a ha := by
    refine le_bot_iff.1 ((h.1 a).le.trans ((z.anti ?_).trans h.2.2.le))
    exact_mod_cast Int.lt_ceil.2 (show ((r : ℤ) : ℝ) < a by exact_mod_cast ha)

theorem aux_lem_33218 (h : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) (hW : z.AuxNs381 r) : AuxNs2652 z r :=
  ⟨h, hW.low _ le_rfl, hW.high _ (lt_add_one _)⟩

theorem aux_sym_224 (h : AuxNs2652 z r) (le : r ≤ r') : AuxNs2652 z r' := aux_lem_33218 h.1 (h.aux_sym_7862.mono (Nat.cast_le.2 le))

theorem integral_lem_8 (h : AuxNs2652 z r) (χ : M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ a, χ (z.step a) = ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (z.step i) := by
  simpa using (aux_iff_lem_984.2 h).integral_lem_8 one_pos χ h₀ h₁ (r := r) (by simp)

theorem aux_lem_26659 {y : M.F} (hy : AuxNs2652 y r) (hz : AuxNs2652 z r') : AuxNs2652 (y ⊞₂ z) (r + r') :=
  aux_iff_lem_984.1 (Nat.cast_add (R := ℝ) r r' ▸ (aux_iff_lem_984.2 hy).box one_pos (aux_iff_lem_984.2 hz))
end aux_sym_10033.AuxNs2652

namespace aux_sym_279.AuxNs3690
variable {A : aux_sym_279} {lam : ℕ → ℕ} {c c' : ℕ} {y z : ℕ → A.M.F}

theorem aux_sym_224 (h : A.AuxNs3690 lam c y) (le : c ≤ c') : A.AuxNs3690 lam c' y :=
  fun J => ⟨(h J).1, (h J).2.aux_sym_224 (Nat.mul_le_mul_right _ le)⟩

theorem box (hy : A.AuxNs3690 lam c y) (hz : A.AuxNs3690 lam c' z) : A.AuxNs3690 lam (c + c') fun J => y J ⊞₂ z J :=
  fun J => ⟨(hy J).1.box (hz J).1, add_mul c c' (lam J) ▸ (hy J).2.aux_lem_26659 (hz J).2⟩

theorem aux_sym_192 (hy : A.AuxNs3690 lam c y) (g : ℕ → aux_sym_4202 aux_sym_247) : A.AuxNs3690 lam c fun J => A.toAuxStruct53.aux_sym_192 (g J) (y J) :=
  fun J => ⟨(hy J).1.aux_sym_192 _, fun a => congrArg ((A.act.hom (g J)).app Unit) ((hy J).2.1 a),
    (congrArg _ (hy J).2.2.1).trans (AuxStruct26.Hom.aux_eq_lem_15408 _), (congrArg _ (hy J).2.2.2).trans (AuxStruct26.Hom.aux_sym_7875 _)⟩

theorem const (A : aux_sym_279) (lam : ℕ → ℕ) : A.AuxNs3690 lam 1 fun J => aux_sym_6440.const (lam J) := fun J => by
  refine ⟨by simpa only [aux_sym_6440.aux_eq_lem_13215] using AuxNs1526.aux_sym_256.aux_sym_366 (lam J), .aux_lem_33218 (fun a => ?_) ⟨?_, ?_⟩⟩
  · have : a ≤ lam J ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ lam J := by
      rw [← Int.cast_natCast, Int.cast_le, Int.ceil_le]
    simp only [aux_sym_6440.aux_sym_7735, this]
  · exact fun a ha => aux_sym_6440.aux_eq_lem_12571 (ha.trans ((neg_nonpos.2 (by positivity)).trans (by positivity)))
  · exact fun a ha => aux_sym_6440.aux_eq_lem_3421 (by simpa using ha)

theorem aux_sym_7862 (h : A.AuxNs3690 lam c y) (J : ℕ) : ((lam J : ℝ≥0)⁻¹ • y J).AuxNs381 c := by
  refine ((h J).2.aux_sym_7862.smul _).mono ?_
  push_cast
  rw [mul_comm, mul_assoc]
  exact mul_le_of_le_one_right c.cast_nonneg mul_inv_le_one
end aux_sym_279.AuxNs3690

theorem aux_sym_6440.nnreal_eq_lem_18 {L : Type*} [aux_sym_7861 L] {n : ℕ} (hn : n ≠ 0) (y : aux_sym_6440 L) (b : ℝ) :
    ((n : ℝ≥0)⁻¹ • y).step b = y.step (b * n) := by
  rw [aux_sym_6440.aux_sym_10291 (by simpa using hn)]
  simp

end aux_sym_4249
