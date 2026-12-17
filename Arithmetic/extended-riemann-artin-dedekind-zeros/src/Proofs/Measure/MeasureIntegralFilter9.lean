module

public import Proofs.Measure.MeasureIntegrableIntegralLe53
public import Proofs.Measure.MeasureIntegralFilterMem

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

namespace aux_sym_10033.AuxNs2652
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {z : M.F} {r r' : ℕ}

theorem aux_sym_7862 (h : AuxNs2652 z r) : z.AuxNs381 r where
  low a ha := top_unique (h.2.1.ge.trans (z.anti ha))
  high a ha := by
    have : (r : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    rw [h.1 a]
    exact bot_unique ((z.anti (by exact_mod_cast this)).trans h.2.2.le)
theorem aux_lem_33218 (h : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) (hW : z.AuxNs381 r) : AuxNs2652 z r :=
  ⟨h, hW.low _ le_rfl, hW.high _ (by linarith)⟩
theorem aux_sym_224 (h : AuxNs2652 z r) (le : r ≤ r') : AuxNs2652 z r' :=
  h.mono le
theorem integral_lem_8 (h : AuxNs2652 z r) (χ : M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ a, χ (z.step a) = ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (z.step i) := by
  have hW := h.aux_sym_7862
  simpa using integral_finset_eq_lem_2 (f := fun a => χ (z.step a)) one_pos (r := r)
    (fun a => by simp [← h.1 a]) (fun a ha => by simp [hW.low a (by simpa using ha), h₁])
    fun a ha => by simp [hW.high a (by simpa using ha), h₀]
theorem aux_lem_26659 {y : M.F} (hy : AuxNs2652 y r) (hz : AuxNs2652 z r') : AuxNs2652 (y ⊞₂ z) (r + r') :=
  hy.box hz
end aux_sym_10033.AuxNs2652

namespace aux_sym_279.AuxNs3690
variable {A : aux_sym_279} {lam : ℕ → ℕ} {c c' : ℕ} {y z : ℕ → A.M.F}

theorem aux_sym_224 (h : A.AuxNs3690 lam c y) (le : c ≤ c') : A.AuxNs3690 lam c' y :=
  fun J => ⟨(h J).1, (h J).2.aux_sym_224 (by gcongr)⟩
theorem box (hy : A.AuxNs3690 lam c y) (hz : A.AuxNs3690 lam c' z) :
    A.AuxNs3690 lam (c + c') fun J => y J ⊞₂ z J :=
  fun J => ⟨(hy J).1.box (hz J).1, by rw [add_mul]; exact (hy J).2.aux_lem_26659 (hz J).2⟩
private theorem aux_lem_1490 {w : A.M.F} {r : ℕ} (h : aux_sym_10033.AuxNs2652 w r) (g : aux_sym_4202 aux_sym_247) :
    aux_sym_10033.AuxNs2652 (A.toAuxStruct53.aux_sym_192 g w) r := by
  have e b := congrArg (aux_sym_6440.step · b) (A.toAuxStruct53.aux_sym_4690 g)
  refine ⟨fun a => by simp only [AuxStruct53.aux_sym_4406, ← h.1 a], ?_, ?_⟩
  · simpa [AuxStruct53.aux_sym_4406, aux_sym_6440.aux_sym_8603, h.2.1] using e 0
  · simpa [AuxStruct53.aux_sym_4406, aux_sym_6440.aux_sym_8603, h.2.2] using e 1
theorem aux_sym_192 (hy : A.AuxNs3690 lam c y) (g : ℕ → aux_sym_4202 aux_sym_247) :
    A.AuxNs3690 lam c fun J => A.toAuxStruct53.aux_sym_192 (g J) (y J) :=
  fun J => ⟨(hy J).1.aux_sym_192 _, aux_lem_1490 (hy J).2 _⟩
theorem const (A : aux_sym_279) (lam : ℕ → ℕ) : A.AuxNs3690 lam 1 fun J => aux_sym_6440.const (lam J) := fun J =>
  ⟨by simpa [aux_sym_6440.aux_eq_lem_13215] using AuxNs1526.aux_sym_256.aux_sym_366 (A := A) (lam J : ℝ),
    by simpa [aux_sym_6440.aux_eq_lem_13215] using aux_sym_10033.AuxNs2652.aux_sym_256.aux_sym_366 (lam J : ℤ)⟩
theorem aux_sym_7862 (h : A.AuxNs3690 lam c y) (J : ℕ) : ((lam J : ℝ≥0)⁻¹ • y J).AuxNs381 c := by
  refine ((h J).2.aux_sym_7862.smul _).mono ?_
  rcases eq_or_ne (lam J : ℝ) 0 with h0 | h0 <;> simp [h0, mul_comm (c : ℝ)]
end aux_sym_279.AuxNs3690

theorem aux_sym_6440.nnreal_eq_lem_18 {L : Type*} [aux_sym_7861 L] {n : ℕ} (hn : n ≠ 0) (y : aux_sym_6440 L) (b : ℝ) :
    ((n : ℝ≥0)⁻¹ • y).step b = y.step (b * n) := by
  simp [aux_sym_6440.aux_sym_10291, hn]
end aux_sym_4249
