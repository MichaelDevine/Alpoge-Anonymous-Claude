module

public import Proofs.Measure.MeasurePolyTendstoExists2
import Proofs.Topology.TendstoNhdsFilterLe24

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}

namespace aux_sym_8690
theorem aux_le_lem_5564 (s : OnePoint K) (z : M.F) : ∃ c : aux_sym_8690 Λ M → ℝ,
    (∀ f 𝔟 h, c (gen Λ f 𝔟 h) = 𝔟.auxDef_6051 Λ f s z) ∧
      ∀ x y, c x - c y ≤ aux_sym_2804 z * √(AuxStruct315.aux_decl_247 x y) :=
  AuxNs2858.aux_exists_lem_168 s z
def aux_sym_281 (s : OnePoint K) (z : M.F) : aux_sym_8690 Λ M → ℝ := (aux_le_lem_5564 s z).choose
theorem aux_eq_lem_3269 (s : OnePoint K) (z : M.F) (f : ℕ) (𝔟 : AuxNs4727 M) (h : 𝔟.AuxNs586) :
    aux_sym_281 s z (gen Λ f 𝔟 h) = 𝔟.auxDef_6051 Λ f s z :=
  (aux_le_lem_5564 s z).choose_spec.1 ..
theorem aux_le_lem_2807 (s : OnePoint K) (z : M.F) (x y : aux_sym_8690 Λ M) :
    aux_sym_281 s z x - aux_sym_281 s z y ≤ aux_sym_2804 z * √(AuxStruct315.aux_decl_247 x y) :=
  (aux_le_lem_5564 s z).choose_spec.2 ..
private theorem aux_lem_31846 (s) (z : M.F) : AuxNs2858.AuxNs2247 s z (aux_sym_281 (Λ := Λ) s z) :=
  (aux_le_lem_5564 s z).choose_spec
theorem ennreal_le_lem_5 (f : ℕ) (𝔟 : AuxNs4727 M) (h : 𝔟.AuxNs586) :
    aux_sym_92 (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.aux_sym_92 / Λ.Q f) :=
  AuxNs2858.ennreal_le_lem_5 ..
theorem aux_sym_6204 (S : M.Sub Unit) : aux_sym_92 (aux_sym_2745 Λ S) = 0 := nonpos_iff_eq_zero.1 <| by
  rw [AuxNs2858.aux_eq_lem_1703]
  exact (AuxNs2858.ennreal_le_lem_5 ..).trans (by simp [(AuxNs4727.aux_eq_zero_lem_212 S).2])
theorem aux_sym_10317 (x : ℕ → aux_sym_8690 Λ M) (y : aux_sym_8690 Λ M) (c : ℝ≥0∞)
    (h : Tendsto (fun i => AuxStruct315.aux_decl_247 (x i) y) atTop (𝓝 0))
    (hc : ∀ i, aux_sym_92 (x i) ≤ c) : aux_sym_92 y ≤ c :=
  AuxNs2858.aux_sym_10317 _ _ _ h hc
theorem aux_lem_14106 (x : aux_sym_8690 Λ M) (h : aux_sym_92 x ≠ ∞) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ 𝔟, aux_sym_7087 Λ x.1 f 𝔟 ε ∧ 𝔟.aux_sym_92 / Λ.Q f ≤ (aux_sym_92 x).toReal + ε := by
  obtain ⟨g, ⟨𝔠, hc, hd, hq⟩, hg⟩ :=
    ((AuxNs2858.aux_lem_14106 x h hε).and (eventually_ge_atTop f₀)).exists
  exact ⟨g, hg, 𝔠, (AuxNs2858.aux_iff_lem_1611 hc).2 hd, hq⟩
theorem aux_le_lem_3440 (x y : aux_sym_8690 Λ M) : aux_sym_92 (x ⊔ y) + aux_sym_92 (x ⊓ y) ≤ aux_sym_92 x + aux_sym_92 y :=
  AuxNs2858.aux_le_lem_3440 ..
theorem drop (x y : aux_sym_8690 (AuxNs1460.aux_sym_62 K) M) (T : Finset (OnePoint K)) :
    aux_sym_92 (x ⊔ y) + aux_sym_92 (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤
      aux_sym_92 x + aux_sym_92 y :=
  AuxNs2858.drop ..
theorem aux_eq_lem_1582 (s : OnePoint K) (z : M.F) (S : M.Sub Unit) :
    aux_sym_281 s z (aux_sym_2745 Λ S) = aux_sym_6129 (aux_sym_6440.aux_sym_294 S) z :=
  (aux_lem_31846 s z).aux_sym_2745 S
theorem aux_lem_6402 (s : OnePoint K) (x : aux_sym_8690 Λ M) : aux_sym_281 s (0 : M.F) x = 0 :=
  (aux_lem_31846 s 0).aux_sym_256 x
theorem aux_eq_lem_2751 (s : OnePoint K) (z : M.F) (a : ℝ) (x : aux_sym_8690 Λ M) :
    aux_sym_281 s (z.aux_sym_366 a) x = aux_sym_281 s z x + a * val x :=
  (aux_lem_31846 s z).aux_sym_366 (aux_lem_31846 s (z.aux_sym_366 a)) x
theorem aux_le_lem_5452 (s : OnePoint K) {x y : aux_sym_8690 Λ M} (h : y ≤ x) {z z' : M.F}
    (hz : ∀ a, z.step a ≤ z'.step a) :
    aux_sym_281 s z x - aux_sym_281 s z y ≤ aux_sym_281 s z' x - aux_sym_281 s z' y :=
  (aux_lem_31846 s z).aux_lem_30095 (aux_lem_31846 s z') h hz
theorem aux_eq_lem_7861 (s : OnePoint K) {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤)
    (h₁ : ∀ b > a + 1, z.step b = ⊥)
    (x : aux_sym_8690 (AuxNs1460.aux_sym_62 K) M) : aux_sym_281 s z x = aux_sym_6129 (aux_sym_6440.aux_sym_294 (x.1 s)) z :=
  (aux_lem_31846 s z).aux_decl_97 h₀ h₁ x
end aux_sym_8690
end aux_sym_10033
end aux_sym_4249
