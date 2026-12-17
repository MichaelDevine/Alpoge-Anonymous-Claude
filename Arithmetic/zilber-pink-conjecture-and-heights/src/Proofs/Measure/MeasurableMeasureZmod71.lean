module
public import Proofs.Measure.MeasurableMeasureZmod53

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.Order
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem of_measurable_nnreal_lem_3 {f : ℝ → ℝ≥0} (hf : Measurable f) (hb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) : aux_sym_8188 p (aux_sym_9833.aux_sym_23 p f) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨⟨measurable_lem_153 hf, ⟨B, ?_⟩⟩, fun μ hμ => by simp [aux_eq_lem_14884, hμ]⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (aux_sym_10251 f μ).trans (hB μ)

theorem aux_lem_15404 {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) : AuxNs5949 n (auxDef_5939 n (a 0)) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold auxDef_5939; split_ifs
    · exact ha.1 0
    · exact measurable_const
  · unfold auxDef_5939; split_ifs
    · exact hB 0 μ
    · exact zero_le
  · unfold auxDef_5939; split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · unfold auxDef_5939; simp [show ¬ m < n by omega]

theorem zmod_lem_73 {v w : ZMod p} (h : v ≠ w) : IsUnit ((w.val : ZMod (p ^ n)) - (v.val : ZMod (p ^ n))) := by
  have hp := (Fact.out : p.Prime)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact isUnit_of_subsingleton _
  · set x : ZMod (p ^ n) := (w.val : ZMod (p ^ n)) - (v.val : ZMod (p ^ n)) with hx
    have h_step_5657 : ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p) x = w - v := by
      rw [hx, map_sub, map_natCast, map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have aux_sym_1515 : ((x.val : ℕ) : ZMod p) = w - v := by
      rw [← h_step_5657, ZMod.castHom_apply, ZMod.cast_eq_val]
    have hnd : ¬ p ∣ x.val := fun hd =>
      (sub_ne_zero.2 h.symm) (by rw [← aux_sym_1515]; exact (ZMod.natCast_eq_zero_iff _ _).2 hd)
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right n ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd).symm

theorem zmod_eq_lem_89 {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} {v w : OnePoint (ZMod p)} (hvw : v ≠ w) :
    ∃ (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)),
      aux_sym_4010 E₁ E₂ w = fun ω => β * aux_sym_8286 E₁ E₂ v ω + χ * aux_sym_4010 E₁ E₂ v ω := by
  rcases v with _ | v <;> rcases w with _ | w
  · exact absurd rfl hvw
  · exact ⟨1, (w.val : ZMod (p ^ n)), by funext ω; simp [aux_sym_4010, aux_sym_8286]⟩
  · exact ⟨1, 0, by funext ω; simp [aux_sym_4010, aux_sym_8286]⟩
  · have aux_sym_8036 : v ≠ w := fun h => hvw (h ▸ rfl)
    refine ⟨(zmod_lem_73 (n := n) aux_sym_8036).unit, 1, ?_⟩
    funext ω
    simp only [aux_sym_4010, aux_sym_8286, IsUnit.unit_spec]
    ring

end aux_sym_9833.Cone.Order
