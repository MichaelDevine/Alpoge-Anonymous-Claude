module

public import Proofs.Measure.MeasureMatrixTendstoMem2
import Proofs.Measure.MeasurableMeasureIntegrableLt2
import Proofs.Measure.MeasureMatrixFilterMem
import Proofs.Measure.MeasureIntegrableIntegral3
import Proofs.Measure.MeasurableMeasureIntegrable37

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

variable {N : Type} [AuxClass N] [DecidableEq N] {Q : aux_sym_1917 N → Prop} {J f : auxDef_6965 N} {Δ : ℕ → auxDef_6965 N}

namespace AuxNs5217
variable (R : AuxNs5217 Q f)
variable (hQ : AuxNs3830 Q) (hf : AuxNs263 Q f) (hp : finsetDef_222 Q f) {x : aux_sym_1917 N}
include hQ hf hp
theorem integrable_integral_le_lem_5 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 N ρ κ) (hs : s.AuxNs91 Q) :
    Integrable (fun b => R.T.aux_sym_332 (R.T.aux_decl_279 (R.aux_sym_8456 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) ∧
    ∀ φ ξ : ℝ, 0 < φ → 0 < ξ →
      Integrable (fun b => R.T.aux_sym_3447 (R.aux_sym_8456 s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0) ∧
      ξ * (∫ b, (R.T.aux_sym_3447 (R.aux_sym_8456 s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) -
        Fintype.card ρ * φ ≤ f (s.aux_sym_226 ξ) ∧
      f (s.aux_sym_226 ξ) ≤ ξ * ∫ b, (R.T.aux_sym_332 (R.T.aux_decl_279 (R.aux_sym_8456 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  refine ⟨R.integrable_card_lt_lem_2 hQ hf hp hs, fun φ ξ hφ hξ => ⟨R.integrable_card_lt_lem_3 hQ hf hp hs hφ, ?_⟩⟩
  have hs' : (s.aux_sym_226 ξ).AuxNs91 Q := ⟨fun i => hQ.scale (hs.1 i) hξ, hs.2⟩
  have rescale : ∀ g : R.T.Sub ρ → ℝ,
      ∫ b, (g (R.aux_sym_8456 (s.aux_sym_226 ξ) b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) =
        ξ * ∫ b, (g (R.aux_sym_8456 s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := fun g => by
    have e := Measure.integral_comp_div (fun b => g (R.aux_sym_8456 s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) ξ
    simpa only [R.aux_eq_lem_10876 hQ hf hp hs hξ, div_lt_iff₀ hξ, zero_mul, abs_of_pos hξ, smul_eq_mul] using e
  exact ⟨rescale (fun S => R.T.aux_sym_3447 S φ / φ) ▸ R.integral_card_le_lem_2 hQ hf hp hs' hφ,
    rescale (fun S => R.T.aux_sym_332 (R.T.aux_decl_279 S)) ▸ R.integral_card_le_lem hQ hf hp hs'⟩
end AuxNs5217

namespace AuxNs5217
variable (R : AuxNs5217 Q J) (hQ : AuxNs3830 Q) (h : AuxNs6188 Q J Δ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {s : aux_sym_10109 N ρ κ} {x : aux_sym_1917 N}
include hQ h

private theorem aux_lem_7263 (hs : s.AuxNs91 Q) (b : ℝ) : R.T.AuxNs94 (R.aux_sym_8456 s b) := by
  have ho := R.aux_le_lem_2694 hQ h.aux_sym_8186 h.pair hs b
  refine (aux_sym_223.aux_iff_lem_1072 (R.aux_mem_lem_1208 hQ h.aux_sym_8186 h.pair hs b) ho).2 fun c hc => ?_
  rcases hc.eq_or_lt with rfl | hc
  · rw [aux_sym_223.aux_sym_3447, aux_sym_223.aux_eq_lem_845 aux_sym_223.aux_mem_lem_2553, R.T.aux_sym_7315 ho, ENNReal.toReal_zero, zero_mul]
  have e := R.of_matrix_lem_10 hQ h.aux_sym_8186 h.pair (fun p : {x // Q x} => p.1) (fun p => p.1.aux_sym_226 c) (fun p => p.2)
    (fun p => hQ.scale p.2 hc) ⟨⟨_, hQ.zero⟩, rfl, aux_sym_1917.aux_eq_lem_12311 hc⟩ c hc
    (fun v a ξ β hξ aux_sym_6589 => by
      rw [← h.scale ⟨v, fun i => (a i).1.aux_sym_226 (ξ i), β⟩ c hc ⟨fun i => hQ.scale (a i).2 (hξ i), aux_sym_6589⟩]
      simp only [aux_sym_10109.aux_sym_226, aux_sym_1917.aux_eq_lem_7332, mul_comm c (ξ _)])
    s.v (fun i => ⟨s.x i, hs.1 i⟩) (fun i => b - s.β i) zero_le_one
  simp only [R.aux_eq_lem_13805 hQ h.aux_sym_8186 h.pair (hs.1 _) hc, mul_one] at e
  exact e

private theorem integral_card_lt_lem (hs : s.AuxNs91 Q) :
    J s = ∫ b, (R.T.aux_sym_332 (R.aux_sym_8456 s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have aux_sym_5639 := fun ξ hξ => ((R.integrable_integral_le_lem_5 hQ h.aux_sym_8186 h.pair s hs).2 1 ξ one_pos hξ).2
  simp only [AuxNs3845.aux_eq_lem_819 (R.aux_lem_7263 hQ h hs _), div_one] at aux_sym_5639
  refine le_antisymm ?_ (AuxNs1079.aux_le_lem_7346 fun ξ hξ => (aux_sym_5639 ξ hξ).1.trans (h.scale s ξ hξ hs).le)
  simpa only [h.scale s 1 one_pos hs, one_mul] using (aux_sym_5639 1 one_pos).2

variable (r : R.T.aux_sym_5890 ℚ)

private theorem aux_lem_26916 (hx : Q x) : AuxNs639 (L := r.M.Sub Unit) fun b => r.ρ (R.aux_sym_7026 x b) := by
  have aux_sym_8596 : Measurable fun z : ℝ => x.norm * z := by fun_prop
  refine AuxNs6650.of_measure_lem_2 (fun _ _ le => r.ρ.mono (R.aux_lem_6630 hQ h.aux_sym_8186 h.pair hx le))
    ((ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z) ?_ (fun b => ?_) ?_
  · exact (memLp_map_measure_iff (by fun_prop) aux_sym_8596.aemeasurable).2
      ((ProbabilityTheory.memLp_id_gaussianReal 2).const_mul _)
  · obtain ⟨pure, rk⟩ := R.aux_lem_23654 hQ h.aux_sym_8186 h.pair hx b
    rw [aux_sym_3844.aux_eq_lem_4150, r.fld_1942 _ pure.1 pure.2.1, rk, map_measureReal_apply aux_sym_8596 measurableSet_Ici]
    rfl
  · rw [aux_sym_3844.aux_sym_10508, r.mass, map_measureReal_apply aux_sym_8596 .univ, Set.preimage_univ, probReal_univ]

end AuxNs5217

theorem AuxNs5217.aux_lem_93 (R : AuxNs5217 Q J) (hQ : AuxNs3830 Q) (h : AuxNs6188 Q J Δ) :
    ∃ (M : aux_sym_3844.{0} ℚ) (F : aux_sym_1917 N → M.F), aux_sym_96 Q J M F := by
  classical
  obtain ⟨r⟩ := R.T.aux_nonempty_lem_6 (R.aux_decl_632 hQ h)
  let F : aux_sym_1917 N → r.M.F := fun x => if hx : Q x then aux_sym_6440.aux_decl_157 _ (R.aux_lem_26916 hQ h r hx) else 0
  have step : ∀ {x}, Q x → ∀ b, (F x).step b = r.ρ (R.aux_sym_7026 x b) := fun hx b => by simp only [F, dite_eq_left hx]
  refine ⟨r.M, F, r.mass, aux_sym_6440.ext (funext fun b => ?_), fun s hs => ?_⟩
  · rw [step hQ.zero, R.aux_lem_24775 hQ h.aux_sym_8186 h.pair, aux_sym_6440.aux_sym_8603]
    split_ifs
    · rw [← AuxStruct26.Sub.aux_eq_lem_16223 R.T.o, r.aux_eq_lem_8404]
    · exact aux_sym_7861.aux_eq_lem_16269 ((r.fld_1942 _ aux_sym_223.aux_lem_25738.1.1 bot_le).trans aux_sym_223.aux_lem_25738.2).le
  · have pure := fun i b => (R.aux_lem_23654 hQ h.aux_sym_8186 h.pair (hs.1 i) b).1
    rw [aux_eq_lem_11755, aux_sym_1282, R.integral_card_lt_lem hQ h hs]
    refine integral_congr_ae (.of_forall fun b => ?_)
    simp only [matrixCardDef_6, eq_of_matrix_lem_784, step (hs.1 _)]
    rw [← r.eq_of_matrix_lem_680 _ fun i => ⟨(pure i _).1, (pure i _).2.1⟩,
      ← r.fld_1942 _ (R.aux_mem_lem_1208 hQ h.aux_sym_8186 h.pair hs b) (R.aux_le_lem_2694 hQ h.aux_sym_8186 h.pair hs b)]
    rfl
theorem AuxNs6188.aux_lem_93 (hQ : AuxNs3830 Q) (h : AuxNs6188 Q J Δ) :
    ∃ (M : aux_sym_3844.{0} ℚ) (F : aux_sym_1917 N → M.F), aux_sym_96 Q J M F ∧
      ∀ (ι : Type) [Fintype ι], M.aux_sym_995 (aux_decl_694 Q F) ι = Set.univ :=
  let ⟨R⟩ := aux_nonempty_lem_80 hQ h h.aux_sym_234
  let ⟨_, _, r⟩ := R.aux_lem_93 hQ h
  r.aux_lem_7490 hQ h

end aux_sym_4249
