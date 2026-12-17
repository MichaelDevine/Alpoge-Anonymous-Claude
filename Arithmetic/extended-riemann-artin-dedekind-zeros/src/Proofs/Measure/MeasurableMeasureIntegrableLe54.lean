module
public import Proofs.Measure.MeasureMatrixTendstoMem4
import Proofs.Measure.MeasureIntegrableIntegralLt8
import Proofs.Measure.MeasureMatrixSubmoduleMem
import Proofs.Measure.MeasureIntegrableIntegral57
import Proofs.Measure.MeasurableMeasureIntegrable134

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
  refine ⟨R.integrable_card_lt_lem_2 hQ hf hp hs, fun φ ξ hφ hξ => ?_⟩
  have h_step_38157 : (s.aux_sym_226 ξ).AuxNs91 Q := ⟨fun i => hQ.scale (hs.1 i) hξ, hs.2⟩
  have sub : ∀ g : ℝ → ℝ, ∫ b, g (b / ξ) = ξ * ∫ b, g b := fun g => by
    simpa [abs_of_pos hξ] using Measure.integral_comp_div g ξ
  have lo := R.integral_card_le_lem_2 hQ hf hp h_step_38157 hφ
  have up := R.integral_card_le_lem hQ hf hp h_step_38157
  simp only [R.aux_eq_lem_10876 hQ hf hp hs hξ, ← sub, div_lt_iff₀ hξ, zero_mul] at lo up ⊢
  exact ⟨R.integrable_card_lt_lem_3 hQ hf hp hs hφ, lo, up⟩
end AuxNs5217

namespace AuxNs5217
variable (R : AuxNs5217 Q J) (hQ : AuxNs3830 Q) (h : AuxNs6188 Q J Δ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {s : aux_sym_10109 N ρ κ} {x : aux_sym_1917 N}
include hQ h
variable (r : R.T.aux_sym_5890 ℚ)

private theorem aux_lem_7263 (hs : s.AuxNs91 Q) (b : ℝ) : R.T.AuxNs94 (R.aux_sym_8456 s b) := by
  have hf := h.aux_sym_8186
  have hp := h.pair
  have hx : ∀ o : Option κ, Q (o.elim aux_sym_1917.aux_sym_256 s.x) := fun o => by cases o <;> simp [hQ.zero,
      hs.1]
  have hom : ∀ c, 0 < c → ∀ φ, 0 ≤ φ → R.T.aux_sym_3447 (R.aux_sym_8456 s b) (c * φ) = c * R.T.aux_sym_3447 (R.aux_sym_8456 s b) φ :=
    fun c hc φ hφ => by
    have e := R.of_matrix_lem_10 hQ hf hp (fun o => o.elim aux_sym_1917.aux_sym_256 s.x)
      (fun o => (o.elim aux_sym_1917.aux_sym_256 s.x).aux_sym_226 c) hx (fun o => hQ.scale (hx o) hc)
      ⟨none, rfl, aux_sym_1917.aux_eq_lem_12311 hc⟩ c hc (by
        intro ρ' κ' _ _ _ v a ξ β hξ aux_sym_6589
        rw [← h.scale ⟨v, fun i => (a i).elim aux_sym_1917.aux_sym_256 s.x |>.aux_sym_226 (ξ i), β⟩ c hc
          ⟨fun i => hQ.scale (hx _) (hξ i), aux_sym_6589⟩]
        simp only [aux_sym_10109.aux_sym_226, aux_sym_1917.aux_eq_lem_7332, mul_comm])
      s.v some (fun i => b - s.β i) hφ
    simp only [Option.elim_some, fun i β => R.aux_eq_lem_13805 hQ hf hp (hs.1 i) hc β] at e
    exact e
  refine (aux_sym_223.aux_iff_lem_1072 (R.aux_mem_lem_1208 hQ hf hp hs b) (R.aux_le_lem_2694 hQ hf hp hs b)).2 fun φ hφ => ?_
  rcases hφ.lt_or_eq with hφ | rfl
  · rw [← mul_one φ, hom φ hφ 1 zero_le_one, mul_one]; rfl
  · simpa [two_mul] using hom 2 two_pos 0 le_rfl

private theorem integral_card_lt_lem (hs : s.AuxNs91 Q) :
    J s = ∫ b, (R.T.aux_sym_332 (R.aux_sym_8456 s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have hb := (R.integrable_integral_le_lem_5 hQ h.aux_sym_8186 h.pair s hs).2 1
  refine le_antisymm ?_ (AuxNs1079.aux_le_lem_7346 (C := Fintype.card ρ * 1) fun ξ hξ => ?_)
  · simpa only [h.scale s 1 one_pos hs, one_mul,
    fun b => AuxNs3845.aux_eq_lem_819 (R.aux_lem_7263 hQ h hs b)] using (hb 1 one_pos one_pos).2.2
  · simpa only [h.scale s ξ hξ hs, div_one, aux_sym_223.aux_sym_3447, aux_sym_223.aux_sym_332] using (hb ξ one_pos hξ).2.1

private theorem aux_lem_26916 (hx : Q x) : AuxNs639 (L := r.M.Sub Unit) fun b => r.ρ (R.aux_sym_7026 x b) := by
  have hm : Measurable fun z : ℝ => x.norm * z := measurable_id.const_mul _
  refine AuxNs6650.of_measure_lem_2 (fun a b hab => r.ρ.monotone (R.aux_lem_6630 hQ h.aux_sym_8186 h.pair hx hab))
    ((ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z) ?_ (fun a => ?_) ?_
  · show MemLp id 2 _
    rw [memLp_map_measure_iff measurable_id.aestronglyMeasurable hm.aemeasurable]
    exact (by exact_mod_cast ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2 :
      MemLp id 2 _).const_mul x.norm
  · have hr := R.aux_lem_23654 hQ h.aux_sym_8186 h.pair hx a
    rw [map_measureReal_apply hm measurableSet_Ici]
    exact (r.fld_1942 _ hr.1.1 hr.1.2.1).trans hr.2
  · exact r.mass.trans probReal_univ.symm

end AuxNs5217

theorem AuxNs5217.aux_lem_93 (R : AuxNs5217 Q J) (hQ : AuxNs3830 Q) (h : AuxNs6188 Q J Δ) :
    ∃ (M : aux_sym_3844.{0} ℚ) (F : aux_sym_1917 N → M.F), aux_sym_96 Q J M F := by
  classical
  have hf := h.aux_sym_8186
  have hp := h.pair
  obtain ⟨r⟩ := aux_sym_223.aux_nonempty_lem_6 R.T (R.aux_decl_632 hQ h)
  let F : aux_sym_1917 N → r.M.F := fun x => if hx : Q x then aux_sym_6440.aux_decl_157 _ (R.aux_lem_26916 hQ h r hx) else 0
  refine ⟨r.M, F, r.mass, aux_sym_6440.ext (funext fun b => ?_), ?_⟩
  · simp only [F, hQ.zero, dite_true, R.aux_lem_24775 hQ hf hp]
    show r.ρ (if b ≤ 0 then R.T.o else ⊥) = if b ≤ 0 then ⊤ else ⊥
    split_ifs
    · exact top_unique (r.aux_eq_lem_8404.ge.trans (r.ρ.monotone fun y hy => AuxStruct26.Sub.aux_lem_614.1 hy ()))
    · exact aux_sym_7861.aux_eq_lem_16269 ((r.fld_1942 _ aux_sym_223.aux_lem_25738.1.1 aux_sym_223.aux_lem_25738.1.2.1).trans aux_sym_223.aux_lem_25738.2).le
  · intro ρ κ _ _ _ s hs
    rw [R.integral_card_lt_lem hQ h hs]
    simp only [integralCardDef, Finite.of_fintype ρ, ↓reduceDIte]
    congr! 3 with b
    rw [← r.fld_1942 _ (R.aux_mem_lem_1208 hQ hf hp hs b) (R.aux_le_lem_2694 hQ hf hp hs b), AuxNs5217.aux_sym_8456,
      r.eq_of_matrix_lem_680 s.v fun i => (R.aux_lem_23654 hQ hf hp (hs.1 i) _).1.imp_right And.left]
    simp only [F, hs.1, dite_true, matrixISupDef_2, AuxStruct26.Sub.aux_decl_369, Finset.sup_univ_eq_iSup]
    all_goals congr!
theorem AuxNs6188.aux_lem_93 (hQ : AuxNs3830 Q) (h : AuxNs6188 Q J Δ) :
    ∃ (M : aux_sym_3844.{0} ℚ) (F : aux_sym_1917 N → M.F), aux_sym_96 Q J M F ∧
      ∀ (ι : Type) [Fintype ι], M.aux_sym_995 (aux_decl_694 Q F) ι = Set.univ := by
  obtain ⟨R⟩ := aux_nonempty_lem_80 hQ h h.aux_sym_234
  obtain ⟨M, F, hR⟩ := R.aux_lem_93 hQ h
  exact aux_sym_96.aux_lem_7490 hR hQ h

end aux_sym_4249
