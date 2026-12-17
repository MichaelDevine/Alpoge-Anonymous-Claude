module

public import Proofs.Measure.MeasureIntegralPoly4
public import Proofs.Measure.MeasurableMeasureIntegrable21

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

namespace AuxNs4727
theorem aux_le_lem_9291 (𝔟 : AuxNs4727 M) : 𝔟 ≤ const ⊤ := fun e => le_top.trans (aux_eq_lem_15885 e).ge
theorem aux_le_lem_10657 (𝔟 : AuxNs4727 M) : const ⊥ ≤ 𝔟 := fun e => (aux_eq_lem_1469 e).le.trans bot_le
theorem aux_le_lem_4915 (𝔟 h_step_20252 : AuxNs4727 M) : 𝔟.aux_decl_208 h_step_20252 ≤ 𝔟 := fun _ => inf_le_left
theorem aux_le_lem_290 (𝔟 h_step_20252 : AuxNs4727 M) : 𝔟.aux_decl_208 h_step_20252 ≤ h_step_20252 := fun _ => inf_le_right
theorem aux_eq_lem_248 {𝔟 h_step_20252 : AuxNs4727 M} (h : 𝔟 ≤ h_step_20252) : 𝔟.aux_decl_208 h_step_20252 = 𝔟 := AuxNs4727.ext (funext fun e => inf_eq_left.2 (h e))
theorem aux_eq_lem_100 {𝔟 h_step_20252 : AuxNs4727 M} (h : h_step_20252 ≤ 𝔟) : 𝔟.aux_decl_208 h_step_20252 = h_step_20252 :=
  AuxNs4727.ext (funext fun e => inf_eq_right.2 (h e))
theorem aux_eq_zero_lem_244 : (const (⊥ : M.Sub Unit)).aux_sym_332 = 0 := by rw [aux_eq_lem_12304, aux_sym_3844.aux_eq_zero_lem_1398]
end AuxNs4727

namespace AuxStruct209
variable (c c' : AuxStruct209 M)

def aux_sym_378 (χ : AuxNs4727 M → ℝ) : ℝ := ∫ a, (χ (c.step a) - if a ≤ 0 then χ (AuxNs4727.const ⊤) else 0)

theorem integrable_le_lem_3 {χ : AuxNs4727 M → ℝ} (h₀ : χ (AuxNs4727.const ⊥) = 0) :
    Integrable fun a => χ (c.step a) - if a ≤ 0 then χ (AuxNs4727.const ⊤) else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  exact integrable_le_lem c.anti c.fin (lo := lo) (hi := hi)
    (fun a ha => (AuxNs4727.aux_le_lem_9291 _).antisymm (hlo ▸ c.anti ha))
    (fun a ha => (hhi ▸ c.anti ha : c.step a ≤ _).antisymm (AuxNs4727.aux_le_lem_10657 _)) χ h₀

theorem aux_eq_lem_4788 {χ χ' : AuxNs4727 M → ℝ} (h : ∀ a, χ (c.step a) = χ' (c.step a)) : c.aux_sym_378 χ = c.aux_sym_378 χ' := by
  obtain ⟨lo, hlo⟩ := c.low
  simp only [aux_sym_378, ← hlo, h]

theorem aux_lem_11381 {χ : AuxNs4727 M → ℝ} (h : ∀ 𝔟, χ 𝔟 = 0) : c.aux_sym_378 χ = 0 := by simp [aux_sym_378, h]

theorem aux_le_lem_5332 {χ χ' : AuxNs4727 M → ℝ} (h₀ : χ (AuxNs4727.const ⊥) = 0) (h₀' : χ' (AuxNs4727.const ⊥) = 0)
    (top : χ (AuxNs4727.const ⊤) = χ' (AuxNs4727.const ⊤)) (h : ∀ a, χ (c.step a) ≤ χ' (c.step a)) : c.aux_sym_378 χ ≤ c.aux_sym_378 χ' :=
  integral_mono (c.integrable_le_lem_3 h₀) (c.integrable_le_lem_3 h₀') fun a => by
    simp only [top]
    exact sub_le_sub_right (h a) _

theorem aux_lem_7846 (r : ℝ) (χ : AuxNs4727 M → ℝ) : r * c.aux_sym_378 χ = c.aux_sym_378 fun 𝔟 => r * χ 𝔟 := by
  simp only [aux_sym_378, ← integral_const_mul, mul_sub, mul_ite, mul_zero]

open Classical in
theorem sum_eq_lem_828 {χ : AuxNs4727 M → ℝ} (h₀ : χ (AuxNs4727.const ⊥) = 0) :
    c.aux_sym_378 χ = ∑ S ∈ c.fin.toFinset, χ S * c.aux_sym_378 fun 𝔟 => if 𝔟 = S then 1 else 0 := by
  have split : ∀ a, ∑ S ∈ c.fin.toFinset, χ S * (if c.step a = S then 1 else 0) = χ (c.step a) := fun a => by simp
  obtain ⟨lo, hlo⟩ := c.low
  simp only [aux_lem_7846]
  simp only [aux_sym_378]
  rw [← integral_finsetSum _ fun S _ => c.integrable_le_lem_3 (χ := fun 𝔟 => χ S * if 𝔟 = S then 1 else 0)
    (by split_ifs with h; exacts [by rw [← h, h₀, zero_mul], mul_zero _])]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [Finset.sum_sub_distrib, split, ← hlo]
  split_ifs
  · rw [split]
  · rw [Finset.sum_const_zero]

theorem tendsto_nhds_lem_262 {ι : Type*} {l : Filter ι} {χ : ι → AuxNs4727 M → ℝ} {χ₀ : AuxNs4727 M → ℝ}
    (h₀ : ∀ i, χ i (AuxNs4727.const ⊥) = 0) (h₀' : χ₀ (AuxNs4727.const ⊥) = 0)
    (lim : ∀ a, Tendsto (fun i => χ i (c.step a)) l (𝓝 (χ₀ (c.step a)))) :
    Tendsto (fun i => c.aux_sym_378 (χ i)) l (𝓝 (c.aux_sym_378 χ₀)) := by
  simp only [fun i => c.sum_eq_lem_828 (h₀ i), c.sum_eq_lem_828 h₀']
  refine tendsto_finsetSum _ fun S hS => Tendsto.mul_const _ ?_
  obtain ⟨a, rfl⟩ := c.fin.mem_toFinset.1 hS
  exact lim a

theorem eq_of_matrix_lem_888 {g : Matrix (Fin 2) (Fin 2) K} {z : M.F} (top : (AuxNs4727.const ⊤).aux_sym_281 g z = z.aux_sym_181) :
    c.aux_sym_281 g z = c.aux_sym_378 (·.aux_sym_281 g z) := by
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  simp only [top, le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false]

def auxDef_11120 : ℝ := c.aux_sym_378 fun 𝔟 => c'.aux_sym_378 fun h_step_20252 => (𝔟.aux_decl_208 h_step_20252).aux_sym_332
end AuxStruct209

structure AuxNs2343 {L : Type*} [aux_sym_7861 L] (f : AuxNs4727 M → L) (q : ℝ) : Prop where
  mono : Monotone f
  top : f (AuxNs4727.const ⊤) = ⊤
  val_eq : ∀ 𝔟, val (f 𝔟) = q * 𝔟.aux_sym_332

theorem aux_lem_31762 {p : K × K} (hp : p ≠ 0) : AuxNs2343 (fun 𝔟 : AuxNs4727 M => 𝔟.aux_sym_347 p) 1 :=
  ⟨fun _ _ h => AuxNs4727.aux_le_lem_53 h p, AuxNs4727.aux_eq_lem_3140 _ p, fun 𝔟 => (𝔟.aux_sym_5305 hp).trans (one_mul _).symm⟩

theorem of_matrix_det_lem_14 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    AuxNs2343 (fun 𝔟 : AuxNs4727 M => 𝔟.aux_sym_3864 g q) q :=
  ⟨fun _ _ h => AuxNs4727.le_of_matrix_lem_142 h g q, (AuxNs4727.aux_eq_lem_8431 _ hg q).trans aux_eq_lem_13467, fun 𝔟 => 𝔟.aux_eq_lem_8157 hg q⟩

namespace AuxNs2343
variable {L : Type*} [aux_sym_7861 L] {f : AuxNs4727 M → L} {q : ℝ} (h : AuxNs2343 f q) {c c' : AuxStruct209 M} {x y : aux_sym_6440 L}
include h

theorem aux_le_lem_9253 (𝔟 h_step_20252 : AuxNs4727 M) : q * (𝔟.aux_decl_208 h_step_20252).aux_sym_332 ≤ val (f 𝔟 ⊓ f h_step_20252) :=
  h.val_eq _ ▸ aux_sym_6440.aux_sym_5520 (le_inf (h.mono (𝔟.aux_le_lem_4915 h_step_20252)) (h.mono (𝔟.aux_le_lem_290 h_step_20252)))

theorem aux_eq_lem_9033 {𝔟 h_step_20252 : AuxNs4727 M} (le : 𝔟 ≤ h_step_20252) : q * (𝔟.aux_decl_208 h_step_20252).aux_sym_332 = val (f 𝔟 ⊓ f h_step_20252) := by
  rw [AuxNs4727.aux_eq_lem_248 le, inf_eq_left.2 (h.mono le), h.val_eq]

theorem aux_eq_lem_9306 {𝔟 h_step_20252 : AuxNs4727 M} (le : h_step_20252 ≤ 𝔟) : q * (𝔟.aux_decl_208 h_step_20252).aux_sym_332 = val (f 𝔟 ⊓ f h_step_20252) := by
  rw [AuxNs4727.aux_eq_lem_100 le, inf_eq_right.2 (h.mono le), h.val_eq]

theorem aux_decl_417 : f (AuxNs4727.const ⊥) = ⊥ := aux_sym_7861.aux_eq_lem_16269 (by rw [h.val_eq, AuxNs4727.aux_eq_zero_lem_244, mul_zero])

theorem aux_eq_zero_lem_1920 (S : L) : val (f (AuxNs4727.const ⊥) ⊓ S) = 0 := by rw [h.aux_decl_417, bot_inf_eq, aux_sym_7861.val_bot]
theorem aux_eq_zero_lem_669 (S : L) : val (S ⊓ f (AuxNs4727.const ⊥)) = 0 := by rw [inf_comm, h.aux_eq_zero_lem_1920]

theorem aux_eq_lem_1072 (hx : ∀ a, x.step a = f (c.step a)) (y : aux_sym_6440 L) :
    aux_sym_6129 x y = c.aux_sym_378 fun 𝔟 => aux_sym_6129 (aux_sym_6440.aux_sym_294 (f 𝔟)) y := by
  simp only [aux_sym_6440.integral_lem_11 x, AuxStruct209.aux_sym_378, hx, h.top, aux_sym_6440.aux_eq_lem_4633]

theorem aux_eq_lem_12200 (hx : ∀ a, x.step a = f (c.step a)) (hy : ∀ a, y.step a = f (c'.step a)) :
    aux_sym_6129 x y = c.aux_sym_378 fun 𝔟 => c'.aux_sym_378 fun h_step_20252 => val (f 𝔟 ⊓ f h_step_20252) := by
  rw [h.aux_eq_lem_1072 hx]
  refine congrArg _ (funext fun 𝔟 => ?_)
  simp only [aux_sym_876 _ y, h.aux_eq_lem_1072 hy, aux_sym_6440.aux_eq_lem_4130, inf_comm (f 𝔟)]

theorem aux_le_lem_7919 (hx : ∀ a, x.step a = f (c.step a)) (hy : ∀ a, y.step a = f (c'.step a)) :
    q * c.auxDef_11120 c' ≤ aux_sym_6129 x y := by
  have bot := fun 𝔟 => (h.aux_eq_lem_9306 (AuxNs4727.aux_le_lem_10657 𝔟)).trans (h.aux_eq_zero_lem_669 _)
  have bot' := fun 𝔟 => (h.aux_eq_lem_9033 (AuxNs4727.aux_le_lem_10657 𝔟)).trans (h.aux_eq_zero_lem_1920 _)
  simp only [h.aux_eq_lem_12200 hx hy, AuxStruct209.auxDef_11120, AuxStruct209.aux_lem_7846]
  exact c.aux_le_lem_5332 (c'.aux_lem_11381 bot') (c'.aux_lem_11381 fun _ => h.aux_eq_zero_lem_1920 _)
    (c'.aux_eq_lem_4788 fun _ => h.aux_eq_lem_9306 (AuxNs4727.aux_le_lem_9291 _)) fun a =>
      c'.aux_le_lem_5332 (bot _) (h.aux_eq_zero_lem_669 _) (h.aux_eq_lem_9033 (AuxNs4727.aux_le_lem_9291 _)) fun _ => h.aux_le_lem_9253 _ _

theorem aux_eq_lem_5173 (hx : ∀ a, x.step a = f (c.step a)) : q * c.auxDef_11120 c = aux_sym_2804 x ^ 2 := by
  simp only [← aux_sym_2604, h.aux_eq_lem_12200 hx hx, AuxStruct209.auxDef_11120, AuxStruct209.aux_lem_7846]
  refine c.aux_eq_lem_4788 fun a => c.aux_eq_lem_4788 fun b => ?_
  rcases le_total a b with le | le
  exacts [h.aux_eq_lem_9306 (c.anti le), h.aux_eq_lem_9033 (c.anti le)]
end AuxNs2343

theorem AuxStruct209.tendsto_nhds_lem_119 [Infinite K] (c c' : AuxStruct209 M) :
    Tendsto (fun s : OnePoint K => aux_sym_6129 (c.aux_sym_347 (aux_sym_283 s)) (c'.aux_sym_347 (aux_sym_283 s))) cofinite (𝓝 (c.auxDef_11120 c')) := by
  have read := fun s => aux_lem_31762 (M := M) (aux_ne_zero_lem_515 s)
  simp only [fun s => (read s).aux_eq_lem_12200 (c := c) (c' := c') (x := c.aux_sym_347 (aux_sym_283 s)) (y := c'.aux_sym_347 (aux_sym_283 s))
    (fun _ => rfl) fun _ => rfl]
  refine c.tendsto_nhds_lem_262 (fun s => c'.aux_lem_11381 fun _ => (read s).aux_eq_zero_lem_1920 _) (c'.aux_lem_11381 fun 𝔟 => ?_) fun a =>
    c'.tendsto_nhds_lem_262 (fun s => (read s).aux_eq_zero_lem_669 _) ?_ fun b => AuxNs4727.tendsto_nhds_lem_5 (c.deg a) (c'.deg b)
  · rw [AuxNs4727.aux_eq_lem_248 (AuxNs4727.aux_le_lem_10657 _), AuxNs4727.aux_eq_zero_lem_244]
  · rw [AuxNs4727.aux_eq_lem_100 (AuxNs4727.aux_le_lem_10657 _), AuxNs4727.aux_eq_zero_lem_244]

theorem tendsto_nhds_lem_226 {F : K × K → ℝ} {r : ℝ} (h : Tendsto (fun s : OnePoint K => F (aux_sym_283 s)) cofinite (𝓝 r)) :
    Tendsto (fun s : K => F (s, 1)) cofinite (𝓝 r) :=
  h.comp OnePoint.coe_injective.tendsto_cofinite

theorem AuxStruct209.aux_eq_lem_12377 [Infinite K] (c c' : AuxStruct209 M) : c.auxDef_7978 c' = c.auxDef_11120 c' :=
  (tendsto_nhds_lem_226 (F := fun p => aux_sym_6129 (c.aux_sym_347 p) (c'.aux_sym_347 p)) (c.tendsto_nhds_lem_119 c')).limUnder_eq

end aux_sym_10033
end aux_sym_4249
