module
public import Proofs.Measure.MeasurePolyMatrixEq15
public import Proofs.Measure.MeasurePolyMatrixDefs6

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

def auxDef_6773 (z : M.F) (q : ℕ) : aux_sym_6440 (M.Sub (Fin q)) := auxDef_11050 fun i : Fin q => z.aux_sym_366 (i : ℕ)
def aux_sym_640 (z : M.F) (R : ℕ) : M.Sub (Fin (2 * R)) := aux_sym_3244 fun i : Fin (2 * R) => z.step (R - i)

namespace AuxNs4727
variable (𝔟 : AuxNs4727 M)
def matrixDef_241 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R : ℕ) : ℝ :=
  aux_sym_3844.aux_sym_6360 (M := M) (𝔟.aux_sym_3864 g (2 * R) ⊓ aux_sym_640 z R) - R * 𝔟.aux_sym_332
def aux_sym_281 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) : ℝ := limUnder atTop fun q : ℕ =>
  (aux_sym_6129 (auxDef_6773 z q) (aux_sym_6440.aux_sym_294 (𝔟.aux_sym_3864 g q)) - aux_sym_6129 (auxDef_6773 (0 : M.F) q) (aux_sym_6440.aux_sym_294 (𝔟.aux_sym_3864 g q))) / q
def aux_decl_164 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R j : ℕ) : M.Sub Unit :=
  (𝔟.aux_sym_3864 g (2 * R + 1) ⊓ aux_sym_3244 fun i : Fin (2 * R + 1) =>
    z.step (R - i + if (i : ℕ) < j then 1 else 0)).map (aux_sym_271 K _ j) ⊔ z.step (R - j + 1)
end AuxNs4727

def AuxNs4727.auxDef_6872 (𝔟 : AuxNs4727 M) (g : Matrix (Fin 2) (Fin 2) K) (c : AuxNs66 M) : M.Sub Unit :=
  ⨆ j : Fin (2 * c.R + 1), 𝔟.aux_decl_164 g c.z c.R j ⊓ c.z'.step (j - c.R)

structure AuxStruct209 (M : aux_sym_3844.{0} K) where
  step : ℝ → AuxNs4727 M
  fin : (Set.range step).Finite
  deg : ∀ a, (step a).AuxNs586
  anti : Antitone step
  left : ∀ a, ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, step s = step a
  low : ∃ a, step a = AuxNs4727.const ⊤
  high : ∃ a, step a = AuxNs4727.const ⊥

namespace AuxStruct209
variable (c c' : AuxStruct209 M)
theorem aux_lem_19391 {L : Type*} [aux_sym_7861 L] (f : AuxNs4727 M → L) (hf : Monotone f) (ht : f (AuxNs4727.const ⊤) = ⊤)
    (hb : f (AuxNs4727.const ⊥) = ⊥) : AuxNs639 fun a => f (c.step a) := by
  obtain ⟨a₀, h₀⟩ := c.low
  obtain ⟨a₁, h₁⟩ := c.high
  refine AuxNs639.aux_lem_250 (hf.comp_antitone c.anti) (fun a => ?_) ⟨a₀, by simp only [h₀, ht]⟩
    ⟨a₁, by simp only [h₁, hb]⟩
  obtain ⟨ε, hε, h⟩ := c.left a
  exact ⟨ε, hε, fun s hs => congrArg f (h s hs)⟩
theorem aux_lem_22575 (p : K × K) : AuxNs639 fun a => (c.step a).aux_sym_347 p :=
  c.aux_lem_19391 (AuxNs4727.aux_sym_347 · p) (fun _ _ h => AuxNs4727.aux_le_lem_53 h p) (AuxNs4727.aux_eq_lem_3140 _ p) (AuxNs4727.aux_eq_lem_3140 _ p)
def aux_sym_347 (p : K × K) : M.F := (c.aux_lem_22575 p).aux_sym_4638
theorem of_matrix_det_lem_29 (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (q : ℕ) : AuxNs639 fun a => (c.step a).aux_sym_3864 g q :=
  c.aux_lem_19391 (AuxNs4727.aux_sym_3864 · g q) (fun _ _ h => AuxNs4727.le_of_matrix_lem_142 h g q) (by rw [AuxNs4727.aux_eq_lem_8431 _ hg, aux_eq_lem_13467])
    (by rw [AuxNs4727.aux_eq_lem_8431 _ hg, aux_eq_lem_12432])
def aux_sym_3864 (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (q : ℕ) : aux_sym_6440 (M.Sub (Fin q)) := (c.of_matrix_det_lem_29 g hg q).aux_sym_4638
def aux_sym_92 : ℝ := ∫ a, (c.step a).aux_sym_92
def auxDef_7978 : ℝ := limUnder cofinite fun s : K => aux_sym_6129 (c.aux_sym_347 (s, 1)) (c'.aux_sym_347 (s, 1))
def auxDef_8988 : ℝ := √(c.auxDef_7978 c + c'.auxDef_7978 c' - 2 * c.auxDef_7978 c')
def matrixDef_241 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R : ℕ) : ℝ :=
  ∫ a, ((c.step a).matrixDef_241 g z R - if a < 0 then z.aux_sym_181 else 0)
def aux_sym_281 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) : ℝ :=
  ∫ a, ((c.step a).aux_sym_281 g z - if a < 0 then z.aux_sym_181 else 0)
end AuxStruct209

end aux_sym_10033
end aux_sym_4249
