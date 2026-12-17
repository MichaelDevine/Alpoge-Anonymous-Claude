module
public import Proofs.Measure.MeasureZmodDist67
public import Proofs.Measure.MeasureLogNnreal21

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

def aux_sym_8131 (t : ℝ≥0) (j : ℕ) (x : ℝ≥0) : ℝ≥0 := min t (x - j * t)

theorem eq_of_nnreal_lem_243 (θ : ℝ≥0) (j : ℕ) (x : ℝ≥0) : min (aux_sym_8131 (2 * θ) j x) θ = aux_sym_8131 θ (2 * j) x := by
  unfold aux_sym_8131
  apply NNReal.eq
  have := θ.2
  have := x.2
  simp only [NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat, Nat.cast_mul,
    Nat.cast_ofNat]
  simp only [min_def, max_def]
  split_ifs <;> nlinarith

theorem eq_of_nnreal_lem_263 (θ : ℝ≥0) (j : ℕ) (x : ℝ≥0) : aux_sym_8131 (2 * θ) j x - θ = aux_sym_8131 θ (2 * j + 1) x := by
  unfold aux_sym_8131
  apply NNReal.eq
  have := θ.2
  have := x.2
  simp only [NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, NNReal.coe_add, NNReal.coe_one]
  simp only [min_def, max_def]
  split_ifs <;> nlinarith

theorem of_nnreal_lem_236 {Θ : ℝ} (hΘ : 0 < Θ) (h β : ℕ) (x : ℝ≥0) :
    ((2 : ℝ) ^ h / Θ).toNNReal * aux_sym_8131 (Θ.toNNReal / 2 ^ h) β x =
      min 1 (Real.toNNReal ((2 : ℝ) ^ h * x / Θ - β)) := by
  unfold aux_sym_8131
  apply NNReal.eq
  simp only [NNReal.coe_mul, NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
    NNReal.coe_natCast, NNReal.coe_one, Real.coe_toNNReal']
  have h2 : (0 : ℝ) < 2 ^ h := by positivity
  rw [max_eq_left hΘ.le, max_eq_left (by positivity : (0 : ℝ) ≤ 2 ^ h / Θ),
    mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 ^ h / Θ),
    mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 ^ h / Θ)]
  congr 1
  · field_simp
  · congr 1
    · field_simp
    · simp

theorem aux_le_lem_3651 (t : ℝ≥0) (j : ℕ) (x : ℝ≥0) : aux_sym_8131 t j x ≤ t := min_le_left _ _

theorem aux_lem_876 (t : ℝ≥0) (j : ℕ) : Monotone (aux_sym_8131 t j) := fun _ _ hxy =>
  min_le_min le_rfl (tsub_le_tsub_right hxy _)

theorem eq_zero_of_nnreal_lem_25 (t : ℝ≥0) (j : ℕ) : aux_sym_8131 t j 0 = 0 := by simp [aux_sym_8131]

theorem measurable_of_nnreal_lem (t : ℝ≥0) (j : ℕ) : Measurable (aux_sym_8131 t j) := by
  unfold aux_sym_8131
  exact (measurable_const.min ((continuous_id.sub continuous_const).measurable))

theorem AuxNs5949.comp {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) {g : ℝ≥0 → ℝ≥0} (hg : Monotone g)
    (hgm : Measurable g) (hg0 : g 0 = 0) : AuxNs5949 n fun m μ => g (a m μ) := by
  obtain ⟨hm, ⟨B, hB⟩, h_step_31253, hz⟩ := ha
  refine ⟨fun m => hgm.comp (hm m), ⟨g B, fun m μ => hg (hB m μ)⟩, fun m μ => hg (h_step_31253 m μ), fun m hm' => ?_⟩
  funext μ
  simp [hz m hm', hg0]

theorem AuxNs5949.of_nnreal_lem {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (θ : ℝ≥0) :
    AuxNs5949 n fun m μ => min (a m μ) θ :=
  ha.comp (g := fun x => min x θ) (fun _ _ h => min_le_min h le_rfl) (measurable_id.min measurable_const)
    (by simp)

theorem AuxNs5949.aux_lem_464 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (θ : ℝ≥0) :
    AuxNs5949 n fun m μ => a m μ - θ :=
  ha.comp (g := fun x => x - θ) (fun _ _ h => tsub_le_tsub_right h _)
    ((continuous_id.sub continuous_const).measurable) (by simp)

theorem AuxNs5949.aux_sym_8131 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (t : ℝ≥0) (j : ℕ) :
    AuxNs5949 n fun m μ => aux_sym_8131 t j (a m μ) :=
  ha.comp (aux_lem_876 t j) (measurable_of_nnreal_lem t j) (eq_zero_of_nnreal_lem_25 t j)

theorem AuxNs5949.aux_lem_188 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (c : ℝ≥0) :
    AuxNs5949 n fun m μ => c * a m μ :=
  ha.comp (g := fun x => c * x) (fun _ _ h => by dsimp only; gcongr) (measurable_const.mul measurable_id)
    (by simp)

section AuxNs5963
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem AuxNs1686.AuxNs346.of_nnreal_lem_210 {w : AuxNs1686} {ω : AuxNs26} {S : ℝ} {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : ℝ} (h : w.AuxNs346 ω S n a q B e) (hab : ∀ P ∈ ω.S, a P = b P) :
    w.AuxNs346 ω S n b q B e := by
  intro X hX
  obtain ⟨y, f, hy, aux_sym_706, hfe, hf⟩ := h X hX
  refine ⟨y, f, hy, aux_sym_706, hfe, fun P hP E hE => ?_⟩
  rw [← hab P hP]
  exact hf P hP E hE

theorem AuxNs1686.AuxNs346.mono {w : AuxNs1686} {ω : AuxNs26} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.AuxNs346 ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') :
    w.AuxNs346 ω S n a q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, aux_sym_706, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, aux_sym_706, hfe.trans he, hf⟩

theorem AuxNs1686.AuxNs346.of_nnreal_lem_238 {w : AuxNs1686} {ω : AuxNs26} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {B e : ℝ} (h : w.AuxNs346 ω S n a q B e) (hq : q = q') :
    w.AuxNs346 ω S n a q' B e := by
  subst hq
  exact h

end AuxNs5963

end aux_sym_9833
