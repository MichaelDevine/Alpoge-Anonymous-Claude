module

public import Proofs.Measure.MeasurableMeasurePrime4

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs4360
open aux_sym_3844 AuxStruct26

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : AuxNs2746 dep)

def aux_sym_9299 (τ : aux_sym_9450.aux_sym_384 dep → ℝ) (c N' : ℝ) : ℝ := S.P.r * volume.real (aux_sym_8954 τ c N')
def aux_sym_4293 (τ : aux_sym_9450.aux_sym_384 dep → ℝ) (c : ℝ) : ℝ := (aux_sym_8060 (fun β : aux_sym_9450.aux_sym_384 dep => (S.p : ℝ) ^ β.1.2) τ c S.P.N).ncard
def aux_sym_7418 (τ : aux_sym_9450.aux_sym_384 dep → ℝ) : Prop := (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ ∃ β, 1 / 2 ≤ τ β

theorem card_le_lem_171 : 100 * (Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε) ≤ 1 := by linarith [S.ok.aux_sym_4997, S.ok.ε_pos]
theorem aux_le_lem_3439 : S.P.ε ≤ 1 := by
  have : 0 ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  linarith [S.ok.aux_sym_4997, S.ok.ε_pos]
theorem aux_le_lem_9537 (τ : aux_sym_9450.aux_sym_384 dep → ℝ) (c N' : ℝ) : 0 ≤ aux_sym_9299 S τ c N' := mul_nonneg S.ok.r_pos.le measureReal_nonneg
theorem aux_le_lem_4711 (τ : aux_sym_9450.aux_sym_384 dep → ℝ) {c c' N₁ N₂ : ℝ} (hc : c ≤ c') (hN : N₁ ≤ N₂) : aux_sym_9299 S τ c N₁ ≤ aux_sym_9299 S τ c' N₂ :=
  mul_le_mul_of_nonneg_left (measure_le_lem_7 hc hN) S.ok.r_pos.le
theorem measure_le_lem_11 : S.P.r * volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N) ≤ 2 * S.X.aux_sym_7933 S.P := by
  have pos : 0 ≤ S.P.r * volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N) := aux_le_lem_9537 S 0 0 _
  have aux_sym_3679 := (abs_le.1 S.measure_card_le_lem_3).1
  nlinarith [card_le_lem_171 S]
theorem aux_le_lem_319 (τ : aux_sym_9450.aux_sym_384 dep → ℝ) (c : ℝ) : aux_sym_9299 S τ c S.P.N ≤ 2 * S.X.aux_sym_7933 S.P := by
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_lem_3 _ _ _)) S.ok.r_pos.le) (measure_le_lem_11 S)
  exact fun x hx => ⟨hx.1, hx.2.1, by simp⟩

theorem aux_le_lem_1186 (τ : aux_sym_9450.aux_sym_384 dep → ℝ) (c : ℝ) : |(aux_sym_8265 (aux_sym_10603 dep) S.κ).real (S.P.auxDef_858 (aux_sym_8954 τ c S.P.N)) - aux_sym_9299 S τ c S.P.N| ≤
    20 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε * S.X.aux_sym_7933 S.P := by
  have flat := S.ok.measurable_fld_4 _ (measurable_lem_132 τ c S.P.N) fun x hx β =>
    ⟨(aux_le_lem_8792 τ c _ x hx β).1, by linarith [(aux_le_lem_8792 τ c _ x hx β).2, S.aux_sym_2120]⟩
  have pos : 0 ≤ 10 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε := by have := S.ok.ε_pos; positivity
  exact flat.trans ((mul_le_mul_of_nonneg_left (aux_le_lem_319 S τ c) pos).trans_eq (by ring))

theorem aux_lem_27692 (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : AuxNs2746 dep) (τ : aux_sym_9450.aux_sym_384 dep → ℝ) (c : ℝ), aux_sym_7418 τ →
    aux_sym_9299 S τ (c + 4 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ) (S.P.N + 4 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ) ≤
      aux_sym_9299 S τ c S.P.N + C * S.P.ε * S.X.aux_sym_7933 S.P := by
  obtain ⟨C, hC, aux_sym_10973⟩ := measure_le_lem_6 (aux_sym_9450.aux_sym_384 dep)
  refine ⟨8 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * C, by positivity, fun S τ c hτ => ?_⟩
  have hΔ : 0 ≤ S.P.Δ := by linarith [S.aux_le_lem_3918]
  have hε := S.ok.ε_pos
  have aux_sym_8131 := (aux_sym_10973 S.P.N (4 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ) S.aux_sym_2120 (by positivity)
    (by linarith [card_le_lem_95 S, S.aux_sym_2120])).2 τ c hτ.1 hτ.2
  have ratio : 4 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ / S.P.N = 4 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε := by
    rw [S.ok.aux_sym_4008, div_eq_iff S.aux_sym_2120.ne']
    ring
  rw [ratio] at aux_sym_8131
  have aux_sym_9348 := mul_le_mul_of_nonneg_left aux_sym_8131 S.ok.r_pos.le
  have bound := mul_le_mul_of_nonneg_left (measure_le_lem_11 S)
    (show 0 ≤ C * (4 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε) by positivity)
  unfold aux_sym_9299
  linarith

variable {S} {t : aux_sym_9450.aux_sym_384 dep → ℕ} {C₀ : ℝ}
theorem aux_le_lem_3733 (h : S.AuxStruct27 t C₀) : |S.prodDef_64 * aux_sym_6360 (S.aux_decl_164 t) - S.P.r| ≤ |C₀| * S.P.ε * S.P.r :=
  h.mass.trans (by have := S.ok.ε_pos; have := S.ok.r_pos; gcongr; exact le_abs_self C₀)

theorem aux_le_lem_6972 (h : S.AuxStruct27 t C₀) {τ : aux_sym_9450.aux_sym_384 dep → ℝ} (hτ : aux_sym_7418 τ) (c : ℝ) :
    aux_sym_9299 S τ c S.P.N ≤ aux_sym_4293 S τ c * aux_sym_6360 (S.aux_decl_164 t) + 2 * |C₀| * S.P.ε * S.X.aux_sym_7933 S.P := by
  have count := mul_le_mul_of_nonneg_right (measure_prod_le_lem (w := fun β : aux_sym_9450.aux_sym_384 dep => (S.p : ℝ) ^ β.1.2)
    (fun β => aux_le_lem_73 S _) (fun β => (hτ.1 β).1) c S.P.N) (aux_sym_7861.aux_sym_10201 (S.aux_decl_164 t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (aux_le_lem_3733 h)).1
    (measureReal_nonneg (μ := volume) (s := aux_sym_8954 τ c S.P.N))
  have bound := mul_le_mul_of_nonneg_left (aux_le_lem_319 S τ c) (mul_nonneg (abs_nonneg C₀) S.ok.ε_pos.le)
  unfold aux_sym_9299 aux_sym_4293 AuxNs2746.prodDef_64 at *
  rw [aux_eq_lem_4150] at count
  linarith

theorem card_le_lem_313 (dep : ι → ℕ) (C₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : AuxNs2746 dep) t, S.AuxStruct27 t C₀ →
    ∀ (τ : aux_sym_9450.aux_sym_384 dep → ℝ) (c c' : ℝ), aux_sym_7418 τ → c + Fintype.card (aux_sym_9450.aux_sym_384 dep) ≤ c' + 4 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ →
      aux_sym_4293 S τ c * aux_sym_6360 (S.aux_decl_164 t) ≤ aux_sym_9299 S τ c' S.P.N + C * S.P.ε * S.X.aux_sym_7933 S.P := by
  obtain ⟨C, hC, aux_sym_8131⟩ := aux_lem_27692 dep
  refine ⟨C + |C₀| * (2 + C), by positivity, fun S t h τ c c' hτ hc => ?_⟩
  have hε := S.ok.ε_pos
  have hl := S.aux_lt_lem_442
  have count := mul_le_mul_of_nonneg_right (measure_card_le_lem_2 (w := fun β : aux_sym_9450.aux_sym_384 dep => (S.p : ℝ) ^ β.1.2)
    (fun β => aux_le_lem_73 S _) hτ.1 c S.P.N) (aux_sym_7861.aux_sym_10201 (S.aux_decl_164 t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (aux_le_lem_3733 h)).2 (measureReal_nonneg (μ := volume)
    (s := aux_sym_8954 τ (c + Fintype.card (aux_sym_9450.aux_sym_384 dep)) (S.P.N + Fintype.card (aux_sym_9450.aux_sym_384 dep))))
  have wide : (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ) * 1 ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep) * (4 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.aux_le_lem_3918]) (Nat.cast_nonneg _)
  have aux_sym_3679 := (aux_le_lem_4711 S τ hc (N₁ := S.P.N + Fintype.card (aux_sym_9450.aux_sym_384 dep)) (by linarith)).trans (aux_sym_8131 S τ c' hτ)
  have small : C * S.P.ε * S.X.aux_sym_7933 S.P ≤ C * 1 * S.X.aux_sym_7933 S.P := by gcongr; exact aux_le_lem_3439 S
  have bound : aux_sym_9299 S τ (c + Fintype.card (aux_sym_9450.aux_sym_384 dep)) (S.P.N + Fintype.card (aux_sym_9450.aux_sym_384 dep)) ≤ (2 + C) * S.X.aux_sym_7933 S.P := by
    linarith [aux_le_lem_319 S τ c']
  have aux_sym_9348 := mul_le_mul_of_nonneg_left bound (mul_nonneg (abs_nonneg C₀) hε.le)
  unfold aux_sym_9299 aux_sym_4293 AuxNs2746.prodDef_64 at *
  rw [aux_eq_lem_4150] at count
  linarith

variable (S)
theorem aux_lem_8533 (ω : ι → ℝ) (c : ℝ) (a : aux_sym_9450.aux_sym_87 dep) :
    a ∈ aux_sym_8060 (fun β : aux_sym_9450.aux_sym_384 dep => (S.p : ℝ) ^ β.1.2) (fun β => ω β.1.1) c S.P.N ↔
      aux_sym_9450.aux_sym_10383 S.p 1 a < S.P.N ∧ aux_sym_9450.aux_sym_10383 S.p ω a ≤ c := by
  have := aux_lt_lem_18 S
  simp only [sum_lem_42, Pi.one_apply, one_mul]
  exact and_iff_right fun β => by positivity

theorem finrank_eq_lem_38 (t : aux_sym_9450.aux_sym_384 dep → ℕ) (b : Submodule (aux_sym_7328 S.p) (aux_sym_9450.aux_sym_5392 S.p dep (aux_sym_7328 S.p) S.P.N)) :
    aux_sym_6360 (S.aux_decl_364 t b) = Module.finrank (aux_sym_7328 S.p) b * aux_sym_6360 (S.aux_decl_164 t) := by
  rw [AuxNs2746.aux_decl_364, aux_eq_lem_7249, LinearEquiv.finrank_map_eq]

theorem le_of_submodule_lem_18 (t : aux_sym_9450.aux_sym_384 dep → ℕ) {b b' : Submodule (aux_sym_7328 S.p) (aux_sym_9450.aux_sym_5392 S.p dep (aux_sym_7328 S.p) S.P.N)} (h : b ≤ b') :
    S.aux_decl_364 t b ≤ S.aux_decl_364 t b' := aux_lem_20460.2 fun v aux_sym_6589 => aux_lem_20460.1 le_rfl v (Submodule.map_mono h aux_sym_6589)

theorem le_of_finset_lem_135 (z : ι → ℤ) (T : Finset ι) {θ θ' : ℝ} (h : θ ≤ θ') : S.submoduleFinsetDef_7 z T θ ≤ S.submoduleFinsetDef_7 z T θ' := by
  rw [AuxNs2746.submoduleFinsetDef_7, AuxNs2746.submoduleFinsetDef_7, ← S.h.dist.aux_sym_10041 _ S.aux_le_lem_3434, ← S.h.dist.aux_sym_10041 _ S.aux_le_lem_3434]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a (ha : _ ≤ θ) => ha.trans h))

theorem finrank_eq_of_finset_lem (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (aux_sym_7328 S.p) (S.submoduleFinsetDef_7 z T θ) : ℝ) = aux_sym_4293 S (fun β => aux_sym_4076 (aux_sym_325 dep T) β) θ := by
  rw [AuxNs2746.submoduleFinsetDef_7, aux_sym_9450.finrank_le_lem_16, aux_sym_4293]
  simp only [of_finset_lem_210]
  exact congrArg (fun s : Set (aux_sym_9450.aux_sym_87 dep) => (s.ncard : ℝ)) (Set.ext fun a => (aux_lem_8533 S _ θ a).symm)

theorem finrank_card_le_of_nnreal_lem (ω : ι → ℝ≥0) (γ : ℝ) : (Fintype.card (aux_sym_6119 S.p dep S.P.N) : ℝ) ≤
    Module.finrank (aux_sym_7328 S.p) (S.submoduleNnrealDef_9 ω γ) + aux_sym_4293 S (fun β => ω β.1.1) γ := by
  have fin := aux_lem_6506 (w := fun β : aux_sym_9450.aux_sym_384 dep => (S.p : ℝ) ^ β.1.2) fun β => aux_le_lem_73 S _
  have total := aux_lem_8533 S 0 0
  rw [S.card_lem_4, AuxNs2746.submoduleNnrealDef_9, aux_sym_9450.finrank_le_lem_21, aux_sym_4293, ← Nat.cast_add, Nat.cast_le]
  refine le_trans (Set.ncard_le_ncard (fun a ha => ?_) (.union ((fin 0 0 S.P.N).subset fun a ha => ?_) (fin _ _ _)))
    (Set.ncard_union_le _ _)
  · have lt := ((total a).1 ha).1
    exact (le_total γ _).imp (fun le => ⟨lt, le⟩) fun le => (aux_lem_8533 S (fun l => ω l) γ a).2 ⟨lt, le⟩
  · exact (total a).2 ⟨ha.1, by simp [sum_lem_42]⟩

theorem of_finset_lem_172 {T : Finset ι} (h : (aux_sym_325 dep T).Nonempty) : aux_sym_7418 fun β => (aux_sym_4076 (aux_sym_325 dep T) β : ℝ) := by
  obtain ⟨β, hβ⟩ := h
  refine ⟨fun β => ?_, β, by norm_num [aux_sym_4076, hβ]⟩
  by_cases h : β ∈ aux_sym_325 dep T <;> simp [aux_sym_4076, h]

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs4360
