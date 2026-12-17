module

public import Proofs.Measure.MeasurableMeasurePrime13
import Proofs.Measure.MeasureFilterNnrealEq7

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs4360
open aux_sym_3844 AuxStruct26

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : AuxNs2746 dep)

def aux_sym_9299 (τ : aux_sym_9450.aux_sym_384 dep → ℝ) (c N' : ℝ) : ℝ := S.P.r * volume.real (aux_sym_8954 τ c N')
def aux_sym_4293 (τ : aux_sym_9450.aux_sym_384 dep → ℝ) (c : ℝ) : ℝ :=
  (aux_sym_8060 (fun β : aux_sym_9450.aux_sym_384 dep => (S.p : ℝ) ^ β.1.2) τ c S.P.N).ncard
def aux_sym_7418 (τ : aux_sym_9450.aux_sym_384 dep → ℝ) : Prop := (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ ∃ β, 1 / 2 ≤ τ β

theorem aux_le_lem_3439 : S.P.ε ≤ 1 := by
  exact AuxNs3110.aux_le_lem_3439 S
theorem aux_le_lem_4711 (τ : aux_sym_9450.aux_sym_384 dep → ℝ) {c c' N₁ N₂ : ℝ} (hc : c ≤ c') (hN : N₁ ≤ N₂) :
    aux_sym_9299 S τ c N₁ ≤ aux_sym_9299 S τ c' N₂ := by
  exact mul_le_mul_of_nonneg_left (measure_le_lem_7 hc hN) S.ok.r_pos.le
theorem measure_le_lem_11 : S.P.r * volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N) ≤ 2 * S.X.aux_sym_7933 S.P := by
  exact AuxNs3110.measure_le_lem_14 S
theorem aux_le_lem_319 (τ : aux_sym_9450.aux_sym_384 dep → ℝ) (c : ℝ) : aux_sym_9299 S τ c S.P.N ≤ 2 * S.X.aux_sym_7933 S.P := by
  exact (mul_le_mul_of_nonneg_left (measureReal_mono
    (show aux_sym_8954 τ c S.P.N ⊆ auxDef_11378 _ S.P.N from fun x hx => ⟨hx.1, hx.2.1, by simp⟩)
    (measure_ne_lem_3 _ _ _)) S.ok.r_pos.le).trans (measure_le_lem_11 S)

theorem aux_le_lem_1186 (τ : aux_sym_9450.aux_sym_384 dep → ℝ) (c : ℝ) :
    |(aux_sym_8265 (aux_sym_10603 dep) S.κ).real (S.P.auxDef_858 (aux_sym_8954 τ c S.P.N)) - aux_sym_9299 S τ c S.P.N| ≤
    20 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε * S.X.aux_sym_7933 S.P := by
  refine (S.ok.measurable_fld_4 _ (measurable_lem_132 τ c S.P.N) fun x hx β => ⟨(aux_le_lem_8792 _ _ _ x hx β).1, by
    linarith [(aux_le_lem_8792 _ _ _ x hx β).2, S.aux_sym_2120]⟩).trans ?_
  have := mul_le_mul_of_nonneg_left (aux_le_lem_319 S τ c)
    (by positivity [S.ok.ε_pos] : (0 : ℝ) ≤ 10 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε)
  rw [aux_sym_9299] at this
  linarith

theorem aux_lem_27692 (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (S : AuxNs2746 dep) (τ : aux_sym_9450.aux_sym_384 dep → ℝ) (c : ℝ), aux_sym_7418 τ →
    aux_sym_9299 S τ (c + 4 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ)
      (S.P.N + 4 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ) ≤
      aux_sym_9299 S τ c S.P.N + C * S.P.ε * S.X.aux_sym_7933 S.P := by
  obtain ⟨C, hC, aux_sym_6589⟩ := measure_le_lem_6 (aux_sym_9450.aux_sym_384 dep)
  refine ⟨8 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * C, by positivity, fun S τ c hτ => ?_⟩
  set b := (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ)
  have hN := S.aux_sym_2120
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hε := S.ok.ε_pos
  have h := (aux_sym_6589 S.P.N (4 * b * S.P.Δ) hN (by rw [S.ok.aux_sym_4008]; positivity) (by
    rw [S.ok.aux_sym_4008]; nlinarith [mul_le_mul_of_nonneg_right (AuxNs3110.card_le_lem_126 S) hN.le])).2
      τ c hτ.1 hτ.2
  rw [show 4 * b * S.P.Δ / S.P.N = 4 * b * S.P.ε by rw [S.ok.aux_sym_4008]; field_simp] at h
  have h1 := mul_le_mul_of_nonneg_left h S.ok.r_pos.le
  have h3 := mul_le_mul_of_nonneg_left (measure_le_lem_11 S) (by positivity : 0 ≤ C * (4 * b * S.P.ε))
  simp only [aux_sym_9299]
  linarith

variable {S} {t : aux_sym_9450.aux_sym_384 dep → ℕ} {C₀ : ℝ}
theorem aux_le_lem_3733 (h : S.AuxStruct27 t C₀) : |S.prodDef_64 * aux_sym_6360 (S.aux_decl_164 t) - S.P.r| ≤ |C₀| * S.P.ε * S.P.r := by
  exact h.mass.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self _) S.ok.ε_pos.le) S.ok.r_pos.le)

theorem aux_le_lem_6972 (h : S.AuxStruct27 t C₀) {τ : aux_sym_9450.aux_sym_384 dep → ℝ} (hτ : aux_sym_7418 τ) (c : ℝ) :
    aux_sym_9299 S τ c S.P.N ≤ aux_sym_4293 S τ c * aux_sym_6360 (S.aux_decl_164 t) + 2 * |C₀| * S.P.ε * S.X.aux_sym_7933 S.P := by
  have h1 : S.prodDef_64 * volume.real (aux_sym_8954 τ c S.P.N) ≤ aux_sym_4293 S τ c :=
    measure_prod_le_lem (AuxNs3110.aux_le_lem_73 S) (fun β => (hτ.1 β).1) c S.P.N
  have h2 := (abs_le.1 (aux_le_lem_3733 h)).1
  have h3 : S.P.r * volume.real (aux_sym_8954 τ c S.P.N) ≤ 2 * S.X.aux_sym_7933 S.P := aux_le_lem_319 S τ c
  have aux_sym_6589 : 0 ≤ volume.real (aux_sym_8954 τ c S.P.N) := measureReal_nonneg
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (abs_nonneg C₀) S.ok.ε_pos.le)
  have h5 := mul_le_mul_of_nonneg_left h1 (aux_le_lem_9167 (S.aux_decl_164 t))
  have aux_sym_10106 := mul_le_mul_of_nonneg_right
    (by linarith : S.P.r ≤ S.prodDef_64 * aux_sym_6360 (S.aux_decl_164 t) + |C₀| * S.P.ε * S.P.r) aux_sym_6589
  rw [aux_sym_9299]
  linarith

theorem card_le_lem_313 (dep : ι → ℕ) (C₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : AuxNs2746 dep) t, S.AuxStruct27 t C₀ →
    ∀ (τ : aux_sym_9450.aux_sym_384 dep → ℝ) (c c' : ℝ), aux_sym_7418 τ →
      c + Fintype.card (aux_sym_9450.aux_sym_384 dep) ≤
        c' + 4 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ →
      aux_sym_4293 S τ c * aux_sym_6360 (S.aux_decl_164 t) ≤ aux_sym_9299 S τ c' S.P.N + C * S.P.ε * S.X.aux_sym_7933 S.P := by
  obtain ⟨C, hC, hl⟩ := aux_lem_27692 dep
  refine ⟨C + |C₀| * (2 + C), by positivity, fun S t h τ c c' hτ hcc => ?_⟩
  set b := (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ)
  have hV : 0 ≤ volume.real (aux_sym_8954 τ (c + b) (S.P.N + b)) := measureReal_nonneg
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hΔ : 1 ≤ S.P.Δ := by nlinarith [S.ok.aux_sym_7269, aux_le_lem_3439 S, S.ok.ε_pos]
  have h1 : aux_sym_4293 S τ c ≤ S.prodDef_64 * volume.real (aux_sym_8954 τ (c + b) (S.P.N + b)) :=
    measure_card_le_lem_2 (AuxNs3110.aux_le_lem_73 S) hτ.1 c S.P.N
  have h2 := mul_le_mul_of_nonneg_right (abs_le.1 (aux_le_lem_3733 h)).2 hV
  have h3 : S.P.r * volume.real (aux_sym_8954 τ (c + b) (S.P.N + b)) ≤
      aux_sym_9299 S τ (c' + 4 * b * S.P.Δ) (S.P.N + 4 * b * S.P.Δ) :=
    aux_le_lem_4711 S τ hcc (by nlinarith [mul_le_mul_of_nonneg_left hΔ hb, hb])
  have hk : 0 ≤ |C₀| * S.P.ε := mul_nonneg (abs_nonneg _) S.ok.ε_pos.le
  have h4 := hl S τ c' hτ
  have h5 := mul_le_mul_of_nonneg_left h3 hk
  have aux_sym_10106 := mul_le_mul_of_nonneg_left (show aux_sym_9299 S τ (c' + 4 * b * S.P.Δ) (S.P.N + 4 * b * S.P.Δ) ≤
    (2 + C) * S.X.aux_sym_7933 S.P by nlinarith [aux_le_lem_319 S τ c', mul_nonneg hC S.aux_lt_lem_442.le, aux_le_lem_3439 S]) hk
  linarith [mul_le_mul_of_nonneg_right h1 (aux_le_lem_9167 (S.aux_decl_164 t))]

variable (S)
theorem aux_lem_8533 (ω : ι → ℝ) (c : ℝ) (a : aux_sym_9450.aux_sym_87 dep) :
    a ∈ aux_sym_8060 (fun β : aux_sym_9450.aux_sym_384 dep => (S.p : ℝ) ^ β.1.2) (fun β => ω β.1.1) c S.P.N ↔
      aux_sym_9450.aux_sym_10383 S.p 1 a < S.P.N ∧ aux_sym_9450.aux_sym_10383 S.p ω a ≤ c := by
  rw [sum_lem_42, sum_lem_42]
  simp only [aux_sym_8060, aux_sym_8954, Set.mem_ofPred_eq, Pi.one_apply, one_mul]
  exact ⟨fun h => h.2, fun h => ⟨fun β => by positivity, h⟩⟩

theorem finrank_eq_lem_38 (t : aux_sym_9450.aux_sym_384 dep → ℕ)
    (b : Submodule (aux_sym_7328 S.p) (aux_sym_9450.aux_sym_5392 S.p dep (aux_sym_7328 S.p) S.P.N)) :
    aux_sym_6360 (S.aux_decl_364 t b) = Module.finrank (aux_sym_7328 S.p) b * aux_sym_6360 (S.aux_decl_164 t) := by
  rw [AuxNs2746.aux_decl_364, aux_eq_lem_7249, LinearEquiv.finrank_map_eq]

theorem le_of_submodule_lem_18 (t : aux_sym_9450.aux_sym_384 dep → ℕ)
    {b b' : Submodule (aux_sym_7328 S.p) (aux_sym_9450.aux_sym_5392 S.p dep (aux_sym_7328 S.p) S.P.N)} (h : b ≤ b') :
    S.aux_decl_364 t b ≤ S.aux_decl_364 t b' := by
  exact aux_lem_20460.2 fun v aux_sym_6589 => aux_lem_20460.1 le_rfl v (Submodule.map_mono h aux_sym_6589)

theorem le_of_finset_lem_135 (z : ι → ℤ) (T : Finset ι) {θ θ' : ℝ} (h : θ ≤ θ') :
    S.submoduleFinsetDef_7 z T θ ≤ S.submoduleFinsetDef_7 z T θ' := by
  rw [AuxNs2746.submoduleFinsetDef_7, AuxNs2746.submoduleFinsetDef_7, ← S.h.dist.aux_sym_10041 _ S.aux_le_lem_3434, ← S.h.dist.aux_sym_10041 _ S.aux_le_lem_3434]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a ha => le_trans ha h))

theorem finrank_eq_of_finset_lem (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (aux_sym_7328 S.p) (S.submoduleFinsetDef_7 z T θ) : ℝ) = aux_sym_4293 S (fun β => aux_sym_4076 (aux_sym_325 dep T) β) θ := by
  rw [AuxNs2746.submoduleFinsetDef_7, aux_sym_9450.finrank_le_lem_16, aux_sym_4293]
  simp_rw [of_finset_lem_210]
  congr 2
  ext a
  exact (aux_lem_8533 S (aux_sym_9450.aux_sym_5845 T) θ a).symm

theorem finrank_card_le_of_nnreal_lem (ω : ι → ℝ≥0) (γ : ℝ) : (Fintype.card (aux_sym_6119 S.p dep S.P.N) : ℝ) ≤
    Module.finrank (aux_sym_7328 S.p) (S.submoduleNnrealDef_9 ω γ) + aux_sym_4293 S (fun β => ω β.1.1) γ := by
  have hw := AuxNs3110.aux_le_lem_73 S
  rw [S.card_lem_4, AuxNs2746.submoduleNnrealDef_9, aux_sym_9450.finrank_le_lem_21, aux_sym_4293, ← Nat.cast_add, Nat.cast_le]
  refine (Set.ncard_le_ncard (fun a ha => ?_) (((aux_lem_6506 hw 0 0 S.P.N).subset
    fun a ha => AuxNs3110.aux_lem_8533.2 ha.1).union (aux_lem_6506 hw _ γ S.P.N))).trans
    (Set.ncard_union_le _ _)
  have h1 := AuxNs3110.aux_lem_8533.1 ha
  exact (le_total γ _).imp (⟨h1, ·⟩) fun h => (aux_lem_8533 S (fun l => (ω l : ℝ)) γ a).2 ⟨h1, h⟩

theorem of_finset_lem_172 {T : Finset ι} (h : (aux_sym_325 dep T).Nonempty) :
    aux_sym_7418 fun β => (aux_sym_4076 (aux_sym_325 dep T) β : ℝ) := by
  obtain ⟨β, hβ⟩ := h
  exact ⟨fun β' => by by_cases hb : β' ∈ aux_sym_325 dep T <;> simp [aux_sym_4076, hb], β, by norm_num [aux_sym_4076, hβ]⟩

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs4360
