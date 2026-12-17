module

public import Proofs.Measure.MeasurableMeasureIntegrable17

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4995
open aux_sym_10020 AuxNs355 AuxNs112

section h_step_23653
variable {p : ℕ} [Fact p.Prime]
theorem aux_le_lem_1845 {t μ : ℝ} (ht : 0 < t) (hμ : 0 < μ) : t ≤ aux_sym_4209.auxDef_10748 p t μ ∧ aux_sym_4209.auxDef_10748 p t μ < p * t := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hx : 0 < t / μ := div_pos ht hμ
  have e : (p : ℝ) ^ Real.logb p (t / μ) = t / μ := Real.rpow_logb (by linarith) hp.ne' hx
  have h₁ := Real.rpow_le_rpow_of_exponent_le hp.le (Int.le_ceil (Real.logb p (t / μ)))
  have h₂ := Real.rpow_lt_rpow_of_exponent_lt hp (Int.ceil_lt_add_one (Real.logb p (t / μ)))
  rw [Real.rpow_add_one (by linarith), e, Real.rpow_intCast, div_mul_eq_mul_div, lt_div_iff₀ hμ] at h₂
  rw [e, Real.rpow_intCast, div_le_iff₀ hμ] at h₁
  rw [aux_sym_4209.auxDef_10748, ite_eq_right ht.ne']
  constructor <;> linarith
theorem aux_eq_lem_7126 (γ : aux_sym_4209 (p := p)) {μ : ℝ} (hμ : μ ∈ Ico (1 : ℝ) p) :
    (γ.aux_sym_145.1 μ : ℝ) = aux_sym_4209.auxDef_10748 p (γ.1 μ) μ := by
  refine Real.coe_toNNReal _ ?_
  have : 0 ≤ μ := zero_le_one.trans hμ.1
  rw [aux_sym_4209.auxDef_10748]
  split_ifs <;> positivity
theorem aux_lem_30189 (γ : aux_sym_4209 (p := p)) : auxDef_327 γ.aux_sym_145 := fun μ hμ => by
  have h := aux_eq_lem_7126 γ hμ
  rw [aux_sym_4209.auxDef_10748] at h
  split_ifs at h
  exacts [.inl (NNReal.coe_eq_zero.1 h), .inr ⟨_, h⟩]
theorem aux_lem_14882 (γ : aux_sym_4209 (p := p)) (μ : ℝ) (hμ : μ ∈ Ico (1 : ℝ) p) :
    γ.aux_sym_145.1 μ ≤ (γ.smul p).1 μ ∧ (γ.smul p).1 μ ≤ p * γ.aux_sym_145.1 μ := by
  rw [aux_eq_lem_2]
  rcases eq_or_ne (γ.1 μ) 0 with h | h
  · have h₀ : γ.aux_sym_145.1 μ = 0 := NNReal.coe_eq_zero.1 (by rw [aux_eq_lem_7126 γ hμ, h, aux_sym_4209.auxDef_10748]; simp)
    simp [h, h₀]
  · have h₁ := aux_le_lem_1845 (p := p) (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h)) (one_pos.trans_le hμ.1)
    rw [← aux_eq_lem_7126 γ hμ] at h₁
    exact ⟨by exact_mod_cast h₁.2.le, mul_le_mul_right (NNReal.coe_le_coe.1 h₁.1) _⟩
end h_step_23653

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {X : AuxNs112 a} {B : AuxNs6157 X}
theorem lt_of_nnreal_lem_2 {l : ℝ≥0} (hl : measureNnrealDef p B.m l) : ∀ᵐ μ ∂B.m,
    (aux_sym_4209.const (p := p) l).aux_sym_145.1 μ < ((aux_sym_4209.const (p := p) l).smul p).1 μ ∧
      ((aux_sym_4209.const (p := p) l).smul p).1 μ < p * (aux_sym_4209.const (p := p) l).aux_sym_145.1 μ := by
  have hp : (0 : ℝ≥0) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  filter_upwards [aux_mem_lem_2500 B, measure_eq_zero_iff_ae_notMem.1 hl.2] with μ hμ aux_sym_8036
  have h₁ := aux_le_lem_1845 (p := p) (NNReal.coe_pos.2 hl.1) (one_pos.trans_le hμ.1)
  have h₂ := aux_eq_lem_7126 (aux_sym_4209.const (p := p) l) hμ
  change _ = aux_sym_4209.auxDef_10748 p l μ at h₂
  have h₃ : (l : ℝ) < (aux_sym_4209.const (p := p) l).aux_sym_145.1 μ := h₂ ▸ lt_of_le_of_ne h₁.1 (Ne.symm aux_sym_8036)
  rw [← h₂] at h₁
  change _ < p * l ∧ p * l < _
  exact ⟨by exact_mod_cast h₁.2, mul_lt_mul_of_pos_left (NNReal.coe_lt_coe.1 h₃) hp⟩

def aux_decl_327 (a : AuxStruct247 (AuxNs6406 p) M) (z₀ : M.F) (s : OnePoint (ZMod p)) : M.F := a.aux_sym_4638 (zmodDef_63 s) z₀
variable {z₀ : M.F}
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem aux_eq_lem_15642 (W : AuxNs112 a) (s) : aux_sym_6129 (aux_decl_327 a z₀ s) (W.F (zmodDef_275 s)) = aux_sym_6129 z₀ (W.f 0) ∧
    aux_sym_6129 (aux_decl_327 a z₀ s) (W.F (aux_decl_796 s)) = aux_sym_6129 z₀ (W.f 1) ∧ aux_sym_6129 (aux_decl_327 a z₀ s) (W.H (auxDef_13650 s)) = aux_sym_6129 z₀ (W.h 1) := by
  rw [← eq_of_zmod_lem_379, ← eq_of_zmod_lem_15, ← eq_of_zmod_lem_119, ← W.fld_196 _ _ (aux_ne_zero_lem_5 0), ← W.fld_196 _ _ (aux_ne_zero_lem_5 1),
    ← W.fld_2958 _ _ (aux_lem_23404 1)]
  exact ⟨aux_eq_lem_5471 _ _ _ _, aux_eq_lem_5471 _ _ _ _, aux_eq_lem_5471 _ _ _ _⟩
def AuxNs10 (B : AuxNs6157 X) (z₀ : M.F) : Prop := ∀ δ, aux_sym_6129 z₀ ((B.aux_sym_8338 δ).f 1) = 0 ∧ aux_sym_6129 z₀ ((B.aux_sym_8338 δ).h 1) = 0
theorem AuxNs10.aux_sym_4169 (h : AuxNs10 B z₀) : AuxNs1832 B (aux_decl_327 a z₀) := fun δ s =>
  ⟨(aux_eq_lem_15642 _ s).2.1.trans (h δ).1, (aux_eq_lem_15642 _ s).2.2.trans (h δ).2⟩
theorem AuxNs10.aux_lem_1675 (h : AuxNs10 B z₀) (c ψ) : aux_sym_1629 (aux_decl_327 a z₀) c (AuxNs343.init (aux_mem_lem_1769 B)) ψ =
    (p + 1) * (aux_sym_6129 z₀ ((B.aux_sym_8338 ψ).f 0) - aux_sym_1324 (B.aux_sym_8338 ψ) (B.aux_sym_8338 c)) := by
  have h₁ := fun s => h.aux_sym_4169.aux_lem_18995 (AuxNs343.init (aux_mem_lem_1769 B)) ψ s
  have h₂ : ∀ s, aux_sym_6129 ((AuxNs343.init (aux_mem_lem_1769 B)).d.aux_sym_4638 (aux_decl_327 a z₀ s))
      ((AuxNs343.init (aux_mem_lem_1769 B)).d.aux_sym_4638 ((B.aux_sym_8338 ψ).F (zmodDef_275 s))) = aux_sym_6129 z₀ ((B.aux_sym_8338 ψ).f 0) := fun s => by
    rw [AuxNs343.aux_eq_lem_5065, AuxNs343.aux_eq_lem_5065]
    exact (aux_eq_lem_15642 (B.aux_sym_8338 ψ) s).1
  rw [aux_sym_1629, aux_sym_2654, Finset.sum_congr rfl fun s _ => (h₁ s).trans (h₂ s), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_eq_lem_126, mul_sub]
theorem aux_lem_1085 (c) : aux_sym_8227 B (aux_decl_327 a z₀) c =
    ((p + 1) ^ 2 * aux_sym_2804 z₀ ^ 2 - aux_sym_10836 (aux_decl_327 a z₀) ^ 2) / 2 - p * aux_sym_2804 ((B.aux_sym_8338 c).f 0) ^ 2 := by
  have h : ∀ s, aux_sym_2804 (aux_decl_327 a z₀ s) = aux_sym_2804 z₀ := fun s => aux_eq_lem_7493 _ (a.aux_sym_6360 _ Unit) _
  simp only [aux_sym_8227, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_eq_lem_126]
  ring

variable [IsAlgClosed K] (hM : M.aux_sym_127 = 1) (h : AuxNs10 B z₀)
include hM h
theorem AuxNs10.aux_le_lem_4931 (γ : aux_sym_4209 (p := p)) :
    p * ((p + 1) * (aux_sym_6129 z₀ ((B.aux_sym_8338 γ).f 0) - aux_sym_1324 (B.aux_sym_8338 γ) (B.aux_sym_8338 γ.aux_sym_145))) ≤ aux_sym_8227 B (aux_decl_327 a z₀) γ.aux_sym_145 := by
  have h₁ := aux_lem_21377 hM h.aux_sym_4169 (aux_lem_30189 γ) (aux_lem_14882 γ) (AuxNs343.init (aux_mem_lem_1769 B))
  rwa [eq_of_nnreal_lem_474, h.aux_lem_1675, NNReal.coe_natCast] at h₁

variable {l : ℝ≥0} (hl : measureNnrealDef p B.m l) {E : ℝ}
  (hE : E ≤ aux_sym_6129 z₀ ((B.aux_sym_8338 (.const l)).f 0) - aux_sym_1324 (B.aux_sym_8338 (.const l)) (B.aux_sym_8338 (aux_sym_4209.const l).aux_sym_145))
  (hcap : aux_sym_8227 B (aux_decl_327 a z₀) (aux_sym_4209.const l).aux_sym_145 ≤ p * ((p + 1) * E))
include hl hE hcap
theorem AuxNs10.aux_le_lem_99 : E ≤ 0 := by
  have hl₀ : (0 : ℝ) < l := hl.1
  have hk : (0 : ℝ) < p + 1 := by positivity
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, hε₀⟩ := ((eventually_nhds_le_lem_4 hM h.aux_sym_4169 (aux_lem_30189 _) (aux_lem_14882 (.const l)) (lt_of_nnreal_lem_2 hl)
    (div_pos hη hl₀)).and self_mem_nhdsWithin).exists
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ) = ε / l := ⟨⟨_, (div_pos hε₀ hl₀).le⟩, rfl⟩
  have ht₀ : (0 : ℝ) < t := ht ▸ div_pos hε₀ hl₀
  have aux_sym_3877 : ε = t * l := by rw [ht]; field_simp
  have h₁ := hε ((aux_sym_4209.const l).smul (p + t)) (fun μ _ => by
    change |(((p + t) * l : ℝ≥0) : ℝ) - ((p * l : ℝ≥0) : ℝ)| ≤ ε
    push_cast
    rw [show ((p : ℝ) + t) * l - p * l = ε by rw [aux_sym_3877]; ring, abs_of_pos hε₀]) (AuxNs343.init (aux_mem_lem_1769 B))
  rw [eq_of_nnreal_lem_474, h.aux_lem_1675, show η / l * ε = t * η by rw [aux_sym_3877]; field_simp] at h₁
  push_cast at h₁
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hk.le) (show (0 : ℝ) ≤ p + t by positivity)
  have h₃ : (p + 1) * E ≤ η := le_of_mul_le_mul_left (by linarith) ht₀
  by_contra hc
  nlinarith [Nat.cast_nonneg (α := ℝ) p]

theorem AuxNs10.aux_le_lem_5873 :
    0 ≤ aux_sym_1629 (aux_decl_327 a z₀) (aux_sym_4209.const l).aux_sym_145 (AuxNs343.init (aux_mem_lem_1769 B)) (aux_sym_4209.const l).aux_sym_145 := by
  have hR : (0 : ℝ) < p * l := mul_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) hl.1
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, hε₀, hε₁⟩ := ((eventually_nhds_le_lem_4 hM h.aux_sym_4169 (aux_lem_30189 _) (aux_lem_14882 (.const l)) (lt_of_nnreal_lem_2 hl)
    (div_pos hη hR)).and (Ioc_mem_nhdsGT hR)).exists
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ) = ε / (p * l) := ⟨⟨_, (div_pos hε₀ hR).le⟩, rfl⟩
  have ht₀ : (0 : ℝ) < t := ht ▸ div_pos hε₀ hR
  have ht₁ : t ≤ 1 := NNReal.coe_le_coe.1 (ht ▸ (div_le_one hR).2 hε₁)
  have aux_sym_3877 : ε = t * (p * l) := by rw [ht, div_mul_cancel₀ _ hR.ne']
  set c := (aux_sym_4209.const (p := p) l).aux_sym_145 with hc
  set h_step_36782 := (aux_sym_4209.const (p := p) l).smul p with h_step_45523
  have hle : ∀ μ ∈ Ico (1 : ℝ) p, (c.smul t).1 μ ≤ h_step_36782.1 μ := fun μ hμ =>
    (mul_le_of_le_one_left zero_le ht₁).trans (aux_lem_14882 _ μ hμ).1
  have h₁ := (hε (h_step_36782.aux_decl_180 (c.smul t)) fun μ hμ => by
    have h₂ : (c.1 μ : ℝ) ≤ p * l := by exact_mod_cast (aux_lem_14882 _ μ hμ).1
    rw [aux_eq_lem_193, NNReal.coe_sub (hle μ hμ), sub_sub_cancel_left, abs_neg, aux_eq_lem_2, NNReal.coe_mul,
      abs_of_nonneg (by positivity), aux_sym_3877]
    exact mul_le_mul_of_nonneg_left h₂ ht₀.le).aux_lem_398
    (aux_lem_10236 B (ψ := h_step_36782) fun μ hμ => (tsub_add_cancel_of_le (hle μ hμ)).symm) (AuxNs343.init (aux_mem_lem_1769 B))
  rw [h_step_45523, eq_of_nnreal_lem_474, eq_of_nnreal_lem_474, h.aux_lem_1675 _ (.const l), NNReal.coe_natCast,
    show η / (p * l) * ε = t * η by rw [aux_sym_3877, mul_left_comm, div_mul_cancel₀ _ hR.ne']] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ p + 1 by positivity))
    (Nat.cast_nonneg (α := ℝ) p)
  exact nonneg_of_mul_nonneg_right (by linarith) ht₀

theorem AuxNs10.aux_eq_zero_lem_1198 :
    aux_sym_2804 ((B.aux_sym_8338 (aux_sym_4209.const l).aux_sym_145).f 0) ^ 2 ≤ aux_sym_6129 z₀ ((B.aux_sym_8338 (aux_sym_4209.const l).aux_sym_145).f 0) ∧ E = 0 := by
  have hp : (1 : ℝ≥0) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  have hk : (0 : ℝ) < p + 1 := by positivity
  have h₁ := h.aux_le_lem_5873 hM hl hE hcap
  have h₂ := aux_lem_21377 hM h.aux_sym_4169 (aux_lem_30189 (.const l)) (ψ := (aux_sym_4209.const l).aux_sym_145)
    (fun μ _ => ⟨le_rfl, le_mul_of_one_le_left zero_le hp⟩) (AuxNs343.init (aux_mem_lem_1769 B))
  have h₃ : 0 ≤ E := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right (h₁.trans (h₂.trans hcap))
    (Nat.cast_pos.2 (Fact.out : p.Prime).pos)) hk
  rw [h.aux_lem_1675, aux_sym_1324, aux_sym_2604] at h₁
  exact ⟨sub_nonneg.1 (nonneg_of_mul_nonneg_right h₁ hk), le_antisymm (h.aux_le_lem_99 hM hl hE hcap) h₃⟩

end aux_sym_4249.aux_sym_1256.AuxNs4995
