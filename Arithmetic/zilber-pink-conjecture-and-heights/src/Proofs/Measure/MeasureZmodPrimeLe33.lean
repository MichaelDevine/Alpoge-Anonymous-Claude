module

public import Proofs.Measure.MeasurableMeasureIntegrable88

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4995
open aux_sym_10020 AuxNs355 AuxNs112
section h_step_23653
variable {p : ℕ} [Fact p.Prime]
theorem aux_le_lem_1845 {t μ : ℝ} (ht : 0 < t) (hμ : 0 < μ) :
    t ≤ aux_sym_4209.auxDef_10748 p t μ ∧ aux_sym_4209.auxDef_10748 p t μ < p * t := by
  have hq : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have e := Real.rpow_logb (by linarith) hq.ne' (div_pos ht hμ)
  have h₁ := Real.rpow_le_rpow_of_exponent_le hq.le (Int.le_ceil (Real.logb p (t / μ)))
  have h₂ := Real.rpow_lt_rpow_of_exponent_lt hq (Int.ceil_lt_add_one (Real.logb p (t / μ)))
  rw [Real.rpow_intCast, e] at h₁
  rw [Real.rpow_intCast, Real.rpow_add_one (by linarith), e] at h₂
  simp only [aux_sym_4209.auxDef_10748, ht.ne', ↓reduceIte]
  have h₃ : μ * ((t / μ) * p) = p * t := by field_simp
  exact ⟨(div_le_iff₀' hμ).1 h₁, by nlinarith⟩
theorem aux_eq_lem_7126 (γ : aux_sym_4209 (p := p)) {μ : ℝ} (hμ : μ ∈ Ico (1 : ℝ) p) :
    (γ.aux_sym_145.1 μ : ℝ) = aux_sym_4209.auxDef_10748 p (γ.1 μ) μ := by
  refine Real.coe_toNNReal _ ?_
  unfold aux_sym_4209.auxDef_10748; split_ifs
  exacts [le_rfl, mul_nonneg (by linarith [hμ.1]) (zpow_nonneg (Nat.cast_nonneg _) _)]
theorem aux_lem_30189 (γ : aux_sym_4209 (p := p)) : auxDef_327 γ.aux_sym_145 := fun μ hμ => by
  have h := aux_eq_lem_7126 γ hμ
  unfold aux_sym_4209.auxDef_10748 at h; split_ifs at h
  exacts [.inl (by exact_mod_cast h), .inr ⟨_, h⟩]
theorem aux_lem_14882 (γ : aux_sym_4209 (p := p)) (μ : ℝ) (hμ : μ ∈ Ico (1 : ℝ) p) :
    γ.aux_sym_145.1 μ ≤ (γ.smul p).1 μ ∧ (γ.smul p).1 μ ≤ p * γ.aux_sym_145.1 μ := by
  rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, aux_eq_lem_2, NNReal.coe_mul, NNReal.coe_mul,
    aux_eq_lem_7126 γ hμ, NNReal.coe_natCast]
  rcases (γ.1 μ).coe_nonneg.eq_or_lt with h0 | h0
  · simp [← h0, aux_sym_4209.auxDef_10748]
  · have h := aux_le_lem_1845 (p := p) h0 (one_pos.trans_le hμ.1)
    exact ⟨by linarith, mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg p)⟩
end h_step_23653
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {X : AuxNs112 a} {B : AuxNs6157 X}
theorem lt_of_nnreal_lem_2 {l : ℝ≥0} (hl : measureNnrealDef p B.m l) : ∀ᵐ μ ∂B.m,
    (aux_sym_4209.const (p := p) l).aux_sym_145.1 μ < ((aux_sym_4209.const (p := p) l).smul p).1 μ ∧
      ((aux_sym_4209.const (p := p) l).smul p).1 μ < p * (aux_sym_4209.const (p := p) l).aux_sym_145.1 μ := by
  filter_upwards [aux_mem_lem_2500 B, measure_eq_zero_iff_ae_notMem.1 hl.2] with μ hμ aux_sym_8036
  have h := aux_le_lem_1845 (p := p) (NNReal.coe_pos.2 hl.1) (one_pos.trans_le hμ.1)
  have hne' : aux_sym_4209.auxDef_10748 p l μ ≠ l := aux_sym_8036
  rw [← NNReal.coe_lt_coe, ← NNReal.coe_lt_coe, aux_eq_lem_2, NNReal.coe_mul, NNReal.coe_mul,
    aux_eq_lem_7126 _ hμ, NNReal.coe_natCast]
  exact ⟨h.2, mul_lt_mul_of_pos_left (h.1.lt_of_ne hne'.symm)
    (Nat.cast_pos.2 (Fact.out : p.Prime).pos)⟩
def aux_decl_327 (a : AuxStruct247 (AuxNs6406 p) M) (z₀ : M.F) (s : OnePoint (ZMod p)) : M.F := a.aux_sym_4638 (zmodDef_63 s) z₀
variable {z₀ : M.F}
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem aux_eq_lem_15642 (W : AuxNs112 a) (s) : aux_sym_6129 (aux_decl_327 a z₀ s) (W.F (zmodDef_275 s)) = aux_sym_6129 z₀ (W.f 0) ∧
    aux_sym_6129 (aux_decl_327 a z₀ s) (W.F (aux_decl_796 s)) = aux_sym_6129 z₀ (W.f 1) ∧
      aux_sym_6129 (aux_decl_327 a z₀ s) (W.H (auxDef_13650 s)) = aux_sym_6129 z₀ (W.h 1) := by
  have hF : ∀ i, W.F ((zmodDef_63 s).1 (e p i)) = a.aux_sym_4638 (zmodDef_63 s) (W.f i) := fun i =>
    (W.fld_196 _ _ (aux_ne_zero_lem_5 i)).symm
  have hH : W.H (auxDef_13650 s) = a.aux_sym_4638 (zmodDef_63 s) (W.h 1) := by
    rw [W.fld_2958 _ _ (aux_lem_23404 1), ← eq_of_zmod_lem_119 s]
  simp only [aux_decl_327, ← eq_of_zmod_lem_379 s, ← eq_of_zmod_lem_15 s, hF, hH, AuxStruct247.aux_sym_4638, aux_eq_lem_5471, and_self]
def AuxNs10 (B : AuxNs6157 X) (z₀ : M.F) : Prop :=
  ∀ δ, aux_sym_6129 z₀ ((B.aux_sym_8338 δ).f 1) = 0 ∧ aux_sym_6129 z₀ ((B.aux_sym_8338 δ).h 1) = 0
theorem AuxNs10.aux_sym_4169 (h : AuxNs10 B z₀) : AuxNs1832 B (aux_decl_327 a z₀) := fun δ s =>
  ⟨(aux_eq_lem_15642 _ s).2.1.trans (h δ).1, (aux_eq_lem_15642 _ s).2.2.trans (h δ).2⟩
theorem AuxNs10.aux_lem_1675 (h : AuxNs10 B z₀) (c ψ) : aux_sym_1629 (aux_decl_327 a z₀) c (AuxNs343.init (aux_mem_lem_1769 B)) ψ =
    (p + 1) * (aux_sym_6129 z₀ ((B.aux_sym_8338 ψ).f 0) - aux_sym_1324 (B.aux_sym_8338 ψ) (B.aux_sym_8338 c)) := by
  have hs : ∀ s, aux_sym_6129 ((AuxNs343.init (aux_mem_lem_1769 B)).d.aux_sym_4638 (aux_decl_327 a z₀ s))
      ((AuxNs343.init (aux_mem_lem_1769 B)).d.aux_sym_4638 (B.aux_sym_8338 ψ).V) = aux_sym_6129 z₀ ((B.aux_sym_8338 ψ).f 0) := fun s =>
    (h.aux_sym_4169.aux_lem_18995 _ ψ s).trans (aux_eq_lem_15642 _ s).1
  rw [aux_sym_1629, aux_sym_2654, Finset.sum_congr rfl fun s _ => hs s, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_eq_lem_126, mul_sub]
theorem aux_lem_1085 (c) : aux_sym_8227 B (aux_decl_327 a z₀) c =
    ((p + 1) ^ 2 * aux_sym_2804 z₀ ^ 2 - aux_sym_10836 (aux_decl_327 a z₀) ^ 2) / 2 - p * aux_sym_2804 ((B.aux_sym_8338 c).f 0) ^ 2 := by
  rw [aux_sym_8227, Finset.sum_congr rfl fun s _ => by rw [aux_decl_327, AuxStruct247.aux_sym_4638, aux_eq_lem_7493], Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, card_eq_lem_126]
  ring
variable [IsAlgClosed K] (hM : M.aux_sym_127 = 1) (h : AuxNs10 B z₀)
include hM h
theorem AuxNs10.aux_le_lem_4931 (γ : aux_sym_4209 (p := p)) : p * ((p + 1) * (aux_sym_6129 z₀ ((B.aux_sym_8338 γ).f 0) -
    aux_sym_1324 (B.aux_sym_8338 γ) (B.aux_sym_8338 γ.aux_sym_145))) ≤ aux_sym_8227 B (aux_decl_327 a z₀) γ.aux_sym_145 := by
  have hb := aux_lem_21377 hM h.aux_sym_4169 (aux_lem_30189 γ) (ψ := γ.smul p) (fun μ hμ => aux_lem_14882 γ μ hμ)
    (AuxNs343.init (aux_mem_lem_1769 B))
  rwa [eq_of_nnreal_lem_474, h.aux_lem_1675, NNReal.coe_natCast] at hb
variable {l : ℝ≥0} (hl : measureNnrealDef p B.m l) {E : ℝ}
  (hE : E ≤ aux_sym_6129 z₀ ((B.aux_sym_8338 (.const l)).f 0) - aux_sym_1324 (B.aux_sym_8338 (.const l)) (B.aux_sym_8338 (aux_sym_4209.const l).aux_sym_145))
  (hcap : aux_sym_8227 B (aux_decl_327 a z₀) (aux_sym_4209.const l).aux_sym_145 ≤ p * ((p + 1) * E))
include hl hE hcap
omit hE in
private theorem AuxNs10.aux_sym_3679 {η : ℝ} (hη : 0 < η) : ∃ ε : ℝ, 0 < ε ∧ ε < p * l ∧ ∀ ψ : aux_sym_4209 (p := p),
    (∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - p * l| ≤ ε) → AuxNs203 B (aux_decl_327 a z₀) (aux_sym_4209.const l).aux_sym_145 ψ
      (p * ((p + 1) * E) + η * ε) := by
  have aux_sym_398 := eventually_nhds_le_lem_4 hM h.aux_sym_4169 (aux_lem_30189 _) (h_step_36782 := (aux_sym_4209.const l).smul p)
    (fun μ hμ => aux_lem_14882 _ μ hμ) (lt_of_nnreal_lem_2 hl) hη
  obtain ⟨ε, hε, hε₀⟩ := (aux_sym_398.and (Ioo_mem_nhdsGT (show (0 : ℝ) < p * l by
    have := (Fact.out : p.Prime).pos; have := hl.1; positivity))).exists
  exact ⟨ε, hε₀.1, hε₀.2, fun ψ hψ σ => ((hε ψ fun μ hμ => by
    rw [aux_eq_lem_2, NNReal.coe_mul, NNReal.coe_natCast]; exact hψ μ hμ) σ).trans (by linarith)⟩
private theorem AuxNs10.aux_eq_zero_lem_13 : E = 0 := by
  by_contra h_step_4308
  have h_step_17229 : (0 : ℝ) < l := hl.1
  have hA : 0 < (p + 1) * |E| := by have := abs_pos.2 h_step_4308; positivity
  obtain ⟨ε, hε, hεp, hb⟩ := h.aux_sym_3679 hM hl hcap (η := (p + 1) * |E| / (2 * l)) (by positivity)
  set τ : ℝ≥0 := ⟨ε / l, by positivity⟩
  have hτ : (τ : ℝ) * l = ε := div_mul_cancel₀ _ h_step_17229.ne'
  have h_step_30769 : τ ≤ p := by
    rw [← NNReal.coe_le_coe, NNReal.coe_natCast]; exact (div_le_iff₀ h_step_17229).2 hεp.le
  have key : ∀ s : ℝ≥0, |(s : ℝ) - p| ≤ τ →
      s * ((p + 1) * E) ≤ p * ((p + 1) * E) + (p + 1) * |E| * τ / 2 :=
    fun s hs => by
    have h₁ := hb ((aux_sym_4209.const l).smul s) (fun μ _ => by
      simp only [aux_eq_lem_2, NNReal.coe_mul]
      change |(s : ℝ) * l - p * l| ≤ ε
      rw [← hτ, show (s : ℝ) * l - p * l = (s - p) * l by ring, abs_mul, abs_of_pos h_step_17229]
      exact mul_le_mul_of_nonneg_right hs h_step_17229.le) (AuxNs343.init (aux_mem_lem_1769 B))
    rw [eq_of_nnreal_lem_474, h.aux_lem_1675, ← hτ] at h₁
    have e : (p + 1) * |E| / (2 * l) * (τ * l) = (p + 1) * |E| * τ / 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ p + 1))
      s.coe_nonneg]
  have h₁ := key (p + τ) (by simp)
  have h₂ := key (p - τ) (by rw [NNReal.coe_sub h_step_30769]; simp)
  rw [NNReal.coe_sub h_step_30769] at h₂
  push_cast at h₁ h₂
  have h₃ := mul_pos hA (show (0 : ℝ) < τ from div_pos hε h_step_17229)
  rcases abs_cases E with ⟨h_step_42058, -⟩ | ⟨h_step_42058, -⟩ <;> rw [h_step_42058] at h₁ h₂ h₃ <;> nlinarith
theorem AuxNs10.aux_le_lem_99 : E ≤ 0 := (h.aux_eq_zero_lem_13 hM hl hE hcap).le
theorem AuxNs10.aux_le_lem_5873 :
    0 ≤ aux_sym_1629 (aux_decl_327 a z₀) (aux_sym_4209.const l).aux_sym_145 (AuxNs343.init (aux_mem_lem_1769 B)) (aux_sym_4209.const l).aux_sym_145 := by
  set c := (aux_sym_4209.const (p := p) l).aux_sym_145
  set N := aux_sym_1629 (aux_decl_327 a z₀) c (AuxNs343.init (aux_mem_lem_1769 B)) c
  by_contra! hN
  have aux_sym_7039 : (0 : ℝ) < p * l := by have := (Fact.out : p.Prime).pos; have := hl.1; positivity
  obtain ⟨ε, hε, hεp, hb⟩ := h.aux_sym_3679 hM hl hcap (η := -N / (2 * (p * l)))
    (by have := neg_pos.2 hN; positivity)
  set τ : ℝ≥0 := ⟨ε / (p * l), by positivity⟩
  have hτ : (τ : ℝ) * (p * l) = ε := div_mul_cancel₀ _ aux_sym_7039.ne'
  have hcle : ∀ μ ∈ Ico (1 : ℝ) p, (c.1 μ : ℝ) ≤ p * l := fun μ hμ => by
    have h₁ := NNReal.coe_le_coe.2 (aux_lem_14882 (aux_sym_4209.const l) μ hμ).1
    rwa [aux_eq_lem_2, NNReal.coe_mul, NNReal.coe_natCast] at h₁
  have hle : ∀ μ ∈ Ico (1 : ℝ) p, (c.smul τ).1 μ ≤ ((aux_sym_4209.const (p := p) l).smul p).1 μ :=
    fun μ hμ => by
    have h₁ : (τ : ℝ) * c.1 μ ≤ p * l := by
      nlinarith [mul_le_mul_of_nonneg_left (hcle μ hμ) τ.coe_nonneg]
    rwa [← NNReal.coe_le_coe, aux_eq_lem_2, aux_eq_lem_2, NNReal.coe_mul, NNReal.coe_mul,
      NNReal.coe_natCast]
  have hs := aux_lem_10236 B (h_step_36782 := ((aux_sym_4209.const l).smul p).aux_decl_180 (c.smul τ)) (ψ₁ := c.smul τ)
    (ψ := (aux_sym_4209.const l).smul p) fun μ hμ => (tsub_add_cancel_of_le (hle μ hμ)).symm
  have h₁ := (hb (((aux_sym_4209.const l).smul p).aux_decl_180 (c.smul τ)) fun μ hμ => by
    rw [aux_eq_lem_193, NNReal.coe_sub (hle μ hμ), aux_eq_lem_2, aux_eq_lem_2, NNReal.coe_mul,
      NNReal.coe_mul, NNReal.coe_natCast]
    change |(p : ℝ) * l - τ * c.1 μ - p * l| ≤ ε
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity), ← hτ]
    exact mul_le_mul_of_nonneg_left (hcle μ hμ) τ.coe_nonneg).aux_lem_398 hs
    (AuxNs343.init (aux_mem_lem_1769 B))
  rw [eq_of_nnreal_lem_474, eq_of_nnreal_lem_474, h.aux_lem_1675 c (aux_sym_4209.const l), NNReal.coe_natCast, ← hτ] at h₁
  change _ ≤ _ + _ + τ * N at h₁
  have e : -N / (2 * (p * l)) * (τ * (p * l)) = -N * τ / 2 := by
    rw [div_mul_eq_mul_div, show -N * (τ * (p * l)) = -N * τ * (p * l) by ring,
      mul_div_mul_right _ _ aux_sym_7039.ne']
  nlinarith [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ p + 1))
    (Nat.cast_nonneg (α := ℝ) p), mul_pos (neg_pos.2 hN) (show (0 : ℝ) < τ from div_pos hε aux_sym_7039)]
theorem AuxNs10.aux_eq_zero_lem_1198 : aux_sym_2804 ((B.aux_sym_8338 (aux_sym_4209.const l).aux_sym_145).f 0) ^ 2 ≤
    aux_sym_6129 z₀ ((B.aux_sym_8338 (aux_sym_4209.const l).aux_sym_145).f 0) ∧ E = 0 := by
  have hN := h.aux_le_lem_5873 hM hl hE hcap
  rw [h.aux_lem_1675, aux_sym_1324, aux_sym_2604] at hN
  exact ⟨by nlinarith [show (0 : ℝ) < p + 1 by positivity], h.aux_eq_zero_lem_13 hM hl hE hcap⟩
end aux_sym_4249.aux_sym_1256.AuxNs4995
