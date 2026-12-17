module

public import Proofs.Submodule.SubmoduleLinIndepZmod2
public import Proofs.Measure.MeasurableMeasureIntegral74

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4995
open aux_sym_10020 AuxNs355 AuxNs112
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {X : AuxNs112 a} (B : AuxNs6157 X)
def auxDef_5465 : Set (M.F × M.F) :=
  {g | ∃ δ : aux_sym_4209 (p := p), (∃ s t, s ≠ t ∧ g = ((B.aux_sym_8338 δ).aux_sym_9018 s, (B.aux_sym_8338 δ).aux_sym_9018 t)) ∨
    (∃ s, g = ((B.aux_sym_8338 δ).F (aux_decl_796 s), (B.aux_sym_8338 δ).H (auxDef_13650 s))) ∨
      g = ((B.aux_sym_8338 δ).V, (B.aux_sym_8338 δ).V')}
theorem aux_mem_lem_402 (δ) {s t} (h : s ≠ t) : ((B.aux_sym_8338 δ).aux_sym_9018 s, (B.aux_sym_8338 δ).aux_sym_9018 t) ∈ auxDef_5465 B :=
  ⟨δ, .inl ⟨s, t, h, rfl⟩⟩
theorem aux_mem_lem_2599 (δ s) : ((B.aux_sym_8338 δ).F (aux_decl_796 s), (B.aux_sym_8338 δ).H (auxDef_13650 s)) ∈ auxDef_5465 B :=
  ⟨δ, .inr (.inl ⟨s, rfl⟩)⟩
theorem aux_mem_lem_1412 (δ) : ((B.aux_sym_8338 δ).V, (B.aux_sym_8338 δ).V') ∈ auxDef_5465 B := ⟨δ, .inr (.inr rfl)⟩
theorem aux_mem_lem_1769 : ∀ g ∈ auxDef_5465 B, aux_sym_6440.aux_sym_9799 g.1 g.2 := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  · exact (B.aux_sym_8338 δ).aux_lem_15396 h
  · exact (B.aux_sym_8338 δ).aux_sym_1109 (of_zmod_lem_49 s) (ne_zero_of_zmod_lem_4 s)
  · exact (B.aux_sym_8338 δ).aux_lem_27520
theorem aux_lem_23706 (δ ψ s) :
    aux_sym_6440.AuxNs5301 ((B.aux_sym_8338 δ).F (aux_decl_796 s)) ((B.aux_sym_8338 δ).H (auxDef_13650 s)) ((B.aux_sym_8338 ψ).F (zmodDef_275 s)) :=
  (B.aux_sym_258 ψ δ).of_zmod_lem_89 (of_zmod_lem_49 s) (ne_zero_of_zmod_lem_4 s) (ne_zero_of_zmod_lem_21 s)
    (.inl (eq_zero_of_zmod_lem_12 s))
theorem aux_mem_lem_69 (ψ) : ∀ g ∈ auxDef_5465 B, aux_sym_6440.AuxNs5301 g.1 g.2 (B.aux_sym_8338 ψ).V := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  · have k := (B.aux_sym_258 δ ψ).aux_lem_11901
    have o : aux_sym_6440.aux_sym_9799 ((B.aux_sym_8338 δ).aux_sym_9018 s) ((B.aux_sym_8338 δ).aux_sym_9018 t) := (B.aux_sym_8338 δ).aux_lem_15396 h
    refine (o.aux_sym_6701 _).2 (le_antisymm (o.aux_le_lem_6218 _) ?_)
    linarith [o.aux_le_lem_6218 (B.aux_sym_8338 ψ).V', ((B.aux_sym_8338 ψ).aux_lem_27520.aux_sym_6701 _).1 (k s).1,
      ((B.aux_sym_8338 ψ).aux_lem_27520.aux_sym_6701 _).1 (k t).1, aux_sym_876 ((B.aux_sym_8338 δ).aux_sym_9018 s) (B.aux_sym_8338 ψ).V,
      aux_sym_876 ((B.aux_sym_8338 δ).aux_sym_9018 s) (B.aux_sym_8338 ψ).V', aux_sym_876 ((B.aux_sym_8338 δ).aux_sym_9018 t) (B.aux_sym_8338 ψ).V,
      aux_sym_876 ((B.aux_sym_8338 δ).aux_sym_9018 t) (B.aux_sym_8338 ψ).V']
  · rw [AuxNs4995.aux_eq_lem_8122 _ s]
    exact ((B.aux_sym_8338 δ).aux_sym_1109 (of_zmod_lem_49 s) (ne_zero_of_zmod_lem_4 s)).aux_lem_29127
      (aux_lem_23706 B δ ψ s)
      ((B.aux_sym_258 ψ δ).of_zmod_lem_89 (of_zmod_lem_49 s) (ne_zero_of_zmod_lem_4 s) (ne_zero_of_zmod_lem_15 s)
        (.inr ⟨1, (one_smul _ _).symm⟩))
  · have k := (B.aux_sym_258 ψ δ).aux_lem_11901
    exact (B.aux_sym_8338 δ).aux_lem_27520.aux_lem_29127 (by simpa only [zmod_eq_lem_25] using (k (0 : ZMod p)).2.1)
      (k OnePoint.infty).2.1
def AuxNs1832 (z : OnePoint (ZMod p) → M.F) : Prop :=
  ∀ δ s, aux_sym_6129 (z s) ((B.aux_sym_8338 δ).F (aux_decl_796 s)) = 0 ∧ aux_sym_6129 (z s) ((B.aux_sym_8338 δ).H (auxDef_13650 s)) = 0
variable {B} {z : OnePoint (ZMod p) → M.F}
theorem AuxNs1832.aux_sym_10934 (hz : AuxNs1832 B z) (δ s) :
    aux_sym_6440.AuxNs5301 ((B.aux_sym_8338 δ).F (aux_decl_796 s)) ((B.aux_sym_8338 δ).H (auxDef_13650 s)) (z s) :=
  (((B.aux_sym_8338 δ).aux_sym_1109 (of_zmod_lem_49 s) (ne_zero_of_zmod_lem_4 s)).aux_sym_6701 _).2
    (by rw [(hz δ s).1, (hz δ s).2, add_zero])
private theorem AuxNs1832.aux_eq_zero_lem_2000 (hz : AuxNs1832 B z) (σ : AuxNs343 (auxDef_5465 B)) (δ s) :
    aux_sym_6129 (σ.d.aux_sym_4638 (z s)) (σ.d.aux_sym_4638 ((B.aux_sym_8338 δ).F (aux_decl_796 s))) = 0 ∧
      aux_sym_6129 (σ.d.aux_sym_4638 (z s)) (σ.d.aux_sym_4638 ((B.aux_sym_8338 δ).H (auxDef_13650 s))) = 0 := by
  obtain ⟨-, h₁, h₂⟩ := aux_eq_lem_854 σ.d (σ.aux_sym_2786 (_, _) (aux_mem_lem_2599 B δ s)) (hz.aux_sym_10934 δ s)
  exact ⟨h₁.trans (hz δ s).1, h₂.trans (hz δ s).2⟩
theorem AuxNs1832.aux_lem_18995 (hz : AuxNs1832 B z) (σ : AuxNs343 (auxDef_5465 B)) (ψ s) :
    aux_sym_6129 (σ.d.aux_sym_4638 (z s)) (σ.d.aux_sym_4638 (B.aux_sym_8338 ψ).V) =
      aux_sym_6129 (σ.d.aux_sym_4638 (z s)) (σ.d.aux_sym_4638 ((B.aux_sym_8338 ψ).F (zmodDef_275 s))) := by
  have hg := aux_mem_lem_2599 B ψ s
  have o : aux_sym_6440.aux_sym_9799 (σ.d.aux_sym_4638 ((B.aux_sym_8338 ψ).F (aux_decl_796 s))) (σ.d.aux_sym_4638 ((B.aux_sym_8338 ψ).H (auxDef_13650 s))) :=
    σ.aux_sym_2786 (_, _) hg
  rw [AuxNs4995.aux_eq_lem_8122 _ s, (σ.aux_eq_lem_15705 hg (aux_lem_23706 B ψ ψ s)).1,
    aux_sym_5591.aux_lem_27896 o ((o.aux_sym_6701 _).1 (aux_eq_lem_854 σ.d o (aux_lem_23706 B ψ ψ s)).1)
      ((o.aux_sym_6701 _).1 (aux_eq_lem_854 σ.d o (hz.aux_sym_10934 ψ s)).1), (hz.aux_eq_zero_lem_2000 σ ψ s).1, add_zero]
theorem AuxNs1832.aux_le_lem_9446 (hz : AuxNs1832 B z) (σ : AuxNs343 (auxDef_5465 B)) (ψ s) :
    aux_sym_6129 (σ.d.aux_sym_4638 (z s)) (σ.d.aux_sym_4638 (B.aux_sym_8338 ψ).V) / 2 ≤
      aux_sym_6129 (σ.d.aux_sym_4638 (z s)) (σ.d.aux_sym_4638 ((B.aux_sym_8338 ψ).aux_sym_9018 s)) := by
  have hg := aux_mem_lem_2599 B ψ s
  have o : aux_sym_6440.aux_sym_9799 (σ.d.aux_sym_4638 ((B.aux_sym_8338 ψ).F (aux_decl_796 s))) (σ.d.aux_sym_4638 ((B.aux_sym_8338 ψ).H (auxDef_13650 s))) :=
    σ.aux_sym_2786 (_, _) hg
  have aux_sym_4128 := (o.aux_sym_6701 _).1 (aux_eq_lem_854 σ.d o (aux_lem_23706 B ψ ψ s)).1
  have aux_sym_8706 := (o.aux_sym_6701 _).1 (aux_eq_lem_854 σ.d o (hz.aux_sym_10934 ψ s)).1
  have e := aux_sym_5591.aux_lem_27896 (x := σ.d.aux_sym_4638 ((B.aux_sym_8338 ψ).F (zmodDef_275 s))) (z := σ.d.aux_sym_4638 (z s)) o.symm
    (by unfold aux_sym_5591; linarith) (by unfold aux_sym_5591; linarith)
  rw [hz.aux_lem_18995 σ ψ s, AuxNs112.aux_sym_9018, eq_of_nnreal_lem_454, eq_of_nnreal_lem_359,
    (σ.aux_eq_lem_15705 hg (aux_lem_23706 B ψ ψ s)).2, e, (hz.aux_eq_zero_lem_2000 σ ψ s).2]
  push_cast; linarith
def aux_sym_2654 (z : OnePoint (ZMod p) → M.F) (σ : AuxNs343 (auxDef_5465 B)) (ψ : aux_sym_4209 (p := p)) : ℝ :=
  ∑ s, aux_sym_6129 (σ.d.aux_sym_4638 (z s)) (σ.d.aux_sym_4638 (B.aux_sym_8338 ψ).V)
theorem card_eq_lem_126 : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
  exact_mod_cast Fintype.card_option.trans (congrArg (· + 1) (ZMod.card p))
theorem nnreal_eq_zero_lem_5 [IsAlgClosed K] (hM : M.aux_sym_127 = 1) (σ : AuxNs343 (auxDef_5465 B)) {u}
    (hu : (B.aux_sym_8338 u).AuxNs5483) :
    aux_sym_10836 (fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.aux_sym_4638 ((B.aux_sym_8338 u).aux_sym_9018 s)) = 0 := by
  refine nnreal_eq_zero_of_zmod_lem_2 ((aux_eq_lem_13353 σ.d).trans hM) (fun s => σ.d.aux_sym_4638 ((B.aux_sym_8338 u).aux_sym_9018 s))
    (fun s t h => σ.aux_sym_2786 (_, _) (aux_mem_lem_402 B u h)) (n := aux_sym_2804 ((B.aux_sym_8338 u).aux_sym_9018 OnePoint.infty))
    (fun s => by
      rw [aux_eq_lem_5348, ← sq_eq_sq₀ (aux_sym_6881 _) (aux_sym_6881 _), aux_eq_lem_3986, aux_eq_lem_3986]) ?_
  have hS : (B.aux_sym_8338 u).S = (p - 1) * aux_sym_2804 ((B.aux_sym_8338 u).aux_sym_9018 OnePoint.infty) := hu
  rw [← hS, aux_eq_lem_11036]
  exact le_of_zmod_lem_66 hM σ.d _
theorem AuxNs1832.sum_le_lem_173 [IsAlgClosed K] (hM : M.aux_sym_127 = 1) (hz : AuxNs1832 B z) (σ : AuxNs343 (auxDef_5465 B))
    {u} (hu : (B.aux_sym_8338 u).AuxNs5483) :
    aux_sym_10836 z ^ 2 ≤ (p + 1) * ∑ s, aux_sym_2804 (z s) ^ 2 - 2 * aux_sym_2654 z σ u + 2 * aux_sym_2804 ((B.aux_sym_8338 u).f 0) ^ 2 := by
  have h₂ := dist_sum_le_of_zmod_lem_5 ((aux_eq_lem_13353 σ.d).trans hM) (fun s => σ.d.aux_sym_4638 (z s))
    (fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.aux_sym_4638 ((B.aux_sym_8338 u).aux_sym_9018 s))
  rw [nnreal_eq_zero_lem_5 hM σ hu, zero_add] at h₂
  set c : ℝ≥0 := 2 / ((p : ℝ≥0) + 1) with hc
  have hk : ((p : ℝ) + 1) * c = 2 := by rw [hc]; push_cast; field_simp
  have hd (s) : dist (σ.d.aux_sym_4638 (z s)) (c • σ.d.aux_sym_4638 ((B.aux_sym_8338 u).aux_sym_9018 s)) ^ 2 ≤ aux_sym_2804 (z s) ^ 2 +
      c ^ 2 * (aux_sym_2804 ((B.aux_sym_8338 u).f 0) ^ 2 / 2) - c * aux_sym_6129 (σ.d.aux_sym_4638 (z s)) (σ.d.aux_sym_4638 (B.aux_sym_8338 u).V) := by
    rw [dist_lem, aux_eq_lem_14871, aux_eq_lem_5348, aux_eq_lem_5348, eq_of_nnreal_lem_359, mul_pow, aux_eq_lem_3986]
    linarith [mul_le_mul_of_nonneg_left (hz.aux_le_lem_9446 σ u s) c.coe_nonneg]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun s => dist (σ.d.aux_sym_4638 (z s)) (c • σ.d.aux_sym_4638 ((B.aux_sym_8338 u).aux_sym_9018 s)))
  rw [Finset.card_univ, card_eq_lem_126] at hcs
  calc aux_sym_10836 z ^ 2 ≤ (∑ s, dist (σ.d.aux_sym_4638 (z s)) (c • σ.d.aux_sym_4638 ((B.aux_sym_8338 u).aux_sym_9018 s))) ^ 2 :=
        pow_le_pow_left₀ (aux_sym_6881 _) ((le_of_zmod_lem_66 hM σ.d z).trans h₂) 2
    _ ≤ (p + 1) * ∑ s, (aux_sym_2804 (z s) ^ 2 + c ^ 2 * (aux_sym_2804 ((B.aux_sym_8338 u).f 0) ^ 2 / 2) -
        c * aux_sym_6129 (σ.d.aux_sym_4638 (z s)) (σ.d.aux_sym_4638 (B.aux_sym_8338 u).V)) :=
      hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hd s) (by positivity))
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, card_eq_lem_126, ← Finset.mul_sum, aux_sym_2654]
      linear_combination (aux_sym_2804 ((B.aux_sym_8338 u).f 0) ^ 2 / 2 * ((p + 1) * c + 2) -
        ∑ s, aux_sym_6129 (σ.d.aux_sym_4638 (z s)) (σ.d.aux_sym_4638 (B.aux_sym_8338 u).V)) * hk
def aux_sym_1629 (z : OnePoint (ZMod p) → M.F) (c : aux_sym_4209 (p := p)) (σ : AuxNs343 (auxDef_5465 B))
    (ψ : aux_sym_4209 (p := p)) : ℝ :=
  aux_sym_2654 z σ ψ - (p + 1) * aux_sym_1324 (B.aux_sym_8338 ψ) (B.aux_sym_8338 c)
variable {c : aux_sym_4209 (p := p)}
theorem eq_of_nnreal_lem_474 (σ : AuxNs343 (auxDef_5465 B)) (t : ℝ≥0) (ψ) : aux_sym_1629 z c σ (ψ.smul t) = t * aux_sym_1629 z c σ ψ := by
  have h := B.smul t ψ (ψ.smul t) fun _ => rfl
  have hV : (B.aux_sym_8338 (ψ.smul t)).V = t • (B.aux_sym_8338 ψ).V := (aux_eq_lem_12405 h).trans (eq_of_nnreal_lem_465 t _)
  have hf : (B.aux_sym_8338 (ψ.smul t)).f 0 = t • (B.aux_sym_8338 ψ).f 0 := h.1
  simp only [aux_sym_1629, aux_sym_2654, AuxNs112.aux_sym_1324, hV, hf, eq_of_nnreal_lem_454, eq_of_nnreal_lem_359, aux_sym_1725, ← Finset.mul_sum]
  ring
def aux_sym_10973 (B : AuxNs6157 X) (z : OnePoint (ZMod p) → M.F) (c : aux_sym_4209 (p := p)) : ℝ :=
  2 * ∑ s, aux_sym_2804 (z s) + (p + 1) * aux_sym_2804 ((B.aux_sym_8338 c).f 0)
theorem aux_le_lem_912 : 0 ≤ aux_sym_10973 B z c :=
  add_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun s _ => aux_sym_6881 _))
    (mul_nonneg (by positivity) (aux_sym_6881 _))
theorem dist_le_lem_160 (σ : AuxNs343 (auxDef_5465 B)) (ψ ψ') :
    aux_sym_1629 z c σ ψ ≤ aux_sym_1629 z c σ ψ' + aux_sym_10973 B z c * dist ((B.aux_sym_8338 ψ).f 0) ((B.aux_sym_8338 ψ').f 0) := by
  have hV := dist_le_lem_86 (B.aux_sym_258 ψ ψ')
  have hs : aux_sym_2654 z σ ψ ≤
      aux_sym_2654 z σ ψ' + 2 * (∑ s, aux_sym_2804 (z s)) * dist ((B.aux_sym_8338 ψ).f 0) ((B.aux_sym_8338 ψ').f 0) := by
    rw [Finset.mul_sum, Finset.sum_mul, aux_sym_2654, aux_sym_2654, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    have h₁ := aux_le_lem_3977 (σ.d.aux_sym_4638 (z s)) (σ.d.aux_sym_4638 (B.aux_sym_8338 ψ).V) (σ.d.aux_sym_4638 (B.aux_sym_8338 ψ').V)
    have h₂ : dist (σ.d.aux_sym_4638 (B.aux_sym_8338 ψ).V) (σ.d.aux_sym_4638 (B.aux_sym_8338 ψ').V) ≤
        dist (B.aux_sym_8338 ψ).V (B.aux_sym_8338 ψ').V := by
      simpa using (aux_lem_23895 σ.d).dist_le_mul (B.aux_sym_8338 ψ).V (B.aux_sym_8338 ψ').V
    rw [aux_eq_lem_5348] at h₁
    linarith [(abs_le.1 h₁).2, mul_le_mul_of_nonneg_left (h₂.trans hV) (aux_sym_6881 (z s))]
  have hc := aux_le_lem_3977 ((B.aux_sym_8338 c).f 0) ((B.aux_sym_8338 ψ).f 0) ((B.aux_sym_8338 ψ').f 0)
  simp only [aux_sym_1629, aux_sym_10973, AuxNs112.aux_sym_1324]
  rw [aux_sym_876 ((B.aux_sym_8338 ψ).f 0), aux_sym_876 ((B.aux_sym_8338 ψ').f 0)]
  linarith [mul_le_mul_of_nonneg_left (abs_le.1 hc).1 (by positivity : (0 : ℝ) ≤ p + 1)]
def AuxNs203 (B : AuxNs6157 X) (z : OnePoint (ZMod p) → M.F) (c ψ : aux_sym_4209 (p := p)) (C : ℝ) : Prop :=
  ∀ σ : AuxNs343 (auxDef_5465 B), aux_sym_1629 z c σ ψ ≤ C
theorem AuxNs203.aux_lem_398 {h_step_36782 ψ₁ ψ C} (h : AuxNs203 B z c h_step_36782 C)
    (hs : AuxNs3724 (B.aux_sym_8338 h_step_36782) (B.aux_sym_8338 ψ₁) (B.aux_sym_8338 ψ)) (σ : AuxNs343 (auxDef_5465 B)) :
    aux_sym_1629 z c σ ψ ≤ C + aux_sym_1629 z c σ ψ₁ := by
  obtain ⟨τ, hle, hV, hsplit⟩ := σ.aux_le_lem_3891 (aux_mem_lem_69 B ψ₁)
  have hg := aux_mem_lem_1412 B ψ₁
  have aux_sym_903 := (τ.aux_eq_lem_15705 hg (aux_mem_lem_69 B h_step_36782 (_, _) hg)).1
  have hN : aux_sym_2654 z σ ψ ≤ aux_sym_2654 z τ h_step_36782 + aux_sym_2654 z σ ψ₁ := by
    rw [aux_sym_2654, aux_sym_2654, aux_sym_2654, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← hV (z s), ← hsplit (z s) (B.aux_sym_8338 h_step_36782).V, ← aux_sym_903, ← AuxNs4995.aux_eq_lem_10649 hs]
    exact hle _ _
  have h₀ := h τ
  simp only [aux_sym_1629, hs.aux_sym_1324 (B.aux_sym_258 h_step_36782 c) (B.aux_sym_258 ψ₁ c)] at h₀ ⊢
  linarith
theorem AuxNs203.add {h_step_36782 ψ₁ ψ C₀ C₁} (h₀ : AuxNs203 B z c h_step_36782 C₀) (h₁ : AuxNs203 B z c ψ₁ C₁)
    (hs : AuxNs3724 (B.aux_sym_8338 h_step_36782) (B.aux_sym_8338 ψ₁) (B.aux_sym_8338 ψ)) : AuxNs203 B z c ψ (C₀ + C₁) := fun σ =>
  (h₀.aux_lem_398 hs σ).trans (by linarith [h₁ σ])
theorem AuxNs203.of_dist_lem_15 {ψ ψ' C ρ} (h : AuxNs203 B z c ψ' C)
    (hρ : dist ((B.aux_sym_8338 ψ).f 0) ((B.aux_sym_8338 ψ').f 0) ≤ ρ) :
    AuxNs203 B z c ψ (C + aux_sym_10973 B z c * ρ) := fun σ =>
  (dist_le_lem_160 σ ψ ψ').trans (add_le_add (h σ) (mul_le_mul_of_nonneg_left hρ aux_le_lem_912))

end aux_sym_4249.aux_sym_1256.AuxNs4995
