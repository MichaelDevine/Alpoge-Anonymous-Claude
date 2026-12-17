module

public import Proofs.Submodule.SubmoduleLinIndepZmod
public import Proofs.Measure.MeasurableMeasureIntegral4

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4995
open aux_sym_10020 AuxNs355 AuxNs112
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {X : AuxNs112 a} (B : AuxNs6157 X)

def auxDef_5465 : Set (M.F × M.F) :=
  {g | ∃ δ : aux_sym_4209 (p := p), (∃ s t, s ≠ t ∧ g = ((B.aux_sym_8338 δ).aux_sym_9018 s, (B.aux_sym_8338 δ).aux_sym_9018 t)) ∨
    (∃ s, g = ((B.aux_sym_8338 δ).F (aux_decl_796 s), (B.aux_sym_8338 δ).H (auxDef_13650 s))) ∨ g = ((B.aux_sym_8338 δ).V, (B.aux_sym_8338 δ).V')}
theorem aux_mem_lem_402 (δ) {s t} (h : s ≠ t) : ((B.aux_sym_8338 δ).aux_sym_9018 s, (B.aux_sym_8338 δ).aux_sym_9018 t) ∈ auxDef_5465 B := ⟨δ, .inl ⟨s, t, h, rfl⟩⟩
theorem aux_mem_lem_2599 (δ s) : ((B.aux_sym_8338 δ).F (aux_decl_796 s), (B.aux_sym_8338 δ).H (auxDef_13650 s)) ∈ auxDef_5465 B :=
  ⟨δ, .inr (.inl ⟨s, rfl⟩)⟩
theorem aux_mem_lem_1412 (δ) : ((B.aux_sym_8338 δ).V, (B.aux_sym_8338 δ).V') ∈ auxDef_5465 B := ⟨δ, .inr (.inr rfl)⟩
theorem aux_mem_lem_1769 : ∀ g ∈ auxDef_5465 B, aux_sym_6440.aux_sym_9799 g.1 g.2 := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  exacts [aux_lem_15396 _ h, aux_sym_1109 _ (of_zmod_lem_49 s) (ne_zero_of_zmod_lem_4 s), aux_lem_27520 _]
theorem aux_lem_23706 (δ ψ s) :
    aux_sym_6440.AuxNs5301 ((B.aux_sym_8338 δ).F (aux_decl_796 s)) ((B.aux_sym_8338 δ).H (auxDef_13650 s)) ((B.aux_sym_8338 ψ).F (zmodDef_275 s)) :=
  (B.aux_sym_258 ψ δ).of_zmod_lem_89 (of_zmod_lem_49 s) (ne_zero_of_zmod_lem_4 s) (ne_zero_of_zmod_lem_21 s) (.inl (eq_zero_of_zmod_lem_12 s))
theorem aux_mem_lem_69 (ψ) : ∀ g ∈ auxDef_5465 B, aux_sym_6440.AuxNs5301 g.1 g.2 (B.aux_sym_8338 ψ).V := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  · exact (aux_lem_12258 (aux_lem_15396 _ h) (aux_lem_27520 _) ((B.aux_sym_258 δ ψ).aux_lem_11901 s).1 ((B.aux_sym_258 δ ψ).aux_lem_11901 t).1).1
  · rw [aux_eq_lem_8122 _ s]
    exact aux_lem_29127 (aux_sym_1109 _ (of_zmod_lem_49 s) (ne_zero_of_zmod_lem_4 s)) (aux_lem_23706 B δ ψ s)
      ((B.aux_sym_258 ψ δ).of_zmod_lem_89 (of_zmod_lem_49 s) (ne_zero_of_zmod_lem_4 s) (ne_zero_of_zmod_lem_15 s) (.inr ⟨1, by simp⟩))
  · have h₀ := ((B.aux_sym_258 ψ δ).aux_lem_11901 ((0 : ZMod p) : OnePoint (ZMod p))).2.1
    rw [zmod_eq_lem_25] at h₀
    exact aux_lem_29127 (aux_lem_27520 _) h₀ ((B.aux_sym_258 ψ δ).aux_lem_11901 OnePoint.infty).2.1

def AuxNs1832 (z : OnePoint (ZMod p) → M.F) : Prop :=
  ∀ δ s, aux_sym_6129 (z s) ((B.aux_sym_8338 δ).F (aux_decl_796 s)) = 0 ∧ aux_sym_6129 (z s) ((B.aux_sym_8338 δ).H (auxDef_13650 s)) = 0
variable {B} {z : OnePoint (ZMod p) → M.F}
theorem AuxNs1832.aux_sym_10934 (hz : AuxNs1832 B z) (δ s) :
    aux_sym_6440.AuxNs5301 ((B.aux_sym_8338 δ).F (aux_decl_796 s)) ((B.aux_sym_8338 δ).H (auxDef_13650 s)) (z s) :=
  ((aux_mem_lem_1769 B _ (aux_mem_lem_2599 B δ s)).aux_sym_6701 _).2 (by rw [(hz δ s).1, (hz δ s).2, add_zero])
theorem AuxNs1832.aux_lem_18995 (hz : AuxNs1832 B z) (σ : AuxNs343 (auxDef_5465 B)) (ψ s) :
    aux_sym_6129 (σ.d.aux_sym_4638 (z s)) (σ.d.aux_sym_4638 (B.aux_sym_8338 ψ).V) = aux_sym_6129 (σ.d.aux_sym_4638 (z s)) (σ.d.aux_sym_4638 ((B.aux_sym_8338 ψ).F (zmodDef_275 s))) := by
  have aux_sym_2786 := σ.aux_sym_2786 _ (aux_mem_lem_2599 B ψ s)
  have h₁ := aux_eq_lem_854 σ.d aux_sym_2786 (hz.aux_sym_10934 ψ s)
  have h₂ := aux_eq_lem_854 σ.d aux_sym_2786 (aux_lem_23706 B ψ ψ s)
  rw [aux_eq_lem_8122 _ s, (σ.aux_eq_lem_15705 (aux_mem_lem_2599 B ψ s) (aux_lem_23706 B ψ ψ s)).1,
    aux_sym_5591.aux_lem_27896 aux_sym_2786 ((aux_sym_2786.aux_sym_6701 _).1 h₂.1) ((aux_sym_2786.aux_sym_6701 _).1 h₁.1), h₁.2.1, (hz ψ s).1, add_zero]
theorem AuxNs1832.aux_le_lem_9446 (hz : AuxNs1832 B z) (σ : AuxNs343 (auxDef_5465 B)) (ψ s) :
    aux_sym_6129 (σ.d.aux_sym_4638 (z s)) (σ.d.aux_sym_4638 (B.aux_sym_8338 ψ).V) / 2 ≤ aux_sym_6129 (σ.d.aux_sym_4638 (z s)) (σ.d.aux_sym_4638 ((B.aux_sym_8338 ψ).aux_sym_9018 s)) := by
  have h₁ := aux_lem_27896 (σ.d.aux_sym_4638 (z s)) (σ.d.aux_sym_4638 ((B.aux_sym_8338 ψ).F (zmodDef_275 s))) (σ.d.aux_sym_4638 ((B.aux_sym_8338 ψ).H (auxDef_13650 s)))
  have h₂ := aux_le_lem_5466 σ.d (z s) ((B.aux_sym_8338 ψ).H (auxDef_13650 s))
  rw [hz.aux_lem_18995, aux_sym_9018, eq_of_nnreal_lem_454, (σ.aux_eq_lem_15705 (aux_mem_lem_2599 B ψ s) (aux_lem_23706 B ψ ψ s)).2, eq_of_nnreal_lem_359]
  rw [(hz ψ s).2] at h₂
  push_cast
  linarith

def aux_sym_2654 (z : OnePoint (ZMod p) → M.F) (σ : AuxNs343 (auxDef_5465 B)) (ψ : aux_sym_4209 (p := p)) : ℝ :=
  ∑ s, aux_sym_6129 (σ.d.aux_sym_4638 (z s)) (σ.d.aux_sym_4638 (B.aux_sym_8338 ψ).V)
theorem card_eq_lem_126 : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
  have h : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
  rw [h, Fintype.card_option, ZMod.card, Nat.cast_succ]

theorem nnreal_eq_zero_lem_5 [IsAlgClosed K] (hM : M.aux_sym_127 = 1) (σ : AuxNs343 (auxDef_5465 B)) {u} (hu : (B.aux_sym_8338 u).AuxNs5483) :
    aux_sym_10836 (fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.aux_sym_4638 ((B.aux_sym_8338 u).aux_sym_9018 s)) = 0 := by
  have hn : ∀ s, aux_sym_2804 ((B.aux_sym_8338 u).aux_sym_9018 s) = aux_sym_2804 ((B.aux_sym_8338 u).aux_sym_9018 OnePoint.infty) := fun s => by
    rw [← sq_eq_sq₀ (aux_sym_6881 _) (aux_sym_6881 _), aux_eq_lem_3986, aux_eq_lem_3986]
  have h₁ : (p - 1) * aux_sym_2804 ((B.aux_sym_8338 u).aux_sym_9018 OnePoint.infty) = aux_sym_10836 (B.aux_sym_8338 u).aux_sym_9018 := by
    rw [← show aux_sym_2804 _ = _ from hu, AuxNs112.star, aux_sym_10836]
    simp only [_root_.one_smul]
  exact nnreal_eq_zero_of_zmod_lem_2 ((aux_eq_lem_13353 σ.d).trans hM) (fun s => σ.d.aux_sym_4638 ((B.aux_sym_8338 u).aux_sym_9018 s))
    (fun s t h => σ.aux_sym_2786 ((B.aux_sym_8338 u).aux_sym_9018 s, (B.aux_sym_8338 u).aux_sym_9018 t) (aux_mem_lem_402 B u h))
    (fun s => (aux_eq_lem_5348 σ.d _).trans (hn s)) (h₁.trans_le (le_of_zmod_lem_66 hM σ.d (B.aux_sym_8338 u).aux_sym_9018))

theorem AuxNs1832.sum_le_lem_173 [IsAlgClosed K] (hM : M.aux_sym_127 = 1) (hz : AuxNs1832 B z) (σ : AuxNs343 (auxDef_5465 B)) {u}
    (hu : (B.aux_sym_8338 u).AuxNs5483) :
    aux_sym_10836 z ^ 2 ≤ (p + 1) * ∑ s, aux_sym_2804 (z s) ^ 2 - 2 * aux_sym_2654 z σ u + 2 * aux_sym_2804 ((B.aux_sym_8338 u).f 0) ^ 2 := by
  have hk : (0 : ℝ) < p + 1 := by positivity
  set L : OnePoint (ZMod p) → σ.N.F := fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.aux_sym_4638 ((B.aux_sym_8338 u).aux_sym_9018 s) with hL
  have h₁ : aux_sym_10836 z ≤ ∑ s, dist (σ.d.aux_sym_4638 (z s)) (L s) := by
    have h := dist_sum_le_of_zmod_lem_5 ((aux_eq_lem_13353 σ.d).trans hM) (fun s => σ.d.aux_sym_4638 (z s)) L
    rw [hL, nnreal_eq_zero_lem_5 hM σ hu, zero_add] at h
    exact (le_of_zmod_lem_66 hM σ.d z).trans h
  have h₂ : ∀ s, (p + 1) * dist (σ.d.aux_sym_4638 (z s)) (L s) ^ 2 ≤ (p + 1) * aux_sym_2804 (z s) ^ 2 -
      2 * aux_sym_6129 (σ.d.aux_sym_4638 (z s)) (σ.d.aux_sym_4638 (B.aux_sym_8338 u).V) + 2 * aux_sym_2804 ((B.aux_sym_8338 u).f 0) ^ 2 / (p + 1) := fun s => by
    have h := hz.aux_le_lem_9446 σ u s
    rw [dist_lem, hL, aux_eq_lem_14871, eq_of_nnreal_lem_359, aux_eq_lem_5348, aux_eq_lem_5348, mul_pow, aux_eq_lem_3986]
    push_cast
    have e : ∀ n f i : ℝ, (p + 1 : ℝ) * (n + (2 / (p + 1)) ^ 2 * (f / 2) - 2 * (2 / (p + 1) * i)) =
        (p + 1) * n - 4 * i + 2 * f / (p + 1) := fun n f i => by field_simp; ring
    rw [e]
    linarith
  have h₃ := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun s => dist (σ.d.aux_sym_4638 (z s)) (L s))
  rw [Finset.card_univ, card_eq_lem_126, Finset.mul_sum] at h₃
  have h₄ := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h₂ s
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum _ _ (2 : ℝ), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_eq_lem_126, mul_div_cancel₀ _ hk.ne', ← Finset.mul_sum _ (fun s => aux_sym_2804 (z s) ^ 2)] at h₄
  exact ((pow_le_pow_left₀ (aux_sym_6881 _) h₁ 2).trans h₃).trans h₄

def aux_sym_1629 (z : OnePoint (ZMod p) → M.F) (c : aux_sym_4209 (p := p)) (σ : AuxNs343 (auxDef_5465 B)) (ψ : aux_sym_4209 (p := p)) : ℝ :=
  aux_sym_2654 z σ ψ - (p + 1) * aux_sym_1324 (B.aux_sym_8338 ψ) (B.aux_sym_8338 c)
variable {c : aux_sym_4209 (p := p)}
theorem eq_of_nnreal_lem_474 (σ : AuxNs343 (auxDef_5465 B)) (t : ℝ≥0) (ψ) : aux_sym_1629 z c σ (ψ.smul t) = t * aux_sym_1629 z c σ ψ := by
  have h := B.smul t ψ (ψ.smul t) fun _ => rfl
  simp only [aux_sym_1629, aux_sym_2654, aux_sym_1324, aux_eq_lem_12405 h, eq_of_nnreal_lem_465, eq_of_nnreal_lem_454, eq_of_nnreal_lem_359, h.1]
  rw [← Finset.mul_sum, f, eq_of_nnreal_lem_293, aux_sym_1725]
  ring
def aux_sym_10973 (B : AuxNs6157 X) (z : OnePoint (ZMod p) → M.F) (c : aux_sym_4209 (p := p)) : ℝ :=
  2 * ∑ s, aux_sym_2804 (z s) + (p + 1) * aux_sym_2804 ((B.aux_sym_8338 c).f 0)
theorem aux_le_lem_912 : 0 ≤ aux_sym_10973 B z c :=
  add_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => aux_sym_6881 _))
    (mul_nonneg (by positivity) (aux_sym_6881 _))
theorem dist_le_lem_160 (σ : AuxNs343 (auxDef_5465 B)) (ψ ψ') :
    aux_sym_1629 z c σ ψ ≤ aux_sym_1629 z c σ ψ' + aux_sym_10973 B z c * dist ((B.aux_sym_8338 ψ).f 0) ((B.aux_sym_8338 ψ').f 0) := by
  set ρ := dist ((B.aux_sym_8338 ψ).f 0) ((B.aux_sym_8338 ψ').f 0) with hρ
  have h₁ : ∀ s, aux_sym_6129 (σ.d.aux_sym_4638 (z s)) (σ.d.aux_sym_4638 (B.aux_sym_8338 ψ).V) ≤
      aux_sym_6129 (σ.d.aux_sym_4638 (z s)) (σ.d.aux_sym_4638 (B.aux_sym_8338 ψ').V) + aux_sym_2804 (z s) * (2 * ρ) := fun s => by
    have h := dist_le_lem_5 (σ.d.aux_sym_4638 (z s)) (σ.d.aux_sym_4638 (B.aux_sym_8338 ψ).V) (σ.d.aux_sym_4638 (B.aux_sym_8338 ψ').V)
    have h' := (aux_lem_23895 σ.d).dist_le_mul (B.aux_sym_8338 ψ).V (B.aux_sym_8338 ψ').V
    rw [NNReal.coe_one, one_mul] at h'
    rw [aux_eq_lem_5348] at h
    linarith [mul_le_mul_of_nonneg_left (h'.trans (dist_le_lem_86 (B.aux_sym_258 ψ ψ'))) (aux_sym_6881 (z s))]
  have h₂ := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h₁ s
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h₂
  have h₃ := dist_le_lem_5 ((B.aux_sym_8338 c).f 0) ((B.aux_sym_8338 ψ').f 0) ((B.aux_sym_8338 ψ).f 0)
  rw [dist_comm, ← hρ, aux_sym_876, aux_sym_876 ((B.aux_sym_8338 c).f 0)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show (0 : ℝ) ≤ p + 1 by positivity)
  simp only [aux_sym_1629, aux_sym_2654, aux_sym_10973, aux_sym_1324]
  linarith

def AuxNs203 (B : AuxNs6157 X) (z : OnePoint (ZMod p) → M.F) (c ψ : aux_sym_4209 (p := p)) (C : ℝ) : Prop :=
  ∀ σ : AuxNs343 (auxDef_5465 B), aux_sym_1629 z c σ ψ ≤ C
theorem AuxNs203.aux_lem_398 {h_step_36782 ψ₁ ψ C} (h : AuxNs203 B z c h_step_36782 C) (hs : AuxNs3724 (B.aux_sym_8338 h_step_36782) (B.aux_sym_8338 ψ₁) (B.aux_sym_8338 ψ))
    (σ : AuxNs343 (auxDef_5465 B)) : aux_sym_1629 z c σ ψ ≤ C + aux_sym_1629 z c σ ψ₁ := by
  obtain ⟨τ, hle, heq, aux_sym_1264⟩ := σ.aux_le_lem_3891 (aux_mem_lem_69 B ψ₁)
  have h₁ : aux_sym_2654 z σ ψ ≤ aux_sym_2654 z τ ψ := Finset.sum_le_sum fun s _ => hle (z s) (B.aux_sym_8338 ψ).V
  have h₂ : aux_sym_2654 z τ ψ₁ = aux_sym_2654 z σ ψ₁ := Finset.sum_congr rfl fun s _ => heq (z s)
  have h₃ : aux_sym_2654 z τ ψ = aux_sym_2654 z τ h_step_36782 + aux_sym_2654 z τ ψ₁ := by
    have hk := aux_mem_lem_69 B h_step_36782 _ (aux_mem_lem_1412 B ψ₁)
    dsimp only at hk
    rw [aux_sym_2654, aux_sym_2654, aux_sym_2654, ← Finset.sum_add_distrib, aux_eq_lem_10649 hs, (τ.aux_eq_lem_15705 (aux_mem_lem_1412 B ψ₁) hk).1]
    exact Finset.sum_congr rfl fun s _ => aux_sym_1264 (z s) (B.aux_sym_8338 h_step_36782).V
  have h₄ := h τ
  rw [aux_sym_1629] at h₄
  rw [aux_sym_1629, aux_sym_1629, hs.aux_sym_1324 (B.aux_sym_258 h_step_36782 c) (B.aux_sym_258 ψ₁ c)]
  linarith
theorem AuxNs203.add {h_step_36782 ψ₁ ψ C₀ C₁} (h₀ : AuxNs203 B z c h_step_36782 C₀) (h₁ : AuxNs203 B z c ψ₁ C₁)
    (hs : AuxNs3724 (B.aux_sym_8338 h_step_36782) (B.aux_sym_8338 ψ₁) (B.aux_sym_8338 ψ)) : AuxNs203 B z c ψ (C₀ + C₁) :=
  fun σ => (h₀.aux_lem_398 hs σ).trans (by linarith [h₁ σ])
theorem AuxNs203.of_dist_lem_15 {ψ ψ' C ρ} (h : AuxNs203 B z c ψ' C) (hρ : dist ((B.aux_sym_8338 ψ).f 0) ((B.aux_sym_8338 ψ').f 0) ≤ ρ) :
    AuxNs203 B z c ψ (C + aux_sym_10973 B z c * ρ) :=
  fun σ => (dist_le_lem_160 σ ψ ψ').trans (add_le_add (h σ) (mul_le_mul_of_nonneg_left hρ aux_le_lem_912))

end aux_sym_4249.aux_sym_1256.AuxNs4995
