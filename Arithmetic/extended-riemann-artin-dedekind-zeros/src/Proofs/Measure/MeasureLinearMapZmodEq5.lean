module

public import Proofs.Measure.MeasurableMeasureIntegral74
public import Proofs.Measure.MeasureIntegralPrimeEq2
import Proofs.Measure.MeasureIntegralZmod7
import Proofs.Measure.MeasureLinearMapPrimeEq3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 AuxNs5992 MeasurePrimeNs7

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N}

private theorem aux_eq_lem_1536 (g : AuxNs6406 p) (x y : M.F) : aux_sym_6129 (a.aux_sym_4638 g x) y = aux_sym_6129 x (a.aux_sym_4638 g⁻¹ y) := by
  conv_rhs => rw [← aux_eq_lem_3255 g, ← AuxStruct247.aux_eq_lem_7609, mul_inv_cancel, AuxStruct247.aux_eq_lem_5438]

private theorem ne_of_zmod_lem_6 (s t : OnePoint (ZMod p)) : ∃ u, s ≠ u ∧ t ≠ u := by
  obtain ⟨v, w, aux_sym_6589, hw, hvw⟩ := ne_of_zmod_lem_8 s
  exact (em (t = v)).elim (fun h => ⟨w, hw, by rwa [h]⟩) fun h => ⟨v, aux_sym_6589, h⟩

private theorem nnreal_eq_lem_13 (x : M.F) : (1 / 2 : ℝ≥0) • ((2 : ℝ≥0) • x) = x := by
  rw [← mul_smul, show (1 / 2 : ℝ≥0) * 2 = 1 by norm_num, one_smul]

namespace AuxNs6157
open AuxNs112
variable [IsAlgClosed K] (hM : M.aux_sym_127 = 1) {X : AuxNs112 a} (B : AuxNs6157 X)
include hM
private theorem nnreal_lem_28 (l : ℝ≥0) (s) : X.star l (aux_sym_138 p s) =
    (2 : ℝ≥0) • (B.aux_sym_8338 ((aux_sym_4209.const l).auxDef_13334.add (aux_sym_4209.const l).primeDef_69)).aux_sym_9018 s := by
  rw [AuxNs112.eq_of_nnreal_lem_5 hM, ((B.of_nnreal_lem_358 l).star hM 1 _).symm, aux_eq_lem_2149 hM B, eq_of_nnreal_lem_429]

theorem aux_lem_5763 {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
    [Algebra (ZMod p) K] {a : AuxStruct247 (AuxNs6406 p) M}
    {b : AuxStruct247 (AuxNs6406 p) N} (hN : N.aux_sym_127 = 1) {X : AuxNs112 a} {X' : AuxNs112 b} (B : AuxNs6157 X)
    (B' : AuxNs6157 X') (𝒦 : Set (M.F × N.F)) (hc : IsClosed 𝒦)
    (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦) (hl : ∀ s, (X.aux_sym_9018 s, X'.aux_sym_9018 s) ∈ 𝒦)
    (hf : ∀ l s, (X.star l (aux_sym_138 p s), X'.star l (aux_sym_138 p s)) ∈ 𝒦) (γ s) :
    ((B.aux_sym_8338 γ).aux_sym_9018 s, (B'.aux_sym_8338 γ).aux_sym_9018 s) ∈ 𝒦 := by
  have := B.fin; have := B'.fin
  have hm : (B.m + B'.m) (Set.Ico 1 (p : ℝ))ᶜ = 0 := by simp [Measure.add_apply, B.supp, B'.supp]
  obtain ⟨u, aux_sym_10045, -⟩ := ne_of_zmod_lem_6 s s
  rw [← B.aux_sym_9782 γ s u, ← B'.aux_sym_9782 γ s u]
  refine of_measure_integral_lem (B.m + B'.m) hm (fun γ γ' => ∀ s t, s ≠ t →
    (B.zmodDef_62 γ γ' s t, B'.zmodDef_62 γ γ' s t) ∈ 𝒦) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ γ (.const 0) s u aux_sym_10045
  · intro γ γ' δ δ' e h s t hst
    rw [← B.aux_eq_lem_16511 hst e, ← B'.aux_eq_lem_16511 hst e]; exact h s t hst
  · intro γ γ' δ δ' h₁ h₂ s t hst
    rw [B.aux_eq_lem_4750 hst, B'.aux_eq_lem_4750 hst]; exact hb (_, _) (h₁ s t hst) (_, _) (h₂ s t hst)
  · intro c γ γ' h s t hst; rw [B.aux_sym_1191, B'.aux_sym_1191]; exact hs c (_, _) (h s t hst)
  · intro γ γ' h s t hst; rw [B.aux_sym_3293, B'.aux_sym_3293]; exact h t s hst.symm
  · intro γ γ' h s t hst
    obtain ⟨u, aux_sym_10045, htu⟩ := ne_of_zmod_lem_6 s t
    have := hs (1 / 2) _ (hb (_, _) (h s t hst) (_, _) (h s u aux_sym_10045))
    rw [B.aux_sym_9782, B'.aux_sym_9782]
    rwa [B.nnreal_eq_lem_62 hst aux_sym_10045 htu, B'.nnreal_eq_lem_62 hst aux_sym_10045 htu, nnreal_eq_lem_13, nnreal_eq_lem_13] at this
  · intro γ γ' h s t hst
    rw [← hc.closure_eq, Metric.mem_closure_iff]; intro ε hε
    obtain ⟨δ, δ', hδ, aux_sym_3679⟩ := h (ε ^ 2) (by positivity)
    refine ⟨_, hδ s t hst, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨B.dist_lt_of_measure_integral_lem hst hm (Measure.le_add_right le_rfl) hε aux_sym_3679,
      B'.dist_lt_of_measure_integral_lem hst hm (Measure.le_add_left le_rfl) hε aux_sym_3679⟩
  · intro s t _; rw [B.aux_sym_9782, B'.aux_sym_9782, B.one.aux_sym_9018, B'.one.aux_sym_9018]; exact hl s
  · intro l _ s t _
    have := hs (1 / 2) _ (hf l s)
    rw [B.aux_sym_9782, B'.aux_sym_9782]
    rwa [nnreal_lem_28 hM B, nnreal_lem_28 hN B', nnreal_eq_lem_13, nnreal_eq_lem_13] at this

theorem aux_decl_194 (𝒦 : Set M.F) (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (hl : ∀ s, X.aux_sym_9018 s ∈ 𝒦)
    (hf : ∀ l s, X.star l (aux_sym_138 p s) ∈ 𝒦) (γ s) : (B.aux_sym_8338 γ).aux_sym_9018 s ∈ 𝒦 :=
  aux_lem_5763 hM hM B B {x | x.1 ∈ 𝒦} (hc.preimage continuous_fst) (fun c x hx => hs c x.1 hx)
    (fun _ hx _ hy => hb _ hx _ hy) hl hf γ s

private theorem aux_le_lem_9726 {u : M.F} (h : ∀ s, 0 ≤ aux_sym_6129 (X.aux_sym_9018 s) u) (γ s) :
    0 ≤ aux_sym_6129 ((B.aux_sym_8338 γ).aux_sym_9018 s) u := by
  refine aux_decl_194 hM B {z | 0 ≤ aux_sym_6129 z u} (aux_le_lem_4333 u).1 (le_of_nnreal_lem_77 u) (aux_le_lem_8417 u) h
    (fun l t => ?_) γ s
  refine le_trans (Finset.sum_nonneg fun v _ => ?_) (sum_le_lem_121 (u := u) ..)
  simp only [aux_sym_1725]; exact mul_nonneg l.2 (h _)

theorem aux_eq_zero_lem_2125 (n : ℕ) (S : M.Sub Unit)
    (h : ∀ d φ, AuxNs5229 p φ → (∀ i < n, φ (e p i) = 0) → φ d ≠ 0 →
      aux_sym_6440.AuxNs6352 (X.F d) (X.H φ) S) (γ d φ)
    (hφ : AuxNs5229 p φ) (hn : ∀ i < n, φ (e p i) = 0) (hd : φ d ≠ 0) :
    aux_sym_6129 (aux_sym_6440.aux_sym_294 S) ((B.aux_sym_8338 γ).F d) = 0 ∧ aux_sym_6129 (aux_sym_6440.aux_sym_294 S) ((B.aux_sym_8338 γ).H φ) = 0 := by
  obtain ⟨g, hg₁, hg₂⟩ := aux_eq_lem_13598 hφ hd
  obtain ⟨N, hN⟩ := aux_lem_3416 g (n := n) (hg₂ ▸ hn)
  have aux_sym_10363 : ∀ l > N, ∀ s, aux_sym_6129 (aux_sym_6440.aux_sym_294 S) (a.aux_sym_4638 (g * primeDef_163 p 1 l) (X.aux_sym_9018 s)) = 0 :=
    fun l hl => aux_eq_zero_lem_183 X _ fun s t hst =>
      h _ _ ((of_zmod_lem_49 t).aux_decl_593 _) (hN l hl t) (by
        change auxDef_13650 t ((g * primeDef_163 p 1 l).1.symm ((g * primeDef_163 p 1 l).1 (zmodDef_275 s))) ≠ 0
        rw [LinearEquiv.symm_apply_apply]; exact mt iff_of_zmod_lem_13.1 (Ne.symm hst))
  obtain ⟨hF, hH⟩ := mem_of_nnreal_lem_3 (B.aux_sym_8338 γ) (aux_le_lem_4333 (a.aux_sym_4638 g⁻¹ (aux_sym_6440.aux_sym_294 S))).1 (le_of_nnreal_lem_77 _)
    (aux_le_lem_8417 _) N fun l hl s => by
      change 0 ≤ aux_sym_6129 _ _
      rw [aux_eq_lem_1536, ← AuxStruct247.aux_eq_lem_7609, ← mul_inv_rev]
      refine aux_le_lem_9726 hM B (fun s => ?_) γ s
      rw [← aux_eq_lem_1536, aux_sym_876]; exact (aux_sym_10363 l hl s).ge
  have aux_sym_8653 : a.aux_sym_4638 g ((B.aux_sym_8338 γ).f 0) = (B.aux_sym_8338 γ).F d := by
    rw [← (B.aux_sym_8338 γ).aux_sym_3689 _ d (inv_ne_zero hd), ← hg₁]; exact (B.aux_sym_8338 γ).fld_196 g _ (aux_ne_zero_lem_5 0)
  have aux_sym_2954 : a.aux_sym_4638 g ((B.aux_sym_8338 γ).h 0) = (B.aux_sym_8338 γ).H φ := by
    rw [← hg₂]; exact (B.aux_sym_8338 γ).fld_2958 g _ (aux_lem_23404 0)
  have := ((B.aux_sym_8338 γ).aux_sym_1109 hφ hd).aux_le_lem_6218 (aux_sym_6440.aux_sym_294 S)
  rw [← aux_sym_8653, ← aux_sym_2954] at this ⊢
  simp only [aux_sym_876 (aux_sym_6440.aux_sym_294 S), aux_eq_lem_1536] at this ⊢
  constructor <;> linarith [hF.out, hH.out]

theorem aux_sym_10934 (S : M.Sub Unit)
    (h : ∀ d φ, AuxNs5229 p φ → φ d ≠ 0 → aux_sym_6440.AuxNs6352 (X.F d) (X.H φ) S) (γ d φ)
    (hφ : AuxNs5229 p φ) (hd : φ d ≠ 0) :
    aux_sym_6129 (aux_sym_6440.aux_sym_294 S) ((B.aux_sym_8338 γ).F d) = 0 ∧ aux_sym_6129 (aux_sym_6440.aux_sym_294 S) ((B.aux_sym_8338 γ).H φ) = 0 :=
  aux_eq_zero_lem_2125 hM B 0 S (fun d φ hφ _ hd => h d φ hφ hd) γ d φ hφ (by simp) hd

end AuxNs6157
theorem AuxNs6157.aux_sym_188 [IsAlgClosed K] (hM : M.aux_sym_127 = 1) (i : AuxNs651 a b) (X : AuxNs112 a)
    (B : AuxNs6157 (X.aux_decl_668 i)) : Nonempty (AuxNs6157 X) := by
  have hN : N.aux_sym_127 = 1 := (aux_sym_3844.AuxNs2400.aux_sym_127 (φ := i.hom) i.aux_sym_6360).trans hM
  have aux_sym_9018 : ∀ γ s, (B.aux_sym_8338 γ).aux_sym_9018 s ∈ Set.range i.aux_sym_4638 := fun γ s =>
    AuxNs6157.aux_decl_194 hN B _ (aux_lem_463 i) (mem_of_nnreal_lem_4 i) (aux_mem_lem_1659 i)
      (fun s => ⟨_, (AuxNs112.aux_eq_lem_9823 i X s).symm⟩)
      (fun l s => ⟨_, (AuxNs112.aux_eq_lem_13272 hM i X l _).symm⟩) γ s
  choose P hP using fun γ => aux_exists_lem_454 i (aux_sym_9018 γ)
  have inj : ∀ {Y Z : AuxNs112 a}, (Y.aux_decl_668 i).Eqv (Z.aux_decl_668 i) → Y.Eqv Z := fun h =>
    ⟨aux_injective_lem_110 i h.1, aux_injective_lem_110 i h.2⟩
  have aux_sym_1305 : ∀ γ, i.aux_sym_4638 ((P γ).f 0) = (B.aux_sym_8338 γ).f 0 := fun γ => (hP γ).1
  have h0 : ∀ γ, i.aux_sym_4638 ((P γ).h 0) = (B.aux_sym_8338 γ).h 0 := fun γ => (hP γ).2
  have hP' : ∀ γ, (B.aux_sym_8338 γ).Eqv ((P γ).aux_decl_668 i) := fun γ => ⟨(aux_sym_1305 γ).symm, (h0 γ).symm⟩
  have aux_sym_1324 : ∀ γ γ', (P γ).aux_sym_1324 (P γ') = (B.aux_sym_8338 γ).aux_sym_1324 (B.aux_sym_8338 γ') := fun γ γ' => by
    rw [AuxNs112.aux_sym_1324, ← aux_eq_lem_5471 _ (i.aux_sym_6360 Unit) ((P γ).f 0)]; exact congrArg₂ aux_sym_6129 (aux_sym_1305 γ) (aux_sym_1305 γ')
  refine ⟨⟨B.m, B.fin, B.supp, P, fun γ γ' h_step_32211 e => ?_, fun c γ γ' e => inj ?_,
    fun γ γ' => (aux_sym_1324 γ γ').trans (B.aux_sym_4277 γ γ'),
    inj ⟨(aux_sym_1305 _).trans B.one.1, (h0 _).trans B.one.2⟩,
    fun I γ e => (AuxNs112.aux_iff_lem_1170 hM i).1 ((B.indicator_fld I γ e).congr hN (hP' γ))⟩⟩
  · have s := B.add γ γ' h_step_32211 e
    have box : ∀ x y : M.F, i.aux_sym_4638 (x ⊞₂ y) = i.aux_sym_4638 x ⊞₂ i.aux_sym_4638 y := aux_sym_1736 _ (i.aux_sym_6360 Unit)
    refine ⟨(AuxNs112.aux_iff_lem_1316 i).1 (s.1.congr (hP' γ) (hP' γ')), aux_injective_lem_110 i ?_,
      aux_injective_lem_110 i ?_⟩
    · rw [box, aux_sym_1305, aux_sym_1305, aux_sym_1305]; exact s.2.1
    · rw [box, h0, h0, h0]; exact s.2.2
  · rw [AuxNs112.eq_of_nnreal_lem_521]
    exact ⟨(aux_sym_1305 γ').trans ((B.smul c γ γ' e).1.trans (congrArg (c • ·) (aux_sym_1305 γ).symm)),
      (h0 γ').trans ((B.smul c γ γ' e).2.trans (congrArg (c • ·) (h0 γ).symm))⟩

end aux_sym_4249.aux_sym_1256
