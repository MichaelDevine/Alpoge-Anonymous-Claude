module

public import Proofs.Measure.MeasurableMeasureIntegral4
public import Proofs.Measure.MeasureIntegralPrimeEq
import Proofs.Measure.MeasureIntegralZmod2
import Proofs.Measure.MeasurePrimeTendstoEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 AuxNs5992 MeasurePrimeNs7

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N}
namespace AuxNs6157
open AuxNs112
variable [IsAlgClosed K] (hM : M.aux_sym_127 = 1) {X : AuxNs112 a} (B : AuxNs6157 X)
include hM
private theorem nnreal_lem_28 (l : ℝ≥0) (s) : X.star l (aux_sym_138 p s) =
    (2 : ℝ≥0) • (B.aux_sym_8338 ((aux_sym_4209.const l).auxDef_13334.add (aux_sym_4209.const l).primeDef_69)).aux_sym_9018 s := by
  rw [eq_of_nnreal_lem_5 hM, ← (B.of_nnreal_lem_358 l).star hM, B.aux_eq_lem_2149 hM, B.eq_of_nnreal_lem_429]
theorem aux_lem_5763 {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {a : AuxStruct247 (AuxNs6406 p) M}
    {b : AuxStruct247 (AuxNs6406 p) N} (hN : N.aux_sym_127 = 1) {X : AuxNs112 a} {X' : AuxNs112 b} (B : AuxNs6157 X) (B' : AuxNs6157 X')
    (𝒦 : Set (M.F × N.F)) (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦) (hl : ∀ s, (X.aux_sym_9018 s, X'.aux_sym_9018 s) ∈ 𝒦)
    (hf : ∀ l s, (X.star l (aux_sym_138 p s), X'.star l (aux_sym_138 p s)) ∈ 𝒦) (γ s) :
    ((B.aux_sym_8338 γ).aux_sym_9018 s, (B'.aux_sym_8338 γ).aux_sym_9018 s) ∈ 𝒦 := by
  have := B.fin
  have := B'.fin
  replace hs : ∀ (c : ℝ≥0) {x : M.F} {y : N.F}, (x, y) ∈ 𝒦 → (c • x, c • y) ∈ 𝒦 := fun c _ _ h => hs c _ h
  replace hb : ∀ {x x' : M.F} {y y' : N.F}, (x, y) ∈ 𝒦 → (x', y') ∈ 𝒦 → (x ⊞₂ x', y ⊞₂ y') ∈ 𝒦 :=
    fun h h' => by simpa only using hb _ h _ h'
  have aux_sym_8482 : ∀ {x : M.F} {y : N.F}, ((2 : ℝ≥0) • x, (2 : ℝ≥0) • y) ∈ 𝒦 → (x, y) ∈ 𝒦 := fun h => by
    simpa [← mul_smul] using hs 2⁻¹ h
  have mem : ∀ {x x' : M.F} {y y' : N.F}, x = x' → y = y' → (x', y') ∈ 𝒦 → (x, y) ∈ 𝒦 := fun e e' h => e ▸ e' ▸ h
  have supp : (B.m + B'.m) (Set.Ico 1 (p : ℝ))ᶜ = 0 :=
    (Measure.add_apply ..).trans (add_eq_zero.2 ⟨B.supp, B'.supp⟩)
  have all := of_measure_integral_lem (B.m + B'.m) supp
    (fun γ γ' => ∀ s t, s ≠ t → (B.zmodDef_62 γ γ' s t, B'.zmodDef_62 γ γ' s t) ∈ 𝒦)
    (fun γ γ' δ δ' e h s t hst => mem (B.aux_eq_lem_16511 hst e).symm (B'.aux_eq_lem_16511 hst e).symm (h s t hst))
    (fun γ γ' δ δ' h h' s t hst =>
      mem (B.aux_eq_lem_4750 hst ..) (B'.aux_eq_lem_4750 hst ..) (hb (h s t hst) (h' s t hst)))
    (fun c γ γ' h s t hst => mem (B.aux_sym_1191 ..) (B'.aux_sym_1191 ..) (hs c (h s t hst)))
    (fun γ γ' h s t hst => mem (B.aux_sym_3293 ..) (B'.aux_sym_3293 ..) (h t s hst.symm))
    (fun γ γ' h s _ _ => mem (B.aux_sym_9782 ..) (B'.aux_sym_9782 ..) (aux_sym_8482 ?_)) (fun γ γ' h s t hst => ?_)
    (fun s t _ => mem ((B.aux_sym_9782 ..).trans (B.one.aux_sym_9018 s)) ((B'.aux_sym_9782 ..).trans (B'.one.aux_sym_9018 s)) (hl s))
    (fun l _ s t _ => mem (B.aux_sym_9782 ..) (B'.aux_sym_9782 ..)
      (aux_sym_8482 (mem (B.nnreal_lem_28 hM l s).symm (B'.nnreal_lem_28 hN l s).symm (hf l s)))) γ (.const 0)
  · obtain ⟨t, -, hst, -⟩ := ne_of_zmod_lem_8 s
    exact mem (B.aux_sym_9782 ..).symm (B'.aux_sym_9782 ..).symm (all s t hst)
  · obtain ⟨t, u, h₁, h₂, h₃⟩ := ne_of_zmod_lem_8 s
    exact mem (B.nnreal_eq_lem_62 h₁ h₂ h₃ ..).symm (B'.nnreal_eq_lem_62 h₁ h₂ h₃ ..).symm
      (hb (h s t h₁) (h s u h₂))
  · refine hc.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨δ, δ', hδ, aux_sym_3679⟩ := h (ε ^ 2) (by positivity)
    exact ⟨_, hδ s t hst, max_lt_iff.2 ⟨B.dist_lt_of_measure_integral_lem hst supp (Measure.le_add_right le_rfl) hε aux_sym_3679,
      B'.dist_lt_of_measure_integral_lem hst supp (Measure.le_add_left le_rfl) hε aux_sym_3679⟩⟩
theorem aux_decl_194 (𝒦 : Set M.F) (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (hl : ∀ s, X.aux_sym_9018 s ∈ 𝒦) (hf : ∀ l s, X.star l (aux_sym_138 p s) ∈ 𝒦) (γ s) :
    (B.aux_sym_8338 γ).aux_sym_9018 s ∈ 𝒦 :=
  B.aux_lem_5763 hM hM B {x | x.1 ∈ 𝒦} (hc.preimage continuous_fst) (fun c x => hs c x.1)
    (fun x hx y hy => hb x.1 hx y.1 hy) hl hf γ s
private theorem aux_le_lem_9726 {u : M.F} (h : ∀ s, 0 ≤ aux_sym_6129 (X.aux_sym_9018 s) u) (γ s) : 0 ≤ aux_sym_6129 ((B.aux_sym_8338 γ).aux_sym_9018 s) u := by
  refine B.aux_decl_194 hM {z | 0 ≤ aux_sym_6129 z u} (aux_le_lem_4333 u).1 (le_of_nnreal_lem_77 u) (aux_le_lem_8417 u) h (fun l s => ?_) γ s
  refine le_trans (Finset.sum_nonneg fun v _ => ?_) (sum_le_lem_121 p _ _ _ u)
  exact le_of_nnreal_lem_77 u l _ (h _)
theorem aux_eq_zero_lem_2125 (n : ℕ) (S : M.Sub Unit)
    (h : ∀ d φ, AuxNs5229 p φ → (∀ i < n, φ (e p i) = 0) → φ d ≠ 0 → aux_sym_6440.AuxNs6352 (X.F d) (X.H φ) S) (γ d φ)
    (hφ : AuxNs5229 p φ) (hn : ∀ i < n, φ (e p i) = 0) (hd : φ d ≠ 0) :
    aux_sym_6129 (aux_sym_6440.aux_sym_294 S) ((B.aux_sym_8338 γ).F d) = 0 ∧ aux_sym_6129 (aux_sym_6440.aux_sym_294 S) ((B.aux_sym_8338 γ).H φ) = 0 := by
  obtain ⟨g, hg, hg'⟩ := aux_eq_lem_13598 hφ hd
  obtain ⟨N, hN⟩ := aux_lem_3416 g (hg' ▸ hn)
  have move : ∀ g z, aux_sym_6129 z (a.aux_sym_4638 g⁻¹ (aux_sym_6440.aux_sym_294 S)) = aux_sym_6129 (aux_sym_6440.aux_sym_294 S) (a.aux_sym_4638 g z) := fun g z => by
    rw [← aux_eq_lem_3255 (a := a) g, ← AuxStruct247.aux_eq_lem_7609, mul_inv_cancel, AuxStruct247.aux_eq_lem_5438, aux_sym_876]
  have aux_sym_10363 : ∀ l > N, ∀ s, 0 ≤ aux_sym_6129 (a.aux_sym_4638 (primeDef_163 p 1 l) ((B.aux_sym_8338 γ).aux_sym_9018 s)) (a.aux_sym_4638 g⁻¹ (aux_sym_6440.aux_sym_294 S)) := by
    intro l hl s
    rw [move, ← AuxStruct247.aux_eq_lem_7609, ← move]
    refine B.aux_le_lem_9726 hM (fun s => ?_) γ s
    rw [move, aux_eq_zero_lem_183 X _ fun s t hst => h _ _ ((of_zmod_lem_49 t).aux_decl_593 _) (hN l hl t) ?_]
    rw [aux_decl_593, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact iff_of_zmod_lem_13.not.2 hst.symm
  obtain ⟨h₁, h₂⟩ := mem_of_nnreal_lem_3 (B.aux_sym_8338 γ) (aux_le_lem_4333 _).1 (le_of_nnreal_lem_77 _) (aux_le_lem_8417 _) N aux_sym_10363
  rw [Set.mem_ofPred_eq, move, (B.aux_sym_8338 γ).fld_196 _ _ (aux_ne_zero_lem_5 0), hg, (B.aux_sym_8338 γ).aux_sym_3689 _ _ (inv_ne_zero hd)] at h₁
  rw [Set.mem_ofPred_eq, move, (B.aux_sym_8338 γ).fld_2958 _ _ (aux_lem_23404 0), show _ ∘ₗ _ = φ from hg'] at h₂
  have := ((B.aux_sym_8338 γ).aux_sym_1109 hφ hd).aux_le_lem_6218 (aux_sym_6440.aux_sym_294 S)
  constructor <;> linarith
theorem aux_sym_10934 (S : M.Sub Unit) (h : ∀ d φ, AuxNs5229 p φ → φ d ≠ 0 → aux_sym_6440.AuxNs6352 (X.F d) (X.H φ) S) (γ d φ)
    (hφ : AuxNs5229 p φ) (hd : φ d ≠ 0) :
    aux_sym_6129 (aux_sym_6440.aux_sym_294 S) ((B.aux_sym_8338 γ).F d) = 0 ∧ aux_sym_6129 (aux_sym_6440.aux_sym_294 S) ((B.aux_sym_8338 γ).H φ) = 0 :=
  B.aux_eq_zero_lem_2125 hM 0 S (fun d φ h₁ _ h₂ => h d φ h₁ h₂) γ d φ hφ (by simp) hd
end AuxNs6157
theorem AuxNs6157.aux_sym_188 [IsAlgClosed K] (hM : M.aux_sym_127 = 1) (i : AuxNs651 a b) (X : AuxNs112 a)
    (B : AuxNs6157 (X.aux_decl_668 i)) : Nonempty (AuxNs6157 X) := by
  have aux_sym_10363 := B.aux_decl_194 ((aux_eq_lem_13353 i.aux_sym_10573.toAuxStruct334).trans hM) _ (aux_lem_463 i) (mem_of_nnreal_lem_4 i)
    (aux_mem_lem_1659 i) (fun s => ⟨_, (AuxNs112.aux_eq_lem_9823 i X s).symm⟩) fun l s => ⟨_, (AuxNs112.aux_eq_lem_13272 hM i X l _).symm⟩
  choose Z aux_sym_5944 using fun γ => aux_exists_lem_454 i (aux_sym_10363 γ)
  have hf : ∀ γ, i.aux_sym_4638 ((Z γ).f 0) = (B.aux_sym_8338 γ).f 0 := fun γ => (aux_sym_5944 γ).1
  have hh : ∀ γ, i.aux_sym_4638 ((Z γ).h 0) = (B.aux_sym_8338 γ).h 0 := fun γ => (aux_sym_5944 γ).2
  have back : ∀ γ, (B.aux_sym_8338 γ).Eqv ((Z γ).aux_decl_668 i) := fun γ => ⟨(hf γ).symm, (hh γ).symm⟩
  have box : ∀ x y, i.aux_sym_4638 (x ⊞₂ y) = i.aux_sym_4638 x ⊞₂ i.aux_sym_4638 y := aux_sym_1736 _ _
  have smul : ∀ (c : ℝ≥0) x, i.aux_sym_4638 (c • x) = c • i.aux_sym_4638 x := aux_sym_10195 _ _
  have inj := aux_injective_lem_110 i
  refine ⟨⟨B.m, B.fin, B.supp, Z, fun γ γ' h_step_32211 e => ?_, fun c γ γ' e => ?_, fun γ γ' => ?_,
    ⟨inj ((hf _).trans B.one.1), inj ((hh _).trans B.one.2)⟩, fun I γ e => ?_⟩⟩
  · obtain ⟨h₀, h₁, h₂⟩ := B.add γ γ' h_step_32211 e
    exact ⟨(AuxNs112.aux_iff_lem_1316 i).1 (h₀.congr (back γ) (back γ')), inj (by rw [box, hf, hf, hf, h₁]),
      inj (by rw [box, hh, hh, hh, h₂])⟩
  · obtain ⟨h₁, h₂⟩ := B.smul c γ γ' e
    exact ⟨inj ((hf _).trans (h₁.trans (by rw [AuxNs112.f, AuxNs112.eq_of_nnreal_lem_293, AuxNs112.f, AuxNs112.eq_of_nnreal_lem_293, smul, hf]))),
      inj ((hh _).trans (h₂.trans (by rw [AuxNs112.h, AuxNs112.eq_of_nnreal_lem_58, AuxNs112.h, AuxNs112.eq_of_nnreal_lem_58, smul, hh])))⟩
  · rw [← B.aux_sym_4277, AuxNs112.aux_sym_1324, AuxNs112.aux_sym_1324, ← hf, ← hf]
    exact (aux_eq_lem_5471 _ _ _ _).symm
  · exact (AuxNs112.aux_iff_lem_1170 hM i).1
      ((B.indicator_fld I γ e).congr ((aux_eq_lem_13353 i.aux_sym_10573.toAuxStruct334).trans hM) (back γ))

end aux_sym_4249.aux_sym_1256
