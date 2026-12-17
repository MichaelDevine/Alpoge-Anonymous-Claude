module

public import Proofs.Measure.MeasureZmodPrime125
import Proofs.Measure.MeasureAlgHomZmod4
import Proofs.Measure.MeasureZmodPrimeLe32
import Proofs.Measure.MeasureLinIndepZmod

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs2635
open aux_sym_10020 AuxNs355
open aux_sym_10033
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N}
open AuxNs112 AuxNs5423 AuxNs5822
variable {ι : Type} (𝒢 : ι → AuxNs112 a) {X : AuxNs112 a}
structure AuxNs435 {η ε : ℝ} (Φ : AuxNs473 X η) (Φ' : AuxNs473 X ε) (D : aux_sym_3844.AuxStruct334 M M) : Prop where
  H₀ : Φ'.H₀ = D.aux_sym_4638 Φ.H₀
  fix : ∀ x, (∀ i, (𝒢 i).auxDef_9106 0 x) → D.aux_sym_4638 x = x
  aux_sym_940 : ∀ δ, Φ.AuxNs99 δ → Φ'.AuxNs99 δ
variable {𝒢}
namespace AuxNs435
variable {η η' ε : ℝ} {Φ : AuxNs473 X η} {Φ₁ : AuxNs473 X η'} {Φ' : AuxNs473 X ε} {D D' : aux_sym_3844.AuxStruct334 M M}
theorem aux_sym_169 (Φ : AuxNs473 X η) : AuxNs435 𝒢 Φ Φ (AuxNs651.aux_sym_169 a).aux_sym_10573.toAuxStruct334 :=
  ⟨rfl, fun _ _ => rfl, fun _ => id⟩
theorem trans (h : AuxNs435 𝒢 Φ Φ₁ D) (h' : AuxNs435 𝒢 Φ₁ Φ' D') : AuxNs435 𝒢 Φ Φ' (D'.comp D) where
  H₀ := by rw [h'.H₀, h.H₀]; rfl
  fix x hx := by rw [aux_sym_3844.AuxStruct334.aux_eq_lem_15653, h.fix x hx, h'.fix x hx]
  aux_sym_940 δ hs := h'.aux_sym_940 δ (h.aux_sym_940 δ hs)
variable (h : AuxNs435 𝒢 Φ Φ' D)
include h
theorem aux_le_lem_6218 {x : M.F} (hx : ∀ i, (𝒢 i).auxDef_9106 0 x) (y : M.F) : aux_sym_6129 y x ≤ aux_sym_6129 (D.aux_sym_4638 y) x := by
  simpa only [h.fix x hx] using aux_le_lem_5466 D y x
theorem aux_le_lem_2147 {x x' : M.F} (hx : ∀ i, (𝒢 i).auxDef_9106 0 x ∧ (𝒢 i).auxDef_9106 0 x') :
    aux_sym_3781 x x' Φ'.H₀ ≤ aux_sym_3781 x x' Φ.H₀ := by
  rw [aux_sym_3781, aux_sym_3781, h.H₀]
  linarith [h.aux_le_lem_6218 (fun i => (hx i).1) Φ.H₀, h.aux_le_lem_6218 (fun i => (hx i).2) Φ.H₀]
theorem sig (hc : ∀ i, AuxNs415 X (𝒢 i)) (hV : aux_sym_3781 X.V X.V' Φ.H₀ ≤ 0) :
    Φ'.sig = D.aux_sym_4638 Φ.sig := by
  have aux_sym_3082 : D.aux_sym_4638 X.V' = X.V' := h.fix _ fun i => (aux_lem_10453 (hc i)).2
  have h₁ := h.aux_le_lem_6218 (fun i => (aux_lem_10453 (hc i)).1) Φ.H₀
  have h₂ := X.aux_lem_27520.aux_le_lem_6218 (D.aux_sym_4638 Φ.H₀)
  rw [AuxNs473.sig, AuxNs473.sig, h.H₀, aux_eq_lem_12456 D, eq_of_nnreal_lem_454, aux_sym_3082]
  rw [eq_of_nnreal_lem_454, aux_sym_3082, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359]
  rw [aux_sym_3781] at hV
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
end AuxNs435
variable [IsAlgClosed K] (hM : M.aux_sym_127 = 1) (hc : ∀ i, AuxNs415 X (𝒢 i))
include hM hc
theorem aux_le_lem_5072 (i : ι) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : ∃ η > 0, ∀ Φ : AuxNs473 X η,
    ∃ (Φ' : AuxNs473 X ε) (D : aux_sym_3844.AuxStruct334 M M),
      AuxNs435 𝒢 Φ Φ' D ∧ aux_sym_3781 ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  obtain ⟨η, hη, cut⟩ := AuxNs473.aux_lem_28127 hM X hε
  have hB : 0 < aux_sym_2804 X.auxDef_10489 + η + 1 := by linarith [aux_sym_6881 X.auxDef_10489]
  have lim := (aux_sym_6440.tendsto_nhds_lem_263 ((𝒢 i).f 0)).add ((tendsto_pow_atTop_atTop_of_one_lt
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).const_div_atTop (2 : ℝ))
  rw [add_zero] at lim
  obtain ⟨n, hn⟩ := (lim.eventually (eventually_le_nhds (div_pos (half_pos hδ) hB))).exists
  have aux_sym_3124 := dist_lem_20 hM (𝒢 i) n (θ := 0) (by simp) n
  generalize auxDef_3599 p (𝒢 i).aux_sym_2786 n 0 n = c at aux_sym_3124
  refine ⟨η, hη, fun Φ => ?_⟩
  obtain ⟨Φ', hH, hs⟩ := cut Φ _ aux_sym_3124.inv fun k hk => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    exacts [⟨aux_sym_3124.aux_sym_10934 _ (hc i).1, aux_sym_3124.aux_sym_10934 _ (hc i).2.1⟩,
      ⟨aux_sym_3124.aux_sym_10934 _ (hc i).2.2.1, aux_sym_3124.aux_sym_10934 _ (hc i).2.2.2⟩]
  have e₀ : Φ'.H₀ = _ := hH (e p 0)
  refine ⟨Φ', _, ⟨e₀, fun x hx => aux_eq_lem_11636 _ (aux_sym_3124.aux_sym_10934 x (hx i)), hs⟩, ?_⟩
  have key := mul_le_mul hn (show aux_sym_2804 Φ.H₀ ≤ aux_sym_2804 X.auxDef_10489 + η + 1 by linarith [aux_le_lem_7201 Φ])
    (aux_sym_6881 _) (div_pos (half_pos hδ) hB).le
  rw [div_mul_cancel₀ _ hB.ne'] at key
  rw [e₀]
  refine (aux_sym_3124.aux_le_lem_2147 (y := c.aux_sym_10573.aux_sym_4638 Φ.H₀) fun _ => c.aux_lem_19189 _).trans ?_
  rw [aux_eq_lem_5348]
  linarith
theorem aux_le_lem_8238 (h : ∀ i k, AuxNs415 (𝒢 i) (𝒢 k)) {δ : ℝ} (hδ : 0 < δ) (s : Finset ι) {ε : ℝ}
    (hε : 0 < ε) : ∃ η > 0, ∀ Φ : AuxNs473 X η, ∃ (Φ' : AuxNs473 X ε) (D : aux_sym_3844.AuxStruct334 M M), AuxNs435 𝒢 Φ Φ' D ∧
      ∀ i ∈ s, aux_sym_3781 ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty => exact ⟨ε, hε, fun Φ => ⟨Φ, _, AuxNs435.aux_sym_169 Φ, by simp⟩⟩
  | @insert i s _ ih =>
    obtain ⟨η₁, hη₁, one⟩ := aux_le_lem_5072 hM hc i hε hδ
    obtain ⟨η, hη, aux_sym_9663⟩ := ih hη₁
    refine ⟨η, hη, fun Φ => ?_⟩
    obtain ⟨Φ₁, D, hD, hs⟩ := aux_sym_9663 Φ
    obtain ⟨Φ', D', hD', hi⟩ := one Φ₁
    refine ⟨Φ', _, hD.trans hD', (Finset.forall_mem_insert _ _ _).2 ⟨hi, fun k hk => ?_⟩⟩
    exact (hD'.aux_le_lem_2147 fun m => ⟨(h k m).1, (h k m).2.1⟩).trans (hs k hk)
end aux_sym_4249.aux_sym_1256.AuxNs2635
