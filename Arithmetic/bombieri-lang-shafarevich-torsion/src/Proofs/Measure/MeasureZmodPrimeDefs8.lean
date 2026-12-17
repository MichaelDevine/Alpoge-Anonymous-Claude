module

public import Proofs.Measure.MeasureZmodPrime42
import Proofs.Measure.MeasureAlgHomZmod2
import Proofs.Measure.MeasureZmodPrimeLe
import Proofs.Measure.MeasureZmodPrime12

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs2635
open aux_sym_10020 AuxNs355
open aux_sym_10033
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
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
theorem aux_sym_169 (Φ : AuxNs473 X η) : AuxNs435 𝒢 Φ Φ (AuxNs651.aux_sym_169 a).aux_sym_10573.toAuxStruct334 := ⟨rfl, fun _ _ => rfl, fun _ h => h⟩
theorem trans (h : AuxNs435 𝒢 Φ Φ₁ D) (h' : AuxNs435 𝒢 Φ₁ Φ' D') : AuxNs435 𝒢 Φ Φ' (D'.comp D) where
  H₀ := by rw [h'.H₀, h.H₀, aux_sym_3844.AuxStruct334.aux_eq_lem_15653]
  fix x hx := by rw [aux_sym_3844.AuxStruct334.aux_eq_lem_15653, h.fix x hx, h'.fix x hx]
  aux_sym_940 δ hδ := h'.aux_sym_940 δ (h.aux_sym_940 δ hδ)
variable (h : AuxNs435 𝒢 Φ Φ' D)
include h
theorem aux_le_lem_6218 {x : M.F} (hx : ∀ i, (𝒢 i).auxDef_9106 0 x) (y : M.F) : aux_sym_6129 y x ≤ aux_sym_6129 (D.aux_sym_4638 y) x := by
  simpa only [h.fix x hx] using aux_le_lem_5466 D y x
theorem aux_le_lem_2147 {x x' : M.F} (hx : ∀ i, (𝒢 i).auxDef_9106 0 x ∧ (𝒢 i).auxDef_9106 0 x') :
    aux_sym_3781 x x' Φ'.H₀ ≤ aux_sym_3781 x x' Φ.H₀ := by
  rw [aux_sym_3781, aux_sym_3781, h.H₀]
  linarith [h.aux_le_lem_6218 (fun i => (hx i).1) Φ.H₀, h.aux_le_lem_6218 (fun i => (hx i).2) Φ.H₀]
theorem sig (hc : ∀ i, AuxNs415 X (𝒢 i)) (hV : aux_sym_3781 X.V X.V' Φ.H₀ ≤ 0) : Φ'.sig = D.aux_sym_4638 Φ.sig := by
  have V := h.fix X.V fun i => (aux_lem_10453 (hc i)).1
  have V' := h.fix X.V' fun i => (aux_lem_10453 (hc i)).2
  have aux_sym_4773 := aux_eq_lem_854 D (by rw [V, V']; exact X.aux_lem_27520) (X.aux_lem_27520.aux_lem_31647 (neg_nonpos.1 hV))
  rw [AuxNs473.sig, AuxNs473.sig, aux_eq_lem_12456 D (by rw [eq_of_nnreal_lem_454, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, aux_sym_4773.2.2]), eq_of_nnreal_lem_454, V',
    h.H₀]
end AuxNs435

variable [IsAlgClosed K] (hM : M.aux_sym_127 = 1) (hc : ∀ i, AuxNs415 X (𝒢 i))
include hM hc
theorem aux_le_lem_5072 (i : ι) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : ∃ η > 0, ∀ Φ : AuxNs473 X η,
    ∃ (Φ' : AuxNs473 X ε) (D : aux_sym_3844.AuxStruct334 M M), AuxNs435 𝒢 Φ Φ' D ∧ aux_sym_3781 ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  obtain ⟨η, hη, cut⟩ := AuxNs473.aux_lem_28127 hM X hε
  obtain ⟨κ, small, hκ⟩ := ((aux_le_lem_4237 (E := fun κ => 2 * κ * (aux_sym_2804 X.auxDef_10489 + ε)) (by fun_prop) (by simp)
    hδ).and self_mem_nhdsWithin).exists
  have hκ : 0 < κ := hκ
  have aux_sym_5647 : Tendsto (fun j : ℕ => 2 / (p : ℝ) ^ j) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).const_div_atTop 2
  obtain ⟨j, hj⟩ := (aux_sym_5647.eventually (eventually_le_nhds (half_pos hκ))).exists
  obtain ⟨ϱ, h_step_2350⟩ := ((aux_sym_6440.tendsto_nhds_lem_263 ((𝒢 i).f 0)).eventually (eventually_le_nhds (half_pos hκ))).exists
  have aux_sym_3124 := dist_lem_20 hM (𝒢 i) j (θ := 0) ⟨le_rfl, zero_lt_one⟩ ϱ
  set c := auxDef_3599 p (𝒢 i).aux_sym_2786 j 0 ϱ
  refine ⟨η, hη, fun Φ => ?_⟩
  obtain ⟨Φ', hH, aux_sym_940⟩ := cut Φ c aux_sym_3124.inv fun n _ =>
    ⟨aux_sym_3124.aux_sym_10934 _ (aux_lem_16674 (hc i) n).1, aux_sym_3124.aux_sym_10934 _ (aux_lem_16674 (hc i) n).2⟩
  refine ⟨Φ', c.aux_sym_10573, ⟨hH _, fun x hx => aux_eq_lem_11636 c (aux_sym_3124.aux_sym_10934 x (hx i)), aux_sym_940⟩, ?_⟩
  have aux_sym_4773 : aux_sym_6440.AuxNs5301 c.z c.z' Φ'.H₀ := by
    rw [AuxNs473.H₀, hH]
    exact fun _ => c.aux_lem_19189 _
  refine (aux_sym_3124.aux_le_lem_2147 aux_sym_4773).trans (le_trans ?_ small)
  gcongr
  · exact aux_sym_6881 _
  · linarith
  · exact aux_le_lem_7201 Φ'
theorem aux_le_lem_8238 (h : ∀ i k, AuxNs415 (𝒢 i) (𝒢 k)) {δ : ℝ} (hδ : 0 < δ) (s : Finset ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ Φ : AuxNs473 X η, ∃ (Φ' : AuxNs473 X ε) (D : aux_sym_3844.AuxStruct334 M M), AuxNs435 𝒢 Φ Φ' D ∧
      ∀ i ∈ s, aux_sym_3781 ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  induction s using Finset.cons_induction generalizing ε with
  | empty => exact ⟨ε, hε, fun Φ => ⟨Φ, _, .aux_sym_169 Φ, by simp⟩⟩
  | cons i s _ ih =>
    obtain ⟨η₁, hη₁, last⟩ := aux_le_lem_5072 hM hc i hε hδ
    obtain ⟨η, hη, first⟩ := ih hη₁
    refine ⟨η, hη, fun Φ => ?_⟩
    obtain ⟨Φ₁, D, cut, small⟩ := first Φ
    obtain ⟨Φ', D', h_step_32867, aux_sym_6681⟩ := last Φ₁
    refine ⟨Φ', _, cut.trans h_step_32867, (Finset.forall_mem_cons _ _).2 ⟨aux_sym_6681, fun k hk => ?_⟩⟩
    exact (h_step_32867.aux_le_lem_2147 fun m => aux_lem_16674 (h k m) 0).trans (small k hk)

end aux_sym_4249.aux_sym_1256.AuxNs2635
