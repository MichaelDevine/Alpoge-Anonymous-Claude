module

public import Proofs.Measure.MeasureTendstoEventuallyLe10
public import Proofs.Measure.MeasureTendstoEventually19
import Proofs.Topology.TendstoEventuallyNhds17

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

structure aux_sym_7861.AuxNs398 {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, aux_sym_7861 (L i)]
    (N : Type u) [aux_sym_7861 N] where
  cls : LatticeHom (∀ i, L i) N
  surj : Function.Surjective cls
  fld_534 : ∀ a, val (cls a) = aux_sym_10758 𝒰 fun i => val (a i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), aux_sym_127 (L i) ≤ C

theorem aux_sym_7861.exists_of_eventually_filter_lem_3 {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, aux_sym_7861 (L i)]
    (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), aux_sym_127 (L i) ≤ C) :
    ∃ (N : Type u) (_ : aux_sym_7861 N), Nonempty (aux_sym_7861.AuxNs398 𝒰 L N) := by
  let _ := AuxNs3307.aux_sym_9228.auxDef_4264 h
  exact ⟨_, inferInstance, ⟨⟨AuxNs3307.aux_sym_9228.aux_sym_205 𝒰 L, AuxNs3307.aux_sym_9228.aux_surjective_lem_12,
    fun _ => rfl, C, h⟩⟩⟩

theorem aux_sym_7861.aux_lem_18631 {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, aux_sym_7861 (L i)]
    (C : ℝ)
    (h : ∀ i, aux_sym_127 (L i) ≤ C) : ∃ (N : Type u) (_ : aux_sym_7861 N), Nonempty (aux_sym_7861.AuxNs398 𝒰 L N) :=
  aux_sym_7861.exists_of_eventually_filter_lem_3 𝒰 L C (.of_forall h)

namespace aux_sym_7861.AuxNs398
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, aux_sym_7861 (L i)] {N : Type u} [aux_sym_7861 N]
  (U : aux_sym_7861.AuxNs398 𝒰 L N)

theorem tendsto_nhds_lem_153 (a : ∀ i, L i) : Tendsto (fun i => val (a i)) 𝒰 (𝓝 (val (U.cls a))) := by
  obtain ⟨C, hC⟩ := U.bdd
  exact U.fld_534 a ▸ tendsto_nhds_lem_109 𝒰 (hC.mono fun i hi =>
    (abs_of_nonneg (aux_sym_7861.aux_sym_10201 _)).trans_le ((aux_sym_7861.aux_sym_630 _).trans hi))

theorem tendsto_nhds_lem_214 (a b : ∀ i, L i) :
    Tendsto (fun i => AuxStruct315.rel (a i) (b i)) 𝒰 (𝓝 (AuxStruct315.rel (U.cls a) (U.cls b))) := by
  simpa only [AuxStruct315.rel, InfHomClass.map_inf, Pi.inf_apply] using
    (U.tendsto_nhds_lem_153 a).sub (U.tendsto_nhds_lem_153 (a ⊓ b))

theorem tendsto_nhds_lem_300 (a b : ∀ i, L i) :
    Tendsto (fun i => AuxStruct315.aux_decl_247 (a i) (b i)) 𝒰 (𝓝 (AuxStruct315.aux_decl_247 (U.cls a) (U.cls b))) := by
  simpa only [AuxStruct315.aux_decl_247, InfHomClass.map_inf, SupHomClass.map_sup, Pi.inf_apply,
    Pi.sup_apply] using
    (U.tendsto_nhds_lem_153 (a ⊔ b)).sub (U.tendsto_nhds_lem_153 (a ⊓ b))

theorem tendsto_nhds_iff_lem_5 {a b : ∀ i, L i} :
    U.cls a ≤ U.cls b ↔ Tendsto (fun i => AuxStruct315.rel (a i) (b i)) 𝒰 (𝓝 0) :=
  ⟨fun h => by simpa [AuxStruct315.aux_sym_7315 h] using U.tendsto_nhds_lem_214 a b,
    fun h => AuxStruct315.aux_le_lem_4638 (tendsto_nhds_unique (U.tendsto_nhds_lem_214 a b) h).le⟩

theorem aux_eq_lem_16480 {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) : U.cls a = U.cls b :=
  AuxStruct315.aux_eq_lem_553 <| tendsto_nhds_unique (U.tendsto_nhds_lem_300 a b) <|
    tendsto_const_nhds.congr' (h.mono fun i hi => by simp [hi, AuxStruct315.aux_sym_5233])

theorem aux_sym_3237 : U.cls ⊤ = ⊤ :=
  let ⟨_, hb⟩ := U.surj ⊤
  top_unique (hb ▸ OrderHomClass.mono U.cls le_top)

theorem aux_eq_lem_16212 : U.cls ⊥ = ⊥ :=
  let ⟨_, hb⟩ := U.surj ⊥
  bot_unique (hb ▸ OrderHomClass.mono U.cls bot_le)

include U in
theorem tendsto_nhds_lem_223 : Tendsto (fun i => aux_sym_127 (L i)) 𝒰 (𝓝 (aux_sym_127 N)) := by
  simpa [aux_sym_127, U.aux_sym_3237] using U.tendsto_nhds_lem_153 ⊤

theorem aux_lem_12589 {L' : I → Type u} [∀ i, aux_sym_7861 (L' i)] {N' : Type u} [aux_sym_7861 N']
    (U' : aux_sym_7861.AuxNs398 𝒰 L' N')
    (f : ∀ i, L i → L' i) (C : ℝ) (hf : ∀ᶠ i in (𝒰 : Filter I), Monotone (f i) ∧
      ∀ a b, b ≤ a → val (f i a) - val (f i b) ≤ C * (val a - val b)) :
    ∃ F : N →o N', (∀ a, F (U.cls a) = U'.cls fun i => f i (a i)) ∧
      ∀ a b, b ≤ a → val (F a) - val (F b) ≤ C * (val a - val b) := by
  choose rep hrep using U.surj
  have key a b : AuxStruct315.rel (U'.cls fun i => f i (a i)) (U'.cls fun i => f i (b i)) ≤
      C * AuxStruct315.rel (U.cls a) (U.cls b) :=
    le_of_tendsto_of_tendsto (U'.tendsto_nhds_lem_214 _ _) ((U.tendsto_nhds_lem_214 a b).const_mul C)
      (hf.mono fun i hi => by
        unfold AuxStruct315.rel
        linarith [hi.2 _ (a i ⊓ b i) inf_le_left, AuxStruct315.aux_sym_5520 (hi.1.map_inf_le (a i) (b i))])
  have le a b (h : U.cls a ≤ U.cls b) : U'.cls (fun i => f i (a i)) ≤ U'.cls fun i => f i (b i) :=
    AuxStruct315.aux_le_lem_4638 ((key a b).trans (by rw [AuxStruct315.aux_sym_7315 h, mul_zero]))
  have mono : Monotone fun x => U'.cls fun i => f i (rep x i) :=
    fun y x h => le (rep y) (rep x) (by rwa [hrep, hrep])
  refine ⟨⟨_, mono⟩, fun a => le_antisymm (le _ _ (hrep _).le) (le _ _ (hrep _).ge),
    fun x y h => ?_⟩
  simpa only [OrderHom.coe_mk, hrep, AuxStruct315.aux_eq_lem_12754, sup_eq_left.2 h, sup_eq_left.2 (mono h)]
    using key (rep x) (rep y)

end aux_sym_7861.AuxNs398

end aux_sym_4249
