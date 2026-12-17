module

public import Proofs.Measure.MeasureTendstoEventually7
public import Proofs.Measure.MeasureTendstoEventually12
import Proofs.Topology.TendstoEventuallyNhds5

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

structure aux_sym_7861.AuxNs398 {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, aux_sym_7861 (L i)] (N : Type u) [aux_sym_7861 N] where
  cls : LatticeHom (∀ i, L i) N
  surj : Function.Surjective cls
  fld_534 : ∀ a, val (cls a) = aux_sym_10758 𝒰 fun i => val (a i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), aux_sym_127 (L i) ≤ C
theorem aux_sym_7861.exists_of_eventually_filter_lem_3 {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, aux_sym_7861 (L i)] (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), aux_sym_127 (L i) ≤ C) :
    ∃ (N : Type u) (_ : aux_sym_7861 N), Nonempty (aux_sym_7861.AuxNs398 𝒰 L N) :=
  letI := AuxNs3307.aux_sym_9228.auxDef_4264 h
  ⟨AuxNs3307.aux_sym_9228 𝒰 L, this, ⟨⟨AuxNs3307.aux_sym_9228.aux_sym_205 𝒰 L, AuxNs3307.aux_sym_9228.aux_surjective_lem_12, fun _ => rfl, C, h⟩⟩⟩
theorem aux_sym_7861.aux_lem_18631 {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, aux_sym_7861 (L i)] (C : ℝ)
    (h : ∀ i, aux_sym_127 (L i) ≤ C) : ∃ (N : Type u) (_ : aux_sym_7861 N), Nonempty (aux_sym_7861.AuxNs398 𝒰 L N) :=
  aux_sym_7861.exists_of_eventually_filter_lem_3 𝒰 L C (.of_forall h)
namespace aux_sym_7861.AuxNs398
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, aux_sym_7861 (L i)] {N : Type u} [aux_sym_7861 N]
  (U : aux_sym_7861.AuxNs398 𝒰 L N)
theorem tendsto_nhds_lem_153 (a : ∀ i, L i) : Tendsto (fun i => val (a i)) 𝒰 (𝓝 (val (U.cls a))) :=
  let ⟨_, hC⟩ := U.bdd
  U.fld_534 a ▸ AuxNs3307.tendsto_nhds_lem_50 hC a
theorem tendsto_nhds_lem_214 (a b : ∀ i, L i) :
    Tendsto (fun i => AuxStruct315.rel (a i) (b i)) 𝒰 (𝓝 (AuxStruct315.rel (U.cls a) (U.cls b))) := by
  rw [AuxStruct315.rel, ← InfHomClass.map_inf]
  exact (U.tendsto_nhds_lem_153 a).sub (U.tendsto_nhds_lem_153 (a ⊓ b))
theorem tendsto_nhds_lem_300 (a b : ∀ i, L i) :
    Tendsto (fun i => AuxStruct315.aux_decl_247 (a i) (b i)) 𝒰 (𝓝 (AuxStruct315.aux_decl_247 (U.cls a) (U.cls b))) := by
  simpa only [AuxStruct315.aux_eq_lem_3486] using (U.tendsto_nhds_lem_214 a b).add (U.tendsto_nhds_lem_214 b a)
theorem tendsto_nhds_iff_lem_5 {a b : ∀ i, L i} :
    U.cls a ≤ U.cls b ↔ Tendsto (fun i => AuxStruct315.rel (a i) (b i)) 𝒰 (𝓝 0) :=
  ⟨fun h => AuxStruct315.aux_sym_7315 h ▸ U.tendsto_nhds_lem_214 a b,
    fun h => AuxStruct315.aux_le_lem_4638 (tendsto_nhds_unique (U.tendsto_nhds_lem_214 a b) h).le⟩
theorem aux_eq_lem_16480 {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) : U.cls a = U.cls b :=
  AuxStruct315.aux_eq_lem_553 (tendsto_nhds_unique (U.tendsto_nhds_lem_300 a b) (AuxNs3307.aux_sym_7087.of_eventually_filter_lem h))
theorem aux_sym_3237 : U.cls ⊤ = ⊤ :=
  let ⟨_, ha⟩ := U.surj ⊤
  top_unique (ha.ge.trans (OrderHomClass.mono U.cls le_top))
theorem aux_eq_lem_16212 : U.cls ⊥ = ⊥ :=
  let ⟨_, ha⟩ := U.surj ⊥
  bot_unique ((OrderHomClass.mono U.cls bot_le).trans ha.le)
include U in
theorem tendsto_nhds_lem_223 : Tendsto (fun i => aux_sym_127 (L i)) 𝒰 (𝓝 (aux_sym_127 N)) := by
  have h := U.tendsto_nhds_lem_153 ⊤
  rwa [U.aux_sym_3237] at h
theorem aux_lem_12589 {L' : I → Type u} [∀ i, aux_sym_7861 (L' i)] {N' : Type u} [aux_sym_7861 N'] (U' : aux_sym_7861.AuxNs398 𝒰 L' N')
    (f : ∀ i, L i → L' i) (C : ℝ) (hf : ∀ᶠ i in (𝒰 : Filter I), Monotone (f i) ∧
      ∀ a b, b ≤ a → val (f i a) - val (f i b) ≤ C * (val a - val b)) :
    ∃ F : N →o N', (∀ a, F (U.cls a) = U'.cls fun i => f i (a i)) ∧
      ∀ a b, b ≤ a → val (F a) - val (F b) ≤ C * (val a - val b) := by
  have key : ∀ a b, U.cls a ≤ U.cls b → (U'.cls fun i => f i (a i)) ≤ U'.cls fun i => f i (b i) := fun a b hab => by
    refine U'.tendsto_nhds_iff_lem_5.2 (squeeze_zero' (.of_forall fun _ => AuxStruct315.aux_le_lem_9282 ..) (hf.mono fun i hi => ?_)
      (by simpa using (U.tendsto_nhds_iff_lem_5.1 hab).const_mul C))
    exact (sub_le_sub_left (AuxStruct315.aux_sym_5520 (hi.1.map_inf_le _ _)) _).trans (hi.2 _ _ inf_le_left)
  choose r hr using U.surj
  have hF : ∀ a, (U'.cls fun i => f i (r (U.cls a) i)) = U'.cls fun i => f i (a i) := fun a =>
    le_antisymm (key _ _ (hr _).le) (key _ _ (hr _).ge)
  refine ⟨⟨fun x => U'.cls fun i => f i (r x i), fun x y hxy => key _ _ (by rwa [hr, hr])⟩, hF, fun x y hxy => ?_⟩
  obtain ⟨a, rfl⟩ := U.surj x
  obtain ⟨b, rfl⟩ : ∃ b, U.cls (a ⊓ b) = y := ⟨r y, by rw [InfHomClass.map_inf, hr, inf_eq_right.2 hxy]⟩
  change val (U'.cls fun i => f i (r (U.cls a) i)) - val (U'.cls fun i => f i (r (U.cls (a ⊓ b)) i)) ≤ _
  rw [hF, hF]
  exact le_of_tendsto_of_tendsto ((U'.tendsto_nhds_lem_153 _).sub (U'.tendsto_nhds_lem_153 _))
    (((U.tendsto_nhds_lem_153 a).sub (U.tendsto_nhds_lem_153 (a ⊓ b))).const_mul C) (hf.mono fun i hi => hi.2 _ _ inf_le_left)
end aux_sym_7861.AuxNs398

end aux_sym_4249
