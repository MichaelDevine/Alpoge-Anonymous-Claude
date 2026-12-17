module

public import Proofs.Measure.MeasureMatrixDetDefs
public import Proofs.Measure.MeasureEventuallyFilterEq2
public import Proofs.Measure.MeasureTendstoEventuallyLe4
import Proofs.Topology.TendstoEventuallyNhds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028

open aux_sym_10020
namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R)

private theorem aux_exists_lem_84 {σ : Type} [Fintype σ] {z : σ → ℕ → ℝ} (hz : ∀ α, R.AuxNs2477 (z α)) :
    ∃ Z, R.AuxNs212 Z z :=
  (AuxNs6363.aux_exists_lem_49 (σ := Empty) (Z := fun α => α.elim) (fun α => α.elim) hz).imp fun _ => And.left

private theorem aux_mem_lem_722 {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
    {Q : ∀ m, (Fin m → auxDef_6683) → (Fin m → ℕ → ℝ) → (ℕ → ℕ) → Prop}
    (h : ∀ m Z z, R.AuxNs212 Z z → R.AuxNs4317 (Q m Z z)) : R.AuxNs4317 fun P => ∀ m (z : Fin m → ℕ → ℝ),
      (∀ α, z α ∈ 𝔖) → (∀ α, R.AuxNs2477 (z α)) → ∃ Z, R.AuxNs212 Z z ∧ Q m Z z P := by
  refine .all fun m => .aux_decl_65 (Set.countable_pi fun _ => count) fun z _ => .aux_lem_508 fun hz => ?_
  obtain ⟨Z, aux_sym_5944⟩ := aux_exists_lem_84 hz
  exact (h m Z z aux_sym_5944).mono fun P hP => ⟨Z, aux_sym_5944, hP⟩

private theorem aux_exists_lem_408 {𝔖 : Set (ℕ → ℝ)} {Q : ∀ m, (Fin m → auxDef_6683) → (Fin m → ℕ → ℝ) → Prop}
    (h : ∀ m (z : Fin m → ℕ → ℝ), (∀ α, z α ∈ 𝔖) → (∀ α, R.AuxNs2477 (z α)) → ∃ Z, R.AuxNs212 Z z ∧ Q m Z z)
    {σ : Type} [Fintype σ] {Z : σ → auxDef_6683} {z} (aux_sym_5944 : R.AuxNs212 Z z) (hz : ∀ α, z α ∈ 𝔖) :
    ∃ (m : ℕ) (e : σ ≃ Fin m) (Z₀ : Fin m → auxDef_6683), R.AuxNs212 Z₀ (z ∘ e.symm) ∧ R.AuxNs212 (Z₀ ∘ e) z ∧
      Q m Z₀ (z ∘ e.symm) := by
  let e := Fintype.equivFin σ
  obtain ⟨Z₀, h_step_50784, hQ⟩ := h _ (z ∘ e.symm) (fun _ => hz _) fun _ => aux_sym_5944.2.1 _
  exact ⟨_, e, Z₀, h_step_50784, by simpa [Function.comp_def] using h_step_50784.comp e.toEmbedding, hQ⟩

variable {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
include count

private theorem aux_lem_28086 : R.AuxNs4317 fun P => S.aux_decl_135.auxDef_6635 (.fin P) 𝔖 := by
  have aux_sym_10824 := aux_mem_lem_722 count (Q := fun _ Z _ P => S.aux_decl_135.AuxNs259 (.fin P) (Set.range (S.K Z)))
    fun _ _ _ aux_sym_5944 => AuxNs2304.aux_lem_992 (.aux_lem_28384 aux_sym_5944)
  refine (aux_sym_10824.aux_decl_400 AuxNs6363.aux_lem_22127).mono fun P ⟨h, hP⟩ σ _ Z z aux_sym_5944 hz => ?_
  obtain ⟨m, e, Z₀, h_step_50784, h_step_36164, clean⟩ := aux_exists_lem_408 h aux_sym_5944 hz
  exact S.aux_decl_135.aux_lem_33298 hP h_step_36164 aux_sym_5944 (S.aux_decl_135.aux_lem_9325 (.aux_lem_28384 h_step_50784) e clean)

private theorem aux_le_lem_6441 : R.AuxNs4317 fun P => ∀ (Z : Fin 2 → auxDef_6683) z, R.AuxNs212 Z z → (∀ α, z α ∈ 𝔖) →
    (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
    S.aux_decl_135.AuxNs259 (.fin P) (Set.range (S.aux_decl_135.K ![Z 0 + Z 1, Z 0])) := by
  have aux_sym_10824 : R.AuxNs4317 fun P => ∀ z ∈ {z : Fin 2 → ℕ → ℝ | ∀ α, z α ∈ 𝔖}, (∀ α, R.AuxNs2477 (z α)) →
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
      ∃ Z, R.AuxNs212 Z z ∧ S.aux_decl_135.AuxNs259 (.fin P) (Set.range (S.K ![Z 0 + Z 1, Z 0])) := by
    refine .aux_decl_65 (Set.countable_pi fun _ => count) fun z _ => .aux_lem_508 fun hz => .aux_lem_508 fun aux_sym_10411 => ?_
    obtain ⟨Z, aux_sym_5944⟩ := aux_exists_lem_84 hz
    exact (AuxNs2304.aux_lem_992 (AuxStruct239.of_eventually_filter_lem_37 aux_sym_5944 aux_sym_10411)).mono fun P hP => ⟨Z, aux_sym_5944, hP⟩
  refine (aux_sym_10824.aux_decl_400 AuxNs6363.aux_lem_22127).mono fun P ⟨h, hP⟩ Z z aux_sym_5944 hz aux_sym_10411 => ?_
  obtain ⟨Z₀, h_step_50784, clean⟩ := h z hz aux_sym_5944.2.1 aux_sym_10411
  exact S.aux_decl_135.of_eventually_filter_lem_32 hP h_step_50784 aux_sym_5944 aux_sym_10411 clean

private theorem aux_mem_lem_2406 (hn : 0 < R.n) : R.AuxNs4317 fun P => ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖,
    AuxNs2304.AuxNs4035 R w w' → S.aux_decl_135.AuxNs57 (.fin P) 𝔖 w w' := by
  have aux_sym_10824 := aux_mem_lem_722 count (Q := fun _ Z z P => ∀ α γ, α ≠ γ → AuxNs2304.AuxNs4035 R (z α) (z γ) →
      S.aux_decl_135.auxDef_6066 (.fin P) (aux_sym_2745 P) Z α γ)
    fun _ _ _ aux_sym_5944 => .all fun _ => .all fun _ => .aux_lem_508 fun aux_sym_8036 => .aux_lem_508 fun aux_sym_10411 => AuxNs2304.aux_lem_30901 hn aux_sym_5944 aux_sym_8036 aux_sym_10411
  refine (aux_sym_10824.aux_decl_400 AuxNs6363.eventually_filter_mem_lem_3).mono fun P ⟨h, aux_sym_3054⟩ w hw w' hw' aux_sym_10411 σ _ _ Z z α γ a aux_sym_8036 aux_sym_5944 hα hγ aux_sym_5108 ha => ?_
  subst hα hγ
  have hz : ∀ δ, z δ ∈ 𝔖 := fun δ => by
    by_cases h₁ : δ = α
    · rwa [h₁]
    by_cases h₂ : δ = γ
    · rwa [h₂]
    exact aux_sym_5108 δ h₁ h₂
  obtain ⟨m, e, Z₀, h_step_50784, h_step_36164, step⟩ := aux_exists_lem_408 h aux_sym_5944 hz
  have size := Exists.intro _ (aux_sym_10411.aux_sym_10048 h_step_36164 aux_sym_8036 aux_sym_3054)
  exact S.aux_decl_135.aux_lem_19772 (AuxNs6363.of_eventually_filter_lem_12 aux_sym_3054) h_step_36164 aux_sym_5944 aux_sym_8036 size (S.aux_decl_135.aux_lem_18268 (.aux_lem_28384 h_step_50784) e aux_sym_8036
    size (step _ _ (e.injective.ne aux_sym_8036) (by simpa using aux_sym_10411))) a ha

omit count in
theorem aux_decl_173 (hn : 0 < R.n) :
    ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.aux_sym_3054 i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.aux_sym_1167 ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      S.aux_decl_135.aux_sym_8606 𝔖 P := fun _ count =>
  ((S.aux_lem_28086 count).aux_decl_400 ((S.aux_le_lem_6441 count).aux_decl_400 (S.aux_mem_lem_2406 count hn))).aux_sym_3478
end AuxStruct10

end aux_sym_4249.AuxNs1028
