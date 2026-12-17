module
public import Proofs.Measure.MeasureMatrixDetDefs7
public import Proofs.Measure.MeasureEventuallyFilterEq5
public import Proofs.Measure.MeasureTendstoEventuallyLe13
import Proofs.Topology.TendstoEventuallyNhds19

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028

open aux_sym_10020
namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R)

private theorem aux_mem_lem_1188 {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable) (m : ℕ)
    {Q : (Fin m → auxDef_6683) → (Fin m → ℕ → ℝ) → (ℕ → ℕ) → Prop}
    (h : ∀ Z z, R.AuxNs212 Z z → R.AuxNs4317 (Q Z z)) : R.AuxNs4317 fun P => ∀ z : Fin m → ℕ → ℝ,
      (∀ α, z α ∈ 𝔖) → (∀ α, R.AuxNs2477 (z α)) → ∃ Z, R.AuxNs212 Z z ∧ Q Z z P := by
  have : Countable 𝔖 := count.to_subtype
  have key : ∀ y : Fin m → 𝔖, R.AuxNs4317 fun P => (∀ α, R.AuxNs2477 (y α : ℕ → ℝ)) →
      ∃ Z, R.AuxNs212 Z (fun α => (y α : ℕ → ℝ)) ∧ Q Z (fun α => (y α : ℕ → ℝ)) P := fun y =>
    AuxNs6363.AuxNs4317.aux_lem_508 fun hy => by
      obtain ⟨Z, aux_sym_5944, -⟩ := AuxNs6363.aux_exists_lem_49 (R := R) (σ := Empty) (Z := fun e => e.elim) (fun e => e.elim) hy
      exact (h Z _ aux_sym_5944).mono fun P hP => ⟨Z, aux_sym_5944, hP⟩
  exact (AuxNs6363.AuxNs4317.all key).mono fun P hP z hz hs => hP (fun α => ⟨z α, hz α⟩) hs

private theorem aux_lem_28086 {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable) :
    R.AuxNs4317 fun P => S.aux_decl_135.auxDef_6635 (.fin P) 𝔖 := by
  have hm : ∀ m : ℕ, R.AuxNs4317 fun P => ∀ z : Fin m → ℕ → ℝ, (∀ α, z α ∈ 𝔖) → (∀ α, R.AuxNs2477 (z α)) →
      ∃ Z, R.AuxNs212 Z z ∧ S.aux_decl_135.AuxNs259 (.fin P) (Set.range (S.aux_decl_135.K Z)) :=
    fun m => aux_mem_lem_1188 count m fun Z _ aux_sym_5944 =>
      AuxNs2304.aux_lem_992 (S := S) (AuxStruct239.AuxStruct302.aux_lem_28384 aux_sym_5944)
  refine ((AuxNs6363.AuxNs4317.all hm).aux_decl_400 AuxNs6363.aux_lem_22127).mono fun P hP => ?_
  intro σ _ Z z aux_sym_5944 hz
  obtain ⟨hP, h_step_6258⟩ := hP
  let e := Fintype.equivFin σ
  have h_step_49927 : R.AuxNs212 (Z ∘ e.symm) (z ∘ e.symm) := aux_sym_5944.comp e.symm.toEmbedding
  obtain ⟨Z₀, h_step_50784, hc⟩ := hP _ (z ∘ e.symm) (fun α => hz _) h_step_49927.2.1
  have h := S.aux_decl_135.aux_lem_9325 (AuxStruct239.AuxStruct302.aux_lem_28384 h_step_49927) e (S.aux_decl_135.aux_lem_33298 h_step_6258 h_step_50784 h_step_49927 hc)
  have e' : (Z ∘ e.symm) ∘ e = Z := by funext β; simp
  rwa [e'] at h

private theorem aux_le_lem_6441 {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable) :
    R.AuxNs4317 fun P => ∀ (Z : Fin 2 → auxDef_6683) z, R.AuxNs212 Z z → (∀ α, z α ∈ 𝔖) →
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
      S.aux_decl_135.AuxNs259 (.fin P) (Set.range (S.aux_decl_135.K ![Z 0 + Z 1, Z 0])) := by
  have h2 := aux_mem_lem_1188 count 2 (Q := fun Z z P =>
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
      S.aux_decl_135.AuxNs259 (.fin P) (Set.range (S.aux_decl_135.K ![Z 0 + Z 1, Z 0])))
    fun Z z aux_sym_5944 => AuxNs6363.AuxNs4317.aux_lem_508 fun hz => AuxNs2304.aux_lem_992 (S := S) (AuxStruct239.of_eventually_filter_lem_37 aux_sym_5944 hz)
  refine (h2.aux_decl_400 AuxNs6363.aux_lem_22127).mono fun P hP Z z aux_sym_5944 hz aux_sym_5952 => ?_
  obtain ⟨Z₀, h_step_50784, hc⟩ := hP.1 z hz aux_sym_5944.2.1
  exact S.aux_decl_135.of_eventually_filter_lem_32 hP.2 h_step_50784 aux_sym_5944 aux_sym_5952 (hc aux_sym_5952)

private theorem aux_mem_lem_2406 (hn : 0 < R.n) {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable) :
    R.AuxNs4317 fun P => ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖, AuxNs2304.AuxNs4035 R w w' → S.aux_decl_135.AuxNs57 (.fin P) 𝔖 w w' := by
  have hm : ∀ m : ℕ, R.AuxNs4317 fun P => ∀ z : Fin m → ℕ → ℝ, (∀ α, z α ∈ 𝔖) → (∀ α, R.AuxNs2477 (z α)) →
      ∃ Z, R.AuxNs212 Z z ∧ ∀ α γ : Fin m, α ≠ γ → AuxNs2304.AuxNs4035 R (z α) (z γ) →
        S.aux_decl_135.auxDef_6066 (.fin P) (aux_sym_2745 P) Z α γ :=
    fun m => aux_mem_lem_1188 count m fun Z z aux_sym_5944 =>
      AuxNs6363.AuxNs4317.all fun α => AuxNs6363.AuxNs4317.all fun γ =>
      AuxNs6363.AuxNs4317.aux_lem_508 fun aux_sym_8036 => AuxNs6363.AuxNs4317.aux_lem_508 fun aux_sym_10411 => AuxNs2304.aux_lem_30901 hn aux_sym_5944 aux_sym_8036 aux_sym_10411
  refine (((AuxNs6363.AuxNs4317.all hm).aux_decl_400 AuxNs6363.aux_lem_22127).aux_decl_400 AuxNs6363.eventually_filter_mem_lem_3).mono fun P hP => ?_
  obtain ⟨⟨hP, h_step_6258⟩, h_step_3053⟩ := hP
  intro w hw w' hw' aux_sym_10411 σ _ _ Z z α γ a aux_sym_8036 aux_sym_5944 hα hγ hz hI
  have hz' : ∀ δ, z δ ∈ 𝔖 := fun δ => by
    by_cases h1 : δ = α
    · rwa [h1, hα]
    by_cases h2 : δ = γ
    · rwa [h2, hγ]
    exact hz δ h1 h2
  have h_step_14889 : AuxNs2304.AuxNs4035 R (z α) (z γ) := by rw [hα, hγ]; exact aux_sym_10411
  let e := Fintype.equivFin σ
  have h_step_49927 : R.AuxNs212 (Z ∘ e.symm) (z ∘ e.symm) := aux_sym_5944.comp e.symm.toEmbedding
  obtain ⟨Z₀, h_step_50784, hs⟩ := hP _ (z ∘ e.symm) (fun β => hz' _) h_step_49927.2.1
  have h_step_35679 : AuxNs2304.AuxNs4035 R ((z ∘ e.symm) (e α)) ((z ∘ e.symm) (e γ)) := by
    simp only [Function.comp_apply, Equiv.symm_apply_apply]; exact h_step_14889
  have h_step_35310 : e α ≠ e γ := e.injective.ne aux_sym_8036
  have h1 := S.aux_decl_135.aux_lem_19772 h_step_6258 h_step_50784 h_step_49927 h_step_35310 ⟨_, h_step_35679.aux_sym_10048 h_step_50784 h_step_35310 h_step_3053⟩ (hs _ _ h_step_35310 h_step_35679)
  have h2 := S.aux_decl_135.aux_lem_18268 (AuxStruct239.AuxStruct302.aux_lem_28384 h_step_49927) e aux_sym_8036 ⟨z α, by
    simp only [Function.comp_apply, Equiv.symm_apply_apply]; exact h_step_14889.aux_sym_10048 aux_sym_5944 aux_sym_8036 h_step_3053⟩ h1
  have e' : (Z ∘ e.symm) ∘ e = Z := by funext β; simp
  rw [e'] at h2
  exact h2 a hI

variable {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
include count

omit count in
theorem aux_decl_173 (hn : 0 < R.n) :
    ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.aux_sym_3054 i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.aux_sym_1167 ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      S.aux_decl_135.aux_sym_8606 𝔖 P := by
  intro 𝔖 count
  obtain ⟨𝒢, h𝒢, h_step_50292, h_step_52168⟩ := ((aux_lem_28086 S count).aux_decl_400
    ((aux_le_lem_6441 S count).aux_decl_400 (aux_mem_lem_2406 S hn count))).aux_sym_3478
  exact ⟨𝒢, h𝒢, h_step_50292, h_step_52168⟩
end AuxStruct10

end aux_sym_4249.AuxNs1028
