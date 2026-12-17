module
public import Proofs.NumberField.NumberFieldPlaceFinrankDefs2
public import Proofs.NumberField.NumberFieldValuationFinsetEqZero

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.NumberFieldFinsetNs5
open Finset NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A C : Finset K)

theorem aux_eq_lem_6568 {n n' : HeightOneSpectrum (𝓞 K) → ℤ} (hn : n ≤ n') {a a' : K}
    (h : aux_sym_269 P n' a = aux_sym_269 P n' a') : aux_sym_269 P n a = aux_sym_269 P n a' := by
  funext q
  by_cases hq : q ∈ P
  · rw [AuxNs6555.iff_of_finset_lem_59 q n a a' hq]
    have h' := congrFun h q
    rw [AuxNs6555.iff_of_finset_lem_59 q n' a a' hq] at h'
    exact AuxNs6555.aux_le_lem_5796 q (hn q) h'
  · simp [aux_sym_269, hq]

theorem of_finset_lem_136 (σ : AuxNs343 K) (hσ : σ.AuxNs91 P A C) {A'' : Finset K} (hA : A'' ⊆ σ.A') (aux_sym_8036 : A''.Nonempty)
    {n' : HeightOneSpectrum (𝓞 K) → ℤ} (hn : σ.n ≤ n') :
    (⟨A'', n', σ.lam, σ.mu, σ.F⟩ : AuxNs343 K).AuxNs91 P A C := by
  obtain ⟨hsub, _, hF, hF₂, h_step_9912⟩ := hσ
  refine ⟨hA.trans hsub, aux_sym_8036, fun a ha a' ha' c hc c' hc' => hF a (hA ha) a' (hA ha') c hc c' hc',
    fun a ha a' ha' c hc c' hc' => hF₂ a (hA ha) a' (hA ha') c hc c' hc', fun a ha a' ha' c hc h => ?_⟩
  exact h_step_9912 a (hA ha) a' (hA ha') c hc (aux_eq_lem_6568 P hn h)

theorem aux_lem_2940 (σ : AuxNs343 K) (hσ : σ.AuxNs91 P A C) (q : HeightOneSpectrum (𝓞 K)) (τ₂ : AuxNs343 K)
    (h₂ : τ₂.A' = ∅) (hn₂ : σ.n ≤ τ₂.n) (hl₂ : τ₂.lam ≤ σ.lam) (hm₂ : τ₂.mu ≤ σ.mu) (hF₂ : τ₂.F ≤ σ.F) :
    AuxNs343.AuxNs57 P A C σ ⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ τ₂ := by
  have hle : σ.n ≤ Function.update σ.n q (σ.n q + 1) := by
    intro q'
    by_cases hq : q' = q
    · subst hq
      simp
    · simp [Function.update_of_ne hq]
  refine ⟨of_finset_lem_136 P A C σ hσ subset_rfl hσ.2.1 hle, Or.inl h₂, by simp [h₂], by simp [h₂], ?_⟩
  intro τ hτ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
  rcases hτ with rfl | rfl
  · exact ⟨hle, le_rfl, le_rfl, le_rfl⟩
  · exact ⟨hn₂, hl₂, hm₂, hF₂⟩

theorem of_finset_lem_250 (σ : AuxNs343 K) (hσ : σ.AuxNs91 P A C) {A₁ : Finset K} (hA : A₁ ⊆ σ.A') (aux_sym_8036 : A₁.Nonempty)
    {n₁ : HeightOneSpectrum (𝓞 K) → ℤ} (hn : σ.n ≤ n₁) :
    AuxNs343.AuxNs57 P A C σ ⟨A₁, n₁, σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩ := by
  refine ⟨of_finset_lem_136 P A C σ hσ hA aux_sym_8036 hn, ?_, disjoint_sdiff, union_sdiff_of_subset hA, ?_⟩
  · rcases (σ.A' \ A₁).eq_empty_or_nonempty with h | h
    · exact Or.inl h
    · exact Or.inr (of_finset_lem_136 P A C σ hσ sdiff_subset h le_rfl)
  · intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · exact ⟨hn, le_rfl, le_rfl, le_rfl⟩
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

end AuxNs3019.AuxNs6261.NumberFieldFinsetNs5
