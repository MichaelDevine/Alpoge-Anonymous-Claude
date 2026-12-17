import Proofs.Measure.MeasureIntermediateFieldMvpoly8

noncomputable section

open Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.Core

section AuxNs1905

variable {X Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] {n : ℕ}
  {U : aux_sym_2191 X n} {π' : Y → X} {π : Y' → X} {s : Y' → Y}

private lemma of_complex_continuous_lem (hs : Continuous s) (h_step_39416 : ∀ w, π' (s w) = π w) {f : Y → ℂ}
    (hf : (U.pull π').aux_sym_8435 f) : (U.pull π).aux_sym_8435 (f ∘ s) := by
  intro O σ hσ
  have h_step_16355 : (U.pull π').auxDef_2664 O (s ∘ σ) := by
    refine ⟨hσ.1, hs.comp_continuousOn hσ.2.1, fun ξ hξ => ?_⟩
    obtain ⟨h₁, h₂⟩ := hσ.2.2 ξ hξ
    refine ⟨?_, ?_⟩
    · show π' (s (σ ξ)) ∈ U.Ω
      rw [h_step_39416]
      exact h₁
    · show U.p (π' (s (σ ξ))) = ξ
      rw [h_step_39416]
      exact h₂
  exact hf O (s ∘ σ) h_step_16355

private lemma mem_of_complex_continuous_lem_3 (hs : Continuous s) (h_step_39416 : ∀ w, π' (s w) = π w) {c : ℕ} {f : Y → ℂ}
    (hf : f ∈ (U.pull π').aux_decl_379 ((c : ℝ) • (U.pull π').α)) :
    f ∘ s ∈ (U.pull π).aux_decl_379 ((c : ℝ) • (U.pull π).α) := by
  obtain ⟨h_step_52819, aux_sym_6647, C, hC⟩ := hf
  refine ⟨of_complex_continuous_lem hs h_step_39416 h_step_52819, fun w hw => aux_sym_6647 _ ?_, C, fun w hw => ?_⟩
  · show π' (s w) ∉ U.Ω
    rw [h_step_39416]
    exact hw
  · have hα : (U.pull π).α w = (U.pull π').α (s w) := by
      show Real.log (1 + AuxNs5459.aux_sym_1914 (U.p (π w))) = Real.log (1 + AuxNs5459.aux_sym_1914 (U.p (π' (s w))))
      rw [h_step_39416]
    have hb := hC (s w) (show π' (s w) ∈ U.Ω by rw [h_step_39416]; exact hw)
    show ‖f (s w)‖ ^ 2 ≤ C * Real.exp ((c : ℝ) * (U.pull π).α w)
    rw [hα]
    exact hb

private lemma of_complex_continuous_lem_3 (hs : Continuous s) (h_step_39416 : ∀ w, π' (s w) = π w) {f : Y → ℂ}
    {y : Y'} {μ : ℕ} (hf : (U.pull π').AuxNs4283 f (s y) μ) : (U.pull π).AuxNs4283 (f ∘ s) y μ := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, ?_⟩
  have ht : Tendsto s (𝓝[(U.pull π).Ω] y) (𝓝[(U.pull π').Ω] (s y)) :=
    hs.continuousWithinAt.tendsto_nhdsWithin fun w hw => show π' (s w) ∈ U.Ω by rw [h_step_39416]; exact hw
  have hp : ∀ w, (U.pull π).p w = (U.pull π').p (s w) := fun w => by
    show U.p (π w) = U.p (π' (s w))
    rw [h_step_39416]
  filter_upwards [ht.eventually hC] with w hw
  rw [Function.comp_apply, hp, hp]
  exact hw

end AuxNs1905

private lemma mvpoly_complex_iff_lem_10 {n : ℕ} {S : Set (Fin n → ℂ)} {Q : MvPolynomial (Fin n) ℂ} :
    Q ∈ MvPolynomial.vanishingIdeal ℂ S ↔ ∀ ξ ∈ S, MvPolynomial.eval ξ Q = 0 :=
  Iff.rfl

theorem aux_lem_10391 : auxDef_6258 := by
  intro hl aux_sym_6589 h_step_44751 hnorm hunc n c μ X _ A U z hU hno hsep hz
  by_contra hfin
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Set (Fin n → ℂ), ∀ j,
      S j = (U.pull (A.proj j)).p '' (U.pull (A.proj j)).aux_sym_363 c (Quotient.mk'' z) μ := ⟨_, fun _ => rfl⟩
  have hx : ∀ j, (Quotient.mk'' z : A.AuxNs345 j) ∈ (U.pull (A.proj j)).Ω := fun _ => hz
  have h_step_37212 : ∀ j, (U.pull (A.proj j)).mvpolyEvalDef_9 := fun j =>
    (hl.cover n X (A.AuxNs345 j) U (A.proj j) _ hU ((aux_sym_6589 X A j).2.1 n U)).1
  have aux_sym_3024 : ∀ j f, f ∈ (U.pull (A.proj j)).aux_decl_379 ((c : ℝ) • (U.pull (A.proj j)).α) →
      (U.pull (A.proj j)).AuxNs3221 f := by
    intro j f hf
    have h_step_31574 := (hl.aux_sym_11016 n _ _ (h_step_37212 j)).2.2.2.2.2.2.1
    have h_step_6903 : (U.pull (A.proj j)).AuxNs627 ((c : ℝ) • (U.pull (A.proj j)).α) :=
      Submodule.smul_mem _ _ (Submodule.subset_span h_step_31574)
    exact ((hl.fld_1041 n _ _ (h_step_37212 j)).2 _ h_step_6903).2.2.1 f (Or.inr hf)
  have h_step_40335 : ∀ j, ∀ ξ ∈ S j, MvPolynomial.eval ξ U.Δ ≠ 0 := by
    intro j ξ hξ
    rw [hS] at hξ
    obtain ⟨w, hw, rfl⟩ := hξ
    exact (h_step_37212 j).2.1 w hw.1
  have hmono : ∀ i j, i ≤ j → S j ⊆ S i := by
    intro i j hij
    rw [hS i, hS j]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hcomm, hcov, -⟩ := (aux_sym_6589 X A j).2.2.2.2.2 i hij
    have h_step_39416 : ∀ w, A.proj i (A.aux_sym_302 hij w) = A.proj j w := fun w => congrFun hcomm w
    refine ⟨A.aux_sym_302 hij w, ⟨?_, fun f hf h_step_17180 => hw.2 (f ∘ A.aux_sym_302 hij)
      (mem_of_complex_continuous_lem_3 hcov.continuous h_step_39416 hf)
      (of_complex_continuous_lem_3 (y := Quotient.mk'' z) hcov.continuous h_step_39416 h_step_17180)⟩, ?_⟩
    · show A.proj i (A.aux_sym_302 hij w) ∈ U.Ω
      rw [h_step_39416]
      exact hw.1
    · show U.p (A.proj i (A.aux_sym_302 hij w)) = U.p (A.proj j w)
      rw [h_step_39416]
  have hclosed : ∀ j ξ, MvPolynomial.eval ξ U.Δ ≠ 0 →
      (∀ Q ∈ MvPolynomial.vanishingIdeal ℂ (S j), MvPolynomial.eval ξ Q = 0) → ξ ∈ S j := by
    intro j ξ hΔ hQ
    obtain ⟨-, r, g, hg, hbase⟩ :=
      h_step_44751 n c μ (A.AuxNs345 j) (U.pull (A.proj j)) (h_step_37212 j) (hsep j) _ (hx j)
    obtain ⟨I, hI, -⟩ := hnorm n r (A.AuxNs345 j) (U.pull (A.proj j)) g (h_step_37212 j) fun i => aux_sym_3024 j _ (hg i).1
    have h_step_16336 : S j = {ξ | MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0} := by
      rw [hS j, hbase]
      exact hI
    rw [h_step_16336]
    refine ⟨hΔ, fun Q h_step_38780 => hQ Q (mvpoly_complex_iff_lem_10.2 fun aux_sym_444 h_step_26704 => ?_)⟩
    rw [h_step_16336] at h_step_26704
    exact h_step_26704.2 Q h_step_38780
  obtain ⟨j₀, aux_sym_1391⟩ := (monotone_stabilizes_iff_noetherian (R := MvPolynomial (Fin n) ℂ)).mpr inferInstance
    ⟨fun j => MvPolynomial.vanishingIdeal ℂ (S j), fun i j hij => MvPolynomial.vanishingIdeal_anti_mono (hmono i j hij)⟩
  have hstab : ∀ j, j₀ ≤ j →
      MvPolynomial.vanishingIdeal ℂ (S j₀) = MvPolynomial.vanishingIdeal ℂ (S j) := aux_sym_1391
  have hinf : (S j₀).Infinite := by
    intro h_step_7639
    refine hfin ⟨j₀, (h_step_7639.biUnion fun ξ _ => (h_step_37212 j₀).2.2.2 ξ).subset fun w hw => ?_⟩
    refine mem_biUnion (x := (U.pull (A.proj j₀)).p w) ?_ ⟨hw.1, rfl⟩
    rw [hS]
    exact ⟨w, hw, rfl⟩
  have h_step_50490 : {ξ : Fin n → ℂ | MvPolynomial.eval ξ U.Δ ≠ 0 ∧
      ∀ Q ∈ MvPolynomial.vanishingIdeal ℂ (S j₀), MvPolynomial.eval ξ Q = 0}.Infinite :=
    hinf.mono fun ξ hξ => ⟨h_step_40335 j₀ ξ hξ, fun Q hQ => mvpoly_complex_iff_lem_10.1 hQ ξ hξ⟩
  obtain ⟨j, h_step_7688, h_step_34372⟩ := ((hunc n ((μ + n - 1).choose n) X A U
    (MvPolynomial.vanishingIdeal ℂ (S j₀)) hU hno h_step_50490).and (eventually_ge_atTop j₀)).exists
  obtain ⟨h_step_40890, r, g, hg, hbase⟩ :=
    h_step_44751 n c μ (A.AuxNs345 j) (U.pull (A.proj j)) (h_step_37212 j) (hsep j) _ (hx j)
  obtain ⟨ξ, hΔ, hQ, hnone⟩ := h_step_7688 r g (fun i => aux_sym_3024 j _ (hg i).1) fun ξ => by
    have h_step_10179 : {w ∈ (U.pull (A.proj j)).aux_sym_124 ξ | ∀ i, g i w = 0} =
        (U.pull (A.proj j)).aux_sym_363 c (Quotient.mk'' z) μ ∩ (U.pull (A.proj j)).aux_sym_124 ξ := by
      rw [hbase]
      ext w
      exact ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨⟨h₁, h₃⟩, h₁, h₂⟩, fun ⟨⟨h₁, h₃⟩, _, h₂⟩ => ⟨⟨h₁, h₂⟩, h₃⟩⟩
    rw [h_step_10179]
    exact h_step_40890 ξ
  have hξ : ξ ∈ S j := hclosed j ξ hΔ (by rw [← hstab j h_step_34372]; exact hQ)
  rw [hS, hbase] at hξ
  obtain ⟨w, hw, rfl⟩ := hξ
  obtain ⟨i, hi⟩ := hnone w ⟨hw.1, rfl⟩
  exact hi (hw.2 i)

end aux_sym_5167.aux_sym_7962.Core
