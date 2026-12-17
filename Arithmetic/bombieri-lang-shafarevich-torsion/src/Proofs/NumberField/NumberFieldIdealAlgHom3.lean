import Proofs.NumberField.NumberFieldMatrixFinrank28
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyMem2
set_option autoImplicit false

namespace aux_sym_3085.P.aux_sym_2512
open NumberField aux_sym_5167.aux_sym_6953 aux_sym_5167.aux_sym_6953.AuxNs4886

theorem aux_sym_377 {L K L' : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field L'] [NumberField L'] {g : ℕ} {m : AuxNs1953 L K g} {𝔞 : Set L'} {H H' : ℝ}
    (h : H ≤ H') : auxDef_3860 m 𝔞 H → auxDef_3860 m 𝔞 H' := fun ⟨I, a, b, c⟩ => ⟨I, a, b, c.trans h⟩

theorem aux_sym_10406 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} {m : AuxNs1953 L K g} {H H' : ℝ}
    (h : H ≤ H') : auxDef_326 m H → auxDef_326 m H' := fun ⟨L₁, i, j, a, k⟩ => ⟨L₁, i, j, a, fun L' K' _ _ _ _ _ b hb => aux_sym_377 h (k L' K' b hb)⟩

theorem aux_lem_29964 (lb : numberFieldFinrankAlgHomDef_27) (aux_sym_9323 : AuxNs4104.intermediateFieldNumberFieldDef_5) (aux_sym_10091 : AuxNs1451) : finsetDef_203 := by
  intro K _ A H H'
  have main : ∀ {H H' : ℝ} (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))), 1 ≤ H → (∀ w ∉ S, A.algHomDef_122 w) →
      ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ H → H' ≤ H →
      (∀ ω : AuxNs1953 K A.auxDef_212 A.dim, ω.AuxNs315 → auxDef_326 ω H') → AuxNs1162 A H := fun S h1 h2 h3 h4 h5 =>
    ⟨h1, ⟨S, h2, h3⟩, fun ω hω => ⟨aux_sym_10406 h4 (h5 ω hω), lb _ _ _ ω _ (fun x hx => by
      obtain ⟨L, _, _, _, y, hy⟩ := number_field_aeval_eq_zero_lem hx
      obtain ⟨A', ψ, c⟩ := aux_sym_10091 K L (algebraMap K L) A
      exact aux_decl_184 ψ hx hy c.1 c.2.1) hω (aux_sym_10406 h4 (h5 ω hω)), fun 𝒩 h => (aux_sym_9323 K A ω 𝒩 hω h _).2 (aux_sym_10406 h4 (h5 ω hω))⟩⟩
  exact ⟨fun h ⟨h1, ⟨S, h2, h3⟩, h5⟩ => main S (h1.trans h) h2 (h3.trans h) h fun ω hω => (h5 ω hω).1, main⟩

end aux_sym_3085.P.aux_sym_2512
