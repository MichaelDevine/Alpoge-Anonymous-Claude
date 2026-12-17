import Proofs.MvPolynomial.MvpolyDetCard

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 AuxNs3991

namespace AuxNs3127

variable {σ : Type}

private lemma mono (hL : AuxNs3435) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  (hL σ σ g g' P P).1 h hP

private lemma mvpoly_lem_82 (hL : AuxNs3435) (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

private lemma mvpoly_lem_227 (hL : AuxNs3435) (g : ℕ) : aux_sym_388 g (0 : MvPolynomial σ ℤ) :=
  (hL σ σ g 0 0 0).2.1

private lemma mvpoly_lem_257 (hL : AuxNs3435) (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  have h := (hL σ σ g 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private lemma mvpoly_lem_116 (hL : AuxNs3435) (i : σ) (k : ℕ) :
    aux_sym_388 k ((X i : MvPolynomial σ ℤ) ^ k) := by
  simpa using (hL σ σ 1 0 (X i) 0).2.2.2.2.2.2.2.1 (mvpoly_lem_82 hL i) k

private lemma mvpoly_lem_179 (hL : AuxNs3435) (i i' : σ) (k : ℕ) :
    aux_sym_388 (1 + k) ((X i : MvPolynomial σ ℤ) * X i' ^ k) :=
  (hL σ σ 1 k (X i) (X i' ^ k)).2.2.2.2.2.2.1 (mvpoly_lem_82 hL i) (mvpoly_lem_116 hL i' k)

end AuxNs3127

open AuxNs3127 in
theorem aux_lem_18063 : AuxNs3127 := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 h
  obtain ⟨hN, -, hg⟩ := h
  have hW : ∀ f l, ((P.shape f).e l).natAbs ≤ g := fun f l =>
    ((hN.2.2.2.1 f).1 l).trans (by omega)
  have h4 : g + 2 ≤ (g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hX : ∀ i, aux_sym_388 ((g + 2) ^ 4) (X i : Poly 𝓛.γ s r φ) := fun i =>
    mono hL (by omega) (mvpoly_lem_82 hL i)
  have h0 : aux_sym_388 ((g + 2) ^ 4) (0 : Poly 𝓛.γ s r φ) := mvpoly_lem_227 hL _
  refine ⟨fun l => hX _, fun l k => hX _, fun a => hX _, fun a => ?_, fun j f q => ?_,
    fun j f i => ?_, fun f l => ?_, fun f l => ?_, fun f => ?_⟩
  · unfold size
    split_ifs
    · exact hX _
    · exact mvpoly_lem_257 hL _
  · unfold aux_sym_10066
    split_ifs
    · exact hX _
    · exact h0
  · unfold aux_sym_931
    split_ifs
    · exact hX _
    · exact h0
  · unfold auxDef_7043 aux_sym_271 aux_sym_4795
    have := hW f l
    exact mono hL (by omega) (mvpoly_lem_179 hL _ _ _)
  · unfold auxDef_10921 aux_sym_4795
    have := hW f l
    exact mono hL (by split_ifs <;> omega) (mvpoly_lem_116 hL _ _)
  · unfold auxDef_3256 aux_sym_271
    exact mono hL (by split_ifs <;> omega) (mvpoly_lem_116 hL _ _)

end aux_sym_5167.AuxNs1036
