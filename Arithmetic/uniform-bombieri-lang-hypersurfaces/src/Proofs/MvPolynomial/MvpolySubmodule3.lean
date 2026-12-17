import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyPolyMatrix83
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq5
import Proofs.IntermediateField.IntermediateFieldTraceRingHomMem
import Proofs.IntermediateField.IntermediateFieldIff
import Proofs.Derivation.DerivationMvpolySubmoduleDefs

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs2938

open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037
open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

namespace AuxNs2999

theorem aux_sym_10705 {g g' : ℕ} (hg : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K}
    {x : K} (h : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem aux_sym_6756 {d : ℕ} (X : AuxNs6477 d) {g g' : ℕ} (hg : g ≤ g') {N : ℕ} {e : Fin N → X.K}
    (h : X.AuxStruct302 g e) : X.AuxStruct302 g' e :=
  ⟨h.1.trans hg, fun i => aux_sym_10705 hg (h.2 i)⟩

theorem aux_ne_zero_lem_11 {K : Type} [Field K] [CharZero K] {N : ℕ} {e : Fin N → K} {f : K}
    (hf : f ∈ aux_decl_369 e) (h0 : f ≠ 0) : ∃ l, e l ≠ 0 := by
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  apply h0
  have : aux_decl_369 e = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨l, rfl⟩
    exact aux_sym_8036 l
  rw [this] at hf
  exact (Submodule.mem_bot ℚ).mp hf

theorem rec {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hS : AuxNs57 G) (s d L m j : ℕ) (X : AuxNs6477 d)
    (hy : X.AuxStruct302 s X.y) (hL : 0 < L) (hs : L + m + j ≤ s) :
    ∀ (N k : ℕ) (e : Fin N → X.K), k + N ≤ s → X.AuxStruct302 (G^[k] s) e →
      ∀ f ∈ aux_decl_369 e, f ≠ 0 →
      (∀ a, X.AuxNs2025 m (X.y a ^ j * f)) →
        ∃ b ∈ aux_decl_369 e, b ≠ 0 ∧ aux_sym_9536 (G^[s] s) X.τ b ∧ X.AuxNs1717 L m j b := by
  intro N
  induction N with
  | zero =>
    intro k e _ _ f hf h0 _
    obtain ⟨l, _⟩ := aux_ne_zero_lem_11 hf h0
    exact l.elim0
  | succ N ih =>
    intro k e hk he f hf h0 aux_sym_4336
    by_cases hA : ∃ l, ¬ X.AuxNs1717 L m j (e l)
    · have hst : s ≤ G^[k] s := hG.aux_sym_582 k s
      obtain ⟨e', aux_sym_7719, hsub, h_step_26873⟩ :=
        hS (G^[k] s) d L m j N X e (aux_sym_6756 X hst hy) he hL (hs.trans hst) hA
      have he'' : X.AuxStruct302 (G^[k + 1] s) e' := by
        rwa [Function.iterate_succ_apply']
      obtain ⟨b, hb, aux_sym_989, hbs, hba⟩ :=
        ih (k + 1) e' (by omega) he'' f (h_step_26873 f hf aux_sym_4336) h0 aux_sym_4336
      refine ⟨b, ?_, aux_sym_989, hbs, hba⟩
      have hle : aux_decl_369 e' ≤ aux_decl_369 e :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr hsub)
      exact hle hb
    · push Not at hA
      obtain ⟨l, hl⟩ := aux_ne_zero_lem_11 hf h0
      exact ⟨e l, Submodule.subset_span ⟨l, rfl⟩, hl,
        aux_sym_10705 (hG.aux_sym_3857 (by omega) le_rfl) (he.2 l), hA l⟩

end AuxNs2999

theorem AuxNs2999 : auxDef_11999 := by
  intro G G' aux_sym_5952 hS s d L m j N X e hy he hL hs f hf h0 aux_sym_4336
  obtain ⟨b, hb, aux_sym_989, hbs, hba⟩ :=
    AuxNs2999.rec aux_sym_5952.1 hS s d L m j X hy hL hs N 0 e (by simpa using he.1)
      (by simpa using he) f hf h0 aux_sym_4336
  refine ⟨b, hb, aux_sym_989, AuxNs2999.aux_sym_10705 ?_ hbs, hba⟩
  have h1 : s ≤ G^[99] s := aux_sym_5952.1.aux_sym_582 99 s
  exact (aux_sym_5952.1.aux_sym_3857 h1 le_rfl).trans (aux_sym_5952.2 s)

end aux_sym_5167.aux_sym_7962.AuxNs2938
