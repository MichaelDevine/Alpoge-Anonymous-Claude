import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyPolyMatrix83
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq5
import Proofs.IntermediateField.IntermediateFieldTraceRingHomMem
import Proofs.IntermediateField.IntermediateFieldIff
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs11

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone

open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938
open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938

namespace AuxNs6344

theorem aux_sym_10705 {g g' : ℕ} (hg : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K}
    {x : K} (h : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem aux_sym_6756 {n : ℕ} (X : aux_sym_6047 n) {g g' : ℕ} (hg : g ≤ g') {N : ℕ} {e : Fin N → X.K}
    (h : X.AuxStruct302 g e) : X.AuxStruct302 g' e :=
  ⟨h.1.trans hg, fun i => aux_sym_10705 hg (h.2 i)⟩

theorem aux_sym_5411 {n : ℕ} {K : Type} [Field K] [CharZero K] {z : Fin n → K} {g g' : ℕ}
    (hg : g ≤ g') (h : AuxNs4866 g z) : AuxNs4866 g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := h
  exact ⟨hi, hn.trans hg, s, hs.trans hg, w, fun l => aux_sym_10705 hg (hw l), hgen⟩

theorem aux_sym_7553 {n : ℕ} (P : AuxNs425 n) {g g' : ℕ} (hg : g ≤ g') (h : P.AuxNs32 g) :
    P.AuxNs32 g' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨aux_sym_5411 hg h1, aux_sym_6756 P.B hg h2, h3.trans hg, fun C hC => ?_⟩
  obtain ⟨c1, c2, aux_sym_10146⟩ := h4 C hC
  exact ⟨aux_sym_5411 hg c1, aux_sym_6756 C.Y hg c2, aux_sym_10705 hg aux_sym_10146⟩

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

theorem rec {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hS : AuxNs1782 G) (s n L : ℕ) (P : AuxNs425 n)
    (hP : P.AuxNs32 s) (hs : L ≤ s) :
    ∀ (N k : ℕ) (e : Fin N → P.B.K), k + N ≤ s → P.B.AuxStruct302 (G^[k] s) e →
      ∀ f ∈ aux_decl_369 e, f ≠ 0 → (∀ i, P.AuxNs6072 1 (P.y i * f)) →
        ∃ b ∈ aux_decl_369 e, b ≠ 0 ∧ aux_sym_9536 (G^[s] s) P.B.τ b ∧ P.AuxNs1717 L b := by
  intro N
  induction N with
  | zero =>
    intro k e _ _ f hf h0 _
    obtain ⟨l, _⟩ := aux_ne_zero_lem_11 hf h0
    exact l.elim0
  | succ N ih =>
    intro k e hk he f hf h0 h_step_2799
    by_cases hA : ∃ l, ¬ P.AuxNs1717 L (e l)
    · have hst : s ≤ G^[k] s := hG.aux_sym_582 k s
      obtain ⟨e', aux_sym_7719, hsub, h_step_26873⟩ :=
        hS (G^[k] s) n L N P e (aux_sym_7553 P hst hP) he (hs.trans hst) hA
      have he'' : P.B.AuxStruct302 (G^[k + 1] s) e' := by
        rwa [Function.iterate_succ_apply']
      obtain ⟨b, hb, aux_sym_989, hbs, hba⟩ :=
        ih (k + 1) e' (by omega) he'' f (h_step_26873 f hf h_step_2799) h0 h_step_2799
      refine ⟨b, ?_, aux_sym_989, hbs, hba⟩
      have hle : aux_decl_369 e' ≤ aux_decl_369 e :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr hsub)
      exact hle hb
    · push Not at hA
      obtain ⟨l, hl⟩ := aux_ne_zero_lem_11 hf h0
      exact ⟨e l, Submodule.subset_span ⟨l, rfl⟩, hl,
        aux_sym_10705 (hG.aux_sym_3857 (by omega) le_rfl) (he.2 l), hA l⟩

end AuxNs6344

theorem AuxNs6344 : auxDef_13172 := by
  intro G G' aux_sym_5952 hS s n L N P e hP he hL f hf h0 h_step_2799
  obtain ⟨b, hb, aux_sym_989, hbs, hba⟩ :=
    AuxNs6344.rec aux_sym_5952.1 hS s n L P hP hL N 0 e (by simpa using he.1)
      (by simpa using he) f hf h0 h_step_2799
  refine ⟨b, hb, aux_sym_989, AuxNs6344.aux_sym_10705 ?_ hbs, hba⟩
  have h1 : s ≤ G^[99] s := aux_sym_5952.1.aux_sym_582 99 s
  exact (aux_sym_5952.1.aux_sym_3857 h1 le_rfl).trans (aux_sym_5952.2 s)

end aux_sym_5167.aux_sym_7962.Cone
