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

namespace AuxNs5644

theorem aux_sym_10705 {g g' : ℕ} {σ K : Type} [CommRing K] {y : σ → K} {x : K}
    (h : aux_sym_9536 g y x) (hg : g ≤ g') : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem aux_lem_12558 {K : Type} [Field K] [CharZero K] {n s s' : ℕ} {τ : Fin n → K}
    {O : ValuationSubring K} (h : AuxNs193 s τ O) (hs : s ≤ s') : AuxNs193 s' τ O := by
  obtain ⟨z, hz, hs', hP⟩ := h
  exact ⟨z, hz, fun i => aux_sym_10705 (hs' i) hs, hP⟩

theorem aux_sym_6756 {n r s s' : ℕ} {X : aux_sym_6047 n} {e : Fin r → X.K} (h : X.AuxStruct302 s e) (hs : s ≤ s') :
    X.AuxStruct302 s' e :=
  ⟨h.1.trans hs, fun i => aux_sym_10705 (h.2 i) hs⟩

theorem aux_sym_5411 {K : Type} [Field K] [CharZero K] {n g g' : ℕ} {z : Fin n → K}
    (h : AuxNs4866 g z) (hg : g ≤ g') : AuxNs4866 g' z := by
  obtain ⟨hi, hn, s', hs', w, hw, hgen⟩ := h
  exact ⟨hi, hn.trans hg, s', hs'.trans hg, w, fun l => aux_sym_10705 (hw l) hg, hgen⟩

theorem aux_mem_lem_1126 {K : Type} [Field K] [CharZero K] {N : ℕ} (e : Fin N → K) (a : ℤ)
    (i : Fin N) : (a : K) * e i ∈ aux_decl_369 e := by
  have : (a : K) * e i = (a : ℚ) • e i := by rw [Rat.smul_def, Rat.cast_intCast]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

abbrev auxDef_4941 {n : ℕ} (X : aux_sym_6047 n) : AuxNs1828 :=
  { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }

theorem sum_eq_lem_349 {n N : ℕ} {B : aux_sym_6047 n} (C : AuxStruct121 B) (y : B.K) (e : Fin N → B.K)
    (q : Fin N → ℚ) (c : C.Y.K) :
    C.a * C.ι (y * ∑ j, q j • e j) * c = ∑ j, q j • (C.a * C.ι (y * e j) * c) := by
  simp only [Rat.smul_def, Finset.mul_sum, map_sum, map_mul, map_ratCast, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem aux_mem_lem_1400 {n N : ℕ} {B : aux_sym_6047 n} (C : AuxStruct121 B) (y : B.K) (e : Fin N → B.K)
    (f : B.K) (hf : f ∈ aux_decl_369 e) : C.a * C.ι (y * f) ∈ aux_decl_369 (fun j => C.a * C.ι (y * e j)) := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hf ⊢
  obtain ⟨q, rfl⟩ := hf
  exact ⟨q, by simpa using (sum_eq_lem_349 C y e q 1).symm⟩

theorem aux_decl_373 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hML : intermediateFieldRingHomComapDef_2) (hS : AuxNs32.AuxNs263 G) {s n N : ℕ}
    {P : AuxNs425 n} {e : Fin N → P.B.K} (hP : P.AuxNs32 s) (he : P.B.AuxStruct302 s e) :
    ∀ C ∈ P.log, ∀ i j, aux_sym_9536 (G^[2] s) C.Y.τ (C.a * C.ι (P.y i * e j)) := by
  intro C hC i j
  have hs : s ≤ G s := (hG.aux_sym_117 s).le
  have h1 : aux_sym_9536 (G s) P.B.τ (P.y i * e j) :=
    (hS.1 (auxDef_4941 P.B) s _ _ (hP.2.1.2 i) (he.2 j)).2.1
  have h2 : aux_sym_9536 (G s) C.Y.τ (C.ι (P.y i * e j)) :=
    (((hML n C.Y).1 P.B C.ι C.map).2.2.1 (G s) _).2 h1
  exact (hS.1 (auxDef_4941 C.Y) (G s) _ _ (aux_sym_10705 (hP.2.2.2 C hC).2.2 hs) h2).2.1

theorem aux_sym_6958 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hML : intermediateFieldRingHomComapDef_2) (hS : AuxNs32.AuxNs263 G)
    (h_step_8232 : auxDef_7876 G) (hRS : auxDef_1595 G) {s n L N : ℕ} {P : AuxNs425 n}
    {e : Fin N → P.B.K} (hP : P.AuxNs32 s) (he : P.B.AuxStruct302 s e) (hL : L ≤ s) {l : Fin N}
    (hl : ¬ P.AuxNs1717 L (e l)) :
    ∃ C ∈ P.log, ∃ (i : Fin P.N) (O : ValuationSubring C.Y.K) (l' : C.Y.K),
      AuxNs193 (G^[3] s) C.Y.τ O ∧ aux_sym_9536 (G^[3] s) C.Y.τ l' ∧
      C.a * C.ι (P.y i * e l) * l' ∉ O ∧
      ∀ f ∈ aux_decl_369 e, (∀ k, P.AuxNs6072 1 (P.y k * f)) → C.a * C.ι (P.y i * f) * l' ∈ O := by
  have hs0 : s ≤ G^[0] s := le_rfl
  have h2 : s ≤ G^[2] s := hG.up hs0 (by norm_num)
  have h3 : G (G^[2] s) ≤ G^[3] s := hG.aux_le_lem_6 le_rfl
  have hw := aux_decl_373 hG hML hS hP he
  obtain ⟨i, hi⟩ := not_forall.mp hl
  by_cases aux_sym_5417 : ∀ C ∈ P.log, C.Y.AuxNs4408 C.t P.m (C.a * C.ι (P.y i * e l))
  · have h_step_21078 : ∃ C ∈ P.reg, ∃ O, AuxNs711 O C.t ∧
        ¬ C.Y.auxDef_9850 O L P.m (C.a * C.ι (P.y i * e l)) := by
      by_contra h
      push Not at h
      exact hi ⟨aux_sym_5417, h⟩
    obtain ⟨C, hC, O, hO, hnot⟩ := h_step_21078
    have hCs := hP.2.2.2 C (P.sub hC)
    rcases hRS (G^[2] s) n L P.m C.r C.Y C.t _ O (aux_sym_5411 hCs.1 h2) (aux_sym_6756 hCs.2.1 h2)
      (hL.trans h2) (hP.2.2.1.trans h2) (hw C (P.sub hC) i l) hO with h | h
    · exact absurd h hnot
    obtain ⟨O', l', aux_sym_4595, hl', hout, aux_sym_7472⟩ := h
    refine ⟨C, P.sub hC, i, O', l', aux_lem_12558 aux_sym_4595 h3, aux_sym_10705 hl' h3, hout, ?_⟩
    intro f _ h_step_2799
    exact aux_sym_7472 _ (by simpa using (h_step_2799 i).2 C hC)
  · push Not at aux_sym_5417
    obtain ⟨C, hC, hnot⟩ := aux_sym_5417
    have hCs := hP.2.2.2 C hC
    obtain ⟨O', l', aux_sym_4595, hl', hout, aux_sym_7472⟩ := h_step_8232 (G^[2] s) n P.m N C.r C.Y
      (fun j => C.a * C.ι (P.y i * e j)) C.t _ (aux_sym_5411 hCs.1 h2)
      ⟨he.1.trans h2, fun j => hw C hC i j⟩ (aux_sym_6756 hCs.2.1 h2) (hP.2.2.1.trans h2) hnot
    refine ⟨C, hC, i, O', l', aux_lem_12558 aux_sym_4595 h3, aux_sym_10705 hl' h3, hout, ?_⟩
    intro f hf h_step_2799
    exact aux_sym_7472 _ ⟨aux_mem_lem_1400 C _ e f hf, by simpa using (h_step_2799 i).1 C hC⟩

end AuxNs5644

open AuxNs5644 in
theorem AuxNs5644 : AuxNs808 := by
  intro hML G G' h_step_51950 hS h_step_27164 h_step_8232 hRS s n L N P e hP he hL hex
  obtain ⟨l, hl⟩ := hex
  have hG := h_step_51950.1
  have h_step_32240 := hS.1
  have up : ∀ {x i k : ℕ}, x ≤ G^[i] s → i ≤ k → x ≤ G^[k] s := fun hx hik => hG.up hx hik
  have hs0 : s ≤ G^[0] s := le_rfl
  obtain ⟨C, hC, i, O, l', hO, hl', hout, aux_sym_7472⟩ := aux_sym_6958 hG hML hS h_step_8232 hRS hP he hL hl
  have hCs := hP.2.2.2 C hC
  have hw := aux_decl_373 hG hML hS hP he C hC i
  have hφ : ∀ j, aux_sym_9536 (G^[4] s) C.Y.τ (C.a * C.ι (P.y i * e j) * l') := fun j =>
    (h_step_32240 (auxDef_4941 C.Y) (G^[3] s) _ _ (aux_sym_10705 (hw j) (up le_rfl (by norm_num))) hl').2.1
  obtain ⟨A, h_step_37854, h_step_51502, h_step_17652⟩ := ((h_step_27164 (G^[4] s) n C.Y
    (aux_sym_5411 hCs.1 (up hs0 (by norm_num)))).2.2 (N + 1)
    (fun j => C.a * C.ι (P.y i * e j) * l') O
    ⟨he.1.trans (up hs0 (by norm_num)), hφ⟩).2
    (aux_lem_12558 hO (up le_rfl (by norm_num))) ⟨l, hout⟩
  obtain ⟨i0, aux_sym_8999⟩ := Function.ne_iff.mp h_step_37854
  have h_step_3861 : A i0 ≠ 0 := aux_sym_8999
  have hAK : ∀ j, aux_sym_9536 (G^[7] s) P.B.τ ((A j : ℤ) : P.B.K) := fun j =>
    (h_step_32240 (auxDef_4941 P.B) (G^[6] s) (e l) (e l) (aux_sym_10705 (he.2 l) (up hs0 (by norm_num)))
      (aux_sym_10705 (he.2 l) (up hs0 (by norm_num)))).2.2.2.2.2 (A j)
      ((h_step_51502 j).trans (Nat.pow_le_pow_right (by norm_num)
        (hG.aux_le_lem_6 (up le_rfl (by norm_num) : G^[4] s ≤ G^[5] s))))
  refine ⟨fun k => (A i0 : P.B.K) * e (i0.succAbove k) - (A (i0.succAbove k) : P.B.K) * e i0,
    ⟨(Nat.le_succ N).trans (he.1.trans (h_step_51950.le hs0 (by norm_num))), fun k => ?_⟩,
    fun k => sub_mem (aux_mem_lem_1126 e _ _) (aux_mem_lem_1126 e _ _), ?_⟩
  · have hp : ∀ (j j' : Fin (N + 1)), aux_sym_9536 (G^[8] s) P.B.τ ((A j : P.B.K) * e j') :=
      fun j j' => (h_step_32240 (auxDef_4941 P.B) (G^[7] s) _ _ (hAK j)
        (aux_sym_10705 (he.2 j') (up hs0 (by norm_num)))).2.1
    have hn : aux_sym_9536 (G^[9] s) P.B.τ (-((A (i0.succAbove k) : P.B.K) * e i0)) :=
      (h_step_32240 (auxDef_4941 P.B) (G^[8] s) _ _ (hp (i0.succAbove k) i0) (hp (i0.succAbove k) i0)).2.2.1
    have hsum := (h_step_32240 (auxDef_4941 P.B) (G^[9] s) _ _
      (aux_sym_10705 (hp i0 (i0.succAbove k)) (up le_rfl (by norm_num))) hn).1
    rw [← sub_eq_add_neg] at hsum
    exact aux_sym_10705 hsum (h_step_51950.le (hG.aux_le_lem_6 (i := 9) le_rfl) (by norm_num))
  · intro f hf h_step_39156
    have h_step_24803 := aux_sym_7472 f hf h_step_39156
    rw [Submodule.mem_span_range_iff_exists_fun] at hf ⊢
    obtain ⟨q, rfl⟩ := hf
    have hmem : ∑ j, q j • (C.a * C.ι (P.y i * e j) * l') ∈ O := by
      rw [← sum_eq_lem_349]; exact h_step_24803
    have hq := h_step_17652 q hmem
    have hK : ∑ j, (q j : P.B.K) * (A j : P.B.K) = 0 := by
      have := congrArg (Rat.cast : ℚ → P.B.K) hq
      push_cast at this
      exact this
    have hA : (A i0 : P.B.K) ≠ 0 := Int.cast_ne_zero.mpr h_step_3861
    rw [Fin.sum_univ_succAbove _ i0] at hK
    refine ⟨fun k => q (i0.succAbove k) / A i0, ?_⟩
    rw [Fin.sum_univ_succAbove _ i0]
    simp only [Rat.smul_def]
    push_cast
    have hrel : ∑ k, (q (i0.succAbove k) : P.B.K) * (A (i0.succAbove k) : P.B.K) =
        -((q i0 : P.B.K) * (A i0 : P.B.K)) := by linear_combination hK
    calc ∑ k, (q (i0.succAbove k) : P.B.K) / (A i0 : P.B.K) *
          ((A i0 : P.B.K) * e (i0.succAbove k) - (A (i0.succAbove k) : P.B.K) * e i0)
        = ∑ k, (q (i0.succAbove k) : P.B.K) * e (i0.succAbove k) -
          (∑ k, (q (i0.succAbove k) : P.B.K) * (A (i0.succAbove k) : P.B.K)) /
            (A i0 : P.B.K) * e i0 := by
          rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          field_simp
      _ = (q i0 : P.B.K) * e i0 + ∑ k, (q (i0.succAbove k) : P.B.K) * e (i0.succAbove k) := by
          rw [hrel]
          field_simp
          ring

end aux_sym_5167.aux_sym_7962.Cone
