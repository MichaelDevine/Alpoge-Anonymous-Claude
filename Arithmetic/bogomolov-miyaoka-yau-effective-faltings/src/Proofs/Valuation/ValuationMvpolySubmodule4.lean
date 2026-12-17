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

namespace AuxNs5861

def auxDef_4941 {n : ℕ} (X : aux_sym_6047 n) : AuxNs1828 where
  K := X.K
  τ := Fin n
  y := X.τ
  indep := X.basis.1

theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (aux_lem_31905 _ Unit g g' H H).1 h hb, he⟩

theorem aux_sym_6756 {n r : ℕ} (X : aux_sym_6047 n) {e : Fin r → X.K} {s s' : ℕ} (h : s ≤ s') (he : X.AuxStruct302 s e) :
    X.AuxStruct302 s' e :=
  ⟨he.1.trans h, fun i => aux_sym_10705 h (he.2 i)⟩

theorem aux_sym_5411 {n : ℕ} {K : Type} [Field K] [CharZero K] {τ : Fin n → K} {s s' : ℕ} (h : s ≤ s')
    (hs : AuxNs4866 s τ) : AuxNs4866 s' τ := by
  obtain ⟨hi, hn, r, hr, w, hw, hg⟩ := hs
  exact ⟨hi, hn.trans h, r, hr.trans h, w, fun l => aux_sym_10705 h (hw l), hg⟩

theorem aux_sym_7553 {n : ℕ} (P : AuxNs425 n) {s s' : ℕ} (h : s ≤ s') (hP : P.AuxNs32 s) : P.AuxNs32 s' := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨aux_sym_5411 h h1, aux_sym_6756 _ h h2, h3.trans h, fun C hC => ?_⟩
  obtain ⟨c1, c2, aux_sym_10146⟩ := h4 C hC
  exact ⟨aux_sym_5411 h c1, aux_sym_6756 _ h c2, aux_sym_10705 h aux_sym_10146⟩

theorem aeval_lem {n : ℕ} {X Y : aux_sym_6047 n} (ι : X.K →+* Y.K) (hι : ι ∘ X.τ = Y.τ)
    (H : MvPolynomial (Fin n) ℤ) : ι (aeval X.τ H) = aeval Y.τ H := by
  rw [← hι]
  induction H using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, hp, Function.comp_apply]

theorem aeval_ne_zero_lem_27 {n : ℕ} {K : Type} [Field K] [CharZero K] {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) : aeval τ H ≠ 0 := by
  intro h0
  have hm : MvPolynomial.map (algebraMap ℤ ℚ) H ≠ 0 := by
    intro h
    apply hH
    have hinj : Function.Injective (MvPolynomial.map (σ := Fin n) (algebraMap ℤ ℚ)) :=
      MvPolynomial.map_injective _ (RingHom.injective_int _)
    exact hinj (by rw [h, map_zero])
  apply hm
  apply hτ
  rw [map_zero, MvPolynomial.aeval_map_algebraMap]
  exact h0

theorem submodule_mem_lem_39 {n N : ℕ} (X : aux_sym_6047 n) (O : ValuationSubring X.K)
    (hO : ∀ q : ℚ, (q : X.K) ∈ O) (k : ℕ) (z : Fin N → X.K) (hz : ∀ j, X.AuxNs1001 O k (z j)) :
    ∀ x ∈ Submodule.span ℚ (Set.range z), X.AuxNs1001 O k x := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact hz j
  | zero =>
    intro B _ _
    simp
  | add x y _ _ hx hy =>
    intro B hB hl
    exact (Valuation.map_add _ _ _).trans (max_le (hx B hB hl) (hy B hB hl))
  | smul q x _ hx =>
    intro B hB hl
    rw [Rat.smul_def, map_mul]
    have hq : O.valuation (q : X.K) ≤ 1 := (O.valuation_le_one_iff _).mpr (hO q)
    calc O.valuation (q : X.K) * O.valuation x ≤ 1 * B ^ k :=
          mul_le_mul' hq (hx B hB hl)
      _ = B ^ k := one_mul _

end AuxNs5861

theorem AuxNs5861 : auxDef_13573 := by
  intro h_step_23605 hPow G G' hGG' h_step_4500 aux_sym_8661 aux_sym_10652 aux_sym_6767 s n P f hPs hf h_step_2799
  have hG : aux_sym_8606 G := hGG'.1
  obtain ⟨h_step_32240, h_step_50180, -⟩ := h_step_4500
  have hf1 : P.AuxNs6072 1 f := by
    obtain ⟨i, hi⟩ := P.one
    simpa [hi] using h_step_2799 i
  obtain ⟨N, e, h_step_46593, h_step_26873⟩ := aux_sym_10652 s n P hPs
  have h_step_5007 : f ∈ aux_decl_369 e := h_step_26873 f hf1
  have hns : n ≤ s := hPs.1.2.1
  have hms : P.m ≤ s := hPs.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = G (G s) := ⟨_, rfl⟩
  have h_step_1496 : s ≤ s1 := by
    have := hG.aux_sym_582 2 s
    simpa [hs1] using this
  have h_step_17333 : G s ≤ s1 := by rw [hs1]; exact (hG.aux_sym_117 (G s)).le
  obtain ⟨H, h_step_8519, h_step_53716, -, hHp⟩ := aux_sym_8661 s1 n (hns.trans h_step_1496)
  have h_step_22909 : ∀ C ∈ P.log, aux_sym_9536 s1 C.Y.τ 1 ∧ ∀ j, aux_sym_9536 s1 C.Y.τ (C.a * C.ι (e j)) := by
    intro C hC
    have ha : aux_sym_9536 s C.Y.τ C.a := (hPs.2.2.2 C hC).2.2
    have aux_sym_5060 := ((h_step_23605 n C.Y).1 P.B C.ι C.map).2.2.1
    have h_step_15935 : ∀ j, aux_sym_9536 (G s) C.Y.τ (C.ι (e j)) := fun j => (aux_sym_5060 (G s) (e j)).mpr (h_step_46593.2 j)
    have ha' : aux_sym_9536 (G s) C.Y.τ C.a := AuxNs5861.aux_sym_10705 (hG.aux_sym_117 s).le ha
    refine ⟨?_, fun j => ?_⟩
    · have := (h_step_32240 (AuxNs5861.auxDef_4941 C.Y) s C.a C.a ha ha).2.2.2.2.2 1
        (by simpa using Nat.one_le_two_pow)
      have h1 := AuxNs5861.aux_sym_10705 h_step_17333 this
      rw [Int.cast_one] at h1
      exact h1
    · have := (h_step_32240 (AuxNs5861.auxDef_4941 C.Y) (G s) C.a (C.ι (e j)) ha' (h_step_15935 j)).2.1
      rw [hs1]
      exact this
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = aeval P.B.τ H := ⟨_, rfl⟩
  have h_step_36501 : Δ ≠ 0 := hΔ ▸ AuxNs5861.aeval_ne_zero_lem_27 P.B.basis.1 h_step_8519
  obtain ⟨L, hL⟩ : ∃ L, L = G s1 + 2 * n * P.m + 1 := ⟨_, rfl⟩
  have h_step_12109 : ∀ b ∈ aux_decl_369 e, ∀ C ∈ P.log, ∀ O, AuxNs711 O C.t →
      C.Y.AuxNs1001 O (G s1) (C.ι Δ) ∧ C.Y.AuxNs1001 O (G s1) (C.a * C.ι (Δ * b)) := by
    intro b hb C hC O hO
    have h_step_2890 : C.ι Δ = aeval C.Y.τ H := hΔ ▸ AuxNs5861.aeval_lem C.ι C.map H
    refine ⟨?_, ?_⟩
    · have := hHp C.Y O 1 (h_step_22909 C hC).1
      simpa [h_step_2890] using this
    · have hz : ∀ j, C.Y.AuxNs1001 O (G s1) (aeval C.Y.τ H * (C.a * C.ι (e j))) :=
        fun j => hHp C.Y O _ ((h_step_22909 C hC).2 j)
      have aux_sym_8385 : ∀ x ∈ aux_decl_369 e, aeval C.Y.τ H * (C.a * C.ι x) ∈
          Submodule.span ℚ (Set.range fun j => aeval C.Y.τ H * (C.a * C.ι (e j))) := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨j, rfl⟩ := hx
          exact Submodule.subset_span ⟨j, rfl⟩
        | zero => simp
        | add x y _ _ hx hy =>
          rw [map_add, mul_add, mul_add]
          exact add_mem hx hy
        | smul q x _ hx =>
          have : aeval C.Y.τ H * (C.a * C.ι (q • x)) = q • (aeval C.Y.τ H * (C.a * C.ι x)) := by
            rw [Rat.smul_def, Rat.smul_def, map_mul, map_ratCast]
            ring
          rw [this]
          exact Submodule.smul_mem _ q hx
      have := AuxNs5861.submodule_mem_lem_39 C.Y O hO.1 (G s1) _ hz _ (aux_sym_8385 b hb)
      have e2 : C.a * C.ι (Δ * b) = aeval C.Y.τ H * (C.a * C.ι b) := by
        rw [map_mul, h_step_2890]
        ring
      rw [e2]
      exact this
  obtain ⟨s2, aux_sym_4074⟩ : ∃ s2, s2 = L + G s := ⟨_, rfl⟩
  obtain ⟨b, h_step_47815, aux_sym_989, h_step_16393, h_step_45219⟩ :=
    aux_sym_6767 s2 n L N P e (AuxNs5861.aux_sym_7553 P (by have := (hG.aux_sym_117 s).le; omega) hPs)
      (AuxNs5861.aux_sym_6756 _ (by omega) h_step_46593) (by omega) f h_step_5007 hf h_step_2799
  have hres : P.AuxNs6072 L (b ^ L * Δ) := by
    have := hPow n (G s1) P b Δ (hL ▸ h_step_45219) (h_step_12109 b h_step_47815)
    rw [hL]
    exact this
  obtain ⟨aux_sym_7098, h_step_49251⟩ : ∃ aux_sym_7098, aux_sym_7098 = G s2 + L + G s1 := ⟨_, rfl⟩
  have hsize : aux_sym_9536 (G aux_sym_7098) P.B.τ (b ^ L * Δ) := by
    obtain ⟨i0, -⟩ := P.one
    have hy0 : aux_sym_9536 s P.B.τ (P.y i0) := hPs.2.1.2 i0
    have hτ : ∀ l, aux_sym_9536 (G s) P.B.τ (P.B.τ l) :=
      (h_step_32240 (AuxNs5861.auxDef_4941 P.B) s (P.y i0) (P.y i0) hy0 hy0).2.2.2.2.1
    have h_step_53443 : G s ≤ s2 := by omega
    have h_step_12127 : G s2 ≤ aux_sym_7098 := by omega
    have h_step_42779 : s2 ≤ G s2 := (hG.aux_sym_117 s2).le
    let w : Option (Fin n) → P.B.K := fun o => o.elim b P.B.τ
    have hw : ∀ l, aux_sym_9536 aux_sym_7098 (AuxNs5861.auxDef_4941 P.B).y (w l) := by
      intro l
      cases l with
      | none => exact AuxNs5861.aux_sym_10705 h_step_12127 h_step_16393
      | some i => exact AuxNs5861.aux_sym_10705 (by omega) (hτ i)
    have hquot : AuxNs6360 aux_sym_7098 w (b ^ L * Δ) := by
      refine ⟨MvPolynomial.X none ^ L * rename some H, 1, ?_, ?_, by simp, ?_⟩
      · have h_step_24291 := aux_lem_31905 (Option (Fin n)) (Fin n) 1 0 (MvPolynomial.X none) 0
        have h1 := h_step_24291.2.2.2.2.2.2.2.1 (h_step_24291.2.2.1 none) L
        have h2 := (aux_lem_31905 (Fin n) (Option (Fin n)) (G s1) 0 H 0).2.2.2.2.2.2.2.2.2.1 h_step_53716 some
        have h3 := (aux_lem_31905 (Option (Fin n)) (Fin n) (L * 1) (G s1)
          (MvPolynomial.X none ^ L) (rename some H)).2.2.2.2.2.2.1 h1 h2
        exact (aux_lem_31905 (Option (Fin n)) (Fin n) (L * 1 + G s1) aux_sym_7098 _ 0).1 (by omega) h3
      · have := (aux_lem_31905 (Option (Fin n)) (Fin n) aux_sym_7098 0 0 0).2.2.2.1 1
          (by simpa using Nat.one_le_two_pow)
        simpa using this
      · simp [w, hΔ, aeval_rename, Function.comp_def]
    exact (h_step_50180 (AuxNs5861.auxDef_4941 P.B) aux_sym_7098 (Option (Fin n))).1 w _ hw hquot
  have aux_sym_4939 : G s ≤ G^[1] s := by simp
  have h_step_28023 : s1 ≤ G^[2] s := hs1 ▸ hG.aux_le_lem_6 aux_sym_4939
  have h_step_11170 : G s1 ≤ G^[3] s := hG.aux_le_lem_6 h_step_28023
  have hn3 : n ≤ G^[3] s := hns.trans (hG.aux_sym_582 3 s)
  have aux_sym_1236 : P.m ≤ G^[3] s := hms.trans (hG.aux_sym_582 3 s)
  have h23 : 2 ≤ G^[3] s := le_trans (by norm_num) (hG.up (hG.aux_le_lem_4309 s) (by norm_num))
  have h4 : 2 * n ≤ G^[4] s := hG.aux_sym_351 h23 hn3
  have h5 : 2 * n * P.m ≤ G^[5] s := hG.aux_sym_351 h4 (hG.up aux_sym_1236 (by norm_num))
  have aux_sym_10106 : G s1 + 2 * n * P.m ≤ G^[6] s := hG.aux_sym_266 (hG.up h_step_11170 (by norm_num)) h5
  have aux_sym_3753 : 1 ≤ G^[6] s := le_trans (by norm_num) (hG.up h23 (by norm_num))
  have aux_sym_6505 : L ≤ G^[7] s := hL ▸ hG.aux_sym_266 aux_sym_10106 aux_sym_3753
  have h_step_4906 : s2 ≤ G^[8] s := aux_sym_4074 ▸ hG.aux_sym_266 aux_sym_6505 (hG.up aux_sym_4939 (by norm_num))
  have h_step_1725 : G s2 ≤ G^[9] s := hG.aux_le_lem_6 h_step_4906
  have h_step_42554 : G s2 + L ≤ G^[10] s := hG.aux_sym_266 h_step_1725 (hG.up aux_sym_6505 (by norm_num))
  have h_step_29490 : aux_sym_7098 ≤ G^[11] s := h_step_49251 ▸ hG.aux_sym_266 h_step_42554 (hG.up h_step_11170 (by norm_num))
  have h_step_35785 : G aux_sym_7098 ≤ G' s := hGG'.le (hG.aux_le_lem_6 h_step_29490) (by norm_num)
  have h_step_22934 : L ≤ G' s := hGG'.le aux_sym_6505 (by norm_num)
  exact ⟨L, b ^ L * Δ, by omega, h_step_22934, mul_ne_zero (pow_ne_zero _ aux_sym_989) h_step_36501,
    AuxNs5861.aux_sym_10705 h_step_35785 hsize, hres⟩

end aux_sym_5167.aux_sym_7962.Cone
