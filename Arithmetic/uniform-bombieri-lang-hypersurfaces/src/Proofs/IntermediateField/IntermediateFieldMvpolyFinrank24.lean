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

namespace AuxNs4354

def auxDef_4941 {d : ℕ} (X : AuxNs6477 d) : AuxNs1828 where
  K := X.K
  τ := Fin X.n
  y := X.τ
  indep := X.basis.1

theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (aux_lem_31905 _ Unit g g' H H).1 h hb, he⟩

theorem aux_sym_9024 {d : ℕ} (X : AuxNs6477 d) : X.n ≤ d + 2 := by
  have hT : Function.Injective X.T := (X.basis.1.injective).of_comp
  simpa using Fintype.card_le_of_injective X.T hT

theorem aux_sym_6756 {d N : ℕ} (X : AuxNs6477 d) {e : Fin N → X.K} {s s' : ℕ} (h : s ≤ s') (he : X.AuxStruct302 s e) :
    X.AuxStruct302 s' e :=
  ⟨he.1.trans h, fun i => aux_sym_10705 h (he.2 i)⟩

theorem aux_sym_8037 {d : ℕ} (X : AuxNs6477 d) (p : MvPolynomial (Fin (d + 2)) ℤ) :
    aeval X.y p ∈ Algebra.adjoin ℚ (Set.range X.y) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem aux_lem_142 {d : ℕ} (X : AuxNs6477 d) :
    FiniteDimensional (IntermediateField.adjoin ℚ (Set.range X.y)) X.K := by
  have h1 : Module.finrank (IntermediateField.adjoin ℚ (Set.range X.y)) X.K = 1 :=
    by rw [show IntermediateField.adjoin ℚ (Set.range X.y) = ⊤ from X.top]
       exact IntermediateField.finrank_top
  exact Module.finite_of_finrank_pos (by rw [h1]; norm_num)

end AuxNs4354

theorem AuxNs4354 : auxDef_4132 := by
  intro h_step_41299 hPow G G' hGG' h_step_4500 h_step_49295 h_step_1034 g d X hX
  have hG : aux_sym_8606 G := hGG'.1
  obtain ⟨-, h_step_50180, -, -, h_step_20468, -⟩ := h_step_4500
  have hn : X.n ≤ d + 2 := AuxNs4354.aux_sym_9024 X
  have aux_sym_4448 : d + 2 ≤ g := hX.1
  obtain ⟨aux_sym_3336, hj0⟩ : ∃ aux_sym_3336, aux_sym_3336 = g * (X.n + 4) := ⟨_, rfl⟩
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 = aux_sym_3336 + X.n + 4 := ⟨_, rfl⟩
  have h_step_8881 : g ≤ m0 := by
    have : g ≤ g * (X.n + 4) := Nat.le_mul_of_pos_right g (by omega)
    omega
  obtain ⟨aux_sym_1305, aux_sym_706, h_step_32074⟩ := h_step_41299 ℚ X.K X.n d X.D X.y X.injective X.zero X.one
    (AuxNs4354.aux_lem_142 X) (aux_sym_3336 + 1)
  have aux_sym_4336 : ∀ a, X.AuxNs2025 m0 (X.y a ^ (aux_sym_3336 + 1) * aux_sym_1305) := by
    intro a O hO
    obtain ⟨u, hu1, hu2⟩ := h_step_32074 O hO.1
    refine ⟨u, fun hg => hu1 hg.2, ?_⟩
    have e : aux_sym_3336 + 1 + X.n + 3 = m0 := by omega
    have := hu2 a
    rw [e] at this
    exact this
  have h_step_21218 : X.AuxNs2025 m0 aux_sym_1305 := by simpa [X.one] using aux_sym_4336 1
  obtain ⟨N, e, h_step_46593, h_step_26873⟩ := h_step_49295 m0 d m0 X (AuxNs4354.aux_sym_6756 X h_step_8881 hX) le_rfl
  have h_step_1279 : aux_sym_1305 ∈ aux_decl_369 e := h_step_26873 _ h_step_21218
  obtain ⟨t, ht⟩ : ∃ t, t = G m0 := ⟨_, rfl⟩
  have h_step_4701 : m0 ≤ t := ht ▸ (hG.aux_sym_117 m0).le
  have h_step_41961 : N ≤ t := ht ▸ h_step_46593.1
  have h_step_19675 : (AuxNs4354.auxDef_4941 X).AuxStruct302 t X.y :=
    ⟨by show Fintype.card (Fin X.n) ≤ t; simp; omega, by simp; omega,
      fun l => AuxNs4354.aux_sym_10705 (by omega) (hX.2 l)⟩
  have hq : ∀ i, AuxNs6360 (G t) X.y (e i) := fun i =>
    h_step_20468 (AuxNs4354.auxDef_4941 X) t (Fin (d + 2)) X.y (e i) h_step_19675 (ht ▸ h_step_46593.2 i)
      (by show e i ∈ (gen X.y : IntermediateField ℚ X.K); rw [X.top]; trivial)
  choose a b ha hb aux_sym_989 hab using hq
  obtain ⟨P, hP⟩ : ∃ P, P = N * G t := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = P + 1 := ⟨_, rfl⟩
  obtain ⟨Δ, h_step_54219⟩ : ∃ Δ : MvPolynomial (Fin (d + 2)) ℤ, Δ = ∏ i, b i := ⟨_, rfl⟩
  obtain ⟨hmono, -, h_step_42629, hC, -, -, hmul, aux_sym_5406, -, h_step_55918, -, -, aux_sym_2720, -⟩ :=
    aux_lem_31905 (Fin (d + 2)) (Fin N) 0 0 0 0
  have hΔ : aux_sym_388 P Δ := by
    have := ((aux_lem_31905 (Fin (d + 2)) (Fin N) (G t) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      Finset.univ b (fun i _ => hb i)).2
    simpa [h_step_54219, hP] using this
  have h_step_43949 : Δ.totalDegree ≤ L := hΔ.1.trans (by omega)
  have h_step_54941 : aeval X.y Δ ≠ 0 := by
    rw [h_step_54219, map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ => aux_sym_989 i
  have h_step_30550 : ∀ x ∈ aux_decl_369 e, aeval X.y Δ * x ∈ Algebra.adjoin ℚ (Set.range X.y) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [h_step_54219, map_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc, hab i]
      exact Subalgebra.mul_mem _
        (Subalgebra.prod_mem _ fun k _ => AuxNs4354.aux_sym_8037 X _)
        (AuxNs4354.aux_sym_8037 X _)
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul q x _ hx => rw [mul_smul_comm]; exact Subalgebra.smul_mem _ hx q
  obtain ⟨s2, aux_sym_4074⟩ : ∃ s2, s2 = L + m0 + (aux_sym_3336 + 1) + t := ⟨_, rfl⟩
  obtain ⟨aux_sym_1749, h_step_7452, h_step_55777, h_step_14014, h_step_40496⟩ :=
    h_step_1034 s2 d L m0 (aux_sym_3336 + 1) N X e (AuxNs4354.aux_sym_6756 X (by omega) hX)
      (AuxNs4354.aux_sym_6756 X (by omega) (ht ▸ h_step_46593)) (by omega) (by omega) aux_sym_1305 h_step_1279 aux_sym_706 aux_sym_4336
  have hres := hPow d L m0 aux_sym_3336 X aux_sym_1749 Δ h_step_40496 h_step_43949 (h_step_30550 aux_sym_1749 h_step_7452)
  obtain ⟨aux_sym_7098, h_step_49251⟩ : ∃ aux_sym_7098, aux_sym_7098 = G s2 + 2 * L := ⟨_, rfl⟩
  have h_step_19470 : s2 < G s2 := hG.aux_sym_117 s2
  have hsize : aux_sym_9536 (G aux_sym_7098) X.τ (aux_sym_1749 ^ L * aeval X.y Δ) := by
    let w : Option (Fin (d + 2)) → X.K := fun o => o.elim aux_sym_1749 X.y
    have hw : ∀ l, aux_sym_9536 aux_sym_7098 (AuxNs4354.auxDef_4941 X).y (w l) := by
      intro l
      cases l with
      | none => exact AuxNs4354.aux_sym_10705 (by omega) h_step_14014
      | some i => exact AuxNs4354.aux_sym_10705 (by omega) (hX.2 i)
    have hquot : AuxNs6360 aux_sym_7098 w (aux_sym_1749 ^ L * aeval X.y Δ) := by
      refine ⟨MvPolynomial.X none ^ L * rename some Δ, 1, ?_, ?_, by simp, ?_⟩
      · have h_step_24291 := aux_lem_31905 (Option (Fin (d + 2))) (Fin (d + 2)) 1 0 (MvPolynomial.X none) 0
        have h1 := h_step_24291.2.2.2.2.2.2.2.1 (h_step_24291.2.2.1 none) L
        have h2 := (aux_lem_31905 (Fin (d + 2)) (Option (Fin (d + 2))) P 0 Δ 0).2.2.2.2.2.2.2.2.2.1
          hΔ some
        have h3 := (aux_lem_31905 (Option (Fin (d + 2))) (Fin (d + 2)) (L * 1) P
          (MvPolynomial.X none ^ L) (rename some Δ)).2.2.2.2.2.2.1 h1 h2
        exact (aux_lem_31905 (Option (Fin (d + 2))) (Fin (d + 2)) (L * 1 + P) aux_sym_7098 _ 0).1
          (by omega) h3
      · have := (aux_lem_31905 (Option (Fin (d + 2))) (Fin (d + 2)) aux_sym_7098 0 0 0).2.2.2.1 1
          (by simp; exact Nat.one_le_two_pow)
        simpa using this
      · simp [w, aeval_rename, Function.comp_def]
    exact (h_step_50180 (AuxNs4354.auxDef_4941 X) aux_sym_7098 (Option (Fin (d + 2)))).1 w _ hw hquot
  have h2g : g ≤ G^[2] g := hG.aux_sym_582 2 g
  have hn2 : X.n ≤ G^[2] g := by omega
  have aux_sym_514 : 4 ≤ G^[2] g := le_trans (by norm_num) (hG.aux_le_lem_4309 g)
  have hn3 : X.n + 4 ≤ G^[3] g := hG.aux_sym_266 hn2 aux_sym_514
  have h_step_46577 : aux_sym_3336 ≤ G^[4] g := hj0 ▸ hG.aux_sym_351 (hG.up h2g (by norm_num)) hn3
  have h_step_21979 : m0 ≤ G^[5] g := by
    have : aux_sym_3336 + (X.n + 4) ≤ G^[5] g := hG.aux_sym_266 h_step_46577 (hG.up hn3 (by norm_num))
    rw [hm0]; omega
  have h_step_2560 : t ≤ G^[6] g := ht ▸ hG.aux_le_lem_6 h_step_21979
  have h_step_5745 : G t ≤ G^[7] g := hG.aux_le_lem_6 h_step_2560
  have h_step_18568 : P ≤ G^[8] g := hP ▸ hG.aux_sym_351 (hG.up (h_step_41961.trans h_step_2560) (by norm_num)) h_step_5745
  have h_step_7795 : 2 ≤ G^[8] g := le_trans (by norm_num) (hG.up (hG.aux_le_lem_4309 g) (by norm_num))
  have aux_sym_9456 : L ≤ G^[9] g := by
    have : P + 2 ≤ G^[9] g := hG.aux_sym_266 h_step_18568 h_step_7795
    omega
  have h_step_4906 : s2 ≤ G^[12] g := by
    have h_step_42554 := hG.aux_sym_266 aux_sym_9456 (hG.up h_step_21979 (by norm_num))
    have h_step_11541 := hG.aux_sym_266 h_step_42554 (hG.up (show aux_sym_3336 + 1 ≤ G^[10] g by
      have : aux_sym_3336 + 2 ≤ G^[10] g :=
        hG.aux_sym_266 (hG.up h_step_46577 (show 4 ≤ 9 by norm_num)) (hG.up h_step_7795 (by norm_num))
      omega)
      (by norm_num))
    have h12 := hG.aux_sym_266 h_step_11541 (hG.up h_step_2560 (by norm_num))
    rw [aux_sym_4074]; exact h12
  have h_step_29490 : aux_sym_7098 ≤ G^[14] g := by
    have h13 := hG.aux_le_lem_6 h_step_4906
    have h_step_42554 := hG.aux_sym_351 (hG.up h_step_7795 (by norm_num)) aux_sym_9456
    have := hG.aux_sym_266 h13 (hG.up h_step_42554 (by norm_num))
    rw [h_step_49251]; exact this
  have h_step_35785 : G aux_sym_7098 ≤ G' g := hGG'.le (hG.aux_le_lem_6 h_step_29490) (by norm_num)
  have h_step_13601 : m0 * L + aux_sym_3336 * L ≤ G' g := by
    have h1 := hG.aux_sym_351 (hG.up h_step_21979 (by norm_num)) aux_sym_9456
    have h2 := hG.aux_sym_351 (hG.up h_step_46577 (by norm_num)) aux_sym_9456
    exact hGG'.le (hG.aux_sym_266 h1 h2) (by norm_num)
  refine ⟨m0 * L, aux_sym_3336 * L, aux_sym_1749 ^ L * aeval X.y Δ, Nat.mul_pos (by omega) (by omega), h_step_13601, ?_,
    mul_ne_zero (pow_ne_zero _ h_step_55777) h_step_54941, AuxNs4354.aux_sym_10705 h_step_35785 hsize, hres⟩
  apply le_of_eq
  rw [hm0, hj0]; ring

end aux_sym_5167.aux_sym_7962.AuxNs2938
