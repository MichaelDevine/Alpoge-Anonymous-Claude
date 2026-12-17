import Proofs.Galois.GaloisNumberFieldPlace2
import Proofs.Galois.GaloisIntermediateFieldNumberField23

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone
open aux_sym_5167.V.aux_sym_7037

private lemma aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, ⟨aux_sym_8921, hsum⟩, aux_sym_6647⟩ := hx
  exact ⟨H, hH, ⟨aux_sym_8921.trans h, hsum.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, aux_sym_6647⟩

private lemma aux_sym_5016 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b := by
  have h1 : b < (b + 2) ^ (b + 2) := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) (b + 2))
  exact (h1.trans_le (hG.2 b)).le

private lemma aux_le_lem_5728 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (s : ℕ) : G (G s) ≤ G^[99] s := by
  have aux_sym_8526 : id ≤ G := aux_sym_5016 hG
  exact Function.monotone_iterate_of_id_le aux_sym_8526 (show 2 ≤ 99 by norm_num) s

private lemma aux_ne_zero_lem_1171 {K : Type} [Field K] {a b : K} {w : ℤ} (hw : 0 < w) (h : a ^ w = b) (hb : b ≠ 0) :
    a ≠ 0 := by
  rintro rfl
  exact hb (h ▸ zero_zpow w hw.ne')

private lemma aux_le_lem_4499 {K : Type} [Field K] (O : ValuationSubring K) {a c : K} {w : ℤ} (hw : 0 ≤ w)
    (h : O.valuation a ≤ O.valuation c) : O.valuation (a ^ w) ≤ O.valuation (c ^ w) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hw
  simp only [zpow_natCast, map_pow]
  exact pow_le_pow_left' h k

namespace System
variable (Q : System) {n : ℕ} (X : aux_sym_6047 n)

private lemma aux_ne_zero_lem_128 {Γ : Type} [LinearOrder Γ] (v : X.K → Γ) (s : ℕ) (z : Fin Q.r × (Fin Q.N → X.K))
    (hw : ∀ p ∈ Q.aux_sym_8326, 0 < Q.wt p) (aux_sym_8036 : ∃ p ∈ Q.aux_sym_8326, z.2 p ≠ 0)
    (aux_sym_5102 : ∀ p ∈ Q.aux_sym_8326, ∃ a, aux_sym_9536 s X.τ a ∧ a ^ Q.wt p = z.2 p) :
    ∃ m : X.K, m ≠ 0 ∧ aux_sym_9536 s X.τ m ∧ (∃ p ∈ Q.aux_sym_8326, m ^ Q.wt p = z.2 p) ∧
      ∀ p ∈ Q.aux_sym_8326, z.2 p = 0 ∨ ∃ a', aux_sym_9536 s X.τ a' ∧ a' ^ Q.wt p = z.2 p ∧ v a' ≤ v m := by
  classical
  choose! aux_sym_638 aux_sym_1417 using aux_sym_5102
  set S := Q.aux_sym_8326.filter fun p => z.2 p ≠ 0
  have h_step_50788 : S.Nonempty := by
    obtain ⟨p, hp, hz⟩ := aux_sym_8036
    exact ⟨p, Finset.mem_filter.2 ⟨hp, hz⟩⟩
  obtain ⟨p₁, hp₁, hmax⟩ := S.exists_max_image (fun p => v (aux_sym_638 p)) h_step_50788
  obtain ⟨h_step_30258, h_step_51714⟩ := Finset.mem_filter.1 hp₁
  refine ⟨aux_sym_638 p₁, aux_ne_zero_lem_1171 (hw p₁ h_step_30258) (aux_sym_1417 p₁ h_step_30258).2 h_step_51714, (aux_sym_1417 p₁ h_step_30258).1,
    ⟨p₁, h_step_30258, (aux_sym_1417 p₁ h_step_30258).2⟩, fun p hp => ?_⟩
  by_cases hz : z.2 p = 0
  · exact Or.inl hz
  · exact Or.inr ⟨aux_sym_638 p, (aux_sym_1417 p hp).1, (aux_sym_1417 p hp).2, hmax p (Finset.mem_filter.2 ⟨hp, hz⟩)⟩

end System

theorem aux_lem_9758 : auxDef_11440 := by
  classical
  intro G G' h_step_51950 h_step_4500 s n Q X x Γ _ v hQ hR
  obtain ⟨_, h_step_52670, ⟨h_step_26073, -, hcard, -, -⟩, h_step_39156⟩ := hR
  have hw : ∀ p ∈ Q.aux_sym_8326, 0 < Q.wt p := hQ.weights.2.2
  have h_step_16316 := hQ.point X.K x h_step_26073
  have hM : ∀ z ∈ Q.aux_sym_4531 x, ∃ m : X.K, m ≠ 0 ∧ aux_sym_9536 s X.τ m ∧ (∃ p ∈ Q.aux_sym_8326, m ^ Q.wt p = z.2 p) ∧
      ∀ p ∈ Q.aux_sym_8326, z.2 p = 0 ∨ ∃ a', aux_sym_9536 s X.τ a' ∧ a' ^ Q.wt p = z.2 p ∧ v a' ≤ v m :=
    fun z hz => Q.aux_ne_zero_lem_128 X v s z hw (h_step_16316.2.2.1 z hz) (h_step_39156 z hz).2
  choose! M h_step_54372 h_step_10144 h_step_1632 h_step_3182 using hM
  have hfin : (Q.aux_sym_4531 x).Finite := Set.finite_of_encard_le_coe hcard
  set T := hfin.toFinset
  have h_step_9666 : T.Nonempty := ⟨(Q.base, x), hfin.mem_toFinset.2 h_step_16316.1⟩
  obtain ⟨z₀, h_step_12425, aux_sym_2099⟩ := T.exists_min_image (fun z => v (M z)) h_step_9666
  have hz₀ : z₀ ∈ Q.aux_sym_4531 x := hfin.mem_toFinset.1 h_step_12425
  have hTcard : T.card ≤ s := by
    have := hfin.encard_eq_coe_toFinset_card ▸ hcard
    exact_mod_cast this
  let c : Fin T.card → X.K := fun i => M (T.equivFin.symm i).1
  have h_step_22292 : ∀ i, (T.equivFin.symm i).1 ∈ Q.aux_sym_4531 x := fun i => hfin.mem_toFinset.1 (T.equivFin.symm i).2
  let E : AuxNs1828 := { K := X.K, τ := Fin n, y := X.τ, indep := h_step_52670.1 }
  have h_step_35702 : G (G s) ≤ G' s := (aux_le_lem_5728 h_step_51950.1 s).trans (h_step_51950.2 s)
  have hsG : s ≤ G' s := (aux_sym_5016 h_step_51950.1 s).trans ((aux_sym_5016 h_step_51950.1 (G s)).trans h_step_35702)
  refine ⟨M z₀, T.card, c, h_step_54372 z₀ hz₀, h_step_10144 z₀ hz₀, ⟨hTcard, fun i => h_step_10144 _ (h_step_22292 i)⟩,
    ⟨hTcard.trans hsG, fun i => ?_⟩, fun i => ⟨h_step_54372 _ (h_step_22292 i), aux_sym_2099 _ (T.equivFin.symm i).2⟩, ?_,
    z₀, hz₀, h_step_3182 z₀ hz₀⟩
  ·
    have aux_sym_1264 := h_step_4500.1 E
    have hinv : aux_sym_9536 (G s) X.τ (c i)⁻¹ := (aux_sym_1264 s (c i) (c i) (h_step_10144 _ (h_step_22292 i)) (h_step_10144 _ (h_step_22292 i))).2.2.2.1
    have ha : aux_sym_9536 (G s) X.τ (M z₀) := aux_sym_10705 (aux_sym_5016 h_step_51950.1 s) (h_step_10144 z₀ hz₀)
    have hmul := (aux_sym_1264 (G s) (M z₀) (c i)⁻¹ ha hinv).2.1
    show aux_sym_9536 (G' s) X.τ (M z₀ / c i)
    rw [div_eq_mul_inv]
    exact aux_sym_10705 h_step_35702 hmul
  ·
    intro O hO z hz
    obtain ⟨p, hp, hpz⟩ := h_step_1632 z hz
    refine ⟨p, hp, ?_⟩
    set i := T.equivFin ⟨z, hfin.mem_toFinset.2 hz⟩
    have hci : c i = M z := by simp [c, i]
    have hq : O.valuation (M z₀ / M z) ≤ 1 := hci ▸ O.valuation_le_one ⟨M z₀ / c i, hO.2 i⟩
    have h_step_12873 : O.valuation (M z) ≠ 0 := by simpa using h_step_54372 z hz
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 h_step_12873)] at hq
    rw [← hpz]
    exact aux_le_lem_4499 O (hw p hp).le hq

end aux_sym_5167.aux_sym_7962.Cone
