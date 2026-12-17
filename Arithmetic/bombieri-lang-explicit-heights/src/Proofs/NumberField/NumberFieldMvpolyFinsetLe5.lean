module
public import Proofs.NumberField.NumberFieldPlaceMvpoly28
public import Proofs.Derivation.DerivationMvpolyFinsetEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037
open aux_sym_4157 MvPolynomial DerivationMvpolyNs25
private theorem aux_le_lem_1380 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    3 * (g + 2) ^ (g + 2) ≤ G' g := by
  have hle : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (h.1.2 b))
  have h2 : G (G g) ≤ G' g :=
    (h.1.1.monotone_iterate_of_le_map (hle g) (by norm_num : 2 ≤ 99)).trans (h.2 g)
  have hA : (g + 2) ^ (g + 2) ≤ G g := h.1.2 g
  have hB : (G g + 2) ^ 2 ≤ G (G g) :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (h.1.2 (G g))
  nlinarith

private theorem aux_le_lem_8643 {τ R : Type} [Fintype τ] [CommSemiring R] {P : MvPolynomial τ R}
    {g : ℕ} (h : P.totalDegree ≤ g) : P.support.card ≤ (g + 1) ^ Fintype.card τ := by
  classical
  let e : (τ → Fin (g + 1)) → τ →₀ ℕ := fun α => Finsupp.equivFunOnFinite.symm fun s => α s
  calc P.support.card ≤ (Finset.univ.image e).card := Finset.card_le_card fun m hm =>
        Finset.mem_image.2 ⟨fun s => ⟨m s, Nat.lt_succ_of_le
          ((sum_le_lem_81 m s).trans ((le_totalDegree hm).trans h))⟩,
          Finset.mem_univ _, by ext s; simp [e]⟩
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = (g + 1) ^ Fintype.card τ := by simp

private theorem mvpoly_aeval_lem {τ σ F : Type} [Field F] (f : τ → σ) (m : τ →₀ ℕ) (a : F) :
    C a * (aeval (fun s => X (f s)) (monomial m (1 : ℤ)) : MvPolynomial σ F) =
      rename f (monomial m a) := by
  rw [aeval_monomial, map_one, one_mul, rename_monomial, monomial_eq, Finsupp.prod_mapDomain_index
    (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

private theorem card_lt_lem_10 {σ F : Type} [Fintype σ] [Field F] [CharZero F]
    (S : AuxNs343 σ) (c : S.γ → F) (t : σ → F) {g b : ℕ} (hb : g + 2 * (g * g) ≤ b)
    (hS : S.AuxNs32 g) (h_step_31185 : S.aux_sym_6738 c t) (hE : aux_sym_6190 g (S.aux_decl_202 c t)) :
    ∃ (S' : AuxNs343 σ) (c' : S'.γ → F), S'.AuxNs32 b ∧ S'.aux_sym_6738 c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
      (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card) := by
  classical
  obtain ⟨H, h_step_8519, h_step_53716, h_step_21811⟩ := hE
  have hinj : Function.Injective (Sum.map (Subtype.val : S.U → S.γ) (Subtype.val : S.T → σ)) :=
    Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩
  set K := rename (Sum.map (Subtype.val : S.U → S.γ) (Subtype.val : S.T → σ)) H with h_step_23840
  have hK : aux_sym_388 g K := (iff_of_mvpoly_lem_22 hinj).2 h_step_53716
  have hK0 : K ≠ 0 := fun h => h_step_8519 (rename_injective _ hinj (h.trans (map_zero _).symm))
  have h_step_47719 : aeval (Sum.elim c t) K = 0 := by
    rw [h_step_23840, aeval_rename, Sum.elim_comp_map]
    exact h_step_21811
  have hKU : ∀ u ∉ S.U, pderiv (Sum.inl u) K = 0 := fun u hu => mvpoly_eq_zero_lem_74
    (by rintro (a | a) h; exacts [hu (Sum.inl_injective h ▸ a.2), Sum.inr_ne_inl h]) H
  have h_step_2236 : ∀ l ∉ S.T, pderiv (Sum.inr l) K = 0 := fun l hl => mvpoly_eq_zero_lem_74
    (by rintro (a | a) h; exacts [Sum.inl_ne_inr h, hl (Sum.inr_injective h ▸ a.2)]) H
  have h_step_5448 : ∀ ℓ : List (S.γ ⊕ σ), auxDef_3016 ℓ K ≠ 0 → aux_sym_388 (g + g * g) (auxDef_3016 ℓ K) :=
    fun ℓ h => aux_sym_6714 (Nat.add_le_add_left (Nat.mul_le_mul_left _
      ((mvpoly_le_of_list_lem_2 h).trans hK.1)) _) (of_mvpoly_list_lem_2 hK hK.1 ℓ)
  by_cases hμ : (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F) = 0
  ·
    obtain ⟨ℓ, h_step_20504, h_step_38262⟩ := mvpoly_list_ne_zero_lem_3 hK0
    have h_step_11800 : ((auxDef_3016 (ℓ.map Sum.inr) K).vars : Set (S.γ ⊕ σ)) ⊆ Set.range Sum.inl := by
      rintro (u | s) aux_sym_6589
      · exact ⟨u, rfl⟩
      · exact absurd (h_step_38262 s) (mvpoly_ne_zero_lem_15 (Finset.mem_coe.1 aux_sym_6589))
    obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range _ Sum.inl Sum.inl_injective h_step_11800
    have hqb : aux_sym_388 (g + g * g) q :=
      (iff_of_mvpoly_lem_22 Sum.inl_injective).1 (hq ▸ h_step_5448 _ h_step_20504)
    have h_step_32603 : q.totalDegree ≤ g := by
      rw [← mvpoly_eq_lem_222 Sum.inl_injective, hq]
      exact (mvpoly_le_of_list_lem_4 _ _).trans hK.1
    have aux_sym_2439 : q ≠ 0 := by
      rintro rfl
      rw [map_zero] at hq
      exact h_step_20504 hq.symm
    have h_step_51167 : ∀ u ∉ S.U, pderiv u q = 0 := fun u hu => rename_injective _ Sum.inl_injective (by
      rw [← pderiv_rename Sum.inl_injective, hq, mvpoly_eq_of_list_lem_3, hKU u hu, mvpoly_eq_zero_of_list_lem,
        map_zero])
    have hqz : aeval c q = 0 := by
      have : aeval (Sum.elim c t) (auxDef_3016 (ℓ.map Sum.inr) K) = 0 := by
        rw [← aeval_of_mvpoly_lem_78, mvpoly_aeval_of_list_lem, hμ, mvpoly_eq_zero_of_list_lem, map_zero]
      rwa [← hq, aeval_rename, Sum.elim_comp_inl] at this
    obtain ⟨h_step_28329, a, ha, h_step_35403⟩ := list_ne_zero_of_mvpoly_lem aux_sym_2439
    obtain ⟨aux_sym_3989, u, hu, hU', h0, h1⟩ := aux_lem_28127 h_step_51167 hqz (ℓ := h_step_28329) (by
      rw [h_step_35403, aeval_C]
      simpa using ha)
    have h_step_17208 : auxDef_3016 aux_sym_3989 q ≠ 0 := by
      intro h
      rw [h, map_zero, map_zero] at h1
      exact h1 rfl
    have hQb : aux_sym_388 b (auxDef_3016 aux_sym_3989 q) := aux_sym_6714 (by
      have := Nat.mul_le_mul_left g ((mvpoly_le_of_list_lem_2 h_step_17208).trans h_step_32603)
      omega) (of_mvpoly_list_lem_2 hqb h_step_32603 aux_sym_3989)
    refine ⟨⟨S.γ, S.U.erase u, Function.update S.H u (auxDef_3016 aux_sym_3989 q), S.T, S.R⟩, c,
      ⟨hS.1.trans (by omega), fun i => ?_, fun i => aux_sym_6714 (by omega) (hS.2.2 i)⟩,
      ⟨of_mvpoly_finset_lem_5 h_step_31185.1 hu hU' h0 h1, h_step_31185.2⟩, fun j' => ⟨j', rfl⟩,
      Or.inr ⟨rfl, Finset.card_erase_lt_of_mem hu⟩⟩
    by_cases hi : i = u
    · rw [hi]
      simpa using hQb
    · simpa [Function.update_of_ne hi] using aux_sym_6714 (by omega) (hS.2.1 i)
  ·
    obtain ⟨ℓ, a, ha, hℓ⟩ := list_ne_zero_of_mvpoly_lem hμ
    have h_step_17212 : ∀ l ∉ S.T,
        pderiv l (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F) = 0 :=
      fun l hl => by rw [← mvpoly_aeval_lem_58, h_step_2236 l hl, map_zero]
    have h_step_37279 : aeval t (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F) = 0 := by
      rw [aeval_of_mvpoly_lem_78, h_step_47719]
    have aux_sym_1515 : aeval t (auxDef_3016 ℓ
        (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F)) ≠ 0 := by
      rw [hℓ, aeval_C]
      exact ha
    obtain ⟨aux_sym_3989, j, hj, hT', h0, h1⟩ := aux_lem_28127 h_step_17212 h_step_37279 aux_sym_1515
    rw [← mvpoly_aeval_of_list_lem] at hT' h0 h1
    have h_step_12408 : auxDef_3016 (aux_sym_3989.map Sum.inr) K ≠ 0 := by
      intro h
      rw [h, map_zero, map_zero, map_zero] at h1
      exact h1 rfl
    refine ⟨⟨S.γ, S.U, S.H, S.T.erase j, Function.update S.R j (auxDef_3016 (aux_sym_3989.map Sum.inr) K)⟩,
      c, ⟨hS.1.trans (by omega), fun i => aux_sym_6714 (by omega) (hS.2.1 i), fun i => ?_⟩,
      ⟨h_step_31185.1, ?_⟩, fun j' => ⟨j', rfl⟩, Or.inl (Finset.card_erase_lt_of_mem hj)⟩
    · by_cases hi : i = j
      · rw [hi]
        simpa using aux_sym_6714 (by omega) (h_step_5448 _ h_step_12408)
      · simpa [Function.update_of_ne hi] using aux_sym_6714 (by omega) (hS.2.2 i)
    · have e : (fun i => (aeval (Sum.elim (fun k => C (c k)) X)
            (Function.update S.R j (auxDef_3016 (aux_sym_3989.map Sum.inr) K) i) : MvPolynomial σ F)) =
          Function.update (fun i => aeval (Sum.elim (fun k => C (c k)) X) (S.R i)) j
            (aeval (Sum.elim (fun k => C (c k)) X) (auxDef_3016 (aux_sym_3989.map Sum.inr) K)) := by
        funext i
        by_cases hi : i = j
        · rw [hi, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]
      change mvpolyFinsetAevalDef_14 (S.T.erase j) (fun i => (aeval (Sum.elim (fun k => C (c k)) X)
        (Function.update S.R j (auxDef_3016 (aux_sym_3989.map Sum.inr) K) i) : MvPolynomial σ F)) t
      rw [e]
      exact of_mvpoly_finset_lem_5 h_step_31185.2 hj hT' h0 h1

private theorem card_le_of_number_field_lem_2 {σ F : Type} [Fintype σ] [Field F] [NumberField F]
    (S : AuxNs343 σ) (c : S.γ → F) (t : σ → F) {g b : ℕ}
    (hb : (g + 1) ^ g + g + 1 + (g + 1) * (g + 1) ≤ b) (hσ : Fintype.card σ ≤ g)
    (hS : S.AuxNs32 g) (h_step_31185 : S.aux_sym_6738 c t) {r : ℝ} (hr : mvpolyDef_257 g r fun i : S.T => t i) :
    ∃ (S' : AuxNs343 σ) (c' : S'.γ → F), S'.AuxNs32 b ∧ S'.aux_sym_6738 c' t ∧
      (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card := by
  classical
  obtain ⟨H, h_step_8519, h_step_22732, h_step_34958, h_step_21811⟩ := hr
  have hT : Fintype.card S.T ≤ g := (Fintype.card_coe S.T ▸ Finset.card_le_univ S.T).trans hσ
  have hcard : H.support.card ≤ (g + 1) ^ g :=
    (aux_le_lem_8643 h_step_22732).trans (Nat.pow_le_pow_right (by omega) hT)
  let c' : S.γ ⊕ H.support → F := Sum.elim c fun m => H.coeff m
  let P : MvPolynomial ((S.γ ⊕ H.support) ⊕ σ) ℤ := ∑ m : H.support,
    X (Sum.inl (Sum.inr m)) * rename (Sum.inr ∘ Subtype.val) (monomial (m : S.T →₀ ℕ) (1 : ℤ))
  have hPdeg : P.totalDegree ≤ g + 1 := by
    refine totalDegree_finsetSum_le fun m _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ?_) 1
    rw [totalDegree_monomial _ one_ne_zero]
    exact (le_totalDegree m.2).trans h_step_22732
  have hPb : aux_sym_388 ((g + 1) ^ g + g + 1) P := by
    refine ⟨hPdeg.trans (by omega), (sum_le_of_finset_lem_17 _ _).trans ?_⟩
    have h1 : ∀ m : H.support, coeffSumDef_11 (X (Sum.inl (Sum.inr m)) *
        rename (Sum.inr ∘ Subtype.val) (monomial (m : S.T →₀ ℕ) (1 : ℤ)) :
          MvPolynomial ((S.γ ⊕ H.support) ⊕ σ) ℤ) = 1 := fun m => by
      rw [rename_monomial, X, monomial_mul_monomial, one_mul, aux_eq_lem_13120]
    simp only [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_coe]
    exact (hcard.trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hPc : (aeval (Sum.elim (fun k => C (c' k)) X) P : MvPolynomial σ F) =
      rename Subtype.val H := by
    conv_rhs => rw [H.as_sum, map_sum, ← Finset.sum_coe_sort H.support]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, aeval_X, aeval_rename, ← mvpoly_aeval_lem]
    rfl
  have hμ0 : rename Subtype.val H ≠ 0 := fun h =>
    h_step_8519 (rename_injective _ Subtype.val_injective (h.trans (map_zero _).symm))
  have h_step_37279 : aeval t (rename Subtype.val H) = 0 := by
    rw [aeval_rename]
    exact h_step_21811
  have h_step_17212 : ∀ l ∉ S.T, pderiv l (rename Subtype.val H) = 0 := fun l hl =>
    mvpoly_eq_zero_lem_74 (f := (Subtype.val : S.T → σ)) (k := l)
      (fun s h => hl (h ▸ s.2)) H
  obtain ⟨ℓ, a, ha, hℓ⟩ := list_ne_zero_of_mvpoly_lem hμ0
  have aux_sym_1515 : aeval t (auxDef_3016 ℓ (rename Subtype.val H)) ≠ 0 := by
    rw [hℓ, aeval_C]
    exact ha
  obtain ⟨aux_sym_3989, j, hj, hT', h0, h1⟩ := aux_lem_28127 h_step_17212 h_step_37279 aux_sym_1515
  rw [← hPc, ← mvpoly_aeval_of_list_lem] at hT' h0 h1
  have h_step_12408 : auxDef_3016 (aux_sym_3989.map Sum.inr) P ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero, map_zero] at h1
    exact h1 rfl
  have hRb : aux_sym_388 b (auxDef_3016 (aux_sym_3989.map Sum.inr) P) := aux_sym_6714 (by
    have := Nat.mul_le_mul_left (g + 1) ((mvpoly_le_of_list_lem_2 h_step_12408).trans hPdeg)
    omega) (of_mvpoly_list_lem_2 hPb hPdeg _)
  have aux_sym_5060 : Function.Injective (Sum.map (Sum.inl : S.γ → S.γ ⊕ H.support) (id : σ → σ)) :=
    Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩
  refine ⟨⟨S.γ ⊕ H.support, S.U.disjSum Finset.univ,
      Sum.elim (fun k => rename Sum.inl (S.H k)) fun _ => 0, S.T.erase j,
      Function.update (fun i => rename (Sum.map Sum.inl id) (S.R i)) j
        (auxDef_3016 (aux_sym_3989.map Sum.inr) P)⟩, c', ⟨?_, ?_, fun i => ?_⟩,
    ⟨finset_of_mvpoly_lem_3 h_step_31185.1 _, ?_⟩, ?_, Finset.card_erase_lt_of_mem hj⟩
  · change Fintype.card (S.γ ⊕ H.support) ≤ b
    rw [Fintype.card_sum, Fintype.card_coe]
    have := hS.1
    omega
  · rintro (k | k)
    · exact (iff_of_mvpoly_lem_22 Sum.inl_injective).2 (aux_sym_6714 (by omega) (hS.2.1 k))
    · exact mvpoly_lem_83 b
  · by_cases hi : i = j
    · rw [hi]
      simpa using hRb
    · simpa [Function.update_of_ne hi] using
        (iff_of_mvpoly_lem_22 aux_sym_5060).2 (aux_sym_6714 (by omega) (hS.2.2 i))
  · have e : (fun i => (aeval (Sum.elim (fun k => C (c' k)) X) (Function.update
          (fun i => rename (Sum.map Sum.inl id) (S.R i)) j (auxDef_3016 (aux_sym_3989.map Sum.inr) P) i) :
            MvPolynomial σ F)) =
        Function.update (fun i => aeval (Sum.elim (fun k => C (c k)) X) (S.R i)) j
          (aeval (Sum.elim (fun k => C (c' k)) X) (auxDef_3016 (aux_sym_3989.map Sum.inr) P)) := by
      funext i
      by_cases hi : i = j
      · rw [hi, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi, aeval_rename, Sum.elim_comp_map]
        rfl
    change mvpolyFinsetAevalDef_14 (S.T.erase j) (fun i => (aeval (Sum.elim (fun k => C (c' k)) X) (Function.update
      (fun i => rename (Sum.map Sum.inl id) (S.R i)) j (auxDef_3016 (aux_sym_3989.map Sum.inr) P) i) :
        MvPolynomial σ F)) t
    rw [e]
    exact of_mvpoly_finset_lem_5 h_step_31185.2 hj hT' h0 h1
  · rintro (k | m)
    · exact Or.inl ⟨k, rfl⟩
    · exact Or.inr (h_step_34958 m)

theorem aux_lem_10882 : auxDef_11361 := by
  intro G G' hG g σ F _ _ _ S c t hσ hS h_step_31185
  have hb := aux_le_lem_1380 hG g
  have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (g + 1) ^ g ≤ (g + 2) ^ (g + 2) :=
    (Nat.pow_le_pow_left (by omega) g).trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact ⟨fun hE => card_lt_lem_10 S c t (by nlinarith) hS h_step_31185 hE,
    fun r hr => card_le_of_number_field_lem_2 S c t (by nlinarith) hσ hS h_step_31185 hr⟩

end aux_sym_5167.V.aux_sym_7037
