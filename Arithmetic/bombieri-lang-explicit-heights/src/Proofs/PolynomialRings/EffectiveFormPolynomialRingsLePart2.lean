module
public import Proofs.WittSubspace.EffectiveFormCardLePred42
public import Proofs.PolynomialRings.PolynomialRingsCharZeroNCharZeroDerivEqMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm
open AbcStatement MvPolynomial PolynomialRingsCharZeroNs
private theorem polynomial_rings_le_lem_274 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    3 * (g + 2) ^ (g + 2) ≤ G' g := by
  have hle : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (h.1.2 b))
  have h2 : G (G g) ≤ G' g :=
    (h.1.1.monotone_iterate_of_le_map (hle g) (by norm_num : 2 ≤ 99)).trans (h.2 g)
  have hA : (g + 2) ^ (g + 2) ≤ G g := h.1.2 g
  have hB : (G g + 2) ^ 2 ≤ G (G g) :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (h.1.2 (G g))
  nlinarith

private theorem card_supp_le_of_mvpoly_poly_lem_30 {τ R : Type} [Fintype τ] [CommSemiring R] {P : MvPolynomial τ R}
    {g : ℕ} (h : P.totalDegree ≤ g) : P.support.card ≤ (g + 1) ^ Fintype.card τ := by
  classical
  let e : (τ → Fin (g + 1)) → τ →₀ ℕ := fun α => Finsupp.equivFunOnFinite.symm fun s => α s
  calc P.support.card ≤ (Finset.univ.image e).card := Finset.card_le_card fun m hm =>
        Finset.mem_image.2 ⟨fun s => ⟨m s, Nat.lt_succ_of_le
          ((supp_le_lem_6 m s).trans ((le_totalDegree hm).trans h))⟩,
          Finset.mem_univ _, by ext s; simp [e]⟩
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = (g + 1) ^ Fintype.card τ := by simp

private theorem mvpoly_poly_eq_lem_38 {τ σ F : Type} [Field F] (f : τ → σ) (m : τ →₀ ℕ) (a : F) :
    C a * (aeval (fun s => X (f s)) (monomial m (1 : ℤ)) : MvPolynomial σ F) =
      rename f (monomial m a) := by
  rw [aeval_monomial, map_one, one_mul, rename_monomial, monomial_eq, Finsupp.prod_mapDomain_index
    (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

private theorem card_exists_lem_34 {σ F : Type} [Fintype σ] [Field F] [CharZero F]
    (S : MatrixLinearStateNs σ) (c : S.γ → F) (t : σ → F) {g b : ℕ} (hb : g + 2 * (g * g) ≤ b)
    (hS : S.PolynomialRingsNs10 g) (h_le_hyp_8720 : S.ArtinGaloisNs1958 c t) (hE : Exceptional g (S.ncard_supp_eq_zero_of_lin_indep_lem c t)) :
    ∃ (S' : MatrixLinearStateNs σ) (c' : S'.γ → F), S'.PolynomialRingsNs10 b ∧ S'.ArtinGaloisNs1958 c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
      (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card) := by
  classical
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_24646⟩ := hE
  have hinj : Function.Injective (Sum.map (Subtype.val : S.U → S.γ) (Subtype.val : S.T → σ)) :=
    Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩
  set K := rename (Sum.map (Subtype.val : S.U → S.γ) (Subtype.val : S.T → σ)) H with h_step_hyp_26958
  have hK : Bounded2 g K := (polynomial_rings_iff_of_mvpoly_poly_lem_74 hinj).2 h_step_hyp_60686
  have hK0 : K ≠ 0 := fun h => h_ne_zero_hyp_280 (rename_injective _ hinj (h.trans (map_zero _).symm))
  have h_val_ne_zero_hyp_18 : aeval (Sum.elim c t) K = 0 := by
    rw [h_step_hyp_26958, aeval_rename, Sum.elim_comp_map]
    exact h_step_hyp_24646
  have hKU : ∀ u ∉ S.U, pderiv (Sum.inl u) K = 0 := fun u hu => deriv_eq_zero_of_mvpoly_poly_lem_60
    (by rintro (a | a) h; exacts [hu (Sum.inl_injective h ▸ a.2), Sum.inr_ne_inl h]) H
  have h_abs_le_hyp_20 : ∀ l ∉ S.T, pderiv (Sum.inr l) K = 0 := fun l hl => deriv_eq_zero_of_mvpoly_poly_lem_60
    (by rintro (a | a) h; exacts [Sum.inl_ne_inr h, hl (Sum.inr_injective h ▸ a.2)]) H
  have h_step_hyp_6242 : ∀ ℓ : List (S.γ ⊕ σ), mvpolyPolyDerivDef_20 ℓ K ≠ 0 → Bounded2 (g + g * g) (mvpolyPolyDerivDef_20 ℓ K) :=
    fun ℓ h => witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.add_le_add_left (Nat.mul_le_mul_left _
      ((tot_deg_le_of_mvpoly_poly_lem_120 h).trans hK.1)) _) (polynomial_rings_prop_of_mvpoly_poly_lem_1002 hK hK.1 ℓ)
  by_cases hμ : (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F) = 0
  ·
    obtain ⟨ℓ, h_step_hyp_23164, h_step_hyp_43328⟩ := deriv_ne_zero_of_mvpoly_poly_lem_22 hK0
    have h_ne_zero_hyp_400 : ((mvpolyPolyDerivDef_20 (ℓ.map Sum.inr) K).vars : Set (S.γ ⊕ σ)) ⊆ Set.range Sum.inl := by
      rintro (u | s) core_arithmetic_eq_lem_15176
      · exact ⟨u, rfl⟩
      · exact absurd (h_step_hyp_43328 s) (deriv_ne_zero_of_mvpoly_poly_lem_12 (Finset.mem_coe.1 core_arithmetic_eq_lem_15176))
    obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range _ Sum.inl Sum.inl_injective h_ne_zero_hyp_400
    have hqb : Bounded2 (g + g * g) q :=
      (polynomial_rings_iff_of_mvpoly_poly_lem_74 Sum.inl_injective).1 (hq ▸ h_step_hyp_6242 _ h_step_hyp_23164)
    have h_nat_deg_hyp_38 : q.totalDegree ≤ g := by
      rw [← tot_deg_eq_of_mvpoly_poly_lem_48 Sum.inl_injective, hq]
      exact (tot_deg_le_of_mvpoly_poly_lem_270 _ _).trans hK.1
    have polynomial_rings_eq_lem_1442 : q ≠ 0 := by
      rintro rfl
      rw [map_zero] at hq
      exact h_step_hyp_23164 hq.symm
    have h_mem_hyp_3974 : ∀ u ∉ S.U, pderiv u q = 0 := fun u hu => rename_injective _ Sum.inl_injective (by
      rw [← pderiv_rename Sum.inl_injective, hq, deriv_eq_of_mvpoly_poly_lem_114, hKU u hu, mvpoly_poly_deriv_eq_zero_lem_44,
        map_zero])
    have hqz : aeval c q = 0 := by
      have : aeval (Sum.elim c t) (mvpolyPolyDerivDef_20 (ℓ.map Sum.inr) K) = 0 := by
        rw [← mvpoly_poly_eq_lem_1934, mvpoly_poly_eq_lem_520, hμ, mvpoly_poly_deriv_eq_zero_lem_44, map_zero]
      rwa [← hq, aeval_rename, Sum.elim_comp_inl] at this
    obtain ⟨h_step_hyp_32122, a, ha, h_step_hyp_40120⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_76 polynomial_rings_eq_lem_1442
    obtain ⟨val_fld_2370, u, hu, hU', h0, h1⟩ := deriv_exists_of_mvpoly_poly_lem_14 h_mem_hyp_3974 hqz (ℓ := h_step_hyp_32122) (by
      rw [h_step_hyp_40120, aeval_C]
      simpa using ha)
    have h_ne_zero_hyp_604 : mvpolyPolyDerivDef_20 val_fld_2370 q ≠ 0 := by
      intro h
      rw [h, map_zero, map_zero] at h1
      exact h1 rfl
    have hQb : Bounded2 b (mvpolyPolyDerivDef_20 val_fld_2370 q) := witt_subspace_prop_of_mvpoly_poly_lem_190 (by
      have := Nat.mul_le_mul_left g ((tot_deg_le_of_mvpoly_poly_lem_120 h_ne_zero_hyp_604).trans h_nat_deg_hyp_38)
      omega) (polynomial_rings_prop_of_mvpoly_poly_lem_1002 hqb h_nat_deg_hyp_38 val_fld_2370)
    refine ⟨⟨S.γ, S.U.erase u, Function.update S.H u (mvpolyPolyDerivDef_20 val_fld_2370 q), S.T, S.R⟩, c,
      ⟨hS.1.trans (by omega), fun i => ?_, fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (hS.2.2 i)⟩,
      ⟨polynomial_rings_prop_of_mvpoly_poly_lem_382 h_le_hyp_8720.1 hu hU' h0 h1, h_le_hyp_8720.2⟩, fun j' => ⟨j', rfl⟩,
      Or.inr ⟨rfl, Finset.card_erase_lt_of_mem hu⟩⟩
    by_cases hi : i = u
    · rw [hi]
      simpa using hQb
    · simpa [Function.update_of_ne hi] using witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (hS.2.1 i)
  ·
    obtain ⟨ℓ, a, ha, hℓ⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_76 hμ
    have h_step_hyp_19450 : ∀ l ∉ S.T,
        pderiv l (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F) = 0 :=
      fun l hl => by rw [← mvpoly_poly_deriv_eq_lem_226, h_abs_le_hyp_20 l hl, map_zero]
    have h_step_hyp_42264 : aeval t (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F) = 0 := by
      rw [mvpoly_poly_eq_lem_1934, h_val_ne_zero_hyp_18]
    have zmodDef_48 : aeval t (mvpolyPolyDerivDef_20 ℓ
        (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F)) ≠ 0 := by
      rw [hℓ, aeval_C]
      exact ha
    obtain ⟨val_fld_2370, j, hj, hT', h0, h1⟩ := deriv_exists_of_mvpoly_poly_lem_14 h_step_hyp_19450 h_step_hyp_42264 zmodDef_48
    rw [← mvpoly_poly_eq_lem_520] at hT' h0 h1
    have h_step_hyp_14068 : mvpolyPolyDerivDef_20 (val_fld_2370.map Sum.inr) K ≠ 0 := by
      intro h
      rw [h, map_zero, map_zero, map_zero] at h1
      exact h1 rfl
    refine ⟨⟨S.γ, S.U, S.H, S.T.erase j, Function.update S.R j (mvpolyPolyDerivDef_20 (val_fld_2370.map Sum.inr) K)⟩,
      c, ⟨hS.1.trans (by omega), fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (hS.2.1 i), fun i => ?_⟩,
      ⟨h_le_hyp_8720.1, ?_⟩, fun j' => ⟨j', rfl⟩, Or.inl (Finset.card_erase_lt_of_mem hj)⟩
    · by_cases hi : i = j
      · rw [hi]
        simpa using witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (h_step_hyp_6242 _ h_step_hyp_14068)
      · simpa [Function.update_of_ne hi] using witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (hS.2.2 i)
    · have e : (fun i => (aeval (Sum.elim (fun k => C (c k)) X)
            (Function.update S.R j (mvpolyPolyDerivDef_20 (val_fld_2370.map Sum.inr) K) i) : MvPolynomial σ F)) =
          Function.update (fun i => aeval (Sum.elim (fun k => C (c k)) X) (S.R i)) j
            (aeval (Sum.elim (fun k => C (c k)) X) (mvpolyPolyDerivDef_20 (val_fld_2370.map Sum.inr) K)) := by
        funext i
        by_cases hi : i = j
        · rw [hi, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]
      change IsMvpolyPolyPropPred238 (S.T.erase j) (fun i => (aeval (Sum.elim (fun k => C (c k)) X)
        (Function.update S.R j (mvpolyPolyDerivDef_20 (val_fld_2370.map Sum.inr) K) i) : MvPolynomial σ F)) t
      rw [e]
      exact polynomial_rings_prop_of_mvpoly_poly_lem_382 h_le_hyp_8720.2 hj hT' h0 h1

private theorem card_exists_lem_22 {σ F : Type} [Fintype σ] [Field F] [NumberField F]
    (S : MatrixLinearStateNs σ) (c : S.γ → F) (t : σ → F) {g b : ℕ}
    (hb : (g + 1) ^ g + g + 1 + (g + 1) * (g + 1) ≤ b) (hσ : Fintype.card σ ≤ g)
    (hS : S.PolynomialRingsNs10 g) (h_le_hyp_8720 : S.ArtinGaloisNs1958 c t) {r : ℝ} (hr : IsMvpolyPolyExistsPred246 g r fun i : S.T => t i) :
    ∃ (S' : MatrixLinearStateNs σ) (c' : S'.γ → F), S'.PolynomialRingsNs10 b ∧ S'.ArtinGaloisNs1958 c' t ∧
      (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card := by
  classical
  obtain ⟨H, h_ne_zero_hyp_280, h_tot_deg_hyp_2, h_step_hyp_39580, h_step_hyp_24646⟩ := hr
  have hT : Fintype.card S.T ≤ g := (Fintype.card_coe S.T ▸ Finset.card_le_univ S.T).trans hσ
  have hcard : H.support.card ≤ (g + 1) ^ g :=
    (card_supp_le_of_mvpoly_poly_lem_30 h_tot_deg_hyp_2).trans (Nat.pow_le_pow_right (by omega) hT)
  let c' : S.γ ⊕ H.support → F := Sum.elim c fun m => H.coeff m
  let P : MvPolynomial ((S.γ ⊕ H.support) ⊕ σ) ℤ := ∑ m : H.support,
    X (Sum.inl (Sum.inr m)) * rename (Sum.inr ∘ Subtype.val) (monomial (m : S.T →₀ ℕ) (1 : ℤ))
  have hPdeg : P.totalDegree ≤ g + 1 := by
    refine totalDegree_finsetSum_le fun m _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ?_) 1
    rw [totalDegree_monomial _ one_ne_zero]
    exact (le_totalDegree m.2).trans h_tot_deg_hyp_2
  have hPb : Bounded2 ((g + 1) ^ g + g + 1) P := by
    refine ⟨hPdeg.trans (by omega), (sum_le_of_mvpoly_poly_lem_10 _ _).trans ?_⟩
    have h1 : ∀ m : H.support, mvpolyPolySuppDef_64 (X (Sum.inl (Sum.inr m)) *
        rename (Sum.inr ∘ Subtype.val) (monomial (m : S.T →₀ ℕ) (1 : ℤ)) :
          MvPolynomial ((S.γ ⊕ H.support) ⊕ σ) ℤ) = 1 := fun m => by
      rw [rename_monomial, X, monomial_mul_monomial, one_mul, mvpoly_poly_deriv_eq_lem_234]
    simp only [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_coe]
    exact (hcard.trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hPc : (aeval (Sum.elim (fun k => C (c' k)) X) P : MvPolynomial σ F) =
      rename Subtype.val H := by
    conv_rhs => rw [H.as_sum, map_sum, ← Finset.sum_coe_sort H.support]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, aeval_X, aeval_rename, ← mvpoly_poly_eq_lem_38]
    rfl
  have hμ0 : rename Subtype.val H ≠ 0 := fun h =>
    h_ne_zero_hyp_280 (rename_injective _ Subtype.val_injective (h.trans (map_zero _).symm))
  have h_step_hyp_42264 : aeval t (rename Subtype.val H) = 0 := by
    rw [aeval_rename]
    exact h_step_hyp_24646
  have h_step_hyp_19450 : ∀ l ∉ S.T, pderiv l (rename Subtype.val H) = 0 := fun l hl =>
    deriv_eq_zero_of_mvpoly_poly_lem_60 (f := (Subtype.val : S.T → σ)) (k := l)
      (fun s h => hl (h ▸ s.2)) H
  obtain ⟨ℓ, a, ha, hℓ⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_76 hμ0
  have zmodDef_48 : aeval t (mvpolyPolyDerivDef_20 ℓ (rename Subtype.val H)) ≠ 0 := by
    rw [hℓ, aeval_C]
    exact ha
  obtain ⟨val_fld_2370, j, hj, hT', h0, h1⟩ := deriv_exists_of_mvpoly_poly_lem_14 h_step_hyp_19450 h_step_hyp_42264 zmodDef_48
  rw [← hPc, ← mvpoly_poly_eq_lem_520] at hT' h0 h1
  have h_step_hyp_14068 : mvpolyPolyDerivDef_20 (val_fld_2370.map Sum.inr) P ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero, map_zero] at h1
    exact h1 rfl
  have hRb : Bounded2 b (mvpolyPolyDerivDef_20 (val_fld_2370.map Sum.inr) P) := witt_subspace_prop_of_mvpoly_poly_lem_190 (by
    have := Nat.mul_le_mul_left (g + 1) ((tot_deg_le_of_mvpoly_poly_lem_120 h_step_hyp_14068).trans hPdeg)
    omega) (polynomial_rings_prop_of_mvpoly_poly_lem_1002 hPb hPdeg _)
  have mvpoly_poly_coeff_eq_lem_106 : Function.Injective (Sum.map (Sum.inl : S.γ → S.γ ⊕ H.support) (id : σ → σ)) :=
    Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩
  refine ⟨⟨S.γ ⊕ H.support, S.U.disjSum Finset.univ,
      Sum.elim (fun k => rename Sum.inl (S.H k)) fun _ => 0, S.T.erase j,
      Function.update (fun i => rename (Sum.map Sum.inl id) (S.R i)) j
        (mvpolyPolyDerivDef_20 (val_fld_2370.map Sum.inr) P)⟩, c', ⟨?_, ?_, fun i => ?_⟩,
    ⟨polynomial_rings_eq_of_mvpoly_poly_lem_872 h_le_hyp_8720.1 _, ?_⟩, ?_, Finset.card_erase_lt_of_mem hj⟩
  · change Fintype.card (S.γ ⊕ H.support) ≤ b
    rw [Fintype.card_sum, Fintype.card_coe]
    have := hS.1
    omega
  · rintro (k | k)
    · exact (polynomial_rings_iff_of_mvpoly_poly_lem_74 Sum.inl_injective).2 (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (hS.2.1 k))
    · exact mvpoly_poly_le_lem_90 b
  · by_cases hi : i = j
    · rw [hi]
      simpa using hRb
    · simpa [Function.update_of_ne hi] using
        (polynomial_rings_iff_of_mvpoly_poly_lem_74 mvpoly_poly_coeff_eq_lem_106).2 (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (hS.2.2 i))
  · have e : (fun i => (aeval (Sum.elim (fun k => C (c' k)) X) (Function.update
          (fun i => rename (Sum.map Sum.inl id) (S.R i)) j (mvpolyPolyDerivDef_20 (val_fld_2370.map Sum.inr) P) i) :
            MvPolynomial σ F)) =
        Function.update (fun i => aeval (Sum.elim (fun k => C (c k)) X) (S.R i)) j
          (aeval (Sum.elim (fun k => C (c' k)) X) (mvpolyPolyDerivDef_20 (val_fld_2370.map Sum.inr) P)) := by
      funext i
      by_cases hi : i = j
      · rw [hi, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi, aeval_rename, Sum.elim_comp_map]
        rfl
    change IsMvpolyPolyPropPred238 (S.T.erase j) (fun i => (aeval (Sum.elim (fun k => C (c' k)) X) (Function.update
      (fun i => rename (Sum.map Sum.inl id) (S.R i)) j (mvpolyPolyDerivDef_20 (val_fld_2370.map Sum.inr) P) i) :
        MvPolynomial σ F)) t
    rw [e]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_382 h_le_hyp_8720.2 hj hT' h0 h1
  · rintro (k | m)
    · exact Or.inl ⟨k, rfl⟩
    · exact Or.inr (h_step_hyp_39580 m)

theorem abelian_heights_eq_lem_1068 : IsWittSubspaceEqPred1272 := by
  intro G G' hG g σ F _ _ _ S c t hσ hS h_le_hyp_8720
  have hb := polynomial_rings_le_lem_274 hG g
  have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (g + 1) ^ g ≤ (g + 2) ^ (g + 2) :=
    (Nat.pow_le_pow_left (by omega) g).trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact ⟨fun hE => card_exists_lem_34 S c t (by nlinarith) hS h_le_hyp_8720 hE,
    fun r hr => card_exists_lem_22 S c t (by nlinarith) hσ hS h_le_hyp_8720 hr⟩

end Arithmetic2.V.EffectiveForm
