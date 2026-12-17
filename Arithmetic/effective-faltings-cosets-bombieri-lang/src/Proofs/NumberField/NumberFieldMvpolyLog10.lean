module

public import Proofs.General.AuxLemmas1103

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open NumberField Module aux_sym_5167.V.aux_sym_7037

private lemma aux_sym_6714 {σ : Type} {g g' : ℕ} (hg : g ≤ g') {P : MvPolynomial σ ℤ}
    (h : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private lemma aux_lem_7501 {σ F : Type} [CommRing F] {e e' : ℕ} (he : e ≤ e') {t : σ → F}
    (h : aux_sym_6190 e t) : aux_sym_6190 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, aux_sym_6714 he hb, hz⟩

private lemma log_le_lem_338 (F : Type) [Field F] [NumberField F] :
    0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have := Real.log_nonneg h1
  linarith

private lemma le_of_number_field_lem_43 (P : aux_sym_4157.Pair) {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) : 0 ≤ P.logSumDef_13 y := by
  unfold aux_sym_4157.Pair.logSumDef_13
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

private lemma aux_mono_lem_101 (h : auxDef_5887) : Monotone (finsetSumDef_18 h) := by
  intro a b hab
  unfold finsetSumDef_18
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hab))

private lemma aux_lem_6494 {G G' : ℕ → ℕ} (hG : ∀ b, G b ≤ G' b) (h : cardDef_105 G) :
    cardDef_105 G' := by
  intro g K ι _ _ _ a n Y w hcard hind hw htop
  obtain ⟨J, aux_sym_5952, A, hA, hj⟩ := h g K ι a n Y w hcard hind hw htop
  refine ⟨J, aux_sym_5952.trans (hG g), A, hA, fun j => ?_⟩
  obtain ⟨hs, hx, hρ, hinv⟩ := hj j
  exact ⟨hs.trans (hG g), fun i => aux_lem_7501 (hG g) (hx i),
    fun i => aux_sym_6714 (hG g) (hρ i), aux_sym_6714 (hG g) hinv⟩

private lemma aux_lem_29633 {G G' : ℕ → ℕ} (hG : ∀ b, G b ≤ G' b)
    (h : auxDef_7548 G) : auxDef_7548 G' := by
  unfold auxDef_7548 at h ⊢
  intro g k _ _ θ V b hb n m T f w t hθ hg ht hw hf h_step_34892 F _ _ _ x hx hxb
  rcases h g k θ V b hb n m T f hθ hg ht hw hf h_step_34892 F x hx hxb with h1 | h1
  · exact Or.inl (aux_lem_7501 (hG g) h1)
  · refine Or.inr (h1.trans ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG _) (log_le_lem_338 F)

private lemma aux_lem_31242 {G G' : ℕ → ℕ} (hG : ∀ b, G b ≤ G' b)
    (h : AuxNs890.auxDef_13057 G) : AuxNs890.auxDef_13057 G' := by
  unfold AuxNs890.auxDef_13057 AuxNs890.numberFieldFinrankLogDef_42 at h ⊢
  intro g P T m f hb hQ hind F _ _ y hy
  rcases h g P T m f hb hQ hind F y hy with h1 | h1
  · exact Or.inl (aux_lem_7501 (hG g) h1)
  · refine Or.inr (h1.trans (add_le_add ?_ ?_))
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG g) (le_of_number_field_lem_43 P y)
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG _) (log_le_lem_338 F)

theorem aux_lem_28148 : auxDef_7515 := by
  intro aux_sym_446 hcp aux_sym_9897 h_step_13341 h_step_34089 h_step_6044 h_step_44670 h_step_16144 hsmooth h_step_20951 h_step_56079 h_step_35907 aux_sym_6778 aux_sym_2511
    aux_sym_4336 hreg h_step_50505 h_step_53332 hjc hwe h_step_16576 h_step_27722
  refine ⟨h_step_34089 aux_sym_446 (h_step_13341 h_step_56079), fun h => ?_⟩
  obtain ⟨h_step_1313, -, h_step_50540⟩ := hwe
  obtain ⟨-, -, h_step_51375, -, -, -, -, -, h_step_10780, -, -⟩ := h_step_53332 _ h_step_1313
  have h_step_10583 : ∀ b, AuxNs1934.auxDef_13708 b ≤ AuxNs890.auxDef_9936 b := fun b => by
    have := h_step_10780 0 (Nat.zero_le _) b
    rw [pow_zero, Function.iterate_one] at this
    exact this
  let G₀ : ℕ → ℕ := fun b => AuxNs890.auxDef_9936 b + finsetSumDef_18 h b
  have h_step_48755 : aux_sym_8606 G₀ := ⟨fun a b hab => add_le_add (h_step_51375.1 hab) (aux_mono_lem_101 h hab),
    fun b => (h_step_51375.2 b).trans (Nat.le_add_right _ _)⟩
  obtain ⟨-, -, -, h_step_25556, -, -, -, hlift, h_step_40805, -, -⟩ := h_step_53332 G₀ h_step_48755
  have hle : ∀ j, 1 ≤ j → ∀ b, G₀ b ≤ G₀^[j] b := fun j hj b => by
    have := h_step_25556 1 j b b hj le_rfl
    rwa [Function.iterate_one] at this
  have h_step_1251 : ∀ j, 1 ≤ j → AuxNs32.AuxNs263 G₀^[j] := fun j hj =>
    (h_step_50540 _ fun b => (h_step_10583 b).trans ((Nat.le_add_right _ _).trans (hle j hj b))).aux_sym_5867.1
  have h_step_21728 : AuxNs32.AuxNs263 G₀ :=
    (h_step_50540 _ fun b => (h_step_10583 b).trans (Nat.le_add_right _ _)).aux_sym_5867.1
  have h_step_50677 : Lift G₀ G₀^[99] := ⟨h_step_48755, fun _ => le_rfl⟩
  have h_step_50046 : Lift G₀^[99] G₀^[99 ^ 2] := by
    have := hlift 1 2 (by norm_num)
    rwa [pow_one] at this
  have h_step_15931 : Lift G₀^[99 ^ 2] G₀^[99 ^ 3] := hlift 2 3 (by norm_num)
  have hres : cardDef_105 G₀^[99 ^ 2] :=
    h_step_16144 h_step_35907 aux_sym_446 h _ _ h_step_50046 (fun b => (Nat.le_add_left _ _).trans (hle 99 (by norm_num) b))
      (h_step_1251 99 (by norm_num)) (h_step_16576 _ _ h_step_50677 h_step_21728) (h_step_44670 _ _ h_step_50677)
      (h_step_6044 aux_sym_446 _ _ h_step_50677)
  have hlv : AuxNs890.auxDef_13057 G₀^[99 ^ 2] :=
    aux_lem_31242 (fun b => (Nat.le_add_right _ _).trans (hle _ (by norm_num) b)) h_step_27722.2.2.1
  have hbl : auxDef_7548 G₀^[99 ^ 3] :=
    h_step_20951 aux_sym_6778 aux_sym_2511 aux_sym_4336 hsmooth hreg h_step_50505 _ _ h_step_15931 (h_step_1251 _ (by norm_num)) hres hlv
  have hcomp : Computable G₀ := Primrec.nat_add.to_comp.comp h_step_27722.1 (aux_sym_9897 hcp h)
  exact ⟨hjc G₀ hcomp, aux_lem_6494 (fun b => h_step_40805 2 (by norm_num) b) hres,
    aux_lem_29633 (fun b => h_step_40805 3 (by norm_num) b) hbl⟩

end aux_sym_5167.V.aux_sym_956
