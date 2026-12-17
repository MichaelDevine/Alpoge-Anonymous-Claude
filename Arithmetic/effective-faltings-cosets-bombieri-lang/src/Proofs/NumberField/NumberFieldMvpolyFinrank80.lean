module
public import Proofs.NumberField.NumberFieldPlaceMvpoly90

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

private lemma aux_sym_6714 {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g')
    (hp : aux_sym_388 g p) :
    aux_sym_388 g' p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma aux_lem_7501 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : aux_sym_6190 e t) : aux_sym_6190 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, aux_sym_6714 h hb, hz⟩

private lemma aux_sym_3880 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : AuxNs6360 g w x) : AuxNs6360 g' w x := by
  obtain ⟨a, b, ha, hb, aux_sym_8036, he⟩ := hx
  exact ⟨a, b, aux_sym_6714 h ha, aux_sym_6714 h hb, aux_sym_8036, he⟩

private lemma aux_sym_8916 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {m k N : ℕ}
    {f : Fin N → P.K} (h : g ≤ g') (hf : auxDef_12992 g P T m k f) : auxDef_12992 g' P T m k f := by
  obtain ⟨⟨hM, hind, halg, hg⟩, hs, hq⟩ := hf
  exact ⟨⟨hM.trans h, hind, fun b => aux_lem_7501 h (halg b),
    fun j => aux_sym_6714 h (hg j)⟩, hs.trans h,
    fun i => aux_sym_3880 h (hq i)⟩

private lemma aux_sym_5828 {g g' : ℕ} {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (h : g ≤ g')
    (hf : AuxNs3507 g P m k f) : AuxNs3507 g' P m k f := by
  obtain ⟨t, ht, u, hu, hfr⟩ := hf
  exact ⟨t, ht.trans h, u, fun l => aux_sym_3880 h (hu l), hfr⟩

private lemma aux_le_lem_8358 (b : ℕ) : b + 2 * (b + 1) ^ 2 ≤ (b + 2) ^ (b + 2) := by
  rcases b with _ | b
  · norm_num
  · have h3 : (b + 1 + 2) ^ 3 ≤ (b + 1 + 2) ^ (b + 1 + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    refine le_trans ?_ h3
    ring_nf
    nlinarith

private lemma eq_zero_of_number_field_lem_9 {P : Pair} (hP : ∃ j, P.g j = 1) {F : Type} [Field F]
    [NumberField F]
    (y : Fin (P.M + 1) → F) : P.logSumDef_13 y = 0 := by
  obtain ⟨j, hj⟩ := hP
  have aux_sym_8921 : P.deg j = 0 := by
    have h1 := P.homogeneous j
    rw [hj] at h1
    exact h1.inj_right (isHomogeneous_one _ _) one_ne_zero
  unfold Pair.logSumDef_13
  refine div_eq_zero_iff.2 (Or.inl (finsum_eq_zero_of_forall_eq_zero fun v => ?_))
  have : IsEmpty (∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j) := by
    refine ⟨fun aux_sym_6589 => ?_⟩
    obtain ⟨b, hb⟩ := aux_sym_6589 j
    rw [hj, aux_sym_8921] at hb
    simp at hb
  exact finsum_of_isEmpty _

theorem aux_lem_14774 : AuxNs4570 := by
  intro hreg G G' hGG' hL g P T m f h_step_43326 hR hind F _ _ y hy
  obtain ⟨⟨hmono, aux_sym_5406⟩, aux_sym_6565⟩ := hGG'
  have aux_sym_2965 : ∀ b, b + 2 * (b + 1) ^ 2 ≤ G b := fun b => (aux_le_lem_8358 b).trans (aux_sym_5406 b)
  have aux_sym_8526 : id ≤ G := fun b => le_trans (Nat.le_add_right _ _) (aux_sym_2965 b)
  have h_step_35702 : ∀ b, G (G b) ≤ G' b := fun b =>
    le_trans (Function.monotone_iterate_of_id_le aux_sym_8526 (show 2 ≤ 99 by norm_num) b) (aux_sym_6565 b)
  have hM : P.M ≤ g := le_trans (Nat.le_add_right _ _) h_step_43326.1.1
  have hg' : ∀ d, g + 2 * (P.M + 1) ^ 2 + d ≤ G (g + d) := fun d => by
    have : (P.M + 1) ^ 2 ≤ (g + d + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have := aux_sym_2965 (g + d)
    omega
  have h_step_34781 := aux_sym_5828 (show 2 * (P.M + 1) ^ 2 ≤ g + 2 * (P.M + 1) ^ 2 by omega)
    (hreg P m 0 _ f hR)
  have h_step_49776 := aux_sym_8916 (show g ≤ g + 2 * (P.M + 1) ^ 2 by omega) h_step_43326
  rcases hL _ P T m f h_step_49776 h_step_34781 hind F y hy with hE | hH
  · exact Or.inl (aux_lem_7501 (le_trans (hmono (by simpa using hg' 0)) (h_step_35702 g)) hE)
  · right
    beta_reduce at hH ⊢
    rw [eq_zero_of_number_field_lem_9 hR.1] at hH
    rw [eq_zero_of_number_field_lem_9 hR.1]
    have h_step_14704 : 0 ≤ Real.log |(discr F : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    have hc : (G (g + 2 * (P.M + 1) ^ 2 + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast (hmono (hg' _)).trans (h_step_35702 _)
    simp only [Nat.cast_zero, mul_zero, zero_add] at hH ⊢
    exact hH.trans (mul_le_mul_of_nonneg_right hc (by linarith))

end aux_sym_5167.AuxNs890
