module
public import Proofs.WittSubspace.PolynomialRingsNs1904PolynomialRingsNs958
public import Proofs.WittSubspace.PolynomialRingsNs260IdealMemMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904
open MvPolynomial Arithmetic2.V.EffectiveForm Fintype

variable {g M s : ℕ} (T : PolynomialRingsNs1592 g M) (f : Fin s → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)
  (Δ : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)
  (hf : ∀ j, ∃ d, (f j).IsWeightedHomogeneous T.cone.mvpolyPolyIdealDef d)
  (hq : ∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f))
  (h_mem_hyp_2504 : ∀ α i, T.cone.eqn α i ∈ Set.range f)
  (hΔ : ∀ α, ∃ n : ℕ, n ≠ 0 ∧ T.cone.Δ α = n • Δ α)
  (h_step_hyp_22058 : ∀ α, (Matrix.of fun i j : T.cone.bound α =>
    pderiv (j : T.cone.θ ⊕ T.cone.η) (T.cone.eqn α i)).det ∣ Δ α)
  (h_mem_hyp_2074 : ∀ α j, Δ α * f j ∈ Ideal.span (Set.range (T.cone.eqn α)))

def wittSubspaceDef_504 : Cone :=
  { T.cone with
    I := Ideal.span (Set.range f)
    IsMatrixLinearIffPred80 := fun G hG m => Arithmetic2.PolynomialRingsNs260.ideal_mem_of_mvpoly_poly_lem_78 _ f hf hG m
    integral := hq
    abs_mem_lem_180 := fun α i => Ideal.subset_span (h_mem_hyp_2504 α i)
    Δ := Δ
    weighted_homog_exists_fld := fun α => by
      obtain ⟨n, hn, h⟩ := hΔ α
      obtain ⟨m, hm⟩ := T.cone.weighted_homog_exists_fld α
      refine ⟨m, fun d hd => hm ?_⟩
      rw [h, MvPolynomial.coeff_smul, nsmul_eq_mul]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hn) hd
    matrix_det_dvd_fld := h_step_hyp_22058
    span := fun α G hG => by
      have h := h_mem_hyp_2074 α
      induction hG using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        exact h j
      | zero => simp
      | add x y _ _ hx hy =>
        rw [mul_add]
        exact add_mem hx hy
      | smul a x _ hx =>
        rw [smul_eq_mul, mul_left_comm]
        exact Ideal.mul_mem_left _ a hx }

theorem witt_subspace_prop_lem_492 (hI : ∀ j, f j ∈ T.cone.I) :
    (wittSubspaceDef_504 T f Δ hf hq h_mem_hyp_2504 hΔ h_step_hyp_22058 h_mem_hyp_2074).CoreArithmeticNs218 g M := by
  obtain ⟨hk, val_fld_4770, val_fld_2292, value, c, hc, h_eq_hyp_6764⟩ := T.witt_subspace_eq_lem_18
  refine ⟨hk, val_fld_4770, val_fld_2292, value, c, hc, fun τ hτ => ?_⟩
  obtain ⟨h₁, ⟨α, hα⟩, h₃, h₄⟩ := h_eq_hyp_6764 τ hτ
  have hle : Ideal.span (Set.range f) ≤ T.cone.I := Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hI j)
  refine ⟨fun G hG => h₁ G (hle hG), ⟨α, fun h₀ => hα ?_⟩, h₃, h₄⟩
  obtain ⟨n, -, he⟩ := hΔ α
  rw [he, map_nsmul]
  exact (congrArg (n • ·) h₀).trans (smul_zero n)

private theorem coeff_tot_deg_le_of_mvpoly_poly_lem_4 {σ : Type} {s : ℕ} (k : ℕ) {P : MvPolynomial σ ℤ} (h : Bounded2 s P) :
    P.totalDegree ≤ 2 ^ (s + k) ∧ ∀ a, |P.coeff a| ≤ ((2 ^ (s + k) : ℕ) : ℤ) := by
  have h₂ : 2 ^ s ≤ 2 ^ (s + k) := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
  refine ⟨h.1.trans (Nat.lt_two_pow_self.le.trans h₂), fun a => ?_⟩
  have hc : (P.coeff a).natAbs ≤ 2 ^ s := by
    by_cases ha : a ∈ P.support
    · exact (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha).trans h.2
    · rw [notMem_support_iff.mp ha, Int.natAbs_zero]
      exact Nat.zero_le _
  rw [Int.abs_eq_natAbs]
  exact_mod_cast hc.trans h₂

theorem witt_subspace_prop_of_mvpoly_poly_lem_28 (h : PolynomialRingsBoundsNs2 T s) (hfb : ∀ j, Bounded2 s (f j)) (h_step_hyp_30862 : ∀ α, Bounded2 s (Δ α))
    (hqb : ∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧ PolynomialRingsNs1488 s q ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f)) :
    (wittSubspaceDef_504 T f Δ hf hq h_mem_hyp_2504 hΔ h_step_hyp_22058 h_mem_hyp_2074).AbelianHeightsNs38 (2 ^ (s + abelianHeightsDef_282 g)) := by
  choose q hqm h_step_hyp_45578 h_mem_hyp_2904 using hqb
  have hsS : s ≤ 2 ^ (s + abelianHeightsDef_282 g) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _))
  have hframe : card (CoreArithmeticNs3768 g M) ≤ card (Frame g M) := by
    rw [card_fun]
    exact Nat.le_self_pow (by simp) _
  have h_step_hyp_33556 := h.level
  obtain ⟨τ, _, y, hy, -, hι, -⟩ := h.sized
  rw [card_sum, card_sum] at hι
  have hθ : card T.cone.θ ≤ s := by
    rw [card_congr T.val_fld_4770]
    omega
  have hΦ : card T.cone.Φ ≤ s := by
    rw [card_congr T.val_fld_2292]
    omega
  refine ⟨Finset.univ.image f, q, ?_, ?_, ?_, fun y => ⟨hqm y, h_mem_hyp_2904 y, (h_step_hyp_45578 y).1.trans hsS,
    fun k => coeff_tot_deg_le_of_mvpoly_poly_lem_4 _ ((h_step_hyp_45578 y).2 k)⟩, hθ.trans hsS, (by omega : card T.cone.η ≤ s).trans hsS,
    hΦ.trans hsS, h.matrix_linear_le_lem_2140.2.2.2.1.trans hsS, fun y => (h.weight y).trans hsS, ?_,
    fun f => coeff_tot_deg_le_of_mvpoly_poly_lem_4 _ (h.forms.1 f), fun α => coeff_tot_deg_le_of_mvpoly_poly_lem_4 _ (h_step_hyp_30862 α), fun α i => ?_⟩
  · show Ideal.span ((Finset.univ.image f : Finset _) : Set (MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)) =
      Ideal.span (Set.range f)
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  · exact Finset.card_image_le.trans ((Finset.card_univ.trans (card_fin s)).le.trans hsS)
  · intro G hG
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hG
    exact coeff_tot_deg_le_of_mvpoly_poly_lem_4 _ (hfb j)
  · change T.cone.k₁ ≤ _
    rw [T.k₁_eq]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _))
  · obtain ⟨j, hj⟩ := h_mem_hyp_2504 α i
    have hb := coeff_tot_deg_le_of_mvpoly_poly_lem_4 (abelianHeightsDef_282 g) (hfb j)
    rw [hj] at hb
    exact hb

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
