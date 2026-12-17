import Proofs.Polynomial.PolyLaurentRingHom

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

variable {k d : ℕ} {κ : ℂ}

theorem eq_of_complex_lem_837 (κ : ℂ) (u : AuxNs1909 k d) : aux_decl_332 (u.aux_sym_226 κ).2 = (aux_decl_332 u.2).scaleRoots (κ ^ k) := by
  ext n
  rw [coeff_scaleRoots, poly_eq_of_complex_lem_7]
  simp only [aux_decl_332, AuxNs1909.aux_sym_226, coeff_add, finsetSum_coeff, coeff_C_mul_X_pow, coeff_X_pow, add_mul, Finset.sum_mul]
  refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun i _ => ?_) <;> split_ifs with h
  · simp [h]
  · simp
  · rw [h, pow_mul, mul_comm]
  · simp

theorem aux_sym_4900 (κ : ℂ) (u : AuxNs1909 k d) (T : ℂ) (hk : 0 < k) :
    (u.aux_sym_226 κ).F (κ ^ k * T) = (u.F T).scaleRoots (κ ^ (k + 1)) := by
  ext n
  rw [coeff_scaleRoots, poly_eq_of_complex_lem_6 hk]
  simp only [AuxNs1909.F, AuxNs1909.aux_sym_226, coeff_add, coeff_sub, finsetSum_coeff, coeff_C_mul_X_pow, coeff_X_pow, coeff_C,
    add_mul, sub_mul, Finset.sum_mul]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (Finset.sum_congr rfl fun p _ => ?_) <;> split_ifs with h
  · simp [h]
  · simp
  · rw [h, Nat.sub_zero]
    ring
  · simp
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le p.2.le
    obtain ⟨e', aux_sym_7719⟩ := Nat.exists_eq_add_of_le p.1.2.2.le
    have hsub : k - p.1.2 = e' := by omega
    have aux_sym_4200 : (k + 1) * e' = e + k * p.1.1 := by nlinarith
    rw [h, hsub, Nat.sub_eq_of_eq_add' he, ← pow_mul, aux_sym_4200]
    ring
  · simp

theorem iff_of_poly_complex_lem_4 {p : ℂ[X]} {c : ℂ} (hc : c ≠ 0) : (p.scaleRoots c).Separable ↔ p.Separable := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [zero_scaleRoots]
  · rw [← nodup_roots_iff_of_splits hp (IsAlgClosed.splits p),
      ← nodup_roots_iff_of_splits (scaleRoots_ne_zero hp c) (IsAlgClosed.splits _), roots_scaleRoots p hc.isUnit,
      Multiset.nodup_map_iff_of_injective (mul_right_injective₀ hc)]

private theorem dist_norm_of_complex_lem (hκ : κ ≠ 0) (hk : 0 < k) (u : AuxNs1909 k d) (β : ℂ) (r : ℝ) :
    Nat.card (ConnectedComponents ((u.aux_sym_226 κ).aux_sym_5632 (ball (κ ^ k * β) (‖κ ^ k‖ * r) \ {κ ^ k * β}))) =
      Nat.card (ConnectedComponents (u.aux_sym_5632 (ball β r \ {β}))) := by
  have hk₁ := pow_ne_zero k hκ
  have hk₂ := pow_ne_zero (k + 1) hκ
  have e : u.aux_sym_5632 (ball β r \ {β}) ≃ₜ (u.aux_sym_226 κ).aux_sym_5632 (ball (κ ^ k * β) (‖κ ^ k‖ * r) \ {κ ^ k * β}) := by
    refine ((Homeomorph.mulLeft₀ _ hk₁).prodCongr (Homeomorph.mulLeft₀ _ hk₂)).subtype fun z => ?_
    change _ ∧ _ ∧ _ ↔ (κ ^ k * z.1 ∈ _) ∧ ((u.aux_sym_226 κ).F (κ ^ k * z.1)).Separable ∧
      ((u.aux_sym_226 κ).F (κ ^ k * z.1)).IsRoot (κ ^ (k + 1) * z.2)
    rw [aux_sym_4900 κ u _ hk, iff_of_poly_complex_lem_4 hk₂, IsRoot.def, IsRoot.def, scaleRoots_eval_mul,
      mul_eq_zero_iff_left (pow_ne_zero _ hk₂)]
    simp only [Set.mem_sdiff, mem_ball, mem_singleton_iff, dist_eq_norm, ← mul_sub, norm_mul,
      mul_lt_mul_iff_right₀ (norm_pos_iff.2 hk₁), mul_right_inj' hk₁]
  refine (Nat.card_congr (e.isQuotientMap.isCoinducing.connectedComponentsHomeomorph fun y => ?_).toEquiv).symm
  exact e.isConnected_preimage.2 isConnected_singleton

theorem iff_of_complex_lem_121 (hκ : κ ≠ 0) (hk : 0 < k) (u : AuxNs1909 k d) (β : ℂ) (n : ℕ) :
    (u.aux_sym_226 κ).complexEventuallyNhdsDef_29 (κ ^ k * β) n ↔ u.complexEventuallyNhdsDef_29 β n := by
  have hc : 0 < ‖κ ^ k‖ := norm_pos_iff.2 (pow_ne_zero k hκ)
  refine ⟨fun h => (eventually_nhdsGT_zero_mul_left hc h).mono fun r hr => ?_,
    fun h => (eventually_nhdsGT_zero_mul_left (inv_pos.2 hc) h).mono fun r hr => ?_⟩
  · rw [← dist_norm_of_complex_lem hκ hk, hr]
  · rw [← dist_norm_of_complex_lem hκ hk, mul_inv_cancel_left₀ hc.ne'] at hr
    exact hr

theorem aux_iff_lem_1808 (hκ : κ ≠ 0) (hk : 0 < k) (u : AuxNs1909 k d) : (u.aux_sym_226 κ).AuxNs285 ↔ u.AuxNs285 := by
  have hk' := pow_ne_zero k hκ
  refine (mul_left_surjective₀ hk').forall.trans (forall_congr' fun β => exists_congr fun n => ?_)
  rw [iff_of_complex_lem_121 hκ hk, eq_of_complex_lem_837, rootMultiplicity_scaleRoots _ hk'.isUnit.isRegular.left]

end aux_sym_5167.aux_sym_7962.AuxNs5282
