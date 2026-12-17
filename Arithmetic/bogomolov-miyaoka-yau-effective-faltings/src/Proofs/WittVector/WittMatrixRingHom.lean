import Proofs.General.AuxLemmas118

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

namespace AuxNs3897

variable {p : ℕ} [Fact p.Prime]

theorem of_matrix_lem_276 {𝒜 σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : AuxNs265 p) {M : Matrix σ 𝒜 (AuxNs265 p)} (hM : AuxNs564 M) :
    AuxNs564 (matrixDef_287 top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold AuxNs564 at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → aux_sym_1256.aux_sym_7932 p := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matrixDef_287, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum, apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this

theorem matrix_of_ring_hom_lem {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ] (f : R →+* AuxNs265 p)
    (top bot : B → σ) (c : R) (w : σ → 𝒜 → R) :
    (Matrix.of fun α l => f (auxDef_653 top bot (fun _ => c) w α l)) =
      matrixDef_287 top bot (f c) (Matrix.of fun α l => f (w α l)) := by
  ext α l
  simp [auxDef_653, matrixDef_287, map_add, map_sum, apply_ite f, map_mul]

end AuxNs3897

theorem aux_lem_20884 : auxDef_4670 := by
  intro h_step_49001 h_step_39162 h_step_21885 A n S 𝒜 σ _ _ _ _ B _ Z w a top bot k R H N z C s e p m X T μ hinj hint hμ hsN hH hX hT hrep
  refine (h_step_49001 S).mono ((h_step_49001 S).and hrep (h_step_21885 S C s X T hsN hH hX hT)) le_rfl ?_
  rintro P hP ⟨⟨hfr, aux_sym_6589⟩, h_step_52344, hunit, h_step_23599⟩
  have h_step_39588 : AuxNs564 (matrixDef_287 top bot (P.2 s) (Matrix.of fun α l => P.2 (w α l))) :=
    AuxNs3897.of_matrix_lem_276 hinj _ hfr
  have h_step_28823 : AuxNs6901 P (auxDef_653 top bot (fun _ => s) w) := by
    unfold AuxNs6901
    rw [AuxNs3897.matrix_of_ring_hom_lem]
    exact h_step_39588
  refine ⟨h_step_28823, fun E hE => ?_⟩
  have hU := hE.1
  have cont := S.cont P hP
  set M : Matrix σ 𝒜 (AuxNs265 P.1) := Matrix.of fun α l => P.2 (w α l) with hM
  set y : Fin k → (A.aux_sym_81 P).M.F := fun v => S.ξ P.1 E (matrixDef_287 top bot ((N v : ℤ) : AuxNs265 P.1) M) a with h_step_54288
  set Y := S.ξ P.1 E (matrixDef_287 top bot (P.2 s) M) a with h_step_26718
  have hy : ∀ v, S.aux_sym_283 (auxDef_653 top bot (fun _ => (N v : A.AuxStruct4)) w) a P E = y v := fun v => by
    simp only [h_step_54288, AuxNs218.aux_sym_283, AuxNs3897.matrix_of_ring_hom_lem, map_intCast, hM]
  have hY : S.aux_sym_283 (auxDef_653 top bot (fun _ => s) w) a P E = Y := by
    simp only [h_step_26718, AuxNs218.aux_sym_283, AuxNs3897.matrix_of_ring_hom_lem, hM]
  have h_step_13760 : S.aux_sym_283 (auxDef_653 top bot (fun _ => s) w) ((k : ℝ≥0) • a) P E = (k : ℝ≥0) • Y := by
    simp only [h_step_26718, AuxNs218.aux_sym_283, AuxNs3897.matrix_of_ring_hom_lem, hM]
    exact cont.aux_sym_5969.smul _ _ _ _ hU h_step_39588
  set r := aux_sym_1573 S a 0 with h_step_7004
  have h_step_55190 : aux_sym_2804 Y = r := hY ▸ ((h_step_39162 S P _ E hP h_step_28823 hU).metric a a).2.1
  have hny : ∀ v, aux_sym_2804 (y v) = r := fun v => hy v ▸ ((h_step_39162 S P _ E hP (aux_sym_6589 v).1 hU).metric a a).2.1
  have aux_sym_1930 : aux_sym_2804 (S.ξ P.1 E M a) = r := ((h_step_39162 S P w E hP hfr hU).metric a a).2.1
  have hu : ∀ v, dist (A.auxDef_6224 P (z v)) (y v) ≤ e := fun v => hy v ▸ (aux_sym_6589 v).2 E hE
  have h_step_36340 : Function.Injective fun v => algHomZmodDef_7 (N v : ZMod P.1) := AuxNs4032.aux_injective_lem_13.comp h_step_52344
  have aux_sym_10973 := (dist_sum_le_lem_23 (A.aux_sym_81 P).mass P.1 h_step_36340 (fun v => A.auxDef_6224 P (z v)) y (auxDef_5373 (P.2 s))).1
  have aux_sym_10473 := (dist_sum_le_lem_23 (A.aux_sym_81 P).mass P.1 h_step_36340 y y (auxDef_5373 (P.2 s))).2
  set h := aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1)) y (auxDef_5373 (P.2 s)) with hh
  have h_step_25907 := cont.aux_sym_5632 E M a top bot k N y (P.2 s) hU hfr hinj hint h_step_52344 hunit
  have hd : ∀ v, dist (y v) (S.ξ P.1 E (matrixDef_287 top bot (N v : AuxNs265 P.1) M) a) = 0 := fun v => dist_self _
  simp only [hd, sub_zero, aux_sym_1930, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_step_25907
  have hip : k * r ^ 2 - μ ≤ aux_sym_6129 h Y := by nlinarith
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have h_step_13461 : aux_sym_2804 h ≤ k * r := aux_sym_10473.trans_eq (by simp [hny])
  have h_step_54295 : dist h ((k : ℝ≥0) • Y) ≤ √(2 * k * μ) := by
    apply Real.le_sqrt_of_sq_le
    rw [aux_sym_10020.dist_lem, aux_sym_10020.aux_eq_lem_14871, aux_sym_10020.eq_of_nnreal_lem_359, h_step_55190, NNReal.coe_natCast]
    have := pow_le_pow_left₀ (aux_sym_6881 h) h_step_13461 2
    nlinarith
  have hsum : ∑ v, dist (A.auxDef_6224 P (z v)) (y v) ≤ k * e :=
    (Finset.sum_le_sum fun v _ => hu v).trans_eq (by simp)
  rw [h_step_13760]
  calc dist (A.auxDef_6224 P (C.aux_sym_347 s)) ((k : ℝ≥0) • Y)
      ≤ dist (A.auxDef_6224 P (C.aux_sym_347 s)) (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1)) (fun v => A.auxDef_6224 P (z v))
          (auxDef_5373 (P.2 s))) +
        dist (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1)) (fun v => A.auxDef_6224 P (z v)) (auxDef_5373 (P.2 s))) h +
        dist h ((k : ℝ≥0) • Y) := dist_triangle4 _ _ _ _
    _ ≤ k * e + √(4 * (k * R) * S.η) + √(2 * k * μ) := by linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887
