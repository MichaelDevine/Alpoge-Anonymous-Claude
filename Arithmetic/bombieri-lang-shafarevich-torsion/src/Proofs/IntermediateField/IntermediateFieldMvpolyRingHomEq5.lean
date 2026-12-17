import Proofs.General.AuxLemmas610
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealEq4

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs5459.AuxNs1250

namespace aux_sym_5167.AuxNs5459.AuxNs376

namespace IntermediateFieldMvpolyNs68

theorem alg_hom_complex_eq_of_mvpoly_lem_10 {k : Type} [Field k] [Algebra k ℂ] {N : ℕ} (y : AuxStruct22 N)
    (p : MvPolynomial (Fin N) k) : eval y (map (algebraMap k ℂ) p) = aeval y p := by
  rw [eval_map, aeval_def]

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem mvpoly_aeval_ne_zero_of_complex_lem_7 [Algebra k ℂ] (Y₀ Y : AuxNs400 k K) (S : Set (AuxStruct22 (Y.M + 1)))
    (hS : mvpolyComplexAevalDef_18 (k := k) Y.x S) :
    ∃ (dA h_step_10505 : ℕ) (a₀ : Fin (Y₀.M + 1) → MvPolynomial (Fin (Y.M + 1)) k)
      (b : Fin (Y.M + 1) → MvPolynomial (Fin (Y₀.M + 1)) k) (h : MvPolynomial (Fin (Y.M + 1)) k)
      (q : K),
      q ≠ 0 ∧ (∀ i, (a₀ i).IsHomogeneous (1 + dA)) ∧ (∀ l, (b l).IsHomogeneous (1 + h_step_10505)) ∧
        (∀ i, aeval Y.x (a₀ i) = q * Y₀.x i) ∧ aeval Y.x h ≠ 0 ∧
          ∀ y ∈ S, ∀ l, aeval (fun i => aeval y (a₀ i)) (b l) = aeval y h * y l := by
  obtain ⟨dA, A, aux_sym_4884, hA, _, h_step_33051, h_step_43385⟩ := aux_lem_13370 (k := k) Y.x 0 Y.x_zero Y₀.x
    (fun i => by rw [Y.intermediate_field_fld_3]; exact IntermediateField.mem_top)
  obtain ⟨h_step_10505, b, h_step_29025, hbt, aux_sym_989⟩ :=
    mvpoly_aeval_ne_zero_of_intermediate_field_lem_7 (AlgHom.id k K) Y₀.x 0 Y₀.x_zero Y.x Y.x_zero
    (fun l => by simp only [AlgHom.id_apply]; rw [Y₀.intermediate_field_fld_3]; exact IntermediateField.mem_top)
  have hAx : (fun i => aeval Y.x (A i)) = fun i => aeval Y.x aux_sym_4884 * Y₀.x i :=
    funext fun i => by rw [h_step_43385, mul_comm]
  have h_step_24537 : ∀ (p : MvPolynomial (Fin (Y₀.M + 1)) k) (m : ℕ), p.IsHomogeneous m →
      aeval Y.x (aeval A p) = aeval Y.x aux_sym_4884 ^ m * aeval Y₀.x p := fun p m hp => by
    rw [aeval_eq_of_mvpoly_lem_4, hAx, aeval_eq_of_mvpoly_lem_67 hp]
  refine ⟨dA, h_step_10505, fun i => X 0 * A i, b, X 0 ^ h_step_10505 * aeval A (b 0), aeval Y.x aux_sym_4884, h_step_33051,
    fun i => (isHomogeneous_X _ _).mul (hA i), h_step_29025, fun i => ?_, ?_, fun y hy l => ?_⟩
  · rw [map_mul, aeval_X, Y.x_zero, one_mul, h_step_43385, mul_comm]
  · rw [map_mul, map_pow, aeval_X, Y.x_zero, one_pow, one_mul, h_step_24537 _ _ (h_step_29025 0)]
    exact mul_ne_zero (pow_ne_zero _ h_step_33051) aux_sym_989
  · have hH : (X 0 * aeval A (b l) - X l * aeval A (b 0) :
        MvPolynomial (Fin (Y.M + 1)) k).IsHomogeneous (1 + dA * (1 + h_step_10505)) :=
      ((isHomogeneous_X _ _).mul ((h_step_29025 l).aeval A hA)).sub
        ((isHomogeneous_X _ _).mul ((h_step_29025 0).aeval A hA))
    have h0 := ((hS y).1 hy).2 _ _ hH (by
      rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, h_step_24537 _ _ (h_step_29025 l), h_step_24537 _ _ (h_step_29025 0),
        hbt l, Y.x_zero]
      ring)
    rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, sub_eq_zero] at h0
    have aux_sym_6589 : (fun i => aeval y (X 0 * A i)) = fun i => y 0 * aeval y (A i) :=
      funext fun i => by rw [map_mul, aeval_X]
    rw [aux_sym_6589, aeval_eq_of_mvpoly_lem_67 (h_step_29025 l), ← aeval_eq_of_mvpoly_lem_4 y A, map_mul, map_pow, aeval_X]
    linear_combination y 0 ^ h_step_10505 * h0

end IntermediateFieldMvpolyNs68

open IntermediateFieldMvpolyNs68 in
theorem aux_lem_639 : auxDef_1443 := by
  intro h_step_23787 hLog h_step_14264 h_step_50562 h_step_6888 k K _ _ _ _ Y n s d e g G hn aux_sym_6778 hg hgx hG h_step_48548 hMod
  have : CharZero k := (RingHom.charZero_iff (algebraMap k ℂ).injective).mpr inferInstance
  obtain ⟨Y', hY'⟩ := hLog k K Y n s d g aux_sym_6778 hg hgx
  obtain ⟨C, ω, ε, h_step_45892, hMin, hinner⟩ := h_step_14264 k K Y Y' n s d g aux_sym_6778 hg hY'
  obtain ⟨ξ, D, aux_sym_9989, ζ, h_step_10895, h_step_6366⟩ := h_step_50562 k K Y Y' n s d _ _ g ω ε aux_sym_6778 hMin
  have hcone : mvpolyComplexAevalDef_18 (k := k) Y'.x C.aux_sym_8060 := h_step_45892.1
  obtain ⟨dA, h_step_10505, a₀, b, h, q, hq, ha₀, hb, hax, hhx, aux_sym_8526⟩ :=
    mvpoly_aeval_ne_zero_of_complex_lem_7 Y Y' C.aux_sym_8060 hcone
  have h_step_17180 : ∀ y ∈ C.aux_sym_8060, ∀ (H : MvPolynomial (Fin (Y'.M + 1)) k) (m : ℕ), H.IsHomogeneous m →
      aeval Y'.x H = 0 → aeval y H = 0 := fun y hy H m hH h0 => ((hcone y).1 hy).2 H m hH h0
  have h_step_4818 : (fun i => aeval Y'.x (a₀ i)) = fun i => q * Y.x i := funext hax
  have hbound : ∀ y ∈ C.aux_decl_300, aeval y (h * aeval a₀ G) ≠ 0 →
      ∃ B, ∀ᶠ x in nhds y, C.derivDef x B := by
    intro y hy hy0
    rw [map_mul] at hy0
    have hh : aeval y h ≠ 0 := left_ne_zero_of_mul hy0
    have h_step_17485 : aeval (fun i => aeval y (a₀ i)) G ≠ 0 := by
      have := right_ne_zero_of_mul hy0
      rwa [aeval_eq_of_mvpoly_lem_4] at this
    refine h_step_23787 (Y'.M + 1) n (Y.M + 1) (1 + h_step_10505) (1 + dA) C
      {y : AuxStruct22 (Y.M + 1) | AuxNs5216.auxDef_6025 Y y ∧ ∃ l, aeval y (g l) ≠ 0} {y | aeval y G = 0}
      (fun i => map (algebraMap k ℂ) (a₀ i)) (fun l => map (algebraMap k ℂ) (b l))
      (map (algebraMap k ℂ) h) (fun h0 => h0.1.1 rfl) ?_ hMod (by omega) (fun i => (hb i).map _)
      (fun i => (ha₀ i).map _) ?_ ?_ y hy ?_ ?_
    · rintro z ⟨⟨h_step_18726, h_step_21571⟩, l, hl⟩ c hc
      have hcz : c • z = fun i => c * z i := rfl
      refine ⟨⟨smul_ne_zero hc h_step_18726, fun G' e' hG' h0 => ?_⟩, l, ?_⟩
      · rw [hcz, aeval_eq_of_mvpoly_lem_67 hG', h_step_21571 G' e' hG' h0, mul_zero]
      · rw [hcz, aeval_eq_of_mvpoly_lem_67 (hg l)]
        exact mul_ne_zero (pow_ne_zero _ hc) hl
    · intro z hz
      obtain ⟨a, e₁, c, ha, hane, l, hl⟩ := hinner z hz
      have h_step_9627 : (fun i => aeval Y'.x (a i)) = fun i => c * Y.x i := funext fun i => (ha i).2
      refine ⟨fun i => map (algebraMap k ℂ) (a i), ?_, fun z' hz' i i' => ?_⟩
      · simp only [alg_hom_complex_eq_of_mvpoly_lem_10]
        refine ⟨⟨hane, fun G' e' hG' h0 => ?_⟩, l, hl⟩
        rw [← aeval_eq_of_mvpoly_lem_4]
        refine h_step_17180 z hz.1 _ _ (hG'.aeval a fun i => (ha i).1) ?_
        rw [aeval_eq_of_mvpoly_lem_4, h_step_9627, aeval_eq_of_mvpoly_lem_67 hG', h0, mul_zero]
      · simp only [eval_mul, alg_hom_complex_eq_of_mvpoly_lem_10]
        have h0 := h_step_17180 z' hz' (a i * a₀ i' - a i' * a₀ i) _
          (((ha i).1.mul (ha₀ i')).sub ((ha i').1.mul (ha₀ i))) (by
            rw [map_sub, map_mul, map_mul, (ha i).2, (ha i').2, hax, hax]
            ring)
        rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
        exact h0
    · intro z hz l
      simp only [alg_hom_complex_eq_of_mvpoly_lem_10]
      exact aux_sym_8526 z hz l
    · rwa [alg_hom_complex_eq_of_mvpoly_lem_10]
    · intro hmem
      apply h_step_17485
      simpa only [alg_hom_complex_eq_of_mvpoly_lem_10, Set.mem_ofPred_eq] using hmem
  have aux_sym_8036 : aeval Y'.x (h * aeval a₀ G) ≠ 0 := by
    rw [map_mul, aeval_eq_of_mvpoly_lem_4, h_step_4818, aeval_eq_of_mvpoly_lem_67 hG]
    exact mul_ne_zero hhx (mul_ne_zero (pow_ne_zero _ hq) h_step_48548)
  obtain ⟨m, j, w, hjm, hw, hW⟩ := h_step_6888 k K n Y' C ω ε ξ D aux_sym_9989 ζ (h * aeval a₀ G) hn h_step_45892 h_step_10895 aux_sym_8036
    (fun y hy hy0 => hbound y hy hy0)
  exact h_step_6366 m j w hjm hw hW

end aux_sym_5167.AuxNs5459.AuxNs376
