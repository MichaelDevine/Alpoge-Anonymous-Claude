import Proofs.WittSubspace.WittSubspaceNs1178WittSubspaceNs94

namespace WittSubspaceNs1178

open WittSubspaceNs424 MvPolynomial NumberField Height Module Function Set

variable {ι ι' σ B B' Z R F : Type} [DecidableEq B] [DecidableEq B'] [CommRing R] [CommRing F] [Algebra R F]

omit [Algebra R F] in
private theorem weighted_homog_prop_of_mvpoly_poly_lem_76 {M M' : Type} [AddCommMonoid M] [AddCommMonoid M'] {w : ι → M} {w' : ι' → M'}
    (T : M →+ M') (g : R →+* F) {h : ι → MvPolynomial ι' F} (hh : ∀ l, (h l).IsWeightedHomogeneous w' (T (w l)))
    {G : MvPolynomial ι R} {k : M} (hG : G.IsWeightedHomogeneous w k) :
    (eval₂ (C.comp g) h G).IsWeightedHomogeneous w' (T k) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  rw [← hG (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum, map_sum]
  refine IsWeightedHomogeneous.C_mul (IsWeightedHomogeneous.prod _ _ _ fun l _ => ?_) _
  rw [map_nsmul]
  exact (hh l).pow _

theorem core_arithmetic_le_lem_6308 {β : ι → B} {m n : ℕ} {G : MvPolynomial ι ℤ} (h : ConvexMeasurePermNs β m G) (hn : m ≤ n) : ConvexMeasurePermNs β n G :=
  ⟨h.1, h.2.1.trans hn, fun α => (h.2.2 α).trans hn⟩

theorem WittSubspaceNs94.rename [Fintype B] {β : ι → B} {β' : ι' → B'} {φ : ι → ι'} (ψ : B → B') (hφ : ∀ l, β' (φ l) = ψ (β l))
    {G : MvPolynomial ι R} (h : WittSubspaceNs94 β G) : WittSubspaceNs94 β' (rename φ G) := by
  obtain ⟨k, hk⟩ := h
  let T : (B → ℕ) →ₗ[ℕ] B' → ℕ := Fintype.linearCombination ℕ fun b => Pi.single (ψ b) 1
  refine ⟨T k, ?_⟩
  rw [rename_eq_aeval, aeval_def, algebraMap_eq]
  refine weighted_homog_prop_of_mvpoly_poly_lem_76 T.toAddMonoidHom (RingHom.id R) (fun l => ?_) hk
  rw [show T.toAddMonoidHom (Pi.single (β l) 1) = Pi.single (β' (φ l)) 1 by simp [T, hφ]]
  exact isWeightedHomogeneous_X R _ (φ l)

omit [Algebra R F] in
theorem WittSubspaceNs94.map {β : ι → B} (φ : R →+* F) {G : MvPolynomial ι R} (h : WittSubspaceNs94 β G) : WittSubspaceNs94 β (map φ G) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun d hd => hk fun e => hd ?_⟩
  rw [coeff_map, e, map_zero]

theorem witt_subspace_iff_of_mvpoly_poly_lem_10 {G : MvPolynomial ι R} : WittSubspaceNs94 (fun _ => ()) G ↔ ∃ k, G.IsHomogeneous k := by
  have key (d : ι →₀ ℕ) : Finsupp.weight (fun _ => (Pi.single () 1 : Unit → ℕ)) d () = Finsupp.weight 1 d := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  refine ⟨fun ⟨k, hk⟩ => ⟨k (), fun d hd => ?_⟩, fun ⟨k, hk⟩ => ⟨fun _ => k, fun d hd => funext fun _ => ?_⟩⟩
  · rw [← key, hk hd]
  · exact (key d).trans (hk hd)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_816 [Fintype B] {β : ι → B} {β' : ι' → B'} {φ : ι → ι'} (ψ : B → B') (hφ : ∀ l, β' (φ l) = ψ (β l))
    (hi : Injective φ) {n : ℕ} {G : MvPolynomial ι ℤ} (h : ConvexMeasurePermNs β n G) : ConvexMeasurePermNs β' n (rename φ G) := by
  refine ⟨WittSubspaceNs94.rename ψ hφ h.1, (totalDegree_rename_le φ G).trans h.2.1, fun α => ?_⟩
  by_cases e : ∃ u : ι →₀ ℕ, u.mapDomain φ = α
  · obtain ⟨u, rfl⟩ := e
    rw [coeff_rename_mapDomain φ hi]
    exact h.2.2 u
  · rw [coeff_rename_eq_zero φ G α fun u hu => absurd ⟨u, hu⟩ e]
    exact Nat.zero_le n

private theorem mvpoly_poly_eq_zero_lem_272 [Fintype ι] (x w : ι → F) (c : R) : MatrixLinearNs108 x w (C c) = 0 := by
  simp [MatrixLinearNs108]

private theorem witt_subspace_eq_of_mvpoly_poly_lem_478 [Fintype ι] (x w : ι → F) (p q : MvPolynomial ι R) :
    MatrixLinearNs108 x w (p + q) = MatrixLinearNs108 x w p + MatrixLinearNs108 x w q := by
  simp [MatrixLinearNs108, mul_add, Finset.sum_add_distrib]

private theorem witt_subspace_eq_of_mvpoly_poly_lem_444 [Fintype ι] (x w : ι → F) (p q : MvPolynomial ι R) :
    MatrixLinearNs108 x w (p * q) = aeval x p * MatrixLinearNs108 x w q + aeval x q * MatrixLinearNs108 x w p := by
  simp only [MatrixLinearNs108, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem mvpoly_poly_deriv_eq_lem_184 [Fintype ι] (x w : ι → F) (l : ι) : MatrixLinearNs108 x w (X l : MvPolynomial ι R) = w l := by
  classical
  simp [MatrixLinearNs108, pderiv_X, Pi.single_apply, apply_ite (aeval x)]

theorem witt_subspace_eq_of_mvpoly_poly_lem_86 [Fintype ι] [Fintype ι'] (φ : ι → ι') (x w : ι' → F) (G : MvPolynomial ι R) :
    MatrixLinearNs108 x w (rename φ G) = MatrixLinearNs108 (x ∘ φ) (w ∘ φ) G := by
  induction G using MvPolynomial.induction_on with
  | C c => rw [rename_C, mvpoly_poly_eq_zero_lem_272, mvpoly_poly_eq_zero_lem_272]
  | add p q hp hq => rw [map_add, witt_subspace_eq_of_mvpoly_poly_lem_478, witt_subspace_eq_of_mvpoly_poly_lem_478, hp, hq]
  | mul_X p l hp => simp [witt_subspace_eq_of_mvpoly_poly_lem_444, mvpoly_poly_deriv_eq_lem_184, hp, aeval_rename]

theorem witt_subspace_eq_of_mvpoly_poly_lem_190 (z : Z → F) (x : ι → F) (G : MvPolynomial (Z ⊕ ι) ℤ) :
    aeval x (abs_le_lem_6 z G) = aeval (Sum.elim z x) G := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [abs_le_lem_6]
  | add p q hp hq => simpa [abs_le_lem_6] using congrArg₂ (· + ·) hp hq
  | mul_X p l hp =>
    unfold abs_le_lem_6 at hp ⊢
    rw [map_mul, map_mul, map_mul, hp]
    cases l <;> simp

theorem witt_subspace_eq_of_mvpoly_poly_lem_450 [Fintype Z] [Fintype ι] (z : Z → F) (x w : ι → F) (G : MvPolynomial (Z ⊕ ι) ℤ) :
    MatrixLinearNs108 x w (abs_le_lem_6 z G) = MatrixLinearNs108 (Sum.elim z x) (Sum.elim 0 w) G := by
  induction G using MvPolynomial.induction_on with
  | C c => rw [abs_le_lem_6, aeval_C, MvPolynomial.algebraMap_apply, mvpoly_poly_eq_zero_lem_272, mvpoly_poly_eq_zero_lem_272]
  | add p q hp hq =>
    unfold abs_le_lem_6 at hp hq ⊢
    rw [map_add, witt_subspace_eq_of_mvpoly_poly_lem_478, witt_subspace_eq_of_mvpoly_poly_lem_478, hp, hq]
  | mul_X p l hp =>
    have e := witt_subspace_eq_of_mvpoly_poly_lem_190 z x p
    unfold abs_le_lem_6 at hp e ⊢
    rw [map_mul, witt_subspace_eq_of_mvpoly_poly_lem_444, witt_subspace_eq_of_mvpoly_poly_lem_444, hp, e, mvpoly_poly_deriv_eq_lem_184, aeval_X]
    cases l <;> simp [mvpoly_poly_eq_zero_lem_272, mvpoly_poly_deriv_eq_lem_184]

theorem mvpoly_poly_tot_deg_le_lem_162 (z : Z → F) (G : MvPolynomial (Z ⊕ ι) ℤ) : (abs_le_lem_6 z G).totalDegree ≤ G.totalDegree := by
  rw [abs_le_lem_6, aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun l _ => ?_) (le_totalDegree hd))
  refine (totalDegree_pow _ _).trans (mul_le_of_le_one_right' ?_)
  cases l with
  | inl i => simp
  | inr i => exact (isHomogeneous_X F i).totalDegree_le

theorem WittSubspaceNs94.abs_le_lem_6 {r : ℕ} (z : Z → F) {G : MvPolynomial (Z ⊕ Fin r × ι) ℤ} (h : WittSubspaceNs94 core_arithmetic_prop_of_matrix_lem G) :
    WittSubspaceNs94 Prod.fst (abs_le_lem_6 z G) := by
  obtain ⟨k, hk⟩ := h
  let T : (Option (Fin r) → ℕ) →+ Fin r → ℕ := (LinearMap.funLeft ℕ ℕ some).toAddMonoidHom
  refine ⟨T k, ?_⟩
  rw [WittSubspaceNs1178.abs_le_lem_6, aeval_def, Subsingleton.elim (algebraMap ℤ _) (C.comp (Int.castRingHom F))]
  refine weighted_homog_prop_of_mvpoly_poly_lem_76 T (Int.castRingHom F) (fun l => ?_) hk
  cases l with
  | inl i =>
    rw [show T (Pi.single (core_arithmetic_prop_of_matrix_lem (.inl i : Z ⊕ Fin r × ι)) 1) = 0 from
      funext fun j => by simp [T, core_arithmetic_prop_of_matrix_lem, LinearMap.funLeft_apply]]
    exact isWeightedHomogeneous_C _ (z i)
  | inr v =>
    rw [show T (Pi.single (core_arithmetic_prop_of_matrix_lem (.inr v : Z ⊕ Fin r × ι)) 1) = Pi.single v.1 1 from
      funext fun j => by simp [T, core_arithmetic_prop_of_matrix_lem, LinearMap.funLeft_apply, Pi.single_apply]]
    exact isWeightedHomogeneous_X F _ v

end WittSubspaceNs1178
