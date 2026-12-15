import Proofs.WittSubspace.WittSubspaceNs130WittLePart2

noncomputable section
namespace Arithmetic2.FixedDegree.WittSubspaceNs130
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.AllDegreesForm
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data2 p α β κ)

private theorem witt_coeff_eq_of_mvpoly_poly_lem {ι : Type} (n : ℕ) (z : ι → WittSubspaceNs46 p)
    (F : MvPolynomial ι (WittSubspaceNs46 p)) {j : ℕ}
    (hj : j < n) :
    ev (AlgClosureLoc6 p) (fun _ : ι => n) z ((eval₂ (WittVector.map C)
        (threeSiteGhzOrWittVar p (fun _ : ι => n) (AlgClosureLoc6 p)) F).coeff j) =
      (eval z F).coeff j := by
  set e : MatrixLinearNs166 (AlgClosureLoc6 p) n ι →+* AlgClosureLoc6 p := (ev (AlgClosureLoc6 p) (fun _ : ι => n) z :
      MatrixLinearNs166 (AlgClosureLoc6 p) n ι →+* AlgClosureLoc6 p) with he
  have h1 : (WittVector.truncate n).comp ((WittVector.map e).comp (WittVector.map C)) =
      (WittVector.truncate n).comp (RingHom.id (WittSubspaceNs46 p)) := by
    ext w i
    simp [WittVector.coeff_truncate, WittVector.map_coeff, e]
  have h2 : (WittVector.truncate n) ∘ (WittVector.map e ∘ threeSiteGhzOrWittVar p (fun _ : ι => n) (AlgClosureLoc6 p)) =
      (WittVector.truncate n) ∘ z := by
    funext l
    ext i
    simp only [Function.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, threeSiteGhzOrWittVar,
        WittVector.coeff_mk, i.2, ↓reduceDIte, e]
    exact aeval_X _ _
  have h3 : WittVector.truncate n (WittVector.map e
      (eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : ι => n) (AlgClosureLoc6 p)) F)) =
      WittVector.truncate n (eval z F) := by
    rw [eval₂_comp_left, eval₂_comp_left, h1, h2]
    exact (eval₂_comp_left (WittVector.truncate n) (RingHom.id _) z F).symm
  have h4 := congrArg (fun w => TruncatedWittVector.coeff (⟨j, hj⟩ : Fin n) w) h3
  simpa [WittVector.coeff_truncate, WittVector.map_coeff, e] using h4

private theorem witt_subspace_eq_zero_lem_128 (x : (α ⊕ β) ⊕ Bool → WittSubspaceNs46 p)
    (hx : ∀ i, eval x (IsMvpolyPolyPropPred212 D.den D.num D.ρ i) = 0)
    {G : MatrixLinearNs166 (AlgClosureLoc6 p) D.n ((α ⊕ β) ⊕ Bool)} (hG : G ∈ D.submoduleDef_74) :
        ev (AlgClosureLoc6 p) (fun _ => D.n) x G = 0 := by
  obtain ⟨m, hm, rfl⟩ := Submodule.mem_map.1 hG
  have hcomp : (ev (AlgClosureLoc6 p) (fun _ : (α ⊕ β) ⊕ Bool => D.n) x).comp
      (ev (AlgClosureLoc6 p) (fun _ : Option (β ⊕ κ) => D.n) D.mvpoly_poly_exists_lem_6) = aeval fun _ => (0 : AlgClosureLoc6 p) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, aeval_X]
    change ev (AlgClosureLoc6 p) (fun _ : (α ⊕ β) ⊕ Bool => D.n) x (aeval _ (X v)) = 0
    rw [aeval_X, Data2.mvpoly_poly_exists_lem_6, witt_coeff_eq_of_mvpoly_poly_lem _ _ _ v.2, hx, WittVector.zero_coeff]
  have h0 : m.coeff 0 = 0 := by
    by_contra h
    have := ((mem_restrictSupport_iff (AlgClosureLoc6 p)).1 hm.1) (mem_support_iff.2 h)
    simp [deg_ne_lem] at this
    norm_num at this
  change ((ev (AlgClosureLoc6 p) (fun _ : (α ⊕ β) ⊕ Bool => D.n) x).comp
    (ev (AlgClosureLoc6 p) (fun _ : Option (β ⊕ κ) => D.n) D.mvpoly_poly_exists_lem_6)) m = 0
  rw [hcomp, aeval_zero', constantCoeff_eq, h0, map_zero]

private theorem submodule_abs_le_lem_2 (b : ℝ) (m : ℕ) : D.submodule_abs_le_of_matrix_lem b ^ m ≤ D.submodule_abs_le_of_matrix_lem (m * b) := by
  induction m with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact Submodule.one_le.2 D.witt_subspace_le_lem_1236
  | succ m ih =>
    rw [pow_succ]
    exact (mul_le_mul' ih le_rfl).trans ((D.witt_submodule_le_lem _ _).trans
        (D.matrix_linear_le_lem_10 (by push_cast; linarith)))

private theorem coeff_eq_lem_688 (x : (α ⊕ β) ⊕ Bool → WittSubspaceNs46 p) :
    ev (AlgClosureLoc6 p) (fun _ => D.n) x (D.mvpolyPolyDef_1170 D.coeffDef_80) =
      (eval (fun l => x (.inl (.inl l))) D.den).coeff 0 ^ p ^ (D.n - 1) := by
  have hinj : Function.Injective fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool) :=
    fun a b h => Sum.inl_injective (Sum.inl_injective h)
  rw [Data2.mvpolyPolyDef_1170, (D.prime_prop_lem_34 _ hinj).2.2.1 (AlgClosureLoc6 p) x, Data2.coeffDef_80, map_pow, wittMvpolyPolyDef_6,
      coe_eval₂Hom,
    MvPolynomial.algebraMap_eq]
  exact congrArg (· ^ p ^ (D.n - 1)) (witt_coeff_eq_of_mvpoly_poly_lem D.n _ D.den D.core_arithmetic_le_lem_538)

theorem coeff_eq_zero_of_submodule_lem (𝒞 : ℕ → Submodule (AlgClosureLoc6 p) D.Field) (h𝒞 : D.IsSubmoduleSubmoduleExistsPred 𝒞)
    (h_step_hyp_3924 : D.MatrixLinearNs1690 𝒞 D.len)
    (x : (α ⊕ β) ⊕ Bool → WittSubspaceNs46 p) (hx : ∀ i, eval x (IsMvpolyPolyPropPred212 D.den D.num D.ρ i) = 0)
    (h_step_hyp_14332 : IsMvpolyPolyPropPred136 p D.n (3 * D.len) D.k' x
        (IsMvpolyPolyPropPred212 D.den D.num D.ρ) D.norm_iff_lem D.polynomialRingsDef_1234 D.τ D.bound) :
    (eval (fun l => x (.inl (.inl l))) D.den).coeff 0 = 0 := by
  obtain ⟨-, -, h1⟩ := h𝒞
  have deriv_coeff_nat_deg_le_lem_6 := Submodule.pow_mem_pow _ h1 ((D.H + 2) ^ D.len)
  rw [one_pow, mul_pow] at deriv_coeff_nat_deg_le_lem_6
  have matrix_linear_le_lem_796 : (1 : D.Field) ∈ (𝒞 D.len ⊔ D.primePrimeDef) ^ ((D.H + 2) ^ D.len) * D.submodule_abs_le_of_matrix_lem
      (D.mvpolyPolyMvpolyDef_354 D.len) :=
    mul_le_mul' le_rfl ((D.submodule_abs_le_lem_2 _ _).trans
        (D.matrix_linear_le_lem_10 (by exact_mod_cast D.polynomial_rings_le_lem_1308))) deriv_coeff_nat_deg_le_lem_6
  have hQ := h_step_hyp_3924 1 matrix_linear_le_lem_796 (D.coeffDef_80 ^ D.artinGaloisDef_1110) (by rw [map_pow, mul_one])
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ev (AlgClosureLoc6 p) (fun _ => D.n) x (D.mvpolyPolyDef_1170 (D.coeffDef_80 ^ D.artinGaloisDef_1110)) = 0 := by
    refine Submodule.mul_induction_on (C := fun y => ev (AlgClosureLoc6 p) (fun _ => D.n) x y = 0) hQ
      (fun a ha b _ => ?_) (fun a b ha hb => ?_)
    · have ha0 : ev (AlgClosureLoc6 p) (fun _ => D.n) x a = 0 := by
        obtain ⟨s, hs, r, hr, rfl⟩ := Submodule.mem_sup.1 ha
        rw [map_add, h_step_hyp_14332 s hs, D.witt_subspace_eq_zero_lem_128 x hx hr, add_zero]
      rw [map_mul, ha0, zero_mul]
    · rw [map_add, ha, hb, add_zero]
  rw [map_pow, map_pow, D.coeff_eq_lem_688] at matrix_linear_eq_of_mvpoly_poly_lem_12
  exact eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero matrix_linear_eq_of_mvpoly_poly_lem_12)

end Data2
end Arithmetic2.FixedDegree.WittSubspaceNs130
