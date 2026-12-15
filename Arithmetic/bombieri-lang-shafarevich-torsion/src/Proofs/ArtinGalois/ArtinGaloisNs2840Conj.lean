import Proofs.ArtinGalois.ArtinGaloisNs2840Matrix798
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace ArtinGaloisNs2890.ArtinGaloisNs2840
open MvPolynomial hiding funext
open IntermediateField Matrix ArtinGaloisNs3042
noncomputable section

variable {k ι : Type} [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] {d : ℕ} {F : ι → MvPolynomial ι k}
  {k₀ : Subfield k}
omit [IsAlgClosed k] [CharZero k] in
theorem CoreArithmeticNs228.conj {G : ι → MvPolynomial ι k} {g : Matrix ι ι k} (hg : g.det ≠ 0) (h : ∀ y, MatrixLinearNs98 F (g *ᵥ y) = g *ᵥ MatrixLinearNs98 G y) (c : ι → k) :
    CoreArithmeticNs228 F (g *ᵥ c) ↔ CoreArithmeticNs228 G c := exists₂_congr fun a b => and_congr_right fun _ => by
  have s : ∀ n, (MatrixLinearNs98 F)^[n] (g *ᵥ c) = g *ᵥ (MatrixLinearNs98 G)^[n] c := fun n =>
    ((Function.Semiconj.iterate_right (f := (g *ᵥ ·)) (fun y => (h y).symm) n).eq c).symm
  rw [s, s]
  exact (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det g).2 hg.isUnit)).eq_iff
theorem ArtinGaloisNs82.finrank_exists_of_card_abs_lem (h : ArtinGaloisNs82 d F) (hc : ArtinGaloisNs1262 k₀) {g : Matrix ι ι k} (hg : g.det ≠ 0) (H : ∀ c, CoreArithmeticNs228 F (g *ᵥ c) → ∀ i, c i ∈ k₀) :
    IsPolynomialRingsExistsPred112 k₀ d F := by
  obtain ⟨G, g1, g2⟩ : ∃ G : ι → MvPolynomial ι k, (∀ i, (G i).IsHomogeneous d) ∧ ∀ y, MatrixLinearNs98 G y = g⁻¹ *ᵥ MatrixLinearNs98 F (g *ᵥ y) := by
    refine ⟨fun i => ∑ j, C (g⁻¹ i j) * bind₁ (fun a => ∑ b, C (g a b) * X b) (F j),
      fun i => IsHomogeneous.sum _ _ _ fun j _ => ?_, fun y => funext fun i => ?_⟩
    · have := (h.hom j).aeval (fun a => ∑ b, C (g a b) * X b : ι → MvPolynomial ι k) fun a =>
        IsHomogeneous.sum _ _ 1 fun b _ => isHomogeneous_C_mul_X _ _
      rw [one_mul] at this
      exact this.C_mul _
    · have : ∀ j, eval y (bind₁ (fun a => ∑ b, C (g a b) * X b) (F j)) = eval (g *ᵥ y) (F j) := fun j =>
        (eval₂Hom_bind₁ _ _ _ _).trans (congrArg (fun t => eval t (F j)) (funext fun a => by simp [mulVec, dotProduct]))
      show eval y (∑ j, C (g⁻¹ i j) * bind₁ (fun a => ∑ b, C (g a b) * X b) (F j)) = ∑ j, g⁻¹ i j * eval (g *ᵥ y) (F j)
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, eval_C, this]
  have coreArithmeticDef_2204 : ∀ y, MatrixLinearNs98 F (g *ᵥ y) = g *ᵥ MatrixLinearNs98 G y := fun y => by rw [g2, mulVec_mulVec, mul_nonsing_inv _ hg.isUnit, one_mulVec]
  have artin_galois_eq_lem_10278 : ArtinGaloisNs82 d G := ⟨h.two, g1, fun y e => by
    have : MatrixLinearNs98 F (g *ᵥ y) = 0 := by rw [coreArithmeticDef_2204, show MatrixLinearNs98 G y = 0 from funext e, mulVec_zero]
    exact eq_zero_of_mulVec_eq_zero hg (h.prop_fld_1726 _ (congrFun this))⟩
  refine ⟨g, G, hg, artin_galois_eq_lem_10278, fun i α => hc.convex_measure_mem_lem_12 fun D hD => ?_, coreArithmeticDef_2204⟩
  have z : diff_deriv_eq_lem D (G i) = 0 := by_contra fun n => by
    obtain ⟨y, a, b, lt, e, z⟩ := polynomial_rings_eq_lem_3352 k ι d G artin_galois_eq_lem_10278 _ n
    have p : CoreArithmeticNs228 G (MatrixLinearNs98 G y) := ⟨a, b, lt, by
      rw [← Function.iterate_succ_apply (MatrixLinearNs98 G) a, ← Function.iterate_succ_apply (MatrixLinearNs98 G) b, Function.iterate_succ_apply',
        Function.iterate_succ_apply', e]⟩
    exact z ((artin_galois_eq_of_mvpoly_poly_lem_118 (E := D) (fun _ => rfl) (fun j => hD _ (H y ((CoreArithmeticNs228.conj hg coreArithmeticDef_2204 y).2 ⟨a, b, lt, e⟩) j)) (G i)).symm.trans
      (hD _ (H (MatrixLinearNs98 G y) ((CoreArithmeticNs228.conj hg coreArithmeticDef_2204 _).2 p) i)))
  exact (mvpoly_poly_coeff_eq_lem_94 D (G i) α).symm.trans (congrArg (fun P : MvPolynomial ι k => P.coeff α) z)
theorem ArtinGaloisNs82.desc' (h : ArtinGaloisNs82 d F) (hc : ArtinGaloisNs1262 k₀)
    (H : ∀ D, ArtinGaloisNs2824 k₀ D → ∃ m : Matrix ι ι k, ∀ p, CoreArithmeticNs228 F p → ∀ i, D (p i) = (m *ᵥ p) i) : IsPolynomialRingsExistsPred112 k₀ d F := by
  have : ∀ s : Finset ι, ∃ g : Matrix ι ι k, g.det ≠ 0 ∧ ∀ j ∈ s, CoreArithmeticNs228 F fun i => g i j := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp, by simp⟩
    | insert j s _ ih =>
      obtain ⟨g, matrixLinearDef_936, hg⟩ := ih
      have e : ∀ y, eval y (∑ i, C (g.adjugate j i) * X i : MvPolynomial ι k) = (g.updateCol j y).det := fun y => by
        rw [← cramer_apply, cramer_eq_adjugate_mulVec]; simp [mulVec, dotProduct]
      obtain ⟨y, a, b, lt, p, z⟩ := polynomial_rings_eq_lem_3352 k ι d F h (∑ i, C (g.adjugate j i) * X i) fun z => matrixLinearDef_936 (by
        rw [← updateCol_eq_self g j, ← e, z, map_zero])
      refine ⟨g.updateCol j y, (e y).symm.trans_ne z, fun l hl => ?_⟩
      by_cases c : l = j
      · simp only [c, updateCol_self]
        exact ⟨a, b, lt, p⟩
      · simpa only [updateCol_ne c] using hg l ((Finset.mem_insert.1 hl).resolve_left c)
  obtain ⟨g, matrixLinearDef_936, hg⟩ := this Finset.univ
  refine h.finrank_exists_of_card_abs_lem hc matrixLinearDef_936 fun c p i => hc.convex_measure_mem_lem_12 fun D hD => congrFun (eq_zero_of_mulVec_eq_zero matrixLinearDef_936 (v := fun j => D (c j))
    (funext fun l => ?_)) i
  obtain ⟨m, hm⟩ := H D hD
  have := hm _ p l
  rw [mulVec_mulVec] at this
  simp only [mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib,
    show ∀ j, D (g l j) = (m * g) l j from fun j => hm _ (hg j (Finset.mem_univ j)) l, mul_comm (c _)] at this
  exact add_eq_right.1 this

end
end ArtinGaloisNs2890.ArtinGaloisNs2840
