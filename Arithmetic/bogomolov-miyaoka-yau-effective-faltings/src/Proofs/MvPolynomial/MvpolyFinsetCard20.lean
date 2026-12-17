module
public import Proofs.Derivation.DerivationMvpolyMatrixEq37

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs961
open MvPolynomial
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {k : Type} [Field k] {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k}

variable (S) in
def cardCoeffDef_2 (ω : AuxNs3590 ρ) : AuxNs3590 (eqns (S := S) ρ) where
  M := ω.M + 1
  g := ω.g + Fintype.card (S × Fin 2)
  c := coeff ω
  Λ := aux_sym_9638 ω.Λ
  homogeneous := coeff_lem_68 ω
  unit := ne_zero_of_aeval_lem_3 ω
  aux_sym_931 := coeff_eq_zero_of_card_aeval_lem ω
  glue := coeff_eq_of_card_lem ω

theorem aeval_eq_of_mvpoly_lem_114 {R A σ : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : A) (x : σ → A) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

theorem aux_lem_33324 (hρ : AuxNs70 ρ) : AuxNs70 (eqns (S := S) ρ) := by
  rintro (⟨p, q⟩ | ⟨i, κ⟩ | ⟨l, s, t⟩)
  · exact ⟨2, ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))⟩
  · obtain ⟨e, he⟩ := hρ i
    exact ⟨e, he.rename_isHomogeneous⟩
  · fin_cases t
    · exact ⟨2, ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub ((isHomogeneous_X _ _).pow 2)⟩
    · exact ⟨1, ((isHomogeneous_X _ _).add (isHomogeneous_X _ _)).sub (isHomogeneous_X _ _)⟩
    · exact ⟨2, ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub ((isHomogeneous_X _ _).pow 2)⟩

@[simp] theorem mvpoly_aeval_eq_lem_11 {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F) (c : S → F)
    (p : Fin (r + 1) × AuxNs3155 S) : aeval (aux_sym_3969 z c) (Y p : MvPolynomial _ k) = z p.1 * aux_sym_317 c p.2 := by
  simp [Y, aux_sym_3969]

theorem aeval_eq_zero_lem_28 {F : Type} [Field F] [Algebra k F] (hρ : AuxNs70 ρ) {z : Fin (r + 1) → F}
    (hz : ∀ i, aeval z (ρ i) = 0) {c : S → F} (hc0 : ∀ s, c s ≠ 0) (hc1 : ∀ s, c s ≠ 1) (i : AuxNs4661 S r ι) :
    aeval (aux_sym_3969 z c) (eqns ρ i) = 0 := by
  rcases i with (⟨p, q⟩ | ⟨i, κ⟩ | ⟨l, s, t⟩)
  · simp only [eqns, map_sub, map_mul, mvpoly_aeval_eq_lem_11]
    ring
  · obtain ⟨e, he⟩ := hρ i
    simp only [eqns, aeval_rename]
    have hf : aux_sym_3969 z c ∘ (fun m => aux_decl_164 S r (m, κ)) = aux_sym_317 c κ • z := by
      funext m
      simp [aux_sym_3969, mul_comm]
    rw [hf, aeval_eq_of_mvpoly_lem_114 he, hz i, mul_zero]
  · have h1 : (1 : F) - c s ≠ 0 := sub_ne_zero.2 (hc1 s).symm
    have h0 := hc0 s
    fin_cases t
    · simp [eqns, aux_sym_282, aux_sym_317]
      linear_combination (z l ^ 2) * mul_inv_cancel₀ h0
    · simp [eqns, aux_sym_282, aux_sym_317]
      ring
    · simp [eqns, aux_sym_282, aux_sym_317]
      linear_combination (z l ^ 2) * mul_inv_cancel₀ h1

theorem of_finset_lem_286 {F : Type} [Field F] {Λ : Fin (r + 1) → Finset (Fin (r + 1))} {z : Fin (r + 1) → F}
    (hz : InteriorInternal Λ z) (c : S → F) : InteriorInternal (aux_sym_9638 Λ) (aux_sym_3969 z c) := by
  obtain ⟨o, hΛ, ho⟩ := hz
  refine ⟨aux_decl_164 S r (o, none), ?_, by simpa [aux_sym_3969, aux_sym_317] using ho⟩
  ext j
  simp [aux_sym_9638, hΛ]

end AuxNs3019.AuxNs3294.AuxNs961
