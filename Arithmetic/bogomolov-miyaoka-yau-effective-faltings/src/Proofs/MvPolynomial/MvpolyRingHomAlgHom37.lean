module
public import Proofs.MvPolynomial.MvpolyFinsetCard17
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation44

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs961
open MvPolynomial
variable {r : ℕ} {ι' : Type} {F : Type} [Field F] [DecidableEq F]

abbrev auxDef_35 (σ : ι' → MvPolynomial (Fin (r + 1)) F) : Type :=
  (i : ι') × ((σ i).support.filter fun α => (σ i).coeff α ≠ 1)

def auxDef_8043 (σ : ι' → MvPolynomial (Fin (r + 1)) F) (s : auxDef_35 σ) : F := (σ s.1).coeff s.2

def auxDef_6335 (σ : ι' → MvPolynomial (Fin (r + 1)) F) (i : ι') (α : Fin (r + 1) →₀ ℕ) : Option (auxDef_35 σ × Fin 4) :=
  if h : α ∈ (σ i).support ∧ (σ i).coeff α ≠ 1 then some (⟨i, α, Finset.mem_filter.2 h⟩, 0) else none

variable [Fintype ι'] [DecidableEq ι']

def aux_sym_104 (k : Type) [Field k] (σ : ι' → MvPolynomial (Fin (r + 1)) F) (p : Fin (r + 1) × ι') :
    MvPolynomial (Fin (dim (auxDef_35 σ) r + 1)) k :=
  ∑ α ∈ (σ p.2).support, Y (p.1, auxDef_6335 σ p.2 α) * ∏ m, Y (m, none) ^ α m

variable {k : Type} [Field k]

theorem of_mvpoly_lem_154 {σ : ι' → MvPolynomial (Fin (r + 1)) F} (hσ : AuxNs70 σ) :
    AuxNs70 (aux_sym_104 k σ) := by
  rintro ⟨l, i⟩
  obtain ⟨e, he⟩ := hσ i
  refine ⟨1 + e, ?_⟩
  simp only [aux_sym_104, Y]
  refine IsHomogeneous.sum _ _ _ fun α hα => ?_
  have aux_sym_8921 : ∑ m, α m = e := by
    have := he (mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  have := (isHomogeneous_X k (aux_decl_164 _ r (l, auxDef_6335 σ i α))).mul
    (IsHomogeneous.prod Finset.univ (fun m => (X (aux_decl_164 _ r (m, none)) : MvPolynomial _ k) ^ α m)
      (fun m => 1 * α m) fun m _ => (isHomogeneous_X _ _).pow _)
  simpa [aux_sym_8921] using this

theorem aeval_eq_of_mvpoly_lem_212 [Algebra k F] (σ : ι' → MvPolynomial (Fin (r + 1)) F) (z : Fin (r + 1) → F)
    (p : Fin (r + 1) × ι') : aeval (aux_sym_3969 z (auxDef_8043 σ)) (aux_sym_104 k σ p) = z p.1 * aeval z (σ p.2) := by
  have aux_sym_6589 : ∀ α ∈ (σ p.2).support, aux_sym_317 (auxDef_8043 σ) (auxDef_6335 σ p.2 α) = (σ p.2).coeff α := by
    intro α hα
    by_cases h1 : (σ p.2).coeff α = 1
    · simp [auxDef_6335, h1, aux_sym_317]
    · simp [auxDef_6335, hα, h1, aux_sym_317, auxDef_8043]
  have hnone : aux_sym_317 (auxDef_8043 σ) (none : AuxNs3155 (auxDef_35 σ)) = 1 := rfl
  simp only [aux_sym_104, Y, map_sum, map_mul, map_prod, map_pow, aeval_X]
  simp only [aux_sym_3969, Equiv.symm_apply_apply, hnone, mul_one]
  conv_rhs => rw [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [aux_sym_6589 α hα]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

theorem aeval_eq_zero_of_mvpoly_alg_hom_lem {K : Type} [Field K] [Algebra k K] [Algebra F K] (σ : ι' → MvPolynomial (Fin (r + 1)) F)
    (x : Fin (dim (auxDef_35 σ) r + 1) → K) (o : Fin (r + 1)) (ho : x (aux_decl_164 _ r (o, none)) = 1)
    (hc : ∀ s, x (aux_decl_164 _ r (o, some (s, 0))) = algebraMap F K (auxDef_8043 σ s))
    (hx : ∀ i, aeval x (aux_sym_104 k σ (o, i)) = 0) (i : ι') :
    aeval (fun l => x (aux_decl_164 _ r (l, none))) (σ i) = 0 := by
  have aux_sym_6589 : ∀ α ∈ (σ i).support, x (aux_decl_164 _ r (o, auxDef_6335 σ i α)) = algebraMap F K ((σ i).coeff α) := by
    intro α hα
    by_cases h1 : (σ i).coeff α = 1
    · simp [auxDef_6335, h1, ho]
    · simp [auxDef_6335, hα, h1, hc, auxDef_8043]
  have h := hx i
  simp only [aux_sym_104, Y, map_sum, map_mul, map_prod, map_pow, aeval_X] at h
  rw [← h, aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq']
  exact Finset.sum_congr rfl fun α hα => by rw [aux_sym_6589 α hα]

end AuxNs3019.AuxNs3294.AuxNs961
