import Proofs.IntermediateField.IntermediateFieldPolyMatrixMem

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs6452
open Polynomial Module Algebra IntermediateField
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

theorem aux_eq_lem_6292 (x y : L) (G : K[X][Y]) :
    aevalAeval x y G = (G.map (aeval x).toRingHom).eval y := by
  induction G using Polynomial.induction_on with
  | C a => simp [aevalAeval]
  | add p q hp hq => rw [map_add, hp, hq, Polynomial.map_add, eval_add]
  | monomial n a _ => simp [aevalAeval]

theorem aux_lem_611 (c : AuxStruct121 K L m) (G : K[X][Y]) : c.val G = (G.map (aeval c.φ).toRingHom).eval c.z :=
  aux_eq_lem_6292 _ _ _

theorem poly_aeval_eq_lem_12 (c : AuxStruct121 K L m) (q : K[X]) : c.val (Polynomial.C q) = aeval c.φ q := by
  simp [aux_lem_611]

theorem aeval_mem_lem_26 {R : Subring K} {s : Set L} {φ : L} (hφ : φ ∈ s) {p : K[X]}
    (hp : ∀ n, p.coeff n ∈ R) : aeval φ p ∈ gen R s := by
  rw [aeval_eq_sum_range]
  exact Subring.sum_mem _ fun n _ => by
    rw [Algebra.smul_def]
    exact Subring.mul_mem _ (alg_hom_mem_of_subring_lem (hp n)) (Subring.pow_mem _ (aux_sym_6336 hφ) _)

theorem aux_mem_lem_1421 {R : Subring K} (c : AuxStruct121 K L m) {p : K[X][Y]} (hp : ∀ i j, (p.coeff i).coeff j ∈ R) :
    c.val p ∈ c.ring R := by
  rw [aux_lem_611, eval_eq_sum_range]
  refine Subring.sum_mem _ fun i _ => Subring.mul_mem _ ?_ (Subring.pow_mem _ (aux_sym_6336 (by simp)) _)
  rw [coeff_map]
  exact aeval_mem_lem_26 (by simp) (hp i)

variable [CharZero K]

theorem mem_of_trace_subring_lem_2 {f : L} (B : PowerBasis K⟮f⟯ L) [FiniteDimensional K⟮f⟯ L] (R : Subring K)
    (c : AuxStruct121 K L m) (hφ : c.φ = f) (hz : c.z = B.gen)
    (hD : ((discr K⟮f⟯ B.basis : K⟮f⟯) : L)⁻¹ ∈ c.ring R)
    (hM : ∀ i j : Fin B.dim, ((trace K⟮f⟯ L (B.gen ^ (i : ℕ) * B.gen ^ (j : ℕ)) : K⟮f⟯) : L) ∈ gen R {f})
    {y : L} (hy : ∀ i : Fin B.dim, ((trace K⟮f⟯ L (y * B.gen ^ (i : ℕ)) : K⟮f⟯) : L) ∈ gen R {f}) :
    y ∈ c.ring R := by
  have h1 := mem_of_trace_subring_lem B (gen R {f}) hM hy
  have h2 : Subring.closure ((gen R {f} : Set L) ∪ {B.gen}) ≤ c.ring R := by
    rw [Subring.closure_le]
    rintro x (hx | hx)
    · exact aux_lem_3770 le_rfl (by simp [hφ]) hx
    · rw [Set.mem_singleton_iff] at hx
      exact aux_sym_6336 (by simp [hz, hx])
  have h0 : ((discr K⟮f⟯ B.basis : K⟮f⟯) : L) ≠ 0 := by
    simpa using discr_not_zero_of_basis K⟮f⟯ B.basis
  have := Subring.mul_mem _ hD (h2 h1)
  rwa [← mul_assoc, inv_mul_cancel₀ h0, one_mul] at this

end aux_sym_5167.AuxNs99.AuxNs6452
