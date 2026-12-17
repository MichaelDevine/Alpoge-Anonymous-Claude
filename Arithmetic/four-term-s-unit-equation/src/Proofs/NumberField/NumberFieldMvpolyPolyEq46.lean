import Proofs.NumberField.NumberFieldPlaceValuation20
import Proofs.NumberField.NumberFieldPolyFinrank30

noncomputable section

namespace aux_sym_5167.AuxNs2095

open NumberField IsDedekindDomain Height Module aux_sym_5167.aux_sym_6426 aux_sym_5167.aux_sym_6426.Field aux_sym_5167.AuxNs899 aux_sym_5167.AuxNs1900

namespace AuxNs2390

theorem aeval_eq_of_mvpoly_lem_2 {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {n : ℕ}
    {G : MvPolynomial (Fin 4) k} (hG : G.IsHomogeneous n) (c : A) (x : Fin 4 → A) :
    MvPolynomial.aeval (fun i => c * x i) G = c ^ n * MvPolynomial.aeval x G := by
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i, d i = n := by
    rw [hG.degree_eq_sum_deg_support hd]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)).symm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

theorem eval_lem_21 {k L : Type} [Field k] [Field L] [Algebra k L] (G : MvPolynomial (Fin 4) k)
    (u v : Fin 4 → k) (t : L) (ht : Transcendental k t)
    (h : MvPolynomial.aeval (fun i => t * algebraMap k L (u i) + algebraMap k L (v i)) G = 0)
    (r : k) : MvPolynomial.eval (fun i => r * u i + v i) G = 0 := by
  set p : Polynomial k :=
    MvPolynomial.aeval (fun i => Polynomial.C (u i) * Polynomial.X + Polynomial.C (v i)) G
    with h_step_12248
  have h1 : Polynomial.aeval t p =
      MvPolynomial.aeval (fun i => t * algebraMap k L (u i) + algebraMap k L (v i)) G := by
    rw [h_step_12248, MvPolynomial.comp_aeval_apply]
    refine congrArg (fun f => MvPolynomial.aeval f G) (funext fun i => ?_)
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    ring
  have hp : p = 0 := (transcendental_iff.mp ht) p (h1.trans h)
  have h2 := MvPolynomial.comp_aeval_apply
    (fun i => Polynomial.C (u i) * Polynomial.X + Polynomial.C (v i)) (Polynomial.aeval r) G
  rw [← h_step_12248, hp, map_zero] at h2
  have hf : (fun i => r * u i + v i) =
      fun i => Polynomial.aeval r (Polynomial.C (u i) * Polynomial.X + Polynomial.C (v i)) := by
    funext i
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self,
      RingHom.id_apply]
    ring
  rw [← MvPolynomial.aeval_eq_eval, hf, ← h2]

theorem aux_lem_21723 {k L : Type} [Field k] [Field L] [Algebra k L] (ζ η : k)
    (a : Fin 4 → L) (h_step_13865 : AuxNs2755 k a) (h0 : a 0 = ζ • a 1) (h2 : a 2 = η • a 3) :
    Transcendental k (a 1 / a 3) := by
  intro hs
  obtain ⟨i, j, hij⟩ := h_step_13865
  apply hij
  set c : Fin 4 → k := ![ζ, 1, η, 1] with hc
  set b : Fin 4 → L := ![a 1, a 1, a 3, a 3] with hb
  have hab : ∀ i, a i = algebraMap k L (c i) * b i := by
    intro i
    fin_cases i <;> simp [c, b, h0, h2, Algebra.smul_def]
  have hz : ∀ y : L, IsAlgebraic k (y / y) := by
    intro y
    by_cases hy : y = 0
    · simp [hy, isAlgebraic_zero]
    · simp [hy, isAlgebraic_one]
  have h_step_51704 : ∀ i j, IsAlgebraic k (b i / b j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [b] <;>
      first | exact hz _ | exact hs | (rw [← inv_div]; exact hs.inv)
  rw [hab i, hab j, mul_div_mul_comm, ← map_div₀]
  exact (isAlgebraic_algebraMap _).mul (h_step_51704 i j)

end AuxNs2390

theorem AuxNs2390 : auxDef_4126 := by
  intro k L _ _ _ ζ η a h_step_13865 h_step_39849
  obtain ⟨h0, h2⟩ := h_step_39849
  have ht := aux_sym_5167.AuxNs2095.AuxNs2390.aux_lem_21723 ζ η a h_step_13865 h0 h2
  obtain ⟨aux_sym_4153, aux_sym_8664⟩ := div_ne_zero_iff.mp ht.ne_zero
  have ht' : Transcendental k (a 3 / a 1) := fun h => ht (by rw [← inv_div]; exact h.inv)
  set u : Fin 4 → k := ![ζ, 1, 0, 0] with hu
  set v : Fin 4 → k := ![0, 0, η, 1] with aux_sym_6589
  ext x
  simp only [aux_decl_194, Set.mem_ofPred_eq, auxDef_2049, smul_eq_mul]
  constructor
  · intro hx
    constructor
    · have := hx 1 (MvPolynomial.X 0 - MvPolynomial.C ζ * MvPolynomial.X 1)
        ((MvPolynomial.isHomogeneous_X _ _).sub ((MvPolynomial.isHomogeneous_X _ _).C_mul ζ))
        (by simp [h0, Algebra.smul_def])
      simp only [map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C] at this
      exact sub_eq_zero.mp this
    · have := hx 1 (MvPolynomial.X 2 - MvPolynomial.C η * MvPolynomial.X 3)
        ((MvPolynomial.isHomogeneous_X _ _).sub ((MvPolynomial.isHomogeneous_X _ _).C_mul η))
        (by simp [h2, Algebra.smul_def])
      simp only [map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C] at this
      exact sub_eq_zero.mp this
  · rintro ⟨hx0, hx2⟩ n G hG h_step_16401
    have e1 : a = fun i => a 3 * ((a 1 / a 3) * algebraMap k L (u i) + algebraMap k L (v i)) := by
      funext i
      fin_cases i <;> simp [u, v, h0, h2, Algebra.smul_def] <;> field_simp
    have e2 : a = fun i => a 1 * ((a 3 / a 1) * algebraMap k L (v i) + algebraMap k L (u i)) := by
      funext i
      fin_cases i <;> simp [u, v, h0, h2, Algebra.smul_def] <;> field_simp
    have aux_sym_2961 : MvPolynomial.aeval
        (fun i => (a 1 / a 3) * algebraMap k L (u i) + algebraMap k L (v i)) G = 0 := by
      have hG' := h_step_16401
      rw [e1, aux_sym_5167.AuxNs2095.AuxNs2390.aeval_eq_of_mvpoly_lem_2 hG] at hG'
      exact (mul_eq_zero.mp hG').resolve_left (pow_ne_zero _ aux_sym_8664)
    have aux_sym_7560 : MvPolynomial.aeval
        (fun i => (a 3 / a 1) * algebraMap k L (v i) + algebraMap k L (u i)) G = 0 := by
      have hG' := h_step_16401
      rw [e2, aux_sym_5167.AuxNs2095.AuxNs2390.aeval_eq_of_mvpoly_lem_2 hG] at hG'
      exact (mul_eq_zero.mp hG').resolve_left (pow_ne_zero _ aux_sym_4153)
    by_cases hx3 : x 3 = 0
    · have ex : x = fun i => x 1 * (0 * v i + u i) := by
        funext i
        fin_cases i <;> simp [u, v, hx0, hx2, hx3, mul_comm]
      rw [ex, ← MvPolynomial.aeval_eq_eval, aux_sym_5167.AuxNs2095.AuxNs2390.aeval_eq_of_mvpoly_lem_2 hG,
        MvPolynomial.aeval_eq_eval,
        aux_sym_5167.AuxNs2095.AuxNs2390.eval_lem_21 G v u _ ht' aux_sym_7560 0, mul_zero]
    · have ex : x = fun i => x 3 * ((x 1 / x 3) * u i + v i) := by
        funext i
        fin_cases i <;> simp [u, v, hx0, hx2] <;> field_simp
      rw [ex, ← MvPolynomial.aeval_eq_eval, aux_sym_5167.AuxNs2095.AuxNs2390.aeval_eq_of_mvpoly_lem_2 hG,
        MvPolynomial.aeval_eq_eval,
        aux_sym_5167.AuxNs2095.AuxNs2390.eval_lem_21 G u v _ ht aux_sym_2961 _, mul_zero]

end aux_sym_5167.AuxNs2095
