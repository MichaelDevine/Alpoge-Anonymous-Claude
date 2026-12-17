module
public import Proofs.MvPolynomial.MvpolyPolyDet
public import Proofs.WittVector.WittMvpolyFinrankLt

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem coeff_finsupp_eq_of_mvpoly_lem_9 {σ R : Type} [CommSemiring R] {w : σ → ℝ}
    {G : MvPolynomial σ R} {g : ℝ} (hG : G.IsWeightedHomogeneous w g) (A : MvPolynomial σ R) (c : ℝ)
    (d : σ →₀ ℕ) :
    (G * weightedHomogeneousComponent w c A).coeff d =
      if Finsupp.weight w d = g + c then (G * A).coeff d else 0 := by
  classical
  split_ifs with h
  · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    split_ifs with h2
    · rfl
    · by_cases h_step_41509 : G.coeff x.1 = 0
      · rw [h_step_41509, zero_mul, zero_mul]
      · exfalso
        apply h2
        have hx' : x.1 + x.2 = d := by simpa using hx
        rw [← hx', map_add, hG h_step_41509] at h
        linarith
  · rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    split_ifs with h2
    · by_cases h_step_41509 : G.coeff x.1 = 0
      · rw [h_step_41509, zero_mul]
      · exfalso
        apply h
        have hx' : x.1 + x.2 = d := by simpa using hx
        rw [← hx', map_add, hG h_step_41509, h2]
    · rw [mul_zero]

theorem aux_lem_6975 : primeFinsetSumDef_2 := by
  intro p _ ω n F G A w g hF hG hsum
  classical
  have hom : ∀ {Q : AuxStruct4 (aux_sym_7328 p) aux_decl_560} {γ : ℝ}, Q ∈ submoduleDef_85 p aux_decl_560 (aux_sym_7328 p) ω γ →
      Q.IsWeightedHomogeneous (fun v : aux_sym_384 aux_decl_560 => ω v.1.1 * aux_sym_3308 p v) γ :=
    fun h _ hd => aux_iff_lem_956.1 h _ (mem_support_iff.2 hd)
  refine ⟨fun j => weightedHomogeneousComponent (fun v : aux_sym_384 aux_decl_560 => ω v.1.1 * aux_sym_3308 p v) (w - g j) (A j),
    fun j => aux_sym_6919.2 fun m hm =>
      (weightedHomogeneousComponent_isWeightedHomogeneous _ _ (mem_support_iff.1 hm)).le, ?_⟩
  refine MvPolynomial.ext _ _ fun d => ?_
  have key := fun j => coeff_finsupp_eq_of_mvpoly_lem_9 (hom (hG j)) (A j) (w - g j) d
  simp only [MvPolynomial.coeff_sum]
  by_cases h : Finsupp.weight (fun v : aux_sym_384 aux_decl_560 => ω v.1.1 * aux_sym_3308 p v) d = w
  · have e : ∀ j ∈ Finset.range (n + 1), (G j *
        weightedHomogeneousComponent (fun v : aux_sym_384 aux_decl_560 => ω v.1.1 * aux_sym_3308 p v) (w - g j) (A j)).coeff d =
        (G j * A j).coeff d := fun j _ => by
      rw [key j]
      exact if_pos (by rw [h]; ring)
    rw [Finset.sum_congr rfl e, hsum, MvPolynomial.coeff_sum]
  · have e : ∀ j ∈ Finset.range (n + 1), (G j *
        weightedHomogeneousComponent (fun v : aux_sym_384 aux_decl_560 => ω v.1.1 * aux_sym_3308 p v) (w - g j) (A j)).coeff d = 0 :=
      fun j _ => by
        rw [key j]
        exact if_neg fun h' => h (by linarith)
    rw [Finset.sum_congr rfl e, Finset.sum_const_zero]
    by_contra aux_sym_8036
    exact h (hom hF aux_sym_8036)

end aux_sym_5167.AuxNs191.aux_sym_9507
