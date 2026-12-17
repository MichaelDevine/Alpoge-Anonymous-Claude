module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly37

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.IntermediateFieldMvpolyNs28

open MvPolynomial aux_sym_5167.aux_sym_6953 aux_sym_5167.aux_sym_6953.AuxNs1303

section h_step_4113

variable {ι K : Type} [Field K] (T : ι → Prop) [DecidablePred T]

def auxDef_7085 (n : ι) (v : ι → K) : ι → K := fun i => if T i then v i / v n else v i

private theorem prod_lem_59 (n : ι) (v : ι → K) (aux_sym_6589 : v n ≠ 0) (m : ι →₀ ℕ) :
    m.prod (fun i e => v i ^ e) =
      v n ^ sumDef_235 T m * m.prod (fun i e => auxDef_7085 T n v i ^ e) := by
  unfold sumDef_235 Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold auxDef_7085
  dsimp only
  split_ifs
  · rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ aux_sym_6589)]
  · simp

theorem eval_of_mvpoly_lem_4 (n : ι) (D : ℕ) (E : MvPolynomial ι ℤ) (v : ι → K)
    (aux_sym_6589 : v n ≠ 0) (hD : ∀ m ∈ E.support, sumDef_235 T m ≤ D) :
    eval₂ (Int.castRingHom K) v (mvpoly_aux_4 T n D E) =
      v n ^ D * eval₂ (Int.castRingHom K) (auxDef_7085 T n v) E := by
  unfold mvpoly_aux_4
  conv_rhs => rw [E.as_sum]
  rw [eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval₂_monomial, eval₂_monomial,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), prod_lem_59 T n v aux_sym_6589 m]
  have h := hD m hm
  conv_rhs => rw [← Nat.add_sub_cancel' h, pow_add]
  ring

theorem eval_of_mvpoly_lem_18 (n : ι) (E : MvPolynomial ι ℤ) (v : ι → K) (aux_sym_6589 : v n ≠ 0) :
    eval₂ (Int.castRingHom K) v (mvpoly_aux_3 T n E) =
      v n ^ mvpolyDef_199 T E * eval₂ (Int.castRingHom K) (auxDef_7085 T n v) E :=
  eval_of_mvpoly_lem_4 T n _ E v aux_sym_6589 fun _ hm => Finset.le_sup (f := sumDef_235 T) hm

theorem eq_of_mvpoly_lem_31 (T' : ι → Prop) [DecidablePred T'] (n : ι) (D : ℕ)
    (E : MvPolynomial ι ℤ) (hn : ¬ T' n) (m : ι →₀ ℕ) (hm : m ∈ (mvpoly_aux_4 T n D E).support) :
    ∃ m₀ ∈ E.support, sumDef_235 T' m = sumDef_235 T' m₀ := by
  classical
  unfold mvpoly_aux_4 at hm
  obtain ⟨m₀, hm₀, hm'⟩ := Finset.mem_biUnion.1 (support_sum hm)
  refine ⟨m₀, hm₀, ?_⟩
  rw [Finset.mem_singleton.1 (support_monomial_subset hm')]
  unfold sumDef_235
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun i a b => by split_ifs <;> simp),
    Finsupp.sum_single_index (by simp)]
  simp [hn]

end h_step_4113

section Values

variable {𝒞 : Cone} {d₀ d' : ℕ}

def auxDef_979 (ζ : AuxNs1303 𝒞 d₀ d' → ℤ) : AuxNs1303 𝒞 d₀ d' → ℚ := fun l =>
  if aux_sym_8554 true l then ζ l / ζ (den true)
  else if aux_sym_8554 false l then ζ l / ζ (den false)
  else if aux_sym_4458 l then ζ l / ζ auxDef_3142 else ζ l

private theorem eval_eq_of_mvpoly_lem_13 {ι : Type} (ζ : ι → ℤ) (P : MvPolynomial ι ℤ) :
    ((eval ζ P : ℤ) : ℚ) = eval₂ (Int.castRingHom ℚ) (fun l => (ζ l : ℚ)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C, eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem aux_eq_lem_10501 (ζ : AuxNs1303 𝒞 d₀ d' → ℤ) :
    auxDef_7085 aux_sym_4458 auxDef_3142 (auxDef_7085 (aux_sym_8554 false) (den false)
      (auxDef_7085 (aux_sym_8554 true) (den true) fun l => (ζ l : ℚ))) = auxDef_979 ζ ∧
    auxDef_7085 (aux_sym_8554 true) (den true) (auxDef_7085 (aux_sym_8554 false) (den false)
      (auxDef_7085 aux_sym_4458 auxDef_3142 fun l => (ζ l : ℚ))) = auxDef_979 ζ := by
  constructor <;> funext l <;> rcases l with ⟨c, _ | _⟩ | (_ | _) | _ <;>
    (try cases c) <;> simp [auxDef_7085, auxDef_979, aux_sym_8554, aux_sym_4458, den, auxDef_3142]

theorem eval_ne_zero_lem_21 (ζ : AuxNs1303 𝒞 d₀ d' → ℤ) (h₁ : ζ (den true) ≠ 0)
    (h₂ : ζ (den false) ≠ 0) (h₃ : ζ auxDef_3142 ≠ 0) (E : mvpolyDef_152 𝒞 d₀ d') :
    ∃ u : ℚ, u ≠ 0 ∧
      ((eval ζ (auxDef_2382 E) : ℤ) : ℚ) = u * eval₂ (Int.castRingHom ℚ) (auxDef_979 ζ) E := by
  have e₁ : ((ζ (den true) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₁
  have e₂ : auxDef_7085 (aux_sym_8554 true) (den true) (fun l => (ζ l : ℚ)) (den false) =
      ζ (den false) := by simp [auxDef_7085, aux_sym_8554, den]
  have e₃ : auxDef_7085 (aux_sym_8554 false) (den false)
      (auxDef_7085 (aux_sym_8554 true) (den true) fun l => (ζ l : ℚ)) auxDef_3142 = ζ auxDef_3142 := by
    simp [auxDef_7085, aux_sym_8554, auxDef_3142]
  have e₂' : ((ζ (den false) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₂
  have h_step_17651 : ((ζ auxDef_3142 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₃
  unfold auxDef_2382
  rw [eval_eq_of_mvpoly_lem_13, eval_of_mvpoly_lem_18 _ _ _ _ ?h1, eval_of_mvpoly_lem_18 _ _ _ _ ?h2,
    eval_of_mvpoly_lem_18 _ _ _ _ ?h3, (aux_eq_lem_10501 ζ).1, e₂, e₃, ← mul_assoc, ← mul_assoc]
  · refine ⟨_, ?_, rfl⟩
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ e₁) (pow_ne_zero _ e₂')) (pow_ne_zero _ h_step_17651)
  case h1 => exact e₁
  case h2 => rw [e₂]; exact e₂'
  case h3 => rw [e₃]; exact h_step_17651

theorem eval_lem_16 (ζ : AuxNs1303 𝒞 d₀ d' → ℤ) (h₁ : ζ (den true) ≠ 0)
    (h₂ : ζ (den false) ≠ 0) (h₃ : ζ auxDef_3142 ≠ 0) (E E' : mvpolyDef_152 𝒞 d₀ d') :
    ((eval ζ (auxDef_7822 E E') : ℤ) : ℚ) =
      (ζ (den true) : ℚ) ^ max (mvpolyDef_199 (aux_sym_8554 true) E)
          (mvpolyDef_199 (aux_sym_8554 true) E') *
        (ζ (den false) : ℚ) ^ max (mvpolyDef_199 (aux_sym_8554 false) E)
          (mvpolyDef_199 (aux_sym_8554 false) E') *
        (ζ auxDef_3142 : ℚ) ^ max (mvpolyDef_199 aux_sym_4458 E)
          (mvpolyDef_199 aux_sym_4458 E') *
        eval₂ (Int.castRingHom ℚ) (auxDef_979 ζ) E := by
  have e₁ : ((ζ auxDef_3142 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₃
  have e₂ : auxDef_7085 aux_sym_4458 auxDef_3142 (fun l => (ζ l : ℚ)) (den false) =
      ζ (den false) := by simp [auxDef_7085, aux_sym_4458, den]
  have e₃ : auxDef_7085 (aux_sym_8554 false) (den false)
      (auxDef_7085 aux_sym_4458 auxDef_3142 fun l => (ζ l : ℚ)) (den true) = ζ (den true) := by
    simp [auxDef_7085, aux_sym_8554, aux_sym_4458, den]
  have e₂' : ((ζ (den false) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₂
  have e₁' : ((ζ (den true) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₁
  have hnot : ¬ aux_sym_4458 (den false : AuxNs1303 𝒞 d₀ d') ∧
      ¬ aux_sym_4458 (den true : AuxNs1303 𝒞 d₀ d') ∧
      ¬ aux_sym_8554 false (den true : AuxNs1303 𝒞 d₀ d') := by
    simp [aux_sym_4458, aux_sym_8554, den]
  unfold auxDef_7822
  rw [eval_eq_of_mvpoly_lem_13, eval_of_mvpoly_lem_4 _ _ _ _ _ ?v1 ?d1, eval_of_mvpoly_lem_4 _ _ _ _ _ ?v2 ?d2,
    eval_of_mvpoly_lem_4 _ _ _ _ _ ?v3 ?d3, (aux_eq_lem_10501 ζ).2, e₂, e₃]
  · ring
  case v1 => exact e₁
  case v2 => rw [e₂]; exact e₂'
  case v3 => rw [e₃]; exact e₁'
  case d3 =>
    intro m hm
    exact le_max_of_le_left (Finset.le_sup (f := sumDef_235 _) hm)
  case d2 =>
    intro m hm
    obtain ⟨m₀, hm₀, hd⟩ := eq_of_mvpoly_lem_31 _ _ _ _ _ hnot.2.2 m hm
    rw [hd]
    exact le_max_of_le_left (Finset.le_sup (f := sumDef_235 _) hm₀)
  case d1 =>
    intro m hm
    obtain ⟨m₁, hm₁, hd₁⟩ := eq_of_mvpoly_lem_31 _ _ _ _ _ hnot.1 m hm
    obtain ⟨m₀, hm₀, hd₀⟩ := eq_of_mvpoly_lem_31 _ _ _ _ _ hnot.2.1 m₁ hm₁
    rw [hd₁, hd₀]
    exact le_max_of_le_left (Finset.le_sup (f := sumDef_235 _) hm₀)

end Values

section Norms

open Polynomial

theorem eq_of_poly_ring_hom_lem_31 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {c : R[X]}
    (hc : c.Monic) (d : ℕ) (h : R[X]) (i : Fin d) :
    f (polyCoeffDef_13 c d h i) = polyCoeffDef_13 (c.map f) d (h.map f) i := by
  simp only [polyCoeffDef_13]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f hc]

theorem eq_of_poly_ring_hom_lem_37 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {c : R[X]}
    (hc : c.Monic) (d : ℕ) (h : R[X]) :
    f (aux_sym_9797 c d h) = aux_sym_9797 (c.map f) d (h.map f) := by
  simp only [aux_sym_9797]
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [polyMatrixDef_5, eq_of_poly_ring_hom_lem_31 f hc]

theorem eq_zero_of_poly_aeval_lem {K L : Type*} [Field K] [Field L] [Algebra K L] {θ : L}
    (d : ℕ) (h : K[X]) (hh : aeval θ h = 0) (i : Fin d) : polyCoeffDef_13 (minpoly K θ) d h i = 0 := by
  simp only [polyCoeffDef_13]
  by_cases hi : IsIntegral K θ
  · rw [(Polynomial.modByMonic_eq_zero_iff_dvd (minpoly.monic hi)).2 (minpoly.dvd K θ hh)]
    simp
  · have h0 : h = 0 := by
      have := minpoly.dvd K θ hh
      rwa [minpoly.eq_zero hi, zero_dvd_iff] at this
    simp [h0]

private theorem coeff_aeval_eq_of_poly_lem {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {θ : L} (b : Module.Basis (Fin (minpoly K θ).natDegree) K L)
    (hb : ∀ i, b i = θ ^ (i : ℕ)) (p : K[X]) (i : Fin (minpoly K θ).natDegree) :
    b.repr (aeval θ p) i = (p %ₘ minpoly K θ).coeff i := by
  have hi : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  have hm := minpoly.monic hi
  rw [← aeval_modByMonic_eq_self_of_root (minpoly.aeval K θ)]
  have aux_sym_8921 : (p %ₘ minpoly K θ).natDegree < (minpoly K θ).natDegree :=
    natDegree_modByMonic_lt p hm (minpoly.ne_one K θ)
  rw [aeval_eq_sum_range' aux_sym_8921, ← Fin.sum_univ_eq_sum_range
    (fun k => (p %ₘ minpoly K θ).coeff k • θ ^ k)]
  simp_rw [← hb]
  rw [b.repr_sum_self]

theorem finrank_norm_eq_of_intermediate_field_lem_3 {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    {θ : L} (hθ : IntermediateField.adjoin K {θ} = ⊤) (h : K[X]) :
    aux_sym_9797 (minpoly K θ) (Module.finrank K L) h = Algebra.norm K (aeval θ h) := by
  have hi : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  have hn : Module.finrank K L = (minpoly K θ).natDegree := by
    have := IntermediateField.adjoin.finrank hi
    rwa [hθ, IntermediateField.finrank_top'] at this
  let b : Module.Basis (Fin (minpoly K θ).natDegree) K L :=
    basisOfLinearIndependentOfCardEqFinrank' _ (linearIndependent_pow θ) (by simp [hn])
  have hb : ∀ i, b i = θ ^ (i : ℕ) := fun i => by
    simp [b]
  rw [hn, Algebra.norm_eq_matrix_det b]
  simp only [aux_sym_9797]
  congr 1
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, hb, ← aeval_X_pow (R := K), ← map_mul,
    coeff_aeval_eq_of_poly_lem b hb]
  simp [polyMatrixDef_5, polyCoeffDef_13, mul_comm]

end Norms

section Homogeneous

theorem aeval_eq_of_mvpoly_lem_183 {σ A : Type*} [CommRing A] (w : σ → ℕ) (s : A) (z : σ → A) {m : ℕ}
    (H : MvPolynomial σ ℤ) (hH : H.IsWeightedHomogeneous w m) :
    aeval (fun v => s ^ w v * z v) H = s ^ m * aeval z H := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = m := hH (mem_support_iff.mp hd)
  have hp : ∏ i ∈ d.support, (s ^ w i * z i) ^ d i =
      s ^ Finsupp.weight w d * ∏ i ∈ d.support, z i ^ d i := by
    simp only [mul_pow, ← pow_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 2
    rw [Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  rw [hp, hw]
  ring

theorem aeval_eq_zero_of_mvpoly_ideal_lem_4 {σ A : Type*} [CommRing A] (w : σ → ℕ) (s : A) (z : σ → A)
    (I : Ideal (MvPolynomial σ ℤ))
    (hI : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent w m G ∈ I) (hz : ∀ G ∈ I, aeval z G = 0)
    (G : MvPolynomial σ ℤ) (hG : G ∈ I) : aeval (fun v => s ^ w v * z v) G = 0 := by
  have hfin := weightedHomogeneousComponent_finsupp (w := w) G
  rw [← sum_weightedHomogeneousComponent w G, finsum_eq_sum _ hfin, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [aeval_eq_of_mvpoly_lem_183 w s z _ (weightedHomogeneousComponent_isWeightedHomogeneous m G),
    hz _ (hI G hG m), mul_zero]

end Homogeneous

section Main

def auxDef_4861 {𝒞 : Cone} {d₀ d' : ℕ} (ζ : AuxNs1303 𝒞 d₀ d' → ℤ) : mvpolyDef_152 𝒞 d₀ d' →+* ℚ :=
  eval₂Hom (Int.castRingHom ℚ) (auxDef_979 ζ)

def polyRingHomAevalDef_2 {𝒞 : Cone} {d₀ d' : ℕ} {L' : Type} [Field L'] [Algebra ℚ L']
    (ζ : AuxNs1303 𝒞 d₀ d' → ℤ) (θ : L') : Polynomial (mvpolyDef_152 𝒞 d₀ d') →+* L' :=
  (Polynomial.aeval θ).toRingHom.comp (Polynomial.mapRingHom (auxDef_4861 ζ))

variable {𝒞 : Cone} {d₀ d' : ℕ} {L L' : Type} [Field L] [Field L'] [Algebra ℚ L']
  [Algebra L L']

theorem poly_aeval_eq_lem_28 (ζ : AuxNs1303 𝒞 d₀ d' → ℤ) (θ : L')
    (h : Polynomial (mvpolyDef_152 𝒞 d₀ d')) :
    polyRingHomAevalDef_2 ζ θ h = Polynomial.aeval θ (h.map (auxDef_4861 ζ)) := rfl

@[simp] theorem poly_alg_hom_eq_lem_14 (ζ : AuxNs1303 𝒞 d₀ d' → ℤ) (θ : L') (p : mvpolyDef_152 𝒞 d₀ d') :
    polyRingHomAevalDef_2 ζ θ (Polynomial.C p) = algebraMap ℚ L' (auxDef_4861 ζ p) := by
  simp [poly_aeval_eq_lem_28]

@[simp] theorem poly_eq_lem_95 (ζ : AuxNs1303 𝒞 d₀ d' → ℤ) (θ : L') :
    polyRingHomAevalDef_2 ζ θ (Polynomial.X) = θ := by
  simp [poly_aeval_eq_lem_28]

@[simp] theorem aux_eq_lem_5772 (ζ : AuxNs1303 𝒞 d₀ d' → ℤ) (l : AuxNs1303 𝒞 d₀ d') :
    auxDef_4861 ζ (X l) = auxDef_979 ζ l := by
  simp [auxDef_4861]

theorem aux_eq_lem_9762 (ζ : AuxNs1303 𝒞 d₀ d' → ℤ) {c : Bool} {l : AuxNs1303 𝒞 d₀ d'}
    (hl : aux_sym_8554 c l) : auxDef_979 ζ l = ζ l / ζ (den c) := by
  rcases l with ⟨c', _ | _⟩ | _ <;> simp only [aux_sym_8554] at hl
  subst hl
  cases c' <;> simp [auxDef_979, aux_sym_8554, den]

theorem aux_eq_lem_16430 (ζ : AuxNs1303 𝒞 d₀ d' → ℤ) {l : AuxNs1303 𝒞 d₀ d'}
    (hl : aux_sym_4458 l) : auxDef_979 ζ l = ζ l / ζ auxDef_3142 := by
  rcases l with _ | (_ | _) | _ <;> simp [aux_sym_4458] at hl
  simp [auxDef_979, aux_sym_8554, aux_sym_4458]

@[simp] theorem aux_eq_lem_5986 (ζ : AuxNs1303 𝒞 d₀ d' → ℤ) (c : Bool) :
    auxDef_979 ζ (den c) = ζ (den c) := by
  simp [auxDef_979, aux_sym_8554, aux_sym_4458, den]

theorem aux_eq_lem_7545 (ζ : AuxNs1303 𝒞 d₀ d' → ℤ) (θ α : L') (n : ℤ) (N : Fin d' → ℤ)
    (w : Fin d' → mvpolyDef_152 𝒞 d₀ d') (hw : ∀ k, auxDef_4861 ζ (w k) = (N k : ℚ) / n)
    (hα : sumDef_120 θ n N α) : polyRingHomAevalDef_2 ζ θ (polySumDef_26 w) = α := by
  rw [hα, polySumDef_26]
  simp [map_sum, hw]

theorem alg_hom_eq_lem_164 (ζ : AuxNs1303 𝒞 d₀ d' → ℤ) (c : Bool) (θ' : L') (θ α : L) (n : ℤ)
    (N : Fin d₀ → ℤ) (w : Fin d₀ → mvpolyDef_152 𝒞 d₀ d')
    (hprim : polyRingHomAevalDef_2 ζ θ' (polyDef_29 c) = algebraMap L L' θ)
    (hw : ∀ k, auxDef_4861 ζ (w k) = (N k : ℚ) / n) (hα : sumDef_120 θ n N α) :
    polyRingHomAevalDef_2 ζ θ' (polySumDef_10 c w) = algebraMap L L' α := by
  rw [hα, polySumDef_10]
  simp [map_sum, hw, hprim]

theorem poly_aeval_eq_lem_34 (ζ : AuxNs1303 𝒞 d₀ d' → ℤ) (θ : L')
    (p q : Polynomial (mvpolyDef_152 𝒞 d₀ d')) :
    polyRingHomAevalDef_2 ζ θ (p.comp q) = Polynomial.aeval (polyRingHomAevalDef_2 ζ θ q) (p.map (auxDef_4861 ζ)) := by
  simp [poly_aeval_eq_lem_28, Polynomial.map_comp, Polynomial.aeval_comp]

theorem aeval_eq_of_mvpoly_poly_lem (ζ : AuxNs1303 𝒞 d₀ d' → ℤ) (θ : L')
    (x : 𝒞.θ ⊕ 𝒞.η → Polynomial (mvpolyDef_152 𝒞 d₀ d')) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    polyRingHomAevalDef_2 ζ θ (aeval x G) = aeval (fun v => polyRingHomAevalDef_2 ζ θ (x v)) G := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem aux_eq_lem_4073 (ζ : AuxNs1303 𝒞 d₀ d' → ℤ) (c : Bool) (θ : L')
    (h : minpoly ℚ θ = polySumDef_6 d' (ζ (den c)) (fun k => ζ (auxDef_8348 c k))) :
    (polySumDef_4 c).map (auxDef_4861 ζ) = minpoly ℚ θ := by
  rw [h, polySumDef_4, polySumDef_6]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, aux_eq_lem_5772]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [aux_eq_lem_9762 ζ (c := c) (l := auxDef_8348 c k) (by simp [aux_sym_8554, auxDef_8348])]

theorem aux_eq_lem_8629 [Algebra ℚ L] (ζ : AuxNs1303 𝒞 d₀ d' → ℤ) (c : Bool) (θ : L)
    (h : minpoly ℚ θ = polySumDef_6 d₀ (ζ (den c)) (fun k => ζ (auxDef_10853 c k))) :
    (polySumDef_16 c).map (auxDef_4861 ζ) = minpoly ℚ θ := by
  rw [h, polySumDef_16, polySumDef_6]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, aux_eq_lem_5772]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [aux_eq_lem_9762 ζ (c := c) (l := auxDef_10853 c k) (by simp [aux_sym_8554, auxDef_10853])]

theorem poly_lem_93 (c : Bool) : (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic := by
  rw [polySumDef_4]
  exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

end Main

end aux_sym_5167.aux_sym_6953.IntermediateFieldMvpolyNs28
