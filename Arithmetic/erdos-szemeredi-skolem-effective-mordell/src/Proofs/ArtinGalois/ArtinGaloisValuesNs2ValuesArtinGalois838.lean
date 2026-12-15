module
public import Proofs.AbelianHeights.DataWittPoly

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.ArtinGaloisValuesNs2

open MvPolynomial Arithmetic2.AbelianHeights Arithmetic2.AbelianHeights.SharpForm

section h_step_hyp_4684

variable {ι K : Type} [Field K] (T : ι → Prop) [DecidablePred T]

def artinGaloisDef_838 (n : ι) (v : ι → K) : ι → K := fun i => if T i then v i / v n else v i

private theorem artin_galois_eq_lem_5022 (n : ι) (v : ι → K) (core_arithmetic_eq_lem_15176 : v n ≠ 0) (m : ι →₀ ℕ) :
    m.prod (fun i e => v i ^ e) =
      v n ^ mvpolyPolyDef_1424 T m * m.prod (fun i e => artinGaloisDef_838 T n v i ^ e) := by
  unfold mvpolyPolyDef_1424 Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold artinGaloisDef_838
  dsimp only
  split_ifs
  · rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ core_arithmetic_eq_lem_15176)]
  · simp

theorem artin_galois_eq_of_mvpoly_poly_lem_52 (n : ι) (D : ℕ) (E : MvPolynomial ι ℤ) (v : ι → K)
    (core_arithmetic_eq_lem_15176 : v n ≠ 0) (hD : ∀ m ∈ E.support, mvpolyPolyDef_1424 T m ≤ D) :
    eval₂ (Int.castRingHom K) v (combinatorics_graph_prop_of_mvpoly_poly_lem_138 T n D E) =
      v n ^ D * eval₂ (Int.castRingHom K) (artinGaloisDef_838 T n v) E := by
  unfold combinatorics_graph_prop_of_mvpoly_poly_lem_138
  conv_rhs => rw [E.as_sum]
  rw [eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval₂_monomial, eval₂_monomial,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), artin_galois_eq_lem_5022 T n v core_arithmetic_eq_lem_15176 m]
  have h := hD m hm
  conv_rhs => rw [← Nat.add_sub_cancel' h, pow_add]
  ring

theorem artin_galois_eq_of_mvpoly_poly_lem_358 (n : ι) (E : MvPolynomial ι ℤ) (v : ι → K) (core_arithmetic_eq_lem_15176 : v n ≠ 0) :
    eval₂ (Int.castRingHom K) v (combinatorics_graph_prop_of_mvpoly_poly_lem_94 T n E) =
      v n ^ suppMvpolyPolyDef_2 T E * eval₂ (Int.castRingHom K) (artinGaloisDef_838 T n v) E :=
  artin_galois_eq_of_mvpoly_poly_lem_52 T n _ E v core_arithmetic_eq_lem_15176 fun _ hm => Finset.le_sup (f := mvpolyPolyDef_1424 T) hm

theorem supp_exists_of_mvpoly_poly_lem_6 (T' : ι → Prop) [DecidablePred T'] (n : ι) (D : ℕ)
    (E : MvPolynomial ι ℤ) (hn : ¬ T' n) (m : ι →₀ ℕ) (hm : m ∈ (combinatorics_graph_prop_of_mvpoly_poly_lem_138 T n D E).support) :
    ∃ m₀ ∈ E.support, mvpolyPolyDef_1424 T' m = mvpolyPolyDef_1424 T' m₀ := by
  classical
  unfold combinatorics_graph_prop_of_mvpoly_poly_lem_138 at hm
  obtain ⟨m₀, hm₀, hm'⟩ := Finset.mem_biUnion.1 (support_sum hm)
  refine ⟨m₀, hm₀, ?_⟩
  rw [Finset.mem_singleton.1 (support_monomial_subset hm')]
  unfold mvpolyPolyDef_1424
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun i a b => by split_ifs <;> simp),
    Finsupp.sum_single_index (by simp)]
  simp [hn]

end h_step_hyp_4684

section Values

variable {𝒞 : Cone} {d₀ d' : ℕ}

def mvpolyPolyDef_124 (ζ : SharpForm 𝒞 d₀ d' → ℤ) : SharpForm 𝒞 d₀ d' → ℚ := fun l =>
  if absDef_458 true l then ζ l / ζ (den true)
  else if absDef_458 false l then ζ l / ζ (den false)
  else if absDef_244 l then ζ l / ζ wittSubspaceDef_268 else ζ l

private theorem artin_galois_eq_of_mvpoly_poly_lem_66 {ι : Type} (ζ : ι → ℤ) (P : MvPolynomial ι ℤ) :
    ((eval ζ P : ℤ) : ℚ) = eval₂ (Int.castRingHom ℚ) (fun l => (ζ l : ℚ)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C, eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem artin_galois_eq_lem_6600 (ζ : SharpForm 𝒞 d₀ d' → ℤ) :
    artinGaloisDef_838 absDef_244 wittSubspaceDef_268 (artinGaloisDef_838 (absDef_458 false) (den false)
      (artinGaloisDef_838 (absDef_458 true) (den true) fun l => (ζ l : ℚ))) = mvpolyPolyDef_124 ζ ∧
    artinGaloisDef_838 (absDef_458 true) (den true) (artinGaloisDef_838 (absDef_458 false) (den false)
      (artinGaloisDef_838 absDef_244 wittSubspaceDef_268 fun l => (ζ l : ℚ))) = mvpolyPolyDef_124 ζ := by
  constructor <;> funext l <;> rcases l with ⟨c, _ | _⟩ | (_ | _) | _ <;>
    (try cases c) <;> simp [artinGaloisDef_838, mvpolyPolyDef_124, absDef_458, absDef_244, den, wittSubspaceDef_268]

theorem artin_galois_ne_zero_lem_530 (ζ : SharpForm 𝒞 d₀ d' → ℤ) (h₁ : ζ (den true) ≠ 0)
    (h₂ : ζ (den false) ≠ 0) (h₃ : ζ wittSubspaceDef_268 ≠ 0) (E : mvpolyPolyDef_678 𝒞 d₀ d') :
    ∃ u : ℚ, u ≠ 0 ∧
      ((eval ζ (wittSubspaceDef_208 E) : ℤ) : ℚ) = u * eval₂ (Int.castRingHom ℚ) (mvpolyPolyDef_124 ζ) E := by
  have e₁ : ((ζ (den true) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₁
  have e₂ : artinGaloisDef_838 (absDef_458 true) (den true) (fun l => (ζ l : ℚ)) (den false) =
      ζ (den false) := by simp [artinGaloisDef_838, absDef_458, den]
  have e₃ : artinGaloisDef_838 (absDef_458 false) (den false)
      (artinGaloisDef_838 (absDef_458 true) (den true) fun l => (ζ l : ℚ)) wittSubspaceDef_268 = ζ wittSubspaceDef_268 := by
    simp [artinGaloisDef_838, absDef_458, wittSubspaceDef_268]
  have e₂' : ((ζ (den false) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₂
  have h_ne_zero_hyp_616 : ((ζ wittSubspaceDef_268 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₃
  unfold wittSubspaceDef_208
  rw [artin_galois_eq_of_mvpoly_poly_lem_66, artin_galois_eq_of_mvpoly_poly_lem_358 _ _ _ _ ?h1, artin_galois_eq_of_mvpoly_poly_lem_358 _ _ _ _ ?h2,
    artin_galois_eq_of_mvpoly_poly_lem_358 _ _ _ _ ?h3, (artin_galois_eq_lem_6600 ζ).1, e₂, e₃, ← mul_assoc, ← mul_assoc]
  · refine ⟨_, ?_, rfl⟩
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ e₁) (pow_ne_zero _ e₂')) (pow_ne_zero _ h_ne_zero_hyp_616)
  case h1 => exact e₁
  case h2 => rw [e₂]; exact e₂'
  case h3 => rw [e₃]; exact h_ne_zero_hyp_616

theorem artin_galois_eq_lem_3996 (ζ : SharpForm 𝒞 d₀ d' → ℤ) (h₁ : ζ (den true) ≠ 0)
    (h₂ : ζ (den false) ≠ 0) (h₃ : ζ wittSubspaceDef_268 ≠ 0) (E E' : mvpolyPolyDef_678 𝒞 d₀ d') :
    ((eval ζ (wittSubspaceDef_590 E E') : ℤ) : ℚ) =
      (ζ (den true) : ℚ) ^ max (suppMvpolyPolyDef_2 (absDef_458 true) E)
          (suppMvpolyPolyDef_2 (absDef_458 true) E') *
        (ζ (den false) : ℚ) ^ max (suppMvpolyPolyDef_2 (absDef_458 false) E)
          (suppMvpolyPolyDef_2 (absDef_458 false) E') *
        (ζ wittSubspaceDef_268 : ℚ) ^ max (suppMvpolyPolyDef_2 absDef_244 E)
          (suppMvpolyPolyDef_2 absDef_244 E') *
        eval₂ (Int.castRingHom ℚ) (mvpolyPolyDef_124 ζ) E := by
  have e₁ : ((ζ wittSubspaceDef_268 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₃
  have e₂ : artinGaloisDef_838 absDef_244 wittSubspaceDef_268 (fun l => (ζ l : ℚ)) (den false) =
      ζ (den false) := by simp [artinGaloisDef_838, absDef_244, den]
  have e₃ : artinGaloisDef_838 (absDef_458 false) (den false)
      (artinGaloisDef_838 absDef_244 wittSubspaceDef_268 fun l => (ζ l : ℚ)) (den true) = ζ (den true) := by
    simp [artinGaloisDef_838, absDef_458, absDef_244, den]
  have e₂' : ((ζ (den false) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₂
  have e₁' : ((ζ (den true) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₁
  have hnot : ¬ absDef_244 (den false : SharpForm 𝒞 d₀ d') ∧
      ¬ absDef_244 (den true : SharpForm 𝒞 d₀ d') ∧
      ¬ absDef_458 false (den true : SharpForm 𝒞 d₀ d') := by
    simp [absDef_244, absDef_458, den]
  unfold wittSubspaceDef_590
  rw [artin_galois_eq_of_mvpoly_poly_lem_66, artin_galois_eq_of_mvpoly_poly_lem_52 _ _ _ _ _ ?v1 ?d1, artin_galois_eq_of_mvpoly_poly_lem_52 _ _ _ _ _ ?v2 ?d2,
    artin_galois_eq_of_mvpoly_poly_lem_52 _ _ _ _ _ ?v3 ?d3, (artin_galois_eq_lem_6600 ζ).2, e₂, e₃]
  · ring
  case v1 => exact e₁
  case v2 => rw [e₂]; exact e₂'
  case v3 => rw [e₃]; exact e₁'
  case d3 =>
    intro m hm
    exact le_max_of_le_left (Finset.le_sup (f := mvpolyPolyDef_1424 _) hm)
  case d2 =>
    intro m hm
    obtain ⟨m₀, hm₀, hd⟩ := supp_exists_of_mvpoly_poly_lem_6 _ _ _ _ _ hnot.2.2 m hm
    rw [hd]
    exact le_max_of_le_left (Finset.le_sup (f := mvpolyPolyDef_1424 _) hm₀)
  case d1 =>
    intro m hm
    obtain ⟨m₁, hm₁, hd₁⟩ := supp_exists_of_mvpoly_poly_lem_6 _ _ _ _ _ hnot.1 m hm
    obtain ⟨m₀, hm₀, hd₀⟩ := supp_exists_of_mvpoly_poly_lem_6 _ _ _ _ _ hnot.2.1 m₁ hm₁
    rw [hd₁, hd₀]
    exact le_max_of_le_left (Finset.le_sup (f := mvpolyPolyDef_1424 _) hm₀)

end Values

section Norms

open Polynomial

theorem artin_galois_eq_lem_6022 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {c : R[X]}
    (hc : c.Monic) (d : ℕ) (h : R[X]) (i : Fin d) :
    f (matrixCoeffDef_8 c d h i) = matrixCoeffDef_8 (c.map f) d (h.map f) i := by
  simp only [matrixCoeffDef_8]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f hc]

theorem witt_subspace_eq_lem_2398 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {c : R[X]}
    (hc : c.Monic) (d : ℕ) (h : R[X]) :
    f (detDef_34 c d h) = detDef_34 (c.map f) d (h.map f) := by
  simp only [detDef_34]
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [matrixDef_448, artin_galois_eq_lem_6022 f hc]

theorem artin_galois_eq_zero_lem_116 {K L : Type*} [Field K] [Field L] [Algebra K L] {θ : L}
    (d : ℕ) (h : K[X]) (hh : aeval θ h = 0) (i : Fin d) : matrixCoeffDef_8 (minpoly K θ) d h i = 0 := by
  simp only [matrixCoeffDef_8]
  by_cases hi : IsIntegral K θ
  · rw [(Polynomial.modByMonic_eq_zero_iff_dvd (minpoly.monic hi)).2 (minpoly.dvd K θ hh)]
    simp
  · have h0 : h = 0 := by
      have := minpoly.dvd K θ hh
      rwa [minpoly.eq_zero hi, zero_dvd_iff] at this
    simp [h0]

private theorem coeff_eq_of_nat_deg_lem {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {θ : L} (b : Module.Basis (Fin (minpoly K θ).natDegree) K L)
    (hb : ∀ i, b i = θ ^ (i : ℕ)) (p : K[X]) (i : Fin (minpoly K θ).natDegree) :
    b.repr (aeval θ p) i = (p %ₘ minpoly K θ).coeff i := by
  have hi : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  have hm := minpoly.monic hi
  rw [← aeval_modByMonic_eq_self_of_root (minpoly.aeval K θ)]
  have IsPolyCoeffNatDegLePred6 : (p %ₘ minpoly K θ).natDegree < (minpoly K θ).natDegree :=
    natDegree_modByMonic_lt p hm (minpoly.ne_one K θ)
  rw [aeval_eq_sum_range' IsPolyCoeffNatDegLePred6, ← Fin.sum_univ_eq_sum_range
    (fun k => (p %ₘ minpoly K θ).coeff k • θ ^ k)]
  simp_rw [← hb]
  rw [b.repr_sum_self]

theorem finrank_eq_lem_278 {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    {θ : L} (hθ : IntermediateField.adjoin K {θ} = ⊤) (h : K[X]) :
    detDef_34 (minpoly K θ) (Module.finrank K L) h = Algebra.norm K (aeval θ h) := by
  have hi : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  have hn : Module.finrank K L = (minpoly K θ).natDegree := by
    have := IntermediateField.adjoin.finrank hi
    rwa [hθ, IntermediateField.finrank_top'] at this
  let b : Module.Basis (Fin (minpoly K θ).natDegree) K L :=
    basisOfLinearIndependentOfCardEqFinrank' _ (linearIndependent_pow θ) (by simp [hn])
  have hb : ∀ i, b i = θ ^ (i : ℕ) := fun i => by
    simp [b]
  rw [hn, Algebra.norm_eq_matrix_det b]
  simp only [detDef_34]
  congr 1
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, hb, ← aeval_X_pow (R := K), ← map_mul,
    coeff_eq_of_nat_deg_lem b hb]
  simp [matrixDef_448, matrixCoeffDef_8, mul_comm]

end Norms

section Homogeneous

theorem witt_subspace_eq_of_mvpoly_poly_lem_358 {σ A : Type*} [CommRing A] (w : σ → ℕ) (s : A) (z : σ → A) {m : ℕ}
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

theorem artin_galois_eq_zero_of_mvpoly_poly_lem_76 {σ A : Type*} [CommRing A] (w : σ → ℕ) (s : A) (z : σ → A)
    (I : Ideal (MvPolynomial σ ℤ))
    (hI : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent w m G ∈ I) (hz : ∀ G ∈ I, aeval z G = 0)
    (G : MvPolynomial σ ℤ) (hG : G ∈ I) : aeval (fun v => s ^ w v * z v) G = 0 := by
  have hfin := weightedHomogeneousComponent_finsupp (w := w) G
  rw [← sum_weightedHomogeneousComponent w G, finsum_eq_sum _ hfin, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [witt_subspace_eq_of_mvpoly_poly_lem_358 w s z _ (weightedHomogeneousComponent_isWeightedHomogeneous m G),
    hz _ (hI G hG m), mul_zero]

end Homogeneous

section Main

def wittDef_30 {𝒞 : Cone} {d₀ d' : ℕ} (ζ : SharpForm 𝒞 d₀ d' → ℤ) : mvpolyPolyDef_678 𝒞 d₀ d' →+* ℚ :=
  eval₂Hom (Int.castRingHom ℚ) (mvpolyPolyDef_124 ζ)

def polyDef_78 {𝒞 : Cone} {d₀ d' : ℕ} {L' : Type} [Field L'] [Algebra ℚ L']
    (ζ : SharpForm 𝒞 d₀ d' → ℤ) (θ : L') : Polynomial (mvpolyPolyDef_678 𝒞 d₀ d') →+* L' :=
  (Polynomial.aeval θ).toRingHom.comp (Polynomial.mapRingHom (wittDef_30 ζ))

variable {𝒞 : Cone} {d₀ d' : ℕ} {L L' : Type} [Field L] [Field L'] [Algebra ℚ L']
  [Algebra L L']

theorem poly_eq_lem_274 (ζ : SharpForm 𝒞 d₀ d' → ℤ) (θ : L')
    (h : Polynomial (mvpolyPolyDef_678 𝒞 d₀ d')) :
    polyDef_78 ζ θ h = Polynomial.aeval θ (h.map (wittDef_30 ζ)) := rfl

@[simp] theorem poly_eq_lem_58 (ζ : SharpForm 𝒞 d₀ d' → ℤ) (θ : L') (p : mvpolyPolyDef_678 𝒞 d₀ d') :
    polyDef_78 ζ θ (Polynomial.C p) = algebraMap ℚ L' (wittDef_30 ζ p) := by
  simp [poly_eq_lem_274]

@[simp] theorem poly_eq_lem_146 (ζ : SharpForm 𝒞 d₀ d' → ℤ) (θ : L') :
    polyDef_78 ζ θ (Polynomial.X) = θ := by
  simp [poly_eq_lem_274]

@[simp] theorem artin_galois_eq_lem_3582 (ζ : SharpForm 𝒞 d₀ d' → ℤ) (l : SharpForm 𝒞 d₀ d') :
    wittDef_30 ζ (X l) = mvpolyPolyDef_124 ζ l := by
  simp [wittDef_30]

theorem artin_galois_eq_lem_6100 (ζ : SharpForm 𝒞 d₀ d' → ℤ) {c : Bool} {l : SharpForm 𝒞 d₀ d'}
    (hl : absDef_458 c l) : mvpolyPolyDef_124 ζ l = ζ l / ζ (den c) := by
  rcases l with ⟨c', _ | _⟩ | _ <;> simp only [absDef_458] at hl
  subst hl
  cases c' <;> simp [mvpolyPolyDef_124, absDef_458, den]

theorem artin_galois_eq_lem_10440 (ζ : SharpForm 𝒞 d₀ d' → ℤ) {l : SharpForm 𝒞 d₀ d'}
    (hl : absDef_244 l) : mvpolyPolyDef_124 ζ l = ζ l / ζ wittSubspaceDef_268 := by
  rcases l with _ | (_ | _) | _ <;> simp [absDef_244] at hl
  simp [mvpolyPolyDef_124, absDef_458, absDef_244]

@[simp] theorem artin_galois_eq_lem_3706 (ζ : SharpForm 𝒞 d₀ d' → ℤ) (c : Bool) :
    mvpolyPolyDef_124 ζ (den c) = ζ (den c) := by
  simp [mvpolyPolyDef_124, absDef_458, absDef_244, den]

theorem artin_galois_eq_lem_4684 (ζ : SharpForm 𝒞 d₀ d' → ℤ) (θ α : L') (n : ℤ) (N : Fin d' → ℤ)
    (w : Fin d' → mvpolyPolyDef_678 𝒞 d₀ d') (hw : ∀ k, wittDef_30 ζ (w k) = (N k : ℚ) / n)
    (hα : IsPolySumEqPred θ n N α) : polyDef_78 ζ θ (polySumDef_16 w) = α := by
  rw [hα, polySumDef_16]
  simp [map_sum, hw]

theorem artin_galois_eq_lem_4444 (ζ : SharpForm 𝒞 d₀ d' → ℤ) (c : Bool) (θ' : L') (θ α : L) (n : ℤ)
    (N : Fin d₀ → ℤ) (w : Fin d₀ → mvpolyPolyDef_678 𝒞 d₀ d')
    (hprim : polyDef_78 ζ θ' (polyDef_12 c) = algebraMap L L' θ)
    (hw : ∀ k, wittDef_30 ζ (w k) = (N k : ℚ) / n) (hα : IsPolySumEqPred θ n N α) :
    polyDef_78 ζ θ' (polySumDef_4 c w) = algebraMap L L' α := by
  rw [hα, polySumDef_4]
  simp [map_sum, hw, hprim]

theorem poly_eq_lem_334 (ζ : SharpForm 𝒞 d₀ d' → ℤ) (θ : L')
    (p q : Polynomial (mvpolyPolyDef_678 𝒞 d₀ d')) :
    polyDef_78 ζ θ (p.comp q) = Polynomial.aeval (polyDef_78 ζ θ q) (p.map (wittDef_30 ζ)) := by
  simp [poly_eq_lem_274, Polynomial.map_comp, Polynomial.aeval_comp]

theorem artin_galois_eq_of_mvpoly_poly_lem_74 (ζ : SharpForm 𝒞 d₀ d' → ℤ) (θ : L')
    (x : 𝒞.θ ⊕ 𝒞.η → Polynomial (mvpolyPolyDef_678 𝒞 d₀ d')) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    polyDef_78 ζ θ (aeval x G) = aeval (fun v => polyDef_78 ζ θ (x v)) G := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem witt_subspace_prop_lem_226 (ζ : SharpForm 𝒞 d₀ d' → ℤ) (c : Bool) (θ : L')
    (h : minpoly ℚ θ = polySumDef_2 d' (ζ (den c)) (fun k => ζ (wittSubspaceDef_634 c k))) :
    (polySumDef c).map (wittDef_30 ζ) = minpoly ℚ θ := by
  rw [h, polySumDef, polySumDef_2]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, artin_galois_eq_lem_3582]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [artin_galois_eq_lem_6100 ζ (c := c) (l := wittSubspaceDef_634 c k) (by simp [absDef_458, wittSubspaceDef_634])]

theorem artin_galois_eq_lem_5426 [Algebra ℚ L] (ζ : SharpForm 𝒞 d₀ d' → ℤ) (c : Bool) (θ : L)
    (h : minpoly ℚ θ = polySumDef_2 d₀ (ζ (den c)) (fun k => ζ (coeffFinrankDef c k))) :
    (polySumDef_8 c).map (wittDef_30 ζ) = minpoly ℚ θ := by
  rw [h, polySumDef_8, polySumDef_2]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, artin_galois_eq_lem_3582]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [artin_galois_eq_lem_6100 ζ (c := c) (l := coeffFinrankDef c k) (by simp [absDef_458, coeffFinrankDef])]

theorem witt_subspace_prop_lem_532 (c : Bool) : (polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic := by
  rw [polySumDef]
  exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

end Main

end Arithmetic2.AbelianHeights.ArtinGaloisValuesNs2
