import Proofs.MatrixLinear.DHomogenizeMvpolyPoly462
import Proofs.MatrixLinear.DWeightWeightedHomogIff
import Proofs.PolynomialRings.WittSubspaceNs70PolyPolynomialRingsPoly

noncomputable section
namespace Arithmetic2.D
open NumberField Polynomial PlacedTensorLiouville
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

section Derivative
variable {R : Type} [CommRing R]

def mvpolyPolyDerivDef_52 (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) : (MvPolynomial (Fin 2) R)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

def mvpolyPolyMvpolyDef_192 (G : (MvPolynomial (Fin 2) R)[X]) (α β : R) (lam : MvPolynomial (Fin 2) R) :
    (MvPolynomial (Fin 2) R)[X] :=
  C (MvPolynomial.C α) * mvpolyPolyDerivDef_52 0 G + C (MvPolynomial.C β) * mvpolyPolyDerivDef_52 1 G + C lam * derivative G

theorem mvpoly_poly_deriv_eq_lem_218 {K : Type} [Field K] (G : (ArtinGaloisNs1316 K)[X]) (α β : K) (lam : ArtinGaloisNs1316 K) : mvpolyPolyMvpolyDef_192 G α β lam = mvpolyPolyDerivDef_68 G α β lam :=
  rfl

theorem mvpoly_poly_deriv_eq_lem_128 (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) (j : ℕ) :
    (mvpolyPolyDerivDef_52 i G).coeff j = MvPolynomial.pderiv i (G.coeff j) := by
  rw [mvpolyPolyDerivDef_52, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h, map_zero]

theorem mvpoly_poly_deriv_eq_lem_268 (G : (MvPolynomial (Fin 2) R)[X]) (α β : R) (lam : MvPolynomial (Fin 2) R) (j : ℕ) :
    (mvpolyPolyMvpolyDef_192 G α β lam).coeff j = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff j) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff j) + lam * (G.coeff (j + 1) * ((j : MvPolynomial (Fin 2) R) + 1)) := by
  simp only [mvpolyPolyMvpolyDef_192, Polynomial.coeff_add, Polynomial.coeff_C_mul, mvpoly_poly_deriv_eq_lem_128, Polynomial.coeff_derivative]

theorem mvpoly_poly_eq_lem_1496 {S : Type} [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) (α β : R)
    (lam : MvPolynomial (Fin 2) R) :
    (mvpolyPolyMvpolyDef_192 G α β lam).map (MvPolynomial.map f) =
      mvpolyPolyMvpolyDef_192 (G.map (MvPolynomial.map f)) (f α) (f β) (MvPolynomial.map f lam) := by
  ext1 j
  simp only [Polynomial.coeff_map, mvpoly_poly_deriv_eq_lem_268, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.pderiv_map,
    map_natCast, map_one]

private theorem deriv_coeff_prop_of_mvpoly_poly_lem_2 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : PolynomialRingsBoxNs2 a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [Polynomial.coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · have hc : ((i : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((i : R) + 1) := by simp
    rw [hc]
    have := (hG.hom (i + 1) hi).mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : R) + 1))
    rw [add_zero, show N - (i + 1) = N - 1 - i by omega, Nat.mul_sub] at this
    exact this
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

private theorem deriv_coeff_eq_zero_of_mvpoly_poly_lem_2 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : PolynomialRingsBoxNs2 a N G) {i : ℕ}
    (hi : N ≤ i) : (derivative G).coeff i = 0 := by
  rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]

theorem coeff_eq_zero_of_mvpoly_poly_lem_18 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : PolynomialRingsBoxNs2 a N G) {α β : R}
    {lam : MvPolynomial (Fin 2) R} {i : ℕ} (hi : N ≤ i) : (mvpolyPolyMvpolyDef_192 G α β lam).coeff i = 0 := by
  have hc0 : G.coeff (i + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)
  have hp : ∀ k : Fin 2, MvPolynomial.pderiv k (G.coeff i) = 0 := by
    intro k
    rcases eq_or_lt_of_le hi with h | h
    · rw [← h, ← hG.deg, hG.monic.coeff_natDegree]
      exact Derivation.map_one_eq_zero _
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h), map_zero]
  rw [mvpoly_poly_deriv_eq_lem_268, hp 0, hp 1, hc0]
  simp

private theorem matrix_linear_prop_of_mvpoly_poly_lem_348 {φ : MvPolynomial (Fin 2) R} {m n : ℕ} (h : φ.IsHomogeneous m) (e : m = n) :
    φ.IsHomogeneous n :=
  e ▸ h

theorem coeff_prop_of_mvpoly_poly_lem_38 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : PolynomialRingsBoxNs2 a N G) (ha : 1 ≤ a)
    {lam : MvPolynomial (Fin 2) R} (val_fld_4140 : lam.IsHomogeneous (a - 1)) (α β : R) (i : ℕ) :
    ((mvpolyPolyMvpolyDef_192 G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  rw [mvpoly_poly_deriv_eq_lem_268]
  by_cases hi : i < N
  · obtain ⟨q, rfl⟩ : ∃ q, N = i + 1 + q := ⟨N - i - 1, by omega⟩
    have e1 : a * (i + 1 + q - i) = a * i + a + a * q - a * i := by
      rw [show i + 1 + q - i = q + 1 by omega]
      ring_nf
      omega
    have e2 : a * (i + 1 + q) = a * i + a + a * q := by ring
    have matrix_linear_eq_lem_9940 : a * (i + 1 + q - (i + 1)) = a * q := by rw [show i + 1 + q - (i + 1) = q by omega]
    have h_step_hyp_31806 := hG.hom i (by omega)
    have val_fld_2938 := hG.hom (i + 1) (by omega)
    rw [matrix_linear_eq_lem_9940] at val_fld_2938
    rw [e1] at h_step_hyp_31806
    have hc : ((i : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((i : R) + 1) := by simp
    rw [hc, e2]
    generalize a * i = x at *
    generalize a * q = y at *
    have t1 := matrix_linear_prop_of_mvpoly_poly_lem_348 ((MvPolynomial.isHomogeneous_C _ α).mul (h_step_hyp_31806.pderiv (i := 0)))
      (show 0 + (x + a + y - x - 1) = x + a + y - 1 - x by omega)
    have t2 := matrix_linear_prop_of_mvpoly_poly_lem_348 ((MvPolynomial.isHomogeneous_C _ β).mul (h_step_hyp_31806.pderiv (i := 1)))
      (show 0 + (x + a + y - x - 1) = x + a + y - 1 - x by omega)
    have matrix_linear_le_lem_2088 := matrix_linear_prop_of_mvpoly_poly_lem_348 (val_fld_4140.mul (val_fld_2938.mul (MvPolynomial.isHomogeneous_C _ ((i : R) + 1))))
      (show a - 1 + (y + 0) = x + a + y - 1 - x by omega)
    exact (t1.add t2).add matrix_linear_le_lem_2088
  · rw [← mvpoly_poly_deriv_eq_lem_268, coeff_eq_zero_of_mvpoly_poly_lem_18 hG (not_lt.1 hi)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem deriv_eq_lem_490 {K : Type} [Field K] {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) : PolynomialRingsBoxNs2 a N G :=
  ⟨hG.monic, hG.deg, hG.hom⟩

theorem deriv_prop_lem_34 {K : Type} [Field K] {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) :
    (tensor_liouville_le_lem_2 G (derivative G)).IsHomogeneous (N * (a * (N - 1))) :=
  matrix_linear_prop_of_coeff_lem_6 hG (deriv_coeff_prop_of_mvpoly_poly_lem_2 (deriv_eq_lem_490 hG))
    (fun i hi => deriv_coeff_eq_zero_of_mvpoly_poly_lem_2 (deriv_eq_lem_490 hG) (by have := Nat.lt_of_mul_lt_mul_left hi; omega))

theorem matrix_linear_prop_lem_1126 {K : Type} [Field K] {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) (ha : 1 ≤ a)
    {lam : ArtinGaloisNs1316 K} (val_fld_4140 : lam.IsHomogeneous (a - 1)) (α β : K) :
    (tensor_liouville_le_lem_2 G (mvpolyPolyDerivDef_68 G α β lam)).IsHomogeneous (N * (a * N - 1)) := by
  rw [← mvpoly_poly_deriv_eq_lem_218]
  refine matrix_linear_prop_of_coeff_lem_6 hG (coeff_prop_of_mvpoly_poly_lem_38 (deriv_eq_lem_490 hG) ha val_fld_4140 α β) (fun i hi => ?_)
  refine coeff_eq_zero_of_mvpoly_poly_lem_18 (deriv_eq_lem_490 hG) ?_
  by_contra h
  have h1 := Nat.mul_le_mul_left a (show i + 1 ≤ N by omega)
  rw [Nat.mul_add, mul_one] at h1
  generalize a * i = x at *
  generalize a * N = y at *
  omega

end Derivative

section ConvexMeasureNs2232
variable {F : Type} [Field F] [NumberField F]

private theorem combinatorics_graph_eq_zero_lem_558 : house (0 : F) = 0 := by simp [house]

private theorem abs_sum_le_lem_236 {ι : Type} (s : Finset ι) (f : ι → F) : house (∑ i ∈ s, f i) ≤ ∑ i ∈ s, house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [combinatorics_graph_eq_zero_lem_558]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (house_add_le _ _).trans (add_le_add_right ih _)

private theorem matrix_linear_le_lem_1658 (n : ℕ) : house (n : F) ≤ n := by
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).2 fun φ => ?_
  have : (canonicalEmbedding F (n : F)) φ = (n : ℂ) := by simp
  rw [this, Complex.norm_natCast]

private theorem exp_le_of_log_lem_26 {x : F} {b : ℝ} (h : Real.log (max 1 (house x)) ≤ b) : house x ≤ Real.exp b := by
  calc house x ≤ max 1 (house x) := le_max_right _ _
    _ = Real.exp (Real.log (max 1 (house x))) := (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp b := Real.exp_le_exp.2 h

theorem log_le_lem_238 (x y : F) :
    Real.log (max 1 (house (x * y))) ≤ Real.log (max 1 (house x)) + Real.log (max 1 (house y)) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact (house_mul_le x y).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem log_card_sum_le_lem_10 {ι : Type} (s : Finset ι) (f : ι → F) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, Real.log (max 1 (house (f i))) ≤ b) :
    Real.log (max 1 (house (∑ i ∈ s, f i))) ≤ b + s.card := by
  have h1 : house (∑ i ∈ s, f i) ≤ s.card * Real.exp b := by
    refine (abs_sum_le_lem_236 s f).trans ?_
    calc ∑ i ∈ s, house (f i) ≤ ∑ _i ∈ s, Real.exp b := Finset.sum_le_sum fun i hi => exp_le_of_log_lem_26 (h i hi)
      _ = s.card * Real.exp b := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : max 1 (house (∑ i ∈ s, f i)) ≤ (s.card + 1) * Real.exp b := by
    have := Real.one_le_exp hb
    refine max_le ?_ ?_ <;> nlinarith [Real.exp_pos b]
  calc Real.log (max 1 (house (∑ i ∈ s, f i))) ≤ Real.log ((s.card + 1) * Real.exp b) :=
        Real.log_le_log (by positivity) h2
    _ = Real.log (s.card + 1) + b := by rw [Real.log_mul (by positivity) (Real.exp_pos b).ne', Real.log_exp]
    _ ≤ b + s.card := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < s.card + 1 by positivity)
        linarith

theorem log_le_lem_512 {x y : F} {b : ℝ} (hb : 0 ≤ b) (hx : Real.log (max 1 (house x)) ≤ b)
    (hy : Real.log (max 1 (house y)) ≤ b) : Real.log (max 1 (house (x + y))) ≤ b + 2 := by
  have := log_card_sum_le_lem_10 (Finset.univ : Finset (Fin 2)) ![x, y] hb (fun i _ => by fin_cases i <;> simpa)
  simpa [Fin.sum_univ_two] using this

theorem log_le_lem_1200 (n : ℕ) : Real.log (max 1 (house (n : F))) ≤ n := by
  have h := matrix_linear_le_lem_1658 (F := F) n
  calc Real.log (max 1 (house (n : F))) ≤ Real.log (max 1 (n : ℝ)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl h)
    _ ≤ max 1 (n : ℝ) - 1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
    _ ≤ n := by rcases le_total (1 : ℝ) n with h' | h' <;> simp [h']

private theorem card_supp_le_of_mvpoly_poly_lem_30 {R : Type} [CommRing R] {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) :
    P.support.card ≤ n + 1 := by
  have hsub : P.support ⊆ (Finset.range (n + 1)).image (fun j => Finsupp.single 0 (n - j) + Finsupp.single 1 j) := by
    intro m hm
    have h := polynomial_rings_eq_of_mvpoly_poly_lem_964 hP hm
    rw [Finset.mem_image]
    refine ⟨m 1, Finset.mem_range.2 (by omega), ?_⟩
    ext i
    fin_cases i <;> simp <;> omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

theorem witt_subspace_le_of_mvpoly_poly_lem_20 {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : PolynomialRingsBoxNs2 a N G) (i : ℕ) {m : Fin 2 →₀ ℕ} (hm : m ∈ (G.coeff i).support) : m 0 + m 1 ≤ a * N := by
  by_cases hi : i ≤ N
  · rw [polynomial_rings_eq_of_mvpoly_poly_lem_964 (hG.hom i hi) hm]
    exact Nat.mul_le_mul_left a (Nat.sub_le N i)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hm
    simp at hm

theorem deriv_log_le_of_mvpoly_poly_lem {a N : ℕ} {ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : PolynomialRingsBoxNs2 a N ArtinGaloisNs1534) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (polyCoeffSumDef_2 : ∀ i m, Real.log (max 1 (house (((ArtinGaloisNs1534.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ)
    (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((derivative ArtinGaloisNs1534).coeff i).coeff m : 𝓞 F) : F))) ≤ Λ + N := by
  have hc : ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1) = MvPolynomial.C ((i : 𝓞 F) + 1) := by simp
  rw [Polynomial.coeff_derivative, hc, mul_comm, MvPolynomial.coeff_C_mul]
  by_cases hi : i + 1 ≤ N
  · have h1 := log_le_lem_238 ((i : F) + 1) (((ArtinGaloisNs1534.coeff (i + 1)).coeff m : 𝓞 F) : F)
    have h3 : Real.log (max 1 (house ((i : F) + 1))) ≤ N := by
      have := log_le_lem_1200 (F := F) (i + 1)
      push_cast at this
      exact this.trans (by exact_mod_cast hi)
    push_cast
    linarith [polyCoeffSumDef_2 (i + 1) m]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    have h0 : Real.log (max 1 (house ((0 : 𝓞 F) : F))) = 0 := by simp [combinatorics_graph_eq_zero_lem_558]
    simp only [MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero]
    rw [h0]
    positivity

theorem log_eq_zero_lem_18 : Real.log (max 1 (house ((0 : 𝓞 F) : F))) = 0 := by simp [combinatorics_graph_eq_zero_lem_558]

theorem log_le_lem_252 (x y : 𝓞 F) : Real.log (max 1 (house ((x * y : 𝓞 F) : F))) ≤
    Real.log (max 1 (house ((x : 𝓞 F) : F))) + Real.log (max 1 (house ((y : 𝓞 F) : F))) := by
  have h : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := map_mul (algebraMap (𝓞 F) F) x y
  rw [h]
  exact log_le_lem_238 _ _

theorem log_le_lem_1494 {x y : 𝓞 F} {b : ℝ} (hb : 0 ≤ b) (hx : Real.log (max 1 (house ((x : 𝓞 F) : F))) ≤ b)
    (hy : Real.log (max 1 (house ((y : 𝓞 F) : F))) ≤ b) : Real.log (max 1 (house ((x + y : 𝓞 F) : F))) ≤ b + 2 := by
  have h : ((x + y : 𝓞 F) : F) = (x : F) + (y : F) := map_add (algebraMap (𝓞 F) F) x y
  rw [h]
  exact log_le_lem_512 hb hx hy

theorem log_card_sum_le_lem_32 {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, Real.log (max 1 (house ((f i : 𝓞 F) : F))) ≤ b) :
    Real.log (max 1 (house ((∑ i ∈ s, f i : 𝓞 F) : F))) ≤ b + s.card := by
  have h' : ((∑ i ∈ s, f i : 𝓞 F) : F) = ∑ i ∈ s, ((f i : 𝓞 F) : F) := map_sum (algebraMap (𝓞 F) F) f s
  rw [h']
  exact log_card_sum_le_lem_10 s _ hb h

theorem log_le_lem_1190 (n : ℕ) : Real.log (max 1 (house (((n : 𝓞 F) + 1 : 𝓞 F) : F))) ≤ n + 1 := by
  have h : (((n : 𝓞 F) + 1 : 𝓞 F) : F) = ((n + 1 : ℕ) : F) := by
    rw [← Nat.cast_succ]
    exact map_natCast (algebraMap (𝓞 F) F) (n + 1)
  rw [h]
  exact_mod_cast log_le_lem_1200 (F := F) (n + 1)

theorem matrix_linear_prop_of_mvpoly_poly_lem_40 {a N : ℕ} {ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : PolynomialRingsBoxNs2 a N ArtinGaloisNs1534) (ha : 1 ≤ a)
    {α β : 𝓞 F} {lam : MvPolynomial (Fin 2) (𝓞 F)} (val_fld_4140 : lam.IsHomogeneous (a - 1)) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (polyCoeffSumDef_2 : ∀ i m, Real.log (max 1 (house (((ArtinGaloisNs1534.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ)
    (hα : Real.log (max 1 (house ((α : 𝓞 F) : F))) ≤ Λ) (hβ : Real.log (max 1 (house ((β : 𝓞 F) : F))) ≤ Λ)
    (hl : ∀ m, Real.log (max 1 (house ((lam.coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((mvpolyPolyMvpolyDef_192 ArtinGaloisNs1534 α β lam).coeff i).coeff m : 𝓞 F) : F))) ≤
      2 * Λ + (a * N + N + a + 4 : ℕ) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have ha' : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  set b : ℝ := 2 * Λ + ((a : ℝ) * N + N + a) with hb
  have polynomial_rings_eq_lem_496 : 0 ≤ b := by positivity
  have haN : 0 ≤ (a : ℝ) * N := by positivity
  have hT : ∀ (k : Fin 2) (γ : 𝓞 F), Real.log (max 1 (house ((γ : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house (((MvPolynomial.C γ * MvPolynomial.pderiv k (ArtinGaloisNs1534.coeff i)).coeff m : 𝓞 F) : F))) ≤ b := by
    intro k γ hγ
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv]
    by_cases hc : (ArtinGaloisNs1534.coeff i).coeff (m + Finsupp.single k 1) = 0
    · rw [hc, zero_mul, mul_zero, log_eq_zero_lem_18]
      exact polynomial_rings_eq_lem_496
    · have hmem : m + Finsupp.single k 1 ∈ (ArtinGaloisNs1534.coeff i).support := MvPolynomial.mem_support_iff.2 hc
      have IsPolyCoeffNatDegLePred6 := witt_subspace_le_of_mvpoly_poly_lem_20 hG i hmem
      have artin_galois_eq_lem_782 : m k + 1 ≤ a * N := by
        fin_cases k <;> simp at IsPolyCoeffNatDegLePred6 ⊢ <;> omega
      have h1 := log_le_lem_252 γ ((ArtinGaloisNs1534.coeff i).coeff (m + Finsupp.single k 1) * ((m k : 𝓞 F) + 1))
      have h2 := log_le_lem_252 ((ArtinGaloisNs1534.coeff i).coeff (m + Finsupp.single k 1)) ((m k : 𝓞 F) + 1)
      have h3 := log_le_lem_1190 (F := F) (m k)
      have h4 : ((m k : ℕ) : ℝ) + 1 ≤ (a : ℝ) * N := by exact_mod_cast artin_galois_eq_lem_782
      linarith [polyCoeffSumDef_2 i (m + Finsupp.single k 1)]
  have hL : Real.log (max 1 (house (((lam * (ArtinGaloisNs1534.coeff (i + 1) * ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1))).coeff m :
      𝓞 F) : F))) ≤ b + 2 := by
    have hc : ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1) = MvPolynomial.C ((i : 𝓞 F) + 1) := by simp
    rw [hc]
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff lam, Finset.sum_mul, MvPolynomial.coeff_sum]
    have hcard : (lam.support.card : ℝ) ≤ a := by
      have := card_supp_le_of_mvpoly_poly_lem_30 val_fld_4140
      exact_mod_cast (show lam.support.card ≤ a by omega)
    have hs := log_card_sum_le_lem_32 lam.support
      (fun v => (MvPolynomial.monomial v (lam.coeff v) * (ArtinGaloisNs1534.coeff (i + 1) * MvPolynomial.C ((i : 𝓞 F) + 1))).coeff m)
      (b := 2 * Λ + N) (by positivity) (fun v _ => ?_)
    · linarith
    rw [MvPolynomial.coeff_monomial_mul']
    split_ifs with core_arithmetic_eq_lem_15176
    · rw [mul_comm (ArtinGaloisNs1534.coeff (i + 1)), MvPolynomial.coeff_C_mul]
      by_cases hi : i + 1 ≤ N
      · have h1 := log_le_lem_252 (lam.coeff v) (((i : 𝓞 F) + 1) * (ArtinGaloisNs1534.coeff (i + 1)).coeff (m - v))
        have h2 := log_le_lem_252 ((i : 𝓞 F) + 1) ((ArtinGaloisNs1534.coeff (i + 1)).coeff (m - v))
        have h3 := log_le_lem_1190 (F := F) i
        have h4 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
        linarith [hl v, polyCoeffSumDef_2 (i + 1) (m - v)]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
        simp only [MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero]
        rw [log_eq_zero_lem_18]
        positivity
    · rw [log_eq_zero_lem_18]
      positivity
  rw [mvpoly_poly_deriv_eq_lem_268, MvPolynomial.coeff_add, MvPolynomial.coeff_add]
  have h12 := log_le_lem_1494 polynomial_rings_eq_lem_496 (hT 0 α hα) (hT 1 β hβ)
  have h_eq_hyp_5674 := log_le_lem_1494 (by positivity) h12 hL
  have hcast : ((a * N + N + a + 4 : ℕ) : ℝ) = (a : ℝ) * N + N + a + 4 := by push_cast; ring
  rw [hcast]
  linarith

end ConvexMeasureNs2232

section Main

private theorem witt_subspace_prop_of_mvpoly_poly_lem_116 {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) {φ : MvPolynomial (Fin 2) R} {n : ℕ} (h : (MvPolynomial.map f φ).IsHomogeneous n) :
    φ.IsHomogeneous n := fun d hd => h (by rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff f hf])

private theorem mvpoly_poly_eq_of_witt_lem {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (AlgClosureLoc6 p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    wittMvpolyDef_10 σ G = G.map (MvPolynomial.map (wittPrimeDef_28.comp σ)) := by
  rw [wittMvpolyDef_10, Polynomial.map_map]
  congr 1
  ext <;> simp

def matrixLinearDef_1194 (a N : ℕ) : ℕ := N * (a * N - 1) + N * (a * (N - 1))

def matrixLinearDef_1178 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (2 * matrixLinearDef_1194 a N + 2) * (cr a N d * (a * N + N + a + 6) + 2 * matrixLinearDef_1194 a N + 3)

theorem matrix_linear_prop_lem_2338 {cr : ℕ → ℕ → ℕ → ℕ} (hrk : IsFinrankMatrixLogExistsPred) (mvpoly_poly_coeff_eq_lem_106 : MvpolyPolyStruct186) (log_height_finrank_log_le_lem_8 : IsMvpolyPolyFinrankLePred8 cr) :
    IsMvpolyPolyFinrankNeZeroPred10 (matrixLinearDef_1178 cr) := by
  intro a N d F _ _ hd ArtinGaloisNs1534 α₁ β₁ h_mvpoly_poly_hyp_52 Λ hΛ h_step_hyp_46990 h_mem_hyp_750 matrix_linear_le_lem_662 polyCoeffSumDef_2 h_step_hyp_51656 h_step_hyp_44044 polynomial_rings_eq_lem_148
  classical
  have h_inj_hyp_116 : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  obtain ⟨e, he⟩ : ∃ e, N * (a * N - 1) = e := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, N * (a * (N - 1)) = D := ⟨_, rfl⟩
  have hS : matrixLinearDef_1194 a N = e + D := by rw [matrixLinearDef_1194, he, hD]
  have h_step_hyp_53342 : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (derivative ArtinGaloisNs1534)) =
      tensor_liouville_le_lem_2 (ArtinGaloisNs1534.map (MvPolynomial.map f)) (derivative (ArtinGaloisNs1534.map (MvPolynomial.map f))) := by
    intro K _ f
    rw [mvpoly_poly_coeff_eq_lem_106 (𝓞 F) K f ArtinGaloisNs1534 (derivative ArtinGaloisNs1534) h_step_hyp_46990.monic, Polynomial.derivative_map]
    rfl
  have h_step_hyp_46180 : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (mvpolyPolyMvpolyDef_192 ArtinGaloisNs1534 α₁ β₁ h_mvpoly_poly_hyp_52)) =
      tensor_liouville_le_lem_2 (ArtinGaloisNs1534.map (MvPolynomial.map f)) (mvpolyPolyDerivDef_68 (ArtinGaloisNs1534.map (MvPolynomial.map f)) (f α₁) (f β₁) (MvPolynomial.map f h_mvpoly_poly_hyp_52)) := by
    intro K _ f
    rw [mvpoly_poly_coeff_eq_lem_106 (𝓞 F) K f ArtinGaloisNs1534 _ h_step_hyp_46990.monic, mvpoly_poly_eq_lem_1496]
    rfl
  have h_eq_hyp_674 := h_step_hyp_53342 F (algebraMap (𝓞 F) F)
  have h_eq_hyp_8538 := h_step_hyp_46180 F (algebraMap (𝓞 F) F)
  have h_eq_hyp_9642 := deriv_prop_lem_34 h_mem_hyp_750.form
  have h_eq_hyp_7800 := matrix_linear_prop_lem_1126 h_mem_hyp_750.form h_mem_hyp_750.a1 h_mem_hyp_750.val_fld_4140 (α₁ : F) (β₁ : F)
  rw [hD] at h_eq_hyp_9642
  rw [he] at h_eq_hyp_7800
  have h_deriv_eq_hyp_14 : (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (derivative ArtinGaloisNs1534)).IsHomogeneous D := witt_subspace_prop_of_mvpoly_poly_lem_116 h_inj_hyp_116 (by rw [h_eq_hyp_674]; exact h_eq_hyp_9642)
  have h_eq_hyp_8502 : (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (mvpolyPolyMvpolyDef_192 ArtinGaloisNs1534 α₁ β₁ h_mvpoly_poly_hyp_52)).IsHomogeneous e :=
    witt_subspace_prop_of_mvpoly_poly_lem_116 h_inj_hyp_116 (by rw [h_eq_hyp_8538]; exact h_eq_hyp_7800)
  have h_step_hyp_886 : h_mvpoly_poly_hyp_52.IsHomogeneous (a - 1) := witt_subspace_prop_of_mvpoly_poly_lem_116 h_inj_hyp_116 h_mem_hyp_750.val_fld_4140
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hB0 : (0 : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hBN : (N : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ a * N + N + a + 4 by omega)
  set L : ℝ := 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ) with hL
  have h_le_hyp_4022 : 0 ≤ L := by positivity
  have h_log_hyp_252 : ∀ i m, Real.log (max 1 (house (((ArtinGaloisNs1534.coeff i).coeff m : 𝓞 F) : F))) ≤ L := fun i m => by
    have := polyCoeffSumDef_2 i m
    linarith
  have h_deriv_eq_hyp_24 := log_height_finrank_log_le_lem_8 a N d F hd ArtinGaloisNs1534 (derivative ArtinGaloisNs1534) L h_le_hyp_4022 h_step_hyp_46990
    ((Polynomial.natDegree_derivative_le ArtinGaloisNs1534).trans (by rw [h_step_hyp_46990.deg]; omega))
    (fun i => (deriv_coeff_prop_of_mvpoly_poly_lem_2 h_step_hyp_46990 i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left a (Nat.sub_le N 1))))
    h_log_hyp_252 (fun i m => by have := deriv_log_le_of_mvpoly_poly_lem h_step_hyp_46990 hΛ polyCoeffSumDef_2 i m; linarith)
  have h_eq_hyp_5960 := log_height_finrank_log_le_lem_8 a N d F hd ArtinGaloisNs1534 (mvpolyPolyMvpolyDef_192 ArtinGaloisNs1534 α₁ β₁ h_mvpoly_poly_hyp_52) L h_le_hyp_4022 h_step_hyp_46990
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => coeff_eq_zero_of_mvpoly_poly_lem_18 h_step_hyp_46990 hi.le)
    (fun i => (coeff_prop_of_mvpoly_poly_lem_38 h_step_hyp_46990 h_mem_hyp_750.a1 h_step_hyp_886 α₁ β₁ i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
    h_log_hyp_252 (fun i m => by have := matrix_linear_prop_of_mvpoly_poly_lem_40 h_step_hyp_46990 h_mem_hyp_750.a1 h_step_hyp_886 hΛ polyCoeffSumDef_2 h_step_hyp_51656 h_step_hyp_44044 polynomial_rings_eq_lem_148 i m; linarith)
  set l : ℝ := (cr a N d : ℝ) * (1 + L) with hl
  have h_ne_zero_hyp_608 : 0 ≤ l := by positivity
  have hentry : ∀ P : MvPolynomial (Fin 2) (𝓞 F), ∀ n, P.IsHomogeneous n →
      (∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ l) →
      ∀ k, Real.log (max 1 (house (((mvpolyPolyDef_462 P).coeff k : 𝓞 F) : F))) ≤ l := by
    intro P n hP hb k
    obtain ⟨m, hm⟩ := coeff_exists_of_mvpoly_poly_lem_30 hP k
    rw [hm]
    exact hb m
  set A := matrixCoeffDef_24 e D (mvpolyPolyDef_462 (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (derivative ArtinGaloisNs1534))) (mvpolyPolyDef_462 (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (mvpolyPolyMvpolyDef_192 ArtinGaloisNs1534 α₁ β₁ h_mvpoly_poly_hyp_52)))
    with hA
  have h_log_hyp_526 : ∀ i j, Real.log (max 1 (house ((A i j : 𝓞 F) : F))) ≤ l := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [hA, matrixCoeffDef_24, Matrix.of_apply, matrixDef_816, Fin.addCases_left]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ h_deriv_eq_hyp_14 h_deriv_eq_hyp_24 _
      · rw [log_eq_zero_lem_18]
        exact h_ne_zero_hyp_608
    | right j =>
      simp only [hA, matrixCoeffDef_24, Matrix.of_apply, matrixDef_816, Fin.addCases_right]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ h_eq_hyp_8502 h_eq_hyp_5960 _
      · rw [log_eq_zero_lem_18]
        exact h_ne_zero_hyp_608
  obtain ⟨E₁, h_step_hyp_23638, h_le_hyp_12758, h_step_hyp_56802⟩ := hrk d F hd (e + D) (e + D) A l h_ne_zero_hyp_608 h_log_hyp_526
  set A₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => (mvpolyPolyDef_462 (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (derivative ArtinGaloisNs1534))).coeff D
    with hA₀
  obtain ⟨E₂, h_step_hyp_29610, h_le_hyp_11418, h_step_hyp_13110⟩ := hrk d F hd 1 1 A₀ l h_ne_zero_hyp_608 (fun _ _ => hentry _ _ h_deriv_eq_hyp_14 h_deriv_eq_hyp_24 D)
  refine ⟨E₁ * E₂, mul_ne_zero h_step_hyp_23638 h_step_hyp_29610, ?_, ?_⟩
  ·
    have hw : (1 : ℝ) ≤ 1 + Λ := by linarith
    have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have prop_fld_1538 : (0 : ℝ) ≤ ((e + D : ℕ) : ℝ) := Nat.cast_nonneg _
    have h_le_hyp_5692 : (0 : ℝ) ≤ (cr a N d : ℝ) := Nat.cast_nonneg _
    set C : ℝ := (cr a N d : ℝ) * (((a * N + N + a + 4 : ℕ) : ℝ) + 2) with hC
    have val_fld_5594 : 0 ≤ C := by positivity
    have h_ne_zero_hyp_908 : l ≤ C * (1 + Λ) := by
      have h1 : (1 : ℝ) + L ≤ (((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ) := by
        rw [hL]
        nlinarith
      calc l = (cr a N d : ℝ) * (1 + L) := rfl
        _ ≤ (cr a N d : ℝ) * ((((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ)) :=
          mul_le_mul_of_nonneg_left h1 h_le_hyp_5692
        _ = C * (1 + Λ) := by rw [hC]; ring
    have h_log_hyp_282 : Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) ≤ (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1 by positivity)
      nlinarith
    have h_log_eq_hyp_6 : Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤ (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by positivity)
      push_cast at this ⊢
      nlinarith
    have h1 : artinGaloisDef E₁ ≤ (d : ℝ) * (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ)) *
        ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      h_le_hyp_12758.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have h2 : artinGaloisDef E₂ ≤ (d : ℝ) * (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) * ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      h_le_hyp_11418.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have hG : ((matrixLinearDef_1178 cr a N d : ℕ) : ℝ) = (d : ℝ) * (2 * ((e + D : ℕ) : ℝ) + 2) *
        ((cr a N d : ℝ) * (((a * N + N + a + 4 : ℕ) : ℝ) + 2) + 2 * ((e + D : ℕ) : ℝ) + 3) := by
      simp only [matrixLinearDef_1178, hS]
      push_cast
      ring
    calc artinGaloisDef (E₁ * E₂) ≤ artinGaloisDef E₁ + artinGaloisDef E₂ := WittSubspaceNs70.log_abs_le_lem_66 _ _
      _ ≤ _ := add_le_add h1 h2
      _ = ((matrixLinearDef_1178 cr a N d : ℕ) : ℝ) * (1 + Λ) := by
        rw [hG, hC]
        push_cast
        ring
  ·
    intro p _ σ h_step_hyp_49208 _ h h_step_hyp_26740 h_log_height_hyp
    set φp : 𝓞 F →+* AlgClosureLoc6 p := wittPrimeDef_28.comp σ with h_step_hyp_8690
    have h_ne_zero_hyp_404 : ((E₁ : ℤ) : AlgClosureLoc6 p) ≠ 0 := by
      intro h0
      rw [CharP.intCast_eq_zero_iff (AlgClosureLoc6 p) p] at h0
      exact h_step_hyp_49208 (dvd_mul_of_dvd_left h0 _)
    have h_ne_zero_hyp_1118 : ((E₂ : ℤ) : AlgClosureLoc6 p) ≠ 0 := by
      intro h0
      rw [CharP.intCast_eq_zero_iff (AlgClosureLoc6 p) p] at h0
      exact h_step_hyp_49208 (dvd_mul_of_dvd_right h0 _)
    have h_step_hyp_26672 := mvpoly_poly_eq_of_witt_lem σ ArtinGaloisNs1534
    have h_mvpoly_poly_hyp_142 : MvPolynomial.map φp (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (derivative ArtinGaloisNs1534)) =
        tensor_liouville_le_lem_2 (wittMvpolyDef_10 σ ArtinGaloisNs1534) (derivative (wittMvpolyDef_10 σ ArtinGaloisNs1534)) := by
      rw [h_step_hyp_26672]
      exact h_step_hyp_53342 (AlgClosureLoc6 p) φp
    have h_mvpoly_poly_hyp_144 : MvPolynomial.map φp (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (mvpolyPolyMvpolyDef_192 ArtinGaloisNs1534 α₁ β₁ h_mvpoly_poly_hyp_52)) = tensor_liouville_le_lem_2 (wittMvpolyDef_10 σ ArtinGaloisNs1534)
        (mvpolyPolyDerivDef_68 (wittMvpolyDef_10 σ ArtinGaloisNs1534) (wittPrimeDef_28 (σ α₁)) (wittPrimeDef_28 (σ β₁)) (h_mvpoly_poly_hyp_52.map (wittPrimeDef_28.comp σ))) := by
      rw [h_step_hyp_26672]
      exact h_step_hyp_46180 (AlgClosureLoc6 p) φp
    rw [← h_mvpoly_poly_hyp_142] at h_step_hyp_26740
    rw [← h_mvpoly_poly_hyp_144] at h_log_height_hyp
    have h_eq_hyp_3082 := h_deriv_eq_hyp_14.map φp
    have h_eq_hyp_5904 := h_eq_hyp_8502.map φp
    have h_step_hyp_10948 : algebraMap (𝓞 F) F ((mvpolyPolyDef_462 (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (derivative ArtinGaloisNs1534))).coeff D) ≠ 0 := by
      rw [← Polynomial.coeff_map, mvpoly_poly_eq_lem_1586, h_eq_hyp_674, ← mvpoly_poly_coeff_eq_lem_52 h_eq_hyp_9642]
      exact matrix_linear_le_lem_662
    have h_mvpoly_poly_hyp_130 : MvPolynomial.eval ![0, 1] (MvPolynomial.map φp (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (derivative ArtinGaloisNs1534))) ≠ 0 := by
      rw [mvpoly_poly_coeff_eq_lem_52 h_eq_hyp_3082, ← mvpoly_poly_eq_lem_1586, Polynomial.coeff_map]
      intro h0
      have hr := h_step_hyp_13110 (AlgClosureLoc6 p) φp h_ne_zero_hyp_1118
      have hz : A₀.map φp = 0 := by
        ext i j
        simp [hA₀, h0]
      rw [hz, Matrix.rank_zero] at hr
      have hunit : IsUnit (A₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        exact isUnit_iff_ne_zero.2 (by simpa [hA₀] using h_step_hyp_10948)
      rw [Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have schemes_curves_mem_lem_272 := nat_deg_tot_deg_le_of_mvpoly_poly_lem_26 h_eq_hyp_3082 h_mvpoly_poly_hyp_130 h_step_hyp_26740
    have h_step_hyp_47410 : mvpolyPolyDef_462 (MvPolynomial.map φp (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (derivative ArtinGaloisNs1534))) ≠ 0 := by
      intro h0
      apply h_mvpoly_poly_hyp_130
      rw [mvpoly_poly_coeff_eq_lem_52 h_eq_hyp_3082, h0, Polynomial.coeff_zero]
    have hD1 := nat_deg_le_lem_80 (e := e) ((nat_deg_le_of_mvpoly_poly_lem_2 _).trans h_eq_hyp_3082.totalDegree_le) h_step_hyp_47410
      ((nat_deg_le_of_mvpoly_poly_lem_2 _).trans h_eq_hyp_5904.totalDegree_le) (map_dvd mvpolyPolyDef_462 h_step_hyp_26740) (map_dvd mvpolyPolyDef_462 h_log_height_hyp)
    have h_eq_hyp_6110 : A.map φp = matrixCoeffDef_24 e D (mvpolyPolyDef_462 (MvPolynomial.map φp (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (derivative ArtinGaloisNs1534))))
        (mvpolyPolyDef_462 (MvPolynomial.map φp (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (mvpolyPolyMvpolyDef_192 ArtinGaloisNs1534 α₁ β₁ h_mvpoly_poly_hyp_52)))) := by
      rw [hA, matrix_linear_eq_lem_11974, mvpoly_poly_eq_lem_1586, mvpoly_poly_eq_lem_1586]
    have hAF : A.map (algebraMap (𝓞 F) F) = matrixCoeffDef_24 e D
        (mvpolyPolyDef_462 (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))))
        (mvpolyPolyDef_462 (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (mvpolyPolyDerivDef_68 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (α₁ : F) (β₁ : F) (h_mvpoly_poly_hyp_52.map (algebraMap (𝓞 F) F))))) := by
      rw [hA, matrix_linear_eq_lem_11974, mvpoly_poly_eq_lem_1586, mvpoly_poly_eq_lem_1586, h_eq_hyp_674, h_eq_hyp_8538]
    have hcF : (mvpolyPolyDef_462 (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534)))).coeff D ≠ 0 := by
      rw [← mvpoly_poly_coeff_eq_lem_52 h_eq_hyp_9642]
      exact matrix_linear_le_lem_662
    have h_deriv_hyp_24 : (mvpolyPolyDef_462 (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534)))).natDegree = D :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ((nat_deg_le_of_mvpoly_poly_lem_2 _).trans h_eq_hyp_9642.totalDegree_le) hcF
    have h_step_hyp_10828 : mvpolyPolyDef_462 (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hcF
      exact hcF rfl
    have val_fld_5152 := nat_deg_le_lem_130 (e := e) h_deriv_hyp_24 h_step_hyp_10828 ((nat_deg_le_of_mvpoly_poly_lem_2 _).trans h_eq_hyp_7800.totalDegree_le)
    have hC := nat_deg_lt_of_tot_deg_lem h_eq_hyp_9642 h_eq_hyp_7800 h_mem_hyp_750.R h_step_hyp_10828
    have hrank := h_step_hyp_56802 (AlgClosureLoc6 p) φp h_ne_zero_hyp_404
    rw [h_eq_hyp_6110, hAF] at hrank
    omega

end Main

end Arithmetic2.D
