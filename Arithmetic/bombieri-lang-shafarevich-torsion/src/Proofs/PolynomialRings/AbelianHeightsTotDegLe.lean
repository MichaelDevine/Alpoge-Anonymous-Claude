module
public import Proofs.PolynomialRings.AbelianHeightsUniversalMvpolyPolyStruct352
public import Proofs.WittSubspace.AbelianHeightsSum176

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 SharpForm

variable {𝒞 : Cone} {d₀ d' : ℕ}

section h_step_hyp_13898

private theorem tot_deg_le_of_mvpoly_poly_lem_142 {σ τ R K : Type*} [CommRing R] [CommRing K]
    (φ : R →+* MvPolynomial σ K) (hφ : ∀ r, (φ r).totalDegree = 0) (g : τ → MvPolynomial σ K)
    (F : MvPolynomial τ R) (B : ℕ)
    (hB : ∀ m ∈ F.support, (m.sum fun j k => k * (g j).totalDegree) ≤ B) :
    (eval₂Hom φ g F).totalDegree ≤ B := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine totalDegree_finsetSum_le fun m hm => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [hφ, zero_add]
  refine (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun j _ => totalDegree_pow _ _).trans ?_)
  exact hB m hm

private theorem mvpoly_poly_tot_deg_eq_zero_lem_8 {σ K : Type*} [CommRing K] (n : ℤ) :
    (Int.castRingHom (MvPolynomial σ K) n).totalDegree = 0 := by
  rw [eq_intCast, ← map_intCast (C : K →+* MvPolynomial σ K)]
  exact totalDegree_C _

private theorem tot_deg_le_of_mvpoly_poly_lem_158 {σ K : Type*} [CommRing K]
    (q : Polynomial (MvPolynomial σ K)) (x : MvPolynomial σ K) (A D B : ℕ)
    (hA : ∀ n, (q.coeff n).totalDegree ≤ A) (hD : q.natDegree ≤ D) (hx : x.totalDegree ≤ B) :
    (q.eval x).totalDegree ≤ A + D * B := by
  rw [Polynomial.eval_eq_sum_range]
  refine totalDegree_finsetSum_le fun i hi => ?_
  refine (totalDegree_mul _ _).trans (add_le_add (hA i) ((totalDegree_pow _ _).trans ?_))
  have : i ≤ D := by have := Finset.mem_range.1 hi; omega
  exact Nat.mul_le_mul this hx

private theorem poly_coeff_le_of_mvpoly_lem_20 {σ K : Type*} [CommRing K] {d : ℕ}
    (f : Fin d → MvPolynomial σ K) (A : ℕ) (hf : ∀ k, (f k).totalDegree ≤ A) (n : ℕ) :
    ((∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff n).totalDegree ≤ A := by
  rw [Polynomial.finsetSum_coeff]
  refine totalDegree_finsetSum_le fun k _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs
  · exact hf k
  · simp

private theorem poly_nat_deg_sum_le_lem_4 {R : Type*} [CommRing R] {d : ℕ} (f : Fin d → R) :
    (∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).natDegree ≤ d :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans k.2.le

private theorem poly_coeff_le_of_mvpoly_lem_6 {σ K : Type*} [CommRing K] {d : ℕ}
    (f : Fin d → MvPolynomial σ K) (A : ℕ) (hf : ∀ k, (f k).totalDegree ≤ A) (n : ℕ) :
    ((Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff
      n).totalDegree ≤ A := by
  rw [Polynomial.coeff_add]
  refine (totalDegree_add _ _).trans (max_le ?_ (poly_coeff_le_of_mvpoly_lem_20 f A hf n))
  rw [Polynomial.coeff_X_pow]
  split_ifs <;> simp

private theorem poly_nat_deg_sum_le_lem_6 {R : Type*} [CommRing R] {d : ℕ} (f : Fin d → R) :
    (Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).natDegree ≤ d :=
  (Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le d)
    (poly_nat_deg_sum_le_lem_4 f))

private theorem poly_deriv_le_of_mvpoly_lem_6 {σ K : Type*} [CommRing K]
    (q : Polynomial (MvPolynomial σ K)) (A : ℕ) (hq : ∀ n, (q.coeff n).totalDegree ≤ A) (n : ℕ) :
    ((Polynomial.derivative q).coeff n).totalDegree ≤ A := by
  rw [Polynomial.coeff_derivative]
  refine (totalDegree_mul _ _).trans ?_
  have h0 : ((n : MvPolynomial σ K) + 1).totalDegree = 0 := by
    rw [← Nat.cast_succ, ← map_natCast (C : K →+* MvPolynomial σ K)]
    exact totalDegree_C _
  rw [h0, add_zero]
  exact hq _

variable (K : Type) [CommRing K] [Nontrivial K]

private theorem tot_deg_le_lem_68 (t : SharpForm 𝒞 d₀ d') :
    (polynomialRingsDef_1132 K t : MvpolyPolyStruct352 𝒞 d₀ d' K).totalDegree ≤ 2 := by
  refine (totalDegree_mul _ _).trans ?_
  simp [polynomialRingsDef_234, polynomialRingsDef_870, totalDegree_X]

private theorem tot_deg_le_lem_166 (c : Bool) (t : SharpForm 𝒞 d₀ d') :
    (if absDef_458 c t then polynomialRingsDef_1132 K t else (0 : MvpolyPolyStruct352 𝒞 d₀ d' K)).totalDegree ≤ 2 := by
  split_ifs
  · exact tot_deg_le_lem_68 K t
  · simp

private theorem tot_deg_le_lem_176 (c : Bool) (q : mvpolyPolyDef_678 𝒞 d₀ d') :
    (primeDef_8 K c q).totalDegree ≤ 2 * q.totalDegree := by
  refine tot_deg_le_of_mvpoly_poly_lem_142 _ (fun r => mvpoly_poly_tot_deg_eq_zero_lem_8 r) _ _ _ fun m hm => ?_
  calc (m.sum fun j k => k * (if absDef_458 c j then polynomialRingsDef_1132 K j else 0).totalDegree)
      ≤ m.sum fun _ k => k * 2 :=
        Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (tot_deg_le_lem_166 K c j)
    _ = 2 * m.sum fun _ k => k := by
        simp only [Finsupp.sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 2 * q.totalDegree := Nat.mul_le_mul_left _ (le_totalDegree hm)

private theorem tot_deg_le_of_poly_coeff_lem_2 (c : Bool) (q : Polynomial (mvpolyPolyDef_678 𝒞 d₀ d'))
    (x : MvpolyPolyStruct352 𝒞 d₀ d' K) (D B : ℕ) (hq : ∀ n, (q.coeff n).totalDegree ≤ 1)
    (hD : q.natDegree ≤ D) (hx : x.totalDegree ≤ B) :
    ((q.map (primeDef_8 K c)).eval x).totalDegree ≤ 2 + D * B := by
  refine tot_deg_le_of_mvpoly_poly_lem_158 _ _ 2 D B (fun n => ?_) ((Polynomial.natDegree_map_le).trans hD) hx
  rw [Polynomial.coeff_map]
  exact (tot_deg_le_lem_176 K c _).trans (by have := hq n; omega)

private theorem tot_deg_le_lem_42 (t : SharpForm 𝒞 d₀ d') :
    (X t : mvpolyPolyDef_678 𝒞 d₀ d').totalDegree ≤ 1 := by
  rw [totalDegree_X]

private theorem tot_deg_le_lem_86 : (mvpolyPolyDef_1296 K : MvpolyPolyStruct352 𝒞 d₀ d' K).totalDegree ≤ 1 := by
  simp [mvpolyPolyDef_1296, totalDegree_X]

private theorem tot_deg_le_lem_32 (c : Bool) :
    (polynomialRingsDef_910 K c : MvpolyPolyStruct352 𝒞 d₀ d' K).totalDegree ≤ d' + 2 := by
  have := tot_deg_le_of_poly_coeff_lem_2 K c (polyDef_12 (𝒞 := 𝒞) (d₀ := d₀) c) (mvpolyPolyDef_1296 K) d' 1
    (poly_coeff_le_of_mvpoly_lem_20 _ 1 fun k => tot_deg_le_lem_42 _) (poly_nat_deg_sum_le_lem_4 _)
    (tot_deg_le_lem_86 K)
  unfold polynomialRingsDef_910
  omega

private theorem tot_deg_le_of_poly_coeff_lem (c : Bool) (q : Polynomial (mvpolyPolyDef_678 𝒞 d₀ d'))
    (hq : ∀ n, (q.coeff n).totalDegree ≤ 1) (hD : q.natDegree ≤ d₀) :
    ((q.map (primeDef_8 K c)).eval (polynomialRingsDef_910 K c)).totalDegree ≤ 2 + d₀ * (d' + 2) :=
  tot_deg_le_of_poly_coeff_lem_2 K c q _ d₀ (d' + 2) hq hD (tot_deg_le_lem_32 K c)

private theorem polynomial_rings_prop_lem_1076 (c : Bool) (n : ℕ) :
    ((polySumDef_8 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).coeff n).totalDegree ≤ 1 :=
  poly_coeff_le_of_mvpoly_lem_6 _ 1 (fun _ => tot_deg_le_lem_42 _) n

private theorem polynomial_rings_prop_lem_1990 (c : Bool) :
    (polySumDef_8 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).natDegree ≤ d₀ := poly_nat_deg_sum_le_lem_6 _

private theorem tot_deg_le_lem_132 (c : Bool) :
    (polyDerivDef_2 K c : MvpolyPolyStruct352 𝒞 d₀ d' K).totalDegree ≤ 2 + d₀ * (d' + 2) := by
  have h1 := polynomial_rings_prop_lem_1990 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have h2 := Polynomial.natDegree_derivative_le (polySumDef_8 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c)
  exact tot_deg_le_of_poly_coeff_lem K c _ (poly_deriv_le_of_mvpoly_lem_6 _ 1 (polynomial_rings_prop_lem_1076 c))
    (by omega)

private theorem tot_deg_le_lem_28 (c : Bool) (a : 𝒞.θ) :
    (primeDef_98 K c a : MvpolyPolyStruct352 𝒞 d₀ d' K).totalDegree ≤ 2 + d₀ * (d' + 2) :=
  tot_deg_le_of_poly_coeff_lem K c _ (poly_coeff_le_of_mvpoly_lem_20 _ 1 fun _ => tot_deg_le_lem_42 _)
    (poly_nat_deg_sum_le_lem_4 _)

private theorem poly_deriv_prop_lem (c : Bool) (a : 𝒞.θ) :
    (((Polynomial.derivative (mvpolyPolyPrimeDef_10 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a)).map
      (primeDef_8 K c)).eval (polynomialRingsDef_910 K c)).totalDegree ≤ 2 + d₀ * (d' + 2) :=
  tot_deg_le_of_poly_coeff_lem K c _ (poly_deriv_le_of_mvpoly_lem_6 _ 1
      (poly_coeff_le_of_mvpoly_lem_20 _ 1 fun _ => tot_deg_le_lem_42 _))
    (by
      have h1 : (mvpolyPolyPrimeDef_10 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).natDegree ≤ d₀ :=
        poly_nat_deg_sum_le_lem_4 _
      have h2 := Polynomial.natDegree_derivative_le (mvpolyPolyPrimeDef_10 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a)
      omega)

private theorem tot_deg_le_lem_60 (c : Bool) (j : 𝒞.η) :
    (polynomialRingsDef_240 K c j : MvpolyPolyStruct352 𝒞 d₀ d' K).totalDegree ≤ d' + 2 := by
  have := tot_deg_le_of_poly_coeff_lem_2 K c (polySumDef_16 (𝒞 := 𝒞) (d₀ := d₀) fun k => X (wittSubspaceDef_802 c j k))
    (mvpolyPolyDef_1296 K) d' 1 (poly_coeff_le_of_mvpoly_lem_20 _ 1 fun k => tot_deg_le_lem_42 _)
    (poly_nat_deg_sum_le_lem_4 _) (tot_deg_le_lem_86 K)
  unfold polynomialRingsDef_240
  omega

private theorem tot_deg_le_lem_226 (c : Bool) (f : 𝒞.Φ) :
    (polynomialRingsDef_1088 K c f : MvpolyPolyStruct352 𝒞 d₀ d' K).totalDegree ≤ d' + 2 := by
  have := tot_deg_le_of_poly_coeff_lem_2 K c (polyDef_36 (𝒞 := 𝒞) (d₀ := d₀) c f)
    (mvpolyPolyDef_1296 K) d' 1 (poly_coeff_le_of_mvpoly_lem_20 _ 1 fun k => tot_deg_le_lem_42 _)
    (poly_nat_deg_sum_le_lem_4 _) (tot_deg_le_lem_86 K)
  unfold polynomialRingsDef_1088
  omega

private theorem tot_deg_le_lem_74 (p : ℕ) (c : Bool) (t : SharpForm 𝒞 d₀ d') :
    (polynomialRingsDef_1230 K p c t : MvpolyPolyStruct352 𝒞 d₀ d' K).totalDegree ≤ 4 * p + 1 := by
  unfold polynomialRingsDef_1230
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_pow (polynomialRingsDef_870 K : MvpolyPolyStruct352 𝒞 d₀ d' K) p
    simp only [polynomialRingsDef_234, polynomialRingsDef_870, totalDegree_X] at h1 ⊢
    omega
  · refine (totalDegree_mul _ _).trans ?_
    refine (add_le_add ((totalDegree_mul _ _).trans (add_le_add (totalDegree_pow _ _) le_rfl))
      (totalDegree_pow _ _)).trans ?_
    simp only [polynomialRingsDef_234, polynomialRingsDef_870, totalDegree_X]
    omega

private theorem tot_deg_le_of_prime_lem_6 (p : ℕ) [Fact p.Prime]
    (z : Fin (d₀ + 1) → MvpolyPolyStruct352 𝒞 d₀ d' K) (o : Fin (d₀ + 1) → MvpolyPolyStruct352 𝒞 d₀ d' K)
    (hz : ∀ k : Fin (d₀ + 1), (k : ℕ) < d₀ → (z k).totalDegree ≤ 2)
    (hz' : ∀ k : Fin (d₀ + 1), ¬ (k : ℕ) < d₀ → (z k).totalDegree = 0)
    (ho : ∀ k, (o k).totalDegree ≤ 4 * p + 1) (c : Bool) :
    (eval₂Hom (Int.castRingHom _) (Sum.elim (Sum.elim z o) fun _ => polynomialRingsDef_910 K c)
      (mvpolyPolyPrimeDef_6 p d₀)).totalDegree ≤ (d' + 2) * (p * d₀) + (4 * p + 1) := by
  obtain ⟨hhom, matrix_linear_le_lem_796, -⟩ := Classical.choose_spec (witt_subspace_eq_lem_1488 d₀ p)
  refine tot_deg_le_of_mvpoly_poly_lem_142 _ (fun r => mvpoly_poly_tot_deg_eq_zero_lem_8 r) _ _ _ fun m hm => ?_
  have hw := hhom (mem_support_iff.1 hm)
  have h1 := matrix_linear_le_lem_796 m hm
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hw
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, smul_eq_mul] at hw ⊢
  have IsConvexMeasureExistsPred82 := tot_deg_le_lem_32 K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have e1 : ∀ k : Fin (d₀ + 1), m (Sum.inl (Sum.inl k)) * (z k).totalDegree ≤
      (d' + 2) * (m (Sum.inl (Sum.inl k)) * (d₀ - (k : ℕ))) := by
    intro k
    by_cases hk : (k : ℕ) < d₀
    · have := hz k hk
      have h2 : 1 ≤ d₀ - (k : ℕ) := by omega
      calc m (Sum.inl (Sum.inl k)) * (z k).totalDegree ≤ m (Sum.inl (Sum.inl k)) * (d' + 2) :=
            Nat.mul_le_mul_left _ (by omega)
        _ ≤ m (Sum.inl (Sum.inl k)) * ((d' + 2) * (d₀ - (k : ℕ))) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ h2)
        _ = _ := by ring
    · rw [hz' k hk]; simp
  have e2 : ∀ k : Fin (d₀ + 1), m (Sum.inl (Sum.inr k)) * (o k).totalDegree ≤
      (4 * p + 1) * m (Sum.inl (Sum.inr k)) := fun k => by
    rw [mul_comm]; exact Nat.mul_le_mul_right _ (ho k)
  have matrix_linear_eq_lem_9940 : m (Sum.inr ()) * (polynomialRingsDef_910 K c : MvpolyPolyStruct352 𝒞 d₀ d' K).totalDegree ≤
      (d' + 2) * m (Sum.inr ()) := by rw [mul_comm]; exact Nat.mul_le_mul_right _ IsConvexMeasureExistsPred82
  have s1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => e1 k
  have s2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => e2 k
  rw [← Finset.mul_sum] at s1 s2
  have hw' : ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inl k)) * (d₀ - (k : ℕ)) + m (Sum.inr ()) ≤
      p * d₀ := by
    have : ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inl k)) * (d₀ - (k : ℕ)) +
        ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inr k)) * (p * (d₀ - (k : ℕ))) + m (Sum.inr ()) * 1 =
          p * d₀ := by exact_mod_cast hw
    have := Nat.zero_le (∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inr k)) * (p * (d₀ - (k : ℕ))))
    omega
  have s2' : (4 * p + 1) * ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inr k)) ≤ 4 * p + 1 :=
    (Nat.mul_le_mul_left _ h1).trans (by simp)
  calc _ ≤ (d' + 2) * ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inl k)) * (d₀ - (k : ℕ)) +
        (4 * p + 1) * ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inr k)) + (d' + 2) * m (Sum.inr ()) :=
        add_le_add (add_le_add s1 s2) matrix_linear_eq_lem_9940
    _ ≤ _ := by nlinarith

end h_step_hyp_13898

section h_step_hyp_48490

variable (K : Type) [CommRing K] [Nontrivial K]

private theorem tot_deg_le_of_prime_lem_4 (p : ℕ) [Fact p.Prime] (c : Bool) :
    (primePrimeDef_40 K p c : MvpolyPolyStruct352 𝒞 d₀ d' K).totalDegree ≤ (d' + 2) * (p * d₀) + (4 * p + 1) := by
  refine tot_deg_le_of_prime_lem_6 K p _ _ (fun k hk => ?_) (fun k hk => ?_) (fun k => ?_) c
  · simp only [IsPolynomialRingsLtPred36, dite_eq_left hk]; exact tot_deg_le_lem_68 K _
  · simp only [IsPolynomialRingsLtPred36, dite_eq_right hk, totalDegree_one]
  · unfold IsPolynomialRingsLtPred124
    split_ifs
    · exact tot_deg_le_lem_74 K p c _
    · simp

private theorem tot_deg_le_of_prime_lem_2 (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) :
    (primeDef_162 K p c a : MvpolyPolyStruct352 𝒞 d₀ d' K).totalDegree ≤ (d' + 2) * (p * d₀) + (4 * p + 1) := by
  refine tot_deg_le_of_prime_lem_6 K p _ _ (fun k hk => ?_) (fun k hk => ?_) (fun k => ?_) c
  · simp only [IsPolynomialRingsLtPred20, dite_eq_left hk]; exact tot_deg_le_lem_68 K _
  · simp only [IsPolynomialRingsLtPred20, dite_eq_right hk, totalDegree_zero]
  · unfold IsPrimeLtPred6
    split_ifs
    · exact tot_deg_le_lem_74 K p c _
    · simp

private theorem tot_deg_le_of_prime_lem (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) :
    (polyDerivPrimeDef K p c a : MvpolyPolyStruct352 𝒞 d₀ d' K).totalDegree ≤
      p * ((2 + d₀ * (d' + 2)) + (d' + 2) * d₀ + 5) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have h1 := poly_deriv_prop_lem K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a
  have h2 := tot_deg_le_lem_132 K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have h3 := tot_deg_le_of_prime_lem_4 K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') p c
  have h4 := tot_deg_le_of_prime_lem_2 K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') p c a
  unfold polyDerivPrimeDef
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_neg]
    have := (totalDegree_pow
      (((Polynomial.derivative (mvpolyPolyPrimeDef_10 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a)).map
        (primeDef_8 K c)).eval (polynomialRingsDef_910 K c)) p)
    have := Nat.mul_le_mul_left p h1
    nlinarith
  · refine (totalDegree_mul _ _).trans ?_
    have := totalDegree_pow (polyDerivDef_2 K c : MvpolyPolyStruct352 𝒞 d₀ d' K) p
    have := Nat.mul_le_mul_left p h2
    nlinarith

omit [Nontrivial K] in
private theorem tot_deg_le_lem_98 {ι : Type} {dep : ι → ℕ} (g : ℕ) (P : CoreArithmeticNs16 K dep)
    (G : ConvexMeasureNs106 dep ⊕ Unit → MvpolyPolyStruct352 𝒞 d₀ d' K) (Y M W : ℕ)
    (hG : ∀ v, (G (Sum.inl v)).totalDegree ≤ Y + v.1.2 * M)
    (hW : (G (Sum.inr ())).totalDegree ≤ W) :
    (aeval G (mvpolyPolyDef_1222 K g P)).totalDegree ≤
      Y * P.totalDegree + M * weightedTotalDegree (fun v : ConvexMeasureNs106 dep => v.1.2) P + g * W := by
  unfold mvpolyPolyDef_1222
  rw [map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [show algebraMap K (MvpolyPolyStruct352 𝒞 d₀ d' K) (P.coeff m) = C (P.coeff m) from rfl, totalDegree_C,
    zero_add]
  refine (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun j _ => totalDegree_pow _ _).trans ?_)
  change (Finsupp.sum (m.mapDomain Sum.inl + Finsupp.single (Sum.inr ()) (g - mvpolyPolyDef_612 m))
    fun j k => k * (G j).totalDegree) ≤ _
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_single_index (zero_mul _)]
  have hsum : (m.sum fun v k => k * (G (Sum.inl v)).totalDegree) ≤
      Y * (m.sum fun _ k => k) + M * (m.sum fun v k => k * v.1.2) := by
    simp only [Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have := hG v
    nlinarith
  have IsPolyCoeffNatDegLePred6 : (m.sum fun _ k => k) ≤ P.totalDegree := le_totalDegree hm
  have hw : (m.sum fun v k => k * v.1.2) ≤ weightedTotalDegree (fun v : ConvexMeasureNs106 dep => v.1.2) P := by
    have := le_weightedTotalDegree (fun v : ConvexMeasureNs106 dep => v.1.2) hm
    rw [Finsupp.weight_apply] at this
    simpa [smul_eq_mul] using this
  have he : (g - mvpolyPolyDef_612 m) * (G (Sum.inr ())).totalDegree ≤ g * W :=
    Nat.mul_le_mul (Nat.sub_le _ _) hW
  have := Nat.mul_le_mul_left Y IsPolyCoeffNatDegLePred6
  have := Nat.mul_le_mul_left M hw
  omega

end h_step_hyp_48490

def IsPolynomialRingsLePred196 (d₀ d' g e a : ℕ) : ℕ :=
  a * ((d' + 2) + ((2 + d₀ * (d' + 2)) + (d' + 2)) * (e + 1) +
    ((2 + d₀ * (d' + 2)) + (d' + 2) * d₀ + 5) * g + g * (2 + d₀ * (d' + 2))) +
    (2 + d₀ * (d' + 2))

theorem polynomial_rings_le_lem_874 {d₀ d' g e a D₀ D' G E A : ℕ} (h₀ : d₀ ≤ D₀) (h' : d' ≤ D')
    (hg : g ≤ G) (he : e ≤ E) (ha : a ≤ A) :
    IsPolynomialRingsLePred196 d₀ d' g e a ≤ IsPolynomialRingsLePred196 D₀ D' G E A := by
  unfold IsPolynomialRingsLePred196
  gcongr

theorem deg_prop_of_prime_lem_2 (𝒞 : Cone) (d₀ d' g e b a : ℕ) (p : ℕ) [Fact p.Prime]
    (a₀ : 𝒞.θ) (c : Bool) (P : 𝒞.Φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth)
    (hP : 𝒞.IsPrimePropPred4 p g e b P) (u : Bool) :
    degreeOf (Sum.inr u)
      (mvpolyPolyProdDef_22 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (MatrixLinearNs370.AlgClosureLoc6 p) p g a b a₀ c P) ≤
      p * IsPolynomialRingsLePred196 d₀ d' g e a := by
  unfold IsPolynomialRingsLePred196
  refine (degreeOf_le_totalDegree _ _).trans ?_
  set K := MatrixLinearNs370.AlgClosureLoc6 p
  set Z := d' + 2
  set Y := 2 + d₀ * (d' + 2)
  set L := (2 + d₀ * (d' + 2)) + (d' + 2) * d₀ + 5 with hL
  have hG : ∀ v, (primeDef_148 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c (Sum.inl v)).totalDegree ≤
      (Y + Z) + v.1.2 * (p * L) := by
    rintro ⟨⟨w, l⟩, hl⟩
    rcases w with a' | j
    · change (if l = 0 then primeDef_98 K c a' else polyDerivPrimeDef K p c a').totalDegree ≤ _
      split_ifs with h0
      · exact (tot_deg_le_lem_28 K c a').trans (by omega)
      · have val_fld_1682 : l = 1 := by simp [Cone.depth] at hl; omega
        subst val_fld_1682
        exact (tot_deg_le_of_prime_lem              K p c a').trans (by simp [hL])
    · change (polynomialRingsDef_240 K c j).totalDegree ≤ _
      exact (tot_deg_le_lem_60 K c j).trans (by omega)
  have hW : (primeDef_148 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c (Sum.inr ())).totalDegree ≤ p * Y := by
    simp only [primeDef_148, Sum.elim_inr]
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (tot_deg_le_lem_132 K c))
  have hf : ∀ f, (polynomialRingsDef_1088 K c f ^ p * aeval (primeDef_148 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c)
      (mvpolyPolyDef_1222 K g (P f))).totalDegree ≤
      p * (Z + (Y + Z) * (e + 1) + L * g + g * Y) := by
    intro f
    obtain ⟨-, htd, h_deriv_hyp_20⟩ := hP.1 f
    refine (totalDegree_mul _ _).trans ?_
    have h1 : (polynomialRingsDef_1088 K c f ^ p : MvpolyPolyStruct352 𝒞 d₀ d' K).totalDegree ≤ p * Z :=
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (tot_deg_le_lem_226 K c f))
    have h2 := tot_deg_le_lem_98 K g (P f) _ (Y + Z) (p * L) (p * Y) hG hW
    have h3 := Nat.mul_le_mul_left (Y + Z) htd
    have h4 := Nat.mul_le_mul_left (p * L) h_deriv_hyp_20
    calc _ ≤ p * Z + ((Y + Z) * (p * (e + 1)) + p * L * g + g * (p * Y)) := by omega
      _ = p * (Z + (Y + Z) * (e + 1) + L * g + g * Y) := by ring
  unfold mvpolyPolyProdDef_22
  refine (totalDegree_mul _ _).trans ?_
  have hs := totalDegree_finsetSum_le (s := Finset.univ) fun f _ => hf f
  have deriv_coeff_nat_deg_le_lem_6 := (totalDegree_pow (∑ f, polynomialRingsDef_1088 K c f ^ p * aeval (primeDef_148 (𝒞 := 𝒞) (d₀ := d₀)
    (d' := d') K p c) (mvpolyPolyDef_1222 K g (P f))) a).trans (Nat.mul_le_mul_left a hs)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : (primeDef_98 K c a₀ ^ (p - a * b) : MvpolyPolyStruct352 𝒞 d₀ d' K).totalDegree ≤ p * Y :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.sub_le _ _) (tot_deg_le_lem_28 K c a₀))
  calc _ ≤ a * (p * (Z + (Y + Z) * (e + 1) + L * g + g * Y)) + p * Y := add_le_add deriv_coeff_nat_deg_le_lem_6 polynomial_rings_le_of_mvpoly_poly_lem_152
    _ = _ := by ring

end Arithmetic2.AbelianHeights

