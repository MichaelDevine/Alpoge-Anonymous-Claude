module
public import Proofs.MvPolynomial.MvpolyPolyRingHom32
public import Proofs.WittVector.WittMvpolyPoly10

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 AuxNs1303

variable {𝒞 : Cone} {d₀ d' : ℕ}

section h_step_12255

private theorem mvpoly_eval_le_of_ring_hom_lem {σ τ R K : Type*} [CommRing R] [CommRing K]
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

private theorem mvpoly_eq_zero_lem_37 {σ K : Type*} [CommRing K] (n : ℤ) :
    (Int.castRingHom (MvPolynomial σ K) n).totalDegree = 0 := by
  rw [eq_intCast, ← map_intCast (C : K →+* MvPolynomial σ K)]
  exact totalDegree_C _

private theorem mvpoly_eval_le_of_poly_lem_2 {σ K : Type*} [CommRing K]
    (q : Polynomial (MvPolynomial σ K)) (x : MvPolynomial σ K) (A D B : ℕ)
    (hA : ∀ n, (q.coeff n).totalDegree ≤ A) (hD : q.natDegree ≤ D) (hx : x.totalDegree ≤ B) :
    (q.eval x).totalDegree ≤ A + D * B := by
  rw [Polynomial.eval_eq_sum_range]
  refine totalDegree_finsetSum_le fun i hi => ?_
  refine (totalDegree_mul _ _).trans (add_le_add (hA i) ((totalDegree_pow _ _).trans ?_))
  have : i ≤ D := by have := Finset.mem_range.1 hi; omega
  exact Nat.mul_le_mul this hx

private theorem mvpoly_poly_le_lem_49 {σ K : Type*} [CommRing K] {d : ℕ}
    (f : Fin d → MvPolynomial σ K) (A : ℕ) (hf : ∀ k, (f k).totalDegree ≤ A) (n : ℕ) :
    ((∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff n).totalDegree ≤ A := by
  rw [Polynomial.finsetSum_coeff]
  refine totalDegree_finsetSum_le fun k _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs
  · exact hf k
  · simp

private theorem poly_sum_le_lem_2 {R : Type*} [CommRing R] {d : ℕ} (f : Fin d → R) :
    (∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).natDegree ≤ d :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans k.2.le

private theorem mvpoly_poly_le_lem_7 {σ K : Type*} [CommRing K] {d : ℕ}
    (f : Fin d → MvPolynomial σ K) (A : ℕ) (hf : ∀ k, (f k).totalDegree ≤ A) (n : ℕ) :
    ((Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff
      n).totalDegree ≤ A := by
  rw [Polynomial.coeff_add]
  refine (totalDegree_add _ _).trans (max_le ?_ (mvpoly_poly_le_lem_49 f A hf n))
  rw [Polynomial.coeff_X_pow]
  split_ifs <;> simp

private theorem poly_sum_le_lem_5 {R : Type*} [CommRing R] {d : ℕ} (f : Fin d → R) :
    (Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).natDegree ≤ d :=
  (Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le d)
    (poly_sum_le_lem_2 f))

private theorem mvpoly_coeff_le_lem_27 {σ K : Type*} [CommRing K]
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

private theorem mvpoly_le_lem_142 (t : AuxNs1303 𝒞 d₀ d') :
    (auxDef_12710 K t : mvpolyDef_285 𝒞 d₀ d' K).totalDegree ≤ 2 := by
  refine (totalDegree_mul _ _).trans ?_
  simp [auxDef_2550, auxDef_9712, totalDegree_X]

private theorem mvpoly_le_lem_283 (c : Bool) (t : AuxNs1303 𝒞 d₀ d') :
    (if aux_sym_8554 c t then auxDef_12710 K t else (0 : mvpolyDef_285 𝒞 d₀ d' K)).totalDegree ≤ 2 := by
  split_ifs
  · exact mvpoly_le_lem_142 K t
  · simp

private theorem mvpoly_le_lem_295 (c : Bool) (q : mvpolyDef_152 𝒞 d₀ d') :
    (ringHomEvalDef K c q).totalDegree ≤ 2 * q.totalDegree := by
  refine mvpoly_eval_le_of_ring_hom_lem _ (fun r => mvpoly_eq_zero_lem_37 r) _ _ _ fun m hm => ?_
  calc (m.sum fun j k => k * (if aux_sym_8554 c j then auxDef_12710 K j else 0).totalDegree)
      ≤ m.sum fun _ k => k * 2 :=
        Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (mvpoly_le_lem_283 K c j)
    _ = 2 * m.sum fun _ k => k := by
        simp only [Finsupp.sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 2 * q.totalDegree := Nat.mul_le_mul_left _ (le_totalDegree hm)

private theorem mvpoly_eval_le_of_poly_lem_4 (c : Bool) (q : Polynomial (mvpolyDef_152 𝒞 d₀ d'))
    (x : mvpolyDef_285 𝒞 d₀ d' K) (D B : ℕ) (hq : ∀ n, (q.coeff n).totalDegree ≤ 1)
    (hD : q.natDegree ≤ D) (hx : x.totalDegree ≤ B) :
    ((q.map (ringHomEvalDef K c)).eval x).totalDegree ≤ 2 + D * B := by
  refine mvpoly_eval_le_of_poly_lem_2 _ _ 2 D B (fun n => ?_) ((Polynomial.natDegree_map_le).trans hD) hx
  rw [Polynomial.coeff_map]
  exact (mvpoly_le_lem_295 K c _).trans (by have := hq n; omega)

private theorem mvpoly_le_lem_89 (t : AuxNs1303 𝒞 d₀ d') :
    (X t : mvpolyDef_152 𝒞 d₀ d').totalDegree ≤ 1 := by
  rw [totalDegree_X]

private theorem mvpoly_le_lem_187 : (auxDef_12636 K : mvpolyDef_285 𝒞 d₀ d' K).totalDegree ≤ 1 := by
  simp [auxDef_12636, totalDegree_X]

private theorem mvpoly_le_lem_60 (c : Bool) :
    (evalDef_24 K c : mvpolyDef_285 𝒞 d₀ d' K).totalDegree ≤ d' + 2 := by
  have := mvpoly_eval_le_of_poly_lem_4 K c (polyDef_29 (𝒞 := 𝒞) (d₀ := d₀) c) (auxDef_12636 K) d' 1
    (mvpoly_poly_le_lem_49 _ 1 fun k => mvpoly_le_lem_89 _) (poly_sum_le_lem_2 _)
    (mvpoly_le_lem_187 K)
  unfold evalDef_24
  omega

private theorem mvpoly_eval_le_of_poly_lem (c : Bool) (q : Polynomial (mvpolyDef_152 𝒞 d₀ d'))
    (hq : ∀ n, (q.coeff n).totalDegree ≤ 1) (hD : q.natDegree ≤ d₀) :
    ((q.map (ringHomEvalDef K c)).eval (evalDef_24 K c)).totalDegree ≤ 2 + d₀ * (d' + 2) :=
  mvpoly_eval_le_of_poly_lem_4 K c q _ d₀ (d' + 2) hq hD (mvpoly_le_lem_60 K c)

private theorem mvpoly_coeff_le_lem_29 (c : Bool) (n : ℕ) :
    ((polySumDef_16 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).coeff n).totalDegree ≤ 1 :=
  mvpoly_poly_le_lem_7 _ 1 (fun _ => mvpoly_le_lem_89 _) n

private theorem poly_le_lem_189 (c : Bool) :
    (polySumDef_16 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).natDegree ≤ d₀ := poly_sum_le_lem_5 _

private theorem mvpoly_le_lem_241 (c : Bool) :
    (polyEvalDef_21 K c : mvpolyDef_285 𝒞 d₀ d' K).totalDegree ≤ 2 + d₀ * (d' + 2) := by
  have h1 := poly_le_lem_189 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have h2 := Polynomial.natDegree_derivative_le (polySumDef_16 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c)
  exact mvpoly_eval_le_of_poly_lem K c _ (mvpoly_coeff_le_lem_27 _ 1 (mvpoly_coeff_le_lem_29 c))
    (by omega)

private theorem mvpoly_le_lem_48 (c : Bool) (a : 𝒞.θ) :
    (evalDef_11 K c a : mvpolyDef_285 𝒞 d₀ d' K).totalDegree ≤ 2 + d₀ * (d' + 2) :=
  mvpoly_eval_le_of_poly_lem K c _ (mvpoly_poly_le_lem_49 _ 1 fun _ => mvpoly_le_lem_89 _)
    (poly_sum_le_lem_2 _)

private theorem mvpoly_poly_le_lem_26 (c : Bool) (a : 𝒞.θ) :
    (((Polynomial.derivative (polySumDef_11 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a)).map
      (ringHomEvalDef K c)).eval (evalDef_24 K c)).totalDegree ≤ 2 + d₀ * (d' + 2) :=
  mvpoly_eval_le_of_poly_lem K c _ (mvpoly_coeff_le_lem_27 _ 1
      (mvpoly_poly_le_lem_49 _ 1 fun _ => mvpoly_le_lem_89 _))
    (by
      have h1 : (polySumDef_11 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).natDegree ≤ d₀ :=
        poly_sum_le_lem_2 _
      have h2 := Polynomial.natDegree_derivative_le (polySumDef_11 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a)
      omega)

private theorem mvpoly_le_lem_119 (c : Bool) (j : 𝒞.η) :
    (evalDef_6 K c j : mvpolyDef_285 𝒞 d₀ d' K).totalDegree ≤ d' + 2 := by
  have := mvpoly_eval_le_of_poly_lem_4 K c (polySumDef_26 (𝒞 := 𝒞) (d₀ := d₀) fun k => X (auxDef_10725 c j k))
    (auxDef_12636 K) d' 1 (mvpoly_poly_le_lem_49 _ 1 fun k => mvpoly_le_lem_89 _)
    (poly_sum_le_lem_2 _) (mvpoly_le_lem_187 K)
  unfold evalDef_6
  omega

private theorem mvpoly_le_lem_343 (c : Bool) (f : 𝒞.Φ) :
    (evalDef_31 K c f : mvpolyDef_285 𝒞 d₀ d' K).totalDegree ≤ d' + 2 := by
  have := mvpoly_eval_le_of_poly_lem_4 K c (polyDef_56 (𝒞 := 𝒞) (d₀ := d₀) c f)
    (auxDef_12636 K) d' 1 (mvpoly_poly_le_lem_49 _ 1 fun k => mvpoly_le_lem_89 _)
    (poly_sum_le_lem_2 _) (mvpoly_le_lem_187 K)
  unfold evalDef_31
  omega

private theorem mvpoly_le_lem_149 (p : ℕ) (c : Bool) (t : AuxNs1303 𝒞 d₀ d') :
    (auxDef_14072 K p c t : mvpolyDef_285 𝒞 d₀ d' K).totalDegree ≤ 4 * p + 1 := by
  unfold auxDef_14072
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_pow (auxDef_9712 K : mvpolyDef_285 𝒞 d₀ d' K) p
    simp only [auxDef_2550, auxDef_9712, totalDegree_X] at h1 ⊢
    omega
  · refine (totalDegree_mul _ _).trans ?_
    refine (add_le_add ((totalDegree_mul _ _).trans (add_le_add (totalDegree_pow _ _) le_rfl))
      (totalDegree_pow _ _)).trans ?_
    simp only [auxDef_2550, auxDef_9712, totalDegree_X]
    omega

private theorem mvpoly_eval_le_of_prime_lem (p : ℕ) [Fact p.Prime]
    (z : Fin (d₀ + 1) → mvpolyDef_285 𝒞 d₀ d' K) (o : Fin (d₀ + 1) → mvpolyDef_285 𝒞 d₀ d' K)
    (hz : ∀ k : Fin (d₀ + 1), (k : ℕ) < d₀ → (z k).totalDegree ≤ 2)
    (hz' : ∀ k : Fin (d₀ + 1), ¬ (k : ℕ) < d₀ → (z k).totalDegree = 0)
    (ho : ∀ k, (o k).totalDegree ≤ 4 * p + 1) (c : Bool) :
    (eval₂Hom (Int.castRingHom _) (Sum.elim (Sum.elim z o) fun _ => evalDef_24 K c)
      (mvpolyPrimeDef_3 p d₀)).totalDegree ≤ (d' + 2) * (p * d₀) + (4 * p + 1) := by
  obtain ⟨hhom, aux_sym_3753, -⟩ := Classical.choose_spec (aux_lem_14088 d₀ p)
  refine mvpoly_eval_le_of_ring_hom_lem _ (fun r => mvpoly_eq_zero_lem_37 r) _ _ _ fun m hm => ?_
  have hw := hhom (mem_support_iff.1 hm)
  have h1 := aux_sym_3753 m hm
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hw
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, smul_eq_mul] at hw ⊢
  have aux_sym_5944 := mvpoly_le_lem_60 K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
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
  have aux_sym_7858 : m (Sum.inr ()) * (evalDef_24 K c : mvpolyDef_285 𝒞 d₀ d' K).totalDegree ≤
      (d' + 2) * m (Sum.inr ()) := by rw [mul_comm]; exact Nat.mul_le_mul_right _ aux_sym_5944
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
        add_le_add (add_le_add s1 s2) aux_sym_7858
    _ ≤ _ := by nlinarith

end h_step_12255

section h_step_42915

variable (K : Type) [CommRing K] [Nontrivial K]

private theorem mvpoly_le_of_prime_lem_4 (p : ℕ) [Fact p.Prime] (c : Bool) :
    (primeEvalDef_6 K p c : mvpolyDef_285 𝒞 d₀ d' K).totalDegree ≤ (d' + 2) * (p * d₀) + (4 * p + 1) := by
  refine mvpoly_eval_le_of_prime_lem K p _ _ (fun k hk => ?_) (fun k hk => ?_) (fun k => ?_) c
  · simp only [auxDef_2830, dite_eq_left hk]; exact mvpoly_le_lem_142 K _
  · simp only [auxDef_2830, dite_eq_right hk, totalDegree_one]
  · unfold auxDef_10642
    split_ifs
    · exact mvpoly_le_lem_149 K p c _
    · simp

private theorem mvpoly_le_of_prime_lem_3 (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) :
    (primeEvalDef_5 K p c a : mvpolyDef_285 𝒞 d₀ d' K).totalDegree ≤ (d' + 2) * (p * d₀) + (4 * p + 1) := by
  refine mvpoly_eval_le_of_prime_lem K p _ _ (fun k hk => ?_) (fun k hk => ?_) (fun k => ?_) c
  · simp only [auxDef_1619, dite_eq_left hk]; exact mvpoly_le_lem_142 K _
  · simp only [auxDef_1619, dite_eq_right hk, totalDegree_zero]
  · unfold auxDef_8705
    split_ifs
    · exact mvpoly_le_lem_149 K p c _
    · simp

private theorem mvpoly_le_of_prime_lem_2 (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) :
    (polyPrimeEvalDef_16 K p c a : mvpolyDef_285 𝒞 d₀ d' K).totalDegree ≤
      p * ((2 + d₀ * (d' + 2)) + (d' + 2) * d₀ + 5) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have h1 := mvpoly_poly_le_lem_26 K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a
  have h2 := mvpoly_le_lem_241 K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have h3 := mvpoly_le_of_prime_lem_4 K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') p c
  have h4 := mvpoly_le_of_prime_lem_3 K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') p c a
  unfold polyPrimeEvalDef_16
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_neg]
    have := (totalDegree_pow
      (((Polynomial.derivative (polySumDef_11 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a)).map
        (ringHomEvalDef K c)).eval (evalDef_24 K c)) p)
    have := Nat.mul_le_mul_left p h1
    nlinarith
  · refine (totalDegree_mul _ _).trans ?_
    have := totalDegree_pow (polyEvalDef_21 K c : mvpolyDef_285 𝒞 d₀ d' K) p
    have := Nat.mul_le_mul_left p h2
    nlinarith

omit [Nontrivial K] in
private theorem mvpoly_aeval_le_lem_25 {ι : Type} {dep : ι → ℕ} (g : ℕ) (P : AuxStruct4 K dep)
    (G : aux_sym_384 dep ⊕ Unit → mvpolyDef_285 𝒞 d₀ d' K) (Y M W : ℕ)
    (hG : ∀ v, (G (Sum.inl v)).totalDegree ≤ Y + v.1.2 * M)
    (hW : (G (Sum.inr ())).totalDegree ≤ W) :
    (aeval G (mvpolyCoeffFinsuppDef_13 K g P)).totalDegree ≤
      Y * P.totalDegree + M * weightedTotalDegree (fun v : aux_sym_384 dep => v.1.2) P + g * W := by
  unfold mvpolyCoeffFinsuppDef_13
  rw [map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [show algebraMap K (mvpolyDef_285 𝒞 d₀ d' K) (P.coeff m) = C (P.coeff m) from rfl, totalDegree_C,
    zero_add]
  refine (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun j _ => totalDegree_pow _ _).trans ?_)
  change (Finsupp.sum (m.mapDomain Sum.inl + Finsupp.single (Sum.inr ()) (g - sumDef_105 m))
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
  have aux_sym_8921 : (m.sum fun _ k => k) ≤ P.totalDegree := le_totalDegree hm
  have hw : (m.sum fun v k => k * v.1.2) ≤ weightedTotalDegree (fun v : aux_sym_384 dep => v.1.2) P := by
    have := le_weightedTotalDegree (fun v : aux_sym_384 dep => v.1.2) hm
    rw [Finsupp.weight_apply] at this
    simpa [smul_eq_mul] using this
  have he : (g - sumDef_105 m) * (G (Sum.inr ())).totalDegree ≤ g * W :=
    Nat.mul_le_mul (Nat.sub_le _ _) hW
  have := Nat.mul_le_mul_left Y aux_sym_8921
  have := Nat.mul_le_mul_left M hw
  omega

end h_step_42915

def auxDef_13207 (d₀ d' g e a : ℕ) : ℕ :=
  a * ((d' + 2) + ((2 + d₀ * (d' + 2)) + (d' + 2)) * (e + 1) +
    ((2 + d₀ * (d' + 2)) + (d' + 2) * d₀ + 5) * g + g * (2 + d₀ * (d' + 2))) +
    (2 + d₀ * (d' + 2))

theorem aux_le_lem_4770 {d₀ d' g e a D₀ D' G E A : ℕ} (h₀ : d₀ ≤ D₀) (h' : d' ≤ D')
    (hg : g ≤ G) (he : e ≤ E) (ha : a ≤ A) :
    auxDef_13207 d₀ d' g e a ≤ auxDef_13207 D₀ D' G E A := by
  unfold auxDef_13207
  gcongr

theorem le_of_prime_lem_66 (𝒞 : Cone) (d₀ d' g e b a : ℕ) (p : ℕ) [Fact p.Prime]
    (a₀ : 𝒞.θ) (c : Bool) (P : 𝒞.Φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) 𝒞.depth)
    (hP : 𝒞.wittMvpolyPrimeDef_6 p g e b P) (u : Bool) :
    degreeOf (Sum.inr u)
      (auxDef_4955 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (aux_sym_1256.aux_sym_7932 p) p g a b a₀ c P) ≤
      p * auxDef_13207 d₀ d' g e a := by
  unfold auxDef_13207
  refine (degreeOf_le_totalDegree _ _).trans ?_
  set K := aux_sym_1256.aux_sym_7932 p
  set Z := d' + 2
  set Y := 2 + d₀ * (d' + 2)
  set L := (2 + d₀ * (d' + 2)) + (d' + 2) * d₀ + 5 with hL
  have hG : ∀ v, (primeDef_97 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c (Sum.inl v)).totalDegree ≤
      (Y + Z) + v.1.2 * (p * L) := by
    rintro ⟨⟨w, l⟩, hl⟩
    rcases w with a' | j
    · change (if l = 0 then evalDef_11 K c a' else polyPrimeEvalDef_16 K p c a').totalDegree ≤ _
      split_ifs with h0
      · exact (mvpoly_le_lem_48 K c a').trans (by omega)
      · have aux_sym_2961 : l = 1 := by simp [Cone.depth] at hl; omega
        subst aux_sym_2961
        exact (mvpoly_le_of_prime_lem_2              K p c a').trans (by simp [hL])
    · change (evalDef_6 K c j).totalDegree ≤ _
      exact (mvpoly_le_lem_119 K c j).trans (by omega)
  have hW : (primeDef_97 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c (Sum.inr ())).totalDegree ≤ p * Y := by
    simp only [primeDef_97, Sum.elim_inr]
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (mvpoly_le_lem_241 K c))
  have hf : ∀ f, (evalDef_31 K c f ^ p * aeval (primeDef_97 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c)
      (mvpolyCoeffFinsuppDef_13 K g (P f))).totalDegree ≤
      p * (Z + (Y + Z) * (e + 1) + L * g + g * Y) := by
    intro f
    obtain ⟨-, htd, h_step_40688⟩ := hP.1 f
    refine (totalDegree_mul _ _).trans ?_
    have h1 : (evalDef_31 K c f ^ p : mvpolyDef_285 𝒞 d₀ d' K).totalDegree ≤ p * Z :=
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (mvpoly_le_lem_343 K c f))
    have h2 := mvpoly_aeval_le_lem_25 K g (P f) _ (Y + Z) (p * L) (p * Y) hG hW
    have h3 := Nat.mul_le_mul_left (Y + Z) htd
    have h4 := Nat.mul_le_mul_left (p * L) h_step_40688
    calc _ ≤ p * Z + ((Y + Z) * (p * (e + 1)) + p * L * g + g * (p * Y)) := by omega
      _ = p * (Z + (Y + Z) * (e + 1) + L * g + g * Y) := by ring
  unfold auxDef_4955
  refine (totalDegree_mul _ _).trans ?_
  have hs := totalDegree_finsetSum_le (s := Finset.univ) fun f _ => hf f
  have aux_sym_5406 := (totalDegree_pow (∑ f, evalDef_31 K c f ^ p * aeval (primeDef_97 (𝒞 := 𝒞) (d₀ := d₀)
    (d' := d') K p c) (mvpolyCoeffFinsuppDef_13 K g (P f))) a).trans (Nat.mul_le_mul_left a hs)
  have aux_sym_8976 : (evalDef_11 K c a₀ ^ (p - a * b) : mvpolyDef_285 𝒞 d₀ d' K).totalDegree ≤ p * Y :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.sub_le _ _) (mvpoly_le_lem_48 K c a₀))
  calc _ ≤ a * (p * (Z + (Y + Z) * (e + 1) + L * g + g * Y)) + p * Y := add_le_add aux_sym_5406 aux_sym_8976
    _ = _ := by ring

end aux_sym_5167.aux_sym_6953

