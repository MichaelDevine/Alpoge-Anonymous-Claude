module
public import Proofs.CoreArithmetic.CoreArithmeticNs3048CoreArithmeticNe
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Nilpotent

@[expose] public section

namespace CoreArithmeticNs3048

universe w

open MvPolynomial

section Factorisation

variable {A σ : Type*} [CommRing A] [Finite σ]

noncomputable def degDef (σ : Type*) [Finite σ] (n : ℕ) : Finset (σ →₀ ℕ) :=
  (Finsupp.finite_of_degree_le (σ := σ) n).toFinset

lemma polynomial_rings_iff_lem_362 {n : ℕ} {m : σ →₀ ℕ} :
    m ∈ degDef σ n ↔ (m.sum fun _ e => e) ≤ n := by
  simp only [degDef, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  rfl

abbrev MvpolyPolyStruct402 (σ : Type*) [Finite σ] (n : ℕ) : Type _ :=
  degDef σ n ⊕ degDef σ n

noncomputable def mvpolyPolyDef_1372 (A σ : Type*) [CommRing A] [Finite σ] (n : ℕ)
    (side : degDef σ n → MvpolyPolyStruct402 σ n) : MvPolynomial σ (MvPolynomial (MvpolyPolyStruct402 σ n) A) :=
  ∑ m : degDef σ n, monomial (m : σ →₀ ℕ) (X (side m))

open Classical in
lemma polynomial_rings_mem_of_coeff_lem_4 (n : ℕ) (side : degDef σ n → MvpolyPolyStruct402 σ n) (m : σ →₀ ℕ) :
    (mvpolyPolyDef_1372 A σ n side).coeff m = if h : m ∈ degDef σ n then X (side ⟨m, h⟩) else 0 := by
  classical
  simp only [mvpolyPolyDef_1372, coeff_sum, coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right_iff]
      exact fun e => (hb (Subtype.ext e)).elim
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right_iff]
    rintro rfl
    exact (h b.2).elim

omit [Finite σ] in
lemma tot_deg_le_of_mvpoly_poly_lem_354 {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (p : MvPolynomial σ R) : (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

lemma tot_deg_le_lem_22 (n : ℕ) (side : degDef σ n → MvpolyPolyStruct402 σ n) :
    (mvpolyPolyDef_1372 A σ n side).totalDegree ≤ n := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
  exact (totalDegree_monomial_le _ _).trans (polynomial_rings_iff_lem_362.1 m.2)

noncomputable def mvpolyPolyIdealDef_96 (F : MvPolynomial σ A) (n : ℕ) :
    Ideal (MvPolynomial (MvpolyPolyStruct402 σ n) A) :=
  Ideal.span (Set.range fun m =>
    (mvpolyPolyDef_1372 A σ n Sum.inl * mvpolyPolyDef_1372 A σ n Sum.inr - map C F).coeff m)

abbrev MvpolyPolyTotDegStruct42 (F : MvPolynomial σ A) (n : ℕ) : Type _ :=
  MvPolynomial (MvpolyPolyStruct402 σ n) A ⧸ mvpolyPolyIdealDef_96 F n

lemma mvpoly_poly_tot_deg_le_lem_250 {K : Type*} [CommRing K] [Algebra A K] (F : MvPolynomial σ A) (n : ℕ)
    (φ : MvpolyPolyTotDegStruct42 F n →ₐ[A] K) :
    ∃ G H : MvPolynomial σ K, G * H = map (algebraMap A K) F ∧ G.totalDegree ≤ n ∧
      H.totalDegree ≤ n := by
  set ψ : MvPolynomial (MvpolyPolyStruct402 σ n) A →+* K :=
    (φ.comp (Ideal.Quotient.mkₐ A (mvpolyPolyIdealDef_96 F n))).toRingHom
  refine ⟨map ψ (mvpolyPolyDef_1372 A σ n Sum.inl), map ψ (mvpolyPolyDef_1372 A σ n Sum.inr), ?_,
    (tot_deg_le_of_mvpoly_poly_lem_354 _ _).trans (tot_deg_le_lem_22 _ _),
    (tot_deg_le_of_mvpoly_poly_lem_354 _ _).trans (tot_deg_le_lem_22 _ _)⟩
  have h_step_hyp_14316 : ψ.comp C = algebraMap A K := by
    ext a
    exact (φ.comp (Ideal.Quotient.mkₐ A (mvpolyPolyIdealDef_96 F n))).commutes a
  rw [← sub_eq_zero, ← map_mul, ← h_step_hyp_14316, ← map_map, ← map_sub]
  ext m
  rw [coeff_map]
  have hm : (mvpolyPolyDef_1372 A σ n Sum.inl * mvpolyPolyDef_1372 A σ n Sum.inr - map C F).coeff m ∈
      mvpolyPolyIdealDef_96 F n := Ideal.subset_span ⟨m, rfl⟩
  change φ (Ideal.Quotient.mk _ _) = _
  rw [Ideal.Quotient.eq_zero_iff_mem.2 hm, map_zero]
  simp

lemma polynomial_rings_nonempty_of_mvpoly_poly_lem {K : Type*} [CommRing K] [Algebra A K] (F : MvPolynomial σ A)
    (n : ℕ) (G H : MvPolynomial σ K) (hGH : G * H = map (algebraMap A K) F)
    (hG : G.totalDegree ≤ n) (hH : H.totalDegree ≤ n) :
    Nonempty (MvpolyPolyTotDegStruct42 F n →ₐ[A] K) := by
  classical
  set ψ : MvPolynomial (MvpolyPolyStruct402 σ n) A →ₐ[A] K :=
    aeval (Sum.elim (fun m => G.coeff (m : σ →₀ ℕ)) (fun m => H.coeff (m : σ →₀ ℕ)))
  have key : ∀ (P : MvPolynomial σ K) (side : degDef σ n → MvpolyPolyStruct402 σ n),
      P.totalDegree ≤ n → (∀ m, ψ (X (side m)) = P.coeff (m : σ →₀ ℕ)) →
      map ψ.toRingHom (mvpolyPolyDef_1372 A σ n side) = P := by
    intro P side hP h_step_hyp_57970
    ext m
    rw [coeff_map, polynomial_rings_mem_of_coeff_lem_4]
    split_ifs with h
    · exact h_step_hyp_57970 _
    · symm
      by_contra coeff_ne_zero_of_val_lem
      exact h (polynomial_rings_iff_lem_362.2 ((le_totalDegree (mem_support_iff.2 coeff_ne_zero_of_val_lem)).trans hP))
  have h_eq_hyp_1288 := key G Sum.inl hG fun m => by simp [ψ]
  have h_eq_hyp_8924 := key H Sum.inr hH fun m => by simp [ψ]
  have h_step_hyp_14316 : ψ.toRingHom.comp C = algebraMap A K := by
    ext a
    simp
  refine ⟨Ideal.Quotient.liftₐ _ ψ fun x hx => ?_⟩
  have hle : mvpolyPolyIdealDef_96 F n ≤ RingHom.ker ψ.toRingHom := by
    refine (Ideal.span_le (I := RingHom.ker ψ.toRingHom)).2 ?_
    rintro _ ⟨m, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, ← coeff_map, map_sub, map_mul, h_eq_hyp_1288, h_eq_hyp_8924, map_map,
      h_step_hyp_14316, hGH, sub_self]
    simp
  exact hle hx

end Factorisation

lemma tot_deg_eq_zero_of_mvpoly_poly_lem_4 {K σ : Type*} [Field K] {P : MvPolynomial σ K}
    (h : IsUnit P) : P.totalDegree = 0 :=
  (isUnit_iff_totalDegree_of_isReduced.1 h).2

lemma polynomial_rings_not_of_mvpoly_poly_lem_4 {K σ : Type*} [Field K] {P : MvPolynomial σ K}
    (h : 0 < P.totalDegree) : ¬IsUnit P := fun hu => by
  rw [tot_deg_eq_zero_of_mvpoly_poly_lem_4 hu] at h
  exact h.false

lemma polynomial_rings_prop_of_mvpoly_poly_lem_190 {K σ : Type*} [Field K] {P : MvPolynomial σ K} (h0 : P ≠ 0)
    (h : P.totalDegree = 0) : IsUnit P := by
  rw [totalDegree_eq_zero_iff_eq_C] at h
  rw [h] at h0 ⊢
  exact (Ne.isUnit fun hc => h0 (by rw [hc, C_0])).map C

lemma tot_deg_eq_of_mvpoly_poly_lem_12 {A σ K : Type*} [CommRing A] [Field K] (f : A →+* K)
    (F : MvPolynomial σ A) (m : σ →₀ ℕ) (hm : (m.sum fun _ e => e) = F.totalDegree)
    (hc : f (F.coeff m) ≠ 0) : (map f F).totalDegree = F.totalDegree :=
  le_antisymm (tot_deg_le_of_mvpoly_poly_lem_354 f F)
    (hm ▸ le_totalDegree (mem_support_iff.2 (by rwa [coeff_map])))

theorem MvpolyPolyIrredStruct4 {A σ : Type*} (Ω : Type*) [CommRing A] [Finite σ] [Field Ω]
    [IsAlgClosed Ω] [Algebra A Ω] [FaithfulSMul A Ω] (F : MvPolynomial σ A)
    (hF : Irreducible (MvPolynomial.map (algebraMap A Ω) F)) :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type w) [Field k] [Algebra A k], algebraMap A k a ≠ 0 →
      Irreducible (MvPolynomial.map (algebraMap A k) F) := by
  classical
  have hinj := FaithfulSMul.algebraMap_injective A Ω
  set d := F.totalDegree with hd
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact hF.ne_zero (map_zero _)
  obtain ⟨m, polynomial_rings_exists_lem_126, hm⟩ := Finset.exists_mem_eq_sup F.support (support_nonempty.2 hF0)
    (fun s => s.sum fun _ e => e)
  have h_finrank_le_hyp_74 : (m.sum fun _ e => e) = d := hm.symm
  set c := F.coeff m
  have hc : c ≠ 0 := mem_support_iff.1 polynomial_rings_exists_lem_126
  have h_mem_hyp_3996 : algebraMap A Ω c ≠ 0 := fun h => hc (hinj (by rw [h, map_zero]))
  have h_tot_deg_eq_hyp : (map (algebraMap A Ω) F).totalDegree = d := tot_deg_eq_of_mvpoly_poly_lem_12 _ F m h_finrank_le_hyp_74 h_mem_hyp_3996
  have core_arithmetic_eq_lem_3242 : 0 < d := by
    rw [← h_tot_deg_eq_hyp, Nat.pos_iff_ne_zero]
    exact fun h => hF.not_isUnit (polynomial_rings_prop_of_mvpoly_poly_lem_190 hF.ne_zero h)
  have hempty : IsEmpty (MvpolyPolyTotDegStruct42 F (d - 1) →ₐ[A] Ω) := by
    refine ⟨fun φ => ?_⟩
    obtain ⟨G, H, hGH, hG, hH⟩ := mvpoly_poly_tot_deg_le_lem_250 F (d - 1) φ
    have h_ne_zero_hyp_1506 : G ≠ 0 := by rintro rfl; exact hF.ne_zero (by rw [← hGH, zero_mul])
    have h_ne_zero_hyp_280 : H ≠ 0 := by rintro rfl; exact hF.ne_zero (by rw [← hGH, mul_zero])
    have hsum := totalDegree_mul_of_isDomain h_ne_zero_hyp_1506 h_ne_zero_hyp_280
    rw [hGH, h_tot_deg_eq_hyp] at hsum
    rcases hF.isUnit_or_isUnit hGH.symm with hu | hu <;>
      · rw [tot_deg_eq_zero_of_mvpoly_poly_lem_4 hu] at hsum
        omega
  obtain ⟨a₁, ha₁, h_step_hyp_52402⟩ := core_arithmetic_ne_zero_lem_590 A
    (MvpolyPolyTotDegStruct42 F (d - 1)) Ω hempty
  refine ⟨c * a₁, fun h => ?_, fun k _ _ hk => ?_⟩
  · have := congrArg (algebraMap A Ω) h
    rw [map_mul, map_zero] at this
    exact mul_ne_zero h_mem_hyp_3996 (fun h' => ha₁ (hinj (by rw [h', map_zero]))) this
  rw [map_mul] at hk
  have h_eq_hyp_9468 : algebraMap A k c ≠ 0 := left_ne_zero_of_mul hk
  have h_ne_zero_hyp_768 : algebraMap A k a₁ ≠ 0 := right_ne_zero_of_mul hk
  have hdk : (map (algebraMap A k) F).totalDegree = d := tot_deg_eq_of_mvpoly_poly_lem_12 _ F m h_finrank_le_hyp_74 h_eq_hyp_9468
  have hP0 : map (algebraMap A k) F ≠ 0 := by
    intro h
    rw [h, totalDegree_zero] at hdk
    omega
  refine ⟨polynomial_rings_not_of_mvpoly_poly_lem_4 (hdk ▸ core_arithmetic_eq_lem_3242), fun G H hGH => ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  rw [not_or] at coeff_ne_zero_of_val_lem
  have h_ne_zero_hyp_1506 : G ≠ 0 := by rintro rfl; exact hP0 (by rw [hGH, zero_mul])
  have h_ne_zero_hyp_280 : H ≠ 0 := by rintro rfl; exact hP0 (by rw [hGH, mul_zero])
  have hsum := totalDegree_mul_of_isDomain h_ne_zero_hyp_1506 h_ne_zero_hyp_280
  rw [← hGH, hdk] at hsum
  have h_lt_hyp_2122 : G.totalDegree ≠ 0 := fun h => coeff_ne_zero_of_val_lem.1 (polynomial_rings_prop_of_mvpoly_poly_lem_190 h_ne_zero_hyp_1506 h)
  have h_norm_lt_hyp_74 : H.totalDegree ≠ 0 := fun h => coeff_ne_zero_of_val_lem.2 (polynomial_rings_prop_of_mvpoly_poly_lem_190 h_ne_zero_hyp_280 h)
  obtain ⟨φ⟩ := polynomial_rings_nonempty_of_mvpoly_poly_lem F (d - 1) G H hGH.symm (by omega) (by omega)
  apply h_ne_zero_hyp_768
  rw [← φ.commutes, h_step_hyp_52402, map_zero]

end CoreArithmeticNs3048
