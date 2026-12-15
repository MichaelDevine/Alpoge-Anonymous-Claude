module
public import Proofs.MatrixLinear.ArtinGaloisNs1256MatrixLinear1596
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256
open MvPolynomial Arithmetic2.V.EffectiveForm Fintype Matrix
open scoped Nat

namespace ArtinGaloisNs1072

theorem mvpoly_poly_le_lem_296 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem mvpoly_poly_le_lem_90 (g : ℕ) {σ : Type} : Bounded2 g (0 : MvPolynomial σ ℤ) := by
  simp [Bounded2]

theorem sum_eq_of_inj_lem_18 {M : Type} [AddCommMonoid M] {m n : ℕ} (hmn : m ≤ n) (F : Fin m → M) :
    ∑ i : Fin n, (if h : (i : ℕ) < m then F ⟨i, h⟩ else 0) = ∑ i : Fin m, F i := by
  have h1 := Fin.sum_univ_eq_sum_range (fun k => if h : k < m then F ⟨k, h⟩ else 0) n
  have h2 := Fin.sum_univ_eq_sum_range (fun k => if h : k < m then F ⟨k, h⟩ else 0) m
  simp only [Fin.is_lt, dite_true, Fin.eta] at h2
  rw [h1, h2]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Finset.sum_range_add]
  simp

variable {K ι : Type} [Field K] [CharZero K]

omit [CharZero K] in
theorem artin_galois_mem_of_mvpoly_poly_lem_90 (S : Subring K) {w : ι → K} (hw : ∀ l, w l ∈ S) (P : MvPolynomial ι ℤ) : aeval w P ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using S.add_mem hp hq
  | mul_X p l hp => simpa using S.mul_mem hp (hw l)

theorem mvpoly_poly_abs_le_lem_40 (N : ℕ) (w : ι → K) : mvpolyPolyIdealDef_44 N w ≤ (gen w).toSubring := by
  refine Subring.closure_le.mpr ?_
  rintro x (rfl | ⟨l, rfl⟩)
  · exact (gen w).inv_mem ((gen w).natCast_mem N)
  · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self l)

omit [CharZero K] in
theorem artin_galois_eq_of_mvpoly_poly_lem_220 {Λ : Type} [CommRing Λ] (ψ : Λ →+* K) (w : ι → K) (F : MvPolynomial ι ℤ) :
    eval₂Hom ψ w (mvpolyPolyIdealDef_42 Λ F) = aeval w F := by
  rw [eval₂Hom_map_hom, aeval_def, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

theorem mvpoly_poly_exists_lem_18 {Λ : Type} [CommRing Λ] [Algebra ℤ Λ] (n : ℤ) [IsLocalization.Away n Λ]
    (P : MvPolynomial ι Λ) : ∃ (k : ℕ) (F : MvPolynomial ι ℤ), C ((n : Λ) ^ k) * P = mvpolyPolyIdealDef_42 Λ F := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨k, a, h⟩ := IsLocalization.Away.surj n c
    refine ⟨k, C a, ?_⟩
    simp only [eq_intCast] at h
    rw [← C_mul, mul_comm, h]
    simp [mvpolyPolyIdealDef_42]
  | add p q hp hq =>
    obtain ⟨k₁, F₁, h₁⟩ := hp
    obtain ⟨k₂, F₂, h₂⟩ := hq
    refine ⟨k₁ + k₂, C (n ^ k₂) * F₁ + C (n ^ k₁) * F₂, ?_⟩
    have e₁ : mvpolyPolyIdealDef_42 Λ (C (n ^ k₂) * F₁) = C ((n : Λ) ^ k₂) * (C ((n : Λ) ^ k₁) * p) := by
      rw [h₁]; simp [mvpolyPolyIdealDef_42]
    have e₂ : mvpolyPolyIdealDef_42 Λ (C (n ^ k₁) * F₂) = C ((n : Λ) ^ k₁) * (C ((n : Λ) ^ k₂) * q) := by
      rw [h₂]; simp [mvpolyPolyIdealDef_42]
    rw [map_add, e₁, e₂, pow_add, C_mul]
    ring
  | mul_X p l hp =>
    obtain ⟨k, F, h⟩ := hp
    exact ⟨k, F * X l, by rw [map_mul, ← h, map_X, mul_assoc]⟩

omit [CharZero K] in
theorem artin_galois_mem_of_mvpoly_poly_lem_64 {Λ : Type} [CommRing Λ] [Algebra ℤ Λ] (n : ℤ) [IsLocalization.Away n Λ] (ψ : Λ →+* K)
    {w : ι → K} {κ : Type} {f : κ → MvPolynomial ι ℤ} {M : ℕ}
    (hgen : ∀ F ∈ primePrimeDef w, ∃ a : ℕ, M ^ a • F ∈ Ideal.span (Set.range f))
    (hM : IsUnit (M : Λ)) (hn : IsUnit (n : Λ)) (P : MvPolynomial ι Λ) (hP : eval₂Hom ψ w P = 0) :
    P ∈ mvpolyPolyIdealDef_16 Λ f := by
  obtain ⟨k, F, hF⟩ := mvpoly_poly_exists_lem_18 n P
  have det_exists_lem_30 : F ∈ primePrimeDef w := by
    rw [RingHom.mem_ker]
    show aeval w F = 0
    rw [← artin_galois_eq_of_mvpoly_poly_lem_220 ψ w, ← hF, map_mul, hP, mul_zero]
  obtain ⟨a, ha⟩ := hgen F det_exists_lem_30
  have hmem := Ideal.mem_map_of_mem (mvpolyPolyIdealDef_42 Λ) ha
  rw [Ideal.map_span, ← Set.range_comp, map_nsmul, ← hF, nsmul_eq_mul, ← mul_assoc] at hmem
  refine (Ideal.unit_mul_mem_iff_mem _ ?_).mp hmem
  have hu : IsUnit (C ((M : Λ) ^ a * (n : Λ) ^ k) : MvPolynomial ι Λ) := ((hM.pow a).mul (hn.pow k)).map C
  simpa [C_mul, C_pow] using hu

variable (N : ℕ) (w : ι → K)

abbrev artinGaloisDef_238 (hN : N ≠ 0) : Localization.Away (N : ℤ) →+* K :=
  IsLocalization.Away.lift (N : ℤ) (g := Int.castRingHom K) (by simpa using hN)

theorem artin_galois_mem_of_mvpoly_poly_lem_38 (hN : N ≠ 0) (P : MvPolynomial ι (Localization.Away (N : ℤ))) :
    eval₂Hom (artinGaloisDef_238 N hN) w P ∈ mvpolyPolyIdealDef_44 N w := by
  have hinv : (N : K)⁻¹ ∈ mvpolyPolyIdealDef_44 N w := Subring.subset_closure (Set.mem_insert _ _)
  induction P using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨k, a, h⟩ := IsLocalization.Away.surj (N : ℤ) c
    have h' := congrArg (artinGaloisDef_238 (K := K) N hN) h
    simp only [map_mul, map_pow, artinGaloisDef_238, IsLocalization.Away.lift_eq] at h'
    have hN' : (N : K) ≠ 0 := by exact_mod_cast hN
    have hc : IsLocalization.Away.lift (N : ℤ) (g := Int.castRingHom K) (by simpa using hN) c =
        (a : K) * (N : K)⁻¹ ^ k := by
      rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hN')]
      simpa using h'
    simp only [eval₂Hom_C, artinGaloisDef_238, hc]
    exact (mvpolyPolyIdealDef_44 N w).mul_mem (intCast_mem _ a) ((mvpolyPolyIdealDef_44 N w).pow_mem hinv k)
  | add p q hp hq => simpa using (mvpolyPolyIdealDef_44 N w).add_mem hp hq
  | mul_X p l hp =>
    simpa using (mvpolyPolyIdealDef_44 N w).mul_mem hp (Subring.subset_closure (Set.mem_insert_of_mem _ (Set.mem_range_self l)))

theorem mvpoly_poly_eq_lem_1350 (hN : N ≠ 0) {x : K} (hx : x ∈ mvpolyPolyIdealDef_44 N w) :
    ∃ P : MvPolynomial ι (Localization.Away (N : ℤ)), eval₂Hom (artinGaloisDef_238 N hN) w P = x := by
  suffices h : mvpolyPolyIdealDef_44 N w ≤ (eval₂Hom (artinGaloisDef_238 N hN) w).range from h hx
  refine Subring.closure_le.mpr ?_
  rintro y (rfl | ⟨l, rfl⟩)
  · refine ⟨C (IsLocalization.Away.invSelf (N : ℤ)), ?_⟩
    have h1 := congrArg (artinGaloisDef_238 (K := K) N hN) (IsLocalization.Away.mul_invSelf (S := Localization.Away (N : ℤ)) (N : ℤ))
    simp only [map_mul, map_one, artinGaloisDef_238, IsLocalization.Away.lift_eq] at h1
    rw [eval₂Hom_C]
    exact eq_inv_of_mul_eq_one_right (by simpa using h1)
  · exact ⟨X l, eval₂Hom_X' _ _ _⟩

end ArtinGaloisNs1072

open ArtinGaloisNs1072 in
theorem artin_galois_eq_lem_6252 : ArtinGaloisNs1072 := by
  intro G G' hL h_step_hyp_9506 core_arithmetic_eq_lem_21646 h_step_hyp_32340 E g ι κ μ _ _ _ w v hw core_arithmetic_eq_lem_15176 hκ
  obtain ⟨f, hf, hgen⟩ := core_arithmetic_eq_lem_21646 E g ι w hw
  obtain ⟨m, A, hA, h_step_hyp_3820⟩ := h_step_hyp_32340 E g ι κ μ w v hw core_arithmetic_eq_lem_15176 hκ
  obtain ⟨m', B, hB, hAB, h_step_hyp_11602⟩ :=
    h_step_hyp_9506.2.2.2.2.2.1 (G g) ι (Fin m) κ (Fin (G g)) A f hA (by simp) (fun j => (hf j).2)
  have val_fld_2938 : G g ≤ G' g := Lift.le hL (i := 1) le_rfl (by norm_num)
  have val_fld_4718 : G (G g) ≤ G' g := Lift.le hL (i := 2) le_rfl (by norm_num)
  have hm' : m' ≤ G' g := by
    have := hB.1
    simp only [card_fin] at this
    omega
  have hrel : Ideal.span (Set.range f) ≤ primePrimeDef w :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (hf j).1)
  have h_step_hyp_5988 : ∀ P : MvPolynomial ι ℤ, aeval w P ∈ gen w := fun P =>
    artin_galois_mem_of_mvpoly_poly_lem_90 (gen w).toSubring (fun l => IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self l)) P
  let b : Fin (G' g) → κ → MvPolynomial ι ℤ := fun i j => if h : (i : ℕ) < m' then B j ⟨i, h⟩ else 0
  refine ⟨b, fun i j => ?_, fun i s => ?_, ?_⟩
  · by_cases h : (i : ℕ) < m'
    · simpa [b, h] using mvpoly_poly_le_lem_296 val_fld_4718 (hB.2 j ⟨i, h⟩)
    · simpa [b, h] using mvpoly_poly_le_lem_90 (G' g)
  · by_cases h : (i : ℕ) < m'
    · simp only [b, h, dite_true]
      refine (h_step_hyp_3820 (fun j => aeval w (B j ⟨i, h⟩)) (fun j => h_step_hyp_5988 _)).mpr (fun r => ?_) s
      have hr := hrel (hAB r ⟨i, h⟩)
      rw [RingHom.mem_ker, Matrix.mul_apply] at hr
      simpa using hr
    · simp [b, h]
  · intro N hN hdvd a ha
    set ψ := artinGaloisDef_238 (K := E.K) N hN
    have h_le_hyp_1094 : IsUnit (N : (Localization.Away (N : ℤ))) := by
      simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (N : ℤ)) (N : ℤ)
    have hunit : ∀ t : ℕ, t ∣ N → IsUnit (t : (Localization.Away (N : ℤ))) := fun t ht => by
      obtain ⟨u, rfl⟩ := ht
      exact isUnit_of_mul_isUnit_left (by simpa using h_le_hyp_1094)
    have h_step_hyp_25628 : IsUnit ((N : ℤ) : (Localization.Away (N : ℤ))) := by simpa using h_le_hyp_1094
    have hlift : ∀ j, ∃ P : MvPolynomial ι (Localization.Away (N : ℤ)), eval₂Hom ψ w P = a j := fun j =>
      mvpoly_poly_eq_lem_1350 N w hN (a j).2
    choose x hx using hlift
    have witt_subspace_eq_zero_lem_174 := (h_step_hyp_3820 (fun j => (a j : E.K)) (fun j => mvpoly_poly_abs_le_lem_40 N w (a j).2)).mp ha
    have h_step_hyp_59856 : ∀ r, (A.map (mvpolyPolyIdealDef_42 (Localization.Away (N : ℤ))) *ᵥ x) r ∈ mvpolyPolyIdealDef_16 (Localization.Away (N : ℤ)) f := fun r => by
      refine artin_galois_mem_of_mvpoly_poly_lem_64 (Λ := Localization.Away (N : ℤ)) (N : ℤ) ψ hgen
        (hunit _ ((Nat.factorial_dvd_factorial val_fld_2938).trans hdvd)) h_step_hyp_25628 _ ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
      simp only [artin_galois_eq_of_mvpoly_poly_lem_220, hx]
      exact witt_subspace_eq_zero_lem_174 r
    obtain ⟨z, hz⟩ := h_step_hyp_11602 (Localization.Away (N : ℤ)) (hunit _ ((Nat.factorial_dvd_factorial val_fld_4718).trans hdvd)) x h_step_hyp_59856
    refine ⟨fun i => if h : (i : ℕ) < m' then ⟨eval₂Hom ψ w (z ⟨i, h⟩), artin_galois_mem_of_mvpoly_poly_lem_38 N w hN _⟩ else 0,
      fun j => ?_⟩
    have hj := congrArg (eval₂Hom ψ w) (congrFun hz j)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul] at hj
    simp only [artin_galois_eq_of_mvpoly_poly_lem_220, hx] at hj
    rw [← hj, ← sum_eq_of_inj_lem_18 hm']
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : (i : ℕ) < m'
    · simp [b, h, mul_comm]
    · simp [b, h]

end Arithmetic2.ArtinGaloisNs1256
