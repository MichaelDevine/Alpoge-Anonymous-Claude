module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly78
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876
open MvPolynomial aux_sym_5167.V.aux_sym_7037 Fintype Matrix
open scoped Nat

namespace AuxNs2456

theorem aux_lem_27466 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem mvpoly_lem_83 (g : ℕ) {σ : Type} : aux_sym_388 g (0 : MvPolynomial σ ℤ) := by
  simp [aux_sym_388]

theorem sum_lem_165 {M : Type} [AddCommMonoid M] {m n : ℕ} (hmn : m ≤ n) (F : Fin m → M) :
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
theorem aux_sym_8037 (S : Subring K) {w : ι → K} (hw : ∀ l, w l ∈ S) (P : MvPolynomial ι ℤ) : aeval w P ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using S.add_mem hp hq
  | mul_X p l hp => simpa using S.mul_mem hp (hw l)

theorem aux_le_lem_9322 (N : ℕ) (w : ι → K) : subringDef_8 N w ≤ (gen w).toSubring := by
  refine Subring.closure_le.mpr ?_
  rintro x (rfl | ⟨l, rfl⟩)
  · exact (gen w).inv_mem ((gen w).natCast_mem N)
  · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self l)

omit [CharZero K] in
theorem aeval_eval_eq_of_mvpoly_lem_45 {Λ : Type} [CommRing Λ] (ψ : Λ →+* K) (w : ι → K) (F : MvPolynomial ι ℤ) :
    eval₂Hom ψ w (aux_sym_1546 Λ F) = aeval w F := by
  rw [eval₂Hom_map_hom, aeval_def, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

theorem mvpoly_eq_of_localization_lem {Λ : Type} [CommRing Λ] [Algebra ℤ Λ] (n : ℤ) [IsLocalization.Away n Λ]
    (P : MvPolynomial ι Λ) : ∃ (k : ℕ) (F : MvPolynomial ι ℤ), C ((n : Λ) ^ k) * P = aux_sym_1546 Λ F := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨k, a, h⟩ := IsLocalization.Away.surj n c
    refine ⟨k, C a, ?_⟩
    simp only [eq_intCast] at h
    rw [← C_mul, mul_comm, h]
    simp [aux_sym_1546]
  | add p q hp hq =>
    obtain ⟨k₁, F₁, h₁⟩ := hp
    obtain ⟨k₂, F₂, h₂⟩ := hq
    refine ⟨k₁ + k₂, C (n ^ k₂) * F₁ + C (n ^ k₁) * F₂, ?_⟩
    have e₁ : aux_sym_1546 Λ (C (n ^ k₂) * F₁) = C ((n : Λ) ^ k₂) * (C ((n : Λ) ^ k₁) * p) := by
      rw [h₁]; simp [aux_sym_1546]
    have e₂ : aux_sym_1546 Λ (C (n ^ k₁) * F₂) = C ((n : Λ) ^ k₁) * (C ((n : Λ) ^ k₂) * q) := by
      rw [h₂]; simp [aux_sym_1546]
    rw [map_add, e₁, e₂, pow_add, C_mul]
    ring
  | mul_X p l hp =>
    obtain ⟨k, F, h⟩ := hp
    exact ⟨k, F * X l, by rw [map_mul, ← h, map_X, mul_assoc]⟩

omit [CharZero K] in
theorem mem_of_mvpoly_ideal_lem_19 {Λ : Type} [CommRing Λ] [Algebra ℤ Λ] (n : ℤ) [IsLocalization.Away n Λ] (ψ : Λ →+* K)
    {w : ι → K} {κ : Type} {f : κ → MvPolynomial ι ℤ} {M : ℕ}
    (hgen : ∀ F ∈ aux_decl_31 w, ∃ a : ℕ, M ^ a • F ∈ Ideal.span (Set.range f))
    (hM : IsUnit (M : Λ)) (hn : IsUnit (n : Λ)) (P : MvPolynomial ι Λ) (hP : eval₂Hom ψ w P = 0) :
    P ∈ mvpolyIdealDef_4 Λ f := by
  obtain ⟨k, F, hF⟩ := mvpoly_eq_of_localization_lem n P
  have aux_sym_5181 : F ∈ aux_decl_31 w := by
    rw [RingHom.mem_ker]
    show aeval w F = 0
    rw [← aeval_eval_eq_of_mvpoly_lem_45 ψ w, ← hF, map_mul, hP, mul_zero]
  obtain ⟨a, ha⟩ := hgen F aux_sym_5181
  have hmem := Ideal.mem_map_of_mem (aux_sym_1546 Λ) ha
  rw [Ideal.map_span, ← Set.range_comp, map_nsmul, ← hF, nsmul_eq_mul, ← mul_assoc] at hmem
  refine (Ideal.unit_mul_mem_iff_mem _ ?_).mp hmem
  have hu : IsUnit (C ((M : Λ) ^ a * (n : Λ) ^ k) : MvPolynomial ι Λ) := ((hM.pow a).mul (hn.pow k)).map C
  simpa [C_mul, C_pow] using hu

variable (N : ℕ) (w : ι → K)

abbrev aux_sym_1424 (hN : N ≠ 0) : Localization.Away (N : ℤ) →+* K :=
  IsLocalization.Away.lift (N : ℤ) (g := Int.castRingHom K) (by simpa using hN)

theorem eval_mem_of_mvpoly_localization_lem (hN : N ≠ 0) (P : MvPolynomial ι (Localization.Away (N : ℤ))) :
    eval₂Hom (aux_sym_1424 N hN) w P ∈ subringDef_8 N w := by
  have hinv : (N : K)⁻¹ ∈ subringDef_8 N w := Subring.subset_closure (Set.mem_insert _ _)
  induction P using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨k, a, h⟩ := IsLocalization.Away.surj (N : ℤ) c
    have h' := congrArg (aux_sym_1424 (K := K) N hN) h
    simp only [map_mul, map_pow, aux_sym_1424, IsLocalization.Away.lift_eq] at h'
    have hN' : (N : K) ≠ 0 := by exact_mod_cast hN
    have hc : IsLocalization.Away.lift (N : ℤ) (g := Int.castRingHom K) (by simpa using hN) c =
        (a : K) * (N : K)⁻¹ ^ k := by
      rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hN')]
      simpa using h'
    simp only [eval₂Hom_C, aux_sym_1424, hc]
    exact (subringDef_8 N w).mul_mem (intCast_mem _ a) ((subringDef_8 N w).pow_mem hinv k)
  | add p q hp hq => simpa using (subringDef_8 N w).add_mem hp hq
  | mul_X p l hp =>
    simpa using (subringDef_8 N w).mul_mem hp (Subring.subset_closure (Set.mem_insert_of_mem _ (Set.mem_range_self l)))

theorem eval_eq_lem_73 (hN : N ≠ 0) {x : K} (hx : x ∈ subringDef_8 N w) :
    ∃ P : MvPolynomial ι (Localization.Away (N : ℤ)), eval₂Hom (aux_sym_1424 N hN) w P = x := by
  suffices h : subringDef_8 N w ≤ (eval₂Hom (aux_sym_1424 N hN) w).range from h hx
  refine Subring.closure_le.mpr ?_
  rintro y (rfl | ⟨l, rfl⟩)
  · refine ⟨C (IsLocalization.Away.invSelf (N : ℤ)), ?_⟩
    have h1 := congrArg (aux_sym_1424 (K := K) N hN) (IsLocalization.Away.mul_invSelf (S := Localization.Away (N : ℤ)) (N : ℤ))
    simp only [map_mul, map_one, aux_sym_1424, IsLocalization.Away.lift_eq] at h1
    rw [eval₂Hom_C]
    exact eq_inv_of_mul_eq_one_right (by simpa using h1)
  · exact ⟨X l, eval₂Hom_X' _ _ _⟩

end AuxNs2456

open AuxNs2456 in
theorem aux_sym_6702 : AuxNs2456 := by
  intro G G' hL h_step_8352 aux_sym_9300 h_step_28508 E g ι κ μ _ _ _ w v hw aux_sym_6589 hκ
  obtain ⟨f, hf, hgen⟩ := aux_sym_9300 E g ι w hw
  obtain ⟨m, A, hA, h_step_3361⟩ := h_step_28508 E g ι κ μ w v hw aux_sym_6589 hκ
  obtain ⟨m', B, hB, hAB, h_step_10183⟩ :=
    h_step_8352.2.2.2.2.2.1 (G g) ι (Fin m) κ (Fin (G g)) A f hA (by simp) (fun j => (hf j).2)
  have aux_sym_4939 : G g ≤ G' g := Lift.le hL (i := 1) le_rfl (by norm_num)
  have aux_sym_7803 : G (G g) ≤ G' g := Lift.le hL (i := 2) le_rfl (by norm_num)
  have hm' : m' ≤ G' g := by
    have := hB.1
    simp only [card_fin] at this
    omega
  have hrel : Ideal.span (Set.range f) ≤ aux_decl_31 w :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (hf j).1)
  have h_step_5237 : ∀ P : MvPolynomial ι ℤ, aeval w P ∈ gen w := fun P =>
    aux_sym_8037 (gen w).toSubring (fun l => IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self l)) P
  let b : Fin (G' g) → κ → MvPolynomial ι ℤ := fun i j => if h : (i : ℕ) < m' then B j ⟨i, h⟩ else 0
  refine ⟨b, fun i j => ?_, fun i s => ?_, ?_⟩
  · by_cases h : (i : ℕ) < m'
    · simpa [b, h] using aux_lem_27466 aux_sym_7803 (hB.2 j ⟨i, h⟩)
    · simpa [b, h] using mvpoly_lem_83 (G' g)
  · by_cases h : (i : ℕ) < m'
    · simp only [b, h, dite_true]
      refine (h_step_3361 (fun j => aeval w (B j ⟨i, h⟩)) (fun j => h_step_5237 _)).mpr (fun r => ?_) s
      have hr := hrel (hAB r ⟨i, h⟩)
      rw [RingHom.mem_ker, Matrix.mul_apply] at hr
      simpa using hr
    · simp [b, h]
  · intro N hN hdvd a ha
    set ψ := aux_sym_1424 (K := E.K) N hN
    have h_step_3933 : IsUnit (N : (Localization.Away (N : ℤ))) := by
      simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (N : ℤ)) (N : ℤ)
    have hunit : ∀ t : ℕ, t ∣ N → IsUnit (t : (Localization.Away (N : ℤ))) := fun t ht => by
      obtain ⟨u, rfl⟩ := ht
      exact isUnit_of_mul_isUnit_left (by simpa using h_step_3933)
    have h_step_22650 : IsUnit ((N : ℤ) : (Localization.Away (N : ℤ))) := by simpa using h_step_3933
    have hlift : ∀ j, ∃ P : MvPolynomial ι (Localization.Away (N : ℤ)), eval₂Hom ψ w P = a j := fun j =>
      eval_eq_lem_73 N w hN (a j).2
    choose x hx using hlift
    have aux_sym_6647 := (h_step_3361 (fun j => (a j : E.K)) (fun j => aux_le_lem_9322 N w (a j).2)).mp ha
    have h_step_52958 : ∀ r, (A.map (aux_sym_1546 (Localization.Away (N : ℤ))) *ᵥ x) r ∈ mvpolyIdealDef_4 (Localization.Away (N : ℤ)) f := fun r => by
      refine mem_of_mvpoly_ideal_lem_19 (Λ := Localization.Away (N : ℤ)) (N : ℤ) ψ hgen
        (hunit _ ((Nat.factorial_dvd_factorial aux_sym_4939).trans hdvd)) h_step_22650 _ ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
      simp only [aeval_eval_eq_of_mvpoly_lem_45, hx]
      exact aux_sym_6647 r
    obtain ⟨z, hz⟩ := h_step_10183 (Localization.Away (N : ℤ)) (hunit _ ((Nat.factorial_dvd_factorial aux_sym_7803).trans hdvd)) x h_step_52958
    refine ⟨fun i => if h : (i : ℕ) < m' then ⟨eval₂Hom ψ w (z ⟨i, h⟩), eval_mem_of_mvpoly_localization_lem N w hN _⟩ else 0,
      fun j => ?_⟩
    have hj := congrArg (eval₂Hom ψ w) (congrFun hz j)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul] at hj
    simp only [aeval_eval_eq_of_mvpoly_lem_45, hx] at hj
    rw [← hj, ← sum_lem_165 hm']
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : (i : ℕ) < m'
    · simp [b, h, mul_comm]
    · simp [b, h]

end aux_sym_5167.AuxNs2876
