import Proofs.ComplexAnalytic.OptimalSubvarietiesComplexAnalytic96

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs2724
open Set

theorem artin_galois_eq_lem_10430 (K : Subfield ℂ) (S : Set ℂ) (t : ℂ) :
    IsAlgebraic ↥(K ⊔ Subfield.closure S) t ↔ IsAlgebraic (Algebra.adjoin K S) t := by
  have e : K ⊔ Subfield.closure S = (IntermediateField.adjoin K S).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union,
      show range (algebraMap K ℂ) = K from Subtype.range_coe, Subfield.closure_eq]
  rw [e]
  exact IntermediateField.isAlgebraic_adjoin_iff

abbrev polynomial_rings_eq_lem_24 (K : Subfield ℂ) : Matroid ℂ := AlgebraicIndependent.matroid K ℂ

theorem matrix_linear_iff_lem_780 {K : Subfield ℂ} {S : Set ℂ} {t : ℂ} :
    t ∈ (polynomial_rings_eq_lem_24 K).closure S ↔ IsAlgebraic ↥(K ⊔ Subfield.closure S) t := by
  rw [artin_galois_eq_lem_10430, AlgebraicIndependent.matroid_closure_eq]
  rfl

theorem artin_galois_le_lem_2018 {K L : Subfield ℂ} (h : K ≤ L) {t : ℂ} (ht : IsAlgebraic K t) : IsAlgebraic L t :=
  ht.ringHom_of_comp_eq (Subfield.inclusion h) (RingHom.id ℂ) (Subfield.inclusion h).injective rfl

theorem artin_galois_eq_lem_5970 (M : Matroid ℂ) {T : Set ℂ} {e : ℂ} (h : e ∈ M.closure T) : M.eRk (insert e T) = M.eRk T := by
  rw [← M.eRk_closure_eq, Matroid.closure_insert_eq_of_mem_closure h, M.eRk_closure_eq]

theorem tensor_liouville_eq_lem_878 (K : Subfield ℂ) (S : Set ℂ) {T : Set ℂ} (hT : T.Finite) :
    (polynomial_rings_eq_lem_24 K).eRk (S ∪ T) = (polynomial_rings_eq_lem_24 K).eRk S + (polynomial_rings_eq_lem_24 (K ⊔ Subfield.closure S)).eRk T := by
  induction T, hT using Set.Finite.induction_on with
  | empty => simp
  | @insert e T _ _ ih =>
    have k : e ∈ (polynomial_rings_eq_lem_24 K).closure (S ∪ T) ↔ e ∈ (polynomial_rings_eq_lem_24 (K ⊔ Subfield.closure S)).closure T := by
      rw [matrix_linear_iff_lem_780, matrix_linear_iff_lem_780, Subfield.closure_union, sup_assoc]
    rw [union_insert]
    by_cases h : e ∈ (polynomial_rings_eq_lem_24 K).closure (S ∪ T)
    · rw [artin_galois_eq_lem_5970 _ h, artin_galois_eq_lem_5970 _ (k.1 h), ih]
    · rw [Matroid.eRk_insert_eq_add_one ⟨mem_univ e, h⟩, Matroid.eRk_insert_eq_add_one ⟨mem_univ e, fun c => h (k.2 c)⟩, ih,
        add_assoc]

theorem abs_le_lem_2202 {K L : Subfield ℂ} (hL : K ≤ L) {T : Set ℂ} (hT : T.Finite) : (polynomial_rings_eq_lem_24 L).eRk T ≤ (polynomial_rings_eq_lem_24 K).eRk T := by
  induction T, hT using Set.Finite.induction_on with
  | empty => simp
  | @insert e T _ _ ih =>
    by_cases h : e ∈ (polynomial_rings_eq_lem_24 K).closure T
    · rwa [artin_galois_eq_lem_5970 _ h, artin_galois_eq_lem_5970 _ (matrix_linear_iff_lem_780.2 (artin_galois_le_lem_2018 (sup_le_sup_right hL _) (matrix_linear_iff_lem_780.1 h)))]
    · rw [Matroid.eRk_insert_eq_add_one ⟨mem_univ e, h⟩]
      exact (Matroid.eRk_insert_le_add_one _ e T).trans (add_le_add ih le_rfl)

theorem artin_galois_iff_lem_94 {K : Subfield ℂ} {T : Set ℂ} : (polynomial_rings_eq_lem_24 K).eRk T = 0 ↔ ∀ t ∈ T, IsAlgebraic K t := by
  rw [Matroid.eRk_eq_zero_iff (subset_univ T), ← Matroid.closure_empty]
  refine forall₂_congr fun t _ => ?_
  rw [matrix_linear_iff_lem_780, Subfield.closure_empty, sup_bot_eq]

theorem artin_galois_eq_lem_7140 {κ : Type} (K : Subfield ℂ) (z : κ → ℂ) (n : ℕ) :
    (n : ℕ∞) ≤ (polynomial_rings_eq_lem_24 K).eRk (range z) ↔ ∃ j : Fin n → κ, AlgebraicIndependent K fun i => z (j i) := by
  rw [Matroid.le_eRk_iff]
  constructor
  · rintro ⟨I, h1, h2, h3⟩
    obtain ⟨m, f, f1, rfl⟩ := (finite_of_encard_eq_coe h3).fin_param
    obtain rfl : m = n := by simpa [f1.encard_range] using h3
    choose j hj using fun i => h1 (mem_range_self i)
    exact ⟨j, by simpa only [hj] using (algebraicIndependent_subtype_range f1).1 h2⟩
  · rintro ⟨j, hj⟩
    exact ⟨_, range_comp_subset_range j z, hj.to_subtype_range, hj.injective.encard_range.trans (by simp)⟩

def IsMvpolyPolyCoeffNeZeroPred {κ : Type} (x : κ → ℂ) : Set ℂ := {t | ∃ c₀ c, t = x c / x c₀}

variable {κ : Type} [Fintype κ] (K : Subfield ℂ) {x : κ → ℂ}

theorem artin_galois_ne_zero_lem_834 (x : κ → ℂ) : (IsMvpolyPolyCoeffNeZeroPred x).Finite :=
  (finite_range fun p : κ × κ => x p.2 / x p.1).subset fun _ ⟨a, b, h⟩ => ⟨(a, b), h.symm⟩

omit [Fintype κ] in
theorem core_arithmetic_eq_lem_18064 {c₀ : κ} (h : x c₀ ≠ 0) : (polynomial_rings_eq_lem_24 K).eRk (IsMvpolyPolyCoeffNeZeroPred x) = (polynomial_rings_eq_lem_24 K).eRk (range fun c => x c / x c₀) := by
  refine le_antisymm (((polynomial_rings_eq_lem_24 K).eRk_mono ?_).trans_eq ((polynomial_rings_eq_lem_24 K).eRk_closure_eq _))
    ((polynomial_rings_eq_lem_24 K).eRk_mono fun _ ⟨c, e⟩ => ⟨c₀, c, e.symm⟩)
  rintro _ ⟨a, b, rfl⟩
  have m : ∀ c, x c / x c₀ ∈ K ⊔ Subfield.closure (range fun c => x c / x c₀) :=
    fun c => (le_sup_right : _ ≤ K ⊔ _) (Subfield.subset_closure ⟨c, rfl⟩)
  rw [matrix_linear_iff_lem_780, ← div_div_div_cancel_right₀ h]
  exact isAlgebraic_algebraMap (⟨_, div_mem (m b) (m a)⟩ : ↥(K ⊔ Subfield.closure (range fun c => x c / x c₀)))

theorem matrix_linear_eq_lem_7934 (hx : x ≠ 0) : (artinGaloisDef_56 K x : ℕ∞) = (polynomial_rings_eq_lem_24 K).eRk (IsMvpolyPolyCoeffNeZeroPred x) := by
  obtain ⟨c₀, h⟩ := Function.ne_iff.1 hx
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 (((polynomial_rings_eq_lem_24 K).eRk_le_encard _).trans_lt (artin_galois_ne_zero_lem_834 x).encard_lt_top).ne
  rw [← hN, Nat.cast_inj]
  refine IsGreatest.csSup_eq ⟨⟨c₀, (artin_galois_eq_lem_7140 K (fun c => x c / x c₀) N).1 (hN.trans (core_arithmetic_eq_lem_18064 K h)).le⟩, ?_⟩
  rintro n ⟨c, hj⟩
  exact Nat.cast_le.1 ((((artin_galois_eq_lem_7140 K (fun a => x a / x c) n).2 hj).trans
    ((polynomial_rings_eq_lem_24 K).eRk_mono (show _ ⊆ IsMvpolyPolyCoeffNeZeroPred x from fun _ ⟨a, e⟩ => ⟨c, a, e.symm⟩))).trans_eq hN.symm)

theorem artin_galois_eq_lem_7876 : IsFinrankSubmoduleAbsLePred := by
  intro κ κ' _ _ K x y hx hy
  refine ⟨fun c₀ h n => ?_, Nat.cast_injective (R := ℕ∞) ?_, ?_, fun L hL => ?_⟩
  · rw [← artin_galois_eq_lem_7140 K fun c => x c / x c₀, ← core_arithmetic_eq_lem_18064 K h, ← matrix_linear_eq_lem_7934 K hx, Nat.cast_le]
  · simp only [Nat.cast_add, matrix_linear_eq_lem_7934 _ hx, matrix_linear_eq_lem_7934 _ hy]
    exact (tensor_liouville_eq_lem_878 K _ (artin_galois_ne_zero_lem_834 y)).symm.trans (union_comm _ _ ▸ tensor_liouville_eq_lem_878 K _ (artin_galois_ne_zero_lem_834 x))
  · rw [← Nat.cast_eq_zero (R := ℕ∞), matrix_linear_eq_lem_7934 _ hy, artin_galois_iff_lem_94]
    exact ⟨fun h _ ⟨a, b, e⟩ => e ▸ h a b, fun h a b => h _ ⟨a, b, rfl⟩⟩
  · have h1 : artinGaloisDef_56 L x ≤ artinGaloisDef_56 K x := Nat.cast_le.1 ((matrix_linear_eq_lem_7934 L hx).trans_le ((abs_le_lem_2202 hL (artin_galois_ne_zero_lem_834 x)).trans_eq (matrix_linear_eq_lem_7934 K hx).symm))
    refine ⟨h1, fun h => le_antisymm h1 (Nat.cast_le.1 ((matrix_linear_eq_lem_7934 K hx).trans_le (le_trans ?_ (matrix_linear_eq_lem_7934 L hx).ge)))⟩
    have e := tensor_liouville_eq_lem_878 K L (artin_galois_ne_zero_lem_834 x)
    rw [artin_galois_iff_lem_94.2 h, zero_add, Subfield.closure_eq, sup_eq_right.2 hL] at e
    exact ((polynomial_rings_eq_lem_24 K).eRk_mono subset_union_right).trans_eq e

end OptimalSubvarieties.MatrixLinearNs2724
