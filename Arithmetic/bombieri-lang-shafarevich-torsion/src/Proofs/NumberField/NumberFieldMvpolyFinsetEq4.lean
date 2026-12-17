import Proofs.NumberField.NumberFieldPlaceMvpoly8

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 auxDef_12142 aux_sym_6521 aux_sym_1981 aux_sym_6686 auxDef_6706 aux_sym_10288 aux_sym_1369 auxDef_12700 auxDef_709 aux_decl_585 auxDef_6641 aux_sym_671 aux_sym_6111)

namespace AuxNs5294

section Hom
variable {ι : Type} {s : ℕ}

theorem finsupp_aeval_lem_4 {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] (x : ι → A) (T : A)
    (w : ι → ℕ) (a : ι →₀ ℕ) (c : R) :
    aeval (fun i => x i * T ^ w i) (monomial a c) = aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : ∑ i ∈ a.support, w i * a i = ∑ i ∈ a.support, a i * w i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hs]
  ring

theorem coeff_finsupp_eq_of_mvpoly_lem_6 {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) :
    aux_decl_569 (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X (aux_sym_6521 : auxDef_1121 ι Unit s) ^ (E - Finsupp.weight w a) := by
  unfold aux_decl_569
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

theorem aeval_eq_of_mvpoly_finsupp_lem {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι R) (x : auxDef_1121 ι Unit s → A) (y : ι → A) (hx : ∀ i, x (Sum.inl i) = y i * x aux_sym_6521 ^ w i)
    (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (aux_decl_569 (s := s) w E U) = x aux_sym_6521 ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x aux_sym_6521 ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [coeff_finsupp_eq_of_mvpoly_lem_6, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, finsupp_aeval_lem_4, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]

end Hom

section Field
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} {s : ℕ}

omit [NumberField F] in
theorem aeval_eq_of_mvpoly_lem_3 (z : ι → 𝓞 F) (U : MvPolynomial ι (𝓞 F)) :
    aeval (fun i => (z i : F)) U = ((eval z U : 𝓞 F) : F) := by
  have h := aeval_algebraMap_apply F z U
  rw [← coe_aeval_eq_eval]
  exact h

def aux_sym_296 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) : auxDef_1121 ι Unit s → F :=
  fun l => (auxDef_10073 n k q J z u c l : F) / (q : F) ^ auxDef_12334 n k q J τ z u l

theorem aux_eq_lem_721 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) :
    aux_sym_296 (s := s) n k q J τ z u c aux_sym_6521 = 1 / (q : F) ^ aux_sym_6111 n k q J := by
  simp [aux_sym_296, auxDef_10073, auxDef_12334, aux_sym_6521]

theorem aux_lem_12323 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) (l : ι) :
    aux_sym_296 (s := s) n k q J τ z u c (Sum.inl l) =
      (z l : F) * aux_sym_296 (s := s) n k q J τ z u c aux_sym_6521 ^ aux_sym_10288 n k τ l := by
  rw [aux_eq_lem_721, div_pow, one_pow, mul_one_div, ← pow_mul]
  rfl

theorem aeval_eq_zero_of_mvpoly_eval_lem {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    {ρ : κ → MvPolynomial ι (𝓞 F)} (hρ : ∀ i, eval z (ρ i) = 0) (i : κ) :
    aeval (aux_sym_296 (s := s) n k q J τ z u c) (aux_decl_569 (s := s) (aux_sym_10288 n k τ) (auxDef_7055 n k τ ρ i) (ρ i)) = 0 := by
  have hE : ∀ a ∈ (ρ i).support, Finsupp.weight (aux_sym_10288 n k τ) a ≤ auxDef_7055 n k τ ρ i := fun a ha =>
    Finset.le_sup (f := fun a => Finsupp.weight (aux_sym_10288 n k τ) a) ha
  rw [aeval_eq_of_mvpoly_finsupp_lem (aux_sym_10288 n k τ) (auxDef_7055 n k τ ρ i) (ρ i) _ (fun l => (z l : F)) (aux_lem_12323 n k q J τ z u c) hE,
    aeval_eq_of_mvpoly_lem_3, hρ i]
  simp

theorem mvpoly_aeval_eq_zero_lem_10 {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (aux_sym_296 (s := s) n k q J τ z u c)
      (X (Sum.inl (u j)) - X (aux_sym_1981 j () 0) * X (aux_sym_1981 j () 1) : MvPolynomial (auxDef_1121 ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_mul, aeval_X, aeval_X, aeval_X]
  simp [aux_sym_296, auxDef_10073, auxDef_12334, aux_sym_1981]
  field_simp
  ring

theorem mvpoly_aeval_eq_zero_lem_13 {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (aux_sym_296 (s := s) n k q J τ z u c)
      (X (aux_sym_1981 j () 2) * X aux_sym_6521 + X (aux_sym_1981 j () 3) * X (aux_sym_1981 j () 0) - 1 : MvPolynomial (auxDef_1121 ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one, aux_eq_lem_721]
  simp [aux_sym_296, auxDef_10073, auxDef_12334, aux_sym_1981]
  field_simp
  ring

end Field

end AuxNs5294

open AuxNs5294 in
theorem aux_lem_17385 : numberFieldMvpolyPrimeDef := by
  intro F _ _ ι κ n s k J z ρ u τ q c hq hρ
  have aux_sym_2439 : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  refine ⟨fun i => ?_, fun j hj => ?_⟩
  · change aeval (aux_sym_296 n k q J τ z u c) (auxDef_2074 n k τ (auxDef_7055 n k τ ρ) ρ u i) = 0
    rcases i with i | ⟨⟨j, f⟩, a⟩
    · exact aeval_eq_zero_of_mvpoly_eval_lem hρ i
    · cases f
      fin_cases a
      · exact mvpoly_aeval_eq_zero_lem_10 aux_sym_2439 j
      · exact mvpoly_aeval_eq_zero_lem_13 aux_sym_2439 j
  · simp only [auxDef_11943, aux_sym_671, hj, ↓reduceDIte]
    rfl

end aux_sym_5167.aux_sym_10058.AuxNs5223
