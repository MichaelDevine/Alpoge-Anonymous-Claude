import Proofs.Valuation.ValuationDerivationAlgHom8

noncomputable section

namespace aux_sym_5167.AuxNs899

open aux_sym_5167.AuxNs3564
open Classical

namespace AuxNs946

open Polynomial IntermediateField Module

def auxDef_1793 : ℝ ×ₗ ℤ →+ ℝ ×ₗ ℤ where
  toFun a := toLex ((ofLex a).1, 0)
  map_zero' := rfl
  map_add' a b := by
    show toLex ((ofLex a).1 + (ofLex b).1, (0 : ℤ)) = toLex ((ofLex a).1, (0 : ℤ)) + toLex ((ofLex b).1, (0 : ℤ))
    rfl

def aux_decl_53 : Γ →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative auxDef_1793)

theorem aux_eq_lem_1174 (m : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_decl_53 (m : Γ) = ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd m)).1, (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl

theorem aux_mono_lem_60 : Monotone aux_decl_53 := by
  intro a b h
  induction a using WithZero.recZeroCoe with
  | zero => simp
  | coe m =>
    induction b using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe n =>
      rw [aux_eq_lem_1174, aux_eq_lem_1174, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
        Prod.Lex.toLex_le_toLex]
      rw [WithZero.coe_le_coe] at h
      have h' : Multiplicative.toAdd m ≤ Multiplicative.toAdd n := h
      rcases Prod.Lex.le_iff.1 h' with h1 | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, le_rfl⟩

theorem aux_eq_lem_6852 (γ : Γ) : aux_sym_6360 (aux_decl_53 γ) = aux_sym_6360 γ := by
  induction γ using WithZero.recZeroCoe with
  | zero => simp
  | coe m => simp [aux_sym_6360, aux_eq_lem_1174]

theorem aux_eq_zero_lem_346 (γ : Γ) : aux_sym_9748 (aux_decl_53 γ) = 0 := by
  induction γ using WithZero.recZeroCoe with
  | zero => simp [aux_sym_9748]
  | coe m => simp [aux_sym_9748, aux_eq_lem_1174]

theorem aux_iff_lem_337 (γ : Γ) : aux_decl_53 γ = 0 ↔ γ = 0 := by
  induction γ using WithZero.recZeroCoe with
  | zero => simp
  | coe m => simp [aux_eq_lem_1174]

theorem aux_eq_lem_15323 {γ γ' : Γ} (h0 : γ = 0 ↔ γ' = 0) (h : aux_sym_6360 γ = aux_sym_6360 γ') : aux_decl_53 γ = aux_decl_53 γ' := by
  induction γ using WithZero.recZeroCoe with
  | zero => rw [show γ' = 0 from h0.1 rfl]
  | coe m =>
    induction γ' using WithZero.recZeroCoe with
    | zero => exact absurd (h0.2 rfl) (by simp)
    | coe n =>
      simp only [aux_sym_6360, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at h
      rw [aux_eq_lem_1174, aux_eq_lem_1174, h]

def aux_sym_2442 {F : Type} [Field F] (w : Valuation F Γ) : Valuation F Γ := w.map aux_decl_53 aux_mono_lem_60

theorem eq_of_valuation_lem_324 {F : Type} [Field F] (w : Valuation F Γ) (g : F) : aux_sym_2442 w g = aux_decl_53 (w g) := rfl

theorem eq_of_valuation_lem_455 {F : Type} [Field F] (w : Valuation F Γ) (g : F) : aux_sym_6360 (aux_sym_2442 w g) = aux_sym_6360 (w g) :=
  aux_eq_lem_6852 _

theorem eq_zero_of_valuation_lem_2 {F : Type} [Field F] (w : Valuation F Γ) (g : F) : aux_sym_9748 (aux_sym_2442 w g) = 0 :=
  aux_eq_zero_lem_346 _

theorem eq_of_valuation_lem_201 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (h0 : a = 0 ↔ b = 0)
    (h : aux_sym_6360 (w a) = aux_sym_6360 (w b)) : aux_sym_2442 w a = aux_sym_2442 w b := by
  rw [eq_of_valuation_lem_324, eq_of_valuation_lem_324]
  exact aux_eq_lem_15323 (by simpa using h0) h

theorem eq_of_valuation_lem_270 {F : Type} [Field F] (w w' : Valuation F Γ) (h : ∀ g, aux_sym_6360 (w g) = aux_sym_6360 (w' g)) :
    aux_sym_2442 w = aux_sym_2442 w' := by
  ext g
  rw [eq_of_valuation_lem_324, eq_of_valuation_lem_324]
  exact aux_eq_lem_15323 (by simp) (h g)

theorem lt_of_valuation_lem_5 {F : Type} [Field F] (w : Valuation F Γ) {g : F} (h : aux_sym_6360 (w g) < 0) :
    aux_sym_2442 w g < 1 := by
  rw [eq_of_valuation_lem_324]
  have hg : w g ≠ 0 := by
    intro h0; rw [h0] at h; simp [aux_sym_6360] at h
  induction hγ : w g using WithZero.recZeroCoe with
  | zero => exact absurd hγ hg
  | coe m =>
    rw [hγ] at h
    simp only [aux_sym_6360, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at h
    rw [aux_eq_lem_1174, show (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
      Prod.Lex.toLex_lt_toLex]
    exact Or.inl h

theorem of_valuation_lem_47 {p : ℕ} {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : aux_sym_49 p w δ) : aux_sym_49 p (aux_sym_2442 w) δ := by
  have hm := aux_mono_lem_60
  refine ⟨fun g h' => ?_, fun g h' => ?_, ?_⟩
  · simp only [eq_of_valuation_lem_324]
    rw [← hm.map_max, ← map_mul]
    exact hm (h.add g h')
  · simp only [eq_of_valuation_lem_324]
    rw [← map_mul, ← map_mul]
    exact hm (h.mul g h')
  · simp only [eq_of_valuation_lem_324]
    rw [← map_mul]
    exact hm h.prime

def primeNormDef_7 {p : ℕ} [Fact p.Prime] (α : PadicAlgCl p) : Type :=
  {P : PadicAlgCl p × PadicAlgCl p // P.2 ^ 2 + α * P.1 * P.2 + P.2 = P.1 ^ 3 ∧ ‖P.1‖ ≤ 1 ∧ ‖P.2‖ ≤ 1}

theorem norm_lt_of_prime_lem_9 {p : ℕ} [Fact p.Prime] {a b c : PadicAlgCl p} (h : ‖a - b‖ < 1)
    (h' : ‖b - c‖ < 1) : ‖a - c‖ < 1 := by
  have := IsUltrametricDist.norm_add_le_max (a - b) (b - c)
  rw [sub_add_sub_cancel] at this
  exact lt_of_le_of_lt this (max_lt h h')

def aux_decl_17 {p : ℕ} [Fact p.Prime] (α : PadicAlgCl p) : Setoid (primeNormDef_7 α) where
  r P Q := ‖P.1.1 - Q.1.1‖ < 1 ∧ ‖P.1.2 - Q.1.2‖ < 1
  iseqv := ⟨fun P => by simp, fun h => ⟨by rw [norm_sub_rev]; exact h.1, by rw [norm_sub_rev]; exact h.2⟩,
    fun h h' => ⟨norm_lt_of_prime_lem_9 h.1 h'.1, norm_lt_of_prime_lem_9 h.2 h'.2⟩⟩

abbrev aux_sym_3628 {p : ℕ} [Fact p.Prime] (α : PadicAlgCl p) : Type := Option (Quotient (aux_decl_17 α))

def rep {p : ℕ} [Fact p.Prime] {α : PadicAlgCl p} (q : Quotient (aux_decl_17 α)) : PadicAlgCl p × PadicAlgCl p :=
  q.out.1

def aux_sym_364 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F] {α : PadicAlgCl p}
    (x y : F) : aux_sym_3628 α → F
  | none => x / y
  | some q => if ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1 then x - algebraMap (PadicAlgCl p) F (rep q).1
      else y - algebraMap (PadicAlgCl p) F (rep q).2

def aux_sym_3138 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F] {α : PadicAlgCl p}
    (x y : F) : aux_sym_3628 α → F
  | none => y⁻¹
  | some q => if ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1 then y - algebraMap (PadicAlgCl p) F (rep q).2
      else x - algebraMap (PadicAlgCl p) F (rep q).1

def aux_sym_2595 {p : ℕ} [Fact p.Prime] {α : PadicAlgCl p} : aux_sym_3628 α → MvPolynomial (Fin 3) (PadicAlgCl p)
  | none => MvPolynomial.X 0 ^ 3 - MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 2 ^ 2
  | some q =>
    if ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1 then
      MvPolynomial.C (-(2 * (rep q).2 + α * (rep q).1 + 1)⁻¹) *
        (MvPolynomial.C (α * (rep q).2 - 3 * (rep q).1 ^ 2) * MvPolynomial.X 0 + MvPolynomial.X 2 ^ 2 +
          MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
          MvPolynomial.C (3 * (rep q).1) * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 ^ 3)
    else
      MvPolynomial.C (-(α * (rep q).2 - 3 * (rep q).1 ^ 2)⁻¹) *
        (MvPolynomial.C (2 * (rep q).2 + α * (rep q).1 + 1) * MvPolynomial.X 0 + MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
          MvPolynomial.C (3 * (rep q).1) * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3)

theorem of_poly_lem_49 {K : Type} [Field K] (α : K) (P Q : K[X]) (hQ : Q ≠ 0)
    (h : P ^ 2 + (C α * X + 1) * P * Q = X ^ 3 * Q ^ 2) : False := by
  have hR : (X ^ 3 * Q ^ 2 : K[X]).natDegree = 2 * Q.natDegree + 3 := by
    rw [natDegree_X_pow_mul _ (pow_ne_zero _ hQ), natDegree_pow]
  have hL : (C α * X + 1 : K[X]).natDegree ≤ 1 := by compute_degree
  have hM : ((C α * X + 1) * P * Q).natDegree ≤ 1 + P.natDegree + Q.natDegree :=
    natDegree_mul_le.trans (by
      have := natDegree_mul_le (p := C α * X + 1) (q := P)
      omega)
  by_cases hPQ : Q.natDegree + 2 ≤ P.natDegree
  · have hP2 : (P ^ 2).natDegree = 2 * P.natDegree := natDegree_pow _ _
    have h1 := natDegree_add_eq_left_of_natDegree_lt (p := P ^ 2) (q := (C α * X + 1) * P * Q)
      (by omega)
    rw [h, hR, hP2] at h1
    omega
  · have h1 : (P ^ 2 + (C α * X + 1) * P * Q).natDegree ≤ 2 * Q.natDegree + 2 :=
      natDegree_add_le_of_degree_le (natDegree_pow_le.trans (by omega)) (hM.trans (by omega))
    rw [h, hR] at h1
    omega

theorem of_poly_lem_14 {K : Type} [Field K] (α : K) (P Q : K[X]) (hQ : Q ≠ 0)
    (h : P ^ 3 - C α * X * P * Q ^ 2 = (X ^ 2 + X) * Q ^ 3) : False := by
  have h2 : (X ^ 2 + X : K[X]).natDegree = 2 := by compute_degree!
  have hR : ((X ^ 2 + X) * Q ^ 3 : K[X]).natDegree = 3 * Q.natDegree + 2 := by
    rw [natDegree_mul (by intro h0; rw [h0] at h2; simp at h2) (pow_ne_zero _ hQ), h2,
      natDegree_pow]
    omega
  have hL : (C α * X : K[X]).natDegree ≤ 1 := by compute_degree
  have hM : (C α * X * P * Q ^ 2).natDegree ≤ 1 + P.natDegree + 2 * Q.natDegree :=
    natDegree_mul_le.trans (by
      have := natDegree_mul_le (p := C α * X) (q := P)
      have := natDegree_pow_le (p := Q) (n := 2)
      omega)
  by_cases hPQ : Q.natDegree + 1 ≤ P.natDegree
  · have h_step_9506 : (P ^ 3).natDegree = 3 * P.natDegree := natDegree_pow _ _
    have h1 := natDegree_sub_eq_left_of_natDegree_lt (p := P ^ 3) (q := C α * X * P * Q ^ 2)
      (by omega)
    rw [h, hR, h_step_9506] at h1
    omega
  · have h1 : (P ^ 3 - C α * X * P * Q ^ 2).natDegree ≤ 3 * Q.natDegree + 1 :=
      (natDegree_sub_le _ _).trans
        (max_le (natDegree_pow_le.trans (by omega)) (hM.trans (by omega)))
    rw [h, hR] at h1
    omega

theorem poly_aeval_ne_zero_lem_10 {K F : Type} [Field K] [Field F] [Algebra K F] (u ρ : F)
    (hρ : ρ ∈ K⟮u⟯) : ∃ P Q : K[X], Q ≠ 0 ∧ aeval u Q ≠ 0 ∧ ρ = aeval u P / aeval u Q := by
  obtain ⟨P, Q, h⟩ := (IntermediateField.mem_adjoin_simple_iff K ρ).1 hρ
  by_cases hQ : aeval u Q = 0
  · exact ⟨0, 1, one_ne_zero, by simp, by rw [h, hQ]; simp⟩
  · exact ⟨P, Q, by rintro rfl; simp at hQ, hQ, h⟩

theorem alg_hom_eq_lem_61 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {y : F} (hy : IsAlgebraic K y) : ∃ c : K, algebraMap K F c = y :=
  minpoly.mem_range_of_degree_eq_one K y
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hy.isIntegral))

theorem intermediate_field_finrank_eq_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F] (u v : F)
    (h : K⟮u, v⟯ = ⊤) : finrank K⟮u⟯ F = finrank K⟮u⟯ (IntermediateField.adjoin K⟮u⟯ {v}) := by
  have h' : IntermediateField.adjoin K⟮u⟯ {v} = ⊤ := by
    apply IntermediateField.restrictScalars_injective K
    rw [IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top, h]
  rw [h', IntermediateField.finrank_top']

theorem intermediate_field_finrank_eq_of_alg_hom_lem_3 {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (u v : F)
    (hu : Transcendental K u) (he : v ^ 2 + algebraMap K F α * u * v + v = u ^ 3) :
    finrank K⟮u⟯ (IntermediateField.adjoin K⟮u⟯ {v}) = 2 := by
  have hgu : algebraMap K⟮u⟯ F (IntermediateField.AdjoinSimple.gen K u) = u :=
    IntermediateField.AdjoinSimple.algebraMap_gen K u
  have aux_sym_9897 : ∀ t : K, algebraMap K⟮u⟯ F (algebraMap K K⟮u⟯ t) = algebraMap K F t :=
    fun t => (IsScalarTower.algebraMap_apply K K⟮u⟯ F t).symm
  set g := IntermediateField.AdjoinSimple.gen K u with hg
  set q : K⟮u⟯[X] := X ^ 2 + C (algebraMap K K⟮u⟯ α * g + 1) * X - C (g ^ 3) with hq
  have aux_sym_5102 : aeval v q = 0 := by
    simp only [hq, map_sub, map_add, map_pow, aeval_X, aeval_C, map_mul, map_one, aux_sym_9897, hgu]
    linear_combination he
  have h_step_16576 : q.Monic := by rw [hq]; monicity!
  have aux_sym_8921 : q.natDegree = 2 := by rw [hq]; compute_degree!
  have hnr : ∀ r : K⟮u⟯, ¬ q.IsRoot r := by
    intro r hr
    have h0 : q.eval r = 0 := hr
    have h1 := congrArg (algebraMap K⟮u⟯ F) h0
    simp only [hq, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one, map_sub,
      map_add, map_mul, map_pow, map_one, map_zero, aux_sym_9897, hgu] at h1
    obtain ⟨P, Q, hQ, h_step_37183, hPQ⟩ := poly_aeval_ne_zero_lem_10 (K := K) u (algebraMap K⟮u⟯ F r) r.2
    have e : aeval u (P ^ 2 + (C α * X + 1) * P * Q - X ^ 3 * Q ^ 2) = aeval u Q ^ 2 *
        ((algebraMap K⟮u⟯ F r) ^ 2 + (algebraMap K F α * u + 1) * algebraMap K⟮u⟯ F r - u ^ 3) := by
      rw [hPQ]
      simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one]
      field_simp
    have e0 : aeval u (P ^ 2 + (C α * X + 1) * P * Q - X ^ 3 * Q ^ 2) = 0 := by
      rw [e]
      have : (algebraMap K⟮u⟯ F r) ^ 2 + (algebraMap K F α * u + 1) * algebraMap K⟮u⟯ F r -
          u ^ 3 = 0 := by linear_combination h1
      rw [this, mul_zero]
    exact of_poly_lem_49 α P Q hQ (sub_eq_zero.1 ((transcendental_iff.1 hu) _ e0))
  have hint : IsIntegral K⟮u⟯ v := ⟨q, h_step_16576, by rw [← aeval_def]; exact aux_sym_5102⟩
  have hirr : Irreducible q :=
    irreducible_of_degree_le_three_of_not_isRoot (by rw [aux_sym_8921]; decide) hnr
  rw [IntermediateField.adjoin.finrank hint, ← minpoly.eq_of_irreducible_of_monic hirr aux_sym_5102 h_step_16576,
    aux_sym_8921]

theorem intermediate_field_finrank_eq_of_alg_hom_lem {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (u v : F)
    (hu : Transcendental K u) (he : u ^ 2 + algebraMap K F α * v * u + u = v ^ 3) :
    finrank K⟮u⟯ (IntermediateField.adjoin K⟮u⟯ {v}) = 3 := by
  have hgu : algebraMap K⟮u⟯ F (IntermediateField.AdjoinSimple.gen K u) = u :=
    IntermediateField.AdjoinSimple.algebraMap_gen K u
  have aux_sym_9897 : ∀ t : K, algebraMap K⟮u⟯ F (algebraMap K K⟮u⟯ t) = algebraMap K F t :=
    fun t => (IsScalarTower.algebraMap_apply K K⟮u⟯ F t).symm
  set g := IntermediateField.AdjoinSimple.gen K u with hg
  set q : K⟮u⟯[X] := X ^ 3 - C (algebraMap K K⟮u⟯ α * g) * X - C (g ^ 2 + g) with hq
  have aux_sym_5102 : aeval v q = 0 := by
    simp only [hq, map_sub, map_add, map_pow, aeval_X, aeval_C, map_mul, map_one, aux_sym_9897, hgu]
    linear_combination -he
  have h_step_16576 : q.Monic := by rw [hq]; monicity!
  have aux_sym_8921 : q.natDegree = 3 := by rw [hq]; compute_degree!
  have hnr : ∀ r : K⟮u⟯, ¬ q.IsRoot r := by
    intro r hr
    have h0 : q.eval r = 0 := hr
    have h1 := congrArg (algebraMap K⟮u⟯ F) h0
    simp only [hq, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one, map_sub,
      map_add, map_mul, map_pow, map_one, map_zero, aux_sym_9897, hgu] at h1
    obtain ⟨P, Q, hQ, h_step_37183, hPQ⟩ := poly_aeval_ne_zero_lem_10 (K := K) u (algebraMap K⟮u⟯ F r) r.2
    have e : aeval u (P ^ 3 - C α * X * P * Q ^ 2 - (X ^ 2 + X) * Q ^ 3) = aeval u Q ^ 3 *
        ((algebraMap K⟮u⟯ F r) ^ 3 - algebraMap K F α * u * algebraMap K⟮u⟯ F r - (u ^ 2 + u)) := by
      rw [hPQ]
      simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one]
      field_simp
    have e0 : aeval u (P ^ 3 - C α * X * P * Q ^ 2 - (X ^ 2 + X) * Q ^ 3) = 0 := by
      rw [e]
      have : (algebraMap K⟮u⟯ F r) ^ 3 - algebraMap K F α * u * algebraMap K⟮u⟯ F r -
          (u ^ 2 + u) = 0 := by linear_combination h1
      rw [this, mul_zero]
    exact of_poly_lem_14 α P Q hQ (sub_eq_zero.1 ((transcendental_iff.1 hu) _ e0))
  have hint : IsIntegral K⟮u⟯ v := ⟨q, h_step_16576, by rw [← aeval_def]; exact aux_sym_5102⟩
  have hirr : Irreducible q :=
    irreducible_of_degree_le_three_of_not_isRoot (by rw [aux_sym_8921]; decide) hnr
  rw [IntermediateField.adjoin.finrank hint, ← minpoly.eq_of_irreducible_of_monic hirr aux_sym_5102 h_step_16576,
    aux_sym_8921]

theorem finrank_ne_zero_of_derivation_prime_lem (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (x y : F) (hD : aux_decl_799 D α x y) :
    y ≠ 0 ∧ Transcendental (PadicAlgCl p) y ∧ Transcendental (PadicAlgCl p) (x / y) ∧
      finrank (PadicAlgCl p)⟮x⟯ F = 2 ∧ finrank (PadicAlgCl p)⟮y⟯ F = 3 ∧
      finrank (PadicAlgCl p)⟮x / y⟯ F = 2 := by
  have he := hD.eq
  have hy0 : y ≠ 0 := by
    intro h0
    apply hD.free
    have hx : x ^ 3 = 0 := by rw [← he, h0]; ring
    rw [pow_eq_zero_iff (by norm_num)] at hx
    rw [hx]
    exact isAlgebraic_zero
  have hyT : Transcendental (PadicAlgCl p) y := by
    intro hy
    obtain ⟨c, hc⟩ := alg_hom_eq_lem_61 hy
    apply hD.free
    refine ⟨X ^ 3 - C (α * c) * X - C (c ^ 2 + c), ?_, ?_⟩
    · have hm : (X ^ 3 - C (α * c) * X - C (c ^ 2 + c) : (PadicAlgCl p)[X]).Monic := by
        monicity!
      exact hm.ne_zero
    · simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C, map_add, hc]
      linear_combination -he
  have h_step_36618 : Transcendental (PadicAlgCl p) (x / y) := by
    intro hz
    obtain ⟨c, hc⟩ := alg_hom_eq_lem_61 hz
    have hx : x = algebraMap (PadicAlgCl p) F c * y := by rw [hc]; field_simp
    apply hyT
    refine ⟨C (c ^ 3) * X ^ 2 - C (1 + α * c) * X - 1, ?_, ?_⟩
    · intro h0
      have := congrArg (fun P => coeff P 0) h0
      simp at this
    · apply mul_left_cancel₀ hy0
      simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C, map_add, map_one]
      rw [hx] at he
      linear_combination -he
  have hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2 := by
    rw [intermediate_field_finrank_eq_lem_2 x y hD.gen]
    exact intermediate_field_finrank_eq_of_alg_hom_lem_3 α x y hD.free he
  have h_step_40754 : finrank (PadicAlgCl p)⟮y⟯ F = 3 := by
    rw [intermediate_field_finrank_eq_lem_2 y x (by rw [Set.pair_comm]; exact hD.gen)]
    exact intermediate_field_finrank_eq_of_alg_hom_lem α y x hyT he
  have hd : finrank (PadicAlgCl p)⟮x / y⟯ F = 2 := by
    have h1 : x / y ∈ (PadicAlgCl p)⟮x / y, y⁻¹⟯ :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have h2 : y⁻¹ ∈ (PadicAlgCl p)⟮x / y, y⁻¹⟯ :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have hgen : (PadicAlgCl p)⟮x / y, y⁻¹⟯ = ⊤ := by
      rw [eq_top_iff, ← hD.gen, IntermediateField.adjoin_le_iff, Set.insert_subset_iff,
        Set.singleton_subset_iff]
      refine ⟨?_, ?_⟩
      · have h3 := div_mem h1 h2
        have h4 : x / y / y⁻¹ = x := by field_simp
        rw [h4] at h3
        exact h3
      · have h3 := inv_mem h2
        rw [inv_inv] at h3
        exact h3
    rw [intermediate_field_finrank_eq_lem_2 (x / y) y⁻¹ hgen]
    refine intermediate_field_finrank_eq_of_alg_hom_lem_3 α (x / y) y⁻¹ h_step_36618 ?_
    have h5 : y⁻¹ ^ 2 + algebraMap (PadicAlgCl p) F α * (x / y) * y⁻¹ + y⁻¹ - (x / y) ^ 3 =
        (y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / y ^ 3 := by
      field_simp
      ring
    rw [he, sub_self, zero_div, sub_eq_zero] at h5
    exact h5
  exact ⟨hy0, hyT, h_step_36618, hx2, h_step_40754, hd⟩

theorem norm_lt_lem_28 {K : Type*} [NormedField K] [IsUltrametricDist K] {x y c d : K}
    (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖c * x + d * y‖ < 1 := by
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul]
    calc ‖c‖ * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ < 1 := by rwa [one_mul]
  · rw [norm_mul]
    calc ‖d‖ * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg _)
      _ < 1 := by rwa [one_mul]

theorem norm_le_of_valuation_prime_lem_2 {p : ℕ} [Fact p.Prime] (c : Valued.integer (PadicAlgCl p)) :
    ‖(c : PadicAlgCl p)‖ ≤ 1 :=
  Valued.integer.mem_iff.1 c.2

theorem norm_lt_lem_23 {K : Type*} [NormedField K] {x : K} (h : ‖x ^ 3‖ < 1) : ‖x‖ < 1 := by
  rw [norm_pow] at h
  by_contra hx
  push Not at hx
  exact absurd h (not_lt.2 (one_le_pow₀ hx))

theorem norm_eq_of_prime_lem_26 (p : ℕ) [Fact p.Prime] (α a b : PadicAlgCl p) (h1 : ‖α‖ ≤ 1)
    (h2 : ‖α ^ 3 - 27‖ = 1) (he : b ^ 2 + α * a * b + b = a ^ 3) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖2 * b + α * a + 1‖ = 1 ∨ ‖α * b - 3 * a ^ 2‖ = 1 := by
  let A : Valued.integer (PadicAlgCl p) := ⟨α, Valued.integer.mem_iff.2 h1⟩
  let A' : Valued.integer (PadicAlgCl p) := ⟨a, Valued.integer.mem_iff.2 ha⟩
  let B : Valued.integer (PadicAlgCl p) := ⟨b, Valued.integer.mem_iff.2 hb⟩
  have hA : (A : PadicAlgCl p) = α := rfl
  have hA' : (A' : PadicAlgCl p) = a := rfl
  have hB : (B : PadicAlgCl p) = b := rfl
  have key : ∀ (c d : Valued.integer (PadicAlgCl p)) (x y : PadicAlgCl p), ‖x‖ < 1 → ‖y‖ < 1 →
      ‖(c : PadicAlgCl p) * x + (d : PadicAlgCl p) * y‖ < 1 := fun c d x y hx hy =>
    norm_lt_lem_28 (norm_le_of_valuation_prime_lem_2 c) (norm_le_of_valuation_prime_lem_2 d) hx hy
  by_contra hcon
  push Not at hcon
  obtain ⟨hu1, hv1⟩ := hcon
  have hu : ‖2 * b + α * a + 1‖ < 1 := by
    refine lt_of_le_of_ne ?_ hu1
    have := norm_le_of_valuation_prime_lem_2 (((2 : ℕ) : Valued.integer (PadicAlgCl p)) * B + A * A' + 1)
    simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
      Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
    convert this using 2 <;> push_cast <;> ring
  have aux_sym_6589 : ‖α * b - 3 * a ^ 2‖ < 1 := by
    refine lt_of_le_of_ne ?_ hv1
    have := norm_le_of_valuation_prime_lem_2 (A * B + -(((3 : ℕ) : Valued.integer (PadicAlgCl p)) * A' ^ 2))
    simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
      Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
    convert this using 2 <;> push_cast <;> ring
  have h0 : ‖b * (1 - b)‖ < 1 := by
    have := key (-A') (-(((2 : ℕ) : Valued.integer (PadicAlgCl p)) * B)) _ _ aux_sym_6589 hu
    simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
      Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
    convert this using 2
    linear_combination 3 * he
  have h1b : ‖1 - b‖ ≤ 1 := by
    have := norm_le_of_valuation_prime_lem_2 (1 + -B)
    simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
      Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
    rwa [← sub_eq_add_neg] at this
  have hsplit : ‖b‖ < 1 ∨ ‖1 - b‖ < 1 := by
    by_contra hs
    push Not at hs
    rw [norm_mul] at h0
    exact absurd h0 (not_lt.2 (one_le_mul_of_one_le_of_one_le hs.1 hs.2))
  rcases hsplit with hb1 | he1
  · have aux_sym_8664 : ‖a ^ 3‖ < 1 := by
      have := key (B + A * A' + 1) 0 _ _ hb1 hb1
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
        Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
      convert this using 2
      linear_combination (-1 : PadicAlgCl p) * he
    have aux_sym_4153 := norm_lt_lem_23 aux_sym_8664
    have hs : ‖2 * b + α * a + 1 - 2 * b‖ < 1 := by
      have := key 1 (-((2 : ℕ) : Valued.integer (PadicAlgCl p))) _ _ hu hb1
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
        Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
      convert this using 2
      ring
    have aux_sym_3753 : ‖(1 : PadicAlgCl p)‖ < 1 := by
      have := key 1 (-A) _ _ hs aux_sym_4153
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
        Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
      convert this using 2
      ring
    rw [norm_one] at aux_sym_3753
    exact lt_irrefl _ aux_sym_3753
  · have s1 : ‖α * a + 3‖ < 1 := by
      have := key 1 ((2 : ℕ) : Valued.integer (PadicAlgCl p)) _ _ hu he1
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
        Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
      convert this using 2
      ring
    have s2 : ‖α - 3 * a ^ 2‖ < 1 := by
      have := key 1 A _ _ aux_sym_6589 he1
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
        Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
      convert this using 2
      ring
    have aux_sym_7098 : ‖a ^ 3 + 1‖ < 1 := by
      have := key 1 (1 + -B + -((3 : ℕ) : Valued.integer (PadicAlgCl p)) + -(A * A')) _ _ s1 he1
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
        Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
      convert this using 2
      linear_combination (-1 : PadicAlgCl p) * he
    have aux_sym_9858 : ‖α ^ 3 - 27‖ < 1 := by
      have := key (A ^ 2 + ((3 : ℕ) : Valued.integer (PadicAlgCl p)) * A' ^ 2 * A +
          ((9 : ℕ) : Valued.integer (PadicAlgCl p)) * A' ^ 4)
        (((27 : ℕ) : Valued.integer (PadicAlgCl p)) * (A' ^ 3 + -1)) _ _ s2 aux_sym_7098
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
        Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
      convert this using 2
      ring
    rw [h2] at aux_sym_9858
    exact lt_irrefl _ aux_sym_9858

theorem norm_le_of_prime_lem_32 {p : ℕ} [Fact p.Prime] (a b : PadicAlgCl p) (ha : ‖a‖ ≤ 1)
    (hb : ‖b‖ ≤ 1) : ‖a - b‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (by rwa [norm_neg]))

theorem mvpoly_finsupp_of_prime_lem {p : ℕ} [Fact p.Prime] (α : PadicAlgCl p) :
    (aux_sym_2595 (none : aux_sym_3628 α) : MvPolynomial (Fin 3) (PadicAlgCl p)) =
      MvPolynomial.monomial (Finsupp.single 0 3) 1 -
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 2 1) α -
        MvPolynomial.monomial (Finsupp.single 2 2) 1 := by
  show MvPolynomial.X 0 ^ 3 - MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
    MvPolynomial.X 2 ^ 2 = _
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]
  simp only [MvPolynomial.X, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial,
    mul_one]

theorem mvpoly_coeff_eq_of_prime_lem {p : ℕ} [Fact p.Prime] (α : PadicAlgCl p) (m : Fin 3 →₀ ℕ) :
    (aux_sym_2595 (none : aux_sym_3628 α) : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m =
      (if Finsupp.single 0 3 = m then 1 else 0) -
        (if Finsupp.single 0 1 + Finsupp.single 2 1 = m then α else 0) -
        (if Finsupp.single 2 2 = m then 1 else 0) := by
  rw [mvpoly_finsupp_of_prime_lem, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub,
    MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]

theorem of_derivation_finrank_lem {p : ℕ} [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (x y : F)
    (hD : aux_decl_799 D α x y) (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2) : y ∉ (PadicAlgCl p)⟮x⟯ := by
  intro hm
  have htop : (PadicAlgCl p)⟮x⟯ = ⊤ := by
    rw [eq_top_iff, ← hD.gen, IntermediateField.adjoin_le_iff]
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    exact ⟨IntermediateField.mem_adjoin_simple_self _ _, hm⟩
  rw [htop, IntermediateField.finrank_top] at hx2
  norm_num at hx2

theorem of_derivation_finrank_lem_3 {p : ℕ} [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (x y : F)
    (hD : aux_decl_799 D α x y) (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2) (a b c : PadicAlgCl p)
    (ha : a ≠ 0) (h : algebraMap (PadicAlgCl p) F a * y + algebraMap (PadicAlgCl p) F b * x +
      algebraMap (PadicAlgCl p) F c = 0) : False := by
  apply of_derivation_finrank_lem F D α x y hD hx2
  have hx : x ∈ (PadicAlgCl p)⟮x⟯ := IntermediateField.mem_adjoin_simple_self _ x
  have h1 : algebraMap (PadicAlgCl p) F a * y ∈ (PadicAlgCl p)⟮x⟯ := by
    rw [show algebraMap (PadicAlgCl p) F a * y =
      -(algebraMap (PadicAlgCl p) F b * x + algebraMap (PadicAlgCl p) F c) by
        linear_combination h]
    exact neg_mem (add_mem (mul_mem (IntermediateField.algebraMap_mem _ b) hx)
      (IntermediateField.algebraMap_mem _ c))
  have h2 : algebraMap (PadicAlgCl p) F a ≠ 0 := (_root_.map_ne_zero _).2 ha
  have h3 := mul_mem (inv_mem (IntermediateField.algebraMap_mem ((PadicAlgCl p)⟮x⟯) a)) h1
  rwa [inv_mul_cancel_left₀ h2] at h3

theorem ne_zero_of_derivation_finrank_lem (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (x y : F) (hD : aux_decl_799 D α x y)
    (h1 : ‖α‖ ≤ 1) (hy : y ≠ 0) (hz : Transcendental (PadicAlgCl p) (x / y))
    (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2) (hd : finrank (PadicAlgCl p)⟮x / y⟯ F = 2) :
    AuxNs454 (aux_sym_364 x y (none : aux_sym_3628 α)) (0 : PadicAlgCl p) (aux_sym_3138 x y (none : aux_sym_3628 α)) (aux_sym_2595 (none : aux_sym_3628 α)) ∧
      D (aux_sym_364 x y (none : aux_sym_3628 α)) ≠ 0 := by
  have h_step_14152 : D x ≠ 0 := by
    intro h0
    have hf := hD.field
    rw [h0] at hf
    apply of_derivation_finrank_lem_3 F D α x y hD hx2 2 α 1 two_ne_zero
    simp only [map_ofNat, map_one]
    linear_combination -hf
  have aux_sym_2511 := congrArg D hD.eq
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_algebraMap,
    smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one] at aux_sym_2511
  have h_step_36128 : D y * D x = (3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y) * D x := by
    linear_combination aux_sym_2511 + D y * hD.field
  have h_step_12033 : D y = 3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y := mul_right_cancel₀ h_step_14152 h_step_36128
  refine ⟨?_, ?_⟩
  · show AuxNs454 (x / y) (0 : PadicAlgCl p) y⁻¹ (aux_sym_2595 (none : aux_sym_3628 α))
    have hb : ∀ (b : Prop) [Decidable b] (t : PadicAlgCl p), ‖t‖ ≤ 1 →
        ‖(if b then t else 0)‖ ≤ 1 := by
      intro b _ t ht
      split_ifs <;> simp [ht]
    exact
      { thin := by simp
        free := hz
        gen := by
          rw [eq_top_iff, ← hD.gen, IntermediateField.adjoin_le_iff]
          have hz' : x / y ∈ (PadicAlgCl p)⟮x / y, y⁻¹⟯ :=
            IntermediateField.subset_adjoin _ _ (by simp)
          have he : y⁻¹ ∈ (PadicAlgCl p)⟮x / y, y⁻¹⟯ :=
            IntermediateField.subset_adjoin _ _ (by simp)
          simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
          refine ⟨?_, ?_⟩
          · convert div_mem hz' he using 1
            field_simp
          · convert inv_mem he using 1
            exact (inv_inv y).symm
        int := by
          intro m
          rw [mvpoly_coeff_eq_of_prime_lem]
          exact norm_le_of_prime_lem_32 _ _
            (norm_le_of_prime_lem_32 _ _ (hb _ _ (by simp)) (hb _ _ h1)) (hb _ _ (by simp))
        zero := by
          rw [mvpoly_coeff_eq_of_prime_lem]
          simp
        one := by
          rw [mvpoly_coeff_eq_of_prime_lem]
          simp [Finsupp.single_eq_single_iff]
        root := by
          show y⁻¹ = MvPolynomial.aeval ![x / y, algebraMap (PadicAlgCl p) F 0 / (x / y), y⁻¹]
            (MvPolynomial.X 0 ^ 3 - MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
              MvPolynomial.X 2 ^ 2)
          simp only [map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons]
          field_simp
          linear_combination hD.eq
        least := by
          rw [hd]
          have e : (X - MvPolynomial.aeval ![C (x / y), C (algebraMap (PadicAlgCl p) F 0 / (x / y)),
              X] (aux_sym_2595 (none : aux_sym_3628 α)) : F[X]) = C 1 * X ^ 2 +
                C (1 + algebraMap (PadicAlgCl p) F α * (x / y)) * X + C (-(x / y) ^ 3) := by
            show X - MvPolynomial.aeval _ (MvPolynomial.X 0 ^ 3 -
              MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 2 ^ 2) = _
            simp only [map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
              Polynomial.algebraMap_apply]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
              Matrix.head_cons, map_add, map_mul, map_neg, map_one, map_pow]
            ring
          rw [e, natDegree_quadratic one_ne_zero] }
  · show D (x / y) ≠ 0
    intro h0
    have e : x = x / y * y := by field_simp
    have h3 : D x = x / y * D y := by
      conv_lhs => rw [e]
      rw [Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul]
    have h4 : y * D x = x * D y := by
      rw [h3]
      field_simp
    have h5 : y * (y + algebraMap (PadicAlgCl p) F α * x + 2) = 0 := by
      linear_combination -h4 + y * hD.field - x * h_step_12033 + 3 * hD.eq
    rcases mul_eq_zero.1 h5 with aux_sym_10106 | aux_sym_10106
    · exact hy aux_sym_10106
    · apply of_derivation_finrank_lem_3 F D α x y hD hx2 1 α 2 one_ne_zero
      simp only [map_ofNat, map_one, one_mul]
      exact aux_sym_10106

theorem alg_hom_lem_188 {K F : Type} [Field K] [Field F] [Algebra K F] {x : F}
    (hx : Transcendental K x) (a : K) : Transcendental K (x - algebraMap K F a) := by
  intro h
  apply hx
  simpa using h.add (isAlgebraic_algebraMap (R := K) (A := F) a)

theorem alg_hom_eq_lem_297 {K F : Type} [Field K] [Field F] [Algebra K F] (x : F) (a : K) :
    K⟮x - algebraMap K F a⟯ = K⟮x⟯ := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact sub_mem (IntermediateField.mem_adjoin_simple_self K x)
      (IntermediateField.algebraMap_mem _ a)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have := add_mem (IntermediateField.mem_adjoin_simple_self K (x - algebraMap K F a))
      (IntermediateField.algebraMap_mem K⟮x - algebraMap K F a⟯ a)
    simpa using this

theorem mem_of_intermediate_field_alg_hom_lem_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    {E : IntermediateField K F} {u : F} (a : K) (h : u - algebraMap K F a ∈ E) : u ∈ E := by
  simpa using add_mem h (E.algebraMap_mem a)

theorem eq_of_intermediate_field_lem_9 {K F : Type} [Field K] [Field F] [Algebra K F] {x y : F}
    (h : K⟮x, y⟯ = ⊤) {E : IntermediateField K F} (hx : x ∈ E) (hy : y ∈ E) : E = ⊤ := by
  rw [eq_top_iff, ← h, IntermediateField.adjoin_le_iff]
  exact Set.insert_subset_iff.2 ⟨hx, Set.singleton_subset_iff.2 hy⟩

theorem of_derivation_finrank_lem_2 (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F}
    (hD : aux_decl_799 D α x y) (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2) :
    y ∉ (PadicAlgCl p)⟮x⟯ := by
  intro hy
  have h := eq_of_intermediate_field_lem_9 hD.gen (IntermediateField.mem_adjoin_simple_self _ x) hy
  have h1 := IntermediateField.finrank_eq_one_iff_eq_top.2 h
  omega

theorem ne_zero_of_prime_lem_8 (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (n : ℕ) (hn : n ≠ 0) : (n : F) ≠ 0 := by
  have : algebraMap (PadicAlgCl p) F n ≠ 0 :=
    (_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 hn)
  simpa using this

theorem ne_zero_of_derivation_finrank_lem_3 (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F}
    (hD : aux_decl_799 D α x y) (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2) : D x ≠ 0 := by
  intro h0
  apply of_derivation_finrank_lem_2 p hD hx2
  have h2 : ((2 : ℕ) : F) ≠ 0 := ne_zero_of_prime_lem_8 p 2 (by norm_num)
  have hy : y = algebraMap (PadicAlgCl p) F (-(2 : PadicAlgCl p)⁻¹) *
      (algebraMap (PadicAlgCl p) F α * x + 1) := by
    have := hD.field
    rw [h0] at this
    simp only [map_neg, map_inv₀, map_ofNat]
    push_cast at h2
    field_simp
    linear_combination -this
  rw [hy]
  exact mul_mem (IntermediateField.algebraMap_mem _ _) (add_mem (mul_mem
    (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self _ x))
    (one_mem _))

theorem ne_zero_of_derivation_finrank_lem_4 (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F}
    (hD : aux_decl_799 D α x y) (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2) : D y ≠ 0 := by
  have hx := ne_zero_of_derivation_finrank_lem_3 p hD hx2
  have hd : D y = 3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y := by
    have h := congrArg D hD.eq
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, D.map_algebraMap,
      smul_eq_mul] at h
    rw [hD.field] at h hx
    apply mul_left_cancel₀ hx
    simp only [nsmul_eq_mul] at h
    push_cast at h
    linear_combination h
  intro h0
  rw [h0] at hd
  apply of_derivation_finrank_lem_2 p hD hx2
  have h3 : ((3 : ℕ) : F) ≠ 0 := ne_zero_of_prime_lem_8 p 3 (by norm_num)
  push_cast at h3
  by_cases hα : α = 0
  · exfalso
    apply hD.free
    have : x = 0 := by
      rw [hα, map_zero, zero_mul, sub_zero] at hd
      have : x ^ 2 = 0 := by
        rcases mul_eq_zero.1 hd.symm with h | h
        · exact absurd h h3
        · exact h
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    rw [this]
    exact isAlgebraic_zero
  · have hα' : algebraMap (PadicAlgCl p) F α ≠ 0 := (_root_.map_ne_zero _).2 hα
    have hy : y = algebraMap (PadicAlgCl p) F (3 * α⁻¹) * (x * x) := by
      simp only [map_mul, map_inv₀, map_ofNat]
      field_simp
      linear_combination hd
    rw [hy]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (mul_mem (IntermediateField.mem_adjoin_simple_self _ x)
        (IntermediateField.mem_adjoin_simple_self _ x))

theorem norm_coeff_le_of_mvpoly_lem_12 {p : ℕ} [Fact p.Prime] {P Q : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hQ : ∀ m, ‖Q.coeff m‖ ≤ 1) : ∀ m, ‖(P + Q).coeff m‖ ≤ 1 := by
  intro m
  have e : (P + Q).coeff m = P.coeff m + Q.coeff m := by simp
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hP m) (hQ m))

theorem norm_coeff_le_of_mvpoly_lem {p : ℕ} [Fact p.Prime] {P : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) : ∀ m, ‖(-P).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_neg, norm_neg]
  exact hP m

theorem norm_coeff_le_of_mvpoly_lem_8 {p : ℕ} [Fact p.Prime] {P Q : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hQ : ∀ m, ‖Q.coeff m‖ ≤ 1) : ∀ m, ‖(P - Q).coeff m‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact norm_coeff_le_of_mvpoly_lem_12 hP (norm_coeff_le_of_mvpoly_lem hQ)

theorem norm_coeff_le_of_mvpoly_lem_11 {p : ℕ} [Fact p.Prime] {P Q : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hQ : ∀ m, ‖Q.coeff m‖ ≤ 1) : ∀ m, ‖(P * Q).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul]
  calc _ ≤ 1 * 1 := mul_le_mul (hP _) (hQ _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem mvpoly_norm_le_of_prime_lem_12 {p : ℕ} [Fact p.Prime] {c : PadicAlgCl p} (hc : ‖c‖ ≤ 1) :
    ∀ m, ‖(MvPolynomial.C c : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact hc
  · simp

theorem mvpoly_norm_le_of_prime_lem_9 {p : ℕ} [Fact p.Prime] (i : Fin 3) :
    ∀ m, ‖(MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_X]
  split_ifs
  · simp
  · simp

theorem mvpoly_norm_le_of_prime_lem_16 {p : ℕ} [Fact p.Prime] (i : Fin 3) (n : ℕ) :
    ∀ m, ‖(MvPolynomial.X i ^ n : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_X_pow]
  split_ifs
  · simp
  · simp

theorem norm_le_of_prime_lem_35 {p : ℕ} [Fact p.Prime] (n : ℕ) : ‖(n : PadicAlgCl p)‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one _ n

theorem norm_le_of_prime_lem_17 {p : ℕ} [Fact p.Prime] {u v : PadicAlgCl p} (hu : ‖u‖ ≤ 1)
    (aux_sym_6589 : ‖v‖ ≤ 1) : ‖u * v‖ ≤ 1 := by
  rw [norm_mul]
  calc _ ≤ 1 * 1 := mul_le_mul hu aux_sym_6589 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem norm_le_of_prime_lem_6 {p : ℕ} [Fact p.Prime] {u v : PadicAlgCl p} (hu : ‖u‖ ≤ 1)
    (aux_sym_6589 : ‖v‖ ≤ 1) : ‖u + v‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu aux_sym_6589)

theorem norm_le_of_prime_lem_16 {p : ℕ} [Fact p.Prime] {u v : PadicAlgCl p} (hu : ‖u‖ ≤ 1)
    (aux_sym_6589 : ‖v‖ ≤ 1) : ‖u - v‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact norm_le_of_prime_lem_6 hu (by rwa [norm_neg])

theorem aux_eq_lem_10869 {R : Type} (a b c : R) : (![a, b, c] : Fin 3 → R) 0 = a := rfl

theorem aux_eq_lem_11357 {R : Type} (a b c : R) : (![a, b, c] : Fin 3 → R) 2 = c := rfl

theorem mvpoly_alg_hom_ne_zero_of_derivation_lem_3 (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (x y : F)
    (hD : aux_decl_799 D α x y) (h1 : ‖α‖ ≤ 1) (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2)
    (a b : PadicAlgCl p) (he : b ^ 2 + α * a * b + b = a ^ 3) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hf : ‖2 * b + α * a + 1‖ = 1) :
    AuxNs454 (x - algebraMap (PadicAlgCl p) F a) (0 : PadicAlgCl p)
      (y - algebraMap (PadicAlgCl p) F b)
      (MvPolynomial.C (-(2 * b + α * a + 1)⁻¹) *
        (MvPolynomial.C (α * b - 3 * a ^ 2) * MvPolynomial.X 0 + MvPolynomial.X 2 ^ 2 +
          MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
          MvPolynomial.C (3 * a) * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 ^ 3)) ∧
      D (x - algebraMap (PadicAlgCl p) F a) ≠ 0 := by
  have aux_sym_706 : 2 * b + α * a + 1 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hf
    exact zero_ne_one hf
  have hι : algebraMap (PadicAlgCl p) F (2 * b + α * a + 1) ≠ 0 := (_root_.map_ne_zero _).2 aux_sym_706
  have aux_sym_7719 := congrArg (algebraMap (PadicAlgCl p) F) he
  simp only [map_add, map_mul, map_pow, map_ofNat, map_one] at aux_sym_7719 hι
  have hk : ‖-(2 * b + α * a + 1)⁻¹‖ ≤ 1 := by rw [norm_neg, norm_inv, hf, inv_one]
  have h3 : ‖(3 : PadicAlgCl p)‖ ≤ 1 := by exact_mod_cast norm_le_of_prime_lem_35 (p := p) 3
  have aux_sym_2090 : ‖a ^ 2‖ ≤ 1 := by rw [pow_two]; exact norm_le_of_prime_lem_17 ha ha
  have hfx : ‖α * b - 3 * a ^ 2‖ ≤ 1 :=
    norm_le_of_prime_lem_16 (norm_le_of_prime_lem_17 h1 hb) (norm_le_of_prime_lem_17 h3 aux_sym_2090)
  have h3a : ‖3 * a‖ ≤ 1 := norm_le_of_prime_lem_17 h3 ha
  refine ⟨⟨by simp, alg_hom_lem_188 hD.free a, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · apply eq_of_intermediate_field_lem_9 hD.gen
    · exact mem_of_intermediate_field_alg_hom_lem_9 a (IntermediateField.mem_adjoin_pair_left _ _ _)
    · exact mem_of_intermediate_field_alg_hom_lem_9 b (IntermediateField.mem_adjoin_pair_right _ _ _)
  · exact norm_coeff_le_of_mvpoly_lem_11 (mvpoly_norm_le_of_prime_lem_12 hk) (norm_coeff_le_of_mvpoly_lem_8 (norm_coeff_le_of_mvpoly_lem_8
      (norm_coeff_le_of_mvpoly_lem_12 (norm_coeff_le_of_mvpoly_lem_12 (norm_coeff_le_of_mvpoly_lem_11 (mvpoly_norm_le_of_prime_lem_12 hfx)
      (mvpoly_norm_le_of_prime_lem_9 0)) (mvpoly_norm_le_of_prime_lem_16 2 2)) (norm_coeff_le_of_mvpoly_lem_11
      (norm_coeff_le_of_mvpoly_lem_11 (mvpoly_norm_le_of_prime_lem_12 h1) (mvpoly_norm_le_of_prime_lem_9 0)) (mvpoly_norm_le_of_prime_lem_9 2)))
      (norm_coeff_le_of_mvpoly_lem_11 (mvpoly_norm_le_of_prime_lem_12 h3a) (mvpoly_norm_le_of_prime_lem_16 0 2)))
      (mvpoly_norm_le_of_prime_lem_16 0 3))
  · rw [← MvPolynomial.constantCoeff_eq]
    simp
  · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_X_pow,
      MvPolynomial.coeff_mul_X', Finsupp.single_eq_single_iff, mul_assoc]
  · have key : (2 * algebraMap (PadicAlgCl p) F b + algebraMap (PadicAlgCl p) F α *
        algebraMap (PadicAlgCl p) F a + 1) * (y - algebraMap (PadicAlgCl p) F b) +
        ((algebraMap (PadicAlgCl p) F α * algebraMap (PadicAlgCl p) F b -
          3 * algebraMap (PadicAlgCl p) F a ^ 2) * (x - algebraMap (PadicAlgCl p) F a) +
        (y - algebraMap (PadicAlgCl p) F b) ^ 2 + algebraMap (PadicAlgCl p) F α *
          (x - algebraMap (PadicAlgCl p) F a) * (y - algebraMap (PadicAlgCl p) F b) -
        3 * algebraMap (PadicAlgCl p) F a * (x - algebraMap (PadicAlgCl p) F a) ^ 2 -
        (x - algebraMap (PadicAlgCl p) F a) ^ 3) = 0 := by
      linear_combination hD.eq - aux_sym_7719
    simp only [map_mul, map_add, map_sub, map_pow, map_neg, map_inv₀, map_ofNat, map_one,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, aux_eq_lem_10869, aux_eq_lem_11357]
    rw [eq_comm, neg_mul, neg_eq_iff_eq_neg, inv_mul_eq_iff_eq_mul₀ hι]
    linear_combination key
  · rw [alg_hom_eq_lem_297, hx2]
    have hq : (Polynomial.X - MvPolynomial.aeval ![Polynomial.C (x - algebraMap (PadicAlgCl p) F a),
        Polynomial.C (algebraMap (PadicAlgCl p) F 0 / (x - algebraMap (PadicAlgCl p) F a)),
        Polynomial.X]
        (MvPolynomial.C (-(2 * b + α * a + 1)⁻¹) *
        (MvPolynomial.C (α * b - 3 * a ^ 2) * MvPolynomial.X 0 + MvPolynomial.X 2 ^ 2 +
          MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
          MvPolynomial.C (3 * a) * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 ^ 3)) : F[X]) =
        Polynomial.C (-algebraMap (PadicAlgCl p) F (-(2 * b + α * a + 1)⁻¹)) * Polynomial.X ^ 2 +
        Polynomial.C (1 - algebraMap (PadicAlgCl p) F (-(2 * b + α * a + 1)⁻¹) *
          algebraMap (PadicAlgCl p) F α * (x - algebraMap (PadicAlgCl p) F a)) * Polynomial.X +
        Polynomial.C (-algebraMap (PadicAlgCl p) F (-(2 * b + α * a + 1)⁻¹) *
          (algebraMap (PadicAlgCl p) F (α * b - 3 * a ^ 2) * (x - algebraMap (PadicAlgCl p) F a) -
          algebraMap (PadicAlgCl p) F (3 * a) * (x - algebraMap (PadicAlgCl p) F a) ^ 2 -
          (x - algebraMap (PadicAlgCl p) F a) ^ 3)) := by
      simp only [map_mul, map_add, map_sub, map_pow, map_neg, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, Polynomial.algebraMap_apply, Polynomial.C_1,
        aux_eq_lem_10869, aux_eq_lem_11357]
      ring
    rw [hq]
    refine Polynomial.natDegree_quadratic ?_
    rw [neg_ne_zero, map_neg, neg_ne_zero]
    exact (_root_.map_ne_zero _).2 (inv_ne_zero aux_sym_706)
  · rw [map_sub, D.map_algebraMap, sub_zero]
    exact ne_zero_of_derivation_finrank_lem_3 p hD hx2

theorem mvpoly_alg_hom_ne_zero_of_derivation_lem_2 (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (x y : F)
    (hD : aux_decl_799 D α x y) (h1 : ‖α‖ ≤ 1) (hy : Transcendental (PadicAlgCl p) y)
    (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2) (h_step_40754 : finrank (PadicAlgCl p)⟮y⟯ F = 3)
    (a b : PadicAlgCl p) (he : b ^ 2 + α * a * b + b = a ^ 3) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hf : ‖α * b - 3 * a ^ 2‖ = 1) :
    AuxNs454 (y - algebraMap (PadicAlgCl p) F b) (0 : PadicAlgCl p)
      (x - algebraMap (PadicAlgCl p) F a)
      (MvPolynomial.C (-(α * b - 3 * a ^ 2)⁻¹) *
        (MvPolynomial.C (2 * b + α * a + 1) * MvPolynomial.X 0 + MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
          MvPolynomial.C (3 * a) * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3)) ∧
      D (y - algebraMap (PadicAlgCl p) F b) ≠ 0 := by
  have aux_sym_706 : α * b - 3 * a ^ 2 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hf
    exact zero_ne_one hf
  have hι : algebraMap (PadicAlgCl p) F (α * b - 3 * a ^ 2) ≠ 0 :=
    (_root_.map_ne_zero _).2 aux_sym_706
  have aux_sym_7719 := congrArg (algebraMap (PadicAlgCl p) F) he
  simp only [map_add, map_mul, map_pow] at aux_sym_7719
  simp only [map_sub, map_mul, map_pow, map_ofNat] at hι
  have hk : ‖-(α * b - 3 * a ^ 2)⁻¹‖ ≤ 1 := by rw [norm_neg, norm_inv, hf, inv_one]
  have h2 : ‖(2 : PadicAlgCl p)‖ ≤ 1 := by exact_mod_cast norm_le_of_prime_lem_35 (p := p) 2
  have h3 : ‖(3 : PadicAlgCl p)‖ ≤ 1 := by exact_mod_cast norm_le_of_prime_lem_35 (p := p) 3
  have hfy : ‖2 * b + α * a + 1‖ ≤ 1 := norm_le_of_prime_lem_6 (norm_le_of_prime_lem_6
    (norm_le_of_prime_lem_17 h2 hb) (norm_le_of_prime_lem_17 h1 ha)) norm_one.le
  have h3a : ‖3 * a‖ ≤ 1 := norm_le_of_prime_lem_17 h3 ha
  refine ⟨⟨by simp, alg_hom_lem_188 hy b, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · apply eq_of_intermediate_field_lem_9 hD.gen
    · exact mem_of_intermediate_field_alg_hom_lem_9 a (IntermediateField.mem_adjoin_pair_right _ _ _)
    · exact mem_of_intermediate_field_alg_hom_lem_9 b (IntermediateField.mem_adjoin_pair_left _ _ _)
  · exact norm_coeff_le_of_mvpoly_lem_11 (mvpoly_norm_le_of_prime_lem_12 hk) (norm_coeff_le_of_mvpoly_lem_8 (norm_coeff_le_of_mvpoly_lem_8
      (norm_coeff_le_of_mvpoly_lem_12 (norm_coeff_le_of_mvpoly_lem_12 (norm_coeff_le_of_mvpoly_lem_11 (mvpoly_norm_le_of_prime_lem_12 hfy)
      (mvpoly_norm_le_of_prime_lem_9 0)) (mvpoly_norm_le_of_prime_lem_16 0 2)) (norm_coeff_le_of_mvpoly_lem_11
      (norm_coeff_le_of_mvpoly_lem_11 (mvpoly_norm_le_of_prime_lem_12 h1) (mvpoly_norm_le_of_prime_lem_9 0)) (mvpoly_norm_le_of_prime_lem_9 2)))
      (norm_coeff_le_of_mvpoly_lem_11 (mvpoly_norm_le_of_prime_lem_12 h3a) (mvpoly_norm_le_of_prime_lem_16 2 2)))
      (mvpoly_norm_le_of_prime_lem_16 2 3))
  · rw [← MvPolynomial.constantCoeff_eq]
    simp
  · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_X_pow,
      MvPolynomial.coeff_mul_X', Finsupp.single_eq_single_iff, mul_assoc]
  · have key : (algebraMap (PadicAlgCl p) F α * algebraMap (PadicAlgCl p) F b -
        3 * algebraMap (PadicAlgCl p) F a ^ 2) * (x - algebraMap (PadicAlgCl p) F a) +
        ((2 * algebraMap (PadicAlgCl p) F b + algebraMap (PadicAlgCl p) F α *
          algebraMap (PadicAlgCl p) F a + 1) * (y - algebraMap (PadicAlgCl p) F b) +
        (y - algebraMap (PadicAlgCl p) F b) ^ 2 + algebraMap (PadicAlgCl p) F α *
          (y - algebraMap (PadicAlgCl p) F b) * (x - algebraMap (PadicAlgCl p) F a) -
        3 * algebraMap (PadicAlgCl p) F a * (x - algebraMap (PadicAlgCl p) F a) ^ 2 -
        (x - algebraMap (PadicAlgCl p) F a) ^ 3) = 0 := by
      linear_combination hD.eq - aux_sym_7719
    simp only [map_mul, map_add, map_sub, map_pow, map_neg, map_inv₀, map_ofNat, map_one,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, aux_eq_lem_10869, aux_eq_lem_11357]
    rw [eq_comm, neg_mul, neg_eq_iff_eq_neg, inv_mul_eq_iff_eq_mul₀ hι]
    linear_combination key
  · rw [alg_hom_eq_lem_297, h_step_40754]
    have hq : (Polynomial.X - MvPolynomial.aeval ![Polynomial.C (y - algebraMap (PadicAlgCl p) F b),
        Polynomial.C (algebraMap (PadicAlgCl p) F 0 / (y - algebraMap (PadicAlgCl p) F b)),
        Polynomial.X]
        (MvPolynomial.C (-(α * b - 3 * a ^ 2)⁻¹) *
        (MvPolynomial.C (2 * b + α * a + 1) * MvPolynomial.X 0 + MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
          MvPolynomial.C (3 * a) * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3)) : F[X]) =
        Polynomial.C (algebraMap (PadicAlgCl p) F (-(α * b - 3 * a ^ 2)⁻¹)) * Polynomial.X ^ 3 +
        Polynomial.C (algebraMap (PadicAlgCl p) F (-(α * b - 3 * a ^ 2)⁻¹) *
          algebraMap (PadicAlgCl p) F (3 * a)) * Polynomial.X ^ 2 +
        Polynomial.C (1 - algebraMap (PadicAlgCl p) F (-(α * b - 3 * a ^ 2)⁻¹) *
          algebraMap (PadicAlgCl p) F α * (y - algebraMap (PadicAlgCl p) F b)) * Polynomial.X +
        Polynomial.C (-algebraMap (PadicAlgCl p) F (-(α * b - 3 * a ^ 2)⁻¹) *
          (algebraMap (PadicAlgCl p) F (2 * b + α * a + 1) *
            (y - algebraMap (PadicAlgCl p) F b) + (y - algebraMap (PadicAlgCl p) F b) ^ 2)) := by
      simp only [map_mul, map_add, map_sub, map_pow, map_neg, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, Polynomial.algebraMap_apply, Polynomial.C_1,
        aux_eq_lem_10869, aux_eq_lem_11357]
      ring
    rw [hq]
    refine Polynomial.natDegree_cubic ?_
    rw [map_neg, neg_ne_zero]
    exact (_root_.map_ne_zero _).2 (inv_ne_zero aux_sym_706)
  · rw [map_sub, D.map_algebraMap, sub_zero]
    exact ne_zero_of_derivation_finrank_lem_4 p hD hx2

theorem ne_zero_of_derivation_finrank_lem_2 (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (x y : F) (hD : aux_decl_799 D α x y)
    (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (q : Quotient (aux_decl_17 α))
    (hy : Transcendental (PadicAlgCl p) y) (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2)
    (h_step_40754 : finrank (PadicAlgCl p)⟮y⟯ F = 3)
    (hs : ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1 ∨ ‖α * (rep q).2 - 3 * (rep q).1 ^ 2‖ = 1) :
    AuxNs454 (aux_sym_364 x y (some q : aux_sym_3628 α)) (0 : PadicAlgCl p) (aux_sym_3138 x y (some q : aux_sym_3628 α)) (aux_sym_2595 (some q : aux_sym_3628 α)) ∧
      D (aux_sym_364 x y (some q : aux_sym_3628 α)) ≠ 0 := by
  have hq : (rep q).2 ^ 2 + α * (rep q).1 * (rep q).2 + (rep q).2 = (rep q).1 ^ 3 ∧
      ‖(rep q).1‖ ≤ 1 ∧ ‖(rep q).2‖ ≤ 1 := q.out.2
  simp only [aux_sym_364, aux_sym_3138, aux_sym_2595]
  split_ifs with hf
  · exact mvpoly_alg_hom_ne_zero_of_derivation_lem_3 p F D α x y hD h1 hx2 _ _ hq.1 hq.2.1 hq.2.2 hf
  · exact mvpoly_alg_hom_ne_zero_of_derivation_lem_2 p F D α x y hD h1 hy hx2 h_step_40754 _ _ hq.1 hq.2.1 hq.2.2
      (hs.resolve_left hf)

theorem aux_le_lem_5340 {γ γ' : Γ} (h0 : γ ≠ 0) (h : γ ≤ γ') : aux_sym_6360 γ ≤ aux_sym_6360 γ' := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    induction γ' using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe n =>
      rw [WithZero.coe_le_coe] at h
      have h' : Multiplicative.toAdd m ≤ Multiplicative.toAdd n := h
      simp only [aux_sym_6360, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
      rcases Prod.Lex.le_iff.1 h' with h1 | ⟨h1, _⟩
      · exact h1.le
      · exact h1.le

theorem aux_le_lem_7683 {γ : Γ} (ho : aux_sym_9748 γ = 0) (hl : aux_sym_6360 γ ≤ 0) : γ ≤ 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact zero_le'
  | coe m =>
    simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_eq_zero] at ho hl
    rw [show (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_le_coe]
    show Multiplicative.toAdd m ≤ toLex ((0 : ℝ), (0 : ℤ))
    rw [Prod.Lex.le_iff]
    rcases hl.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, ho.le⟩

theorem aux_eq_lem_7125 {γ : Γ} (h0 : γ ≠ 0) (ho : aux_sym_9748 γ = 0) (hl : aux_sym_6360 γ = 0) : γ = 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_eq_zero] at ho hl
    rw [show (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_inj]
    exact (Prod.ext hl ho : ofLex (Multiplicative.toAdd m) = ((0 : ℝ), (0 : ℤ)))

theorem aux_lt_lem_1237 {γ : Γ} (hl : aux_sym_6360 γ < 0) : γ < 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact zero_lt_one
  | coe m =>
    simp only [aux_sym_6360, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl
    rw [show (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_lt_coe]
    show Multiplicative.toAdd m < toLex ((0 : ℝ), (0 : ℤ))
    rw [Prod.Lex.lt_iff]
    exact Or.inl hl

theorem norm_log_ne_zero_of_prime_lem (p : ℕ) [Fact p.Prime] (r ε : ℝ) (hr : r < 1) (hε : 0 < ε) :
    ∃ ρ : PadicAlgCl p, ρ ≠ 0 ∧ ‖ρ‖ < 1 ∧ r < ‖ρ‖ ∧ -ε < Real.log ‖ρ‖ := by
  have aux_sym_1386 : ‖(p : PadicAlgCl p)‖ < 1 := by
    have := PadicAlgCl.norm_extends p (p : ℚ_[p])
    rw [map_natCast] at this
    rw [this]; exact Padic.norm_p_lt_one
  have aux_sym_2439 : 0 < ‖(p : PadicAlgCl p)‖ := by
    rw [norm_pos_iff]; exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h_step_14704 : Real.log ‖(p : PadicAlgCl p)‖ < 0 := Real.log_neg aux_sym_2439 aux_sym_1386
  have h_step_23892 : (0 : ℝ) < max r (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have h_step_2462 : max r (1 / 2) < 1 := max_lt hr (by norm_num)
  have hm0 : max (-ε) (Real.log (max r (1 / 2))) < 0 :=
    max_lt (by linarith) (Real.log_neg h_step_23892 h_step_2462)
  obtain ⟨n, hn⟩ :=
    exists_nat_gt (Real.log ‖(p : PadicAlgCl p)‖ / max (-ε) (Real.log (max r (1 / 2))))
  have hnpos : (0 : ℝ) < n := lt_trans (div_pos_of_neg_of_neg h_step_14704 hm0) hn
  have aux_sym_1930 : 0 < n := by exact_mod_cast hnpos
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) aux_sym_1930
  have h_step_22640 : ρ ≠ 0 := by
    rintro rfl
    rw [zero_pow aux_sym_1930.ne'] at hρ
    rw [← hρ, norm_zero] at aux_sym_2439
    exact lt_irrefl _ aux_sym_2439
  have h_step_4685 : 0 < ‖ρ‖ := norm_pos_iff.2 h_step_22640
  have aux_sym_5417 : Real.log ‖ρ‖ = Real.log ‖(p : PadicAlgCl p)‖ / n := by
    rw [← hρ, norm_pow, Real.log_pow]
    field_simp
  have hlt : max (-ε) (Real.log (max r (1 / 2))) < Real.log ‖ρ‖ := by
    rw [aux_sym_5417, lt_div_iff₀ hnpos]
    have := (div_lt_iff_of_neg hm0).1 hn
    linarith [mul_comm (n : ℝ) (max (-ε) (Real.log (max r (1 / 2))))]
  refine ⟨ρ, h_step_22640, ?_, ?_, ?_⟩
  · exact (Real.log_neg_iff h_step_4685).1 (by rw [aux_sym_5417]; exact div_neg_of_neg_of_pos h_step_14704 hnpos)
  · have h1 : Real.log (max r (1 / 2)) < Real.log ‖ρ‖ := lt_of_le_of_lt (le_max_right _ _) hlt
    have h2 : max r (1 / 2) < ‖ρ‖ := (Real.log_lt_log_iff h_step_23892 h_step_4685).1 h1
    exact lt_of_le_of_lt (le_max_left _ _) h2
  · exact lt_of_le_of_lt (le_max_left _ _) hlt

theorem aux_le_lem_6792 (c s ε : ℝ) (hs : s < 0) (hε : -s < ε / (|c| + 1)) : c * s ≤ ε := by
  have h1 : c * s ≤ |c| * -s := by
    have := le_abs_self (c * s)
    rw [abs_mul, abs_of_neg hs] at this
    exact this
  have h2 : 0 < |c| + 1 := by positivity
  have h3 : (|c| + 1) * -s < ε := by rwa [lt_div_iff₀ h2, mul_comm] at hε
  nlinarith [abs_nonneg c]

theorem of_prime_norm_lem_4 {p : ℕ} [Fact p.Prime] {ρ : PadicAlgCl p} (h0 : ρ ≠ 0) (h1 : ‖ρ‖ < 1) :
    aux_sym_7570 (0 : PadicAlgCl p) 0 ρ :=
  ⟨Or.inr rfl, h0, h1, by rw [norm_zero, max_eq_right (norm_nonneg _)]; exact norm_pos_iff.2 h0⟩

theorem norm_log_ne_zero_of_valuation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z : F}
    {H : AuxStruct121 l D z (0 : PadicAlgCl p)} {w : Valuation F Γ} (hw : H.Germ true w) {g : F}
    (hg : g ≠ 0) :
    ∃ r : ℝ, r < 1 ∧ ∀ ρ : PadicAlgCl p, ρ ≠ 0 → ‖ρ‖ < 1 → r < ‖ρ‖ →
      aux_sym_6360 (H.v 0 ρ g) = aux_sym_6360 (w g) + aux_sym_9748 (w g) * Real.log ‖ρ‖ := by
  obtain ⟨r, hr, h⟩ := hw.2 g hg
  refine ⟨r, hr, fun ρ h0 h1 h2 => ?_⟩
  simpa using h ρ (of_prime_norm_lem_4 h0 h1) (by simpa using h2)

theorem le_of_valuation_derivation_lem_331 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z : F}
    {H : AuxStruct121 l D z (0 : PadicAlgCl p)} {w : Valuation F Γ} (hw : H.Germ true w) {g : F}
    (hg : g ≠ 0) (M : ℝ) (h : ∀ ρ : PadicAlgCl p, ρ ≠ 0 → ‖ρ‖ < 1 → aux_sym_6360 (H.v 0 ρ g) ≤ M) :
    aux_sym_6360 (w g) ≤ M := by
  obtain ⟨r, hr, hg'⟩ := norm_log_ne_zero_of_valuation_lem hw hg
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨ρ, h0, h1, h2, h3⟩ :=
    norm_log_ne_zero_of_prime_lem p r (ε / (|((aux_sym_9748 (w g) : ℤ) : ℝ)| + 1)) hr (by positivity)
  have e := hg' ρ h0 h1 h2
  have hle := h ρ h0 h1
  have hs : Real.log ‖ρ‖ < 0 := Real.log_neg (norm_pos_iff.2 h0) h1
  have := aux_le_lem_6792 (-((aux_sym_9748 (w g) : ℤ) : ℝ)) (Real.log ‖ρ‖) ε hs
    (by rw [abs_neg]; linarith)
  linarith

theorem le_of_valuation_derivation_lem_69 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z : F}
    {H : AuxStruct121 l D z (0 : PadicAlgCl p)} {w : Valuation F Γ} (hw : H.Germ true w) {g : F}
    (hg : g ≠ 0) (M N : ℝ)
    (h : ∀ ρ : PadicAlgCl p, ρ ≠ 0 → ‖ρ‖ < 1 → M + N * Real.log ‖ρ‖ ≤ aux_sym_6360 (H.v 0 ρ g)) :
    M ≤ aux_sym_6360 (w g) := by
  obtain ⟨r, hr, hg'⟩ := norm_log_ne_zero_of_valuation_lem hw hg
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨ρ, h0, h1, h2, h3⟩ :=
    norm_log_ne_zero_of_prime_lem p r (ε / (|((aux_sym_9748 (w g) : ℤ) : ℝ) - N| + 1)) hr (by positivity)
  have e := hg' ρ h0 h1 h2
  have hle := h ρ h0 h1
  have hs : Real.log ‖ρ‖ < 0 := Real.log_neg (norm_pos_iff.2 h0) h1
  have := aux_le_lem_6792 (((aux_sym_9748 (w g) : ℤ) : ℝ) - N) (Real.log ‖ρ‖) ε hs (by linarith)
  linarith

theorem alg_hom_norm_eq_zero_of_valuation_lem_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z : F}
    {H : AuxStruct121 l D z (0 : PadicAlgCl p)} {w : Valuation F Γ} (hw : H.Germ true w)
    (t : PadicAlgCl p) :
    aux_sym_6360 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ ∧
      aux_sym_9748 (w (algebraMap (PadicAlgCl p) F t)) = 0 := by
  by_cases ht : t = 0
  · subst ht; simp [aux_sym_6360, aux_sym_9748]
  have hg : algebraMap (PadicAlgCl p) F t ≠ 0 := (_root_.map_ne_zero _).2 ht
  have aux_sym_6589 : ∀ ρ, aux_sym_6360 (H.v 0 ρ (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ :=
    fun ρ => H.norm 0 ρ t
  have hL : aux_sym_6360 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ :=
    le_antisymm (le_of_valuation_derivation_lem_331 hw hg _ fun ρ _ _ => (aux_sym_6589 ρ).le)
      (le_of_valuation_derivation_lem_69 hw hg _ 0 fun ρ _ _ => by rw [aux_sym_6589]; simp)
  refine ⟨hL, ?_⟩
  obtain ⟨r, hr, h⟩ := norm_log_ne_zero_of_valuation_lem hw hg
  obtain ⟨ρ, h0, h1, h2, -⟩ := norm_log_ne_zero_of_prime_lem p r 1 hr one_pos
  have e := h ρ h0 h1 h2
  rw [aux_sym_6589, hL] at e
  have hs : Real.log ‖ρ‖ ≠ 0 := (Real.log_neg (norm_pos_iff.2 h0) h1).ne
  have h' : ((aux_sym_9748 (w (algebraMap (PadicAlgCl p) F t)) : ℤ) : ℝ) * Real.log ‖ρ‖ = 0 := by linarith
  exact_mod_cast (mul_eq_zero.1 h').resolve_right hs

theorem alg_hom_coeff_of_derivation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z : F}
    (H : AuxStruct121 l D z (0 : PadicAlgCl p)) {ρ : PadicAlgCl p} (h0 : ρ ≠ 0) (h1 : ‖ρ‖ < 1)
    (P : (PadicAlgCl p)[X]) :
    H.v 0 ρ (aeval z P) =
      P.support.sup fun n => H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n)) := by
  have hg := H.aux_sym_3533 0 ρ (of_prime_norm_lem_4 h0 h1) (P.comp (C ρ * X))
  have hz : aeval ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap (PadicAlgCl p) F ρ)
      (C ρ * X) = z := by
    have : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).2 h0
    simp only [map_mul, aeval_C, aeval_X, map_zero, sub_zero]
    field_simp
  rw [aeval_comp, hz] at hg
  rw [hg]
  have hs : (P.comp (C ρ * X)).support = P.support := by
    ext n
    simp [Polynomial.mem_support_iff, comp_C_mul_X_coeff, h0]
  rw [hs]
  simp only [comp_C_mul_X_coeff]

theorem norm_log_eq_of_prime_lem_6 {p : ℕ} [Fact p.Prime] {t ρ : PadicAlgCl p} (ht : t ≠ 0) (h0 : ρ ≠ 0)
    (n : ℕ) : Real.log ‖t * ρ ^ n‖ = Real.log ‖t‖ + n * Real.log ‖ρ‖ := by
  rw [norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.2 ht)
    (pow_ne_zero _ (norm_ne_zero_iff.2 h0)), Real.log_pow]

theorem norm_log_eq_of_valuation_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z : F}
    {H : AuxStruct121 l D z (0 : PadicAlgCl p)} {w : Valuation F Γ} (hw : H.Germ true w)
    (P : (PadicAlgCl p)[X]) (hg : aeval z P ≠ 0) (k : ℕ) (hk : k ∈ P.support)
    (hmax : ∀ n ∈ P.support, ‖P.coeff n‖ ≤ ‖P.coeff k‖) :
    aux_sym_6360 (w (aeval z P)) = Real.log ‖P.coeff k‖ := by
  have hP : P ≠ 0 := by rintro rfl; exact hg (by simp)
  have aux_sym_8036 := Polynomial.support_nonempty.2 hP
  have h_step_54076 : P.coeff k ≠ 0 := Polynomial.mem_support_iff.1 hk
  apply le_antisymm
  · apply le_of_valuation_derivation_lem_331 hw hg
    intro ρ h0 h1
    obtain ⟨m, hm, e⟩ := Finset.exists_mem_eq_sup P.support aux_sym_8036
      (fun n => H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n)))
    have aux_sym_7610 : P.coeff m ≠ 0 := Polynomial.mem_support_iff.1 hm
    rw [alg_hom_coeff_of_derivation_lem H h0 h1, e, H.norm, norm_log_eq_of_prime_lem_6 aux_sym_7610 h0]
    have h2 : Real.log ‖P.coeff m‖ ≤ Real.log ‖P.coeff k‖ :=
      Real.log_le_log (norm_pos_iff.2 aux_sym_7610) (hmax m hm)
    have h3 : (m : ℝ) * Real.log ‖ρ‖ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (Real.log_nonpos (norm_nonneg _) h1.le)
    linarith
  · apply le_of_valuation_derivation_lem_69 hw hg _ (P.natDegree : ℝ)
    intro ρ h0 h1
    have hle : H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff k * ρ ^ k)) ≤ H.v 0 ρ (aeval z P) := by
      rw [alg_hom_coeff_of_derivation_lem H h0 h1]
      exact Finset.le_sup
        (f := fun n => H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n))) hk
    have h_step_10306 : H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff k * ρ ^ k)) ≠ 0 := by
      rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
      exact mul_ne_zero h_step_54076 (pow_ne_zero _ h0)
    have h2 := aux_le_lem_5340 h_step_10306 hle
    rw [H.norm, norm_log_eq_of_prime_lem_6 h_step_54076 h0] at h2
    have h3 : (P.natDegree : ℝ) * Real.log ‖ρ‖ ≤ (k : ℝ) * Real.log ‖ρ‖ :=
      mul_le_mul_of_nonpos_right (by exact_mod_cast le_natDegree_of_mem_supp k hk)
        (Real.log_nonpos (norm_nonneg _) h1.le)
    linarith

theorem alg_hom_coeff_eq_of_valuation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p}
    {z : F} {H : AuxStruct121 l D z (0 : PadicAlgCl p)} {w : Valuation F Γ} (hw : H.Germ true w)
    (hz : Transcendental (PadicAlgCl p) z) (P : (PadicAlgCl p)[X]) :
    aux_sym_2442 w (aeval z P) = P.support.sup fun n => aux_sym_2442 w (algebraMap (PadicAlgCl p) F (P.coeff n)) := by
  by_cases hP : P = 0
  · subst hP
    simp [eq_of_valuation_lem_324, (aux_iff_lem_337 0).2 rfl]
  have aux_sym_8036 := Polynomial.support_nonempty.2 hP
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image P.support (fun n => ‖P.coeff n‖) aux_sym_8036
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup P.support aux_sym_8036
    (fun n => aux_sym_2442 w (algebraMap (PadicAlgCl p) F (P.coeff n)))
  rw [he]
  have hg : aeval z P ≠ 0 := fun h => hz ⟨P, hP, h⟩
  have aux_sym_7610 : P.coeff m ≠ 0 := Polynomial.mem_support_iff.1 hm
  have h_step_54076 : P.coeff k ≠ 0 := Polynomial.mem_support_iff.1 hk
  apply eq_of_valuation_lem_201
  · simp [hg, aux_sym_7610]
  · rw [norm_log_eq_of_valuation_lem_2 hw P hg k hk hmax, (alg_hom_norm_eq_zero_of_valuation_lem_3 hw _).1]
    apply le_antisymm
    · have hle : aux_sym_2442 w (algebraMap (PadicAlgCl p) F (P.coeff k)) ≤
          aux_sym_2442 w (algebraMap (PadicAlgCl p) F (P.coeff m)) :=
        (Finset.le_sup (f := fun n => aux_sym_2442 w (algebraMap (PadicAlgCl p) F (P.coeff n))) hk).trans
          he.le
      have h0 : aux_sym_2442 w (algebraMap (PadicAlgCl p) F (P.coeff k)) ≠ 0 := by
        rw [eq_of_valuation_lem_324, Ne, aux_iff_lem_337]
        simp [h_step_54076]
      have := aux_le_lem_5340 h0 hle
      rwa [eq_of_valuation_lem_455, eq_of_valuation_lem_455, (alg_hom_norm_eq_zero_of_valuation_lem_3 hw _).1,
        (alg_hom_norm_eq_zero_of_valuation_lem_3 hw _).1] at this
    · exact Real.log_le_log (norm_pos_iff.2 aux_sym_7610) (hmax m hm)

theorem mvpoly_aeval_lt_of_valuation_lem_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (aux_sym_6589 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → v (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (x : Fin 3 → F) (hx : ∀ i, v (x i) < 1) (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (h0 : A.coeff 0 = 0) : v (MvPolynomial.aeval x A) < 1 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  apply Valuation.map_sum_lt v one_ne_zero
  intro d hd
  have aux_sym_6653 : d ≠ 0 := by
    rintro rfl
    exact (MvPolynomial.mem_support_iff.1 hd) h0
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra h
    push Not at h
    exact aux_sym_6653 (Finsupp.ext h)
  rw [map_mul, map_prod, ← Finset.mul_prod_erase Finset.univ (fun j => v (x j ^ d j))
    (Finset.mem_univ i)]
  have h1 : v (x i ^ d i) < 1 := by
    rw [map_pow]
    exact pow_lt_one₀ zero_le' (hx i) hi
  have h2 : ∏ j ∈ Finset.univ.erase i, v (x j ^ d j) ≤ 1 :=
    Finset.prod_le_one fun j _ => by
      rw [map_pow]
      exact pow_le_one' (hx j).le _
  have h3 : v (x i ^ d i) * ∏ j ∈ Finset.univ.erase i, v (x j ^ d j) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h2) h1
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (aux_sym_6589 _ (hA d))) h3

theorem mvpoly_aeval_le_of_valuation_lem_15 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (aux_sym_6589 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → v (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (x : Fin 3 → F) (hx : ∀ i, v (x i) < 1) (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) : v (MvPolynomial.aeval x A) ≤ 1 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  apply Valuation.map_sum_le v
  intro d _
  rw [map_mul, map_prod]
  have h2 : ∏ j, v (x j ^ d j) ≤ 1 :=
    Finset.prod_le_one fun j _ => by
      rw [map_pow]
      exact pow_le_one' (hx j).le _
  exact le_trans (mul_le_of_le_one_left' (aux_sym_6589 _ (hA d))) h2

theorem mvpoly_aeval_eq_of_valuation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ)
    (aux_sym_6589 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → v (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (hv1 : ∀ t : PadicAlgCl p, ‖t‖ = 1 → v (algebraMap (PadicAlgCl p) F t) = 1)
    (x : Fin 3 → F) (hx : ∀ i, v (x i) < 1) (B : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (hB0 : ‖B.coeff 0‖ = 1) : v (MvPolynomial.aeval x B) = 1 := by
  have hs : MvPolynomial.aeval x B = algebraMap (PadicAlgCl p) F (B.coeff 0) +
      MvPolynomial.aeval x (B - MvPolynomial.C (B.coeff 0)) := by
    rw [map_sub, MvPolynomial.aeval_C]
    ring
  have hlt : v (MvPolynomial.aeval x (B - MvPolynomial.C (B.coeff 0))) < 1 := by
    apply mvpoly_aeval_lt_of_valuation_lem_4 v aux_sym_6589 x hx
    · intro m
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C]
      split_ifs with h
      · subst h
        simp
      · simpa using hB m
    · simp
  rw [hs, Valuation.map_add_eq_of_lt_left _ (by rwa [hv1 _ hB0]), hv1 _ hB0]

theorem le_of_valuation_derivation_lem_428 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z η : F}
    {H : AuxStruct121 l D z (0 : PadicAlgCl p)} (hH : H.toAuxStruct28.AuxNs1035 η) {w : Valuation F Γ}
    (hw : H.Germ true w) (g : F) (hg : g ∈ aux_decl_367 z (0 : PadicAlgCl p) η) : aux_sym_2442 w g ≤ 1 := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hg
  by_cases hg0 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A /
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B = 0
  · rw [hg0, map_zero]
    exact zero_le'
  rw [eq_of_valuation_lem_324]
  apply aux_le_lem_7683 (aux_eq_zero_lem_346 _)
  rw [aux_eq_lem_6852]
  apply le_of_valuation_derivation_lem_331 hw hg0 0
  intro ρ h0 h1
  have aux_sym_6589 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → H.v 0 ρ (algebraMap (PadicAlgCl p) F t) ≤ 1 :=
    fun t ht => aux_le_lem_7683 (H.real _ _ _)
      (by rw [H.norm]; exact Real.log_nonpos (norm_nonneg _) ht)
  have hv1 : ∀ t : PadicAlgCl p, ‖t‖ = 1 → H.v 0 ρ (algebraMap (PadicAlgCl p) F t) = 1 := by
    intro t ht
    have aux_sym_9449 : t ≠ 0 := by
      rintro rfl
      simp at ht
    refine aux_eq_lem_7125 ?_ (H.real _ _ _) (by rw [H.norm, ht, Real.log_one])
    rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
    exact aux_sym_9449
  have hz : H.v 0 ρ z < 1 := by
    have hg1 := H.aux_sym_3533 0 ρ (of_prime_norm_lem_4 h0 h1) X
    simp only [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_zero,
      sub_zero, map_div₀] at hg1
    have h_step_4450 : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) < 1 :=
      aux_lt_lem_1237 (by rw [H.norm]; exact Real.log_neg (norm_pos_iff.2 h0) h1)
    have aux_sym_8036 : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := by
      rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
      exact h0
    rw [div_eq_one_iff_eq aux_sym_8036] at hg1
    rwa [hg1]
  have hx : ∀ i, H.v 0 ρ (![z, algebraMap (PadicAlgCl p) F 0 / z, η] i) < 1 := by
    intro i
    fin_cases i
    · simpa using hz
    · simp
    · simpa using hH.small 0 ρ (of_prime_norm_lem_4 h0 h1)
  have h_step_3190 := mvpoly_aeval_le_of_valuation_lem_15 _ aux_sym_6589 _ hx A hA
  have h_step_47838 := mvpoly_aeval_eq_of_valuation_lem _ aux_sym_6589 hv1 _ hx B hB hB0
  rw [map_div₀, h_step_47838, div_one]
  by_cases h_step_37854 : H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A) = 0
  · rw [h_step_37854]
    simp [aux_sym_6360]
  · refine (aux_le_lem_5340 h_step_37854 h_step_3190).trans ?_
    simp only [aux_sym_6360, one_ne_zero, ↓reduceDIte]
    exact le_of_eq rfl

theorem alg_hom_norm_eq_zero_of_valuation_lem_2 (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (z η : F)
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (hE : AuxNs454 z (0 : PadicAlgCl p) η Φ) (H : AuxStruct121 l D z (0 : PadicAlgCl p))
    (hH : H.toAuxStruct28.AuxNs1035 η) (w : Valuation F Γ) (hw : H.Germ true w) :
    (∀ t : PadicAlgCl p, aux_sym_6360 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ ∧
        aux_sym_9748 (w (algebraMap (PadicAlgCl p) F t)) = 0) ∧
      (∀ P : (PadicAlgCl p)[X], aux_sym_2442 w (aeval z P) =
        P.support.sup fun n => aux_sym_2442 w (algebraMap (PadicAlgCl p) F (P.coeff n))) ∧
      ∀ g ∈ aux_decl_367 z (0 : PadicAlgCl p) η, aux_sym_2442 w g ≤ 1 := by
  exact ⟨fun t => alg_hom_norm_eq_zero_of_valuation_lem_3 hw t, fun P => alg_hom_coeff_eq_of_valuation_lem hw hE.free P,
    fun g hg => le_of_valuation_derivation_lem_428 hH hw g hg⟩

theorem aux_le_lem_5578 {γ : Γ} (ho : aux_sym_9748 γ = 0) (hl : aux_sym_6360 γ ≤ 0) : γ ≤ 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact zero_le'
  | coe m =>
    simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_eq_zero] at hl ho
    rw [← WithZero.coe_one, WithZero.coe_le_coe]
    show Multiplicative.toAdd m ≤ 0
    rw [Prod.Lex.le_iff]
    rcases hl.lt_or_eq with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr ⟨by simpa using h, by simp [ho]⟩

theorem aux_lt_lem_440 {γ : Γ} (ho : aux_sym_9748 γ = 0) (hl : aux_sym_6360 γ < 0) : γ < 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact zero_lt_one
  | coe m =>
    simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_eq_zero] at hl ho
    rw [← WithZero.coe_one, WithZero.coe_lt_coe]
    show Multiplicative.toAdd m < 0
    rw [Prod.Lex.lt_iff]
    exact Or.inl (by simpa using hl)

theorem alg_hom_le_of_valuation_prime_lem_21 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} (hr : ∀ g, aux_sym_9748 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, aux_sym_6360 (v (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {t : PadicAlgCl p} (ht : ‖t‖ ≤ 1) : v (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
  apply aux_le_lem_5578 (hr _)
  rw [hn]
  exact Real.log_nonpos (norm_nonneg _) ht

theorem alg_hom_lt_of_valuation_prime_lem_15 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} (hr : ∀ g, aux_sym_9748 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, aux_sym_6360 (v (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {t : PadicAlgCl p} (ht : ‖t‖ < 1) : v (algebraMap (PadicAlgCl p) F t) < 1 := by
  rcases eq_or_ne t 0 with rfl | h0
  · simp
  · apply aux_lt_lem_440 (hr _)
    rw [hn]
    exact Real.log_neg (norm_pos_iff.2 h0) ht

theorem norm_le_of_prime_lem_38 {p : ℕ} [Fact p.Prime] (n : ℕ) : ‖(n : PadicAlgCl p)‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one _ n

theorem of_derivation_alg_hom_lem_16 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F}
    {l : PadicAlgCl p → PadicAlgCl p} {z η : F} (H : AuxStruct121 l D z (0 : PadicAlgCl p))
    (hH : H.toAuxStruct28.AuxNs1035 η) (κ c₁ c₂ c₃ : PadicAlgCl p) (hκ : ‖κ‖ = 1) (h₁ : ‖c₁‖ ≤ 1)
    (h₂ : ‖c₂‖ ≤ 1) (h₃ : ‖c₃‖ ≤ 1)
    (hDz : D z = algebraMap (PadicAlgCl p) F κ + algebraMap (PadicAlgCl p) F c₁ * z +
      algebraMap (PadicAlgCl p) F c₂ * η + algebraMap (PadicAlgCl p) F c₃ * η ^ 2) :
    H.auxDef_11277 := by
  have h_step_18868 : κ ≠ 0 := by rintro rfl; simp at hκ
  refine ⟨κ, h_step_18868, fun a ρ hadm => ?_⟩
  rw [if_pos rfl, mul_one]
  have hr := H.real a ρ
  have hn := H.norm a ρ
  have hη : H.v a ρ η < 1 := hH.small a ρ hadm
  have ha : ‖a‖ < 1 := by
    rcases hadm.1 with h | rfl
    · exact h.1
    · simp
  have hle : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → H.v a ρ (algebraMap (PadicAlgCl p) F t) ≤ 1 :=
    fun t ht => alg_hom_le_of_valuation_prime_lem_21 hr hn ht
  have hz : H.v a ρ z < 1 := by
    have hg := H.aux_sym_3533 a ρ hadm (C ρ * X + C a)
    have hρ : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by simpa using hadm.2.1
    have he : aeval ((z - algebraMap (PadicAlgCl p) F a) / algebraMap (PadicAlgCl p) F ρ)
        (C ρ * X + C a) = z := by
      simp only [map_add, map_mul, aeval_C, aeval_X]
      field_simp
      ring
    rw [he] at hg
    rw [hg, Finset.sup_lt_iff (bot_lt_iff_ne_bot.2 one_ne_zero)]
    intro n _
    apply alg_hom_lt_of_valuation_prime_lem_15 hr hn
    rw [coeff_add, coeff_C_mul_X, coeff_C]
    split_ifs with h1 h0
    · omega
    · simpa using hadm.2.2.1
    · simpa using ha
    · simp
  have key : D z / algebraMap (PadicAlgCl p) F κ - 1 = algebraMap (PadicAlgCl p) F κ⁻¹ *
      (algebraMap (PadicAlgCl p) F c₁ * z + algebraMap (PadicAlgCl p) F c₂ * η +
        algebraMap (PadicAlgCl p) F c₃ * η ^ 2) := by
    have : algebraMap (PadicAlgCl p) F κ ≠ 0 := by simpa using h_step_18868
    rw [hDz, map_inv₀]
    field_simp
    ring
  rw [key, map_mul]
  refine Right.mul_lt_one_of_le_of_lt (hle _ (by rw [norm_inv, hκ, inv_one])) ?_
  refine (H.v a ρ).map_add_lt ((H.v a ρ).map_add_lt ?_ ?_) ?_
  · rw [map_mul]; exact Right.mul_lt_one_of_le_of_lt (hle _ h₁) hz
  · rw [map_mul]; exact Right.mul_lt_one_of_le_of_lt (hle _ h₂) hη
  · rw [map_mul, map_pow, pow_two]
    exact Right.mul_lt_one_of_le_of_lt (hle _ h₃) (Right.mul_lt_one_of_le_of_lt hη.le hη)

theorem alg_hom_eq_of_derivation_prime_lem_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F} (hD : aux_decl_799 D α x y)
    (hx : D x ≠ 0) : D y = 3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y := by
  have h := congrArg D hD.eq
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_algebraMap,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h
  have hf := hD.field
  have : D x * (D y - (3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y)) = 0 := by
    rw [hf] at h ⊢
    linear_combination h
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hx)

theorem of_derivation_prime_lem_3 (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (hl : normDef_18 p l) (hD : aux_decl_799 D α x y) (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (hF : aux_decl_37 D)
    (hE : ∀ i : aux_sym_3628 α, AuxNs454 (aux_sym_364 x y i) (0 : PadicAlgCl p) (aux_sym_3138 x y i) (aux_sym_2595 i))
    (H : ∀ i : aux_sym_3628 α, AuxStruct121 l D (aux_sym_364 x y i) (0 : PadicAlgCl p)) (hH : ∀ i : aux_sym_3628 α, (H i).toAuxStruct28.AuxNs1035 (aux_sym_3138 x y i))
    (hP : ∀ i : aux_sym_3628 α, AuxNs3358 (aux_sym_364 x y i) (0 : PadicAlgCl p) (aux_sym_3138 x y i)) :
    ∀ i, (H i).auxDef_11277 := by
  intro i
  have hx : D x ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := hF.ker x h0
    exact hD.free (hc ▸ isAlgebraic_algebraMap c)
  have h_step_12033 := alg_hom_eq_of_derivation_prime_lem_4 hD hx
  have h2n : ‖(2 : PadicAlgCl p)‖ ≤ 1 := by exact_mod_cast norm_le_of_prime_lem_38 (p := p) 2
  have h_step_27707 : ‖(3 : PadicAlgCl p)‖ ≤ 1 := by exact_mod_cast norm_le_of_prime_lem_38 (p := p) 3
  have h_step_12527 : ‖(6 : PadicAlgCl p)‖ ≤ 1 := by exact_mod_cast norm_le_of_prime_lem_38 (p := p) 6
  cases i with
  | none =>
    have hy : y ≠ 0 := by
      intro hy0
      have h := hD.eq
      rw [hy0] at h
      have hx0 : x = algebraMap (PadicAlgCl p) F 0 := by
        rw [map_zero]
        exact pow_eq_zero_iff (n := 3) (by norm_num) |>.1 (by rw [← h]; ring)
      exact hD.free (hx0 ▸ isAlgebraic_algebraMap 0)
    refine of_derivation_alg_hom_lem_16 (H none) (hH none) (-1) (-α) (-2) 0 (by simp)
      (by simpa using h1) (by simpa using h2n) (by simp) ?_
    show D (x / y) = _ + _ * (x / y) + _ * y⁻¹ + _ * y⁻¹ ^ 2
    rw [Derivation.leibniz_div, hD.field, h_step_12033]
    simp only [map_neg, map_one, map_zero, smul_eq_mul, map_ofNat, zero_mul, add_zero]
    field_simp
    linear_combination 3 * hD.eq
  | some q =>
    obtain ⟨he, ha, hb⟩ := q.out.2
    by_cases hs : ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1
    · refine of_derivation_alg_hom_lem_16 (H (some q)) (hH (some q)) (2 * (rep q).2 + α * (rep q).1 + 1)
        α 2 0 hs h1 h2n (by simp) ?_
      simp only [aux_sym_364, aux_sym_3138, if_pos hs]
      rw [map_sub, Derivation.map_algebraMap, sub_zero, hD.field]
      simp only [map_add, map_mul, map_ofNat, map_one, map_zero, zero_mul, add_zero]
      ring
    · have hs' : ‖α * (rep q).2 - 3 * (rep q).1 ^ 2‖ = 1 :=
        (norm_eq_of_prime_lem_26 p α (rep q).1 (rep q).2 h1 h2 he ha hb).resolve_left hs
      refine of_derivation_alg_hom_lem_16 (H (some q)) (hH (some q)) (3 * (rep q).1 ^ 2 - α * (rep q).2)
        (-α) (6 * (rep q).1) 3 (by rw [← norm_neg, neg_sub]; exact hs') (by simpa using h1)
        (by rw [norm_mul]; exact mul_le_one₀ h_step_12527 (norm_nonneg _) ha) h_step_27707 ?_
      simp only [aux_sym_364, aux_sym_3138, if_neg hs]
      rw [map_sub, Derivation.map_algebraMap, sub_zero, h_step_12033]
      simp only [map_mul, map_sub, map_neg, map_pow, map_ofNat]
      ring

def valuationPolyAlgHomDef_4 {K F : Type} [Field K] [Field F] [Algebra K F] (W : Valuation F Γ)
    (s : F) : Prop :=
  ∀ P : K[X], W (aeval s P) = P.support.sup fun n => W (algebraMap K F (P.coeff n))

theorem aux_lt_lem_374 {a b c : Γ} (h : a < b) (hc : c ≠ 0) : a * c < b * c :=
  mul_lt_mul_of_pos_right h (zero_lt_iff.2 hc)

theorem alg_hom_coeff_le_of_valuation_lem {K F : Type} [Field K] [Field F] [Algebra K F] {W : Valuation F Γ}
    {s : F} (hG : valuationPolyAlgHomDef_4 (K := K) W s) (P : K[X]) (n : ℕ) :
    W (algebraMap K F (P.coeff n)) ≤ W (aeval s P) := by
  by_cases h : P.coeff n = 0
  · simp [h]
  · rw [hG P]
    exact Finset.le_sup (f := fun n => W (algebraMap K F (P.coeff n))) (mem_support_iff.2 h)

theorem alg_hom_eq_of_valuation_lem_11 {K F : Type} [Field K] [Field F] [Algebra K F] {W : Valuation F Γ}
    {s : F} (hG : valuationPolyAlgHomDef_4 (K := K) W s) (r : K) :
    W (s - algebraMap K F r) = max 1 (W (algebraMap K F r)) := by
  have hs : W s = 1 := by
    have := hG X
    rw [aeval_X, support_X, Finset.sup_singleton, coeff_X_one] at this
    simpa using this
  have he : aeval s (X - C r) = s - algebraMap K F r := by simp
  apply le_antisymm
  · exact (W.map_sub _ _).trans (by rw [hs])
  · apply max_le
    · have := alg_hom_coeff_le_of_valuation_lem hG (X - C r) 1
      rw [he] at this
      simpa using this
    · have := alg_hom_coeff_le_of_valuation_lem hG (X - C r) 0
      rw [he] at this
      simpa using this

theorem alg_hom_aeval_eq_of_valuation_lem {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (W : Valuation F Γ) (s : F) (P : K[X]) :
    W (aeval s P) = W (algebraMap K F P.leadingCoeff) *
      (P.roots.map fun r => W (s - algebraMap K F r)).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))]
  simp [map_multiset_prod, Multiset.map_map]

theorem of_valuation_alg_hom_lem_14 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {W : Valuation F Γ} {s t : F} (hG : valuationPolyAlgHomDef_4 (K := K) W s)
    (ht : ∀ r : K, W (t - algebraMap K F r) = max 1 (W (algebraMap K F r))) :
    valuationPolyAlgHomDef_4 (K := K) W t := by
  intro P
  rw [← hG P, alg_hom_aeval_eq_of_valuation_lem, alg_hom_aeval_eq_of_valuation_lem]
  congr 2
  apply Multiset.map_congr rfl
  intro r _
  rw [ht, alg_hom_eq_of_valuation_lem_11 hG]

theorem alg_hom_eq_of_valuation_lem_4 {K F : Type} [Field K] [Field F] [Algebra K F] {W : Valuation F Γ}
    {z : F} (hG : valuationPolyAlgHomDef_4 (K := K) W z) (b : K) (hb : W (algebraMap K F b) ≤ 1)
    (r : K) : W (z + algebraMap K F b - algebraMap K F r) = max 1 (W (algebraMap K F r)) := by
  have he : z + algebraMap K F b - algebraMap K F r = z - algebraMap K F (r - b) := by
    rw [map_sub]; ring
  rw [he, alg_hom_eq_of_valuation_lem_11 hG, map_sub]
  by_cases h : W (algebraMap K F r) ≤ 1
  · rw [max_eq_left h, max_eq_left (W.map_sub_le h hb)]
  · rw [not_le] at h
    rw [W.map_sub_eq_of_lt_left (lt_of_le_of_lt hb h)]

theorem alg_hom_eq_of_valuation_lem_10 {K F : Type} [Field K] [Field F] [Algebra K F] {W : Valuation F Γ}
    {x y : F} {α : K} (hG : valuationPolyAlgHomDef_4 (K := K) W y)
    (heq : y ^ 2 + algebraMap K F α * x * y + y = x ^ 3) (hα : W (algebraMap K F α) ≤ 1) (r : K) :
    W (x - algebraMap K F r) = max 1 (W (algebraMap K F r)) := by
  have hy : W y = 1 := by simpa using alg_hom_eq_of_valuation_lem_11 hG 0
  have hx : W x ≤ 1 := by
    by_contra h
    rw [not_le] at h
    have h0 : W x ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
    have hb : W (y + algebraMap K F α * x + 1) ≤ W x := by
      refine W.map_add_le (W.map_add_le (by rw [hy]; exact h.le) ?_) (by rw [map_one]; exact h.le)
      rw [map_mul]; exact mul_le_of_le_one_left' hα
    have h3 : W x ^ 3 ≤ W x := by
      rw [← map_pow, ← heq, show y ^ 2 + algebraMap K F α * x * y + y =
        y * (y + algebraMap K F α * x + 1) by ring, map_mul, hy, one_mul]
      exact hb
    have h1 : W x < W x ^ 3 := by
      calc W x = 1 * W x := (one_mul _).symm
        _ < W x * W x := aux_lt_lem_374 h h0
        _ ≤ W x * W x * W x := le_mul_of_one_le_right' h.le
        _ = W x ^ 3 := by rw [pow_succ, pow_two]
    exact absurd (lt_of_lt_of_le h1 h3) (lt_irrefl _)
  by_cases hr : W (algebraMap K F r) ≤ 1
  · rw [max_eq_left hr]
    apply le_antisymm (W.map_sub_le hx hr)
    by_contra h
    rw [not_le] at h
    have key : aeval y (X ^ 2 + C (α * r + 1) * X - C (r ^ 3)) = (x - algebraMap K F r) *
        (x ^ 2 + x * algebraMap K F r + algebraMap K F r ^ 2 - algebraMap K F α * y) := by
      simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one]
      linear_combination heq
    have aux_sym_8976 := alg_hom_coeff_le_of_valuation_lem hG (X ^ 2 + C (α * r + 1) * X - C (r ^ 3)) 2
    rw [key] at aux_sym_8976
    have hc : (X ^ 2 + C (α * r + 1) * X - C (r ^ 3) : K[X]).coeff 2 = 1 := by
      rw [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      simp
    rw [hc, map_one, map_one] at aux_sym_8976
    have hs : W (x ^ 2 + x * algebraMap K F r + algebraMap K F r ^ 2 - algebraMap K F α * y) ≤ 1 :=
        by
      refine W.map_sub_le (W.map_add_le (W.map_add_le ?_ ?_) ?_) ?_
      · rw [map_pow]; exact pow_le_one' hx 2
      · rw [map_mul]; exact mul_le_one' hx hr
      · rw [map_pow]; exact pow_le_one' hr 2
      · rw [map_mul, hy, mul_one]; exact hα
    have : W ((x - algebraMap K F r) *
        (x ^ 2 + x * algebraMap K F r + algebraMap K F r ^ 2 - algebraMap K F α * y)) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) h
    exact absurd aux_sym_8976 (not_le.2 this)
  · rw [not_le] at hr
    rw [max_eq_right hr.le, W.map_sub_eq_of_lt_right (lt_of_le_of_lt hx hr)]

theorem alg_hom_eq_of_valuation_lem_23 {K F : Type} [Field K] [Field F] [Algebra K F] {W : Valuation F Γ}
    {x y : F} {α : K} (hy0 : y ≠ 0) (hG : valuationPolyAlgHomDef_4 (K := K) W (x / y))
    (hη : W y⁻¹ ≤ 1) (heq : y ^ 2 + algebraMap K F α * x * y + y = x ^ 3)
    (hα : W (algebraMap K F α) ≤ 1) (r : K) :
    W (x - algebraMap K F r) = max 1 (W (algebraMap K F r)) := by
  have hrel : (x / y) ^ 3 = y⁻¹ ^ 2 + y⁻¹ + algebraMap K F α * (x / y) * y⁻¹ := by
    have : (x / y) ^ 3 - (y⁻¹ ^ 2 + y⁻¹ + algebraMap K F α * (x / y) * y⁻¹) =
        (x ^ 3 - (y ^ 2 + algebraMap K F α * x * y + y)) / y ^ 3 := by
      field_simp
      ring
    rw [heq, sub_self, zero_div, sub_eq_zero] at this
    exact this
  have hz : W (x / y) = 1 := by simpa using alg_hom_eq_of_valuation_lem_11 hG 0
  have h_step_21851 : W y⁻¹ = 1 := by
    apply le_antisymm hη
    by_contra h
    rw [not_le] at h
    have hb : W (y⁻¹ + 1 + algebraMap K F α * (x / y)) ≤ 1 :=
      W.map_add_le (W.map_add_le hη (by rw [map_one])) (by rw [map_mul, hz, mul_one]; exact hα)
    have : W ((x / y) ^ 3) < 1 := by
      rw [hrel, show y⁻¹ ^ 2 + y⁻¹ + algebraMap K F α * (x / y) * y⁻¹ =
        y⁻¹ * (y⁻¹ + 1 + algebraMap K F α * (x / y)) by ring, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hb) h
    rw [map_pow, hz, one_pow] at this
    exact lt_irrefl _ this
  have hy1 : W y = 1 := by
    rw [map_inv₀] at h_step_21851
    exact inv_eq_one.1 h_step_21851
  have hxe : x - algebraMap K F r = (x / y - algebraMap K F r * y⁻¹) * y := by
    field_simp
  rw [hxe, map_mul, hy1, mul_one]
  by_cases hr : W (algebraMap K F r) ≤ 1
  · rw [max_eq_left hr]
    apply le_antisymm (W.map_sub_le hz.le (by rw [map_mul, h_step_21851, mul_one]; exact hr))
    by_contra h
    rw [not_le] at h
    rcases hr.lt_or_eq with hlt | h1
    · have : W (x / y - algebraMap K F r * y⁻¹ + algebraMap K F r * y⁻¹) < 1 :=
        W.map_add_lt h (by rw [map_mul, h_step_21851, mul_one]; exact hlt)
      rw [sub_add_cancel, hz] at this
      exact lt_irrefl _ this
    · set e := x / y - algebraMap K F r * y⁻¹ with he
      have key : aeval (x / y) (-C (r ^ 2) * X ^ 3 + C (1 + r * α) * X ^ 2 + C r * X) =
          e * (x / y + x / y - e + algebraMap K F r +
            algebraMap K F r * algebraMap K F α * (x / y)) := by
        simp only [map_add, map_mul, map_pow, map_neg, aeval_X, aeval_C, map_one, he]
        linear_combination (-(algebraMap K F r) ^ 2) * hrel
      have aux_sym_8976 := alg_hom_coeff_le_of_valuation_lem hG
        (-C (r ^ 2) * X ^ 3 + C (1 + r * α) * X ^ 2 + C r * X) 3
      rw [key] at aux_sym_8976
      have hc : (-C (r ^ 2) * X ^ 3 + C (1 + r * α) * X ^ 2 + C r * X : K[X]).coeff 3 = -r ^ 2 := by
        rw [coeff_add, coeff_add, neg_mul, coeff_neg, coeff_C_mul, coeff_C_mul, coeff_C_mul,
          coeff_X_pow, coeff_X_pow, coeff_X]
        simp
      rw [hc, map_neg, W.map_neg, map_pow, map_pow, h1, one_pow] at aux_sym_8976
      have hs : W (x / y + x / y - e + algebraMap K F r +
          algebraMap K F r * algebraMap K F α * (x / y)) ≤ 1 := by
        refine W.map_add_le (W.map_add_le (W.map_sub_le (W.map_add_le hz.le hz.le) h.le) hr) ?_
        rw [map_mul, map_mul, hz, mul_one]
        exact mul_le_one' hr hα
      have : W (e * (x / y + x / y - e + algebraMap K F r +
          algebraMap K F r * algebraMap K F α * (x / y))) < 1 := by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) h
      exact absurd aux_sym_8976 (not_le.2 this)
  · rw [not_le] at hr
    rw [max_eq_right hr.le, W.map_sub_eq_of_lt_right (by rw [map_mul, h_step_21851, mul_one, hz]; exact hr),
      map_mul, h_step_21851, mul_one]

theorem coeff_le_of_valuation_poly_lem_5 {K : Type} [Field K] (v : Valuation K Γ) (a : K[X]) (m : Γ) (hm : m ≠ 0)
    (ha : (a.support.sup fun n => v (a.coeff n)) = m) :
    ∃ d, v (a.coeff d) = m ∧ (∀ n, v (a.coeff n) ≤ m) ∧ ∀ n, d < n → v (a.coeff n) < m := by
  have hle : ∀ n, v (a.coeff n) ≤ m := by
    intro n
    by_cases h : a.coeff n = 0
    · rw [h, map_zero]; exact zero_le
    · rw [← ha]; exact Finset.le_sup (f := fun n => v (a.coeff n)) (mem_support_iff.2 h)
  have aux_sym_8036 : a.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sup_empty] at ha
    exact hm (ha.symm.trans rfl)
  obtain ⟨i, hi, h_step_51780⟩ := Finset.exists_mem_eq_sup a.support aux_sym_8036 (fun n => v (a.coeff n))
  have hS : (a.support.filter fun n => v (a.coeff n) = m).Nonempty :=
    ⟨i, Finset.mem_filter.2 ⟨hi, h_step_51780.symm.trans ha⟩⟩
  refine ⟨_, (Finset.mem_filter.1 (Finset.max'_mem _ hS)).2, hle, fun n hn => ?_⟩
  rcases (hle n).lt_or_eq with h | h
  · exact h
  · exfalso
    have aux_sym_1930 : a.coeff n ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact hm h.symm
    have hmem : n ∈ a.support.filter fun n => v (a.coeff n) = m :=
      Finset.mem_filter.2 ⟨mem_support_iff.2 aux_sym_1930, h⟩
    exact absurd (Finset.le_max' _ n hmem) (not_le.2 hn)

theorem coeff_lt_of_valuation_poly_lem_2 {K : Type} [Field K] (v : Valuation K Γ) (a b : K[X]) (aux_sym_9440 aux_sym_9404 : Γ)
    (aux_sym_10627 : aux_sym_9440 ≠ 0) (hmb : aux_sym_9404 ≠ 0) (aux_sym_572 aux_sym_3338 : ℕ) (aux_sym_4153 : v (a.coeff aux_sym_572) = aux_sym_9440)
    (aux_sym_2090 : ∀ n, v (a.coeff n) ≤ aux_sym_9440) (aux_sym_8664 : ∀ n, aux_sym_572 < n → v (a.coeff n) < aux_sym_9440)
    (hb1 : v (b.coeff aux_sym_3338) = aux_sym_9404) (hb2 : ∀ n, v (b.coeff n) ≤ aux_sym_9404)
    (h_step_52102 : ∀ n, aux_sym_3338 < n → v (b.coeff n) < aux_sym_9404) :
    (∀ k, aux_sym_572 + aux_sym_3338 < k → v ((a * b).coeff k) < aux_sym_9440 * aux_sym_9404) ∧ v ((a * b).coeff (aux_sym_572 + aux_sym_3338)) = aux_sym_9440 * aux_sym_9404 := by
  have h_step_41736 : ∀ i j, (aux_sym_572 < i ∨ aux_sym_3338 < j) → v (a.coeff i * b.coeff j) < aux_sym_9440 * aux_sym_9404 := by
    intro i j hij
    rw [map_mul]
    rcases hij with hi | hj
    · calc v (a.coeff i) * v (b.coeff j) ≤ v (a.coeff i) * aux_sym_9404 := mul_le_mul' le_rfl (hb2 j)
        _ < aux_sym_9440 * aux_sym_9404 := aux_lt_lem_374 (aux_sym_8664 i hi) hmb
    · calc v (a.coeff i) * v (b.coeff j) ≤ aux_sym_9440 * v (b.coeff j) := mul_le_mul' (aux_sym_2090 i) le_rfl
        _ = v (b.coeff j) * aux_sym_9440 := mul_comm _ _
        _ < aux_sym_9404 * aux_sym_9440 := aux_lt_lem_374 (h_step_52102 j hj) aux_sym_10627
        _ = aux_sym_9440 * aux_sym_9404 := mul_comm _ _
  constructor
  · intro k hk
    rw [coeff_mul]
    apply v.map_sum_lt (mul_ne_zero aux_sym_10627 hmb)
    rintro ⟨i, j⟩ hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    apply h_step_41736
    by_contra h
    push Not at h
    omega
  · rw [coeff_mul]
    have hmem : (aux_sym_572, aux_sym_3338) ∈ Finset.HasAntidiagonal.antidiagonal (aux_sym_572 + aux_sym_3338) :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
    rw [v.map_sum_eq_of_lt hmem, map_mul, aux_sym_4153, hb1]
    rintro ⟨i, j⟩ hij
    rw [Finset.mem_sdiff, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_singleton] at hij
    simp only at hij
    show v (a.coeff i * b.coeff j) < v (a.coeff aux_sym_572 * b.coeff aux_sym_3338)
    rw [map_mul v (a.coeff aux_sym_572), aux_sym_4153, hb1]
    apply h_step_41736
    rcases lt_trichotomy i aux_sym_572 with h | h | h
    · right; omega
    · exfalso; apply hij.2; rw [Prod.mk.injEq]; omega
    · left; exact h

theorem coeff_eq_of_valuation_poly_lem_2 {K : Type} [Field K] (v : Valuation K Γ) (α : K) (hα : v α ≤ 1)
    (a b : K[X]) (m : Γ) (hm : m ≠ 0) (ha : (a.support.sup fun n => v (a.coeff n)) = m)
    (hb : (b.support.sup fun n => v (b.coeff n)) = m) :
    ∃ k, v ((a * a - (C α * X + 1) * (a * b) - X ^ 3 * (b * b)).coeff k) = m * m := by
  obtain ⟨aux_sym_572, aux_sym_4153, aux_sym_2090, aux_sym_8664⟩ := coeff_le_of_valuation_poly_lem_5 v a m hm ha
  obtain ⟨aux_sym_3338, hb1, hb2, h_step_52102⟩ := coeff_le_of_valuation_poly_lem_5 v b m hm hb
  have hcf : ∀ j, (a * a - (C α * X + 1) * (a * b) - X ^ 3 * (b * b)).coeff (j + 3) =
      (a * a).coeff (j + 3) - (α * (a * b).coeff (j + 2) + (a * b).coeff (j + 3)) -
        (b * b).coeff j := by
    intro j
    rw [coeff_sub, coeff_sub, coeff_X_pow_mul,
      show (C α * X + 1) * (a * b) = C α * (X * (a * b)) + a * b by ring, coeff_add, coeff_C_mul,
      show j + 3 = (j + 2) + 1 from rfl, coeff_X_mul]
  have P := coeff_lt_of_valuation_poly_lem_2 v a a m m hm hm aux_sym_572 aux_sym_572 aux_sym_4153 aux_sym_2090 aux_sym_8664 aux_sym_4153 aux_sym_2090 aux_sym_8664
  have Q := coeff_lt_of_valuation_poly_lem_2 v a b m m hm hm aux_sym_572 aux_sym_3338 aux_sym_4153 aux_sym_2090 aux_sym_8664 hb1 hb2 h_step_52102
  have R := coeff_lt_of_valuation_poly_lem_2 v b b m m hm hm aux_sym_3338 aux_sym_3338 hb1 hb2 h_step_52102 hb1 hb2 h_step_52102
  rcases le_or_gt (aux_sym_3338 + 2) aux_sym_572 with h | h
  · obtain ⟨j, hj⟩ : ∃ j, aux_sym_572 + aux_sym_572 = j + 3 := ⟨aux_sym_572 + aux_sym_572 - 3, by omega⟩
    refine ⟨j + 3, ?_⟩
    rw [hcf]
    have t1 : v ((a * a).coeff (j + 3)) = m * m := by rw [← hj]; exact P.2
    have t2 : v ((a * b).coeff (j + 2)) < m * m := Q.1 _ (by omega)
    have aux_sym_9222 : v ((a * b).coeff (j + 3)) < m * m := Q.1 _ (by omega)
    have aux_sym_8421 : v ((b * b).coeff j) < m * m := R.1 _ (by omega)
    have aux_sym_9739 : v (α * (a * b).coeff (j + 2) + (a * b).coeff (j + 3)) < m * m :=
      v.map_add_lt (by rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hα) t2) aux_sym_9222
    have aux_sym_7625 : v ((a * a).coeff (j + 3) - (α * (a * b).coeff (j + 2) + (a * b).coeff (j + 3))) =
        m * m := by rw [v.map_sub_eq_of_lt_left (by rw [t1]; exact aux_sym_9739), t1]
    rw [v.map_sub_eq_of_lt_left (by rw [aux_sym_7625]; exact aux_sym_8421), aux_sym_7625]
  · refine ⟨aux_sym_3338 + aux_sym_3338 + 3, ?_⟩
    rw [hcf]
    have t1 : v ((a * a).coeff (aux_sym_3338 + aux_sym_3338 + 3)) < m * m := P.1 _ (by omega)
    have t2 : v ((a * b).coeff (aux_sym_3338 + aux_sym_3338 + 2)) < m * m := Q.1 _ (by omega)
    have aux_sym_9222 : v ((a * b).coeff (aux_sym_3338 + aux_sym_3338 + 3)) < m * m := Q.1 _ (by omega)
    have aux_sym_8421 : v ((b * b).coeff (aux_sym_3338 + aux_sym_3338)) = m * m := R.2
    have aux_sym_9739 : v (α * (a * b).coeff (aux_sym_3338 + aux_sym_3338 + 2) + (a * b).coeff (aux_sym_3338 + aux_sym_3338 + 3)) < m * m :=
      v.map_add_lt (by rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hα) t2) aux_sym_9222
    rw [v.map_sub_eq_of_lt_right (by rw [aux_sym_8421]; exact (v.map_sub _ _).trans_lt (max_lt t1 aux_sym_9739)), aux_sym_8421]

theorem aeval_eq_of_valuation_poly_lem {K F : Type} [Field K] [Field F] [Algebra K F] {W : Valuation F Γ}
    {x y : F} {α : K} (hG : valuationPolyAlgHomDef_4 (K := K) W x)
    (heq : y ^ 2 + algebraMap K F α * x * y + y = x ^ 3) (hα : W (algebraMap K F α) ≤ 1)
    (a b : K[X]) : W (aeval x a + aeval x b * y) = max (W (aeval x a)) (W (aeval x b)) := by
  have hx : W x = 1 := by simpa using alg_hom_eq_of_valuation_lem_11 hG 0
  have hαx : W (algebraMap K F α * x + 1) ≤ 1 :=
    W.map_add_le (by rw [map_mul, hx, mul_one]; exact hα) (by rw [map_one])
  have hy : W y = 1 := by
    have hfac : W y * W (y + (algebraMap K F α * x + 1)) = 1 := by
      rw [← map_mul, show y * (y + (algebraMap K F α * x + 1)) = x ^ 3 by linear_combination heq,
        map_pow, hx, one_pow]
    rcases lt_trichotomy (W y) 1 with h | h | h
    · exfalso
      have : W y * W (y + (algebraMap K F α * x + 1)) < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_right' (W.map_add_le h.le hαx)) h
      rw [hfac] at this
      exact lt_irrefl _ this
    · exact h
    · exfalso
      rw [W.map_add_eq_of_lt_left (lt_of_le_of_lt hαx h)] at hfac
      have h0 : W y ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
      have : 1 * W y < W y * W y := aux_lt_lem_374 h h0
      rw [one_mul, hfac] at this
      exact absurd (lt_trans h this) (lt_irrefl _)
  have h_step_19676 : W (aeval x b * y) = W (aeval x b) := by rw [map_mul, hy, mul_one]
  rcases lt_trichotomy (W (aeval x a)) (W (aeval x b)) with h | h | h
  · rw [W.map_add_eq_of_lt_right (by rw [h_step_19676]; exact h), h_step_19676, max_eq_right h.le]
  · rw [← h, max_self]
    apply le_antisymm (W.map_add_le le_rfl (by rw [h_step_19676, h]))
    by_contra hlt
    rw [not_le] at hlt
    by_cases hm : W (aeval x a) = 0
    · rw [hm] at hlt; exact not_lt_zero hlt
    have hy' : W (-(algebraMap K F α * x + 1) - y) ≤ 1 :=
      W.map_sub_le (by rw [W.map_neg]; exact hαx) hy.le
    have hN : (aeval x a + aeval x b * y) *
        (aeval x a + aeval x b * (-(algebraMap K F α * x + 1) - y)) =
        aeval x (a * a - (C α * X + 1) * (a * b) - X ^ 3 * (b * b)) := by
      simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one]
      linear_combination (-(aeval x b * aeval x b)) * heq
    have hA' : W (aeval x a + aeval x b * (-(algebraMap K F α * x + 1) - y)) ≤ W (aeval x a) :=
      W.map_add_le le_rfl (by rw [map_mul, ← h]; exact mul_le_of_le_one_right' hy')
    have h_step_28252 : W (aeval x (a * a - (C α * X + 1) * (a * b) - X ^ 3 * (b * b))) <
        W (aeval x a) * W (aeval x a) := by
      rw [← hN, map_mul]
      calc _ ≤ W (aeval x a + aeval x b * y) * W (aeval x a) := mul_le_mul' le_rfl hA'
        _ < W (aeval x a) * W (aeval x a) := aux_lt_lem_374 hlt hm
    obtain ⟨k, hk⟩ := coeff_eq_of_valuation_poly_lem_2 (W.comap (algebraMap K F)) α hα a b (W (aeval x a)) hm
      (by rw [hG a]; rfl) (by rw [h, hG b]; rfl)
    have := alg_hom_coeff_le_of_valuation_lem hG (a * a - (C α * X + 1) * (a * b) - X ^ 3 * (b * b)) k
    rw [← Valuation.comap_apply, hk] at this
    exact absurd h_step_28252 (not_lt.2 this)
  · rw [W.map_add_eq_of_lt_left (by rw [h_step_19676]; exact h), max_eq_left h.le]

theorem poly_aeval_ne_zero_of_valuation_lem_7 {K F : Type} [Field K] [Field F] [Algebra K F] (W : Valuation F Γ)
    {x y : F} {α : K} (hG : valuationPolyAlgHomDef_4 (K := K) W x)
    (heq : y ^ 2 + algebraMap K F α * x * y + y = x ^ 3) (hα : W (algebraMap K F α) ≤ 1)
    (hgen : K⟮x, y⟯ = ⊤) (g : F) :
    ∃ a b c : K[X], aeval x c ≠ 0 ∧ g = (aeval x a + aeval x b * y) / aeval x c := by
  have hg : g ∈ K⟮x, y⟯ := by rw [hgen]; exact IntermediateField.mem_top
  refine IntermediateField.adjoin_induction K
    (p := fun g _ => ∃ a b c : K[X], aeval x c ≠ 0 ∧ g = (aeval x a + aeval x b * y) / aeval x c)
    ?_ ?_ ?_ ?_ ?_ hg
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨X, 0, 1, by simp, by simp⟩
    · exact ⟨0, 1, 1, by simp, by simp⟩
  · intro t
    exact ⟨C t, 0, 1, by simp, by simp⟩
  · rintro _ _ _ _ ⟨a1, aux_sym_8407, c1, hc1, rfl⟩ ⟨a2, aux_sym_6691, c2, aux_sym_514, rfl⟩
    refine ⟨a1 * c2 + a2 * c1, aux_sym_8407 * c2 + aux_sym_6691 * c1, c1 * c2,
      by rw [map_mul]; exact mul_ne_zero hc1 aux_sym_514, ?_⟩
    rw [div_add_div _ _ hc1 aux_sym_514]
    simp only [map_add, map_mul]
    ring
  · rintro _ _ ⟨a, b, c, hc, rfl⟩
    by_cases h0 : aeval x a + aeval x b * y = 0
    · exact ⟨0, 0, 1, by simp, by rw [h0, zero_div, inv_zero]; simp⟩
    have heq' : (-(algebraMap K F α * x + 1) - y) ^ 2 +
        algebraMap K F α * x * (-(algebraMap K F α * x + 1) - y) +
        (-(algebraMap K F α * x + 1) - y) = x ^ 3 := by linear_combination heq
    have aux_sym_8036 : aeval x a + aeval x b * (-(algebraMap K F α * x + 1) - y) ≠ 0 := by
      intro h'
      have hc := aeval_eq_of_valuation_poly_lem hG heq' hα a b
      rw [h', map_zero] at hc
      have hA : aeval x a = 0 := (W.zero_iff).1 (le_antisymm (hc ▸ le_max_left _ _) zero_le)
      have hB : aeval x b = 0 := (W.zero_iff).1 (le_antisymm (hc ▸ le_max_right _ _) zero_le)
      apply h0
      rw [hA, hB, zero_mul, add_zero]
    have hN : (aeval x a + aeval x b * y) *
        (aeval x a + aeval x b * (-(algebraMap K F α * x + 1) - y)) =
        aeval x (a * a - (C α * X + 1) * (a * b) - X ^ 3 * (b * b)) := by
      simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one]
      linear_combination (-(aeval x b * aeval x b)) * heq
    refine ⟨c * a - c * b * (C α * X + 1), -(c * b),
      a * a - (C α * X + 1) * (a * b) - X ^ 3 * (b * b),
      by rw [← hN]; exact mul_ne_zero h0 aux_sym_8036, ?_⟩
    rw [← hN, inv_div]
    rw [div_eq_div_iff h0 (mul_ne_zero h0 aux_sym_8036)]
    simp only [map_sub, map_add, map_mul, map_neg, aeval_X, aeval_C, map_one]
    ring
  · rintro _ _ _ _ ⟨a1, aux_sym_8407, c1, hc1, rfl⟩ ⟨a2, aux_sym_6691, c2, aux_sym_514, rfl⟩
    refine ⟨a1 * a2 + aux_sym_8407 * aux_sym_6691 * X ^ 3, a1 * aux_sym_6691 + a2 * aux_sym_8407 - aux_sym_8407 * aux_sym_6691 * (C α * X + 1), c1 * c2,
      by rw [map_mul]; exact mul_ne_zero hc1 aux_sym_514, ?_⟩
    rw [div_mul_div_comm]
    congr 1
    · simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one]
      linear_combination (aeval x aux_sym_8407 * aeval x aux_sym_6691) * heq
    · rw [map_mul]

theorem alg_hom_le_of_valuation_prime_lem_9 (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ)
    (h : ∀ t : PadicAlgCl p, aux_sym_6360 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (t : PadicAlgCl p) (ht : ‖t‖ ≤ 1) : aux_sym_2442 w (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
  rw [eq_of_valuation_lem_324]
  by_cases h0 : t = 0
  · simp [h0]
  have aux_sym_8036 : w (algebraMap (PadicAlgCl p) F t) ≠ 0 := by simp [h0]
  have hl := h t
  induction hγ : w (algebraMap (PadicAlgCl p) F t) using WithZero.recZeroCoe with
  | zero => exact absurd hγ aux_sym_8036
  | coe m =>
    rw [hγ] at hl
    simp only [aux_sym_6360, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl
    rw [aux_eq_lem_1174, show (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
      Prod.Lex.toLex_le_toLex]
    have : Real.log ‖t‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) ht
    rcases this.lt_or_eq with h1 | h1
    · exact Or.inl (by rw [hl]; exact h1)
    · exact Or.inr ⟨by rw [hl]; exact h1, le_rfl⟩

theorem alg_hom_eq_of_valuation_prime_lem_13 (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w w' : Valuation F Γ)
    (h : ∀ t : PadicAlgCl p, aux_sym_6360 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (h' : ∀ t : PadicAlgCl p, aux_sym_6360 (w' (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (t : PadicAlgCl p) :
    aux_sym_2442 w (algebraMap (PadicAlgCl p) F t) = aux_sym_2442 w' (algebraMap (PadicAlgCl p) F t) := by
  rw [eq_of_valuation_lem_324, eq_of_valuation_lem_324]
  exact aux_eq_lem_15323 (by simp) (by rw [h t, h' t])

theorem eq_of_valuation_derivation_lem_17 (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (hl : normDef_18 p l) (hD : aux_decl_799 D α x y) (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (hF : aux_decl_37 D)
    (hE : ∀ i : aux_sym_3628 α, AuxNs454 (aux_sym_364 x y i) (0 : PadicAlgCl p) (aux_sym_3138 x y i) (aux_sym_2595 i))
    (H : ∀ i : aux_sym_3628 α, AuxStruct121 l D (aux_sym_364 x y i) (0 : PadicAlgCl p)) (hH : ∀ i : aux_sym_3628 α, (H i).toAuxStruct28.AuxNs1035 (aux_sym_3138 x y i))
    (hP : ∀ i : aux_sym_3628 α, AuxNs3358 (aux_sym_364 x y i) (0 : PadicAlgCl p) (aux_sym_3138 x y i))
    (w : aux_sym_3628 α → Valuation F Γ) (hw : ∀ i : aux_sym_3628 α, (H i).Germ true (w i)) (hwa : ∀ i : aux_sym_3628 α, aux_sym_49 p (w i) ((H i).δ 0))
    (hwv : ∀ (i : aux_sym_3628 α) g, ∃ t : PadicAlgCl p, aux_sym_6360 (w i g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0))
    (hwr : ∀ (i : aux_sym_3628 α) g, w i g ≤ 1 → ∃ t : PadicAlgCl p, w i (g - algebraMap (PadicAlgCl p) F t) < 1) :
    ∀ i j g, aux_sym_6360 (w i g) = aux_sym_6360 (w j g) := by
  intro i j g
  have h_step_266 := fun i : aux_sym_3628 α => alg_hom_norm_eq_zero_of_valuation_lem_2 p F D l (aux_sym_364 x y i) (aux_sym_3138 x y i) (aux_sym_2595 i) (hE i) (H i)
    (hH i) (w i) (hw i)
  have hcst : ∀ i t, aux_sym_6360 (w i (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ :=
    fun i t => ((h_step_266 i).1 t).1
  have h_step_10758 : ∀ i, aux_sym_2442 (w i) (algebraMap (PadicAlgCl p) F α) ≤ 1 :=
    fun i => alg_hom_le_of_valuation_prime_lem_9 p (w i) (hcst i) α h1
  have hy0 : y ≠ 0 := (finrank_ne_zero_of_derivation_prime_lem p F D α x y hD).1
  have h_step_48548 : ∀ i : aux_sym_3628 α, valuationPolyAlgHomDef_4 (K := PadicAlgCl p) (aux_sym_2442 (w i)) x := by
    rintro (_ | q)
    · have hG : valuationPolyAlgHomDef_4 (K := PadicAlgCl p) (aux_sym_2442 (w none)) (x / y) := (h_step_266 none).2.1
      have hη : aux_sym_2442 (w none) y⁻¹ ≤ 1 := by
        refine (h_step_266 none).2.2 (aux_sym_3138 x y (none : aux_sym_3628 α))
          ⟨MvPolynomial.X 2, 1, fun m => ?_, fun m => ?_, by simp, by simp [aux_sym_3138]⟩
        · rw [MvPolynomial.coeff_X']; split_ifs <;> simp
        · rw [MvPolynomial.coeff_one]; split_ifs <;> simp
      exact of_valuation_alg_hom_lem_14 hG (alg_hom_eq_of_valuation_lem_23 hy0 hG hη hD.eq (h_step_10758 none))
    · have hG := (h_step_266 (some q)).2.1
      by_cases hq : ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1
      · have e : aux_sym_364 x y (some q : aux_sym_3628 α) = x - algebraMap (PadicAlgCl p) F (rep q).1 := by
          simp [aux_sym_364, hq]
        rw [e] at hG
        refine of_valuation_alg_hom_lem_14 hG (fun r => ?_)
        have := alg_hom_eq_of_valuation_lem_4 hG (rep q).1
          (alg_hom_le_of_valuation_prime_lem_9 p (w (some q)) (hcst _) _ q.out.2.2.1) r
        rwa [sub_add_cancel] at this
      · have e : aux_sym_364 x y (some q : aux_sym_3628 α) = y - algebraMap (PadicAlgCl p) F (rep q).2 := by
          simp [aux_sym_364, hq]
        rw [e] at hG
        have h_step_17485 : valuationPolyAlgHomDef_4 (K := PadicAlgCl p) (aux_sym_2442 (w (some q))) y := by
          refine of_valuation_alg_hom_lem_14 hG (fun r => ?_)
          have := alg_hom_eq_of_valuation_lem_4 hG (rep q).2
            (alg_hom_le_of_valuation_prime_lem_9 p (w (some q)) (hcst _) _ q.out.2.2.2) r
          rwa [sub_add_cancel] at this
        exact of_valuation_alg_hom_lem_14 h_step_17485 (alg_hom_eq_of_valuation_lem_10 h_step_17485 hD.eq (h_step_10758 _))
  obtain ⟨a, b, c, hc, rfl⟩ :=
    poly_aeval_ne_zero_of_valuation_lem_7 (aux_sym_2442 (w none)) (h_step_48548 none) hD.eq (h_step_10758 none) hD.gen g
  have hP : ∀ (k : aux_sym_3628 α) (P : (PadicAlgCl p)[X]),
      aux_sym_2442 (w k) (aeval x P) = aux_sym_2442 (w none) (aeval x P) := by
    intro k P
    rw [h_step_48548 k P, h_step_48548 none P]
    exact Finset.sup_congr rfl
      (fun n _ => alg_hom_eq_of_valuation_prime_lem_13 p (w k) (w none) (hcst k) (hcst none) _)
  rw [← eq_of_valuation_lem_455 (w i), ← eq_of_valuation_lem_455 (w j), Valuation.map_div, Valuation.map_div,
    aeval_eq_of_valuation_poly_lem (h_step_48548 i) hD.eq (h_step_10758 i), aeval_eq_of_valuation_poly_lem (h_step_48548 j) hD.eq (h_step_10758 j),
    hP i a, hP i b, hP i c, hP j a, hP j b, hP j c]

theorem sum_ne_zero_lem_11 {I A : Type} (S : Set A) (f : I → ℤ) (e : I → A → ℤ)
    (hloc : ∀ i, {a | a ∈ S ∧ e i a ≠ 0}.Finite ∧ f i = ∑ᶠ (a : A) (_ : a ∈ S), e i a)
    (h_step_7106 : {q : I × A | q.2 ∈ S ∧ e q.1 q.2 ≠ 0}.Finite ∧
      ∑ᶠ (q : I × A) (_ : q.2 ∈ S), e q.1 q.2 = 0) :
    {i | f i ≠ 0}.Finite ∧ ∑ᶠ i, f i = 0 := by
  set E : I × A → ℤ := fun q => if q.2 ∈ S then e q.1 q.2 else 0 with hE
  have hsupp : Function.support E = {q : I × A | q.2 ∈ S ∧ e q.1 q.2 ≠ 0} := by
    ext q
    simp only [Function.mem_support, hE, Set.mem_ofPred_eq]
    split_ifs with h <;> simp [h]
  have hfin : (Function.support E).Finite := by rw [hsupp]; exact h_step_7106.1
  have hf : ∀ i, f i = ∑ᶠ a, E (i, a) := by
    intro i
    rw [(hloc i).2]
    refine finsum_congr fun a => ?_
    rw [finsum_eq_if]
  constructor
  · refine (hfin.image Prod.fst).subset fun i hi => ?_
    have aux_sym_8036 : ∑ᶠ a, E (i, a) ≠ 0 := by rw [← hf i]; exact hi
    by_contra hno
    apply aux_sym_8036
    refine finsum_eq_zero_of_forall_eq_zero fun a => ?_
    by_contra ha
    exact hno ⟨(i, a), ha, rfl⟩
  · have h1 : ∑ᶠ i, f i = ∑ᶠ (i : I) (a : A), E (i, a) := finsum_congr hf
    rw [h1, ← finsum_curry E hfin]
    rw [← h_step_7106.2]
    refine finsum_congr fun q => ?_
    rw [finsum_eq_if]

theorem sum_ne_zero_of_valuation_derivation_lem_4 (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p)
    (x y : F) (H : ∀ i : aux_sym_3628 α, AuxStruct121 l D (aux_sym_364 x y i) (0 : PadicAlgCl p))
    (w : aux_sym_3628 α → Valuation F Γ)
    (hloc : ∀ (i : aux_sym_3628 α) (g : F), g ≠ 0 →
      {a : PadicAlgCl p | AuxStruct101 (0 : PadicAlgCl p) a ∧ aux_sym_9748 ((H i).u a g) ≠ 0}.Finite ∧
        aux_sym_9748 (w i g) = ∑ᶠ (a : PadicAlgCl p) (_ : AuxStruct101 (0 : PadicAlgCl p) a), aux_sym_9748 ((H i).u a g))
    (h_step_7106 : ∀ g : F, g ≠ 0 →
      {q : aux_sym_3628 α × PadicAlgCl p | AuxStruct101 (0 : PadicAlgCl p) q.2 ∧ aux_sym_9748 ((H q.1).u q.2 g) ≠ 0}.Finite ∧
        ∑ᶠ (q : aux_sym_3628 α × PadicAlgCl p) (_ : AuxStruct101 (0 : PadicAlgCl p) q.2), aux_sym_9748 ((H q.1).u q.2 g) = 0) :
    ∀ g, {i | aux_sym_9748 (w i g) ≠ 0}.Finite ∧ ∑ᶠ i, aux_sym_9748 (w i g) = 0 := by
  intro g
  by_cases hg : g = 0
  · subst hg
    have h0 : aux_sym_9748 (0 : Γ) = 0 := by simp [aux_sym_9748]
    simp [h0]
  · exact sum_ne_zero_lem_11 {a : PadicAlgCl p | AuxStruct101 (0 : PadicAlgCl p) a} (fun i => aux_sym_9748 (w i g))
      (fun i a => aux_sym_9748 ((H i).u a g)) (fun i => hloc i g hg) (h_step_7106 g hg)

theorem aux_sym_7557 : aux_sym_6360 (1 : Γ) = 0 ∧ aux_sym_9748 (1 : Γ) = 0 := by
  show aux_sym_6360 (((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ)))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = 0 ∧
    aux_sym_9748 (((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ)))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = 0
  simp [aux_sym_6360, aux_sym_9748]

theorem aux_eq_lem_2342 {γ : Γ} (h0 : γ ≠ 0) (hl : aux_sym_6360 γ = 0) (ho : aux_sym_9748 γ = 0) : γ = 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_eq_zero] at hl ho
    have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    have h2 : (m : Γ) = ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd m)).1,
      (ofLex (Multiplicative.toAdd m)).2)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    rw [h1, h2, hl, ho]

theorem aux_lt_lem_1195 {γ : Γ} (hl : aux_sym_6360 γ = 0) (ho : 0 < aux_sym_9748 γ) : γ < 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact zero_lt_one
  | coe m =>
    simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
    have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    have h2 : (m : Γ) = ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd m)).1,
      (ofLex (Multiplicative.toAdd m)).2)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    rw [h1, h2, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨hl, by omega⟩

theorem aux_le_lem_4335 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : aux_sym_6360 a ≤ aux_sym_6360 b := by
  induction a using WithZero.recZeroCoe with
  | zero => exact absurd rfl ha
  | coe m =>
    induction b using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe n =>
      simp only [aux_sym_6360, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
      have h' : Multiplicative.toAdd m ≤ Multiplicative.toAdd n := WithZero.coe_le_coe.1 h
      rcases Prod.Lex.le_iff.1 h' with h1 | ⟨h1, _⟩
      · exact h1.le
      · exact h1.le

theorem aux_eq_lem_10865 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    aux_sym_6360 (a * b) = aux_sym_6360 a + aux_sym_6360 b ∧ aux_sym_9748 (a * b) = aux_sym_9748 a + aux_sym_9748 b := by
  induction a using WithZero.recZeroCoe with
  | zero => exact absurd rfl ha
  | coe m =>
    induction b using WithZero.recZeroCoe with
    | zero => exact absurd rfl hb
    | coe n =>
      rw [← WithZero.coe_mul]
      simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_mul,
        ofLex_add, Prod.fst_add, Prod.snd_add]
      constructor <;> first | trivial | ring | simp | (simp; ring)

theorem aux_eq_lem_5639 (a : Γ) : aux_sym_6360 a⁻¹ = -aux_sym_6360 a ∧ aux_sym_9748 a⁻¹ = -aux_sym_9748 a := by
  induction a using WithZero.recZeroCoe with
  | zero => simp [aux_sym_6360, aux_sym_9748]
  | coe m =>
    rw [← WithZero.coe_inv]
    simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_inv,
      ofLex_neg, Prod.fst_neg, Prod.snd_neg]
    constructor <;> first | trivial | rfl | ring | simp

theorem sum_prod_ne_zero_of_multiset_lem (s : Multiset Γ) (hs : ∀ γ ∈ s, γ ≠ 0) :
    s.prod ≠ 0 ∧ aux_sym_6360 s.prod = (s.map aux_sym_6360).sum ∧ aux_sym_9748 s.prod = (s.map aux_sym_9748).sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using aux_sym_7557
  | cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    obtain ⟨h0, h1, h2⟩ := ih fun γ hγ => hs γ (Multiset.mem_cons_of_mem hγ)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.sum_cons]
    obtain ⟨e1, e2⟩ := aux_eq_lem_10865 ha h0
    exact ⟨mul_ne_zero ha h0, by rw [e1, h1], by rw [e2, h2]⟩

theorem alg_hom_aeval_eq_of_valuation_lem_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (z : F) (P : (PadicAlgCl p)[X]) :
    v (aeval z P) = v (algebraMap (PadicAlgCl p) F P.leadingCoeff) *
      (P.roots.map fun r => v (z - algebraMap (PadicAlgCl p) F r)).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))]
  rw [map_mul, aeval_C, map_mul, map_multiset_prod, map_multiset_prod, Multiset.map_map,
    Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun r _ => ?_
  simp

theorem sum_eq_of_multiset_lem_2 {K : Type} [DecidableEq K] (a : K) (s : Multiset K) :
    (s.map fun r => if r = a then (1 : ℤ) else 0).sum = (s.count a : ℤ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases h : b = a
    · subst h; simp; ring
    · simp [h, Ne.symm h]

theorem alg_hom_eq_of_valuation_prime_lem_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : aux_sym_9762 (PadicAlgCl p) u)
    {c : PadicAlgCl p} (hc : c ≠ 0) : u (algebraMap (PadicAlgCl p) F c) = 1 :=
  aux_eq_lem_2342 ((Valuation.ne_zero_iff u).2 ((_root_.map_ne_zero _).2 hc)) (hu.1 _)
    (hu.2 c)

theorem alg_hom_ne_zero_of_valuation_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : aux_sym_9762 (PadicAlgCl p) u) (z : F)
    (a : PadicAlgCl p) (ha : aux_sym_9748 (u (z - algebraMap (PadicAlgCl p) F a)) = 1) (r : PadicAlgCl p) :
    u (z - algebraMap (PadicAlgCl p) F r) ≠ 0 ∧
      aux_sym_9748 (u (z - algebraMap (PadicAlgCl p) F r)) = if r = a then 1 else 0 := by
  by_cases hr : r = a
  · subst hr
    refine ⟨fun h => ?_, by simp [ha]⟩
    rw [h] at ha
    simp [aux_sym_9748] at ha
  · have hc := alg_hom_eq_of_valuation_prime_lem_5 hu (sub_ne_zero.2 (Ne.symm hr))
    have hlt : u (z - algebraMap (PadicAlgCl p) F a) < u (algebraMap (PadicAlgCl p) F (a - r)) := by
      rw [hc]
      exact aux_lt_lem_1195 (hu.1 _) (by rw [ha]; norm_num)
    have he : z - algebraMap (PadicAlgCl p) F r =
        (z - algebraMap (PadicAlgCl p) F a) + algebraMap (PadicAlgCl p) F (a - r) := by
      rw [map_sub]; ring
    rw [he, Valuation.map_add_eq_of_lt_right _ hlt, hc]
    simp [hr, aux_sym_7557.2]

theorem aeval_ne_zero_of_valuation_alg_hom_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : aux_sym_9762 (PadicAlgCl p) u) (z : F)
    (a : PadicAlgCl p) (ha : aux_sym_9748 (u (z - algebraMap (PadicAlgCl p) F a)) = 1)
    (P : (PadicAlgCl p)[X]) (hP : P ≠ 0) :
    u (aeval z P) ≠ 0 ∧ aux_sym_9748 (u (aeval z P)) = (P.roots.count a : ℤ) := by
  rw [alg_hom_aeval_eq_of_valuation_lem_3]
  have hc : u (algebraMap (PadicAlgCl p) F P.leadingCoeff) ≠ 0 :=
    (Valuation.ne_zero_iff u).2 ((_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 hP))
  have hm := sum_prod_ne_zero_of_multiset_lem (P.roots.map fun r => u (z - algebraMap (PadicAlgCl p) F r))
    (by
      intro γ hγ
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.1 hγ
      exact (alg_hom_ne_zero_of_valuation_prime_lem hu z a ha r).1)
  obtain ⟨_, e2⟩ := aux_eq_lem_10865 hc hm.1
  refine ⟨mul_ne_zero hc hm.1, ?_⟩
  rw [e2, hm.2.2, hu.2, zero_add, Multiset.map_map, ← sum_eq_of_multiset_lem_2]
  congr 1
  exact Multiset.map_congr rfl fun r _ => (alg_hom_ne_zero_of_valuation_prime_lem hu z a ha r).2

theorem alg_hom_norm_ne_zero_of_derivation_lem_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : AuxStruct28 D z (0 : PadicAlgCl p)) (ρ : PadicAlgCl p) (hρ : ρ ≠ 0) (h_step_36804 : ‖ρ‖ < 1)
    (r : PadicAlgCl p) :
    H.v 0 ρ (z - algebraMap (PadicAlgCl p) F r) ≠ 0 ∧
      aux_sym_6360 (H.v 0 ρ (z - algebraMap (PadicAlgCl p) F r)) = Real.log (max ‖ρ‖ ‖r‖) := by
  have hA : aux_sym_7570 (0 : PadicAlgCl p) 0 ρ := ⟨Or.inr rfl, hρ, h_step_36804, by simpa [norm_pos_iff] using hρ⟩
  have hg := H.aux_sym_3533 0 ρ hA (C ρ * X - C r)
  have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).2 hρ
  have hl : aeval ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap (PadicAlgCl p) F ρ)
      (C ρ * X - C r) = z - algebraMap (PadicAlgCl p) F r := by
    simp only [map_sub, map_mul, aeval_C, aeval_X, map_zero, sub_zero]
    rw [mul_div_cancel₀ _ hι]
  rw [hl] at hg
  have aux_sym_8921 : (C ρ * X - C r).natDegree < 2 := by
    have : (C ρ * X - C r).natDegree ≤ 1 := by compute_degree
    omega
  have hsup : (C ρ * X - C r).support.sup
      (fun n => H.v 0 ρ (algebraMap (PadicAlgCl p) F ((C ρ * X - C r).coeff n))) =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (-r)) ⊔ H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro n hn
      have hn2 := Finset.mem_range.1 (supp_subset_range aux_sym_8921 hn)
      interval_cases n <;> simp
    · apply sup_le
      · by_cases hr : r = 0
        · simp [hr]
        · have h0 : (0 : ℕ) ∈ (C ρ * X - C r).support := by
            rw [Polynomial.mem_support_iff]; simp [hr]
          have := Finset.le_sup
            (f := fun n => H.v 0 ρ (algebraMap (PadicAlgCl p) F ((C ρ * X - C r).coeff n))) h0
          simpa using this
      · have h1 : (1 : ℕ) ∈ (C ρ * X - C r).support := by
          rw [Polynomial.mem_support_iff]; simp [hρ]
        have := Finset.le_sup
          (f := fun n => H.v 0 ρ (algebraMap (PadicAlgCl p) F ((C ρ * X - C r).coeff n))) h1
        simpa using this
  rw [hsup] at hg
  rw [hg]
  have h_step_25268 : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 hι
  have h_step_4685 : 0 < ‖ρ‖ := norm_pos_iff.2 hρ
  refine ⟨ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h_step_25268) le_sup_right), ?_⟩
  by_cases hr : r = 0
  · subst hr
    simp [H.norm]
  · have h_step_54435 : 0 < ‖r‖ := norm_pos_iff.2 hr
    have h_step_714 : H.v 0 ρ (algebraMap (PadicAlgCl p) F (-r)) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 (neg_ne_zero.2 hr))
    rcases le_total (H.v 0 ρ (algebraMap (PadicAlgCl p) F (-r)))
      (H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ)) with h | h
    · rw [sup_eq_right.2 h, H.norm]
      have h' := aux_le_lem_4335 h_step_714 h
      rw [H.norm, H.norm, norm_neg] at h'
      rw [max_eq_left ((Real.log_le_log_iff h_step_54435 h_step_4685).1 h')]
    · rw [sup_eq_left.2 h, H.norm, norm_neg]
      have h' := aux_le_lem_4335 h_step_25268 h
      rw [H.norm, H.norm, norm_neg] at h'
      rw [max_eq_right ((Real.log_le_log_iff h_step_4685 h_step_54435).1 h')]

theorem norm_log_ne_zero_of_derivation_lem_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : AuxStruct28 D z (0 : PadicAlgCl p)) (ρ : PadicAlgCl p) (hρ : ρ ≠ 0) (h_step_36804 : ‖ρ‖ < 1)
    (P : (PadicAlgCl p)[X]) (hP : P ≠ 0) :
    H.v 0 ρ (aeval z P) ≠ 0 ∧ aux_sym_6360 (H.v 0 ρ (aeval z P)) =
      Real.log ‖P.leadingCoeff‖ + (P.roots.map fun r => Real.log (max ‖ρ‖ ‖r‖)).sum := by
  rw [alg_hom_aeval_eq_of_valuation_lem_3]
  have hc : H.v 0 ρ (algebraMap (PadicAlgCl p) F P.leadingCoeff) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 hP))
  have hm := sum_prod_ne_zero_of_multiset_lem
    (P.roots.map fun r => H.v 0 ρ (z - algebraMap (PadicAlgCl p) F r))
    (by
      intro γ hγ
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.1 hγ
      exact (alg_hom_norm_ne_zero_of_derivation_lem_4 H ρ hρ h_step_36804 r).1)
  obtain ⟨e1, _⟩ := aux_eq_lem_10865 hc hm.1
  refine ⟨mul_ne_zero hc hm.1, ?_⟩
  rw [e1, hm.2.1, H.norm, Multiset.map_map]
  congr 2
  exact Multiset.map_congr rfl fun r _ => (alg_hom_norm_ne_zero_of_derivation_lem_4 H ρ hρ h_step_36804 r).2

theorem norm_log_lt_of_multiset_lem {K : Type} [NormedField K] (s : Multiset K) (R : ℝ) (hR1 : R < 1)
    (hs : ∀ r ∈ s, ‖r‖ < 1 → ‖r‖ < R) :
    (s.map fun r => Real.log (max R ‖r‖)).sum =
      ((s.filter fun r => ‖r‖ < 1).card : ℝ) * Real.log R +
        ((s.filter fun r => ¬ ‖r‖ < 1).map fun r => Real.log ‖r‖).sum := by
  conv_lhs => rw [← Multiset.filter_add_not (fun r => ‖r‖ < 1) s]
  rw [Multiset.map_add, Multiset.sum_add]
  congr 1
  · rw [Multiset.map_congr rfl (g := fun _ => Real.log R) (fun r hr => by
        have h := Multiset.mem_filter.1 hr
        rw [max_eq_left (hs r h.1 h.2).le])]
    rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
  · refine congrArg Multiset.sum (Multiset.map_congr rfl fun r hr => ?_)
    have h := Multiset.mem_filter.1 hr
    rw [max_eq_right (by linarith [not_lt.1 h.2])]

theorem norm_le_of_multiset_lem_2 {K : Type} [NormedField K] (s : Multiset K) :
    ∃ t : ℝ, t < 1 ∧ ∀ r ∈ s, ‖r‖ < 1 → ‖r‖ ≤ t := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by norm_num, by simp⟩
  | cons b s ih =>
    obtain ⟨t, ht, aux_sym_1270⟩ := ih
    by_cases hb : ‖b‖ < 1
    · refine ⟨max t ‖b‖, max_lt ht hb, fun r hr hr1 => ?_⟩
      rcases Multiset.mem_cons.1 hr with rfl | hr
      · exact le_max_right _ _
      · exact (aux_sym_1270 r hr hr1).trans (le_max_left _ _)
    · refine ⟨t, ht, fun r hr hr1 => ?_⟩
      rcases Multiset.mem_cons.1 hr with rfl | hr
      · exact absurd hr1 hb
      · exact aux_sym_1270 r hr hr1

theorem norm_ne_zero_of_prime_lem_3 (p : ℕ) [Fact p.Prime] (t : ℝ) (ht : t < 1) :
    ∃ ρ₁ ρ₂ : PadicAlgCl p, ρ₁ ≠ 0 ∧ ρ₂ ≠ 0 ∧ t < ‖ρ₁‖ ∧ ‖ρ₁‖ < ‖ρ₂‖ ∧ ‖ρ₂‖ < 1 := by
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := by
    have := PadicAlgCl.norm_extends p (p : ℚ_[p])
    rw [map_natCast] at this
    rw [this]; exact Padic.norm_p_lt_one
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpos : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.2 hp0
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (max_lt ht (by norm_num : (0 : ℝ) < 1))
  have aux_sym_1930 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, pow_zero] at hn; linarith
    · exact h
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) aux_sym_1930
  have h_step_54782 : ‖ρ‖ ^ n = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hρ]
  have h_step_22640 : ρ ≠ 0 := by
    rintro rfl; rw [zero_pow aux_sym_1930.ne'] at hρ; exact hp0 hρ.symm
  have h_step_4685 : 0 < ‖ρ‖ := norm_pos_iff.2 h_step_22640
  have h_step_36804 : ‖ρ‖ < 1 := by
    by_contra h
    have : 1 ≤ ‖ρ‖ ^ n := one_le_pow₀ (not_lt.1 h)
    linarith
  have h_step_34418 : max t 0 < ‖ρ‖ := by
    by_contra h
    have : ‖ρ‖ ^ n ≤ (max t 0) ^ n := pow_le_pow_left₀ h_step_4685.le (not_lt.1 h) n
    linarith
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq ρ (by norm_num : 0 < 2)
  have h_step_11397 : ‖σ‖ ^ 2 = ‖ρ‖ := by rw [← norm_pow, hσ]
  have h_step_41279 : σ ≠ 0 := by
    rintro rfl; rw [zero_pow (by norm_num)] at hσ; exact h_step_22640 hσ.symm
  have h_step_19439 : 0 < ‖σ‖ := norm_pos_iff.2 h_step_41279
  have hσ1 : ‖σ‖ < 1 := by nlinarith
  refine ⟨ρ, σ, h_step_22640, h_step_41279, lt_of_le_of_lt (le_max_left _ _) h_step_34418, by nlinarith, hσ1⟩

theorem card_sum_eq_of_multiset_lem {K : Type} (s : Multiset K) : ∑ᶠ a, (s.count a : ℤ) = s.card := by
  rw [finsum_eq_sum_of_support_subset _ (s := s.toFinset) (by
    intro a ha
    rw [Function.mem_support, Nat.cast_ne_zero, Multiset.count_ne_zero] at ha
    exact Multiset.mem_toFinset.2 ha)]
  rw [← Nat.cast_sum, Multiset.toFinset_sum_count_eq]

theorem sum_ne_zero_of_valuation_derivation_lem_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z : F}
    (H : AuxStruct121 l D z (0 : PadicAlgCl p)) (w : Valuation F Γ) (hw : H.Germ true w) (g : F)
    (hg : g ≠ 0) :
    {a : PadicAlgCl p | AuxStruct101 (0 : PadicAlgCl p) a ∧ aux_sym_9748 (H.u a g) ≠ 0}.Finite ∧
      aux_sym_9748 (w g) = ∑ᶠ (a : PadicAlgCl p) (_ : AuxStruct101 (0 : PadicAlgCl p) a), aux_sym_9748 (H.u a g) := by
  obtain ⟨P, Q, aux_sym_6589, hu⟩ := H.split g hg
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := by
    have := PadicAlgCl.norm_extends p (p : ℚ_[p])
    rw [map_natCast] at this
    rw [this]; exact Padic.norm_p_lt_one
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h_step_37854 : aux_sym_7570 (0 : PadicAlgCl p) 0 (p : PadicAlgCl p) :=
    ⟨Or.inr rfl, hp0, hp1, by simpa [norm_pos_iff] using hp0⟩
  have hPz : aeval z P ≠ 0 := by
    intro h0
    have h := aux_sym_6589 0 _ h_step_37854
    rw [h0] at h
    simp at h
  have hQz : aeval z Q ≠ 0 := by
    intro h0
    have h := aux_sym_6589 0 _ h_step_37854
    rw [h0] at h
    simp at h
  have hP : P ≠ 0 := fun h => hPz (by simp [h])
  have hQ : Q ≠ 0 := fun h => hQz (by simp [h])
  have hgk : g = g * aeval z Q / aeval z P * aeval z P * (aeval z Q)⁻¹ := by
    field_simp
  have h_step_26621 : ∀ a, AuxStruct101 (0 : PadicAlgCl p) a →
      aux_sym_9748 (H.u a g) = (P.roots.count a : ℤ) - Q.roots.count a := by
    intro a ha
    obtain ⟨aux_sym_7039, hz⟩ := H.place a ha
    obtain ⟨t, ht, hut⟩ := hu a ha
    have h1t : (1 + t) ≠ 0 := by
      intro h
      have : t = -1 := by linear_combination h
      rw [this, norm_neg, norm_one] at ht
      exact lt_irrefl _ ht
    have hc := alg_hom_eq_of_valuation_prime_lem_5 aux_sym_7039 h1t
    have aux_sym_6640 : H.u a (g * aeval z Q / aeval z P) = 1 := by
      have he : g * aeval z Q / aeval z P = algebraMap (PadicAlgCl p) F (1 + t) +
          (g * aeval z Q / aeval z P - 1 - algebraMap (PadicAlgCl p) F t) := by
        rw [map_add, map_one]; ring
      rw [he, Valuation.map_add_eq_of_lt_left _ (by rw [hc]; exact hut), hc]
    obtain ⟨h_step_43576, h_step_24241⟩ := aeval_ne_zero_of_valuation_alg_hom_lem aux_sym_7039 z a hz P hP
    obtain ⟨h_step_22423, h_step_3913⟩ := aeval_ne_zero_of_valuation_alg_hom_lem aux_sym_7039 z a hz Q hQ
    rw [hgk, map_mul, map_mul, map_inv₀, aux_sym_6640, one_mul,
      (aux_eq_lem_10865 h_step_43576 (inv_ne_zero h_step_22423)).2, (aux_eq_lem_5639 _).2, h_step_24241, h_step_3913]
    ring
  have hIn : ∀ a : PadicAlgCl p, AuxStruct101 (0 : PadicAlgCl p) a ↔ ‖a‖ < 1 := by
    intro a; simp [AuxStruct101]
  refine ⟨?_, ?_⟩
  · refine (Multiset.toFinset (P.roots + Q.roots)).finite_toSet.subset ?_
    rintro a ⟨ha, aux_sym_8036⟩
    rw [h_step_26621 a ha] at aux_sym_8036
    rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_add]
    by_contra hno
    push_neg at hno
    apply aux_sym_8036
    rw [Multiset.count_eq_zero.2 hno.1, Multiset.count_eq_zero.2 hno.2]
    simp
  ·
    set P' := P.roots.filter fun r => ‖r‖ < 1 with hP'
    set Q' := Q.roots.filter fun r => ‖r‖ < 1 with hQ'
    have hsum : ∑ᶠ (a : PadicAlgCl p) (_ : AuxStruct101 (0 : PadicAlgCl p) a), aux_sym_9748 (H.u a g) =
        (P'.card : ℤ) - Q'.card := by
      have h1 : ∑ᶠ (a : PadicAlgCl p) (_ : AuxStruct101 (0 : PadicAlgCl p) a), aux_sym_9748 (H.u a g) =
          ∑ᶠ a : PadicAlgCl p, ((P'.count a : ℤ) - Q'.count a) := by
        refine finsum_congr fun a => ?_
        rw [finsum_eq_if, hP', hQ', Multiset.count_filter, Multiset.count_filter]
        by_cases ha : AuxStruct101 (0 : PadicAlgCl p) a
        · rw [if_pos ha, h_step_26621 a ha, if_pos ((hIn a).1 ha), if_pos ((hIn a).1 ha)]
        · rw [if_neg ha, if_neg (fun h => ha ((hIn a).2 h)), if_neg (fun h => ha ((hIn a).2 h))]
          simp
      have hfin : ∀ s : Multiset (PadicAlgCl p),
          (Function.support fun a => (s.count a : ℤ)).Finite := by
        intro s
        refine s.toFinset.finite_toSet.subset ?_
        intro a ha
        rw [Function.mem_support, Nat.cast_ne_zero, Multiset.count_ne_zero] at ha
        exact Multiset.mem_toFinset.2 ha
      rw [h1, finsum_sub_distrib (hfin P') (hfin Q'), card_sum_eq_of_multiset_lem,
        card_sum_eq_of_multiset_lem]
    rw [hsum]
    obtain ⟨aux_sym_6612, hr0, h_step_41252⟩ := hw.2 g hg
    obtain ⟨aux_sym_8983, htP, h_step_13802⟩ := norm_le_of_multiset_lem_2 P.roots
    obtain ⟨aux_sym_2363, h_step_19783, h_step_4604⟩ := norm_le_of_multiset_lem_2 Q.roots
    obtain ⟨ρ₁, ρ₂, h1, h2, aux_sym_799, h12, h21⟩ :=
      norm_ne_zero_of_prime_lem_3 p (max aux_sym_6612 (max aux_sym_8983 aux_sym_2363)) (max_lt hr0 (max_lt htP h_step_19783))
    have key : ∀ ρ : PadicAlgCl p, ρ ≠ 0 → max aux_sym_6612 (max aux_sym_8983 aux_sym_2363) < ‖ρ‖ → ‖ρ‖ < 1 →
        aux_sym_6360 (w g) + aux_sym_9748 (w g) * Real.log ‖ρ‖ =
          (Real.log ‖P.leadingCoeff‖ +
              ((P.roots.filter fun r => ¬ ‖r‖ < 1).map fun r => Real.log ‖r‖).sum) -
            (Real.log ‖Q.leadingCoeff‖ +
              ((Q.roots.filter fun r => ¬ ‖r‖ < 1).map fun r => Real.log ‖r‖).sum) +
            ((P'.card : ℝ) - Q'.card) * Real.log ‖ρ‖ := by
      intro ρ hρ h_step_34418 h_step_36804
      have hA : aux_sym_7570 (0 : PadicAlgCl p) 0 ρ :=
        ⟨Or.inr rfl, hρ, h_step_36804, by simpa [norm_pos_iff] using hρ⟩
      have hG := h_step_41252 ρ hA (by simp; exact lt_of_le_of_lt (le_max_left _ _) h_step_34418)
      simp only [if_true] at hG
      rw [← hG]
      have aux_sym_6640 : H.v 0 ρ (g * aeval z Q / aeval z P) = 1 := by
        have := Valuation.map_eq_of_sub_lt (H.v 0 ρ) (x := 1) (y := g * aeval z Q / aeval z P)
          (by rw [map_one]; exact aux_sym_6589 0 ρ hA)
        rw [this, map_one]
      obtain ⟨h_step_43576, hPl⟩ := norm_log_ne_zero_of_derivation_lem_3 H.toAuxStruct28 ρ hρ h_step_36804 P hP
      obtain ⟨h_step_22423, hQl⟩ := norm_log_ne_zero_of_derivation_lem_3 H.toAuxStruct28 ρ hρ h_step_36804 Q hQ
      rw [hgk, map_mul, map_mul, map_inv₀, aux_sym_6640, one_mul,
        (aux_eq_lem_10865 h_step_43576 (inv_ne_zero h_step_22423)).1, (aux_eq_lem_5639 _).1, hPl, hQl,
        norm_log_lt_of_multiset_lem P.roots ‖ρ‖ h_step_36804
          (fun r hr hr1 => lt_of_le_of_lt (h_step_13802 r hr hr1)
            (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) h_step_34418)),
        norm_log_lt_of_multiset_lem Q.roots ‖ρ‖ h_step_36804
          (fun r hr hr1 => lt_of_le_of_lt (h_step_4604 r hr hr1)
            (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) h_step_34418))]
      ring
    have aux_sym_5336 := key ρ₁ h1 aux_sym_799 (h12.trans h21)
    have aux_sym_5555 := key ρ₂ h2 (aux_sym_799.trans h12) h21
    have hL : Real.log ‖ρ₁‖ < Real.log ‖ρ₂‖ := Real.log_lt_log (norm_pos_iff.2 h1) h12
    have aux_sym_1338 : (aux_sym_9748 (w g) : ℝ) = (P'.card : ℝ) - Q'.card := by
      have e : ((aux_sym_9748 (w g) : ℝ) - ((P'.card : ℝ) - Q'.card)) *
          (Real.log ‖ρ₂‖ - Real.log ‖ρ₁‖) = 0 := by
        linear_combination aux_sym_5555 - aux_sym_5336
      rcases mul_eq_zero.1 e with h | h
      · linarith
      · linarith
    exact_mod_cast aux_sym_1338

theorem sum_ne_zero_of_valuation_derivation_lem_2 (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F)
    (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (H : ∀ i : aux_sym_3628 α, AuxStruct121 l D (aux_sym_364 x y i) (0 : PadicAlgCl p))
    (w : aux_sym_3628 α → Valuation F Γ) (hw : ∀ i : aux_sym_3628 α, (H i).Germ true (w i))
    (h_step_7106 : ∀ g : F, g ≠ 0 →
      {q : aux_sym_3628 α × PadicAlgCl p | AuxStruct101 (0 : PadicAlgCl p) q.2 ∧ aux_sym_9748 ((H q.1).u q.2 g) ≠ 0}.Finite ∧
        ∑ᶠ (q : aux_sym_3628 α × PadicAlgCl p) (_ : AuxStruct101 (0 : PadicAlgCl p) q.2), aux_sym_9748 ((H q.1).u q.2 g) = 0) :
    ∀ g, {i | aux_sym_9748 (w i g) ≠ 0}.Finite ∧ ∑ᶠ i, aux_sym_9748 (w i g) = 0 :=
  sum_ne_zero_of_valuation_derivation_lem_4 p F D l α x y H w (fun i g hg => sum_ne_zero_of_valuation_derivation_lem_3 (H i) (w i) (hw i) g hg)
    h_step_7106

theorem sum_ne_zero_of_valuation_derivation_lem_5 (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F)
    (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (H : ∀ i : aux_sym_3628 α, AuxStruct121 l D (aux_sym_364 x y i) (0 : PadicAlgCl p))
    (hinj : ∀ (i j : aux_sym_3628 α) (a b : PadicAlgCl p), AuxStruct101 (0 : PadicAlgCl p) a →
      AuxStruct101 (0 : PadicAlgCl p) b → (∀ f, (H i).u a f ≤ 1 ↔ (H j).u b f ≤ 1) → i = j ∧ a = b)
    (aux_sym_3246 : ∀ u : Valuation F Γ, aux_sym_9762 (PadicAlgCl p) u → (∃ g, aux_sym_9748 (u g) ≠ 0) →
      ∃ (i : aux_sym_3628 α) (a : PadicAlgCl p), AuxStruct101 (0 : PadicAlgCl p) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1)
    (aux_sym_8921 : ∀ (T : Type) (u : T → Valuation F Γ), (∀ t, aux_sym_9762 (PadicAlgCl p) (u t)) →
      (∀ t, ∃ f, aux_sym_9748 (u t f) = 1) → (∀ t t', (∀ f, u t f ≤ 1 ↔ u t' f ≤ 1) → t = t') →
      (∀ v : Valuation F Γ, aux_sym_9762 (PadicAlgCl p) v → (∃ f, aux_sym_9748 (v f) ≠ 0) →
        ∃ t, ∀ f, v f ≤ 1 ↔ u t f ≤ 1) →
      ∀ g : F, g ≠ 0 → {t | aux_sym_9748 (u t g) ≠ 0}.Finite ∧ ∑ᶠ t, aux_sym_9748 (u t g) = 0) :
    ∀ g : F, g ≠ 0 →
      {q : aux_sym_3628 α × PadicAlgCl p | AuxStruct101 (0 : PadicAlgCl p) q.2 ∧ aux_sym_9748 ((H q.1).u q.2 g) ≠ 0}.Finite ∧
        ∑ᶠ (q : aux_sym_3628 α × PadicAlgCl p) (_ : AuxStruct101 (0 : PadicAlgCl p) q.2), aux_sym_9748 ((H q.1).u q.2 g) = 0 := by
  intro g hg
  have hd := aux_sym_8921 {q : aux_sym_3628 α × PadicAlgCl p // AuxStruct101 (0 : PadicAlgCl p) q.2}
    (fun t => (H t.1.1).u t.1.2) (fun t => ((H t.1.1).place t.1.2 t.2).1)
    (fun t => ⟨_, ((H t.1.1).place t.1.2 t.2).2⟩)
    (by
      rintro ⟨⟨i, a⟩, ha⟩ ⟨⟨j, b⟩, hb⟩ h
      obtain ⟨rfl, rfl⟩ := hinj i j a b ha hb h
      rfl)
    (by
      intro v aux_sym_6589 aux_sym_8036
      obtain ⟨i, a, ha, h⟩ := aux_sym_3246 v aux_sym_6589 aux_sym_8036
      exact ⟨⟨(i, a), ha⟩, h⟩)
    g hg
  refine ⟨?_, ?_⟩
  · refine (hd.1.image Subtype.val).subset ?_
    rintro q ⟨hq, aux_sym_8036⟩
    exact ⟨⟨q, hq⟩, aux_sym_8036, rfl⟩
  · rw [← finsum_subtype_eq_finsum_cond (f := fun q : aux_sym_3628 α × PadicAlgCl p => aux_sym_9748 ((H q.1).u q.2 g))
      (fun q : aux_sym_3628 α × PadicAlgCl p => AuxStruct101 (0 : PadicAlgCl p) q.2)]
    exact hd.2

theorem aux_iff_lem_760 {γ : Γ} (h0 : γ ≠ 0) (hl : aux_sym_6360 γ = 0) : γ ≤ 1 ↔ 0 ≤ aux_sym_9748 γ := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    simp only [aux_sym_6360, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl
    simp only [aux_sym_9748, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    have h2 : (m : Γ) = ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd m)).1,
      (ofLex (Multiplicative.toAdd m)).2)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    rw [h1, h2, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex, hl]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact absurd h (lt_irrefl _)
      · omega
    · intro h
      exact Or.inr ⟨rfl, by omega⟩

theorem eq_of_valuation_lem_169 {F : Type} [Field F] (u u' : Valuation F Γ)
    (hu : ∀ g, aux_sym_6360 (u g) = 0) (hu' : ∀ g, aux_sym_6360 (u' g) = 0) (h : ∀ f, u f ≤ 1 ↔ u' f ≤ 1)
    (π π' : F) (hπ : aux_sym_9748 (u π) = 1) (hπ' : aux_sym_9748 (u' π') = 1) : ∀ f, aux_sym_9748 (u f) = aux_sym_9748 (u' f) := by
  have hnz : ∀ (v : Valuation F Γ) (f : F), f ≠ 0 → v f ≠ 0 :=
    fun v f hf => (Valuation.ne_zero_iff v).2 hf
  have hmul : ∀ (v : Valuation F Γ) (f g : F), f ≠ 0 → g ≠ 0 →
      aux_sym_9748 (v (f * g)) = aux_sym_9748 (v f) + aux_sym_9748 (v g) := fun v f g hf hg => by
    rw [map_mul]; exact (aux_eq_lem_10865 (hnz v f hf) (hnz v g hg)).2
  have hinv : ∀ (v : Valuation F Γ) (f : F), aux_sym_9748 (v f⁻¹) = -aux_sym_9748 (v f) := fun v f => by
    rw [map_inv₀]; exact (aux_eq_lem_5639 _).2
  have aux_sym_5406 : ∀ (v : Valuation F Γ) (f : F), f ≠ 0 → ∀ n : ℕ, aux_sym_9748 (v (f ^ n)) = n * aux_sym_9748 (v f) := by
    intro v f hf n
    induction n with
    | zero => simp [aux_sym_7557.2]
    | succ n ih => rw [pow_succ, hmul v _ _ (pow_ne_zero _ hf) hf, ih]; push_cast; ring
  have h_step_9902 : ∀ (v : Valuation F Γ) (f : F), f ≠ 0 → ∀ n : ℤ, aux_sym_9748 (v (f ^ n)) = n * aux_sym_9748 (v f) := by
    intro v f hf n
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · rw [zpow_natCast, aux_sym_5406 v f hf k]
    · rw [zpow_neg, zpow_natCast, hinv, aux_sym_5406 v f hf k]; ring
  have hnn : ∀ f, f ≠ 0 → (0 ≤ aux_sym_9748 (u f) ↔ 0 ≤ aux_sym_9748 (u' f)) := fun f hf => by
    rw [← aux_iff_lem_760 (hnz u f hf) (hu f),
      ← aux_iff_lem_760 (hnz u' f hf) (hu' f)]
    exact h f
  have aux_sym_5293 : π ≠ 0 := fun h0 => by rw [h0, map_zero] at hπ; simp [aux_sym_9748] at hπ
  have h_step_54212 : π' ≠ 0 := fun h0 => by rw [h0, map_zero] at hπ'; simp [aux_sym_9748] at hπ'
  have hpos : ∀ f, f ≠ 0 → (0 < aux_sym_9748 (u f) ↔ 0 < aux_sym_9748 (u' f)) := fun f hf => by
    have h1 := hnn f⁻¹ (inv_ne_zero hf)
    rw [hinv, hinv] at h1
    constructor
    · intro hf1
      by_contra hn
      have : 0 ≤ -aux_sym_9748 (u' f) := by omega
      have := h1.2 this
      omega
    · intro hf1
      by_contra hn
      have : 0 ≤ -aux_sym_9748 (u f) := by omega
      have := h1.1 this
      omega
  have hn1 : 0 < aux_sym_9748 (u' π) := (hpos π aux_sym_5293).1 (by rw [hπ]; norm_num)
  have h_step_14462 : 0 < aux_sym_9748 (u π') := (hpos π' h_step_54212).2 (by rw [hπ']; norm_num)
  have aux_sym_3753 : aux_sym_9748 (u' π) = 1 := by
    set n := aux_sym_9748 (u' π) with hn
    have hq : π' ^ n / π ≠ 0 := div_ne_zero (zpow_ne_zero _ h_step_54212) aux_sym_5293
    have h_step_51736 : aux_sym_9748 (u' (π' ^ n / π)) = 0 := by
      rw [div_eq_mul_inv, hmul u' _ _ (zpow_ne_zero _ h_step_54212) (inv_ne_zero aux_sym_5293), hinv,
        h_step_9902 u' π' h_step_54212, hπ']
      ring
    have aux_sym_1561 := (hnn _ hq).2 (by rw [h_step_51736])
    have hle : 0 ≤ aux_sym_9748 (u (π' ^ n / π)⁻¹) :=
      (hnn _ (inv_ne_zero hq)).2 (by rw [hinv, h_step_51736]; norm_num)
    rw [hinv] at hle
    have h0 : aux_sym_9748 (u (π' ^ n / π)) = 0 := by omega
    rw [div_eq_mul_inv, hmul u _ _ (zpow_ne_zero _ h_step_54212) (inv_ne_zero aux_sym_5293), hinv,
      h_step_9902 u π' h_step_54212, hπ] at h0
    have : n * aux_sym_9748 (u π') = 1 := by omega
    rcases Int.eq_one_or_neg_one_of_mul_eq_one this with h | h
    · exact h
    · omega
  intro f
  by_cases hf : f = 0
  · subst hf; simp [aux_sym_9748]
  set k := aux_sym_9748 (u f) with hk
  have hq : f / π ^ k ≠ 0 := div_ne_zero hf (zpow_ne_zero _ aux_sym_5293)
  have h0 : aux_sym_9748 (u (f / π ^ k)) = 0 := by
    rw [div_eq_mul_inv, hmul u _ _ hf (inv_ne_zero (zpow_ne_zero _ aux_sym_5293)), hinv,
      h_step_9902 u π aux_sym_5293, hπ]
    ring
  have aux_sym_1561 := (hnn _ hq).1 (by rw [h0])
  have hle := (hnn _ (inv_ne_zero hq)).1 (by rw [hinv, h0]; norm_num)
  rw [hinv] at hle
  have h_step_51736 : aux_sym_9748 (u' (f / π ^ k)) = 0 := by omega
  rw [div_eq_mul_inv, hmul u' _ _ hf (inv_ne_zero (zpow_ne_zero _ aux_sym_5293)), hinv,
    h_step_9902 u' π aux_sym_5293, aux_sym_3753] at h_step_51736
  omega

theorem aux_iff_lem_420 {γ : Γ} (h0 : γ ≠ 0) (hl : aux_sym_6360 γ = 0) : γ < 1 ↔ 0 < aux_sym_9748 γ := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    simp only [aux_sym_6360, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl
    simp only [aux_sym_9748, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    have h2 : (m : Γ) = ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd m)).1,
      (ofLex (Multiplicative.toAdd m)).2)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    rw [h1, h2, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex, hl]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact absurd h (lt_irrefl _)
      · omega
    · intro h
      exact Or.inr ⟨rfl, by omega⟩

theorem lt_of_valuation_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u u' : Valuation F Γ} (hu : aux_sym_9762 (PadicAlgCl p) u)
    (hu' : aux_sym_9762 (PadicAlgCl p) u') (h : ∀ f, u f ≤ 1 ↔ u' f ≤ 1) {f : F} (hf : u f < 1) :
    u' f < 1 := by
  by_cases h0 : f = 0
  · rw [h0, map_zero]; exact zero_lt_one
  have hn : ∀ v : Valuation F Γ, v f ≠ 0 := fun v => (Valuation.ne_zero_iff v).2 h0
  have hni : ∀ v : Valuation F Γ, v f⁻¹ ≠ 0 := fun v => (Valuation.ne_zero_iff v).2 (inv_ne_zero h0)
  rw [aux_iff_lem_420 (hn u) (hu.1 f)] at hf
  rw [aux_iff_lem_420 (hn u') (hu'.1 f)]
  have h1 : ¬ u f⁻¹ ≤ 1 := by
    rw [aux_iff_lem_760 (hni u) (hu.1 _), map_inv₀, (aux_eq_lem_5639 _).2]
    omega
  rw [h, aux_iff_lem_760 (hni u') (hu'.1 _), map_inv₀, (aux_eq_lem_5639 _).2] at h1
  omega

theorem eq_of_valuation_alg_hom_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : aux_sym_9762 (PadicAlgCl p) u) {f : F}
    {c₁ c₂ : PadicAlgCl p} (h₁ : u (f - algebraMap (PadicAlgCl p) F c₁) < 1)
    (h₂ : u (f - algebraMap (PadicAlgCl p) F c₂) < 1) : c₁ = c₂ := by
  by_contra aux_sym_8036
  have hc := alg_hom_eq_of_valuation_prime_lem_5 hu (sub_ne_zero.2 (Ne.symm aux_sym_8036))
  have he : algebraMap (PadicAlgCl p) F (c₂ - c₁) =
      (f - algebraMap (PadicAlgCl p) F c₁) + -(f - algebraMap (PadicAlgCl p) F c₂) := by
    rw [map_sub]; ring
  have hlt : u (algebraMap (PadicAlgCl p) F (c₂ - c₁)) < 1 := by
    rw [he]
    exact Valuation.map_add_lt _ h₁ (by rw [Valuation.map_neg]; exact h₂)
  rw [hc] at hlt
  exact lt_irrefl _ hlt

theorem of_valuation_alg_hom_lem_12 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : aux_sym_9762 (PadicAlgCl p) u) {y : F}
    (hy : y ≠ 0) {c t : PadicAlgCl p} (hc : ‖c‖ ≤ 1) (ht : ‖t‖ < 1)
    (h₁ : u (y - algebraMap (PadicAlgCl p) F c) < 1)
    (h₂ : u (y⁻¹ - algebraMap (PadicAlgCl p) F t) < 1) : False := by
  by_cases hc0 : c = 0
  · subst hc0
    rw [map_zero, sub_zero] at h₁
    have hyi : u y⁻¹ ≤ 1 := by
      have he : y⁻¹ = (y⁻¹ - algebraMap (PadicAlgCl p) F t) + algebraMap (PadicAlgCl p) F t := by
        ring
      rw [he]
      refine (Valuation.map_add _ _ _).trans (max_le h₂.le ?_)
      by_cases aux_sym_9449 : t = 0
      · rw [aux_sym_9449, map_zero, map_zero]; exact zero_le'
      · rw [alg_hom_eq_of_valuation_prime_lem_5 hu aux_sym_9449]
    have hn : u y ≠ 0 := (Valuation.ne_zero_iff u).2 hy
    rw [aux_iff_lem_420 hn (hu.1 y)] at h₁
    rw [aux_iff_lem_760 ((Valuation.ne_zero_iff u).2 (inv_ne_zero hy)) (hu.1 _),
      map_inv₀, (aux_eq_lem_5639 _).2] at hyi
    omega
  · have hcu := alg_hom_eq_of_valuation_prime_lem_5 hu hc0
    have hι : algebraMap (PadicAlgCl p) F c ≠ 0 := (_root_.map_ne_zero _).2 hc0
    have h_step_241 : u y = 1 := by
      have he : y = algebraMap (PadicAlgCl p) F c + (y - algebraMap (PadicAlgCl p) F c) := by ring
      rw [he, Valuation.map_add_eq_of_lt_left _ (by rw [hcu]; exact h₁), hcu]
    have h₃ : u (y⁻¹ - algebraMap (PadicAlgCl p) F c⁻¹) < 1 := by
      have he : y⁻¹ - algebraMap (PadicAlgCl p) F c⁻¹ =
          -(y - algebraMap (PadicAlgCl p) F c) * (y⁻¹ * (algebraMap (PadicAlgCl p) F c)⁻¹) := by
        rw [map_inv₀]; field_simp; ring
      rw [he, map_mul, Valuation.map_neg, map_mul, map_inv₀, map_inv₀, h_step_241, hcu]
      simpa using h₁
    have htc := eq_of_valuation_alg_hom_lem_2 hu h₂ h₃
    have : ‖t‖ * ‖c‖ = 1 := by rw [htc, ← norm_mul, inv_mul_cancel₀ hc0, norm_one]
    have h0 : 0 ≤ ‖t‖ := norm_nonneg _
    nlinarith [norm_nonneg c]

theorem alg_hom_lt_of_derivation_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F}
    {l : PadicAlgCl p → PadicAlgCl p} {z : F} (H : AuxStruct121 l D z (0 : PadicAlgCl p))
    (a : PadicAlgCl p) (ha : AuxStruct101 (0 : PadicAlgCl p) a) :
    H.u a (z - algebraMap (PadicAlgCl p) F a) < 1 := by
  obtain ⟨aux_sym_7039, hz⟩ := H.place a ha
  exact aux_lt_lem_1195 (aux_sym_7039.1 _) (by rw [hz]; norm_num)

theorem alg_hom_norm_lt_of_derivation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F}
    {l : PadicAlgCl p → PadicAlgCl p} {α : PadicAlgCl p} {x y : F} (q : Quotient (aux_decl_17 α))
    (H : AuxStruct121 l D (aux_sym_364 x y (some q : aux_sym_3628 α)) (0 : PadicAlgCl p))
    (hH : H.toAuxStruct28.AuxNs1035 (aux_sym_3138 x y (some q : aux_sym_3628 α))) (a : PadicAlgCl p)
    (ha : AuxStruct101 (0 : PadicAlgCl p) a) :
    ∃ aux_sym_822 aux_sym_1371 : PadicAlgCl p, ‖aux_sym_822 - (rep q).1‖ < 1 ∧ ‖aux_sym_1371 - (rep q).2‖ < 1 ∧
      H.u a (x - algebraMap (PadicAlgCl p) F aux_sym_822) < 1 ∧
      H.u a (y - algebraMap (PadicAlgCl p) F aux_sym_1371) < 1 := by
  have aux_sym_10234 := alg_hom_lt_of_derivation_prime_lem H a ha
  obtain ⟨t, ht, hη⟩ := hH.value a ha
  simp only [aux_sym_364] at aux_sym_10234
  simp only [aux_sym_3138] at hη
  split_ifs at aux_sym_10234 hη with hk
  · refine ⟨(rep q).1 + a, (rep q).2 + t, by simpa using ha.1, by simpa using ht, ?_, ?_⟩
    · have e : x - algebraMap (PadicAlgCl p) F ((rep q).1 + a) =
          x - algebraMap (PadicAlgCl p) F (rep q).1 - algebraMap (PadicAlgCl p) F a := by
        rw [map_add]; ring
      rw [e]; exact aux_sym_10234
    · have e : y - algebraMap (PadicAlgCl p) F ((rep q).2 + t) =
          y - algebraMap (PadicAlgCl p) F (rep q).2 - algebraMap (PadicAlgCl p) F t := by
        rw [map_add]; ring
      rw [e]; exact hη
  · refine ⟨(rep q).1 + t, (rep q).2 + a, by simpa using ht, by simpa using ha.1, ?_, ?_⟩
    · have e : x - algebraMap (PadicAlgCl p) F ((rep q).1 + t) =
          x - algebraMap (PadicAlgCl p) F (rep q).1 - algebraMap (PadicAlgCl p) F t := by
        rw [map_add]; ring
      rw [e]; exact hη
    · have e : y - algebraMap (PadicAlgCl p) F ((rep q).2 + a) =
          y - algebraMap (PadicAlgCl p) F (rep q).2 - algebraMap (PadicAlgCl p) F a := by
        rw [map_add]; ring
      rw [e]; exact aux_sym_10234

theorem iff_of_derivation_prime_lem (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F)
    (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F) (hy : y ≠ 0)
    (H : ∀ i : aux_sym_3628 α, AuxStruct121 l D (aux_sym_364 x y i) (0 : PadicAlgCl p))
    (hH : ∀ i : aux_sym_3628 α, (H i).toAuxStruct28.AuxNs1035 (aux_sym_3138 x y i)) :
    ∀ (i j : aux_sym_3628 α) (a b : PadicAlgCl p), AuxStruct101 (0 : PadicAlgCl p) a →
      AuxStruct101 (0 : PadicAlgCl p) b → (∀ f, (H i).u a f ≤ 1 ↔ (H j).u b f ≤ 1) → i = j ∧ a = b := by
  intro i j a b ha hb h
  have hpi := ((H i).place a ha).1
  have hpj := ((H j).place b hb).1
  have hb1 : ∀ (q : Quotient (aux_decl_17 α)) (c : PadicAlgCl p), ‖c - (rep q).2‖ < 1 → ‖c‖ ≤ 1 := by
    intro q c hc
    have := IsUltrametricDist.norm_add_le_max (c - (rep q).2) (rep q).2
    rw [sub_add_cancel] at this
    exact this.trans (max_le hc.le q.out.2.2.2)
  have hij : i = j := by
    rcases i with _ | q <;> rcases j with _ | q'
    · rfl
    · exfalso
      obtain ⟨t, ht, h2⟩ := (hH none).value a ha
      obtain ⟨aux_sym_822, aux_sym_1371, -, h_step_52055, -, h1⟩ := alg_hom_norm_lt_of_derivation_lem q' (H (some q')) (hH (some q')) b hb
      have h_step_48525 := lt_of_valuation_prime_lem hpj hpi (fun f => (h f).symm) h1
      exact of_valuation_alg_hom_lem_12 hpi hy (hb1 q' aux_sym_1371 h_step_52055) ht h_step_48525 h2
    · exfalso
      obtain ⟨t, ht, h2⟩ := (hH none).value b hb
      obtain ⟨aux_sym_822, aux_sym_1371, -, h_step_52055, -, h1⟩ := alg_hom_norm_lt_of_derivation_lem q (H (some q)) (hH (some q)) a ha
      have h_step_48525 := lt_of_valuation_prime_lem hpi hpj h h1
      exact of_valuation_alg_hom_lem_12 hpj hy (hb1 q aux_sym_1371 h_step_52055) ht h_step_48525 h2
    · congr 1
      obtain ⟨aux_sym_822, aux_sym_1371, hx, hy1, h1, h2⟩ := alg_hom_norm_lt_of_derivation_lem q (H (some q)) (hH (some q)) a ha
      obtain ⟨h_step_7673, h_step_24022, hx', h_step_20705, h_step_48525, h2'⟩ :=
        alg_hom_norm_lt_of_derivation_lem q' (H (some q')) (hH (some q')) b hb
      have e1 := eq_of_valuation_alg_hom_lem_2 hpi h1
        (lt_of_valuation_prime_lem hpj hpi (fun f => (h f).symm) h_step_48525)
      have e2 := eq_of_valuation_alg_hom_lem_2 hpi h2
        (lt_of_valuation_prime_lem hpj hpi (fun f => (h f).symm) h2')
      subst e1 e2
      apply Quotient.out_equiv_out.1
      exact ⟨norm_lt_of_prime_lem_9 (by rw [norm_sub_rev]; exact hx) hx',
        norm_lt_of_prime_lem_9 (by rw [norm_sub_rev]; exact hy1) h_step_20705⟩
  subst hij
  refine ⟨rfl, ?_⟩
  have h1 := alg_hom_lt_of_derivation_prime_lem (H i) a ha
  have h2 := alg_hom_lt_of_derivation_prime_lem (H i) b hb
  exact eq_of_valuation_alg_hom_lem_2 hpi h1 (lt_of_valuation_prime_lem hpj hpi (fun f => (h f).symm) h2)

theorem sum_ne_zero_of_valuation_derivation_lem (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F)
    (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F) (hy : y ≠ 0)
    (H : ∀ i : aux_sym_3628 α, AuxStruct121 l D (aux_sym_364 x y i) (0 : PadicAlgCl p))
    (hH : ∀ i : aux_sym_3628 α, (H i).toAuxStruct28.AuxNs1035 (aux_sym_3138 x y i))
    (w : aux_sym_3628 α → Valuation F Γ) (hw : ∀ i : aux_sym_3628 α, (H i).Germ true (w i))
    (aux_sym_3246 : ∀ u : Valuation F Γ, aux_sym_9762 (PadicAlgCl p) u → (∃ g, aux_sym_9748 (u g) ≠ 0) →
      ∃ (i : aux_sym_3628 α) (a : PadicAlgCl p), AuxStruct101 (0 : PadicAlgCl p) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1)
    (aux_sym_8921 : ∀ (T : Type) (u : T → Valuation F Γ), (∀ t, aux_sym_9762 (PadicAlgCl p) (u t)) →
      (∀ t, ∃ f, aux_sym_9748 (u t f) = 1) → (∀ t t', (∀ f, u t f ≤ 1 ↔ u t' f ≤ 1) → t = t') →
      (∀ v : Valuation F Γ, aux_sym_9762 (PadicAlgCl p) v → (∃ f, aux_sym_9748 (v f) ≠ 0) →
        ∃ t, ∀ f, v f ≤ 1 ↔ u t f ≤ 1) →
      ∀ g : F, g ≠ 0 → {t | aux_sym_9748 (u t g) ≠ 0}.Finite ∧ ∑ᶠ t, aux_sym_9748 (u t g) = 0) :
    ∀ g, {i | aux_sym_9748 (w i g) ≠ 0}.Finite ∧ ∑ᶠ i, aux_sym_9748 (w i g) = 0 :=
  sum_ne_zero_of_valuation_derivation_lem_2 p F D l α x y H w hw
    (sum_ne_zero_of_valuation_derivation_lem_5 p F D l α x y H (iff_of_derivation_prime_lem p F D l α x y hy H hH) aux_sym_3246 aux_sym_8921)

theorem aux_eq_lem_10679 {γ : Γ} (h0 : γ ≠ 0) (hl : aux_sym_6360 γ = 0) (ho : aux_sym_9748 γ = 0) : γ = 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_eq_zero] at hl ho
    have hm : ofLex (Multiplicative.toAdd m) = ((0 : ℝ), (0 : ℤ)) := Prod.ext hl ho
    show ((Multiplicative.ofAdd (toLex (ofLex (Multiplicative.toAdd m))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ)
    rw [hm]

theorem alg_hom_eq_of_valuation_lem_19 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : aux_sym_9762 K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 :=
  aux_eq_lem_10679 ((Valuation.ne_zero_iff u).2 ((_root_.map_ne_zero _).2 hc)) (hu.1 _)
    (hu.2 c)

theorem alg_hom_le_of_valuation_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : aux_sym_9762 K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (alg_hom_eq_of_valuation_lem_19 hu hc).le

theorem poly_aeval_ne_zero_of_valuation_lem_2 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : aux_sym_9762 K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1) :
    ∀ n : ℕ, ∀ P : Polynomial K, P.natDegree = n → P ≠ 0 → u (Polynomial.aeval x P) = 1 := by
  intro n
  induction n with
  | zero =>
    intro P h hP
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.aeval_C]
    refine alg_hom_eq_of_valuation_lem_19 hu ?_
    intro h0
    apply hP
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, h0, map_zero]
  | succ n ih =>
    intro P h hP
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
      rw [Polynomial.degree_eq_natDegree hP, h]; exact_mod_cast n.succ_ne_zero)
    have aux_sym_2075 := Polynomial.mul_divByMonic_eq_iff_isRoot.2 hr
    have hQ : P /ₘ (Polynomial.X - Polynomial.C r) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at aux_sym_2075; exact hP aux_sym_2075.symm
    have aux_sym_8921 : (P /ₘ (Polynomial.X - Polynomial.C r)).natDegree = n := by
      rw [Polynomial.natDegree_divByMonic P (Polynomial.monic_X_sub_C r), h,
        Polynomial.natDegree_X_sub_C]
      rfl
    rw [← aux_sym_2075, map_mul, map_mul, ih _ aux_sym_8921 hQ]
    simp [hx]

theorem le_of_valuation_alg_hom_lem_12 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : aux_sym_9762 K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1)
    (c : F) (hc : c ∈ K⟮x⟯) : u c ≤ 1 := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K c).1 hc
  by_cases hs : Polynomial.aeval x s = 0
  · simp [hs]
  · have hs' : s ≠ 0 := by rintro rfl; simp at hs
    rw [map_div₀, poly_aeval_ne_zero_of_valuation_lem_2   hu hx _ s rfl hs', div_one]
    by_cases hr : r = 0
    · simp [hr]
    · exact (poly_aeval_ne_zero_of_valuation_lem_2        hu hx _ r rfl hr).le

theorem aux_lt_lem_401 {a b : Γ} (ha : 1 < a) (hb : b ≠ 0) : b < a * b := by
  by_contra h
  push Not at h
  have := mul_le_mul_left h b⁻¹
  rw [mul_assoc, mul_inv_cancel₀ hb, mul_one] at this
  exact absurd this (not_le.2 ha)

theorem le_of_valuation_alg_hom_lem_9 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : aux_sym_9762 K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1)
    (hfin : Module.Finite K⟮x⟯ F) (f : F) : u f ≤ 1 := by
  by_contra hf
  push Not at hf
  have hint : IsIntegral K⟮x⟯ f := IsIntegral.of_finite _ f
  have hm := minpoly.monic hint
  have h0 := minpoly.aeval K⟮x⟯ f
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul] at h0
  have aux_sym_8036 : u (f ^ (minpoly K⟮x⟯ f).natDegree) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hf))
  have hlt := Valuation.map_sum_lt u (s := Finset.range (minpoly K⟮x⟯ f).natDegree)
    (f := fun i => (minpoly K⟮x⟯ f).coeff i • f ^ i) aux_sym_8036 (by
      intro i hi
      rw [Algebra.smul_def, map_mul, IntermediateField.algebraMap_apply, map_pow, map_pow]
      calc u ((minpoly K⟮x⟯ f).coeff i : F) * u f ^ i ≤ u f ^ i :=
            mul_le_of_le_one_left' (le_of_valuation_alg_hom_lem_12 hu hx _ ((minpoly K⟮x⟯ f).coeff i).2)
        _ < u f ^ (minpoly K⟮x⟯ f).natDegree := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
          rw [hk, add_assoc, pow_add, mul_comm]
          exact aux_lt_lem_401 (one_lt_pow' hf k.succ_ne_zero)
            (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hf))))
  rw [eq_neg_of_add_eq_zero_right h0, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt

theorem eq_zero_of_valuation_alg_hom_lem_4 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : aux_sym_9762 K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1)
    (hfin : Module.Finite K⟮x⟯ F) (g : F) : aux_sym_9748 (u g) = 0 := by
  by_cases hg : g = 0
  · simp [hg, aux_sym_9748]
  · have h1 : u g * u g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hg, map_one]
    have hle := le_of_valuation_alg_hom_lem_9 hu           hx hfin g
    have hle' := le_of_valuation_alg_hom_lem_9             hu hx hfin g⁻¹
    have heq : u g = 1 := by
      by_contra aux_sym_8036
      have := mul_lt_one_of_lt_of_le (lt_of_le_of_ne hle aux_sym_8036) hle'
      rw [h1] at this
      exact lt_irrefl _ this
    rw [heq]
    simp [aux_sym_9748]
    rfl

theorem aux_lt_lem_697 {a b : Γ} (h : a * b < 1 * b) : a < 1 := lt_of_mul_lt_mul_right' h

theorem aux_sym_1408 {a b : Γ} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b < 1) : a < 1 ∨ b < 1 := by
  by_contra hc
  push Not at hc
  rw [le_antisymm ha hc.1, le_antisymm hb hc.2, one_mul] at h
  exact lt_irrefl _ h

theorem aux_eq_lem_15939 {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (α a : K) :
    ∃ b b' : K, b ^ 2 + (α * a + 1) * b = a ^ 3 ∧ b' ^ 2 + (α * a + 1) * b' = a ^ 3 ∧
      b + b' = -(α * a + 1) ∧ b * b' = -a ^ 3 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((α * a + 1) ^ 2 + 4 * a ^ 3) (n := 2)
    (by norm_num)
  refine ⟨(s - (α * a + 1)) / 2, -(α * a + 1) - (s - (α * a + 1)) / 2, ?_, ?_, ?_, ?_⟩
  · linear_combination (1 / 4 : K) * hs
  · linear_combination (1 / 4 : K) * hs
  · ring
  · linear_combination (-1 / 4 : K) * hs

theorem valuation_iff_of_derivation_prime_lem_2 (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (hl : normDef_18 p l) (hD : aux_decl_799 D α x y) (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (hF : aux_decl_37 D)
    (hE : ∀ i : aux_sym_3628 α, AuxNs454 (aux_sym_364 x y i) (0 : PadicAlgCl p) (aux_sym_3138 x y i) (aux_sym_2595 i))
    (H : ∀ i : aux_sym_3628 α, AuxStruct121 l D (aux_sym_364 x y i) (0 : PadicAlgCl p)) (hH : ∀ i : aux_sym_3628 α, (H i).toAuxStruct28.AuxNs1035 (aux_sym_3138 x y i))
    (hP : ∀ i : aux_sym_3628 α, AuxNs3358 (aux_sym_364 x y i) (0 : PadicAlgCl p) (aux_sym_3138 x y i)) :
    ∀ u : Valuation F Γ, aux_sym_9762 (PadicAlgCl p) u → (∃ g, aux_sym_9748 (u g) ≠ 0) →
      ∃ (i : aux_sym_3628 α) (a : PadicAlgCl p), AuxStruct101 (0 : PadicAlgCl p) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1 := by
  intro u hu hnt
  have hinf : ∀ t0 t : PadicAlgCl p, ‖t0‖ < 1 → ‖t‖ < 1 →
      u (x / y - algebraMap (PadicAlgCl p) F t0) < 1 →
      u (y⁻¹ - algebraMap (PadicAlgCl p) F t) < 1 →
      ∃ (i : aux_sym_3628 α) (a : PadicAlgCl p), AuxStruct101 (0 : PadicAlgCl p) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1 :=
    fun t0 t h0 ht hz hη => ⟨none, t0, ⟨h0, Or.inl rfl⟩,
      (hH none).only t0 u t ⟨h0, Or.inl rfl⟩ hu hz ht hη⟩
  have hα := alg_hom_le_of_valuation_lem_2 hu α
  have heq := hD.eq
  by_cases hx : u x ≤ 1
  · obtain ⟨a, ha⟩ : ∃ a : PadicAlgCl p, u (x - algebraMap (PadicAlgCl p) F a) < 1 := by
      by_contra aux_sym_8036
      push Not at aux_sym_8036
      have hx' : ∀ a : PadicAlgCl p, u (x - algebraMap (PadicAlgCl p) F a) = 1 := fun a =>
        le_antisymm ((Valuation.map_sub _ _ _).trans (max_le hx (alg_hom_le_of_valuation_lem_2 hu a)))
          (aux_sym_8036 a)
      have hfin : Module.Finite (PadicAlgCl p)⟮x⟯ F :=
        Module.finite_of_finrank_pos (by rw [(finrank_ne_zero_of_derivation_prime_lem p F D α x y hD).2.2.2.1]; norm_num)
      obtain ⟨g, hg⟩ := hnt
      exact hg (eq_zero_of_valuation_alg_hom_lem_4 hu hx' hfin g)
    have aux_sym_8385 : u (algebraMap (PadicAlgCl p) F α * x + 1) ≤ 1 :=
      (Valuation.map_add _ _ _).trans
        (max_le (by rw [map_mul]; exact mul_le_one' hα hx) (by rw [map_one]))
    have hy : u y ≤ 1 := by
      by_contra hy
      push Not at hy
      have e : y ^ 2 = x ^ 3 - (algebraMap (PadicAlgCl p) F α * x + 1) * y := by
        linear_combination heq
      have h2 : u (x ^ 3 - (algebraMap (PadicAlgCl p) F α * x + 1) * y) ≤ u y :=
        (Valuation.map_sub _ _ _).trans
          (max_le (by rw [map_pow]; exact (pow_le_one' hx 3).trans hy.le)
          (by rw [map_mul]; exact mul_le_of_le_one_left' aux_sym_8385))
      rw [← e, map_pow, sq] at h2
      exact absurd h2 (not_le.2 (aux_lt_lem_401 hy (ne_of_gt (lt_trans zero_lt_one hy))))
    obtain ⟨aux_sym_8407, aux_sym_6691, hb1, hb2, hsum, h_step_24715⟩ := aux_eq_lem_15939 α a
    have hS := congrArg (algebraMap (PadicAlgCl p) F) hsum
    simp only [map_add, map_neg, map_mul, map_one] at hS
    have hP := congrArg (algebraMap (PadicAlgCl p) F) h_step_24715
    simp only [map_mul, map_neg, map_pow] at hP
    have aux_sym_8200 : (y - algebraMap (PadicAlgCl p) F aux_sym_8407) * (y - algebraMap (PadicAlgCl p) F aux_sym_6691) =
        (x - algebraMap (PadicAlgCl p) F a) * (x ^ 2 + x * algebraMap (PadicAlgCl p) F a +
          algebraMap (PadicAlgCl p) F a ^ 2 - algebraMap (PadicAlgCl p) F α * y) := by
      linear_combination heq - y * hS + hP
    have h_step_12352 : u (x ^ 2 + x * algebraMap (PadicAlgCl p) F a +
        algebraMap (PadicAlgCl p) F a ^ 2 - algebraMap (PadicAlgCl p) F α * y) ≤ 1 := by
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
        · refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
          · rw [map_pow]; exact pow_le_one' hx 2
          · rw [map_mul]; exact mul_le_one' hx (alg_hom_le_of_valuation_lem_2 hu a)
        · rw [← map_pow]; exact alg_hom_le_of_valuation_lem_2 hu _
      · rw [map_mul]; exact mul_le_one' hα hy
    have hlt : u ((y - algebraMap (PadicAlgCl p) F aux_sym_8407) *
        (y - algebraMap (PadicAlgCl p) F aux_sym_6691)) < 1 := by
      rw [aux_sym_8200, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h_step_12352) ha
    have hyb : ∀ b : PadicAlgCl p, u (y - algebraMap (PadicAlgCl p) F b) ≤ 1 := fun b =>
      (Valuation.map_sub _ _ _).trans (max_le hy (alg_hom_le_of_valuation_lem_2 hu b))
    obtain ⟨b, hb, h_step_6250⟩ : ∃ b : PadicAlgCl p, b ^ 2 + (α * a + 1) * b = a ^ 3 ∧
        u (y - algebraMap (PadicAlgCl p) F b) < 1 := by
      rw [map_mul] at hlt
      rcases aux_sym_1408 (hyb aux_sym_8407) (hyb aux_sym_6691) hlt with h | h
      · exact ⟨aux_sym_8407, hb1, h⟩
      · exact ⟨aux_sym_6691, hb2, h⟩
    by_cases hab : ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1
    · let P : primeNormDef_7 α := ⟨(a, b), by linear_combination hb, hab.1, hab.2⟩
      let q : Quotient (aux_decl_17 α) := Quotient.mk (aux_decl_17 α) P
      have hq : ‖(rep q).1 - a‖ < 1 ∧ ‖(rep q).2 - b‖ < 1 := Quotient.mk_out (s := aux_decl_17 α) P
      have ha' : ‖a - (rep q).1‖ < 1 := by rw [norm_sub_rev]; exact hq.1
      have hb' : ‖b - (rep q).2‖ < 1 := by rw [norm_sub_rev]; exact hq.2
      have ex : x - algebraMap (PadicAlgCl p) F (rep q).1 -
          algebraMap (PadicAlgCl p) F (a - (rep q).1) = x - algebraMap (PadicAlgCl p) F a := by
        rw [map_sub]; ring
      have aux_sym_5223 : y - algebraMap (PadicAlgCl p) F (rep q).2 -
          algebraMap (PadicAlgCl p) F (b - (rep q).2) = y - algebraMap (PadicAlgCl p) F b := by
        rw [map_sub]; ring
      by_cases hs : ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1
      · refine ⟨some q, a - (rep q).1, ⟨ha', Or.inl rfl⟩,
          (hH (some q)).only _ u (b - (rep q).2) ⟨ha', Or.inl rfl⟩ hu ?_ hb' ?_⟩
        · simp only [aux_sym_364, hs, ↓reduceIte]
          rw [ex]; exact ha
        · simp only [aux_sym_3138, hs, ↓reduceIte]
          rw [aux_sym_5223]; exact h_step_6250
      · refine ⟨some q, b - (rep q).2, ⟨hb', Or.inl rfl⟩,
          (hH (some q)).only _ u (a - (rep q).1) ⟨hb', Or.inl rfl⟩ hu ?_ ha' ?_⟩
        · simp only [aux_sym_364, hs, ↓reduceIte]
          rw [aux_sym_5223]; exact h_step_6250
        · simp only [aux_sym_3138, hs, ↓reduceIte]
          rw [ex]; exact ha
    · have hn : ‖a‖ ^ 3 ≤ max (‖b‖ ^ 2) (max ‖a‖ 1 * ‖b‖) := by
        rw [← norm_pow, ← hb]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (norm_pow _ _).le ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ (by simp))
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) h1
      have hB : max ‖a‖ 1 < ‖b‖ := by
        by_contra hc
        push Not at hc
        have hM : 0 ≤ max ‖a‖ 1 := le_max_of_le_right zero_le_one
        have hb2 : max (‖b‖ ^ 2) (max ‖a‖ 1 * ‖b‖) ≤ max ‖a‖ 1 ^ 2 :=
          max_le (pow_le_pow_left₀ (norm_nonneg _) hc 2)
            (by rw [sq]; exact mul_le_mul_of_nonneg_left hc hM)
        rcases le_or_gt ‖a‖ 1 with aux_sym_4153 | aux_sym_4153
        · exact hab ⟨aux_sym_4153, hc.trans (max_le aux_sym_4153 le_rfl)⟩
        · rw [max_eq_left aux_sym_4153.le] at hb2 hn
          nlinarith [hn.trans hb2, mul_pos (pow_pos (lt_trans one_pos aux_sym_4153) 2) (sub_pos.2 aux_sym_4153)]
      have h_step_27555 : 1 < ‖b‖ := lt_of_le_of_lt (le_max_right _ _) hB
      have aux_sym_989 : b ≠ 0 := by
        intro h0; rw [h0, norm_zero] at h_step_27555; exact absurd h_step_27555 (not_lt.2 zero_le_one)
      have aux_sym_1520 : u (algebraMap (PadicAlgCl p) F b) = 1 := alg_hom_eq_of_valuation_lem_19 hu aux_sym_989
      have hib : algebraMap (PadicAlgCl p) F b ≠ 0 := (_root_.map_ne_zero _).2 aux_sym_989
      have huy : u y = 1 := by
        rw [show y = (y - algebraMap (PadicAlgCl p) F b) + algebraMap (PadicAlgCl p) F b by ring,
          u.map_add_eq_of_lt_right (by rw [aux_sym_1520]; exact h_step_6250), aux_sym_1520]
      have hy0 : y ≠ 0 := by
        intro h0; rw [h0, map_zero] at huy; exact zero_ne_one huy
      refine hinf (a / b) b⁻¹ ?_ ?_ ?_ ?_
      · rw [norm_div, div_lt_one (lt_trans zero_lt_one h_step_27555)]
        exact lt_of_le_of_lt (le_max_left _ _) hB
      · rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h_step_27555
      · have e : x / y - algebraMap (PadicAlgCl p) F (a / b) =
            ((x - algebraMap (PadicAlgCl p) F a) * algebraMap (PadicAlgCl p) F b -
              algebraMap (PadicAlgCl p) F a * (y - algebraMap (PadicAlgCl p) F b)) /
              (y * algebraMap (PadicAlgCl p) F b) := by
          rw [map_div₀]; field_simp; ring
        rw [e, map_div₀, map_mul, huy, aux_sym_1520, one_mul, div_one]
        refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ?_)
        · rw [map_mul, aux_sym_1520, mul_one]; exact ha
        · rw [map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left' (alg_hom_le_of_valuation_lem_2 hu a)) h_step_6250
      · have e : y⁻¹ - algebraMap (PadicAlgCl p) F b⁻¹ =
            (algebraMap (PadicAlgCl p) F b - y) / (y * algebraMap (PadicAlgCl p) F b) := by
          rw [map_inv₀]; field_simp
        rw [e, map_div₀, map_mul, huy, aux_sym_1520, one_mul, div_one, Valuation.map_sub_swap]
        exact h_step_6250
  · push Not at hx
    have hx0 : u x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
    have aux_sym_8385 : u (algebraMap (PadicAlgCl p) F α * x + 1) ≤ u x :=
      (Valuation.map_add _ _ _).trans (max_le (by rw [map_mul]; exact mul_le_of_le_one_left' hα)
        (by rw [map_one]; exact hx.le))
    have hxy : u x < u y := by
      by_contra hc
      push Not at hc
      have e : x ^ 3 = y ^ 2 + (algebraMap (PadicAlgCl p) F α * x + 1) * y := by
        linear_combination (-1 : F) * heq
      have h2 : u (y ^ 2 + (algebraMap (PadicAlgCl p) F α * x + 1) * y) ≤ u x * u x :=
        (Valuation.map_add _ _ _).trans (max_le (by rw [map_pow, sq]; exact mul_le_mul' hc hc)
          (by rw [map_mul]; exact mul_le_mul' aux_sym_8385 hc))
      rw [← e, map_pow, show u x ^ 3 = u x * (u x * u x) by rw [pow_succ', sq]] at h2
      exact absurd h2 (not_le.2 (aux_lt_lem_401 hx (mul_ne_zero hx0 hx0)))
    have hy1 : 1 < u y := lt_trans hx hxy
    have hy0 : y ≠ 0 := by
      intro h0; rw [h0, map_zero] at hy1; simp at hy1
    refine hinf 0 0 (by simp) (by simp) ?_ ?_
    · rw [map_zero, sub_zero]
      apply aux_lt_lem_697 (b := u y)
      rw [← map_mul, div_mul_cancel₀ x hy0, one_mul]; exact hxy
    · rw [map_zero, sub_zero]
      apply aux_lt_lem_697 (b := u y)
      rw [← map_mul, inv_mul_cancel₀ hy0, map_one, one_mul]; exact hy1

namespace AuxNs1617

theorem of_alg_hom_lem_114 {K F : Type} [Field K] [IsAlgClosed K] [Field F]
    [Algebra K F] (g : F) (hg : g ∉ Set.range (algebraMap K F)) : Transcendental K g := by
  intro halg
  have aux_sym_8921 := IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible halg.isIntegral)
  obtain ⟨c, hc⟩ := RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one K g aux_sym_8921)
  exact hg ⟨c, hc⟩

theorem aux_eq_lem_4941 {K F : Type} [Field K] [Field F] [Algebra K F] (x : F)
    (hx : Transcendental K x) (halg : Algebra.IsAlgebraic K⟮x⟯ F) :
    Algebra.trdeg K F = 1 := by
  have hind : AlgebraicIndependent K (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.2 hx
  have hb : IsTranscendenceBasis K (fun _ : Unit => x) := by
    refine hind.isTranscendenceBasis_iff_isAlgebraic.2 ?_
    rw [Set.range_const]
    exact IntermediateField.isAlgebraic_adjoin_iff_top.1 halg
  rw [← hb.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Fintype.card_unit, Nat.cast_one]

theorem aux_lem_1703 {K F : Type} [Field K] [Field F] [Algebra K F] (x : F)
    (hx : Transcendental K x) (halg : Algebra.IsAlgebraic K⟮x⟯ F) (g : F)
    (hg : Transcendental K g) : Algebra.IsAlgebraic K⟮g⟯ F := by
  have hind : AlgebraicIndependent K (fun _ : Unit => g) :=
    algebraicIndependent_unique_type_iff.2 hg
  have hb : IsTranscendenceBasis K (fun _ : Unit => g) :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite (by
      rw [aux_eq_lem_4941 x hx halg, Cardinal.mk_fintype, Fintype.card_unit,
        Nat.cast_one])
  have := hb.isAlgebraic_field
  rwa [Set.range_const] at this

theorem of_alg_hom_lem_74 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (x : F)
    (hx : Transcendental K x) (hfin : FiniteDimensional K⟮x⟯ F) (g : F)
    (hg : g ∉ Set.range (algebraMap K F)) :
    Transcendental K g ∧ FiniteDimensional K⟮g⟯ F := by
  have hgt := of_alg_hom_lem_114 g hg
  refine ⟨hgt, ?_⟩
  have halg : Algebra.IsAlgebraic K⟮x⟯ F := Algebra.IsAlgebraic.of_finite K⟮x⟯ F
  have h_step_3772 := aux_lem_1703 x hx halg g hgt
  let M : IntermediateField K⟮g⟯ F := IntermediateField.adjoin K⟮g⟯ {x}
  have h_step_45233 : FiniteDimensional K⟮g⟯ M :=
    IntermediateField.adjoin.finiteDimensional (h_step_3772.isAlgebraic x).isIntegral
  have hle : K⟮x⟯ ≤ M.restrictScalars K := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.mem_adjoin_simple_self K⟮g⟯ x
  letI : Algebra K⟮x⟯ M := ((IntermediateField.inclusion hle).toRingHom : K⟮x⟯ →+* M).toAlgebra
  haveI : IsScalarTower K⟮x⟯ M F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional M F := Module.Finite.of_restrictScalars_finite K⟮x⟯ M F
  exact Module.Finite.trans M F

theorem ring_hom_alg_hom_eq_lem_20 {K F : Type} [Field K] [Field F] [Algebra K F] (z : F) (hz : Transcendental K z)
    (hfin : FiniteDimensional K⟮z⟯ F) :
    ∃ φ : RatFunc K →+* F, φ RatFunc.X = z ∧ (∀ c : K, φ (algebraMap K (RatFunc K) c) = algebraMap K F c) ∧
      letI := φ.toAlgebra
      FiniteDimensional (RatFunc K) F ∧ finrank (RatFunc K) F = finrank K⟮z⟯ F := by
  let e := RatFunc.algEquivOfTranscendental z hz
  let φ : RatFunc K →+* F := (algebraMap K⟮z⟯ F).comp e.toRingEquiv.toRingHom
  refine ⟨φ, ?_, ?_, ?_⟩
  · show ((e RatFunc.X : K⟮z⟯) : F) = z
    exact RatFunc.algEquivOfTranscendental_X z hz
  · intro c
    show ((e (algebraMap K (RatFunc K) c) : K⟮z⟯) : F) = algebraMap K F c
    rw [e.commutes]
    rfl
  · letI := φ.toAlgebra
    have hr : finrank (RatFunc K) F = finrank K⟮z⟯ F :=
      Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv (RingEquiv.refl F) rfl
    exact ⟨Module.finite_of_finrank_pos (hr ▸ Module.finrank_pos), hr⟩

theorem poly_ideal_eq_lem {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K[X] F] [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F]
    [FunctionField K F] (P : Ideal (FunctionField.ringOfIntegers K F))
    (hP : P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(X : K[X])})
      (FunctionField.ringOfIntegers K F)) :
    (Ideal.span {(X : K[X])}).inertiaDeg' P = 1 := by
  have hp0 : Ideal.span {(X : K[X])} ≠ ⊥ := by simp [X_ne_zero]
  have hmax : (Ideal.span {(X : K[X])}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
  haveI : Module.IsTorsionFree K[X] (FunctionField.ringOfIntegers K F) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.ringOfIntegers.algebraMap_injective K F)
  obtain ⟨hPp, hPl⟩ := (IsDedekindDomain.mem_primesOverFinset_iff hp0 _).mp hP
  haveI := hPp
  haveI := hPl
  have h_step_1237 : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P (Ideal.span {(X : K[X])})
  rw [Ideal.inertiaDeg'_algebraMap]
  letI := Ideal.Quotient.field (Ideal.span {(X : K[X])})
  letI := Ideal.Quotient.field P
  have e : (K[X] ⧸ Ideal.span {(X : K[X])}) ≃+* K :=
    (Ideal.quotEquivOfEq (by simp)).trans (quotientSpanXSubCAlgEquiv (0 : K)).toRingEquiv
  haveI : IsAlgClosed (K[X] ⧸ Ideal.span {(X : K[X])}) := IsAlgClosed.of_ringEquiv K _ e.symm
  exact Module.finrank_of_bijective_algebraMap IsAlgClosed.algebraMap_bijective_of_isIntegral

theorem poly_finrank_eq_lem_5 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [FunctionField K F] :
    ∑ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(X : K[X])}) (FunctionField.ringOfIntegers K F),
      (Ideal.span {(X : K[X])}).ramificationIdx' P = finrank (RatFunc K) F := by
  have hp0 : Ideal.span {(X : K[X])} ≠ ⊥ := by simp [X_ne_zero]
  have hmax : (Ideal.span {(X : K[X])}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
  haveI : Module.Finite K[X] (FunctionField.ringOfIntegers K F) :=
    IsIntegralClosure.finite K[X] (RatFunc K) F _
  rw [← Ideal.sum_ramification_inertia (FunctionField.ringOfIntegers K F) (RatFunc K) F hp0]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [poly_ideal_eq_lem P hP, mul_one]

def auxDef_10452 : ℤ →+ ℝ ×ₗ ℤ where
  toFun k := toLex ((0 : ℝ), k)
  map_zero' := rfl
  map_add' a b := by
    show toLex ((0 : ℝ), a + b) = toLex ((0 : ℝ) + 0, a + b)
    rw [add_zero]

def auxDef_4991 : WithZero (Multiplicative ℤ) →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative auxDef_10452)

theorem exp_lem_56 (k : ℤ) :
    auxDef_4991 (WithZero.exp k) =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl

theorem aux_iff_lem_776 (a b : WithZero (Multiplicative ℤ)) :
    auxDef_4991 a ≤ auxDef_4991 b ↔ a ≤ b := by
  induction a using WithZero.recZeroCoe with
  | zero => simp [auxDef_4991]
  | coe m =>
    induction b using WithZero.recZeroCoe with
    | zero => simp [auxDef_4991]
    | coe n =>
      have hm : (m : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd m) := rfl
      have hn : (n : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd n) := rfl
      rw [hm, hn, exp_lem_56, exp_lem_56, WithZero.exp_le_exp,
        WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
      simp

theorem exp_eq_lem_97 (k : ℤ) : aux_sym_9748 (auxDef_4991 (WithZero.exp k)) = -k := by
  simp [aux_sym_9748, exp_lem_56]

theorem aux_eq_zero_lem_721 (γ : WithZero (Multiplicative ℤ)) :
    aux_sym_6360 (auxDef_4991 γ) = 0 := by
  induction γ using WithZero.recZeroCoe with
  | zero => simp [aux_sym_6360, auxDef_4991]
  | coe m =>
    have hm : (m : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd m) := rfl
    rw [hm]
    simp [aux_sym_6360, exp_lem_56]

theorem valuation_poly_iff_lem {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] [Algebra K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FunctionField K F]
    (P : IsDedekindDomain.HeightOneSpectrum (FunctionField.ringOfIntegers K F)) :
    ∃ v : Valuation F Γ, aux_sym_9762 K v ∧ (∃ f, aux_sym_9748 (v f) = 1) ∧
      (∀ r : FunctionField.ringOfIntegers K F, v r ≤ 1) ∧ (∀ r : FunctionField.ringOfIntegers K F, v r < 1 ↔ r ∈ P.asIdeal) ∧
      aux_sym_9748 (v (algebraMap K[X] F X)) = (Ideal.span {(X : K[X])}).ramificationIdx' P.asIdeal := by
  classical
  have hmono : Monotone auxDef_4991 :=
    fun a b h => (aux_iff_lem_776 a b).2 h
  refine ⟨(P.valuation F).map auxDef_4991 hmono, ⟨fun g => ?_, fun c => ?_⟩, ?_,
    fun r => ?_, fun r => ?_, ?_⟩
  · rw [Valuation.map_apply]
    exact aux_eq_zero_lem_721 _
  · by_cases hc : c = 0
    · simp [hc, aux_sym_9748]
    · have hR : algebraMap K F c = algebraMap (FunctionField.ringOfIntegers K F) F
          (algebraMap K[X] (FunctionField.ringOfIntegers K F) (Polynomial.C c)) := by
        rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K[X] (RatFunc K) F,
          IsScalarTower.algebraMap_apply K (RatFunc K) F, RatFunc.algebraMap_C,
          RatFunc.algebraMap_eq_C]
      have hu : IsUnit (algebraMap K[X] (FunctionField.ringOfIntegers K F) (Polynomial.C c)) :=
        (Polynomial.isUnit_C.2 (Ne.isUnit hc)).map _
      have hnot : algebraMap K[X] (FunctionField.ringOfIntegers K F) (Polynomial.C c) ∉
          P.asIdeal := fun h => P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)
      rw [hR, Valuation.map_apply, (P.valuation_eq_one_iff_notMem (K := F)).2 hnot]
      show aux_sym_9748 (auxDef_4991 (WithZero.exp 0)) = 0
      rw [exp_eq_lem_97, neg_zero]
  · obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer F
    exact ⟨π, by rw [Valuation.map_apply, hπ, exp_eq_lem_97, neg_neg]⟩
  · have hr : (r : F) = algebraMap (FunctionField.ringOfIntegers K F) F r := rfl
    rw [hr, Valuation.map_apply, ← map_one auxDef_4991]
    exact hmono (P.valuation_le_one (K := F) r)
  · have hr : (r : F) = algebraMap (FunctionField.ringOfIntegers K F) F r := rfl
    rw [hr, Valuation.map_apply, ← map_one auxDef_4991, ← not_le,
      aux_iff_lem_776, not_le]
    exact P.valuation_lt_one_iff_mem (K := F) r
  · have hX : algebraMap K[X] F X = algebraMap (FunctionField.ringOfIntegers K F) F
        (algebraMap K[X] (FunctionField.ringOfIntegers K F) X) :=
      IsScalarTower.algebraMap_apply _ _ _ _
    have hr0 : algebraMap K[X] (FunctionField.ringOfIntegers K F) X ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (FunctionField.ringOfIntegers.algebraMap_injective K F)]
      exact Polynomial.X_ne_zero
    obtain ⟨n, aux_sym_6589⟩ : ∃ n : ℕ,
        P.intValuation (algebraMap K[X] (FunctionField.ringOfIntegers K F) X) =
          WithZero.exp (-(n : ℤ)) := ⟨_, P.intValuation_if_neg hr0⟩
    rw [hX, Valuation.map_apply, P.valuation_of_algebraMap, aux_sym_6589, exp_eq_lem_97, neg_neg]
    have he : (Ideal.span {(X : K[X])}).ramificationIdx' P.asIdeal = n := by
      apply Ideal.ramificationIdx'_spec
      · rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem,
          ← P.intValuation_le_pow_iff_mem, aux_sym_6589]
      · rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem,
          ← P.intValuation_le_pow_iff_mem, aux_sym_6589, WithZero.exp_le_exp]
        push_cast
        omega
    rw [he]

theorem iff_of_valuation_poly_lem_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] [Algebra K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FunctionField K F]
    (u : Valuation F Γ) (hu : aux_sym_9762 K u) (aux_sym_8036 : ∃ f, aux_sym_9748 (u f) ≠ 0)
    (P : IsDedekindDomain.HeightOneSpectrum (FunctionField.ringOfIntegers K F))
    (hR : ∀ r : FunctionField.ringOfIntegers K F, u r ≤ 1) (h_step_32599 : ∀ r : FunctionField.ringOfIntegers K F, u r < 1 ↔ r ∈ P.asIdeal) :
    ∀ f, u f ≤ 1 ↔ ∃ a b : FunctionField.ringOfIntegers K F, b ∉ P.asIdeal ∧ f = a / b := by
  intro f
  have hunit : ∀ b : FunctionField.ringOfIntegers K F, b ∉ P.asIdeal → u b = 1 := fun b hb =>
    le_antisymm (hR b) (not_lt.mp fun h => hb ((h_step_32599 b).mp h))
  have h_step_10306 : ∀ b : FunctionField.ringOfIntegers K F, b ∉ P.asIdeal → (b : F) ≠ 0 := by
    intro b hb h0
    apply hb
    have aux_sym_989 : b = 0 := by exact_mod_cast h0
    rw [aux_sym_989]
    exact P.asIdeal.zero_mem
  have e : ∀ r : FunctionField.ringOfIntegers K F,
      algebraMap (FunctionField.ringOfIntegers K F) F r = (r : F) := fun r => rfl
  constructor
  · intro hf
    obtain ⟨n, d, hnd | hnd⟩ :=
      IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq (K := F) P f
    · rw [e, e] at hnd
      exact ⟨n, d, d.2, eq_div_of_mul_eq (h_step_10306 _ d.2) hnd⟩
    · rw [e, e] at hnd
      by_cases hn : n ∈ P.asIdeal
      · exfalso
        have h1 := congrArg u hnd
        rw [map_mul, hunit _ d.2] at h1
        have h2 : u f * u n < 1 :=
          calc u f * u n ≤ 1 * u n := by gcongr
            _ = u n := one_mul _
            _ < 1 := (h_step_32599 n).mpr hn
        rw [h1] at h2
        exact lt_irrefl _ h2
      · exact ⟨d, n, hn, eq_div_of_mul_eq (h_step_10306 _ hn) hnd⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [map_div₀, hunit b hb, div_one]
    exact hR a

theorem poly_alg_hom_le_of_valuation_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F] [Algebra K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    (u : Valuation F Γ) (hu : aux_sym_9762 K u) (hX : u (algebraMap K[X] F X) ≤ 1) (q : K[X]) :
    u (algebraMap K[X] F q) ≤ 1 := by
  induction q using Polynomial.induction_on with
  | C a =>
    have e : algebraMap K[X] F (Polynomial.C a) = algebraMap K F a := by
      rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) F,
        IsScalarTower.algebraMap_apply K (RatFunc K) F, RatFunc.algebraMap_C,
        RatFunc.algebraMap_eq_C]
    rw [e]; exact alg_hom_le_of_valuation_lem_2 hu a
  | add p q hp hq => rw [map_add]; exact (Valuation.map_add _ _ _).trans (max_le hp hq)
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul]; exact mul_le_one' h hX

theorem le_of_valuation_poly_lem_5 {K F : Type} [Field K] [Field F] [Algebra K[X] F]
    (u : Valuation F Γ) (aux_sym_10215 : ∀ q : K[X], u (algebraMap K[X] F q) ≤ 1) (f : F)
    (hf : IsIntegral K[X] f) : u f ≤ 1 := by
  by_contra hf1
  push Not at hf1
  obtain ⟨p, hm, h0⟩ := hf
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one,
    one_mul] at h0
  have aux_sym_706 : u f ≠ 0 := ne_of_gt (lt_trans zero_lt_one hf1)
  have aux_sym_8036 : u (f ^ p.natDegree) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero _ aux_sym_706
  have hlt := Valuation.map_sum_lt u (s := Finset.range p.natDegree)
    (f := fun i => algebraMap K[X] F (p.coeff i) * f ^ i) aux_sym_8036 (by
      intro i hi
      rw [map_mul, map_pow, map_pow]
      calc u (algebraMap K[X] F (p.coeff i)) * u f ^ i ≤ u f ^ i :=
            mul_le_of_le_one_left' (aux_sym_10215 _)
        _ < u f ^ p.natDegree := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
          rw [hk, add_assoc, pow_add, mul_comm]
          exact aux_lt_lem_401 (one_lt_pow' hf1 k.succ_ne_zero)
            (pow_ne_zero _ aux_sym_706))
  rw [eq_neg_of_add_eq_zero_right h0, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt


theorem iff_of_valuation_poly_lem {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] [Algebra K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FunctionField K F]
    (u : Valuation F Γ) (hu : aux_sym_9762 K u) (aux_sym_8036 : ∃ f, aux_sym_9748 (u f) ≠ 0)
    (hX : u (algebraMap K[X] F X) ≤ 1) :
    (∀ r : FunctionField.ringOfIntegers K F, u r ≤ 1) ∧
      ∃ P : IsDedekindDomain.HeightOneSpectrum (FunctionField.ringOfIntegers K F), ∀ r : FunctionField.ringOfIntegers K F, u r < 1 ↔ r ∈ P.asIdeal := by
  have aux_sym_10215 := poly_alg_hom_le_of_valuation_lem_2 u hu hX
  have hR : ∀ r : FunctionField.ringOfIntegers K F, u r ≤ 1 :=
    fun r => le_of_valuation_poly_lem_5 u aux_sym_10215 r r.2
  refine ⟨hR, ?_⟩
  obtain ⟨g, hg0, hg⟩ : ∃ g : F, g ≠ 0 ∧ u g < 1 := by
    obtain ⟨f, hf⟩ := aux_sym_8036
    have aux_sym_706 : f ≠ 0 := by rintro rfl; simp [aux_sym_9748] at hf
    have hf1 : u f ≠ 1 := by intro h; rw [h] at hf; exact hf aux_sym_7557.2
    rcases lt_or_gt_of_ne hf1 with h | h
    · exact ⟨f, aux_sym_706, h⟩
    · refine ⟨f⁻¹, inv_ne_zero aux_sym_706, ?_⟩
      apply aux_lt_lem_697 (b := u f)
      rw [← map_mul, inv_mul_cancel₀ aux_sym_706, map_one, one_mul]
      exact h
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (FunctionField.ringOfIntegers K F)) g
  have aux_sym_989 : (b : FunctionField.ringOfIntegers K F) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  have hbF : ((b : FunctionField.ringOfIntegers K F) : F) ≠ 0 := by
    intro h; apply aux_sym_989; exact Subtype.ext h
  have hab' : g * ((b : FunctionField.ringOfIntegers K F) : F) = (a : F) := hab
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hg0
    have : g * ((b : FunctionField.ringOfIntegers K F) : F) = 0 := by rw [hab']; rfl
    exact (mul_eq_zero.1 this).resolve_right hbF
  have ha : u (a : F) < 1 := by
    rw [← hab', map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (hR _)) hg
  let P : Ideal (FunctionField.ringOfIntegers K F) :=
    { carrier := {r | u (r : F) < 1}
      add_mem' := fun {x y} hx hy => by
        show u ((x : F) + (y : F)) < 1
        exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
      zero_mem' := by show u ((0 : FunctionField.ringOfIntegers K F) : F) < 1; simp
      smul_mem' := fun c x hx => by
        show u ((c : F) * (x : F)) < 1
        rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hR c)) hx }
  have h_step_50477 : P.IsPrime :=
    { ne_top' := by
        rw [Ideal.ne_top_iff_one]
        show ¬ u ((1 : FunctionField.ringOfIntegers K F) : F) < 1
        simp
      mem_or_mem' := fun {x y} hxy => by
        have h : u (x : F) * u (y : F) < 1 := by
          rw [← map_mul]; exact hxy
        exact aux_sym_1408 (hR x) (hR y) h }
  have hPb : P ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨a, ha, ha0⟩
  exact ⟨⟨P, h_step_50477, hPb⟩, fun r => Iff.rfl⟩

theorem iff_of_valuation_lem_9 {F : Type} [Field F] (u v : Valuation F Γ)
    (hu : ∀ g, aux_sym_6360 (u g) = 0) (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0) (h : ∀ f, u f ≤ 1 ↔ v f ≤ 1)
    (π π' : F) (hπ : aux_sym_9748 (u π) = 1) (hπ' : aux_sym_9748 (v π') = 1) (f : F) : u f < 1 ↔ v f < 1 := by
  by_cases hf : f = 0
  · simp [hf]
  rw [aux_iff_lem_420 ((Valuation.ne_zero_iff u).2 hf) (hu f),
    aux_iff_lem_420 ((Valuation.ne_zero_iff v).2 hf) (aux_sym_6589 f),
    eq_of_valuation_lem_169 u v hu aux_sym_6589 h π π' hπ hπ' f]

theorem poly_finrank_lt_of_valuation_lem {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] [Algebra K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FunctionField K F]
    (T : Type) (u : T → Valuation F Γ) (hP : ∀ t, aux_sym_9762 K (u t))
    (h1 : ∀ t, ∃ f, aux_sym_9748 (u t f) = 1) (hd : ∀ t t', (∀ f, u t f ≤ 1 ↔ u t' f ≤ 1) → t = t')
    (hc : ∀ v : Valuation F Γ, aux_sym_9762 K v → (∃ f, aux_sym_9748 (v f) ≠ 0) → ∃ t, ∀ f, v f ≤ 1 ↔ u t f ≤ 1) :
    {t | u t (algebraMap K[X] F X) < 1}.Finite ∧
      ∑ᶠ (t : T) (_ : u t (algebraMap K[X] F X) < 1), aux_sym_9748 (u t (algebraMap K[X] F X)) =
        (finrank (RatFunc K) F : ℤ) := by
  classical
  set aux_sym_10491 : F := algebraMap K[X] F X with h_step_35875
  set I : Ideal K[X] := Ideal.span {(X : K[X])} with hI
  have hIm : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
  have h_step_7938 : I ≠ ⊥ := by
    rw [hI, Ne, Ideal.span_singleton_eq_bot]; exact Polynomial.X_ne_zero
  have h_step_10095 : aux_sym_10491 ≠ 0 := by
    rw [h_step_35875, IsScalarTower.algebraMap_apply K[X] (RatFunc K) F]
    exact (_root_.map_ne_zero _).2 ((_root_.map_ne_zero_iff _
      (IsFractionRing.injective K[X] (RatFunc K))).2 Polynomial.X_ne_zero)
  have h_step_9763 : Function.Injective (algebraMap K[X] F) := by
    rw [IsScalarTower.algebraMap_eq K[X] (RatFunc K) F, RingHom.coe_comp]
    exact (algebraMap (RatFunc K) F).injective.comp (IsFractionRing.injective K[X] (RatFunc K))
  haveI : FaithfulSMul K[X] F := (faithfulSMul_iff_algebraMap_injective K[X] F).2 h_step_9763
  haveI : Module.IsTorsionFree K[X] F := inferInstance
  haveI : Module.IsTorsionFree K[X] (FunctionField.ringOfIntegers K F) :=
    Subalgebra.instIsTorsionFree _
  have aux_sym_8036 : ∀ t, ∃ f, aux_sym_9748 (u t f) ≠ 0 := fun t => by
    obtain ⟨f, hf⟩ := h1 t; exact ⟨f, by rw [hf]; exact one_ne_zero⟩
  have hF : ∀ t, u t aux_sym_10491 < 1 → (∀ r : FunctionField.ringOfIntegers K F, u t r ≤ 1) ∧
      ∃ P : IsDedekindDomain.HeightOneSpectrum (FunctionField.ringOfIntegers K F),
        ∀ r : FunctionField.ringOfIntegers K F, u t r < 1 ↔ r ∈ P.asIdeal :=
    fun t ht => iff_of_valuation_poly_lem (u t) (hP t) (aux_sym_8036 t) ht.le
  choose P h_step_26073 using fun t (ht : u t aux_sym_10491 < 1) => (hF t ht).2
  let aux_sym_10361 : FunctionField.ringOfIntegers K F := algebraMap K[X] _ X
  have hXR : ((aux_sym_10361 : FunctionField.ringOfIntegers K F) : F) = aux_sym_10491 := rfl
  have h_step_9533 : ∀ t (ht : u t aux_sym_10491 < 1), aux_sym_10361 ∈ (P t ht).asIdeal := fun t ht =>
    (h_step_26073 t ht aux_sym_10361).1 (by rw [hXR]; exact ht)
  have hmem : ∀ t (ht : u t aux_sym_10491 < 1),
      (P t ht).asIdeal ∈
        IsDedekindDomain.primesOverFinset I (FunctionField.ringOfIntegers K F) := by
    intro t ht
    rw [IsDedekindDomain.mem_primesOverFinset_iff h_step_7938]
    refine ⟨(P t ht).isPrime, ⟨?_⟩⟩
    refine hIm.eq_of_le ((P t ht).isPrime.comap _).ne_top ?_
    rw [hI, Ideal.span_le, Set.singleton_subset_iff]
    exact h_step_9533 t ht
  have h_step_35653 : ∀ t (ht : u t aux_sym_10491 < 1) f, u t f ≤ 1 ↔ ∃ a b : FunctionField.ringOfIntegers K F,
      b ∉ (P t ht).asIdeal ∧ f = a / b := fun t ht =>
    iff_of_valuation_poly_lem_2 (u t) (hP t) (aux_sym_8036 t) (P t ht) (hF t ht).1 (h_step_26073 t ht)
  have aux_sym_1338 : ∀ t (ht : u t aux_sym_10491 < 1),
      aux_sym_9748 (u t aux_sym_10491) = (I.ramificationIdx' (P t ht).asIdeal : ℤ) := by
    intro t ht
    obtain ⟨v, aux_sym_10432, ⟨aux_sym_1305, aux_sym_706⟩, h_step_51284, h_step_41411, h_step_46553⟩ := valuation_poly_iff_lem (K := K) (F := F) (P t ht)
    have h_step_52254 := iff_of_valuation_poly_lem_2 v aux_sym_10432 ⟨aux_sym_1305, by rw [aux_sym_706]; exact one_ne_zero⟩ (P t ht) h_step_51284 h_step_41411
    have h_step_44515 : ∀ f, u t f ≤ 1 ↔ v f ≤ 1 := fun f => by rw [h_step_35653 t ht f, h_step_52254 f]
    obtain ⟨π, hπ⟩ := h1 t
    rw [eq_of_valuation_lem_169 (u t) v (hP t).1 aux_sym_10432.1 h_step_44515 π aux_sym_1305 hπ aux_sym_706 aux_sym_10491, h_step_46553]
  let g : T → Ideal (FunctionField.ringOfIntegers K F) :=
    fun t => if ht : u t aux_sym_10491 < 1 then (P t ht).asIdeal else ⊥
  have hg : ∀ t (ht : u t aux_sym_10491 < 1), g t = (P t ht).asIdeal := fun t ht => by
    simp only [g, dif_pos ht]
  have hinj : ∀ t (ht : u t aux_sym_10491 < 1) t' (ht' : u t' aux_sym_10491 < 1), g t = g t' → t = t' := by
    intro t ht t' ht' he
    rw [hg t ht, hg t' ht'] at he
    apply hd
    intro f
    rw [h_step_35653 t ht f, h_step_35653 t' ht' f, he]
  have hfin : {t | u t aux_sym_10491 < 1}.Finite := by
    refine Set.Finite.of_finite_image (f := g) ((IsDedekindDomain.primesOverFinset I
      (FunctionField.ringOfIntegers K F)).finite_toSet.subset ?_) ?_
    · rintro _ ⟨t, ht, rfl⟩
      rw [Finset.mem_coe, hg t ht]; exact hmem t ht
    · intro t ht t' ht' he; exact hinj t ht t' ht' he
  refine ⟨hfin, ?_⟩
  have hC := congrArg (Nat.cast : ℕ → ℤ) (poly_finrank_eq_lem_5 (K := K) (F := F))
  push_cast at hC
  rw [← hC]
  change ∑ᶠ t ∈ {t | u t aux_sym_10491 < 1}, aux_sym_9748 (u t aux_sym_10491) = _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.sum_bij (fun t _ => g t) ?_ ?_ ?_ ?_
  · intro t ht
    have ht' : u t aux_sym_10491 < 1 := hfin.mem_toFinset.1 ht
    rw [hg t ht']; exact hmem t ht'
  · intro t ht t' ht' he
    exact hinj t (hfin.mem_toFinset.1 ht) t' (hfin.mem_toFinset.1 ht') he
  · intro Q hQ
    have h_step_3913 := (IsDedekindDomain.mem_primesOverFinset_iff h_step_7938 _).1 hQ
    haveI hQp : Q.IsPrime := h_step_3913.1
    have hQl : I = Q.under K[X] := h_step_3913.2.1
    have h_step_3155 : aux_sym_10361 ∈ Q := by
      have : (X : K[X]) ∈ Q.under K[X] := by
        rw [← hQl, hI]; exact Ideal.subset_span rfl
      exact this
    have hQb : Q ≠ ⊥ := by
      intro h0; rw [h0, Ideal.mem_bot] at h_step_3155
      apply h_step_10095; rw [← hXR, h_step_3155]; rfl
    let Q' : IsDedekindDomain.HeightOneSpectrum (FunctionField.ringOfIntegers K F) := ⟨Q, hQp, hQb⟩
    obtain ⟨v, aux_sym_10432, ⟨aux_sym_1305, aux_sym_706⟩, h_step_51284, h_step_41411, -⟩ := valuation_poly_iff_lem (K := K) (F := F) Q'
    obtain ⟨t, ht⟩ := hc v aux_sym_10432 ⟨aux_sym_1305, by rw [aux_sym_706]; exact one_ne_zero⟩
    obtain ⟨π, hπ⟩ := h1 t
    have hlt := iff_of_valuation_lem_9 v (u t) aux_sym_10432.1 (hP t).1 ht aux_sym_1305 π aux_sym_706 hπ
    have htX : u t aux_sym_10491 < 1 := by rw [← hlt, ← hXR]; exact (h_step_41411 aux_sym_10361).2 h_step_3155
    refine ⟨t, hfin.mem_toFinset.2 htX, ?_⟩
    show g t = Q
    rw [hg t htX]
    ext r
    rw [← h_step_26073 t htX r, ← hlt]
    exact h_step_41411 r
  · intro t ht
    rw [hg t (hfin.mem_toFinset.1 ht)]
    exact aux_sym_1338 t (hfin.mem_toFinset.1 ht)

theorem aux_eq_lem_7476 {K F : Type} [Field K] [Field F] [Algebra K F] (g : F) :
    K⟮g⁻¹⟯ = K⟮g⟯ := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self K g)
  · rw [IntermediateField.adjoin_simple_le_iff]
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self K g⁻¹)

theorem finrank_sum_lt_of_valuation_lem {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (x : F) (hx : Transcendental K x) (hfin : FiniteDimensional K⟮x⟯ F) (T : Type)
    (u : T → Valuation F Γ) (hP : ∀ t, aux_sym_9762 K (u t)) (h1 : ∀ t, ∃ f, aux_sym_9748 (u t f) = 1)
    (hd : ∀ t t', (∀ f, u t f ≤ 1 ↔ u t' f ≤ 1) → t = t')
    (hc : ∀ v : Valuation F Γ, aux_sym_9762 K v → (∃ f, aux_sym_9748 (v f) ≠ 0) → ∃ t, ∀ f, v f ≤ 1 ↔ u t f ≤ 1)
    (z : F) (hz : z ∉ Set.range (algebraMap K F)) :
    {t | u t z < 1}.Finite ∧
      ∑ᶠ (t : T) (_ : u t z < 1), aux_sym_9748 (u t z) = (finrank K⟮z⟯ F : ℤ) := by
  obtain ⟨hzt, hzf⟩ := of_alg_hom_lem_74 x hx hfin z hz
  obtain ⟨φ, h_step_13949, hφc, hφ⟩ := ring_hom_alg_hom_eq_lem_20 z hzt hzf
  letI : Algebra (RatFunc K) F := φ.toAlgebra
  obtain ⟨hfd, hrk⟩ := hφ
  letI : Algebra K[X] F :=
    ((algebraMap (RatFunc K) F).comp (algebraMap K[X] (RatFunc K))).toAlgebra
  haveI : IsScalarTower K[X] (RatFunc K) F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower K (RatFunc K) F :=
    IsScalarTower.of_algebraMap_eq (fun c => (hφc c).symm)
  haveI : FunctionField K F := hfd
  have hX : algebraMap K[X] F X = z := by
    show φ (algebraMap K[X] (RatFunc K) X) = z
    rw [RatFunc.algebraMap_X, h_step_13949]
  have hG := poly_finrank_lt_of_valuation_lem T u hP h1 hd hc
  rw [hX, hrk] at hG
  exact hG

theorem sum_ne_zero_of_valuation_lem {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x) (hfin : FiniteDimensional K⟮x⟯ F) (T : Type)
    (u : T → Valuation F Γ) (hP : ∀ t, aux_sym_9762 K (u t)) (h1 : ∀ t, ∃ f, aux_sym_9748 (u t f) = 1)
    (hd : ∀ t t', (∀ f, u t f ≤ 1 ↔ u t' f ≤ 1) → t = t')
    (hc : ∀ v : Valuation F Γ, aux_sym_9762 K v → (∃ f, aux_sym_9748 (v f) ≠ 0) → ∃ t, ∀ f, v f ≤ 1 ↔ u t f ≤ 1) :
    ∀ g : F, g ≠ 0 → {t | aux_sym_9748 (u t g) ≠ 0}.Finite ∧ ∑ᶠ t, aux_sym_9748 (u t g) = 0 := by
  intro g hg0
  by_cases aux_sym_8786 : g ∈ Set.range (algebraMap K F)
  · obtain ⟨c, rfl⟩ := aux_sym_8786
    have h0 : ∀ t, aux_sym_9748 (u t (algebraMap K F c)) = 0 := fun t => (hP t).2 c
    simp [h0]
  have h_step_11930 : g⁻¹ ∉ Set.range (algebraMap K F) := by
    rintro ⟨c, hc'⟩
    exact aux_sym_8786 ⟨c⁻¹, by rw [map_inv₀, hc', inv_inv]⟩
  obtain ⟨hA, hsA⟩ := finrank_sum_lt_of_valuation_lem x hx hfin T u hP h1 hd hc g aux_sym_8786
  obtain ⟨hB, hsB⟩ := finrank_sum_lt_of_valuation_lem x hx hfin T u hP h1 hd hc g⁻¹ h_step_11930
  rw [aux_eq_lem_7476] at hsB
  have hinv : ∀ t, aux_sym_9748 (u t g⁻¹) = -aux_sym_9748 (u t g) := fun t => by
    rw [map_inv₀]; exact (aux_eq_lem_5639 _).2
  have hlt : ∀ t, u t g < 1 ↔ 0 < aux_sym_9748 (u t g) := fun t =>
    aux_iff_lem_420 ((Valuation.ne_zero_iff _).2 hg0) ((hP t).1 g)
  have hlt' : ∀ t, u t g⁻¹ < 1 ↔ aux_sym_9748 (u t g) < 0 := fun t => by
    rw [aux_iff_lem_420 ((Valuation.ne_zero_iff _).2 (inv_ne_zero hg0)) ((hP t).1 _),
      hinv]
    omega
  have h_step_10179 : {t | aux_sym_9748 (u t g) ≠ 0} = {t | u t g < 1} ∪ {t | u t g⁻¹ < 1} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_union, hlt, hlt']
    omega
  refine ⟨h_step_10179 ▸ hA.union hB, ?_⟩
  have hdis : Disjoint {t | u t g < 1} {t | u t g⁻¹ < 1} := by
    rw [Set.disjoint_left]
    intro t h h'
    have a := (hlt t).1 h
    have b := (hlt' t).1 h'
    omega
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq' _ _ ({t | u t g < 1} ∪ {t | u t g⁻¹ < 1})
    (fun t ht => by simp only [Set.mem_univ, true_iff, ← h_step_10179]; exact ht),
    finsum_mem_union hdis hA hB]
  have eB : ∑ᶠ t ∈ {t | u t g⁻¹ < 1}, aux_sym_9748 (u t g) = -∑ᶠ t ∈ {t | u t g⁻¹ < 1}, aux_sym_9748 (u t g⁻¹) := by
    rw [← finsum_mem_neg_distrib _ hB]
    exact finsum_mem_congr rfl (fun t _ => by rw [hinv, neg_neg])
  rw [eB]
  simp only [Set.mem_ofPred_eq]
  rw [hsA, hsB]
  ring

end AuxNs1617


theorem AuxNs1617 (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (hl : normDef_18 p l) (hD : aux_decl_799 D α x y) (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (hF : aux_decl_37 D)
    (hE : ∀ i : aux_sym_3628 α, AuxNs454 (aux_sym_364 x y i) (0 : PadicAlgCl p) (aux_sym_3138 x y i) (aux_sym_2595 i))
    (H : ∀ i : aux_sym_3628 α, AuxStruct121 l D (aux_sym_364 x y i) (0 : PadicAlgCl p)) (hH : ∀ i : aux_sym_3628 α, (H i).toAuxStruct28.AuxNs1035 (aux_sym_3138 x y i))
    (hP : ∀ i : aux_sym_3628 α, AuxNs3358 (aux_sym_364 x y i) (0 : PadicAlgCl p) (aux_sym_3138 x y i))
    (w : aux_sym_3628 α → Valuation F Γ) (hw : ∀ i : aux_sym_3628 α, (H i).Germ true (w i)) (hwa : ∀ i : aux_sym_3628 α, aux_sym_49 p (w i) ((H i).δ 0))
    (hwv : ∀ (i : aux_sym_3628 α) g, ∃ t : PadicAlgCl p, aux_sym_6360 (w i g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0))
    (hwr : ∀ (i : aux_sym_3628 α) g, w i g ≤ 1 → ∃ t : PadicAlgCl p, w i (g - algebraMap (PadicAlgCl p) F t) < 1) :
    ∀ g, {i | aux_sym_9748 (w i g) ≠ 0}.Finite ∧ ∑ᶠ i, aux_sym_9748 (w i g) = 0 := by
  have hA := finrank_ne_zero_of_derivation_prime_lem p F D α x y hD
  exact sum_ne_zero_of_valuation_derivation_lem p F D l α x y hA.1 H hH w hw
    (valuation_iff_of_derivation_prime_lem_2 p F D l α x y hl hD h1 h2 hF hE H hH hP)
    (fun T u h_step_32599 h_step_44778 hdu hcu => AuxNs1617.sum_ne_zero_of_valuation_lem x hD.free
      (Module.finite_of_finrank_eq_succ hA.2.2.2.1) T u h_step_32599 h_step_44778 hdu hcu)

theorem aux_sym_5195 {γ : Γ} (h : γ ≠ 0) :
    γ ≤ 1 ↔ aux_sym_6360 γ < 0 ∨ (aux_sym_6360 γ = 0 ∧ 0 ≤ aux_sym_9748 γ) := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h
  | coe m =>
    simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    rw [show (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_le_coe]
    change Multiplicative.toAdd m ≤ (0 : ℝ ×ₗ ℤ) ↔ _
    rw [Prod.Lex.le_iff]
    change _ < (0 : ℝ) ∨ _ = (0 : ℝ) ∧ _ ≤ (0 : ℤ) ↔ _
    constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h1, by omega⟩

theorem aux_sym_7304 {γ : Γ} (h : γ ≠ 0) :
    γ < 1 ↔ aux_sym_6360 γ < 0 ∨ (aux_sym_6360 γ = 0 ∧ 0 < aux_sym_9748 γ) := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h
  | coe m =>
    simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    rw [show (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_lt_coe]
    change Multiplicative.toAdd m < (0 : ℝ ×ₗ ℤ) ↔ _
    rw [Prod.Lex.lt_iff]
    change _ < (0 : ℝ) ∨ _ = (0 : ℝ) ∧ _ < (0 : ℤ) ↔ _
    constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h1, by omega⟩

theorem alg_hom_le_of_valuation_derivation_lem_11 (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (hl : normDef_18 p l) (hD : aux_decl_799 D α x y) (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (hF : aux_decl_37 D)
    (hE : ∀ i : aux_sym_3628 α, AuxNs454 (aux_sym_364 x y i) (0 : PadicAlgCl p) (aux_sym_3138 x y i) (aux_sym_2595 i))
    (H : ∀ i : aux_sym_3628 α, AuxStruct121 l D (aux_sym_364 x y i) (0 : PadicAlgCl p)) (hH : ∀ i : aux_sym_3628 α, (H i).toAuxStruct28.AuxNs1035 (aux_sym_3138 x y i))
    (hP : ∀ i : aux_sym_3628 α, AuxNs3358 (aux_sym_364 x y i) (0 : PadicAlgCl p) (aux_sym_3138 x y i))
    (w : aux_sym_3628 α → Valuation F Γ) (hw : ∀ i : aux_sym_3628 α, (H i).Germ true (w i)) (hwa : ∀ i : aux_sym_3628 α, aux_sym_49 p (w i) ((H i).δ 0))
    (hwv : ∀ (i : aux_sym_3628 α) g, ∃ t : PadicAlgCl p, aux_sym_6360 (w i g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0))
    (hwr : ∀ (i : aux_sym_3628 α) g, w i g ≤ 1 → ∃ t : PadicAlgCl p, w i (g - algebraMap (PadicAlgCl p) F t) < 1) :
    ∀ g, (∀ i, w i g ≤ 1) → ∃ c : PadicAlgCl p, aux_sym_2442 (w none) (g - algebraMap (PadicAlgCl p) F c) < 1 := by
  have h_step_53596 := fun i => alg_hom_norm_eq_zero_of_valuation_lem_2 p F D l (aux_sym_364 x y i) (aux_sym_3138 x y i) (aux_sym_2595 i) (hE i) (H i) (hH i) (w i)
    (hw i)
  have hG := eq_of_valuation_derivation_lem_17 p F D l α x y hl hD h1 h2 hF hE H hH hP w hw hwa hwv hwr
  have hS := AuxNs1617 p F D l α x y hl hD h1 h2 hF hE H hH hP w hw hwa hwv hwr
  intro g hg
  by_cases hlt : aux_sym_6360 (w none g) < 0
  · refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    exact lt_of_valuation_lem_5 (w none) hlt
  obtain ⟨t, ht⟩ := hwr none g (hg none)
  refine ⟨t, ?_⟩
  by_cases h0 : g - algebraMap (PadicAlgCl p) F t = 0
  · rw [h0, eq_of_valuation_lem_324, map_zero, map_zero]
    exact zero_lt_one
  apply lt_of_valuation_lem_5
  by_contra hnl
  have aux_sym_1930 : w none (g - algebraMap (PadicAlgCl p) F t) ≠ 0 := ((w none).ne_zero_iff).2 h0
  obtain ⟨h_step_17229, aux_sym_1338⟩ : aux_sym_6360 (w none (g - algebraMap (PadicAlgCl p) F t)) = 0 ∧
      0 < aux_sym_9748 (w none (g - algebraMap (PadicAlgCl p) F t)) := by
    rcases (aux_sym_7304 aux_sym_1930).1 ht with h3 | h3
    · exact absurd h3 hnl
    · exact h3
  have aux_sym_1982 : w none (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    have := (w none).map_sub g (g - algebraMap (PadicAlgCl p) F t)
    rw [sub_sub_cancel] at this
    exact this.trans (max_le (hg none) ht.le)
  have hti : ∀ i, w i (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    intro i
    by_cases aux_sym_9449 : algebraMap (PadicAlgCl p) F t = 0
    · rw [aux_sym_9449, map_zero]; exact zero_le
    have hn1 : w none (algebraMap (PadicAlgCl p) F t) ≠ 0 := ((w none).ne_zero_iff).2 aux_sym_9449
    have hni : w i (algebraMap (PadicAlgCl p) F t) ≠ 0 := ((w i).ne_zero_iff).2 aux_sym_9449
    have hle : aux_sym_6360 (w none (algebraMap (PadicAlgCl p) F t)) ≤ 0 := by
      rcases (aux_sym_5195 hn1).1 aux_sym_1982 with h3 | h3
      · exact h3.le
      · exact h3.1.le
    have heq : aux_sym_6360 (w i (algebraMap (PadicAlgCl p) F t)) =
        aux_sym_6360 (w none (algebraMap (PadicAlgCl p) F t)) := by
      rw [((h_step_53596 i).1 t).1, ((h_step_53596 none).1 t).1]
    rw [aux_sym_5195 hni, heq, ((h_step_53596 i).1 t).2]
    rcases hle.lt_or_eq with h3 | h3
    · exact Or.inl h3
    · exact Or.inr ⟨h3, le_rfl⟩
  have hnn : ∀ i, 0 ≤ aux_sym_9748 (w i (g - algebraMap (PadicAlgCl p) F t)) := by
    intro i
    have hle : w i (g - algebraMap (PadicAlgCl p) F t) ≤ 1 :=
      ((w i).map_sub _ _).trans (max_le (hg i) (hti i))
    have hni : w i (g - algebraMap (PadicAlgCl p) F t) ≠ 0 := ((w i).ne_zero_iff).2 h0
    have hli : aux_sym_6360 (w i (g - algebraMap (PadicAlgCl p) F t)) = 0 := by
      rw [hG i none]; exact h_step_17229
    rcases (aux_sym_5195 hni).1 hle with h3 | h3
    · rw [hli] at h3; exact absurd h3 (lt_irrefl 0)
    · exact h3.2
  have hpos := finsum_pos (f := fun i => aux_sym_9748 (w i (g - algebraMap (PadicAlgCl p) F t))) hnn
    ⟨none, aux_sym_1338⟩ (hS _).1
  rw [(hS _).2] at hpos
  exact lt_irrefl 0 hpos

theorem aux_eq_lem_4326 (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (aux_sym_6360 γ, -aux_sym_9748 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h
  | coe m =>
    simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_neg]
    rfl

theorem alg_hom_eq_of_valuation_lem_27 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : aux_sym_9762 K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 := by
  have h0 : u (algebraMap K F c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).2 hc
  rw [aux_eq_lem_4326 _ h0, hu.1, hu.2 c, neg_zero]
  rfl

theorem alg_hom_le_of_valuation_lem_15 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : aux_sym_9762 K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (alg_hom_eq_of_valuation_lem_27 hu hc).le

theorem lt_of_valuation_lem_150 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : aux_sym_9762 K u) {g : F} (aux_sym_1338 : aux_sym_9748 (u g) = 1) : u g < 1 := by
  have h0 : u g ≠ 0 := by
    intro h; rw [h] at aux_sym_1338; simp [aux_sym_9748] at aux_sym_1338
  rw [aux_eq_lem_4326 _ h0, hu.1 g, aux_sym_1338, show (1 : Γ) = ((Multiplicative.ofAdd
    (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_lt_coe,
    Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨rfl, by norm_num⟩

theorem lt_of_valuation_lem_105 {F : Type} [Field F] {u : Valuation F Γ} {a b : F} (ha : u a < 1)
    (hb : u b ≤ 1) : u (a * b) < 1 := by
  rw [map_mul]
  calc u a * u b ≤ u a * 1 := mul_le_mul_right hb _
    _ < 1 := by rw [mul_one]; exact ha

theorem lt_of_valuation_lem_136 {F : Type} [Field F] {u : Valuation F Γ} {a b : F} (ha : u a < 1)
    (hb : u b < 1) : u (a - b) < 1 := by
  rw [sub_eq_add_neg]
  exact u.map_add_lt ha (by rwa [Valuation.map_neg])

theorem le_of_valuation_lem_385 {F : Type} [Field F] {u : Valuation F Γ} {a b : F} (ha : u a ≤ 1)
    (hb : u b ≤ 1) : u (a + b) ≤ 1 :=
  (u.map_add a b).trans (max_le ha hb)

theorem le_of_valuation_lem_423 {F : Type} [Field F] {u : Valuation F Γ} {a b : F} (ha : u a ≤ 1)
    (hb : u b ≤ 1) : u (a * b) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' ha hb

theorem lt_of_valuation_lem_88 {F : Type} [Field F] {u : Valuation F Γ} {s t : F} (hs : u s ≤ 1)
    (ht : u t ≤ 1) (h : u (s - t) < 1) : ∀ n : ℕ, u (s ^ n - t ^ n) < 1
  | 0 => by simp
  | n + 1 => by
    have e : s ^ (n + 1) - t ^ (n + 1) = (s ^ n - t ^ n) * s + (s - t) * t ^ n := by ring
    rw [e]
    refine u.map_add_lt (lt_of_valuation_lem_105 (lt_of_valuation_lem_88 hs ht h n) hs)
      (lt_of_valuation_lem_105 h ?_)
    rw [map_pow]; exact pow_le_one' ht n

theorem alg_hom_aeval_lt_of_valuation_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : aux_sym_9762 K u) {s : F} {s1 : K} (h : u (s - algebraMap K F s1) < 1) (q : K[X]) :
    u (aeval s q - algebraMap K F (q.eval s1)) < 1 := by
  have hs : u s ≤ 1 := by
    have e : s = (s - algebraMap K F s1) + algebraMap K F s1 := by ring
    rw [e]; exact le_of_valuation_lem_385 h.le (alg_hom_le_of_valuation_lem_15 hu s1)
  induction q using Polynomial.induction_on' with
  | add P Q hP hQ =>
    have e : aeval s (P + Q) - algebraMap K F ((P + Q).eval s1) =
        (aeval s P - algebraMap K F (P.eval s1)) + (aeval s Q - algebraMap K F (Q.eval s1)) := by
      rw [map_add, eval_add, map_add]; ring
    rw [e]; exact u.map_add_lt hP hQ
  | monomial n c =>
    rw [aeval_monomial, eval_monomial, map_mul, map_pow, ← mul_sub, mul_comm]
    exact lt_of_valuation_lem_105 (lt_of_valuation_lem_88 hs (alg_hom_le_of_valuation_lem_15 hu s1) h n)
      (alg_hom_le_of_valuation_lem_15 hu c)

theorem aeval_le_of_valuation_poly_lem_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : aux_sym_9762 K u) {s : F} {s1 : K} (h : u (s - algebraMap K F s1) < 1)
    (q : K[X]) : u (aeval s q) ≤ 1 := by
  have e : aeval s q = (aeval s q - algebraMap K F (q.eval s1)) + algebraMap K F (q.eval s1) := by
    ring
  rw [e]
  exact le_of_valuation_lem_385 (alg_hom_aeval_lt_of_valuation_lem_2 hu h q).le (alg_hom_le_of_valuation_lem_15 hu _)

theorem eq_zero_of_valuation_lem_13 {F : Type} [Field F] {u : Valuation F Γ} {g : F} (h1 : u g ≤ 1)
    (h2 : u g⁻¹ ≤ 1) : aux_sym_9748 (u g) = 0 := by
  by_cases hg : g = 0
  · simp [hg, aux_sym_9748]
  have hp : u g * u g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hg, map_one]
  have h3 : u g = 1 := by
    apply le_antisymm h1
    by_contra hlt
    push Not at hlt
    have h4 := mul_le_mul_right h2 (u g)
    rw [hp, mul_one] at h4
    exact lt_irrefl _ (lt_of_le_of_lt h4 hlt)
  rw [h3]
  rfl

theorem valuation_alg_hom_le_of_finrank_lem {K F : Type} [Field K] [Field F] [Algebra K F] (s : F)
    (hs : 0 < Module.finrank K⟮s⟯ F) (h : F) :
    ∃ R : Finset K, ∀ u : Valuation F Γ, aux_sym_9762 K u → ∀ s1 : K, s1 ∉ R →
      u (s - algebraMap K F s1) < 1 → u h ≤ 1 := by
  have : Module.Finite K⟮s⟯ F := Module.finite_of_finrank_pos hs
  have hi : IsIntegral K⟮s⟯ h := IsIntegral.of_finite K⟮s⟯ h
  have h_step_16576 : (minpoly K⟮s⟯ h).Monic := minpoly.monic hi
  have aux_sym_398 : aeval h (minpoly K⟮s⟯ h) = 0 := minpoly.aeval _ _
  have hn : 0 < (minpoly K⟮s⟯ h).natDegree := minpoly.natDegree_pos hi
  have h_step_43002 : ∀ j, ∃ r q : K[X], (((minpoly K⟮s⟯ h).coeff j : K⟮s⟯) : F) = aeval s r / aeval s q :=
    fun j => (IntermediateField.mem_adjoin_simple_iff K _).1 ((minpoly K⟮s⟯ h).coeff j).2
  choose r q hrq using h_step_43002
  refine ⟨(Finset.range (minpoly K⟮s⟯ h).natDegree).biUnion fun j => (q j).roots.toFinset, ?_⟩
  intro u hu s1 hs1 hu1
  have h_step_36023 : ∀ j ∈ Finset.range (minpoly K⟮s⟯ h).natDegree,
      u (algebraMap K⟮s⟯ F ((minpoly K⟮s⟯ h).coeff j)) ≤ 1 := by
    intro j hj
    rw [IntermediateField.algebraMap_apply, hrq j, map_div₀]
    by_cases hq : q j = 0
    · simp [hq]
    have aux_sym_8036 : (q j).eval s1 ≠ 0 := by
      intro h0
      exact hs1 (Finset.mem_biUnion.2 ⟨j, hj, Multiset.mem_toFinset.2 ((mem_roots hq).2 h0)⟩)
    have aux_sym_1386 : u (aeval s (q j)) = 1 := by
      rw [← alg_hom_eq_of_valuation_lem_27 hu aux_sym_8036]
      refine u.map_eq_of_sub_lt ?_
      rw [alg_hom_eq_of_valuation_lem_27 hu aux_sym_8036]
      exact alg_hom_aeval_lt_of_valuation_lem_2 hu hu1 _
    rw [aux_sym_1386, div_one]
    exact aeval_le_of_valuation_poly_lem_4 hu hu1 _
  by_contra hgt
  push Not at hgt
  rw [h_step_16576.as_sum] at aux_sym_398
  simp only [map_add, map_sum, map_mul, map_pow, aeval_X, aeval_C] at aux_sym_398
  set n := (minpoly K⟮s⟯ h).natDegree with hnd
  have hsum : u (∑ i ∈ Finset.range n, algebraMap K⟮s⟯ F ((minpoly K⟮s⟯ h).coeff i) * h ^ i) ≤
      u h ^ (n - 1) := by
    apply u.map_sum_le
    intro i hi
    rw [map_mul, map_pow]
    calc _ ≤ 1 * u h ^ i := mul_le_mul_left (h_step_36023 i hi) _
      _ = u h ^ i := one_mul _
      _ ≤ u h ^ (n - 1) := pow_le_pow_right₀ hgt.le (by have := Finset.mem_range.1 hi; omega)
  have heq := eq_neg_of_add_eq_zero_left aux_sym_398
  have h5 : u h ^ (n - 1) * u h ≤ u h ^ (n - 1) * 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hn, mul_one, ← map_pow, heq, Valuation.map_neg]
    exact hsum
  have aux_sym_10106 : u h ^ (n - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hgt))
  exact absurd (le_of_mul_le_mul_left h5 (zero_lt_iff.2 aux_sym_10106)) (not_le.2 hgt)

theorem eq_of_valuation_alg_hom_lem_12 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : aux_sym_9762 K u) {α x1 aux_sym_2778 : K} {x y : F}
    (he : y ^ 2 + algebraMap K F α * x * y + y = x ^ 3)
    (hx : u (x - algebraMap K F x1) < 1) (hy : u (y - algebraMap K F aux_sym_2778) < 1) :
    aux_sym_2778 ^ 2 + α * x1 * aux_sym_2778 + aux_sym_2778 = x1 ^ 3 := by
  by_contra aux_sym_8036
  have hc : aux_sym_2778 ^ 2 + α * x1 * aux_sym_2778 + aux_sym_2778 - x1 ^ 3 ≠ 0 := sub_ne_zero.2 aux_sym_8036
  have h1 := alg_hom_eq_of_valuation_lem_27 hu hc
  have hle := alg_hom_le_of_valuation_lem_15 (F := F) hu
  have hxl : u x ≤ 1 := by
    have e : x = (x - algebraMap K F x1) + algebraMap K F x1 := by ring
    rw [e]; exact le_of_valuation_lem_385 hx.le (hle x1)
  have aux_sym_4173 : u y ≤ 1 := by
    have e : y = (y - algebraMap K F aux_sym_2778) + algebraMap K F aux_sym_2778 := by ring
    rw [e]; exact le_of_valuation_lem_385 hy.le (hle aux_sym_2778)
  have e : algebraMap K F (aux_sym_2778 ^ 2 + α * x1 * aux_sym_2778 + aux_sym_2778 - x1 ^ 3) =
      -((y - algebraMap K F aux_sym_2778) * (y + algebraMap K F aux_sym_2778) +
        ((x - algebraMap K F x1) * y + (y - algebraMap K F aux_sym_2778) * algebraMap K F x1) *
          algebraMap K F α + (y - algebraMap K F aux_sym_2778) -
        (x - algebraMap K F x1) * (x ^ 2 + x * algebraMap K F x1 + algebraMap K F x1 ^ 2)) := by
    simp only [map_sub, map_add, map_mul, map_pow]
    linear_combination he
  have hlt : u (algebraMap K F (aux_sym_2778 ^ 2 + α * x1 * aux_sym_2778 + aux_sym_2778 - x1 ^ 3)) < 1 := by
    rw [e, Valuation.map_neg]
    refine lt_of_valuation_lem_136 (u.map_add_lt (u.map_add_lt ?_ ?_) hy) ?_
    · exact lt_of_valuation_lem_105 hy (le_of_valuation_lem_385 aux_sym_4173 (hle aux_sym_2778))
    · exact lt_of_valuation_lem_105 (u.map_add_lt (lt_of_valuation_lem_105 hx aux_sym_4173)
        (lt_of_valuation_lem_105 hy (hle x1))) (hle α)
    · refine lt_of_valuation_lem_105 hx (le_of_valuation_lem_385 (le_of_valuation_lem_385 ?_
        (le_of_valuation_lem_423 hxl (hle x1))) ?_)
      · rw [map_pow]; exact pow_le_one' hxl 2
      · rw [map_pow]; exact pow_le_one' (hle x1) 2
  rw [h1] at hlt
  exact lt_irrefl _ hlt

theorem ne_zero_of_derivation_prime_lem_4 (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (hl : normDef_18 p l) (hD : aux_decl_799 D α x y) (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (hF : aux_decl_37 D)
    (hE : ∀ i : aux_sym_3628 α, AuxNs454 (aux_sym_364 x y i) (0 : PadicAlgCl p) (aux_sym_3138 x y i) (aux_sym_2595 i))
    (H : ∀ i : aux_sym_3628 α, AuxStruct121 l D (aux_sym_364 x y i) (0 : PadicAlgCl p)) (hH : ∀ i : aux_sym_3628 α, (H i).toAuxStruct28.AuxNs1035 (aux_sym_3138 x y i))
    (hP : ∀ i : aux_sym_3628 α, AuxNs3358 (aux_sym_364 x y i) (0 : PadicAlgCl p) (aux_sym_3138 x y i)) :
    ∀ g : F, {i : aux_sym_3628 α | ∃ a, AuxStruct101 (0 : PadicAlgCl p) a ∧ aux_sym_9748 ((H i).u a g) ≠ 0}.Finite := by
  intro g
  obtain ⟨-, -, -, hx2, h_step_40754, -⟩ := finrank_ne_zero_of_derivation_prime_lem p F D α x y hD
  obtain ⟨h_step_20041, h_step_20785⟩ := valuation_alg_hom_le_of_finrank_lem x (by rw [hx2]; norm_num) g
  obtain ⟨h_step_20739, h_step_1613⟩ := valuation_alg_hom_le_of_finrank_lem x (by rw [hx2]; norm_num) g⁻¹
  obtain ⟨h_step_24094, h_step_997⟩ := valuation_alg_hom_le_of_finrank_lem y (by rw [h_step_40754]; norm_num) g
  obtain ⟨h_step_43127, h_step_27574⟩ := valuation_alg_hom_le_of_finrank_lem y (by rw [h_step_40754]; norm_num) g⁻¹
  let f : PadicAlgCl p × PadicAlgCl p → aux_sym_3628 α := fun P =>
    if h : P.2 ^ 2 + α * P.1 * P.2 + P.2 = P.1 ^ 3 ∧ ‖P.1‖ ≤ 1 ∧ ‖P.2‖ ≤ 1 then
      some (Quotient.mk (aux_decl_17 α) ⟨P, h⟩) else none
  refine Set.Finite.subset ((((h_step_20041 ∪ h_step_20739) ×ˢ (h_step_24094 ∪ h_step_43127) : Finset _).finite_toSet.image f).insert
    none) ?_
  rintro (_ | q) ⟨a, ha, aux_sym_1338⟩
  · exact Set.mem_insert _ _
  apply Set.mem_insert_of_mem
  have aux_sym_7039 := ((H (some q)).place a ha).1
  have key : ∀ x1 aux_sym_2778 : PadicAlgCl p,
      (H (some q)).u a (x - algebraMap (PadicAlgCl p) F x1) < 1 →
      (H (some q)).u a (y - algebraMap (PadicAlgCl p) F aux_sym_2778) < 1 →
      ‖x1 - (rep q).1‖ < 1 → ‖aux_sym_2778 - (rep q).2‖ < 1 →
      some q ∈ f '' ↑((h_step_20041 ∪ h_step_20739) ×ˢ (h_step_24094 ∪ h_step_43127)) := by
    intro x1 aux_sym_2778 hx hy hx0 hy0
    have hx1 : x1 ∈ h_step_20041 ∪ h_step_20739 := by
      by_contra hn
      rw [Finset.mem_union, not_or] at hn
      exact aux_sym_1338 (eq_zero_of_valuation_lem_13 (h_step_20785 _ aux_sym_7039 x1 hn.1 hx) (h_step_1613 _ aux_sym_7039 x1 hn.2 hx))
    have hy1 : aux_sym_2778 ∈ h_step_24094 ∪ h_step_43127 := by
      by_contra hn
      rw [Finset.mem_union, not_or] at hn
      exact aux_sym_1338 (eq_zero_of_valuation_lem_13 (h_step_997 _ aux_sym_7039 aux_sym_2778 hn.1 hy) (h_step_27574 _ aux_sym_7039 aux_sym_2778 hn.2 hy))
    have hc := eq_of_valuation_alg_hom_lem_12 aux_sym_7039 hD.eq hx hy
    have hnx : ‖x1‖ ≤ 1 := by
      calc ‖x1‖ = ‖(x1 - (rep q).1) + (rep q).1‖ := by rw [sub_add_cancel]
        _ ≤ max ‖x1 - (rep q).1‖ ‖(rep q).1‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ 1 := max_le hx0.le q.out.2.2.1
    have hny : ‖aux_sym_2778‖ ≤ 1 := by
      calc ‖aux_sym_2778‖ = ‖(aux_sym_2778 - (rep q).2) + (rep q).2‖ := by rw [sub_add_cancel]
        _ ≤ max ‖aux_sym_2778 - (rep q).2‖ ‖(rep q).2‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ 1 := max_le hy0.le q.out.2.2.2
    refine ⟨(x1, aux_sym_2778), Finset.mem_coe.2 (Finset.mem_product.2 ⟨hx1, hy1⟩), ?_⟩
    have aux_sym_6589 : (aux_sym_2778 ^ 2 + α * x1 * aux_sym_2778 + aux_sym_2778 = x1 ^ 3 ∧ ‖x1‖ ≤ 1 ∧ ‖aux_sym_2778‖ ≤ 1) := ⟨hc, hnx, hny⟩
    have hrel : (aux_decl_17 α).r ⟨(x1, aux_sym_2778), aux_sym_6589⟩ q.out := ⟨hx0, hy0⟩
    have hq : Quotient.mk (aux_decl_17 α) ⟨(x1, aux_sym_2778), aux_sym_6589⟩ = q :=
      (Quotient.sound hrel).trans (Quotient.out_eq q)
    dsimp only [f]
    rw [dif_pos aux_sym_6589, hq]
  obtain ⟨t, ht, hut⟩ := (hH (some q)).value a ha
  have hz : (H (some q)).u a (aux_sym_364 x y (some q : aux_sym_3628 α) - algebraMap (PadicAlgCl p) F a) < 1 :=
    lt_of_valuation_lem_150 aux_sym_7039 ((H (some q)).place a ha).2
  by_cases hc : ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1
  · have aux_sym_3994 : aux_sym_364 x y (some q : aux_sym_3628 α) = x - algebraMap (PadicAlgCl p) F (rep q).1 := by
      simp only [aux_sym_364, if_pos hc]
    have eη : aux_sym_3138 x y (some q : aux_sym_3628 α) = y - algebraMap (PadicAlgCl p) F (rep q).2 := by
      simp only [aux_sym_3138, if_pos hc]
    refine key ((rep q).1 + a) ((rep q).2 + t) ?_ ?_ ?_ ?_
    · have e : x - algebraMap (PadicAlgCl p) F ((rep q).1 + a) =
          aux_sym_364 x y (some q : aux_sym_3628 α) - algebraMap (PadicAlgCl p) F a := by
        rw [aux_sym_3994, map_add, sub_sub]
      rw [e]; exact hz
    · have e : y - algebraMap (PadicAlgCl p) F ((rep q).2 + t) =
          aux_sym_3138 x y (some q : aux_sym_3628 α) - algebraMap (PadicAlgCl p) F t := by
        rw [eη, map_add, sub_sub]
      rw [e]; exact hut
    · rw [add_sub_cancel_left]; exact ha.1
    · rw [add_sub_cancel_left]; exact ht
  · have aux_sym_3994 : aux_sym_364 x y (some q : aux_sym_3628 α) = y - algebraMap (PadicAlgCl p) F (rep q).2 := by
      simp only [aux_sym_364, if_neg hc]
    have eη : aux_sym_3138 x y (some q : aux_sym_3628 α) = x - algebraMap (PadicAlgCl p) F (rep q).1 := by
      simp only [aux_sym_3138, if_neg hc]
    refine key ((rep q).1 + t) ((rep q).2 + a) ?_ ?_ ?_ ?_
    · have e : x - algebraMap (PadicAlgCl p) F ((rep q).1 + t) =
          aux_sym_3138 x y (some q : aux_sym_3628 α) - algebraMap (PadicAlgCl p) F t := by
        rw [eη, map_add, sub_sub]
      rw [e]; exact hut
    · have e : y - algebraMap (PadicAlgCl p) F ((rep q).2 + a) =
          aux_sym_364 x y (some q : aux_sym_3628 α) - algebraMap (PadicAlgCl p) F a := by
        rw [aux_sym_3994, map_add, sub_sub]
      rw [e]; exact hz
    · rw [add_sub_cancel_left]; exact ht
    · rw [add_sub_cancel_left]; exact ha.1

theorem aux_eq_lem_10614 {γ : Γ} (h0 : γ ≠ 0) (hl : aux_sym_6360 γ = 0) (ho : aux_sym_9748 γ = 0) : γ = 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_eq_zero] at hl ho
    have hm : ofLex (Multiplicative.toAdd m) = ((0 : ℝ), (0 : ℤ)) := Prod.ext hl ho
    show ((Multiplicative.ofAdd (toLex (ofLex (Multiplicative.toAdd m))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ)
    rw [hm]

theorem alg_hom_eq_of_valuation_lem_12 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : aux_sym_9762 K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 :=
  aux_eq_lem_10614 ((Valuation.ne_zero_iff u).2 ((_root_.map_ne_zero _).2 hc)) (hu.1 _)
    (hu.2 c)

theorem alg_hom_le_of_valuation_lem_3 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : aux_sym_9762 K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (alg_hom_eq_of_valuation_lem_12 hu hc).le

theorem poly_aeval_ne_zero_of_valuation_lem_8 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : aux_sym_9762 K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1) :
    ∀ n : ℕ, ∀ P : Polynomial K, P.natDegree = n → P ≠ 0 → u (Polynomial.aeval x P) = 1 := by
  intro n
  induction n with
  | zero =>
    intro P h hP
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.aeval_C]
    refine alg_hom_eq_of_valuation_lem_12 hu ?_
    intro h0
    apply hP
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, h0, map_zero]
  | succ n ih =>
    intro P h hP
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
      rw [Polynomial.degree_eq_natDegree hP, h]; exact_mod_cast n.succ_ne_zero)
    have aux_sym_2075 := Polynomial.mul_divByMonic_eq_iff_isRoot.2 hr
    have hQ : P /ₘ (Polynomial.X - Polynomial.C r) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at aux_sym_2075; exact hP aux_sym_2075.symm
    have aux_sym_8921 : (P /ₘ (Polynomial.X - Polynomial.C r)).natDegree = n := by
      rw [Polynomial.natDegree_divByMonic P (Polynomial.monic_X_sub_C r), h,
        Polynomial.natDegree_X_sub_C]
      rfl
    rw [← aux_sym_2075, map_mul, map_mul, ih _ aux_sym_8921 hQ]
    simp [hx]

theorem le_of_valuation_alg_hom_lem_13 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : aux_sym_9762 K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1)
    (c : F) (hc : c ∈ K⟮x⟯) : u c ≤ 1 := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K c).1 hc
  by_cases hs : Polynomial.aeval x s = 0
  · simp [hs]
  · have hs' : s ≠ 0 := by rintro rfl; simp at hs
    rw [map_div₀, poly_aeval_ne_zero_of_valuation_lem_8   hu hx _ s rfl hs', div_one]
    by_cases hr : r = 0
    · simp [hr]
    · exact (poly_aeval_ne_zero_of_valuation_lem_8        hu hx _ r rfl hr).le

theorem aux_lt_lem_995 {a b : Γ} (ha : 1 < a) (hb : b ≠ 0) : b < a * b := by
  by_contra h
  push Not at h
  have := mul_le_mul_left h b⁻¹
  rw [mul_assoc, mul_inv_cancel₀ hb, mul_one] at this
  exact absurd this (not_le.2 ha)

theorem le_of_valuation_alg_hom_lem_15 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : aux_sym_9762 K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1)
    (hfin : Module.Finite K⟮x⟯ F) (f : F) : u f ≤ 1 := by
  by_contra hf
  push Not at hf
  have hint : IsIntegral K⟮x⟯ f := IsIntegral.of_finite _ f
  have hm := minpoly.monic hint
  have h0 := minpoly.aeval K⟮x⟯ f
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul] at h0
  have aux_sym_8036 : u (f ^ (minpoly K⟮x⟯ f).natDegree) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hf))
  have hlt := Valuation.map_sum_lt u (s := Finset.range (minpoly K⟮x⟯ f).natDegree)
    (f := fun i => (minpoly K⟮x⟯ f).coeff i • f ^ i) aux_sym_8036 (by
      intro i hi
      rw [Algebra.smul_def, map_mul, IntermediateField.algebraMap_apply, map_pow, map_pow]
      calc u ((minpoly K⟮x⟯ f).coeff i : F) * u f ^ i ≤ u f ^ i :=
            mul_le_of_le_one_left' (le_of_valuation_alg_hom_lem_13 hu hx _ ((minpoly K⟮x⟯ f).coeff i).2)
        _ < u f ^ (minpoly K⟮x⟯ f).natDegree := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
          rw [hk, add_assoc, pow_add, mul_comm]
          exact aux_lt_lem_995 (one_lt_pow' hf k.succ_ne_zero)
            (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hf))))
  rw [eq_neg_of_add_eq_zero_right h0, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt

theorem eq_zero_of_valuation_alg_hom_lem {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : aux_sym_9762 K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1)
    (hfin : Module.Finite K⟮x⟯ F) (g : F) : aux_sym_9748 (u g) = 0 := by
  by_cases hg : g = 0
  · simp [hg, aux_sym_9748]
  · have h1 : u g * u g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hg, map_one]
    have hle := le_of_valuation_alg_hom_lem_15 hu           hx hfin g
    have hle' := le_of_valuation_alg_hom_lem_15 hu          hx hfin g⁻¹
    have heq : u g = 1 := by
      by_contra aux_sym_8036
      have := mul_lt_one_of_lt_of_le (lt_of_le_of_ne hle aux_sym_8036) hle'
      rw [h1] at this
      exact lt_irrefl _ this
    rw [heq]
    simp [aux_sym_9748]
    rfl

theorem aux_lt_lem_1181 {a b : Γ} (h : a * b < 1 * b) : a < 1 := lt_of_mul_lt_mul_right' h

theorem aux_sym_3302 {a b : Γ} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b < 1) : a < 1 ∨ b < 1 := by
  by_contra hc
  push Not at hc
  rw [le_antisymm ha hc.1, le_antisymm hb hc.2, one_mul] at h
  exact lt_irrefl _ h

theorem aux_eq_lem_2860 {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (α a : K) :
    ∃ b b' : K, b ^ 2 + (α * a + 1) * b = a ^ 3 ∧ b' ^ 2 + (α * a + 1) * b' = a ^ 3 ∧
      b + b' = -(α * a + 1) ∧ b * b' = -a ^ 3 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((α * a + 1) ^ 2 + 4 * a ^ 3) (n := 2)
    (by norm_num)
  refine ⟨(s - (α * a + 1)) / 2, -(α * a + 1) - (s - (α * a + 1)) / 2, ?_, ?_, ?_, ?_⟩
  · linear_combination (1 / 4 : K) * hs
  · linear_combination (1 / 4 : K) * hs
  · ring
  · linear_combination (-1 / 4 : K) * hs

theorem valuation_iff_of_derivation_prime_lem (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (hl : normDef_18 p l) (hD : aux_decl_799 D α x y) (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (hF : aux_decl_37 D)
    (hE : ∀ i : aux_sym_3628 α, AuxNs454 (aux_sym_364 x y i) (0 : PadicAlgCl p) (aux_sym_3138 x y i) (aux_sym_2595 i))
    (H : ∀ i : aux_sym_3628 α, AuxStruct121 l D (aux_sym_364 x y i) (0 : PadicAlgCl p)) (hH : ∀ i : aux_sym_3628 α, (H i).toAuxStruct28.AuxNs1035 (aux_sym_3138 x y i))
    (hP : ∀ i : aux_sym_3628 α, AuxNs3358 (aux_sym_364 x y i) (0 : PadicAlgCl p) (aux_sym_3138 x y i)) :
    ∀ u : Valuation F Γ, aux_sym_9762 (PadicAlgCl p) u → (∃ g, aux_sym_9748 (u g) ≠ 0) →
      ∃ (i : aux_sym_3628 α) (a : PadicAlgCl p), AuxStruct101 (0 : PadicAlgCl p) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1 := by
  intro u hu hnt
  have hinf : ∀ t0 t : PadicAlgCl p, ‖t0‖ < 1 → ‖t‖ < 1 →
      u (x / y - algebraMap (PadicAlgCl p) F t0) < 1 →
      u (y⁻¹ - algebraMap (PadicAlgCl p) F t) < 1 →
      ∃ (i : aux_sym_3628 α) (a : PadicAlgCl p), AuxStruct101 (0 : PadicAlgCl p) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1 :=
    fun t0 t h0 ht hz hη => ⟨none, t0, ⟨h0, Or.inl rfl⟩,
      (hH none).only t0 u t ⟨h0, Or.inl rfl⟩ hu hz ht hη⟩
  have hα := alg_hom_le_of_valuation_lem_3 hu α
  have heq := hD.eq
  by_cases hx : u x ≤ 1
  · obtain ⟨a, ha⟩ : ∃ a : PadicAlgCl p, u (x - algebraMap (PadicAlgCl p) F a) < 1 := by
      by_contra aux_sym_8036
      push Not at aux_sym_8036
      have hx' : ∀ a : PadicAlgCl p, u (x - algebraMap (PadicAlgCl p) F a) = 1 := fun a =>
        le_antisymm ((Valuation.map_sub _ _ _).trans (max_le hx (alg_hom_le_of_valuation_lem_3 hu a)))
          (aux_sym_8036 a)
      have hfin : Module.Finite (PadicAlgCl p)⟮x⟯ F :=
        Module.finite_of_finrank_pos (by rw [(finrank_ne_zero_of_derivation_prime_lem p F D α x y hD).2.2.2.1]; norm_num)
      obtain ⟨g, hg⟩ := hnt
      exact hg (eq_zero_of_valuation_alg_hom_lem hu hx' hfin g)
    have aux_sym_8385 : u (algebraMap (PadicAlgCl p) F α * x + 1) ≤ 1 :=
      (Valuation.map_add _ _ _).trans
        (max_le (by rw [map_mul]; exact mul_le_one' hα hx) (by rw [map_one]))
    have hy : u y ≤ 1 := by
      by_contra hy
      push Not at hy
      have e : y ^ 2 = x ^ 3 - (algebraMap (PadicAlgCl p) F α * x + 1) * y := by
        linear_combination heq
      have h2 : u (x ^ 3 - (algebraMap (PadicAlgCl p) F α * x + 1) * y) ≤ u y :=
        (Valuation.map_sub _ _ _).trans
          (max_le (by rw [map_pow]; exact (pow_le_one' hx 3).trans hy.le)
          (by rw [map_mul]; exact mul_le_of_le_one_left' aux_sym_8385))
      rw [← e, map_pow, sq] at h2
      exact absurd h2 (not_le.2 (aux_lt_lem_995 hy (ne_of_gt (lt_trans zero_lt_one hy))))
    obtain ⟨aux_sym_8407, aux_sym_6691, hb1, hb2, hsum, h_step_24715⟩ := aux_eq_lem_2860 α a
    have hS := congrArg (algebraMap (PadicAlgCl p) F) hsum
    simp only [map_add, map_neg, map_mul, map_one] at hS
    have hP := congrArg (algebraMap (PadicAlgCl p) F) h_step_24715
    simp only [map_mul, map_neg, map_pow] at hP
    have aux_sym_8200 : (y - algebraMap (PadicAlgCl p) F aux_sym_8407) * (y - algebraMap (PadicAlgCl p) F aux_sym_6691) =
        (x - algebraMap (PadicAlgCl p) F a) * (x ^ 2 + x * algebraMap (PadicAlgCl p) F a +
          algebraMap (PadicAlgCl p) F a ^ 2 - algebraMap (PadicAlgCl p) F α * y) := by
      linear_combination heq - y * hS + hP
    have h_step_12352 : u (x ^ 2 + x * algebraMap (PadicAlgCl p) F a +
        algebraMap (PadicAlgCl p) F a ^ 2 - algebraMap (PadicAlgCl p) F α * y) ≤ 1 := by
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
        · refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
          · rw [map_pow]; exact pow_le_one' hx 2
          · rw [map_mul]; exact mul_le_one' hx (alg_hom_le_of_valuation_lem_3 hu a)
        · rw [← map_pow]; exact alg_hom_le_of_valuation_lem_3 hu _
      · rw [map_mul]; exact mul_le_one' hα hy
    have hlt : u ((y - algebraMap (PadicAlgCl p) F aux_sym_8407) *
        (y - algebraMap (PadicAlgCl p) F aux_sym_6691)) < 1 := by
      rw [aux_sym_8200, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h_step_12352) ha
    have hyb : ∀ b : PadicAlgCl p, u (y - algebraMap (PadicAlgCl p) F b) ≤ 1 := fun b =>
      (Valuation.map_sub _ _ _).trans (max_le hy (alg_hom_le_of_valuation_lem_3 hu b))
    obtain ⟨b, hb, h_step_6250⟩ : ∃ b : PadicAlgCl p, b ^ 2 + (α * a + 1) * b = a ^ 3 ∧
        u (y - algebraMap (PadicAlgCl p) F b) < 1 := by
      rw [map_mul] at hlt
      rcases aux_sym_3302 (hyb aux_sym_8407) (hyb aux_sym_6691) hlt with h | h
      · exact ⟨aux_sym_8407, hb1, h⟩
      · exact ⟨aux_sym_6691, hb2, h⟩
    by_cases hab : ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1
    · let P : primeNormDef_7 α := ⟨(a, b), by linear_combination hb, hab.1, hab.2⟩
      let q : Quotient (aux_decl_17 α) := Quotient.mk (aux_decl_17 α) P
      have hq : ‖(rep q).1 - a‖ < 1 ∧ ‖(rep q).2 - b‖ < 1 := Quotient.mk_out (s := aux_decl_17 α) P
      have ha' : ‖a - (rep q).1‖ < 1 := by rw [norm_sub_rev]; exact hq.1
      have hb' : ‖b - (rep q).2‖ < 1 := by rw [norm_sub_rev]; exact hq.2
      have ex : x - algebraMap (PadicAlgCl p) F (rep q).1 -
          algebraMap (PadicAlgCl p) F (a - (rep q).1) = x - algebraMap (PadicAlgCl p) F a := by
        rw [map_sub]; ring
      have aux_sym_5223 : y - algebraMap (PadicAlgCl p) F (rep q).2 -
          algebraMap (PadicAlgCl p) F (b - (rep q).2) = y - algebraMap (PadicAlgCl p) F b := by
        rw [map_sub]; ring
      by_cases hs : ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1
      · refine ⟨some q, a - (rep q).1, ⟨ha', Or.inl rfl⟩,
          (hH (some q)).only _ u (b - (rep q).2) ⟨ha', Or.inl rfl⟩ hu ?_ hb' ?_⟩
        · simp only [aux_sym_364, hs, ↓reduceIte]
          rw [ex]; exact ha
        · simp only [aux_sym_3138, hs, ↓reduceIte]
          rw [aux_sym_5223]; exact h_step_6250
      · refine ⟨some q, b - (rep q).2, ⟨hb', Or.inl rfl⟩,
          (hH (some q)).only _ u (a - (rep q).1) ⟨hb', Or.inl rfl⟩ hu ?_ ha' ?_⟩
        · simp only [aux_sym_364, hs, ↓reduceIte]
          rw [aux_sym_5223]; exact h_step_6250
        · simp only [aux_sym_3138, hs, ↓reduceIte]
          rw [ex]; exact ha
    · have hn : ‖a‖ ^ 3 ≤ max (‖b‖ ^ 2) (max ‖a‖ 1 * ‖b‖) := by
        rw [← norm_pow, ← hb]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (norm_pow _ _).le ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ (by simp))
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) h1
      have hB : max ‖a‖ 1 < ‖b‖ := by
        by_contra hc
        push Not at hc
        have hM : 0 ≤ max ‖a‖ 1 := le_max_of_le_right zero_le_one
        have hb2 : max (‖b‖ ^ 2) (max ‖a‖ 1 * ‖b‖) ≤ max ‖a‖ 1 ^ 2 :=
          max_le (pow_le_pow_left₀ (norm_nonneg _) hc 2)
            (by rw [sq]; exact mul_le_mul_of_nonneg_left hc hM)
        rcases le_or_gt ‖a‖ 1 with aux_sym_4153 | aux_sym_4153
        · exact hab ⟨aux_sym_4153, hc.trans (max_le aux_sym_4153 le_rfl)⟩
        · rw [max_eq_left aux_sym_4153.le] at hb2 hn
          nlinarith [hn.trans hb2, mul_pos (pow_pos (lt_trans one_pos aux_sym_4153) 2) (sub_pos.2 aux_sym_4153)]
      have h_step_27555 : 1 < ‖b‖ := lt_of_le_of_lt (le_max_right _ _) hB
      have aux_sym_989 : b ≠ 0 := by
        intro h0; rw [h0, norm_zero] at h_step_27555; exact absurd h_step_27555 (not_lt.2 zero_le_one)
      have aux_sym_1520 : u (algebraMap (PadicAlgCl p) F b) = 1 := alg_hom_eq_of_valuation_lem_12 hu aux_sym_989
      have hib : algebraMap (PadicAlgCl p) F b ≠ 0 := (_root_.map_ne_zero _).2 aux_sym_989
      have huy : u y = 1 := by
        rw [show y = (y - algebraMap (PadicAlgCl p) F b) + algebraMap (PadicAlgCl p) F b by ring,
          u.map_add_eq_of_lt_right (by rw [aux_sym_1520]; exact h_step_6250), aux_sym_1520]
      have hy0 : y ≠ 0 := by
        intro h0; rw [h0, map_zero] at huy; exact zero_ne_one huy
      refine hinf (a / b) b⁻¹ ?_ ?_ ?_ ?_
      · rw [norm_div, div_lt_one (lt_trans zero_lt_one h_step_27555)]
        exact lt_of_le_of_lt (le_max_left _ _) hB
      · rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h_step_27555
      · have e : x / y - algebraMap (PadicAlgCl p) F (a / b) =
            ((x - algebraMap (PadicAlgCl p) F a) * algebraMap (PadicAlgCl p) F b -
              algebraMap (PadicAlgCl p) F a * (y - algebraMap (PadicAlgCl p) F b)) /
              (y * algebraMap (PadicAlgCl p) F b) := by
          rw [map_div₀]; field_simp; ring
        rw [e, map_div₀, map_mul, huy, aux_sym_1520, one_mul, div_one]
        refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ?_)
        · rw [map_mul, aux_sym_1520, mul_one]; exact ha
        · rw [map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left' (alg_hom_le_of_valuation_lem_3 hu a)) h_step_6250
      · have e : y⁻¹ - algebraMap (PadicAlgCl p) F b⁻¹ =
            (algebraMap (PadicAlgCl p) F b - y) / (y * algebraMap (PadicAlgCl p) F b) := by
          rw [map_inv₀]; field_simp
        rw [e, map_div₀, map_mul, huy, aux_sym_1520, one_mul, div_one, Valuation.map_sub_swap]
        exact h_step_6250
  · push Not at hx
    have hx0 : u x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
    have aux_sym_8385 : u (algebraMap (PadicAlgCl p) F α * x + 1) ≤ u x :=
      (Valuation.map_add _ _ _).trans (max_le (by rw [map_mul]; exact mul_le_of_le_one_left' hα)
        (by rw [map_one]; exact hx.le))
    have hxy : u x < u y := by
      by_contra hc
      push Not at hc
      have e : x ^ 3 = y ^ 2 + (algebraMap (PadicAlgCl p) F α * x + 1) * y := by
        linear_combination (-1 : F) * heq
      have h2 : u (y ^ 2 + (algebraMap (PadicAlgCl p) F α * x + 1) * y) ≤ u x * u x :=
        (Valuation.map_add _ _ _).trans (max_le (by rw [map_pow, sq]; exact mul_le_mul' hc hc)
          (by rw [map_mul]; exact mul_le_mul' aux_sym_8385 hc))
      rw [← e, map_pow, show u x ^ 3 = u x * (u x * u x) by rw [pow_succ', sq]] at h2
      exact absurd h2 (not_le.2 (aux_lt_lem_995 hx (mul_ne_zero hx0 hx0)))
    have hy1 : 1 < u y := lt_trans hx hxy
    have hy0 : y ≠ 0 := by
      intro h0; rw [h0, map_zero] at hy1; simp at hy1
    refine hinf 0 0 (by simp) (by simp) ?_ ?_
    · rw [map_zero, sub_zero]
      apply aux_lt_lem_1181 (b := u y)
      rw [← map_mul, div_mul_cancel₀ x hy0, one_mul]; exact hxy
    · rw [map_zero, sub_zero]
      apply aux_lt_lem_1181 (b := u y)
      rw [← map_mul, inv_mul_cancel₀ hy0, map_one, one_mul]; exact hy1

theorem aux_lem_29635 : auxDef_598 := by
  intro hC hG hU h_step_53365 p _ F _ _ D l α x y hl hD h1 h2
  have h_step_19903 : α ^ 3 ≠ 27 := by
    intro h; rw [h, sub_self, norm_zero] at h2; exact zero_ne_one h2
  have h_step_55588 : aux_decl_37 D := h_step_53365 p F D α x y hD h_step_19903
  obtain ⟨hy0, aux_sym_5826, hzt, hx2, h_step_40754, hz2⟩ := finrank_ne_zero_of_derivation_prime_lem p F D α x y hD
  have h_step_31211 : ∀ i : aux_sym_3628 α, AuxNs454 (aux_sym_364 x y i) (0 : PadicAlgCl p) (aux_sym_3138 x y i) (aux_sym_2595 i) ∧ D (aux_sym_364 x y i) ≠ 0 := by
    rintro (_ | q)
    · exact ne_zero_of_derivation_finrank_lem p F D α x y hD h1 hy0 hzt hx2 hz2
    · exact ne_zero_of_derivation_finrank_lem_2 p F D α x y hD h1 h2 q aux_sym_5826 hx2 h_step_40754
        (norm_eq_of_prime_lem_26 p α _ _ h1 h2 q.out.2.1 q.out.2.2.1 q.out.2.2.2)
  have hch : ∀ i : aux_sym_3628 α, ∃ H : AuxStruct121 l D (aux_sym_364 x y i) (0 : PadicAlgCl p),
      H.toAuxStruct28.AuxNs1035 (aux_sym_3138 x y i) ∧ AuxNs3358 (aux_sym_364 x y i) (0 : PadicAlgCl p) (aux_sym_3138 x y i) :=
    fun i => hC p F D l (aux_sym_364 x y i) 0 (aux_sym_3138 x y i) (aux_sym_2595 i) hl (h_step_31211 i).1 (h_step_31211 i).2
  choose H h_step_13707 hHp using hch
  have hgm : ∀ i : aux_sym_3628 α, ∃ w, (H i).Germ true w ∧ aux_sym_49 p w ((H i).δ 0) ∧
      (∀ g, ∃ t : PadicAlgCl p, aux_sym_6360 (w g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0)) ∧
      ∀ g, w g ≤ 1 → ∃ t : PadicAlgCl p, w (g - algebraMap (PadicAlgCl p) F t) < 1 :=
    fun i => hG p F D l (aux_sym_364 x y i) 0 (H i) true (fun h => absurd h (by simp))
  choose w h_step_17737 hwa hwv hwr using hgm
  have aux_sym_4735 := fun i => (h_step_31211 i).1
  have aux_sym_1561 := fun i => alg_hom_norm_eq_zero_of_valuation_lem_2 p F D l (aux_sym_364 x y i) (aux_sym_3138 x y i) (aux_sym_2595 i) (aux_sym_4735 i) (H i) (h_step_13707 i) (w i) (h_step_17737 i)
  have hsize := eq_of_valuation_derivation_lem_17 p F D l α x y hl hD h1 h2 h_step_55588 aux_sym_4735 H h_step_13707 hHp w h_step_17737 hwa hwv hwr
  have h_step_33326 : ∀ i, aux_sym_2442 (w i) = aux_sym_2442 (w none) := fun i => eq_of_valuation_lem_270 _ _ (hsize i none)
  have hsum := AuxNs1617 p F D l α x y hl hD h1 h2 h_step_55588 aux_sym_4735 H h_step_13707 hHp w h_step_17737 hwa hwv hwr
  have hreg := alg_hom_le_of_valuation_derivation_lem_11 p F D l α x y hl hD h1 h2 h_step_55588 aux_sym_4735 H h_step_13707 hHp w h_step_17737 hwa hwv hwr
  have h_step_10709 := of_derivation_prime_lem_3 p F D l α x y hl hD h1 h2 h_step_55588 aux_sym_4735 H h_step_13707 hHp
  have h_step_44751 := ne_zero_of_derivation_prime_lem_4 p F D l α x y hl hD h1 h2 h_step_55588 aux_sym_4735 H h_step_13707 hHp
  have aux_sym_3246 := valuation_iff_of_derivation_prime_lem p F D l α x y hl hD h1 h2 h_step_55588 aux_sym_4735 H h_step_13707 hHp
  have h_step_10395 : aux_sym_49 p (aux_sym_2442 (w none)) ((H none).δ 0) := of_valuation_lem_47 (hwa none)
  have h_step_41736 : aux_sym_2442 (w none) (p : F) < 1 := by
    apply lt_of_valuation_lem_5
    have hp := ((aux_sym_1561 none).1 (p : PadicAlgCl p)).1
    rw [map_natCast] at hp
    rw [hp]
    have hlt : ‖(p : PadicAlgCl p)‖ < 1 := by
      have := PadicAlgCl.norm_extends p (p : ℚ_[p])
      rw [map_natCast] at this
      rw [this]; exact Padic.norm_p_lt_one
    have hpos : 0 < ‖(p : PadicAlgCl p)‖ := by
      rw [norm_pos_iff]; exact_mod_cast (Fact.out : p.Prime).ne_zero
    exact Real.log_neg hpos hlt
  have h_step_6623 : ∀ i : aux_sym_3628 α, ∃ φ : F, ∀ g, aux_sym_2442 (w none) ((H i).δ 0 g - (H none).δ 0 g - φ * D g) ≤
      aux_sym_2442 (w none) (p : F) * aux_sym_2442 (w none) g := by
    intro i
    have h_step_44491 : aux_sym_49 p (aux_sym_2442 (w none)) ((H i).δ 0) := by
      rw [← h_step_33326 i]; exact of_valuation_lem_47 (hwa i)
    exact hU p F D (aux_sym_364 x y none) (aux_sym_3138 x y none) (aux_sym_2595 none) (aux_sym_2442 (w none)) ((H none).δ 0) ((H i).δ 0)
      (h_step_31211 none).1 (hHp none) (h_step_31211 none).2 (eq_zero_of_valuation_lem_2 _)
      (fun t => by rw [eq_of_valuation_lem_455]; exact ((aux_sym_1561 none).1 t).1) (aux_sym_1561 none).2.1 (aux_sym_1561 none).2.2
      h_step_10395 h_step_44491 (fun t => by rw [(H none).aux_sym_2745, (H i).aux_sym_2745])
  let S0 : aux_sym_348 p (PadicAlgCl p) F D :=
    { aux_sym_6643 := aux_sym_2442 (w none)
      δ0 := (H none).δ 0
      Dir := aux_sym_3628 α
      w := w
      δ := fun i => (H i).δ 0
      small := h_step_41736
      aux_sym_4058 := eq_zero_of_valuation_lem_2 _
      size := fun i g => by rw [eq_of_valuation_lem_455]; exact hsize i none g
      const := fun i c => ((aux_sym_1561 i).1 c).2
      scale := fun g => by
        obtain ⟨t, ht, aux_sym_9449⟩ := hwv none g
        refine ⟨t, eq_of_valuation_lem_201 _ ?_ ?_⟩
        · rw [← aux_sym_9449]; simp
        · rw [ht, ((aux_sym_1561 none).1 t).1]
      value := hwr
      fin := fun g => (hsum g).1
      sum := fun g => (hsum g).2
      regular := hreg
      aux_sym_1668 := h_step_10395
      ap := hwa
      compat := h_step_6623 }
  refine ⟨{ V := Unit
            finite := inferInstance
            root := ()
            S := fun _ => S0
            I := aux_sym_3628 α
            z := aux_sym_364 x y
            c := fun _ => 0
            H := H
            aux_sym_2072 := fun e => (e.2, true)
            inj := ?_
            aux_sym_1139 := ?_
            germ := fun e => ⟨h_step_17737 e.2, rfl⟩
            fld_2262 := h_step_10709
            two := fun _ => ⟨fun _ => none, fun _ h => absurd rfl h⟩
            conn := fun _ => Relation.ReflTransGen.refl
            aux_sym_3750 := h_step_44751
            all := aux_sym_3246 }, fun i => ⟨aux_sym_3138 x y i, aux_sym_2595 i, (h_step_31211 i).1, h_step_13707 i, hHp i⟩⟩
  · rintro ⟨⟨⟩, d⟩ ⟨⟨⟩, d'⟩ h
    simp only [Prod.mk.injEq, and_true] at h
    subst h
    rfl
  · intro i b hb
    cases b
    · exact absurd rfl (hb rfl)
    · exact ⟨⟨(), i⟩, rfl⟩

end AuxNs946

theorem AuxNs946 : auxDef_598 := by
  exact AuxNs946.aux_lem_29635

end aux_sym_5167.AuxNs899
