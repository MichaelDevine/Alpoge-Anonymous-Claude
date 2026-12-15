module

public import Proofs.PolynomialRings.SharpFormPolyProdPoly

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm.PolynomialRingsDualNs
open Finset

theorem polynomial_rings_ne_zero_lem_252 {Ω : Type} [Field Ω] {O : ValuationSubring Ω} {N : ℕ}
    (𝒲 : CoreArithmeticNs88 O N) {y : Ω} (h : y ∈ 𝒲.H) : y ≠ 0 :=
  fun h0 => 𝒲.ne_zero (h0 ▸ h)

theorem mvpoly_poly_coeff_eq_lem_108 {Ω : Type} [Field Ω] {n : ℕ} (F : Fin n → Ω) (α : Fin 1 →₀ ℕ) :
    (∏ l, (1 - ∑ j : Fin 1, MvPolynomial.X j * MvPolynomial.C (F l)) :
      MvPolynomial (Fin 1) Ω).coeff α =
      (∏ l, (1 - Polynomial.X * Polynomial.C (F l))).coeff (α 0) := by
  set P : MvPolynomial (Fin 1) Ω :=
    ∏ l, (1 - ∑ j : Fin 1, MvPolynomial.X j * MvPolynomial.C (F l)) with h_step_hyp_50862
  have hC : ∀ r : Ω, MvPolynomial.finSuccEquiv Ω 0 (MvPolynomial.C r) =
      Polynomial.C (MvPolynomial.C r) := fun r => by simp [MvPolynomial.finSuccEquiv_apply]
  have hg : (MvPolynomial.finSuccEquiv Ω 0 P).map MvPolynomial.constantCoeff =
      ∏ l, (1 - Polynomial.X * Polynomial.C (F l)) := by
    simp [h_step_hyp_50862, hC, Polynomial.map_prod, MvPolynomial.finSuccEquiv_X_zero]
  have hα : α = Finsupp.cons (α 0) 0 := by
    refine Finsupp.ext fun j => ?_
    rw [Fin.fin_one_eq_zero j, Finsupp.cons_zero]
  rw [← hg, Polynomial.coeff_map, MvPolynomial.constantCoeff_eq,
    MvPolynomial.finSuccEquiv_coeff_coeff, ← hα]

theorem polynomial_rings_eq_lem_98 {Ω : Type} [Field Ω] [CharZero Ω] (D : Derivation ℚ Ω Ω) {y y' : Ω}
    (hy : y ≠ 0) (hy' : y' ≠ 0) : D (y * y') / (y * y') = D y / y + D y' / y' := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, div_add_div _ _ hy hy']
  congr 1
  ring

theorem prod_mem_lem_138 {R ι : Type} [CommRing R] (s : Finset ι) (f : ι → DualNumber R) :
    (∏ i ∈ s, f i).fst = ∏ i ∈ s, (f i).fst :=
  map_prod (TrivSqZeroExt.fstHom R R R) f s

section Dual

variable {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {N : ℕ}
  {R : Type} [CommRing R] (ρ : O →+* R) (χ : Ω →*₀ R) (𝒲 : CoreArithmeticNs88 O N)
  (D : Derivation ℚ Ω Ω)

open Classical in
def polynomialRingsDef_1170 (y : Ω) : R := if h : y ∈ O then ρ ⟨y, h⟩ else 0

def defect (y : Ω) : Ω := D y / y - 𝒲.ch y

def IsPolynomialRingsEqZeroPred4 (y : Ω) : Prop := y = 0 ∨ y ∈ 𝒲.H ∧ D y / y ∈ O

def finrankDef_24 (y : Ω) : DualNumber R :=
  TrivSqZeroExt.inl (χ y) + TrivSqZeroExt.inr (χ y * polynomialRingsDef_1170 ρ (defect 𝒲 D y))

omit [CharZero Ω] in
theorem polynomial_rings_mem_lem_526 {y : Ω} (h : y ∈ O) : polynomialRingsDef_1170 ρ y = ρ ⟨y, h⟩ := by simp [polynomialRingsDef_1170, h]

omit [CharZero Ω] in
theorem polynomial_rings_eq_lem_4900 {y y' : Ω} (hy : y ∈ O) (hy' : y' ∈ O) :
    polynomialRingsDef_1170 ρ (y + y') = polynomialRingsDef_1170 ρ y + polynomialRingsDef_1170 ρ y' := by
  rw [polynomial_rings_mem_lem_526 ρ hy, polynomial_rings_mem_lem_526 ρ hy', polynomial_rings_mem_lem_526 ρ (add_mem hy hy'),
    ← map_add]
  rfl

omit [CharZero Ω] in
theorem sum_mem_lem_118 {ι : Type} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, f i ∈ O) :
    polynomialRingsDef_1170 ρ (∑ i ∈ s, f i) = ∑ i ∈ s, polynomialRingsDef_1170 ρ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, polynomial_rings_mem_lem_526 ρ O.zero_mem]; exact map_zero ρ
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, polynomial_rings_eq_lem_4900 ρ (h a (mem_insert_self a s))
      (sum_mem fun i hi => h i (mem_insert_of_mem hi)), ih fun i hi => h i (mem_insert_of_mem hi)]

omit [CharZero Ω] in
theorem val_iff_lem_358 (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {y : Ω}
    (h : y ∈ O) : polynomialRingsDef_1170 ρ y = 0 ↔ O.valuation y < 1 := by
  rw [polynomial_rings_mem_lem_526 ρ h, hρ]

theorem polynomial_rings_mem_lem_24 {y : Ω} (hy : y ∈ 𝒲.H) (hD : D y / y ∈ O) : defect 𝒲 D y ∈ O :=
  sub_mem hD (𝒲.integral y hy)

theorem polynomial_rings_eq_lem_2098 : IsPolynomialRingsEqZeroPred4 𝒲 D 1 :=
  Or.inr ⟨(𝒲.unit 1 (map_one _)).1, by simp⟩

theorem polynomial_rings_prop_lem_334 {y y' : Ω} (hy : IsPolynomialRingsEqZeroPred4 𝒲 D y)
    (hy' : IsPolynomialRingsEqZeroPred4 𝒲 D y') : IsPolynomialRingsEqZeroPred4 𝒲 D (y * y') := by
  rcases hy with rfl | ⟨h_eq_hyp_1518, h_mem_hyp_2612⟩
  · exact Or.inl (zero_mul _)
  rcases hy' with rfl | ⟨h_step_hyp_25728, h_mem_hyp_1988⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨(𝒲.mul y h_eq_hyp_1518 y' h_step_hyp_25728).1, ?_⟩
  rw [polynomial_rings_eq_lem_98 D (polynomial_rings_ne_zero_lem_252 𝒲 h_eq_hyp_1518) (polynomial_rings_ne_zero_lem_252 𝒲 h_step_hyp_25728)]
  exact add_mem h_mem_hyp_2612 h_mem_hyp_1988

@[simp] theorem polynomial_rings_eq_lem_886 (y : Ω) : (finrankDef_24 ρ χ 𝒲 D y).fst = χ y := by simp [finrankDef_24]

@[simp] theorem polynomial_rings_eq_lem_3198 (y : Ω) :
    (finrankDef_24 ρ χ 𝒲 D y).snd = χ y * polynomialRingsDef_1170 ρ (defect 𝒲 D y) := by simp [finrankDef_24]

theorem val_iff_lem_214 : finrankDef_24 ρ χ 𝒲 D 0 = 0 :=
  TrivSqZeroExt.ext (by simp) (by simp)

theorem polynomial_rings_eq_of_val_lem_12 (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) :
    finrankDef_24 ρ χ 𝒲 D 1 = 1 := by
  have hu := 𝒲.unit 1 (map_one _)
  have hm : defect 𝒲 D 1 = -𝒲.ch 1 := by simp [defect]
  have hO : -𝒲.ch 1 ∈ O := neg_mem (𝒲.integral 1 hu.1)
  refine TrivSqZeroExt.ext (by simp) ?_
  rw [polynomial_rings_eq_lem_3198, hm, (val_iff_lem_358 ρ hρ hO).2 (by rw [Valuation.map_neg]; exact hu.2),
    mul_zero, TrivSqZeroExt.snd_one]

theorem polynomial_rings_eq_of_val_lem_8 (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {y y' : Ω}
    (hy : IsPolynomialRingsEqZeroPred4 𝒲 D y) (hy' : IsPolynomialRingsEqZeroPred4 𝒲 D y') :
    finrankDef_24 ρ χ 𝒲 D (y * y') = finrankDef_24 ρ χ 𝒲 D y * finrankDef_24 ρ χ 𝒲 D y' := by
  rcases hy with rfl | ⟨h_eq_hyp_1518, h_mem_hyp_2612⟩
  · rw [zero_mul, val_iff_lem_214, zero_mul]
  rcases hy' with rfl | ⟨h_step_hyp_25728, h_mem_hyp_1988⟩
  · rw [mul_zero, val_iff_lem_214, mul_zero]
  obtain ⟨hH, hκ⟩ := 𝒲.mul y h_eq_hyp_1518 y' h_step_hyp_25728
  have hl := polynomial_rings_eq_lem_98 D (polynomial_rings_ne_zero_lem_252 𝒲 h_eq_hyp_1518) (polynomial_rings_ne_zero_lem_252 𝒲 h_step_hyp_25728)
  have h_step_hyp_24450 : 𝒲.ch (y * y') - 𝒲.ch y - 𝒲.ch y' ∈ O := (O.valuation_le_one_iff _).1 hκ.le
  have hd : defect 𝒲 D (y * y') + (𝒲.ch (y * y') - 𝒲.ch y - 𝒲.ch y') =
      defect 𝒲 D y + defect 𝒲 D y' := by
    simp only [defect, hl]; ring
  have h1 : defect 𝒲 D (y * y') ∈ O := polynomial_rings_mem_lem_24 𝒲 D hH (by rw [hl]; exact add_mem h_mem_hyp_2612 h_mem_hyp_1988)
  have hres := congrArg (polynomialRingsDef_1170 ρ) hd
  rw [polynomial_rings_eq_lem_4900 ρ h1 h_step_hyp_24450, (val_iff_lem_358 ρ hρ h_step_hyp_24450).2 hκ, add_zero,
    polynomial_rings_eq_lem_4900 ρ (polynomial_rings_mem_lem_24 𝒲 D h_eq_hyp_1518 h_mem_hyp_2612) (polynomial_rings_mem_lem_24 𝒲 D h_step_hyp_25728 h_mem_hyp_1988)] at hres
  refine TrivSqZeroExt.ext (by simp) ?_
  rw [DualNumber.snd_mul, polynomial_rings_eq_lem_3198, polynomial_rings_eq_lem_3198, polynomial_rings_eq_lem_3198, polynomial_rings_eq_lem_886, polynomial_rings_eq_lem_886, hres,
    map_mul]
  ring

theorem prod_mem_of_val_lem (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {ι : Type}
    (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, IsPolynomialRingsEqZeroPred4 𝒲 D (f i)) :
    IsPolynomialRingsEqZeroPred4 𝒲 D (∏ i ∈ s, f i) ∧
      finrankDef_24 ρ χ 𝒲 D (∏ i ∈ s, f i) = ∏ i ∈ s, finrankDef_24 ρ χ 𝒲 D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨polynomial_rings_eq_lem_2098 𝒲 D, by rw [prod_empty, prod_empty, polynomial_rings_eq_of_val_lem_12 ρ χ 𝒲 D hρ]⟩
  | @insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hf i (mem_insert_of_mem hi)
    have ha' := hf a (mem_insert_self a s)
    rw [prod_insert ha, prod_insert ha, polynomial_rings_eq_of_val_lem_8 ρ χ 𝒲 D hρ ha' h1, h2]
    exact ⟨polynomial_rings_prop_lem_334 𝒲 D ha' h1, rfl⟩

theorem polynomial_rings_eq_of_val_lem_4 (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {y : Ω}
    (hy : IsPolynomialRingsEqZeroPred4 𝒲 D y) (k : ℕ) :
    IsPolynomialRingsEqZeroPred4 𝒲 D (y ^ k) ∧ finrankDef_24 ρ χ 𝒲 D (y ^ k) = finrankDef_24 ρ χ 𝒲 D y ^ k := by
  induction k with
  | zero =>
    refine ⟨by rw [pow_zero]; exact polynomial_rings_eq_lem_2098 𝒲 D, ?_⟩
    rw [pow_zero, pow_zero, polynomial_rings_eq_of_val_lem_12 ρ χ 𝒲 D hρ]
  | succ k ih =>
    rw [pow_succ, pow_succ, polynomial_rings_eq_of_val_lem_8 ρ χ 𝒲 D hρ ih.1 hy, ih.2]
    exact ⟨polynomial_rings_prop_lem_334 𝒲 D ih.1 hy, rfl⟩

theorem prod_eq_of_val_lem (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {n : ℕ}
    (q : Fin n → Ω) (hq : ∀ m, IsPolynomialRingsEqZeroPred4 𝒲 D (q m)) (e : Fin n → ℕ) :
    IsPolynomialRingsEqZeroPred4 𝒲 D (∏ m, q m ^ e m) ∧
      finrankDef_24 ρ χ 𝒲 D (∏ m, q m ^ e m) = ∏ m, finrankDef_24 ρ χ 𝒲 D (q m) ^ e m := by
  obtain ⟨h1, h2⟩ := prod_mem_of_val_lem ρ χ 𝒲 D hρ univ (fun m => q m ^ e m)
    fun m _ => (polynomial_rings_eq_of_val_lem_4 ρ χ 𝒲 D hρ (hq m) (e m)).1
  exact ⟨h1, h2.trans (prod_congr rfl fun m _ => (polynomial_rings_eq_of_val_lem_4 ρ χ 𝒲 D hρ (hq m) (e m)).2)⟩

theorem sum_eq_zero_of_poly_coeff_lem [Nontrivial R] [IsAlgClosed Ω] (h_step_hyp_58228 : MvpolyPolyCoeffStruct22)
    (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1)
    (hχ : ∀ y y' : Ω, y' ≠ 0 → (χ y = χ y' ↔ O.valuation (y / y' - 1) < 1)) {n : ℕ}
    (F : Fin n → Ω) (hF : ∀ l, IsPolynomialRingsEqZeroPred4 𝒲 D (F l))
    (hP : ∀ j, 𝒲.MatrixLinearExpansionNs D ((∏ l, (1 - Polynomial.X * Polynomial.C (F l))).coeff j)) :
    ∑ l, (finrankDef_24 ρ χ 𝒲 D (F l)).snd = 0 := by
  classical
  simp only [polynomial_rings_eq_lem_3198]
  rw [← sum_fiberwise_of_maps_to (t := univ.image fun l => χ (F l)) (g := fun l => χ (F l))
    (fun l _ => mem_image_of_mem _ (mem_univ l))]
  refine sum_eq_zero fun c hc => ?_
  obtain ⟨l₀, -, rfl⟩ := mem_image.1 hc
  by_cases h0 : F l₀ = 0
  · refine sum_eq_zero fun l hl => ?_
    rw [(mem_filter.1 hl).2, h0, map_zero, zero_mul]
  have hH := (hF l₀).resolve_left h0
  have hcan := h_step_hyp_58228 Ω O N n 1 𝒲 D (fun l _ => F l) (fun _ => F l₀) l₀ 0 (fun l _ => hF l)
    (fun _ => ⟨hH.1, by rw [div_self h0]; exact O.one_mem⟩) (by rw [div_self h0, map_one])
    (fun α => by
      have := hP (α 0)
      rw [← mvpoly_poly_coeff_eq_lem_108] at this
      exact this)
  obtain ⟨T, hT, hcan⟩ : ∃ T : Finset (Fin n),
      (∀ l, l ∈ T ↔ ∀ _ : Fin 1, O.valuation ((F l - F l₀) / F l₀) < 1) ∧
        O.valuation (∑ l ∈ T, (D (F l) / F l - 𝒲.ch (F l))) < 1 :=
    ⟨_, fun l => by simp, hcan⟩
  have h_step_hyp_61742 : T = univ.filter fun l => χ (F l) = χ (F l₀) := by
    ext l
    rw [hT, mem_filter, hχ _ _ h0, sub_div, div_self h0]
    simp
  have h_ne_zero_hyp_318 : ∀ l ∈ T, F l ≠ 0 := by
    intro l hl h_ne_zero_hyp_608
    rw [h_step_hyp_61742, mem_filter, h_ne_zero_hyp_608, map_zero] at hl
    exact (map_ne_zero χ).2 h0 hl.2.symm
  have h_mem_hyp_2748 : ∀ l ∈ T, defect 𝒲 D (F l) ∈ O := fun l hl =>
    polynomial_rings_mem_lem_24 𝒲 D ((hF l).resolve_left (h_ne_zero_hyp_318 l hl)).1 ((hF l).resolve_left (h_ne_zero_hyp_318 l hl)).2
  have hrw : ∀ l ∈ univ.filter (fun l => χ (F l) = χ (F l₀)),
      χ (F l) * polynomialRingsDef_1170 ρ (defect 𝒲 D (F l)) = χ (F l₀) * polynomialRingsDef_1170 ρ (defect 𝒲 D (F l)) :=
    fun l hl => by rw [(mem_filter.1 hl).2]
  rw [sum_congr rfl hrw, ← mul_sum, ← h_step_hyp_61742, ← sum_mem_lem_118 ρ T _ h_mem_hyp_2748,
    (val_iff_lem_358 ρ hρ (sum_mem h_mem_hyp_2748)).2 hcan, mul_zero]

end Dual

def polynomialRingsDef_638 {n c : ℕ} (M : Finset (Fin n)) (T : Fin c → Finset (Fin n)) (a : Fin c → ℕ)
    (o : Option (Fin n)) (m : Fin n) : ℕ :=
  (if m ∈ M then 1 else 0) + (if o = some m then 1 else 0) + ∑ j, if m ∈ T j then a j else 0

theorem prod_mem_lem_116 {A : Type} [CommMonoid A] {n c : ℕ} (M : Finset (Fin n))
    (T : Fin c → Finset (Fin n)) (a : Fin c → ℕ) (o : Option (Fin n)) (z : Fin n → A) :
    ∏ m, z m ^ polynomialRingsDef_638 M T a o m =
      (∏ m ∈ M, z m) * o.elim 1 z * ∏ j, (∏ m ∈ T j, z m) ^ a j := by
  classical
  simp only [polynomialRingsDef_638, pow_add, prod_mul_distrib]
  congr 1
  · congr 1
    · simp [pow_ite, prod_ite_mem]
    · cases o <;> simp [pow_ite, prod_ite_eq]
  · simp_rw [← prod_pow_eq_pow_sum]
    rw [prod_comm]
    refine prod_congr rfl fun j _ => ?_
    simp [pow_ite, prod_ite_mem, prod_pow]

theorem mvpoly_poly_sum_eq_zero_lem_16 {R : Type} [CommRing R] {n c : ℕ}
    (z : Fin n → Fin n → DualNumber R) (M : Finset (Fin n)) (T : Fin c → Finset (Fin n))
    (o : Option (Fin n)) (P : MvPolynomial (Fin c) R)
    (h : ∀ a ∈ P.support, ∑ l, (∏ m, z l m ^ polynomialRingsDef_638 M T (⇑a) o m).snd = 0) :
    ∑ l, ((∏ m ∈ M, z l m) * o.elim 1 (z l) *
      MvPolynomial.aeval (fun j => ∏ m ∈ T j, z l m) P).snd = 0 := by
  have hl : ∀ l, ((∏ m ∈ M, z l m) * o.elim 1 (z l) *
      MvPolynomial.aeval (fun j => ∏ m ∈ T j, z l m) P).snd =
        ∑ a ∈ P.support, P.coeff a * (∏ m, z l m ^ polynomialRingsDef_638 M T (⇑a) o m).snd := by
    intro l
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', mul_sum, TrivSqZeroExt.snd_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [prod_mem_lem_116, mul_left_comm, TrivSqZeroExt.algebraMap_eq_inl, DualNumber.snd_mul,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, zero_mul, add_zero]
  rw [sum_congr rfl fun l _ => hl l, sum_comm]
  exact sum_eq_zero fun a ha => by rw [← mul_sum, h a ha, mul_zero]

end Arithmetic2.V.SharpForm.PolynomialRingsDualNs
