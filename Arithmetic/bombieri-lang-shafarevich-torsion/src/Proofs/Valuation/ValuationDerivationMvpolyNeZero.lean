module

public import Proofs.Derivation.DerivationMvpolyPoly29

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303.ValuationDerivationNs2
open Finset

theorem aux_ne_zero_lem_618 {Ω : Type} [Field Ω] {O : ValuationSubring Ω} {N : ℕ}
    (𝒲 : AuxNs175 O N) {y : Ω} (h : y ∈ 𝒲.H) : y ≠ 0 :=
  fun h0 => 𝒲.ne_zero (h0 ▸ h)

theorem mvpoly_poly_lem_36 {Ω : Type} [Field Ω] {n : ℕ} (F : Fin n → Ω) (α : Fin 1 →₀ ℕ) :
    (∏ l, (1 - ∑ j : Fin 1, MvPolynomial.X j * MvPolynomial.C (F l)) :
      MvPolynomial (Fin 1) Ω).coeff α =
      (∏ l, (1 - Polynomial.X * Polynomial.C (F l))).coeff (α 0) := by
  set P : MvPolynomial (Fin 1) Ω :=
    ∏ l, (1 - ∑ j : Fin 1, MvPolynomial.X j * MvPolynomial.C (F l)) with h_step_45036
  have hC : ∀ r : Ω, MvPolynomial.finSuccEquiv Ω 0 (MvPolynomial.C r) =
      Polynomial.C (MvPolynomial.C r) := fun r => by simp [MvPolynomial.finSuccEquiv_apply]
  have hg : (MvPolynomial.finSuccEquiv Ω 0 P).map MvPolynomial.constantCoeff =
      ∏ l, (1 - Polynomial.X * Polynomial.C (F l)) := by
    simp [h_step_45036, hC, Polynomial.map_prod, MvPolynomial.finSuccEquiv_X_zero]
  have hα : α = Finsupp.cons (α 0) 0 := by
    refine Finsupp.ext fun j => ?_
    rw [Fin.fin_one_eq_zero j, Finsupp.cons_zero]
  rw [← hg, Polynomial.coeff_map, MvPolynomial.constantCoeff_eq,
    MvPolynomial.finSuccEquiv_coeff_coeff, ← hα]

theorem aux_eq_lem_265 {Ω : Type} [Field Ω] [CharZero Ω] (D : Derivation ℚ Ω Ω) {y y' : Ω}
    (hy : y ≠ 0) (hy' : y' ≠ 0) : D (y * y') / (y * y') = D y / y + D y' / y' := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, div_add_div _ _ hy hy']
  congr 1
  ring

theorem prod_eq_of_finset_lem_12 {R ι : Type} [CommRing R] (s : Finset ι) (f : ι → DualNumber R) :
    (∏ i ∈ s, f i).fst = ∏ i ∈ s, (f i).fst :=
  map_prod (TrivSqZeroExt.fstHom R R R) f s

section Dual

variable {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {N : ℕ}
  {R : Type} [CommRing R] (ρ : O →+* R) (χ : Ω →*₀ R) (𝒲 : AuxNs175 O N)
  (D : Derivation ℚ Ω Ω)

open Classical in
def aux_decl_974 (y : Ω) : R := if h : y ∈ O then ρ ⟨y, h⟩ else 0

def aux_sym_3781 (y : Ω) : Ω := D y / y - 𝒲.ch y

def auxDef_1951 (y : Ω) : Prop := y = 0 ∨ y ∈ 𝒲.H ∧ D y / y ∈ O

def aux_decl_1000 (y : Ω) : DualNumber R :=
  TrivSqZeroExt.inl (χ y) + TrivSqZeroExt.inr (χ y * aux_decl_974 ρ (aux_sym_3781 𝒲 D y))

omit [CharZero Ω] in
theorem aux_eq_lem_13559 {y : Ω} (h : y ∈ O) : aux_decl_974 ρ y = ρ ⟨y, h⟩ := by simp [aux_decl_974, h]

omit [CharZero Ω] in
theorem aux_eq_lem_10977 {y y' : Ω} (hy : y ∈ O) (hy' : y' ∈ O) :
    aux_decl_974 ρ (y + y') = aux_decl_974 ρ y + aux_decl_974 ρ y' := by
  rw [aux_eq_lem_13559 ρ hy, aux_eq_lem_13559 ρ hy', aux_eq_lem_13559 ρ (add_mem hy hy'),
    ← map_add]
  rfl

omit [CharZero Ω] in
theorem sum_eq_of_finset_lem_10 {ι : Type} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, f i ∈ O) :
    aux_decl_974 ρ (∑ i ∈ s, f i) = ∑ i ∈ s, aux_decl_974 ρ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, aux_eq_lem_13559 ρ O.zero_mem]; exact map_zero ρ
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, aux_eq_lem_10977 ρ (h a (mem_insert_self a s))
      (sum_mem fun i hi => h i (mem_insert_of_mem hi)), ih fun i hi => h i (mem_insert_of_mem hi)]

omit [CharZero Ω] in
theorem aux_iff_lem_1496 (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {y : Ω}
    (h : y ∈ O) : aux_decl_974 ρ y = 0 ↔ O.valuation y < 1 := by
  rw [aux_eq_lem_13559 ρ h, hρ]

theorem aux_mem_lem_84 {y : Ω} (hy : y ∈ 𝒲.H) (hD : D y / y ∈ O) : aux_sym_3781 𝒲 D y ∈ O :=
  sub_mem hD (𝒲.integral y hy)

theorem aux_lem_9566 : auxDef_1951 𝒲 D 1 :=
  Or.inr ⟨(𝒲.unit 1 (map_one _)).1, by simp⟩

theorem aux_lem_5601 {y y' : Ω} (hy : auxDef_1951 𝒲 D y)
    (hy' : auxDef_1951 𝒲 D y') : auxDef_1951 𝒲 D (y * y') := by
  rcases hy with rfl | ⟨h_step_8828, h_step_33697⟩
  · exact Or.inl (zero_mul _)
  rcases hy' with rfl | ⟨h_step_22739, h_step_25538⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨(𝒲.mul y h_step_8828 y' h_step_22739).1, ?_⟩
  rw [aux_eq_lem_265 D (aux_ne_zero_lem_618 𝒲 h_step_8828) (aux_ne_zero_lem_618 𝒲 h_step_22739)]
  exact add_mem h_step_33697 h_step_25538

@[simp] theorem aux_eq_lem_2216 (y : Ω) : (aux_decl_1000 ρ χ 𝒲 D y).fst = χ y := by simp [aux_decl_1000]

@[simp] theorem aux_eq_lem_7140 (y : Ω) :
    (aux_decl_1000 ρ χ 𝒲 D y).snd = χ y * aux_decl_974 ρ (aux_sym_3781 𝒲 D y) := by simp [aux_decl_1000]

theorem aux_eq_zero_lem_872 : aux_decl_1000 ρ χ 𝒲 D 0 = 0 :=
  TrivSqZeroExt.ext (by simp) (by simp)

theorem aux_eq_lem_11165 (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) :
    aux_decl_1000 ρ χ 𝒲 D 1 = 1 := by
  have hu := 𝒲.unit 1 (map_one _)
  have hm : aux_sym_3781 𝒲 D 1 = -𝒲.ch 1 := by simp [aux_sym_3781]
  have hO : -𝒲.ch 1 ∈ O := neg_mem (𝒲.integral 1 hu.1)
  refine TrivSqZeroExt.ext (by simp) ?_
  rw [aux_eq_lem_7140, hm, (aux_iff_lem_1496 ρ hρ hO).2 (by rw [Valuation.map_neg]; exact hu.2),
    mul_zero, TrivSqZeroExt.snd_one]

theorem aux_eq_lem_4187 (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {y y' : Ω}
    (hy : auxDef_1951 𝒲 D y) (hy' : auxDef_1951 𝒲 D y') :
    aux_decl_1000 ρ χ 𝒲 D (y * y') = aux_decl_1000 ρ χ 𝒲 D y * aux_decl_1000 ρ χ 𝒲 D y' := by
  rcases hy with rfl | ⟨h_step_8828, h_step_33697⟩
  · rw [zero_mul, aux_eq_zero_lem_872, zero_mul]
  rcases hy' with rfl | ⟨h_step_22739, h_step_25538⟩
  · rw [mul_zero, aux_eq_zero_lem_872, mul_zero]
  obtain ⟨hH, hκ⟩ := 𝒲.mul y h_step_8828 y' h_step_22739
  have hl := aux_eq_lem_265 D (aux_ne_zero_lem_618 𝒲 h_step_8828) (aux_ne_zero_lem_618 𝒲 h_step_22739)
  have h_step_21657 : 𝒲.ch (y * y') - 𝒲.ch y - 𝒲.ch y' ∈ O := (O.valuation_le_one_iff _).1 hκ.le
  have hd : aux_sym_3781 𝒲 D (y * y') + (𝒲.ch (y * y') - 𝒲.ch y - 𝒲.ch y') =
      aux_sym_3781 𝒲 D y + aux_sym_3781 𝒲 D y' := by
    simp only [aux_sym_3781, hl]; ring
  have h1 : aux_sym_3781 𝒲 D (y * y') ∈ O := aux_mem_lem_84 𝒲 D hH (by rw [hl]; exact add_mem h_step_33697 h_step_25538)
  have hres := congrArg (aux_decl_974 ρ) hd
  rw [aux_eq_lem_10977 ρ h1 h_step_21657, (aux_iff_lem_1496 ρ hρ h_step_21657).2 hκ, add_zero,
    aux_eq_lem_10977 ρ (aux_mem_lem_84 𝒲 D h_step_8828 h_step_33697) (aux_mem_lem_84 𝒲 D h_step_22739 h_step_25538)] at hres
  refine TrivSqZeroExt.ext (by simp) ?_
  rw [DualNumber.snd_mul, aux_eq_lem_7140, aux_eq_lem_7140, aux_eq_lem_7140, aux_eq_lem_2216, aux_eq_lem_2216, hres,
    map_mul]
  ring

theorem prod_eq_of_finset_lem_23 (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {ι : Type}
    (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, auxDef_1951 𝒲 D (f i)) :
    auxDef_1951 𝒲 D (∏ i ∈ s, f i) ∧
      aux_decl_1000 ρ χ 𝒲 D (∏ i ∈ s, f i) = ∏ i ∈ s, aux_decl_1000 ρ χ 𝒲 D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨aux_lem_9566 𝒲 D, by rw [prod_empty, prod_empty, aux_eq_lem_11165 ρ χ 𝒲 D hρ]⟩
  | @insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hf i (mem_insert_of_mem hi)
    have ha' := hf a (mem_insert_self a s)
    rw [prod_insert ha, prod_insert ha, aux_eq_lem_4187 ρ χ 𝒲 D hρ ha' h1, h2]
    exact ⟨aux_lem_5601 𝒲 D ha' h1, rfl⟩

theorem aux_eq_lem_1474 (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {y : Ω}
    (hy : auxDef_1951 𝒲 D y) (k : ℕ) :
    auxDef_1951 𝒲 D (y ^ k) ∧ aux_decl_1000 ρ χ 𝒲 D (y ^ k) = aux_decl_1000 ρ χ 𝒲 D y ^ k := by
  induction k with
  | zero =>
    refine ⟨by rw [pow_zero]; exact aux_lem_9566 𝒲 D, ?_⟩
    rw [pow_zero, pow_zero, aux_eq_lem_11165 ρ χ 𝒲 D hρ]
  | succ k ih =>
    rw [pow_succ, pow_succ, aux_eq_lem_4187 ρ χ 𝒲 D hρ ih.1 hy, ih.2]
    exact ⟨aux_lem_5601 𝒲 D ih.1 hy, rfl⟩

theorem prod_eq_lem_143 (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {n : ℕ}
    (q : Fin n → Ω) (hq : ∀ m, auxDef_1951 𝒲 D (q m)) (e : Fin n → ℕ) :
    auxDef_1951 𝒲 D (∏ m, q m ^ e m) ∧
      aux_decl_1000 ρ χ 𝒲 D (∏ m, q m ^ e m) = ∏ m, aux_decl_1000 ρ χ 𝒲 D (q m) ^ e m := by
  obtain ⟨h1, h2⟩ := prod_eq_of_finset_lem_23 ρ χ 𝒲 D hρ univ (fun m => q m ^ e m)
    fun m _ => (aux_eq_lem_1474 ρ χ 𝒲 D hρ (hq m) (e m)).1
  exact ⟨h1, h2.trans (prod_congr rfl fun m _ => (aux_eq_lem_1474 ρ χ 𝒲 D hρ (hq m) (e m)).2)⟩

theorem sum_eq_zero_of_poly_coeff_lem [Nontrivial R] [IsAlgClosed Ω] (h_step_51528 : derivationMvpolyCoeffDef)
    (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1)
    (hχ : ∀ y y' : Ω, y' ≠ 0 → (χ y = χ y' ↔ O.valuation (y / y' - 1) < 1)) {n : ℕ}
    (F : Fin n → Ω) (hF : ∀ l, auxDef_1951 𝒲 D (F l))
    (hP : ∀ j, 𝒲.aux_sym_7087 D ((∏ l, (1 - Polynomial.X * Polynomial.C (F l))).coeff j)) :
    ∑ l, (aux_decl_1000 ρ χ 𝒲 D (F l)).snd = 0 := by
  classical
  simp only [aux_eq_lem_7140]
  rw [← sum_fiberwise_of_maps_to (t := univ.image fun l => χ (F l)) (g := fun l => χ (F l))
    (fun l _ => mem_image_of_mem _ (mem_univ l))]
  refine sum_eq_zero fun c hc => ?_
  obtain ⟨l₀, -, rfl⟩ := mem_image.1 hc
  by_cases h0 : F l₀ = 0
  · refine sum_eq_zero fun l hl => ?_
    rw [(mem_filter.1 hl).2, h0, map_zero, zero_mul]
  have hH := (hF l₀).resolve_left h0
  have hcan := h_step_51528 Ω O N n 1 𝒲 D (fun l _ => F l) (fun _ => F l₀) l₀ 0 (fun l _ => hF l)
    (fun _ => ⟨hH.1, by rw [div_self h0]; exact O.one_mem⟩) (by rw [div_self h0, map_one])
    (fun α => by
      have := hP (α 0)
      rw [← mvpoly_poly_lem_36] at this
      exact this)
  obtain ⟨T, hT, hcan⟩ : ∃ T : Finset (Fin n),
      (∀ l, l ∈ T ↔ ∀ _ : Fin 1, O.valuation ((F l - F l₀) / F l₀) < 1) ∧
        O.valuation (∑ l ∈ T, (D (F l) / F l - 𝒲.ch (F l))) < 1 :=
    ⟨_, fun l => by simp, hcan⟩
  have h_step_54640 : T = univ.filter fun l => χ (F l) = χ (F l₀) := by
    ext l
    rw [hT, mem_filter, hχ _ _ h0, sub_div, div_self h0]
    simp
  have h_step_9666 : ∀ l ∈ T, F l ≠ 0 := by
    intro l hl h_step_17229
    rw [h_step_54640, mem_filter, h_step_17229, map_zero] at hl
    exact (map_ne_zero χ).2 h0 hl.2.symm
  have h_step_35674 : ∀ l ∈ T, aux_sym_3781 𝒲 D (F l) ∈ O := fun l hl =>
    aux_mem_lem_84 𝒲 D ((hF l).resolve_left (h_step_9666 l hl)).1 ((hF l).resolve_left (h_step_9666 l hl)).2
  have hrw : ∀ l ∈ univ.filter (fun l => χ (F l) = χ (F l₀)),
      χ (F l) * aux_decl_974 ρ (aux_sym_3781 𝒲 D (F l)) = χ (F l₀) * aux_decl_974 ρ (aux_sym_3781 𝒲 D (F l)) :=
    fun l hl => by rw [(mem_filter.1 hl).2]
  rw [sum_congr rfl hrw, ← mul_sum, ← h_step_54640, ← sum_eq_of_finset_lem_10 ρ T _ h_step_35674,
    (aux_iff_lem_1496 ρ hρ (sum_mem h_step_35674)).2 hcan, mul_zero]

end Dual

def auxDef_7197 {n c : ℕ} (M : Finset (Fin n)) (T : Fin c → Finset (Fin n)) (a : Fin c → ℕ)
    (o : Option (Fin n)) (m : Fin n) : ℕ :=
  (if m ∈ M then 1 else 0) + (if o = some m then 1 else 0) + ∑ j, if m ∈ T j then a j else 0

theorem prod_mem_of_finset_option_lem {A : Type} [CommMonoid A] {n c : ℕ} (M : Finset (Fin n))
    (T : Fin c → Finset (Fin n)) (a : Fin c → ℕ) (o : Option (Fin n)) (z : Fin n → A) :
    ∏ m, z m ^ auxDef_7197 M T a o m =
      (∏ m ∈ M, z m) * o.elim 1 z * ∏ j, (∏ m ∈ T j, z m) ^ a j := by
  classical
  simp only [auxDef_7197, pow_add, prod_mul_distrib]
  congr 1
  · congr 1
    · simp [pow_ite, prod_ite_mem]
    · cases o <;> simp [pow_ite, prod_ite_eq]
  · simp_rw [← prod_pow_eq_pow_sum]
    rw [prod_comm]
    refine prod_congr rfl fun j _ => ?_
    simp [pow_ite, prod_ite_mem, prod_pow]

theorem mvpoly_aeval_eq_zero_of_finset_lem_4 {R : Type} [CommRing R] {n c : ℕ}
    (z : Fin n → Fin n → DualNumber R) (M : Finset (Fin n)) (T : Fin c → Finset (Fin n))
    (o : Option (Fin n)) (P : MvPolynomial (Fin c) R)
    (h : ∀ a ∈ P.support, ∑ l, (∏ m, z l m ^ auxDef_7197 M T (⇑a) o m).snd = 0) :
    ∑ l, ((∏ m ∈ M, z l m) * o.elim 1 (z l) *
      MvPolynomial.aeval (fun j => ∏ m ∈ T j, z l m) P).snd = 0 := by
  have hl : ∀ l, ((∏ m ∈ M, z l m) * o.elim 1 (z l) *
      MvPolynomial.aeval (fun j => ∏ m ∈ T j, z l m) P).snd =
        ∑ a ∈ P.support, P.coeff a * (∏ m, z l m ^ auxDef_7197 M T (⇑a) o m).snd := by
    intro l
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', mul_sum, TrivSqZeroExt.snd_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [prod_mem_of_finset_option_lem, mul_left_comm, TrivSqZeroExt.algebraMap_eq_inl, DualNumber.snd_mul,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, zero_mul, add_zero]
  rw [sum_congr rfl fun l _ => hl l, sum_comm]
  exact sum_eq_zero fun a ha => by rw [← mul_sum, h a ha, mul_zero]

end aux_sym_5167.V.AuxNs1303.ValuationDerivationNs2
