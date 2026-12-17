module
public import Proofs.WittVector.WittMvpolyPolyDefs3

public section
namespace aux_sym_5167.aux_sym_3096.aux_sym_7037
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

variable {p : ℕ} [Fact p.Prime]

private def wittRingHomCoeffDef_2 (S : Type) [CommRing S] : WittVector p S →+* S where
  toFun x := x.coeff 0
  map_one' := WittVector.one_coeff_zero _ _
  map_mul' := WittVector.mul_coeff_zero
  map_zero' := by simp
  map_add' := WittVector.add_coeff_zero

private theorem aeval_of_mvpoly_lem_11 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {L : Type}
    (y : L → A) (F : MvPolynomial L ℤ) : f (aeval y F) = aeval (fun l => f (y l)) F :=
  comp_aeval_apply y f.toIntAlgHom F

private theorem finset_sum_mem_lem_96 {R : Type} [CommRing R] (a b : R) :
    (p : R) * ∑ i ∈ Finset.Ico 1 p, ((-((p.choose i : ℤ) / p) : ℤ) : R) * (a ^ i * b ^ (p - i)) =
      a ^ p + b ^ p - (a + b) ^ p := by
  have h_step_12338 : ∀ i ∈ Finset.Ico 1 p, (p : R) * (((-((p.choose i : ℤ) / p) : ℤ) : R) *
      (a ^ i * b ^ (p - i))) = -(a ^ i * b ^ (p - i) * p.choose i) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hd : (p : ℤ) ∣ p.choose i := by
      exact_mod_cast (Fact.out : p.Prime).dvd_choose_self (by omega) hi.2
    have hc : (p : R) * (((p.choose i : ℤ) / p : ℤ) : R) = p.choose i := by
      exact_mod_cast congrArg (Int.cast (R := R)) (Int.mul_ediv_cancel' hd)
    rw [Int.cast_neg]
    linear_combination (-(a ^ i * b ^ (p - i))) * hc
  rw [Finset.mul_sum, Finset.sum_congr rfl h_step_12338, add_pow, Finset.sum_range_succ,
    Finset.sum_range_eq_add_Ico _ (Fact.out : p.Prime).pos, Finset.sum_neg_distrib]
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.sub_self, Nat.choose_self,
    Nat.cast_one, one_mul, mul_one]
  ring

private theorem coeff_eq_of_witt_lem_3 {S : Type} [CommRing S] (a b : WittVector p S) :
    (a + b).coeff 1 = a.coeff 1 + b.coeff 1 + ∑ i ∈ Finset.Ico 1 p,
      ((-((p.choose i : ℤ) / p) : ℤ) : S) * (a.coeff 0 ^ i * b.coeff 0 ^ (p - i)) := by
  have h : WittVector.wittAdd p 1 = X (0, 1) + X (1, 1) + ∑ i ∈ Finset.Ico 1 p,
      ((-((p.choose i : ℤ) / p) : ℤ) : MvPolynomial (Fin 2 × ℕ) ℤ) *
        (X (0, 0) ^ i * X (1, 0) ^ (p - i)) := by
    have hW := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
    change bind₁ (WittVector.wittAdd p) _ = _ at hW
    simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right,
      rename_X, WittVector.wittAdd_zero, map_natCast] at hW
    apply mul_left_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero :
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) ≠ 0)
    rw [mul_add, finset_sum_mem_lem_96]
    linear_combination hW
  rw [WittVector.add_coeff, h]
  simp [WittVector.peval, Function.uncurry]

section weights
variable {K : Type} [Field K] {κ : Type} {dep : κ → ℕ} {ω : κ → ℝ}

private theorem aux_sym_6652 {γ γ' : ℝ} (h : γ ≤ γ') {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω γ) :
    Q ∈ submoduleDef_45 p dep K ω γ' :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

private theorem aux_mem_lem_2330 (v : aux_sym_384 dep) : (X v : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω (ω v.1.1 * aux_sym_3308 p v) :=
  aux_sym_6919.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, aux_sym_377, Finsupp.weight_single, one_smul]

private theorem sum_prod_mem_of_finset_lem_17 {τ : Type} {f : τ → AuxStruct4 K dep} {w : τ → ℝ}
    (hf : ∀ i, f i ∈ submoduleDef_45 p dep K ω (w i)) (e : τ → ℕ) (s : Finset τ) :
    ∏ i ∈ s, f i ^ e i ∈ submoduleDef_45 p dep K ω (∑ i ∈ s, (e i : ℝ) * w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_mem_lem_1507 (Submodule.zero_mem (submoduleDef_45 p dep K ω 0)) 0
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact aux_sym_3570 (aux_mem_lem_1507 (hf i) (e i)) ih

private theorem aeval_mem_lem_6 {κ' : Type} {h_step_5712 : κ' → ℕ} {ω' : κ' → ℝ}
    {g : aux_sym_384 dep → AuxStruct4 K h_step_5712} (hg : ∀ v, g v ∈ submoduleDef_45 p h_step_5712 K ω' (ω v.1.1 * aux_sym_3308 p v)) {Q : AuxStruct4 K dep}
    {γ : ℝ} (hQ : Q ∈ submoduleDef_45 p dep K ω γ) : aeval g Q ∈ submoduleDef_45 p h_step_5712 K ω' γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, ← Algebra.smul_def, Finsupp.prod]
  refine Submodule.smul_mem _ _ (aux_sym_6652 ?_ (sum_prod_mem_of_finset_lem_17 hg a a.support))
  refine le_of_eq_of_le ?_ (aux_sym_6919.1 hQ a ha)
  simp [aux_sym_377, Finsupp.weight_apply, Finsupp.sum]

private theorem aeval_mem_of_mvpoly_sum_lem_3 {σ : Type} [Fintype σ] {g : σ → AuxStruct4 K dep} {w : σ → ℝ}
    (hg : ∀ e, g e ∈ submoduleDef_45 p dep K ω (w e)) {f : MvPolynomial σ ℤ} {γ : ℝ}
    (hf : ∀ m ∈ f.support, ∑ e, (m e : ℝ) * w e ≤ γ) : aeval g f ∈ submoduleDef_45 p dep K ω γ := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, eq_intCast, ← zsmul_eq_mul]
  exact zsmul_mem (aux_sym_6652 (hf m hm) (sum_prod_mem_of_finset_lem_17 hg m Finset.univ)) _

private theorem finset_sum_mem_lem_30 {u w : AuxStruct4 K dep} {b : ℝ} (hu : u ∈ submoduleDef_45 p dep K ω b)
    (hw : w ∈ submoduleDef_45 p dep K ω b) : ∑ i ∈ Finset.Ico 1 p,
      ((-((p.choose i : ℤ) / p) : ℤ) : AuxStruct4 K dep) * (u ^ i * w ^ (p - i)) ∈
        submoduleDef_45 p dep K ω (p * b) := by
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [← zsmul_eq_mul]
  refine zsmul_mem (aux_sym_6652 (le_of_eq ?_) (aux_sym_3570 (aux_mem_lem_1507 hu i) (aux_mem_lem_1507 hw (p - i)))) _
  rw [Nat.cast_sub (Finset.mem_Ico.1 hi).2.le]
  ring

private theorem aux_eq_lem_12449 {v : aux_sym_384 fun _ : κ => 2} (aux_sym_6589 : v.1.2 = 0) : aux_sym_3308 p v = 1 / p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_3308, aux_sym_6589, zero_add, pow_one]
  field_simp

private theorem aux_eq_lem_6062 {v : aux_sym_384 fun _ : κ => 2} (aux_sym_6589 : v.1.2 = 1) : aux_sym_3308 p v = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_3308, aux_sym_6589]
  field_simp

private theorem coeff_mem_lem_19 (v : aux_sym_384 fun _ : κ => 2) :
    (aux_sym_3790 p (fun _ : κ => 2) K v.1.1).coeff v.1.2 ∈ submoduleDef_45 p _ K ω (ω v.1.1 * aux_sym_3308 p v) := by
  obtain ⟨⟨l, i⟩, hi⟩ := v
  have hi' : i < 2 := hi
  simp only [aux_sym_3790, WittVector.coeff_mk, hi', dite_true]
  exact aux_mem_lem_2330 _

end weights

section shift
variable {ι κ : Type} [Fintype ι] [Fintype κ] {c : ℕ} {τ : ι → ℝ} {t₀ s : ℝ}

variable (κ) in
private def optionDef_126 (τ : ι → ℝ) (c : ℕ) (t₀ s : ℝ) : ι ⊕ Option κ → ℝ :=
  Sum.elim τ fun e => e.elim s fun _ => -(2 * s + c * t₀)

private theorem sum_le_of_option_lem_4 (ht : 0 ≤ t₀) (hs : 0 ≤ s) (hτ : ∀ l, τ l ≤ t₀)
    {m : ι ⊕ Option κ →₀ ℕ} (aux_sym_6589 : m (.inr none) ≤ 2 * ∑ i, m (.inr (some i)))
    (hx : ∑ l, m (.inl l) ≤ c * ∑ i, m (.inr (some i))) :
    ∑ e, (m e : ℝ) * Sum.elim τ (fun e => e.elim s fun _ => -(2 * s + c * t₀)) e ≤ 0 := by
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some, ← Finset.sum_mul]
  have hτ' : ∑ l, (m (.inl l) : ℝ) * τ l ≤ (∑ l, (m (.inl l) : ℝ)) * t₀ := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hτ l) (Nat.cast_nonneg _)
  have hv' : (m (.inr none) : ℝ) ≤ 2 * ∑ i, (m (.inr (some i)) : ℝ) := by exact_mod_cast aux_sym_6589
  have hx' : ∑ l, (m (.inl l) : ℝ) ≤ c * ∑ i, (m (.inr (some i)) : ℝ) := by exact_mod_cast hx
  nlinarith [mul_le_mul_of_nonneg_right hx' ht, mul_le_mul_of_nonneg_right hv' hs]

variable (S : AuxNs347 ι κ c p) (K : Type) [Field K]

private theorem coeff_mem_lem_26 (ht : 0 ≤ t₀) (hs : 0 ≤ s) (hτ : ∀ l, τ l ≤ t₀) (l : ι) :
    (wittMvpolyAevalDef_2 p K (S.η l)).coeff 0 ∈
      submoduleDef_45 p _ K (optionDef_126 κ τ c t₀ s) 0 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  change wittRingHomCoeffDef_2 _ (aeval _ (S.η l)) ∈ _
  rw [aeval_of_mvpoly_lem_11]
  refine aeval_mem_of_mvpoly_sum_lem_3 (w := fun e => optionDef_126 κ τ c t₀ s e / p)
    (fun e => ?_) fun m hm => ?_
  · have h := coeff_mem_lem_19 (p := p) (K := K) (ω := optionDef_126 κ τ c t₀ s)
      (Subtype.mk (e, 0) (by norm_num))
    rw [aux_eq_lem_12449 (p := p) (κ := ι ⊕ Option κ) (v := Subtype.mk (e, 0) (by norm_num)) rfl,
      mul_one_div] at h
    exact h
  · obtain ⟨-, aux_sym_6589, hx⟩ := S.support l m hm
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    exact div_nonpos_of_nonpos_of_nonneg (sum_le_of_option_lem_4 ht hs hτ aux_sym_6589 hx) hp.le

private theorem witt_coeff_mem_lem_4 (ht : 0 ≤ t₀) (hs : 0 ≤ s) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀)
    (v : aux_sym_384 fun _ : ι => 2) :
    (aux_sym_3790 p (fun _ : ι ⊕ Option κ => 2) K (.inl v.1.1) +
      WittVector.teichmuller p ((wittMvpolyAevalDef_2 p K (S.η v.1.1)).coeff 0)).coeff v.1.2 ∈
        submoduleDef_45 p _ K (optionDef_126 κ τ c t₀ s) (τ v.1.1 * aux_sym_3308 p v) := by
  have hη := coeff_mem_lem_26 S K ht hs (fun l => (hτ l).2) v.1.1
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hl := (hτ l).1
  have hX : ∀ (i : ℕ) (hi : i < 2), (aux_sym_3790 p (fun _ : ι ⊕ Option κ => 2) K (.inl l)).coeff i ∈
      submoduleDef_45 p _ K (optionDef_126 κ τ c t₀ s)
        (τ l * aux_sym_3308 (dep := fun _ : ι => 2) p (Subtype.mk (l, i) hi)) := fun i hi => by
    have h := coeff_mem_lem_19 (p := p) (K := K) (ω := optionDef_126 κ τ c t₀ s)
      (Subtype.mk (Sum.inl l, i) hi)
    simp only [optionDef_126, Sum.elim_inl] at h
    exact h
  have hj : j < 2 := hj
  interval_cases j
  · rw [WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero]
    exact add_mem (hX 0 hj) (aux_sym_6652 (mul_nonneg hl (aux_lt_lem_377 _).le) hη)
  · rw [coeff_eq_of_witt_lem_3, WittVector.teichmuller_coeff_pos p _ 1 one_pos, add_zero,
      WittVector.teichmuller_coeff_zero]
    refine add_mem (hX 1 hj) (aux_sym_6652 (le_of_eq ?_) (finset_sum_mem_lem_30 (hX 0 (by norm_num))
      (aux_sym_6652 (mul_nonneg hl (aux_lt_lem_377 _).le) hη)))
    rw [aux_eq_lem_12449 (p := p) (κ := ι) (v := Subtype.mk (l, 0) (by norm_num)) rfl,
      aux_eq_lem_6062 (p := p) (κ := ι) (v := Subtype.mk (l, 1) hj) rfl]
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    field_simp

end shift

theorem aux_lem_21587 : auxDef_5860 := by
  intro ι κ _ _ c p _ S K _ _ τ t₀ s γ ht hs hτ A hA
  exact aeval_mem_lem_6 (witt_coeff_mem_lem_4 S K ht hs hτ) hA

end aux_sym_5167.aux_sym_3096.aux_sym_7037
