import Proofs.WittSubspace.FixedDegreeDefsWittMvpolyPoly

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)

private def wittSubspaceDef_172 (p : ℕ) (m c : ℕ) (K : Type) [Field K] {S η : Type} [CommRing S]
    [Algebra K S] (w : η → WittVector p S) (n : ℤ) : Submodule K S :=
  wittSubmoduleWittDef_2 p K (m + 1) w (c * n / p ^ m)

private def primeDef_48 (p m Γ : ℕ) {κ : Type} (v : ConvexMeasureNs106 fun _ : κ => m + 1) : ℤ :=
  (p : ℤ) ^ v.1.2 * (Γ - 2 * v.1.2)

private theorem mono_le_of_witt_prime_lem (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {p : ℕ} [Fact p.Prime] {m c : ℕ} {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S) :
    Monotone (wittSubspaceDef_172 p m c K w) ∧ (1 : S) ∈ wittSubspaceDef_172 p m c K w 0 ∧
      ∀ a b, wittSubspaceDef_172 p m c K w a * wittSubspaceDef_172 p m c K w b ≤ wittSubspaceDef_172 p m c K w (a + b) := by
  obtain ⟨hmono, h1, hmul, -⟩ := val_fld_5846 p K (m + 1) η S w
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine ⟨fun a b hab => hmono ?_, by simpa [wittSubspaceDef_172] using h1, fun a b => ?_⟩
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (Nat.cast_nonneg c)) hp.le
  · refine Submodule.mul_le.2 fun y hy z hz => ?_
    have := hmul _ _ y z hy hz
    simp only [wittSubspaceDef_172, Int.cast_add] at this ⊢
    convert this using 2
    ring

private def MatrixLinearNs130 (p : ℕ) (m Γ c : ℕ) (K : Type) [Field K] {S η κ : Type}
    [CommRing S] [Algebra K S] (w : η → WittVector p S) (γ : ℤ)
    (a : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    wittSubspaceDef_172 p m c K w (Finsupp.weight (primeDef_48 p m Γ) I - p ^ j * (γ - 2 * j))

section Graded
variable {p : ℕ} [Fact p.Prime] {m Γ c : ℕ} {K S η κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

private theorem MatrixLinearNs130.mono (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {γ γ' : ℤ} (h : γ' ≤ γ)
    {a : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)} (ha : MatrixLinearNs130 p m Γ c K w γ a) :
    MatrixLinearNs130 p m Γ c K w γ' a := by
  intro j hj I
  refine (mono_le_of_witt_prime_lem val_fld_5846 w).1 ?_ (ha j hj I)
  have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
  nlinarith

omit [CharP K p] in
private theorem witt_prime_mono_le_lem (γ : ℤ) :
    MatrixLinearNs130 p m Γ c K w γ (0 : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)) := by
  intro j _ I
  simp

private theorem witt_eq_of_coeff_lem_2 (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {n : ℕ} {D : ℝ} (hD : D ≤ c * n)
    {s : WittVector p S} (hs : ArtinGaloisNs544 p K (m + 1) w D s) :
    MatrixLinearNs130 p m Γ c K w (-(n : ℤ)) (WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, coeff_C]
  split_ifs with hI
  · subst hI
    refine (SetLike.le_def.1 ((val_fld_5846 p K (m + 1) η S w).1 ?_)) (hs j (Nat.lt_succ_of_le hj))
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have matrix_linear_eq_lem_7668 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
    simp only [map_zero, zero_sub, Int.cast_neg, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast, Int.cast_sub, Int.cast_ofNat]
    have e : D * p ^ (j + 1) / p ^ (m + 1) = D * p ^ j / p ^ m := by
      rw [pow_succ, pow_succ]
      field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ matrix_linear_eq_lem_7668.le
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hpj : (0 : ℝ) ≤ (p : ℝ) ^ j := pow_nonneg hp.le j
    have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    nlinarith [mul_le_mul_of_nonneg_right hD hpj, mul_nonneg (mul_nonneg hc hpj) hj0]
  · exact Submodule.zero_mem _

private theorem submodule_prime_coeff_eq_lem (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) :
    MatrixLinearNs130 p m Γ c K w 0 (1 : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)) := by
  have h := witt_eq_of_coeff_lem_2 (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) (κ := κ) (n := 0)
    (D := 0) val_fld_5846 (by simp) (s := ((1 : ℤ) : WittVector p S)) ((val_fld_5846 p K (m + 1) η S w).2.2.2.2.1 1)
  simpa using h

private theorem sum_mem_of_witt_lem_10 (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (hSub : CoreArithmeticNs160) {ι : Type} (s : Finset ι)
    (γ : ℤ) (f : ι → WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, MatrixLinearNs130 p m Γ c K w γ (f i)) : MatrixLinearNs130 p m Γ c K w γ (∑ i ∈ s, f i) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := mono_le_of_witt_prime_lem (p := p) (m := m) (c := c) (K := K) val_fld_5846 w
  obtain ⟨matrix_linear_le_lem_250, -, -⟩ := hSub p m K S κ (wittSubspaceDef_172 p m c K w) (primeDef_48 p m Γ) hmono h1 hmul
  induction s using Finset.induction_on with
  | empty => simpa using witt_prime_mono_le_lem (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) γ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (matrix_linear_le_lem_250 _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).1

private theorem prod_mem_lem_140 (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (hSub : CoreArithmeticNs160) {ι : Type} (s : Finset ι)
    (γ : ι → ℤ) (f : ι → WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, MatrixLinearNs130 p m Γ c K w (γ i) (f i)) :
    MatrixLinearNs130 p m Γ c K w (∑ i ∈ s, γ i) (∏ i ∈ s, f i) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := mono_le_of_witt_prime_lem (p := p) (m := m) (c := c) (K := K) val_fld_5846 w
  obtain ⟨-, mvpoly_poly_tot_deg_le_lem_206, -⟩ := hSub p m K S κ (wittSubspaceDef_172 p m c K w) (primeDef_48 p m Γ) hmono h1 hmul
  induction s using Finset.induction_on with
  | empty => simpa using submodule_prime_coeff_eq_lem (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) val_fld_5846
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact mvpoly_poly_tot_deg_le_lem_206 _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem witt_subspace_prop_of_witt_lem_54 (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (hSub : CoreArithmeticNs160) {γ : ℤ}
    {a : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)} (ha : MatrixLinearNs130 p m Γ c K w γ a) (e : ℕ) :
    MatrixLinearNs130 p m Γ c K w (e * γ) (a ^ e) := by
  have h := prod_mem_lem_140 (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) val_fld_5846 hSub
    (Finset.range e) (fun _ => γ) (fun _ => a) (fun _ _ => ha)
  simpa using h

private theorem witt_subspace_eq_lem_2466 (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (a : κ) :
    MatrixLinearNs130 p m Γ c K w (Γ : ℤ) (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S a) := by
  classical
  intro j hj I
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, Nat.lt_succ_of_le hj, dite_true, X, coeff_monomial]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : ConvexMeasureNs106 fun _ : κ => m + 1,
        Finsupp.weight (primeDef_48 p m Γ) (Finsupp.single v 1) = primeDef_48 p m Γ v := fun v => by
      simp [Finsupp.weight_apply]
    erw [hw]
    simp only [primeDef_48, sub_self]
    simpa [wittSubspaceDef_172] using (val_fld_5846 p K (m + 1) η S w).2.1
  · exact Submodule.zero_mem _
private theorem supp_deg_prod_mem_lem_2 (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (hSub : CoreArithmeticNs160) (d : κ →₀ ℕ) :
    MatrixLinearNs130 p m Γ c K w (Γ * d.degree : ℤ)
      (∏ i ∈ d.support, threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S i ^ d i) := by
  have h := prod_mem_lem_140 (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) val_fld_5846 hSub d.support
    (fun i => (d i : ℤ) * Γ) _ fun i _ => witt_subspace_prop_of_witt_lem_54 val_fld_5846 hSub (witt_subspace_eq_lem_2466 val_fld_5846 i) (d i)
  convert h using 1
  rw [Finsupp.degree_apply, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
end Graded

private theorem witt_subspace_prop_of_witt_mvpoly_lem_20 (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (hSub : CoreArithmeticNs160) {p : ℕ}
    [Fact p.Prime] {m Γ c c' : ℕ} {K S ι η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
    {w : η → WittVector p S} (hΓ : 1 ≤ Γ) (hc : c' ≤ c) (x : ArtinGaloisNs1088 p ι S)
    (g : ι → MvPolynomial ι (WittVector p S)) (hx : ∀ l, ArtinGaloisNs544 p K (m + 1) w c' (x l))
    (hg : ∀ l, (g l).coeff 0 = 0 ∧ ∀ a, ArtinGaloisNs544 p K (m + 1) w (c * a.degree : ℕ) ((g l).coeff a))
    (l : ι) :
    MatrixLinearNs130 p m Γ c K w (-1) (WittVector.map C (x l) +
      eval₂Hom (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) S) (g l)) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := mono_le_of_witt_prime_lem (p := p) (m := m) (c := c) (K := K) val_fld_5846 w
  obtain ⟨matrix_linear_le_lem_250, mvpoly_poly_tot_deg_le_lem_206, -⟩ := hSub p m K S ι (wittSubspaceDef_172 p m c K w) (primeDef_48 p m Γ) hmono h1 hmul
  have hxl : MatrixLinearNs130 p m Γ c K w (-1) (WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : ι => m + 1) (x l)) := by
    simpa using witt_eq_of_coeff_lem_2 (p := p) (m := m) (Γ := Γ) (K := K) (w := w) (κ := ι) (n := 1)
      (D := c') val_fld_5846 (by simpa using (Nat.cast_le.2 hc : (c' : ℝ) ≤ c)) (hx l)
  refine (matrix_linear_le_lem_250 _ _ _ hxl ?_).1
  rw [coe_eval₂Hom, eval₂_eq]
  refine sum_mem_of_witt_lem_10 val_fld_5846 hSub _ _ _ fun a ha => ?_
  have ha0 : a ≠ 0 := fun h => (mem_support_iff.1 ha) (h ▸ (hg l).1)
  have IsPolyCoeffNatDegLePred6 : 1 ≤ a.degree :=
    Nat.one_le_iff_ne_zero.2 fun h => ha0 ((Finsupp.degree_eq_zero_iff a).1 h)
  have h_step_hyp_40776 := witt_eq_of_coeff_lem_2 (p := p) (m := m) (Γ := Γ) (K := K) (w := w) (κ := ι) (n := a.degree)
    (D := ((c * a.degree : ℕ) : ℝ)) val_fld_5846 (by push_cast; rfl) ((hg l).2 a)
  refine MatrixLinearNs130.mono val_fld_5846 ?_ (mvpoly_poly_tot_deg_le_lem_206 _ _ _ _ h_step_hyp_40776 (supp_deg_prod_mem_lem_2 val_fld_5846 hSub a))
  have h_eq_hyp_8490 : (1 : ℤ) ≤ a.degree := by exact_mod_cast IsPolyCoeffNatDegLePred6
  have h_step_hyp_63162 : (1 : ℤ) ≤ Γ := by exact_mod_cast hΓ
  nlinarith

private theorem witt_subspace_le_of_prime_lem_24 {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : Type} {k : ℝ}
    (I : CombinatoricsGraphNs4 fun _ : ι => m + 1) (h : deg_ne_lem p 1 I ≤ k) :
    (Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) ≤ k * p ^ m := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have matrix_linear_eq_lem_7668 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have e : (Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) =
      deg_ne_lem p 1 I * p ^ m := by
    simp only [deg_ne_lem, val_iff_lem_160, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
      Int.cast_mul, Int.cast_natCast, Int.cast_pow,
      nsmul_eq_mul, Pi.one_apply, one_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [pow_succ, pow_succ]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right h matrix_linear_eq_lem_7668.le

private theorem witt_subspace_le_lem_1124 {p m : ℕ} {ι : Type} (I : CombinatoricsGraphNs4 fun _ : ι => m + 1) :
    -((2 * m + 1 : ℕ) : ℤ) * Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I ≤
      Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 =>
        (p : ℤ) ^ v.1.2 * ((fun _ : ι => (-1 : ℤ)) v.1.1 - 2 * v.1.2)) I := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  have h0 : (0 : ℤ) ≤ (p : ℤ) ^ v.1.2 := pow_nonneg (Int.natCast_nonneg p) _
  have h1 : (0 : ℤ) ≤ (I v : ℤ) := Int.natCast_nonneg _
  have h2 : ((v.1.2 : ℕ) : ℤ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp hj
  push_cast
  nlinarith [mul_nonneg h0 h1, mul_le_mul_of_nonneg_left h2 (mul_nonneg h0 h1)]

private theorem coeff_mem_of_witt_prime_lem (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (hSub : CoreArithmeticNs160) {p : ℕ}
    [Fact p.Prime] {m Γ c k : ℕ} {K S ι κ η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
    {w : η → WittVector p S} (y : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 S fun _ : κ => m + 1))
    (hy : ∀ l, MatrixLinearNs130 p m Γ c K w (-1) (y l)) (Q : MatrixLinearNs166 K (m + 1) ι) (hQ : Q ∈ IsSubmoduleAbsLePred p _ K 1 k)
    (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    (ev K _ y Q).coeff I ∈ wittSubspaceDef_172 p m c K w
      (Finsupp.weight (primeDef_48 p m Γ) I + (2 * m + 1 : ℕ) * k * p ^ m) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := mono_le_of_witt_prime_lem (p := p) (m := m) (c := c) (K := K) val_fld_5846 w
  obtain ⟨-, -, h_step_hyp_18768⟩ := hSub p m K S κ (wittSubspaceDef_172 p m c K w) (primeDef_48 p m Γ) hmono h1 hmul
  have hm := h_step_hyp_18768 ι (fun _ => -1) _ hy
  rw [Q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun I' hI' => ?_
  rw [show monomial I' (Q.coeff I') = Q.coeff I' • monomial I' (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, coeff_smul]
  refine Submodule.smul_mem _ _ (hmono ?_ (hm I' I))
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem p 1 I' ≤ k := hQ hI'
  have hw := witt_subspace_le_of_prime_lem_24 I' IsPolyCoeffNatDegLePred6
  have hw' : Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I' ≤ k * p ^ m := by
    exact_mod_cast hw
  have hn := witt_subspace_le_lem_1124 (p := p) I'
  have : (0 : ℤ) ≤ ((2 * m + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
  nlinarith

private theorem witt_subspace_eq_lem_1752 {p : ℕ} {m Γ : ℕ} {κ : Type} (hΓ : 2 * m ≤ Γ)
    (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    (index p m Γ I : ℤ) = Finsupp.weight (primeDef_48 p m Γ) I := by
  simp only [index, primeDef_48, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul,
    Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

theorem witt_subspace_le_lem_520 : IsWittSubspaceEqPred112 := by
  intro val_fld_5846 hSub p _ m Γ θ c k T K S σ ν η _ _ _ _ _ _ _ _ ρ Q x g w I' hΓ hk hQ hx hg hI
  classical
  have h_eq_zero_hyp_128 : c ≤ (c + k + 2) ^ 4 :=
    le_trans (by omega) (Nat.le_self_pow (by norm_num) (c + k + 2))
  have matrix_linear_exists_lem_288 := witt_subspace_prop_of_witt_mvpoly_lem_20 (Γ := Γ) (c := (c + k + 2) ^ 4) val_fld_5846 hSub (by omega) h_eq_zero_hyp_128 x g hx
    (fun l => ⟨(hg l).1, (hg l).2.1⟩)
  have hmem := coeff_mem_of_witt_prime_lem val_fld_5846 hSub _ matrix_linear_exists_lem_288 Q hQ I'
  unfold wittSubspaceDef_172 at hmem
  refine (val_fld_5846 p K (m + 1) η S w).1 ?_ hmem
  have hw : (Finsupp.weight (primeDef_48 p m Γ) I' : ℤ) + (2 * m + 1 : ℕ) * k * p ^ m ≤
      ((θ + k + 1 + (2 * m + 1) * k : ℕ) : ℤ) * p ^ m := by
    rw [← witt_subspace_eq_lem_1752 (by omega)]
    have h : (index p m Γ I' : ℤ) ≤ ((θ + k + 1) * p ^ m : ℕ) := by exact_mod_cast hI
    push_cast at h ⊢
    nlinarith
  have hnum : θ + k + 1 + (2 * m + 1) * k ≤ (c + k + 2) ^ 2 := by nlinarith
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have h_step_hyp_28538 : (((Finsupp.weight (primeDef_48 p m Γ) I' : ℤ) + (2 * m + 1 : ℕ) * k * p ^ m : ℤ) : ℝ) ≤
      ((θ + k + 1 + (2 * m + 1) * k : ℕ) : ℝ) * p ^ m := by exact_mod_cast hw
  have h_eq_hyp_1544 : ((θ + k + 1 + (2 * m + 1) * k : ℕ) : ℝ) ≤ ((c + k + 2) ^ 2 : ℕ) := by
    exact_mod_cast hnum
  rw [div_le_iff₀ hp]
  have hC : (0 : ℝ) ≤ (((c + k + 2) ^ 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc (((c + k + 2) ^ 4 : ℕ) : ℝ) *
        (((Finsupp.weight (primeDef_48 p m Γ) I' : ℤ) + (2 * m + 1 : ℕ) * k * p ^ m : ℤ) : ℝ)
      ≤ (((c + k + 2) ^ 4 : ℕ) : ℝ) * (((c + k + 2) ^ 2 : ℕ) * p ^ m) :=
        mul_le_mul_of_nonneg_left (h_step_hyp_28538.trans (mul_le_mul_of_nonneg_right h_eq_hyp_1544 hp.le)) hC
    _ = (((c + k + 2) ^ 6 : ℕ) : ℝ) * p ^ m := by push_cast; ring

end Arithmetic2.FixedDegree
