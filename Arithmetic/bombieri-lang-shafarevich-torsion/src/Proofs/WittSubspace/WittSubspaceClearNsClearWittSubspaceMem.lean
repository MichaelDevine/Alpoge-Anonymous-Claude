module
public import Proofs.CoreArithmetic.LocCoreArithmeticEq

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Loc.WittSubspaceClearNs
open Polynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V.CombinatoricsGraphNs30

section matrix_linear_eq_zero_of_matrix_sum_lem
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]

theorem witt_subspace_mem_of_witt_lem (val_fld_5846 : IsWittPrimeMonoMemPred) {x : η → WittVector p S} {s : S} {d : ℝ} (h : s ∈ wittSubmoduleWittDef_2 p K n x d) (e : ℕ) :
    s ^ e ∈ wittSubmoduleWittDef_2 p K n x (e * d) := by
  induction e with
  | zero => simpa using (val_fld_5846 p K n η S x).2.1
  | succ e ih => simpa [pow_succ, add_mul] using (val_fld_5846 p K n η S x).2.2.1 _ _ _ _ ih h

theorem sum_prod_mem_of_witt_lem (val_fld_5846 : IsWittPrimeMonoMemPred) {x : η → WittVector p S} {V : Type} (s : Finset V) (f : V → S) (d : V → ℝ)
    (h : ∀ v ∈ s, f v ∈ wittSubmoduleWittDef_2 p K n x (d v)) : ∏ v ∈ s, f v ∈ wittSubmoduleWittDef_2 p K n x (∑ v ∈ s, d v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (val_fld_5846 p K n η S x).2.1
  | insert v s core_arithmetic_eq_lem_15176 ih =>
    rw [Finset.prod_insert core_arithmetic_eq_lem_15176, Finset.sum_insert core_arithmetic_eq_lem_15176]
    exact (val_fld_5846 p K n η S x).2.2.1 _ _ _ _ (h v (Finset.mem_insert_self v s))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

theorem witt_subspace_mem_of_witt_lem_2 (val_fld_5846 : IsWittPrimeMonoMemPred) {x : η → WittVector p S} {s : S} {d d' : ℝ} (h : s ∈ wittSubmoduleWittDef_2 p K n x d)
    (hd : d ≤ d') : s ∈ wittSubmoduleWittDef_2 p K n x d' := (val_fld_5846 p K n η S x).1 hd h

theorem witt_subspace_prop_of_witt_lem_82 (val_fld_5846 : IsWittPrimeMonoMemPred) {x : η → WittVector p S} {c c' : ℝ} {a : WittVector p S}
    (h : ArtinGaloisNs544 p K n x c a) (hc : c ≤ c') : ArtinGaloisNs544 p K n x c' a := fun j hj =>
  witt_subspace_mem_of_witt_lem_2 val_fld_5846 (h j hj) (by gcongr)

theorem witt_sum_mem_lem (val_fld_5846 : IsWittPrimeMonoMemPred) (x : η → WittVector p S) (c : ℕ) : ArtinGaloisNs544 p K n x c 0 :=
  witt_subspace_prop_of_witt_lem_82 val_fld_5846 (by simpa using (val_fld_5846 p K n η S x).2.2.2.2.1 0) (Nat.cast_nonneg c)

theorem sum_mem_of_witt_lem_4 (val_fld_5846 : IsWittPrimeMonoMemPred) (x : η → WittVector p S) (c : ℕ) {V : Type} (s : Finset V)
    (f : V → WittVector p S) (h : ∀ v ∈ s, ArtinGaloisNs544 p K n x c (f v)) : ArtinGaloisNs544 p K n x c (∑ v ∈ s, f v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_sum_mem_lem val_fld_5846 x c
  | insert v s core_arithmetic_eq_lem_15176 ih =>
    rw [Finset.sum_insert core_arithmetic_eq_lem_15176]
    exact ((val_fld_5846 p K n η S x).2.2.2.2.2.1 c _ _ (h v (Finset.mem_insert_self v s))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))).1

theorem witt_subspace_prop_of_witt_lem_78 (val_fld_5846 : IsWittPrimeMonoMemPred) (x : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (h : ArtinGaloisNs544 p K n x c a) (e : ℕ) : ArtinGaloisNs544 p K n x (e * c : ℕ) (a ^ e) := by
  induction e with
  | zero => simpa using (val_fld_5846 p K n η S x).2.2.2.2.1 1
  | succ e ih => simpa [pow_succ, add_mul] using (val_fld_5846 p K n η S x).2.2.2.2.2.2.1 _ _ _ _ ih h

theorem witt_subspace_prop_of_witt_coeff_lem_22 (val_fld_5846 : IsWittPrimeMonoMemPred) (x : η → WittVector p S) {c c₁ G : ℕ} (P : (WittVector p S)[X])
    (hP : P.natDegree ≤ G) (hc : ∀ k, ArtinGaloisNs544 p K n x c (P.coeff k)) {θ : WittVector p S}
    (hθ : ArtinGaloisNs544 p K n x c₁ θ) : ArtinGaloisNs544 p K n x (c + G * c₁ : ℕ) (P.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  refine sum_mem_of_witt_lem_4 val_fld_5846 x _ _ _ fun k hk => ?_
  have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  exact witt_subspace_prop_of_witt_lem_82 val_fld_5846 ((val_fld_5846 p K n η S x).2.2.2.2.2.2.1 _ _ _ _ (hc k) (witt_subspace_prop_of_witt_lem_78 val_fld_5846 x hθ k))
    (by push_cast; gcongr)

omit [CharP K p] in
theorem witt_teichmuller_coeff_prop_lem_6 {x : η → WittVector p S} {c : ℝ} {a : WittVector p S}
    (h : ArtinGaloisNs544 p K n x c a) : ArtinGaloisNs544 p K n x c (WittVector.teichmuller p (a.coeff 0)) := fun j hj => by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simpa using h 0 hj
  · rw [WittVector.teichmuller_coeff_pos p _ j hj0]; exact Submodule.zero_mem _

end matrix_linear_eq_zero_of_matrix_sum_lem


section submoduleProdDef_2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S]

omit [Fact p.Prime] in
theorem mvpoly_poly_supp_mem_lem_108 (F : ArtinGaloisNs1088 p ι S) (m : CombinatoricsGraphNs4 dep) (c : K) :
    ev K dep F (MvPolynomial.monomial m c) = c • ∏ v ∈ m.support, (F v.1.1).coeff v.1.2 ^ m v := by
  rw [ev, MvPolynomial.aeval_monomial, Algebra.smul_def, Finsupp.prod]

omit [Fact p.Prime] in
theorem supp_sum_mem_lem_62 (ω : ι → ℝ) (m : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p ω m = ∑ v ∈ m.support, (m v : ℝ) * (ω v.1.1 * val_iff_lem_160 p v) := by
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

end submoduleProdDef_2

section clear
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

theorem witt_subspace_prop_of_witt_teichmuller_lem_4 (val_fld_5846 : IsWittPrimeMonoMemPred) (h_step_hyp_22550 : IsWittTeichmullerPrimeLtPred) {ι η ζ S : Type} [CommRing S] [Algebra K S] (hn : 0 < n)
    (x : ι → WittVector p S) (v u : S) (hvu : v * u = 1) (core_arithmetic_eq_lem_15176 : ArtinGaloisNs544 p K n x 1 (WittVector.teichmuller p v))
    (Y : η → WittVector p S) (hY : ∀ j, ArtinGaloisNs544 p K n x 1 (Y j)) (Z : ζ → WittVector p S) (c : ℕ)
    (IsConvexMeasureExistsPred82 : ∀ i, ArtinGaloisNs544 p K n (fun o : Option ι => o.elim (WittVector.teichmuller p u) x) c (Z i))
    (R : CoreArithmeticNs16 K fun _ : η ⊕ ζ => n) (k inf_place_fld_8 : ℕ) (hk : R ∈ IsSubmoduleAbsLePred p _ K 1 k) (hκ : R ∈ IsSubmoduleAbsLePred p _ K (Sum.elim 0 1) inf_place_fld_8) :
    v ^ (c * inf_place_fld_8 * p ^ (n - 1)) * ev K _ (Sum.elim Y Z) R ∈ wittSubmoduleWittDef_2 p K n x (k + 2 * (c * inf_place_fld_8) : ℕ) := by
  classical
  rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [mvpoly_poly_supp_mem_lem_108, mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  rw [← Finset.prod_filter_mul_prod_filter_not m.support (fun w => w.1.1.isLeft)]
  have hL : ∏ w ∈ m.support with w.1.1.isLeft, (Sum.elim Y Z w.1.1).coeff w.1.2 ^ m w ∈
      wittSubmoduleWittDef_2 p K n x (∑ w ∈ m.support with w.1.1.isLeft, (m w : ℝ) * val_iff_lem_160 p w) := by
    refine sum_prod_mem_of_witt_lem val_fld_5846 _ _ _ fun w hw => ?_
    rcases w with ⟨⟨j | i, l⟩, hl⟩
    · exact witt_subspace_mem_of_witt_lem val_fld_5846 (by simpa [val_iff_lem_160] using hY j l hl) _
    · cases (Finset.mem_filter.1 hw).2
  have hR : ∏ w ∈ m.support with ¬ w.1.1.isLeft, (Sum.elim Y Z w.1.1).coeff w.1.2 ^ m w ∈
      wittSubmoduleWittDef_2 p K n (fun o : Option ι => o.elim (WittVector.teichmuller p u) x)
        (∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * (c * val_iff_lem_160 p w)) := by
    refine sum_prod_mem_of_witt_lem val_fld_5846 _ _ _ fun w hw => ?_
    rcases w with ⟨⟨j | i, l⟩, hl⟩
    · exact ((Finset.mem_filter.1 hw).2 rfl).elim
    · exact witt_subspace_mem_of_witt_lem val_fld_5846 (by simpa [val_iff_lem_160, mul_div_assoc] using IsConvexMeasureExistsPred82 i l hl) _
  have hsum := supp_iff_lem_50.1 hk m hm
  have h_eq_hyp_8350 := supp_iff_lem_50.1 hκ m hm
  rw [supp_sum_mem_lem_62, ← Finset.sum_filter_add_sum_filter_not m.support (fun w => w.1.1.isLeft)] at hsum
  rw [supp_sum_mem_lem_62, ← Finset.sum_filter_add_sum_filter_not m.support (fun w => w.1.1.isLeft)] at h_eq_hyp_8350
  have e1 : ∑ w ∈ m.support with w.1.1.isLeft, (m w : ℝ) * (Sum.elim (0 : η → ℝ) 1 w.1.1 * val_iff_lem_160 p w) = 0 :=
    Finset.sum_eq_zero fun w hw => by
      rcases w with ⟨⟨j | i, l⟩, hl⟩
      · simp
      · cases (Finset.mem_filter.1 hw).2
  have e2 : ∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * (Sum.elim (0 : η → ℝ) 1 w.1.1 * val_iff_lem_160 p w) =
      ∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * val_iff_lem_160 p w :=
    Finset.sum_congr rfl fun w hw => by
      rcases w with ⟨⟨j | i, l⟩, hl⟩
      · exact ((Finset.mem_filter.1 hw).2 rfl).elim
      · simp
  simp only [Pi.one_apply, one_mul] at hsum
  rw [e1, e2, zero_add] at h_eq_hyp_8350
  have hnn : 0 ≤ ∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * val_iff_lem_160 p w :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (witt_subspace_le_lem_354 w).le
  have hR' := h_step_hyp_22550 p K n ι S x v u 1 (c * inf_place_fld_8) hn hvu (by simpa using core_arithmetic_eq_lem_15176) _ (witt_subspace_mem_of_witt_lem_2 val_fld_5846 hR (by
    simp only [mul_left_comm _ (c : ℝ), ← Finset.mul_sum]; push_cast; gcongr))
  have hmul := (val_fld_5846 p K n ι S x).2.2.1 _ _ _ _ hL hR'
  refine witt_subspace_mem_of_witt_lem_2 val_fld_5846 (by rw [mul_left_comm]; exact hmul) ?_
  push_cast; linarith

end clear

section trace
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {Ω : Type} [Field Ω] [Algebra K Ω]
  {η' J A : Type} [Fintype J] [Fintype A] [DecidableEq J]

def mvpolyPolyAbsDef (r : η' → WittVector p Ω) (t : J → A → Ω) : η' ⊕ J → WittVector p (A → Ω) :=
  Sum.elim (fun l => WittVector.map (Pi.constRingHom A Ω) (r l)) fun j => WittVector.teichmuller p (t j)

theorem witt_subspace_lt_lem_168 (hn : 0 < n) {ι : Type} (w : ConvexMeasureNs106 fun _ : ι => n) : val_iff_lem_160 p w = (p : ℝ) ^ w.1.2 / (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [val_iff_lem_160, Nat.add_sub_cancel, pow_succ]
  field_simp

theorem sum_prop_of_witt_card_lem (val_fld_5846 : IsWittPrimeMonoMemPred) (h_step_hyp_44922 : SubmoduleMonoCardStruct) [CharP K p] (hn : 0 < n) (r : η' → WittVector p Ω)
    (t : J → A → Ω) (e : A → Ω) (j₀ : J) (ht : ∀ a, t j₀ a = 1)
    (hchar : ∀ j k, (∏ a, (X - C (e a * t j a))).coeff k ∈ wittSubmoduleWittDef_2 p K n r (1 / (p : ℝ) ^ (n - 1)))
    (matrix_linear_mem_lem_1702 : ∀ μ : J → ℕ, (∀ j, μ j < Fintype.card A) →
      ∑ a, ∏ j, (e a * t j a) ^ μ j ∈ wittSubmoduleWittDef_2 p K n r (1 / (p : ℝ) ^ (n - 1)))
    (Q : CoreArithmeticNs16 K fun _ : η' ⊕ J => n) (D : ℕ) (hQ : Q ∈ IsSubmoduleAbsLePred p _ K 1 D) :
    ∑ a, e a ^ (p ^ (n - 1) * D) * ev K _ (mvpolyPolyAbsDef r t) Q a ∈ wittSubmoduleWittDef_2 p K n r (2 * D + 1 : ℕ) := by
  classical
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hι : (1 : ℝ) ≤ (p : ℝ) ^ (n - 1) := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have h_lt_hyp_2068 : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by linarith
  set N := p ^ (n - 1) * D with hN
  let ArtinGaloisNs1484 : ℕ → Submodule K Ω := fun d => wittSubmoduleWittDef_2 p K n r (d / (p : ℝ) ^ (n - 1))
  have val_fld_3706 : Monotone ArtinGaloisNs1484 := fun a b h => (val_fld_5846 p K n η' Ω r).1 (by gcongr)
  have hB1 : (1 : Ω) ∈ ArtinGaloisNs1484 0 := by simpa [ArtinGaloisNs1484] using (val_fld_5846 p K n η' Ω r).2.1
  have h_le_hyp_15040 : ∀ a b, ArtinGaloisNs1484 a * ArtinGaloisNs1484 b ≤ ArtinGaloisNs1484 (a + b) := fun a b => Submodule.mul_le.2 fun y hy z hz => by
    simpa [ArtinGaloisNs1484, add_div] using (val_fld_5846 p K n η' Ω r).2.2.1 _ _ y z hy hz
  rw [Q.as_sum, map_sum]
  simp_rw [Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Submodule.sum_mem _ fun m hm => ?_
  have IsPolyCoeffNatDegLePred6 := supp_iff_lem_50.1 hQ m hm
  simp_rw [mvpoly_poly_supp_mem_lem_108, Pi.smul_apply, Finset.prod_apply, Pi.pow_apply, mul_smul_comm, ← Finset.smul_sum]
  refine Submodule.smul_mem _ _ ?_
  by_cases hz : ∃ w ∈ m.support, w.1.1.isRight ∧ w.1.2 ≠ 0
  · obtain ⟨⟨⟨l | j, lv⟩, hl⟩, hw, h1, h2⟩ := hz
    · cases h1
    have h0 : ∀ a, ((mvpolyPolyAbsDef r t (Sum.inr j)).coeff lv a) ^ m ⟨(Sum.inr j, lv), hl⟩ = 0 := fun a => by
      simp [mvpolyPolyAbsDef, WittVector.teichmuller_coeff_pos p _ lv (Nat.pos_of_ne_zero h2),
        zero_pow (Finsupp.mem_support_iff.1 hw)]
    rw [Finset.sum_eq_zero fun a _ => by rw [Finset.prod_eq_zero hw (h0 a), mul_zero]]
    exact Submodule.zero_mem _
  push Not at hz
  set polynomialRingsDef_94 := m.support.filter fun w => w.1.1.isLeft
  set zmodDef_400 := m.support.filter fun w => ¬ w.1.1.isLeft
  let g : (ConvexMeasureNs106 fun _ : η' ⊕ J => n) → J := fun w => w.1.1.elim (fun _ => j₀) id
  let μ₀ : J → ℕ := fun j => ∑ w ∈ zmodDef_400 with g w = j, m w
  let coreArithmeticDef_352 : ℕ := ∑ w ∈ polynomialRingsDef_94, m w * p ^ w.1.2
  let B : Ω := ∏ w ∈ polynomialRingsDef_94, (w.1.1.elim (fun l => (r l).coeff w.1.2) fun _ => 0) ^ m w
  have hμ₀ : ∑ j, μ₀ j = ∑ w ∈ zmodDef_400, m w := Finset.sum_fiberwise zmodDef_400 g _
  have h_finrank_le_hyp_42 : ((coreArithmeticDef_352 + ∑ j, μ₀ j : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ D := by
    refine le_trans (le_of_eq ?_) IsPolyCoeffNatDegLePred6
    rw [supp_sum_mem_lem_62, ← Finset.sum_filter_add_sum_filter_not m.support (fun w => w.1.1.isLeft), hμ₀]
    simp only [coreArithmeticDef_352, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, add_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [Pi.one_apply, one_mul, witt_subspace_lt_lem_168 hn]; ring
    · refine Finset.sum_congr rfl fun w hw => ?_
      rw [Pi.one_apply, one_mul, witt_subspace_lt_lem_168 hn]
      rcases w with ⟨⟨l | j, lv⟩, hl⟩
      · exact ((Finset.mem_filter.1 hw).2 rfl).elim
      · rw [hz _ (Finset.mem_filter.1 hw).1 rfl]; simp [div_eq_mul_inv]
  have h_le_hyp_13218 : coreArithmeticDef_352 + ∑ j, μ₀ j ≤ N := by
    have := (div_le_iff₀ h_lt_hyp_2068).1 h_finrank_le_hyp_42
    rw [hN]; exact_mod_cast (by linarith : ((coreArithmeticDef_352 + ∑ j, μ₀ j : ℕ) : ℝ) ≤ (p : ℝ) ^ (n - 1) * D)
  let μ : J → ℕ := fun j => μ₀ j + if j = j₀ then N - ∑ j, μ₀ j else 0
  have hμ : ∑ j, μ j = N := by
    simp only [μ, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    omega
  have hB : B ∈ ArtinGaloisNs1484 coreArithmeticDef_352 := by
    have := sum_prod_mem_of_witt_lem (K := K) (n := n) val_fld_5846 (x := r) polynomialRingsDef_94
      (fun w => (w.1.1.elim (fun l => (r l).coeff w.1.2) fun _ => 0) ^ m w) (fun w => (m w : ℝ) * val_iff_lem_160 p w) fun w hw => by
      rcases w with ⟨⟨l | j, lv⟩, hl⟩
      · have h := (val_fld_5846 p K n η' Ω r).2.2.2.1 l lv hl
        rw [one_mul] at h
        exact witt_subspace_mem_of_witt_lem val_fld_5846 h _
      · cases (Finset.mem_filter.1 hw).2
    refine witt_subspace_mem_of_witt_lem_2 val_fld_5846 this (le_of_eq ?_)
    simp only [coreArithmeticDef_352, witt_subspace_lt_lem_168 hn]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun w _ => by ring
  have key := h_step_hyp_44922 K Ω ArtinGaloisNs1484 J A (fun j a => e a * t j a) val_fld_3706 hB1 h_le_hyp_15040
    (fun j k => by simpa [ArtinGaloisNs1484] using hchar j k) (fun μ hμ => by simpa [ArtinGaloisNs1484] using matrix_linear_mem_lem_1702 μ hμ) B coreArithmeticDef_352 μ hB
  rw [hμ] at key
  have hsum : ∑ a, e a ^ N * ∏ w ∈ m.support, (mvpolyPolyAbsDef r t w.1.1).coeff w.1.2 a ^ m w =
      ∑ a, B * ∏ j, (e a * t j a) ^ μ j := Finset.sum_congr rfl fun a _ => by
    rw [← Finset.prod_filter_mul_prod_filter_not m.support (fun w => w.1.1.isLeft)]
    have hL : ∏ w ∈ polynomialRingsDef_94, ((mvpolyPolyAbsDef r t w.1.1).coeff w.1.2 a) ^ m w = B :=
      Finset.prod_congr rfl fun w hw => by
        rcases w with ⟨⟨l | j, lv⟩, hl⟩
        · simp [mvpolyPolyAbsDef, WittVector.map_coeff]
        · cases (Finset.mem_filter.1 hw).2
    have hR : ∏ w ∈ zmodDef_400, ((mvpolyPolyAbsDef r t w.1.1).coeff w.1.2 a) ^ m w = ∏ j, t j a ^ μ₀ j := by
      rw [← Finset.prod_fiberwise zmodDef_400 g]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun w hw => ?_
      obtain ⟨hw1, core_arithmetic_exists_lem_718⟩ := Finset.mem_filter.1 hw
      rcases w with ⟨⟨l | j', lv⟩, hl⟩
      · exact ((Finset.mem_filter.1 hw1).2 rfl).elim
      · obtain rfl : lv = 0 := hz _ (Finset.mem_filter.1 hw1).1 rfl
        obtain rfl : j' = j := core_arithmetic_exists_lem_718
        simp [mvpolyPolyAbsDef]
    rw [hL, hR]
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hμ]
    rw [mul_left_comm]
    congr 2
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = j₀
    · subst hj; simp [ht]
    · simp [μ, hj]
  rw [hsum]
  refine witt_subspace_mem_of_witt_lem_2 val_fld_5846 key ?_
  rw [div_le_iff₀ h_lt_hyp_2068]
  have h1 : ((coreArithmeticDef_352 : ℕ) : ℝ) ≤ N := by exact_mod_cast le_trans (Nat.le_add_right _ _) h_le_hyp_13218
  have h2 : (N : ℝ) = (p : ℝ) ^ (n - 1) * D := by rw [hN]; push_cast; ring
  push_cast
  nlinarith

end trace

section val_fld_1070
variable {p : ℕ} [Fact p.Prime] {Ω A : Type} [CommRing Ω]

def wittCoeffWittDef (w : A → WittVector p Ω) : WittVector p (A → Ω) := WittVector.mk p fun j a => (w a).coeff j

def proj (a : A) : WittVector p (A → Ω) →+* WittVector p Ω := WittVector.map (Pi.evalRingHom (fun _ : A => Ω) a)

theorem witt_coeff_eq_lem_14 (w : A → WittVector p Ω) (a : A) : proj a (wittCoeffWittDef w) = w a := by
  ext j; simp [proj, wittCoeffWittDef, WittVector.map_coeff]

theorem witt_teichmuller_coeff_eq_lem_28 (a : A) : (proj (p := p) a).comp (WittVector.map (Pi.constRingHom A Ω)) = RingHom.id _ :=
  RingHom.ext fun w => by ext j; simp [proj, WittVector.map_coeff]

theorem witt_teichmuller_coeff_eq_lem_2 (a : A) (f : A → Ω) : proj a (WittVector.teichmuller p f) = WittVector.teichmuller p (f a) :=
  WittVector.map_teichmuller _ _ _

theorem witt_coeff_eq_lem_2 (w : WittVector p (A → Ω)) (j : ℕ) (a : A) : w.coeff j a = (proj a w).coeff j := by
  simp [proj, WittVector.map_coeff]

theorem witt_eq_lem_226 {w w' : WittVector p (A → Ω)} (h : ∀ a, proj a w = proj a w') : w = w' :=
  WittVector.ext fun j => funext fun a => by rw [witt_coeff_eq_lem_2, witt_coeff_eq_lem_2, h]

theorem witt_eq_lem_74 (a : A) (P : (WittVector p Ω)[X]) (w : WittVector p (A → Ω)) :
    proj a ((P.map (WittVector.map (Pi.constRingHom A Ω))).eval w) = P.eval (proj a w) := by
  rw [← eval_map_apply, Polynomial.map_map, witt_teichmuller_coeff_eq_lem_28, Polynomial.map_id]

theorem witt_subspace_eq_lem_2214 {K : Type} [Field K] [Algebra K Ω] {ι : Type} {dep : ι → ℕ} (F : ArtinGaloisNs1088 p ι (A → Ω)) (Q : CoreArithmeticNs16 K dep)
    (a : A) : ev K dep F Q a = ev K dep (fun l => proj a (F l)) Q := by
  have : (Pi.evalAlgHom K (fun _ : A => Ω) a).comp (ev K dep F) = ev K dep (fun l => proj a (F l)) :=
    MvPolynomial.algHom_ext fun v => by simp [ev, witt_coeff_eq_lem_2]
  exact DFunLike.congr_fun this Q

end val_fld_1070

theorem coeff_eq_of_witt_prime_lem_8 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (w : WittVector p R) (m : ℕ) :
    (w ^ m).coeff 0 = w.coeff 0 ^ m := map_pow WittVector.constantCoeff w m

theorem coeff_mem_of_witt_prime_lem_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
    (hn : 0 < n) {x : η → WittVector p S} {w : WittVector p S} (h : ArtinGaloisNs544 p K n x 1 w) :
    w.coeff 0 ∈ wittSubmoduleWittDef_2 p K n x (1 / (p : ℝ) ^ (n - 1)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have := h 0 hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : (1 : ℝ) * p ^ (0 + 1) / p ^ (m + 1) = 1 / p ^ (m + 1 - 1) := by
    rw [Nat.add_sub_cancel, pow_succ]; field_simp; ring
  rw [e] at this; exact this

theorem witt_subspace_lt_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (n : ℕ) : ((p ^ (n - 1) : ℕ) : ℝ) * (1 / (p : ℝ) ^ (n - 1)) = 1 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  push_cast; field_simp

theorem card_nat_deg_sum_le_lem {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (θ a : ι → R) :
    (∑ σ, C (a σ) * ∏ σ' ∈ Finset.univ.erase σ, (X - C (θ σ'))).natDegree ≤ Fintype.card ι :=
  natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_C_mul_le _ _).trans <| (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun _ _ => natDegree_X_sub_C_le _).trans <| by
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      exact (Finset.card_erase_le).trans (Finset.card_univ (α := ι)).le

theorem card_nat_deg_prod_le_lem {R ι : Type} [CommRing R] [Fintype ι] (θ : ι → R) :
    (∏ σ, (X - C (θ σ))).natDegree ≤ Fintype.card ι :=
  (natDegree_prod_le _ _).trans <| (Finset.sum_le_sum fun _ _ => natDegree_X_sub_C_le _).trans <| by simp

end Arithmetic2.WittSubspaceWeightNs10.Loc.WittSubspaceClearNs

namespace Arithmetic2.WittSubspaceWeightNs10.Loc
open Polynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V.CombinatoricsGraphNs30 Arithmetic2.WittSubspaceWeightNs10.Loc.WittSubspaceClearNs

theorem witt_subspace_eq_lem_3304 : WittSubspaceClearNs := by
  intro val_fld_5846 h_eq_hyp_7892 h_step_hyp_22550 h_step_hyp_12178 h_step_hyp_44922 δ n
  obtain ⟨c₁, hc₁⟩ := h_eq_hyp_7892 δ 2 n
  obtain ⟨c₂, hc₂⟩ := h_eq_hyp_7892 1 (3 + δ * c₁) n
  refine ⟨c₂ + 1, ?_⟩
  intro p _ K Ω _ _ _ _ inf_place_fld_8 k η ζ A η' E _ _ _ _ _ _ T r c₀ R hn hE h_step_hyp_2238 hvp h_step_hyp_44314 h_mem_hyp_4110 h_step_hyp_36194 hc₀
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set q := p ^ (n - 1) with hq
  set h_coeff_eq_hyp_8 := T.vp.coeff 0 with h_coeff_ne_zero_hyp_28
  set k₂ := linear_recurrence_eq_lem_500 (c₂ + 1) inf_place_fld_8 k with hk₂
  let st : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → WittVector p Ω := fun j a =>
    j.elim ![1, T.vp, T.artin_galois_le_lem_2710 a] (Sum.elim (T.y · a) fun v => ![T.mvpolyPolyDef_720 v.2 (T.s v.2 a), T.ia v.2 a, T.ib v.2 a] v.1)
  let t : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → Ω := fun j a => (st j a).coeff 0
  let x := mvpolyPolyAbsDef r t
  let u : A → Ω := fun _ => h_coeff_eq_hyp_8⁻¹
  let x' : Option (η' ⊕ (Fin 3 ⊕ η ⊕ Fin 3 × ζ)) → WittVector p (A → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u) x
  have hx : ∀ l, ArtinGaloisNs544 p K n x 1 (x l) := (val_fld_5846 p K n _ _ x).2.2.2.1
  have hx' : ∀ o, ArtinGaloisNs544 p K n x' 1 (x' o) := (val_fld_5846 p K n _ _ x').2.2.2.1
  have hmul' : ∀ (c c' : ℕ) a b, ArtinGaloisNs544 p K n x' c a → ArtinGaloisNs544 p K n x' c' b →
      ArtinGaloisNs544 p K n x' (c + c' : ℕ) (a * b) := (val_fld_5846 p K n _ _ x').2.2.2.2.2.2.1
  have hconst : ∀ l, ArtinGaloisNs544 p K n x' (1 : ℕ) (WittVector.map (Pi.constRingHom A Ω) (r l)) := fun l => by
    rw [Nat.cast_one]; exact hx' (some (.inl l))
  have h_step_hyp_15174 : ∀ j, ArtinGaloisNs544 p K n x' (1 : ℕ) (WittVector.teichmuller p (t j)) := fun j => by
    rw [Nat.cast_one]; exact hx' (some (.inr j))
  have hu : ArtinGaloisNs544 p K n x' (1 : ℕ) (WittVector.teichmuller p u) := by rw [Nat.cast_one]; exact hx' none
  have hinv : ∀ j, ArtinGaloisNs544 p K n x' (2 : ℕ) (WittVector.teichmuller p fun a => t j a * h_coeff_eq_hyp_8⁻¹) := fun j => by
    have := hmul' 1 1 _ _ (h_step_hyp_15174 j) hu
    rw [← map_mul] at this
    exact this
  let Θ : ζ → WittVector p (A → Ω) := fun i => wittCoeffWittDef fun a => T.mvpolyPolyDef_720 i (T.s i a)
  have h_step_hyp_36806 : ∀ i a, proj a (Θ i) = T.mvpolyPolyDef_720 i (T.s i a) := fun i a => witt_coeff_eq_lem_14 _ a
  have diff_deriv_eq_lem_12 : ∀ i τ, (derivative (∏ σ, (X - C (T.mvpolyPolyDef_720 i σ)))).eval (T.mvpolyPolyDef_720 i τ) = T.g' i τ := fun i τ => by
    have := h_step_hyp_12178 _ _ (T.mvpolyPolyDef_720 i) 1 τ
    simp only [Pi.one_apply, map_one, one_mul] at this
    rw [derivative_prod_finset, AbelianHeightsNs136.g', ← this]
    simp
  have hΘ : ∀ i, ArtinGaloisNs544 p K n x' c₁ (Θ i) := fun i => by
    refine hc₁ p K _ (A → Ω) x' ((∏ σ, (X - C (T.mvpolyPolyDef_720 i σ))).map (WittVector.map (Pi.constRingHom A Ω))) (Θ i)
      (fun a => t (.inr (.inr (1, i))) a * h_coeff_eq_hyp_8⁻¹) ?_ ?_ ?_ ?_ ?_ ?_
    · exact natDegree_map_le.trans ((card_nat_deg_prod_le_lem _).trans (hE i))
    · intro m
      obtain ⟨l, hl⟩ := h_step_hyp_44314 (Or.inr (Or.inl ⟨i, m, Or.inl rfl⟩))
      rw [coeff_map, ← hl]
      exact witt_subspace_prop_of_witt_lem_82 val_fld_5846 (hconst l) (by norm_num)
    · refine witt_eq_lem_226 fun a => ?_
      rw [witt_eq_lem_74, map_zero, h_step_hyp_36806, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (T.s i a)) (by simp)
    · funext a
      have h := congrArg (fun w => w.coeff 0) (h_step_hyp_2238.1 i a).1
      simp only [WittVector.mul_coeff_zero] at h
      rw [Pi.mul_apply, Pi.one_apply, witt_coeff_eq_lem_2, derivative_map, witt_eq_lem_74, h_step_hyp_36806, diff_deriv_eq_lem_12]
      show (T.ia i a).coeff 0 * h_coeff_eq_hyp_8⁻¹ * (T.g' i (T.s i a)).coeff 0 = 1
      rw [mul_right_comm, h, mul_inv_cancel₀ hvp]
    · exact witt_subspace_prop_of_witt_lem_82 val_fld_5846 (h_step_hyp_15174 (.inr (.inr (0, i)))) (by norm_num)
    · exact hinv _
  let h_step_hyp_34734 : ∀ i, (E i → WittVector p Ω) → (WittVector p (A → Ω))[X] :=
    fun i b => (T.norm_le_lem_1096 i b).map (WittVector.map (Pi.constRingHom A Ω))
  let L' : ζ → WittVector p (A → Ω) := fun i => (h_step_hyp_34734 i (T.ep' i)).eval (Θ i)
  let L : ζ → WittVector p (A → Ω) := fun i => (h_step_hyp_34734 i (T.ep' i * T.z i)).eval (Θ i)
  let Z : ζ → WittVector p (A → Ω) := fun i => wittCoeffWittDef fun a => T.z i (T.s i a)
  have h_step_hyp_57490 : ∀ i a, proj a (Z i) = T.z i (T.s i a) := fun i a => witt_coeff_eq_lem_14 _ a
  have h_step_hyp_58898 : ∀ i a, proj a (L' i) = T.ep' i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [witt_eq_lem_74, h_step_hyp_36806]; exact h_step_hyp_12178 _ _ (T.mvpolyPolyDef_720 i) (T.ep' i) (T.s i a)
  have hpL : ∀ i a, proj a (L i) = T.ep' i (T.s i a) * T.z i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [witt_eq_lem_74, h_step_hyp_36806]; exact h_step_hyp_12178 _ _ (T.mvpolyPolyDef_720 i) (T.ep' i * T.z i) (T.s i a)
  have hL' : ∀ i, ArtinGaloisNs544 p K n x' (1 + δ * c₁ : ℕ) (L' i) := fun i =>
    witt_subspace_prop_of_witt_coeff_lem_22 val_fld_5846 x' _ (natDegree_map_le.trans ((card_nat_deg_sum_le_lem _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := h_step_hyp_44314 (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inl rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have hL : ∀ i, ArtinGaloisNs544 p K n x' (1 + δ * c₁ : ℕ) (L i) := fun i =>
    witt_subspace_prop_of_witt_coeff_lem_22 val_fld_5846 x' _ (natDegree_map_le.trans ((card_nat_deg_sum_le_lem _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := h_step_hyp_44314 (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inr rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have IsConvexMeasureExistsPred82 : ∀ i, ArtinGaloisNs544 p K n x' c₂ (Z i) := fun i => by
    have hb : ∀ a, (T.ib i a).coeff 0 * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = h_coeff_eq_hyp_8 := by
      intro a
      have h := congrArg (fun w => w.coeff 0) (h_step_hyp_2238.1 i a).2
      simpa only [WittVector.mul_coeff_zero] using h
    refine hc₂ p K _ (A → Ω) x' (C (L' i) * X + C (-L i)) (Z i)
      (fun a => t (.inr (.inr (2, i))) a * h_coeff_eq_hyp_8⁻¹) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      split_ifs with h1 h0
      · omega
      · rw [add_zero]; exact witt_subspace_prop_of_witt_lem_82 val_fld_5846 (hL' i) (by push_cast; linarith)
      · rw [zero_add]
        exact witt_subspace_prop_of_witt_lem_82 val_fld_5846 (((val_fld_5846 p K n _ _ x').2.2.2.2.2.1 _ _ _ (hL i) (hL i)).2) (by push_cast; linarith)
      · rw [add_zero]; exact witt_subspace_prop_of_witt_lem_82 val_fld_5846 (witt_sum_mem_lem val_fld_5846 x' 0) (by push_cast; positivity)
    · refine witt_eq_lem_226 fun a => ?_
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_neg, map_add, map_mul, map_neg, map_zero, h_step_hyp_58898, hpL, h_step_hyp_57490]
      ring
    · funext a
      simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [Pi.mul_apply, Pi.one_apply, witt_coeff_eq_lem_2, h_step_hyp_58898, WittVector.mul_coeff_zero]
      show (T.ib i a).coeff 0 * h_coeff_eq_hyp_8⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = 1
      rw [mul_right_comm, hb, mul_inv_cancel₀ hvp]
    · have he : (Z i).coeff 0 = (fun a => t (.inr (.inr (2, i))) a * h_coeff_eq_hyp_8⁻¹) * (L i).coeff 0 := by
        funext a
        rw [Pi.mul_apply, witt_coeff_eq_lem_2 (L i), hpL, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero]
        show (T.z i (T.s i a)).coeff 0 = (T.ib i a).coeff 0 * h_coeff_eq_hyp_8⁻¹ *
          ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)
        rw [show (T.ib i a).coeff 0 * h_coeff_eq_hyp_8⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 *
          (T.g' i (T.s i a)).coeff 0) = (T.z i (T.s i a)).coeff 0 * ((T.ib i a).coeff 0 *
          ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)) * h_coeff_eq_hyp_8⁻¹ by ring, hb, mul_assoc,
          mul_inv_cancel₀ hvp, mul_one]
      rw [he, map_mul]
      exact witt_subspace_prop_of_witt_lem_82 val_fld_5846 (hmul' _ _ _ _ (hinv _) (witt_teichmuller_coeff_prop_lem_6 (hL i))) (by push_cast; linarith)
    · exact witt_subspace_prop_of_witt_lem_82 val_fld_5846 (hinv _) (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (δ * c₁)])
  let Y : η → WittVector p (A → Ω) := fun j => x (.inr (.inr (.inl j)))
  have core_arithmetic_eq_lem_15176 : ArtinGaloisNs544 p K n x 1 (WittVector.teichmuller p fun _ : A => h_coeff_eq_hyp_8) := hx (.inr (.inl 1))
  have h_step_hyp_50840 := witt_subspace_prop_of_witt_teichmuller_lem_4 val_fld_5846 h_step_hyp_22550 hn x (fun _ => h_coeff_eq_hyp_8) u (funext fun _ => mul_inv_cancel₀ hvp) core_arithmetic_eq_lem_15176 Y (fun j => hx _)
    Z c₂ IsConvexMeasureExistsPred82 R k inf_place_fld_8 h_mem_hyp_4110 h_step_hyp_36194
  have h_eq_hyp_3954 := witt_subspace_mem_of_witt_lem val_fld_5846 (coeff_mem_of_witt_prime_lem_2 hn (hx (.inr (.inl 2)))) q
  have h_eq_hyp_9068 := witt_subspace_mem_of_witt_lem val_fld_5846 (coeff_mem_of_witt_prime_lem_2 hn core_arithmetic_eq_lem_15176) (inf_place_fld_8 * q)
  rw [witt_subspace_lt_of_prime_lem_4] at h_eq_hyp_3954
  rw [Nat.cast_mul, mul_assoc, witt_subspace_lt_of_prime_lem_4, mul_one] at h_eq_hyp_9068
  have hW := (val_fld_5846 p K n _ _ x).2.2.1 _ _ _ _ ((val_fld_5846 p K n _ _ x).2.2.1 _ _ _ _ h_eq_hyp_3954 h_eq_hyp_9068) h_step_hyp_50840
  obtain ⟨ArtinGaloisNs2586, hQW, h_step_hyp_38784⟩ := Submodule.mem_map.1 (witt_subspace_mem_of_witt_lem_2 val_fld_5846 hW (show _ ≤ ((k₂ : ℕ) : ℝ) by
    simp only [hk₂, linear_recurrence_eq_lem_500]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) inf_place_fld_8,
      Nat.cast_nonneg (α := ℝ) c₂, Nat.cast_nonneg (α := ℝ) (c₂ * inf_place_fld_8)]))
  have h_analytic_hyp_30 : ∀ a, ev K _ x ArtinGaloisNs2586 a = (T.artin_galois_le_lem_2710 a).coeff 0 ^ q * h_coeff_eq_hyp_8 ^ (inf_place_fld_8 * q) * (h_coeff_eq_hyp_8 ^ (c₂ * inf_place_fld_8 * q) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) := by
    intro a
    have h := congrFun h_step_hyp_38784 a
    rw [AlgHom.toLinearMap_apply] at h
    rw [h, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, witt_subspace_eq_lem_2214]
    congr 3
    refine congrArg _ (funext fun l => ?_)
    rcases l with j | i
    · simp [Y, x, mvpolyPolyAbsDef, witt_teichmuller_coeff_eq_lem_2, t, st]
    · exact h_step_hyp_57490 i a
  have htrace := sum_prop_of_witt_card_lem val_fld_5846 h_step_hyp_44922 hn r t (fun a => (T.tensor_liouville_eq_lem a).coeff 0) (.inl 0)
    (fun a => WittVector.one_coeff_zero p Ω) (fun j m => by
      obtain ⟨l, hl⟩ := h_step_hyp_44314 (Or.inr (Or.inr (Or.inl ⟨j, m, rfl⟩)))
      have mvpoly_poly_coeff_eq_lem_106 : (∏ a, (X - C (T.polynomialRingsDef_766 j a))).map WittVector.constantCoeff =
          ∏ a, (X - C ((T.tensor_liouville_eq_lem a).coeff 0 * t j a)) := by
        rw [Polynomial.map_prod]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [Polynomial.map_sub, map_X, map_C]
        exact congrArg (fun c => X - C c) (WittVector.mul_coeff_zero _ _)
      rw [← mvpoly_poly_coeff_eq_lem_106, coeff_map, ← hl]
      exact coeff_mem_of_witt_prime_lem_2 hn ((val_fld_5846 p K n _ _ r).2.2.2.1 l)) (fun μ hμ => by
      obtain ⟨l, hl⟩ := h_step_hyp_44314 (Or.inr (Or.inr (Or.inr ⟨μ, hμ, rfl⟩)))
      have h : ∑ a, ∏ j, ((T.tensor_liouville_eq_lem a).coeff 0 * t j a) ^ μ j =
          WittVector.constantCoeff (∑ a, ∏ j, T.polynomialRingsDef_766 j a ^ μ j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_pow]
        exact congrArg (· ^ μ j) (WittVector.mul_coeff_zero _ _).symm
      rw [h, ← hl]
      exact coeff_mem_of_witt_prime_lem_2 hn ((val_fld_5846 p K n _ _ r).2.2.2.1 l)) ArtinGaloisNs2586 k₂ hQW
  obtain ⟨l₀, hl₀⟩ := h_step_hyp_44314 (Or.inl rfl)
  have h_eq_hyp_8556 := witt_subspace_mem_of_witt_lem val_fld_5846 (coeff_mem_of_witt_prime_lem_2 hn ((val_fld_5846 p K n _ _ r).2.2.2.1 l₀)) q
  rw [witt_subspace_lt_of_prime_lem_4, hl₀] at h_eq_hyp_8556
  refine ⟨T.matrixDef_726.coeff 0 ^ q * ∑ a, (T.tensor_liouville_eq_lem a).coeff 0 ^ (q * k₂) * ev K _ x ArtinGaloisNs2586 a,
    witt_subspace_mem_of_witt_lem_2 val_fld_5846 ((val_fld_5846 p K n _ _ r).2.2.1 _ _ _ _ h_eq_hyp_8556 htrace) (by push_cast; linarith), ?_⟩
  have hbe : ∀ a, (T.be a).coeff 0 = (T.artin_galois_le_lem_2710 a).coeff 0 * T.β.coeff 0 * h_coeff_eq_hyp_8 ^ ((c₂ + 1) * inf_place_fld_8 + 1) := fun a => by
    rw [← (h_step_hyp_2238.2.1 a), WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, coeff_eq_of_witt_prime_lem_8]
  have h_step_hyp_842 : h_coeff_eq_hyp_8 = T.matrixDef_726.coeff 0 * ∑ a, (T.tensor_liouville_eq_lem a).coeff 0 ^ k₂ := by
    have h := congrArg WittVector.constantCoeff h_step_hyp_2238.2.2
    simp only [map_mul, map_sum, map_pow] at h
    exact h.symm
  have key : ∀ a, c₀ = T.β.coeff 0 ^ q * h_coeff_eq_hyp_8 ^ q * ev K _ x ArtinGaloisNs2586 a := fun a => by
    rw [h_analytic_hyp_30 a, hc₀ a, hbe a]
    ring
  have h_coeff_sum_eq_hyp_2 : (∑ a, (T.tensor_liouville_eq_lem a).coeff 0 ^ k₂) ^ q = ∑ a, (T.tensor_liouville_eq_lem a).coeff 0 ^ (q * k₂) := by
    rw [hq, sum_pow_char_pow]
    exact Finset.sum_congr rfl fun a _ => by rw [← pow_mul, mul_comm]
  apply mul_right_cancel₀ (pow_ne_zero q hvp)
  rw [show c₀ * h_coeff_eq_hyp_8 ^ q = c₀ * (T.matrixDef_726.coeff 0 ^ q * ∑ a, (T.tensor_liouville_eq_lem a).coeff 0 ^ (q * k₂)) by
    rw [h_step_hyp_842, mul_pow, h_coeff_sum_eq_hyp_2]]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [key a]
  ring

end Arithmetic2.WittSubspaceWeightNs10.Loc
