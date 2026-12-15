module
public import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354Part2
public import Foundations.WittJets.WittJetPolynomialsWittSubspace328Part2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem convex_measure_lt_lem_2 : (0 : ℝ) < p := by
  exact_mod_cast (Fact.out : p.Prime).pos
omit [Fact p.Prime] in
private theorem polynomial_rings_eq_lem_1690 (ω : ι → ℝ) (v : ConvexMeasureNs106 dep) (k : ℕ) :
    deg_ne_lem p ω (Finsupp.single v k) = k * (ω v.1.1 * val_iff_lem_160 p v) := by
  simp [deg_ne_lem, Finsupp.weight_single]
omit [Fact p.Prime] in
private theorem prime_supp_sum_eq_zero_lem (ω : ι → ℝ) : deg_ne_lem p ω (0 : CombinatoricsGraphNs4 dep) = 0 := by
  simp [deg_ne_lem]
omit [Fact p.Prime] in
private theorem supp_sum_mem_lem_62 (ω : ι → ℝ) (a : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * val_iff_lem_160 p v) := by
  simp [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum]
omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_1478 (ω₁ ω₂ : ι → ℝ) (a : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p (fun l => ω₁ l + ω₂ l) a = deg_ne_lem p ω₁ a + deg_ne_lem p ω₂ a := by
  simp [supp_sum_mem_lem_62, add_mul, mul_add, Finset.sum_add_distrib]
omit [Fact p.Prime] in
private theorem witt_subspace_eq_zero_lem_90 [DecidableEq ι] (l : ι) : absDef_436 p (0 : CombinatoricsGraphNs4 dep) l = 0 := by
  simp [absDef_436]
omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_1726 [DecidableEq ι] (a b : CombinatoricsGraphNs4 dep) (l : ι) : absDef_436 p (a + b) l = absDef_436 p a l + absDef_436 p
    b l := by
  simp [absDef_436]
omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_458 [DecidableEq ι] (v : ConvexMeasureNs106 dep) (k : ℕ) (l : ι) :
    absDef_436 p (Finsupp.single v k) l = if v.1.1 = l then k * p ^ v.1.2 else 0 := by
  simp [absDef_436, Finsupp.weight_single, smul_ite]
theorem witt_subspace_le_lem_354 (v : ConvexMeasureNs106 dep) : 0 < val_iff_lem_160 p v := by
  exact div_pos (pow_pos convex_measure_lt_lem_2 _) (pow_pos convex_measure_lt_lem_2 _)
theorem prime_le_lem_34 (v : ConvexMeasureNs106 dep) : val_iff_lem_160 p v ≤ 1 := by
  exact div_le_one_of_le₀ (pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) v.2)
    (pow_pos convex_measure_lt_lem_2 _).le
theorem witt_subspace_le_lem_1044 (ω : ι → ℝ) (a b : CombinatoricsGraphNs4 dep) : deg_ne_lem p ω (a + b) = deg_ne_lem p ω a + deg_ne_lem p ω b := by
  simp [deg_ne_lem]
theorem witt_subspace_le_lem_98 {ω : ι → ℝ} (h : ∀ l, 0 ≤ ω l) (a : CombinatoricsGraphNs4 dep) : 0 ≤ deg_ne_lem p ω a := by
  rw [supp_sum_mem_lem_62]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (h _) (witt_subspace_le_lem_354 v).le)
theorem sum_le_lem_1482 {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) (a : CombinatoricsGraphNs4 dep) : deg_ne_lem p ω a ≤ deg_ne_lem p ω' a := by
  simp only [supp_sum_mem_lem_62]
  exact Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _) (witt_subspace_le_lem_354 v).le) (Nat.cast_nonneg _)
private theorem sum_eq_lem_2292 {R : Type} [CommSemiring R] [Fintype ι] [DecidableEq ι] (c : ι → R)
    (a : CombinatoricsGraphNs4 dep) :
    Finsupp.weight (fun v : ConvexMeasureNs106 dep => c v.1.1 * (p : R) ^ v.1.2) a = ∑ l, c l * (absDef_436 p a l : R) :=
      by
  induction a using Finsupp.induction_linear with
  | zero => simp [witt_subspace_eq_zero_lem_90]
  | add a b ha hb => simp [witt_subspace_eq_lem_1726, ha, hb, mul_add, Finset.sum_add_distrib]
  | single v k => simp [witt_subspace_eq_lem_458, Finsupp.weight_single] <;> ring
theorem sum_eq_lem_1924 [Fintype ι] [DecidableEq ι] (ω : ι → ℝ) (a : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p ω a = ∑ l, ω l * ((absDef_436 p a l : ℝ) * p / (p : ℝ) ^ dep l) := by
  rw [deg_ne_lem, show (fun v : ConvexMeasureNs106 dep => ω v.1.1 * val_iff_lem_160 p v) =
      fun v => ω v.1.1 * p / p ^ dep v.1.1 * (p : ℝ) ^ v.1.2 from funext fun v => by
        rw [val_iff_lem_160, pow_succ]; ring, sum_eq_lem_2292 (fun l => ω l * p / p ^ dep l)]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem abs_le_lem_1396 [Finite ι] (γ : ℝ) : {a : CombinatoricsGraphNs4 dep | deg_ne_lem p 1 a ≤ γ}.Finite := by
  classical
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun v => ⌈γ / val_iff_lem_160 p v⌉₊)).subset
    fun a ha => Finsupp.le_def.2 fun v => ?_
  have h : (a v : ℝ) * val_iff_lem_160 p v ≤ deg_ne_lem p 1 a := by
    simp only [deg_ne_lem, Finsupp.weight_eq_sum, Pi.one_apply, one_mul, nsmul_eq_mul]
    exact Finset.single_le_sum (fun u _ => mul_nonneg (Nat.cast_nonneg _) (witt_subspace_le_lem_354 u).le)
      (Finset.mem_univ v)
  exact_mod_cast ((le_div_iff₀ (witt_subspace_le_lem_354 v)).2 (h.trans ha)).trans (Nat.le_ceil _)
section ring
variable {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} {Q R : CoreArithmeticNs16 K dep}

theorem supp_iff_lem_50 : Q ∈ IsSubmoduleAbsLePred p dep K ω γ ↔ ∀ a ∈ Q.support, deg_ne_lem p ω a ≤ γ := Iff.rfl
theorem supp_iff_lem_40 : Q ∈ IsSubmoduleAbsLtPred2 p dep K ω γ ↔ ∀ a ∈ Q.support, deg_ne_lem p ω a < γ := Iff.rfl
theorem supp_iff_lem_72 : Q ∈ IsSubmoduleAbsLePred4 p dep K ω γ ↔ ∀ a ∈ Q.support, γ ≤ deg_ne_lem p ω a := Iff.rfl
theorem supp_iff_lem_16 : Q ∈ IsSubmoduleAbsLtPred6 p dep K ω γ ↔ ∀ a ∈ Q.support, γ < deg_ne_lem p ω a := Iff.rfl
theorem supp_iff_lem_32 : Q ∈ submoduleAbsDef_16 p dep K ω γ ↔ ∀ a ∈ Q.support, deg_ne_lem p ω a = γ := Iff.rfl
theorem supp_exists_lem_20 {a : CombinatoricsGraphNs4 dep} (ha : a ∈ (Q * R).support) :
    ∃ b ∈ Q.support, ∃ c ∈ R.support, a = b + c := by
  classical
  obtain ⟨b, hb, c, hc, e⟩ := Finset.mem_add.1 (support_mul Q R ha)
  exact ⟨b, hb, c, hc, e.symm⟩
theorem witt_subspace_mem_lem_190 (h : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) (h' : R ∈ IsSubmoduleAbsLePred p dep K ω γ') : Q * R ∈ IsSubmoduleAbsLePred p dep K ω (γ +
    γ') := by
  refine supp_iff_lem_50.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := supp_exists_lem_20 ha
  rw [witt_subspace_le_lem_1044]; linarith [supp_iff_lem_50.1 h b hb, supp_iff_lem_50.1 h' c hc]
theorem witt_subspace_mem_lem_596 (h : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) (h' : R ∈ IsSubmoduleAbsLtPred2 p dep K ω γ') : Q * R ∈ IsSubmoduleAbsLtPred2 p dep K ω
    (γ + γ') := by
  refine supp_iff_lem_40.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := supp_exists_lem_20 ha
  rw [witt_subspace_le_lem_1044]; linarith [supp_iff_lem_50.1 h b hb, supp_iff_lem_40.1 h' c hc]
theorem witt_subspace_mem_lem_158 (h : Q ∈ IsSubmoduleAbsLePred4 p dep K ω γ) (h' : R ∈ IsSubmoduleAbsLePred4 p dep K ω γ') : Q * R ∈ IsSubmoduleAbsLePred4 p dep K ω (γ +
    γ') := by
  refine supp_iff_lem_72.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := supp_exists_lem_20 ha
  rw [witt_subspace_le_lem_1044]; linarith [supp_iff_lem_72.1 h b hb, supp_iff_lem_72.1 h' c hc]
theorem witt_subspace_mem_lem_364 (h : Q ∈ IsSubmoduleAbsLtPred6 p dep K ω γ) (h' : R ∈ IsSubmoduleAbsLePred4 p dep K ω γ') : Q * R ∈ IsSubmoduleAbsLtPred6 p dep K ω
    (γ + γ') := by
  refine supp_iff_lem_16.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := supp_exists_lem_20 ha
  rw [witt_subspace_le_lem_1044]; linarith [supp_iff_lem_16.1 h b hb, supp_iff_lem_72.1 h' c hc]
theorem witt_subspace_mem_lem_150 (h : Q ∈ submoduleAbsDef_16 p dep K ω γ) (h' : R ∈ submoduleAbsDef_16 p dep K ω γ') : Q * R ∈ submoduleAbsDef_16 p dep K ω (γ +
    γ') := by
  refine supp_iff_lem_32.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := supp_exists_lem_20 ha
  rw [witt_subspace_le_lem_1044]; linarith [supp_iff_lem_32.1 h b hb, supp_iff_lem_32.1 h' c hc]
omit [Fact p.Prime] in
private theorem witt_subspace_eq_zero_of_supp_lem_4 {a : CombinatoricsGraphNs4 dep} (ha : a ∈ (1 : CoreArithmeticNs16 K dep).support) : deg_ne_lem p ω a
    = 0 := by
  classical
  rw [mem_support_iff, coeff_one] at ha
  split_ifs at ha with h
  exacts [h ▸ prime_supp_sum_eq_zero_lem ω, absurd rfl ha]
theorem abs_mem_lem_232 (h : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) (k : ℕ) : Q ^ k ∈ IsSubmoduleAbsLePred p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact supp_iff_lem_50.2 fun a ha => (witt_subspace_eq_zero_of_supp_lem_4 ha).le
  | succ k ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact witt_subspace_mem_lem_190 ih h
theorem abs_mem_lem_22 (h : Q ∈ IsSubmoduleAbsLePred4 p dep K ω γ) (k : ℕ) : Q ^ k ∈ IsSubmoduleAbsLePred4 p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact supp_iff_lem_72.2 fun a ha => (witt_subspace_eq_zero_of_supp_lem_4 ha).ge
  | succ k ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact witt_subspace_mem_lem_158 ih h
theorem supp_abs_exists_lem_4 (h : Q ∈ submoduleAbsDef_16 p dep K ω γ) (k : ℕ) : Q ^ k ∈ submoduleAbsDef_16 p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact supp_iff_lem_32.2 fun a ha => witt_subspace_eq_zero_of_supp_lem_4 ha
  | succ k ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact witt_subspace_mem_lem_150 ih h
variable [Fintype ι] [DecidableEq ι]

private theorem supp_exists_lem_40 {I a : CombinatoricsGraphNs4 dep} (ha : a ∈ (D p K I Q).support) (ω : ι → ℝ) :
    ∃ b ∈ Q.support, deg_ne_lem p ω a = deg_ne_lem p ω b - deg_ne_lem p ω I := by
  obtain ⟨b, hb, e⟩ := supp_exists_lem_6 ha
  refine ⟨b, hb, ?_⟩
  simp only [sum_eq_lem_1924, e, Pi.add_apply, Nat.cast_add, add_mul, add_div, mul_add,
    Finset.sum_add_distrib]
  ring
private theorem supp_exists_lem_2 (hω : ∀ l, 0 ≤ ω l) {y : ArtinGaloisNs1088 p ι K} {a : CombinatoricsGraphNs4 dep} (ha : a ∈ (mvpoly_poly_eq_lem_4 dep K y
    Q).support) :
    ∃ b ∈ Q.support, deg_ne_lem p ω a ≤ deg_ne_lem p ω b := by
  obtain ⟨b, hb, h, -⟩ := supp_exists_lem_38 ha
  refine ⟨b, hb, ?_⟩
  simp only [sum_eq_lem_1924]
  exact Finset.sum_le_sum fun l _ => by have := h l; gcongr; exact hω l
private theorem supp_exists_lem_32 {y : ArtinGaloisNs1088 p ι K} (hy : ∀ l, ω l ≠ 0 → y l = 0) {a : CombinatoricsGraphNs4 dep}
    (ha : a ∈ (mvpoly_poly_eq_lem_4 dep K y Q).support) : ∃ b ∈ Q.support, deg_ne_lem p ω a = deg_ne_lem p ω b := by
  obtain ⟨b, hb, -, e⟩ := supp_exists_lem_38 ha
  refine ⟨b, hb, ?_⟩
  simp only [sum_eq_lem_1924]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases eq_or_ne (ω l) 0 with h | h
  · simp [h]
  · rw [e l (hy l h)]
theorem witt_subspace_mem_lem_516 (I : CombinatoricsGraphNs4 dep) (h : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) : D p K I Q ∈ IsSubmoduleAbsLePred p dep K ω (γ - deg_ne_lem p ω I)
    := by
  refine supp_iff_lem_50.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := supp_exists_lem_40 ha ω
  rw [e]; linarith [supp_iff_lem_50.1 h b hb]
theorem witt_subspace_mem_lem_86 (I : CombinatoricsGraphNs4 dep) (h : Q ∈ submoduleAbsDef_16 p dep K ω γ) : D p K I Q ∈ submoduleAbsDef_16 p dep K ω (γ - deg_ne_lem p ω I)
    := by
  refine supp_iff_lem_32.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := supp_exists_lem_40 ha ω
  rw [e]; linarith [supp_iff_lem_32.1 h b hb]
theorem witt_subspace_mem_lem_660 (hω : ∀ l, 0 ≤ ω l) (y : ArtinGaloisNs1088 p ι K) (h : Q ∈ IsSubmoduleAbsLtPred2 p dep K ω γ) : mvpoly_poly_eq_lem_4 dep K y Q ∈ IsSubmoduleAbsLtPred2 p
    dep K ω γ := by
  refine supp_iff_lem_40.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := supp_exists_lem_2 hω ha
  linarith [supp_iff_lem_40.1 h b hb]

omit [Fintype ι] [DecidableEq ι] in
private theorem witt_subspace_iff_lem_58 {y : ArtinGaloisNs1088 p ι K} : Q ∈ submoduleDef_36 dep K y ω γ ↔ mvpoly_poly_eq_lem_4 dep K y Q ∈ IsSubmoduleAbsLtPred6 p dep K ω
    γ := Iff.rfl
theorem witt_subspace_eq_zero_lem_66 {y : ArtinGaloisNs1088 p ι K} :
    Q ∈ submoduleDef_36 dep K y ω γ ↔ ∀ I : CombinatoricsGraphNs4 dep, deg_ne_lem p ω I ≤ γ → ev K dep y (D p K I Q) = 0 := by
  simp only [witt_subspace_iff_lem_58, supp_iff_lem_16, mem_support_iff, ← coeff_eq_lem_68, ← not_le, ne_eq, not_imp_not]
theorem witt_subspace_le_lem_392 : submoduleDef_36 dep K (0 : ArtinGaloisNs1088 p ι K) ω γ = IsSubmoduleAbsLtPred6 p dep K ω γ := by
  ext; simp [witt_subspace_iff_lem_58, matrix_linear_eq_zero_lem_934]
theorem witt_subspace_mem_lem_166 (hω : ∀ l, 0 ≤ ω l) {y : ArtinGaloisNs1088 p ι K} (h : Q ∈ submoduleDef_36 dep K y ω γ) (R : CoreArithmeticNs16 K dep) :
    Q * R ∈ submoduleDef_36 dep K y ω γ := by
  rw [witt_subspace_iff_lem_58, map_mul, ← add_zero γ]
  exact witt_subspace_mem_lem_364 h (supp_iff_lem_72.2 fun a _ => witt_subspace_le_lem_98 hω a)
theorem witt_subspace_mem_lem_36 {y : ArtinGaloisNs1088 p ι K} (I : CombinatoricsGraphNs4 dep) (h : Q ∈ submoduleDef_36 dep K y ω γ) :
    D p K I Q ∈ submoduleDef_36 dep K y ω (γ - deg_ne_lem p ω I) := by
  rw [witt_subspace_iff_lem_58, witt_subspace_eq_lem_1702]
  refine supp_iff_lem_16.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := supp_exists_lem_40 ha ω
  rw [e]; linarith [supp_iff_lem_16.1 (witt_subspace_iff_lem_58.1 h) b hb]
private theorem witt_subspace_le_of_witt_lem_10 {y y' : ArtinGaloisNs1088 p ι K}
    (h : ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    submoduleDef_36 dep K y ω γ ≤ submoduleDef_36 dep K y' ω γ := by
  classical
  intro Q hQ
  let d : ArtinGaloisNs1088 p ι K := fun l => if ω l = 0 then y' l - y l else 0
  have e : mvpoly_poly_eq_lem_4 dep K y' = mvpoly_poly_eq_lem_4 dep K (d + y) := witt_subspace_eq_of_witt_lem_14 fun l => by
    by_cases hl : ω l = 0 <;> simp [d, hl, h]
  rw [witt_subspace_iff_lem_58, e, artin_galois_eq_zero_lem_142]
  exact supp_iff_lem_16.2 fun a ha => by
    obtain ⟨b, hb, hab⟩ := supp_exists_lem_32 (fun l hl => if_neg hl) ha
    rw [hab]; exact hQ hb
theorem witt_subspace_eq_of_witt_lem_68 {y y' : ArtinGaloisNs1088 p ι K}
    (h : ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    submoduleDef_36 dep K y ω γ = submoduleDef_36 dep K y' ω γ := by
  exact le_antisymm (witt_subspace_le_of_witt_lem_10 h)
    (witt_subspace_le_of_witt_lem_10 fun l hl => (h l hl).symm)
theorem witt_subspace_mem_lem_564 {y : ArtinGaloisNs1088 p ι K} {ω₁ ω₂ : ι → ℝ} (h₂ : ∀ l, 0 ≤ ω₂ l) (hω : ∀ l, ω l ≤ ω₁ l + ω₂ l)
    (h : Q ∈ submoduleDef_36 dep K y ω (γ + γ')) (h' : Q ∈ IsSubmoduleAbsLtPred2 p dep K ω₂ γ') : Q ∈ submoduleDef_36 dep K y ω₁ γ := by
  rw [witt_subspace_iff_lem_58]
  refine supp_iff_lem_16.2 fun a ha => ?_
  obtain ⟨b, hb, hab⟩ := supp_exists_lem_2 h₂ ha
  linarith [supp_iff_lem_16.1 (witt_subspace_iff_lem_58.1 h) a ha, supp_iff_lem_40.1 h' b hb, sum_le_lem_1482 (p := p) hω a,
    witt_subspace_eq_lem_1478 (p := p) ω₁ ω₂ a]

variable (p) in
def IsWittSubspaceLePred124 (n : ℕ) (T : Finset ι) (v : ConvexMeasureNs106 dep) : ℕ := if v.1.1 ∈ T then p ^ (v.1.2 + (n - dep
    v.1.1)) else 0

omit [Fintype ι] in
theorem witt_subspace_eq_lem_3468 {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : CombinatoricsGraphNs4 dep) :
    (Finsupp.weight (IsWittSubspaceLePred124 p n T) a : ℝ) * p = deg_ne_lem p (wittSubspaceDef_564 T) a * (p : ℝ) ^ n := by
  simp only [Finsupp.weight_apply, supp_sum_mem_lem_62, Finsupp.sum, Nat.cast_sum, Finset.sum_mul,
    smul_eq_mul, Nat.cast_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := (convex_measure_lt_lem_2 (p := p)).ne'
  have e : (p : ℝ) ^ n = p ^ (n - dep v.1.1) * p ^ dep v.1.1 := by
    rw [← pow_add, Nat.sub_add_cancel (hn _)]
  simp only [IsWittSubspaceLePred124, wittSubspaceDef_564, val_iff_lem_160, e]
  split_ifs <;> push_cast <;> field_simp <;> ring
variable (p dep K) in
def wittSubspaceDef_172 (n : ℕ) (T : Finset ι) : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 K dep) := WittJetPolynomials.mvpolyPolyDef_300 K fun v => (IsWittSubspaceLePred124 p n T v : ℤ)

variable (dep K) in
def wittSubspaceDef_78 (n : ℕ) (T : Finset ι) (y : ArtinGaloisNs1088 p ι K) : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 K dep) where
  F x := ((WittJetPolynomials.mvpolyPolyDef_300 K fun v : ConvexMeasureNs106 dep => -(IsWittSubspaceLePred124 p n T v : ℤ)).F x).comap (mvpoly_poly_eq_lem_4 dep K y : CoreArithmeticNs16 K dep →+*
    CoreArithmeticNs16 K dep).toAddMonoidHom
  one := by simpa using (WittJetPolynomials.mvpolyPolyDef_300 K fun v : ConvexMeasureNs106 dep => -(IsWittSubspaceLePred124 p n T v : ℤ)).one
  mul := fun ha hb => by
    simpa using (WittJetPolynomials.mvpolyPolyDef_300 K fun v : ConvexMeasureNs106 dep => -(IsWittSubspaceLePred124 p n T v : ℤ)).mul ha hb

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem coeff_eq_lem_622 (l : ι) {j : ℕ} (hj : j < dep l) :
    (threeSiteGhzOrWittVar p dep K l).coeff j = X (⟨(l, j), hj⟩ : ConvexMeasureNs106 dep) := by
  simp [threeSiteGhzOrWittVar, hj]; rfl
omit [Fact p.Prime] [Fintype ι] in
private theorem witt_subspace_mem_lem_526 (n : ℕ) (T : Finset ι) (l : ι) {j : ℕ} (hj : j < dep l) :
    (IsWittSubspaceLePred124 p n T (⟨(l, j), hj⟩ : ConvexMeasureNs106 dep) : ℤ) = (if l ∈ T then (p : ℤ) ^ (n - dep l) else 0) * (p :
      ℤ) ^ j := by
  simp only [IsWittSubspaceLePred124]
  split_ifs <;> push_cast [pow_add] <;> ring
theorem witt_subspace_mem_lem_172 {n : ℕ} (T : Finset ι) (l : ι) (m : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p dep K n T) (if l ∈ T then (p : ℤ) ^ (n - dep l) else 0) m (threeSiteGhzOrWittVar p dep K l) :=
      by
  intro j _
  by_cases hj : j < dep l
  · rw [coeff_eq_lem_622 l hj, ← witt_subspace_mem_lem_526 n T l hj]; exact WittJetPolynomials.polynomial_rings_mem_lem_580 _ _
  · simp [threeSiteGhzOrWittVar, hj]
omit [Fintype ι] [DecidableEq ι] in
private theorem coeff_eq_lem_134 (y : ArtinGaloisNs1088 p ι K) (l : ι) {j : ℕ} (hj : j < dep l) :
    mvpoly_poly_eq_lem_4 dep K y ((threeSiteGhzOrWittVar p dep K l - ArtinGaloisNs1088.map (C : K →+* CoreArithmeticNs16 K dep) y l).coeff j) = X (⟨(l, j), hj⟩ : ConvexMeasureNs106
      dep) := by
  have h1 : WittVector.truncate (dep l) (WittVector.map (mvpoly_poly_eq_lem_4 dep K y : CoreArithmeticNs16 K dep →+* CoreArithmeticNs16 K dep)
      (threeSiteGhzOrWittVar p dep K l)) = WittVector.truncate (dep l)
        ((ArtinGaloisNs1088.map (C : K →+* CoreArithmeticNs16 K dep) y + threeSiteGhzOrWittVar p dep K : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 K dep)) l) :=
    witt_eq_lem_228 _ l
  have hc (c : K) : mvpoly_poly_eq_lem_4 dep K y (C c) = C c := (mvpoly_poly_eq_lem_4 dep K y).commutes c
  have h2 : WittVector.map (mvpoly_poly_eq_lem_4 dep K y : CoreArithmeticNs16 K dep →+* CoreArithmeticNs16 K dep) (ArtinGaloisNs1088.map (C : K →+* CoreArithmeticNs16 K dep) y l) =
      ArtinGaloisNs1088.map (C : K →+* CoreArithmeticNs16 K dep) y l := by
    ext; simp [ArtinGaloisNs1088.map, hc]
  have h3 : WittVector.truncate (dep l) (WittVector.map (mvpoly_poly_eq_lem_4 dep K y : CoreArithmeticNs16 K dep →+* CoreArithmeticNs16 K dep)
      (threeSiteGhzOrWittVar p dep K l - ArtinGaloisNs1088.map (C : K →+* CoreArithmeticNs16 K dep) y l)) =
        WittVector.truncate (dep l) (threeSiteGhzOrWittVar p dep K l) := by
    rw [map_sub, map_sub, h1, h2, Pi.add_apply, map_add, add_sub_cancel_left]
  have h4 := congrArg (fun w => w.coeff ⟨j, hj⟩) h3
  simp only [WittVector.coeff_truncate, WittVector.map_coeff, coeff_eq_lem_622 l hj] at h4
  exact h4
theorem witt_subspace_mem_lem_446 {n : ℕ} (T : Finset ι) (y : ArtinGaloisNs1088 p ι K) (l : ι) {m : ℕ} (hm : m < dep l) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_78 dep K n T y) (if l ∈ T then -(p : ℤ) ^ (n - dep l) else 0) m
      (threeSiteGhzOrWittVar p dep K l - ArtinGaloisNs1088.map (C : K →+* CoreArithmeticNs16 K dep) y l) := by
  intro j hj
  refine AddSubgroup.mem_comap.2 ?_
  show mvpoly_poly_eq_lem_4 dep K y _ ∈ _
  rw [coeff_eq_lem_134 y l (hj.trans_lt hm)]
  refine WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.2 fun a ha => ?_
  rw [WittJetPolynomials.PolynomialRingsNs590.polynomial_rings_eq_of_mvpoly_poly_lem_1124 ha]
  refine (WittJetPolynomials.PolynomialRingsNs590.witt_subspace_eq_lem_186 _ _).trans_le ?_
  simp only [witt_subspace_mem_lem_526]
  split_ifs <;> simp
theorem witt_subspace_mem_of_mono_supp_lem {S : Type} [CommRing S] [Algebra K S] (Φ : WittJetPolynomials.FilteredRingGrading S) (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : ArtinGaloisNs1088 p ι S} {g : ι → ℤ}
    (hz : ∀ l, ∀ j < dep l, (z l).coeff j ∈ Φ.F (g l * (p : ℤ) ^ j)) {x : ℤ}
    (hQ : ∀ a ∈ Q.support, ∑ l, g l * (absDef_436 p a l : ℤ) ≤ x) : ev K dep z Q ∈ Φ.F x := by
  exact WittJetPolynomials.FilteredRingGrading.mvpoly_poly_supp_le_lem_80 Φ hm hK (fun v : ConvexMeasureNs106 dep => g v.1.1 * (p : ℤ) ^ v.1.2) _ x Q
    (fun v _ => hz _ _ v.2) fun a ha => (sum_eq_lem_2292 g a).trans_le (hQ a ha)
end ring

section field
variable {K : Type} [Field K] [Finite ι] {N : ℝ}

theorem abs_lt_lem_496 (N : ℝ) : Module.Finite K (submoduleDef_258 p dep K N) := by
  have h : {a : CombinatoricsGraphNs4 dep | deg_ne_lem p 1 a < N}.Finite := (abs_le_lem_1396 (p := p) N).subset
    (Set.setOf_subset_setOf.2 fun _ h => h.le)
  have := h.to_subtype
  change Module.Finite K (restrictSupport K {a : CombinatoricsGraphNs4 dep | deg_ne_lem p 1 a < N})
  exact Module.Finite.of_basis (basisRestrictSupport K _)
instance (N : ℝ) : Module.Finite K (submoduleDef_258 p dep K N) := abs_lt_lem_496 N

variable (p dep K) in
def matrix_linear_prop_lem_1924 (N : ℝ) (b : Submodule K (SubmoduleStruct50 p dep K N)) : Submodule K (CoreArithmeticNs16 K dep) :=
  b.dualCoannihilator.map (submoduleDef_258 p dep K N).subtype

theorem submodule_eq_lem_38 (M : Submodule K (CoreArithmeticNs16 K dep)) : matrix_linear_prop_lem_1924 p dep K N (poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N M) = M ⊓ submoduleDef_258 p dep K N
    := by
  rw [matrix_linear_prop_lem_1924, poly_deriv_ne_zero_of_inf_place_finrank_lem, Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.map_comap_subtype,
    inf_comm]
theorem submodule_eq_lem_64 (a b : Submodule K (SubmoduleStruct50 p dep K N)) : matrix_linear_prop_lem_1924 p dep K N (a ⊔ b) = matrix_linear_prop_lem_1924 p dep K N a ⊓ matrix_linear_prop_lem_1924
    p dep K N b := by
  rw [matrix_linear_prop_lem_1924, Submodule.dualCoannihilator_sup_eq,
    Submodule.map_inf _ (Submodule.injective_subtype _)]
  rfl
private theorem witt_subspace_eq_of_submodule_lem {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (a b : Submodule K (Module.Dual K V)) :
    (a ⊓ b).dualCoannihilator = a.dualCoannihilator ⊔ b.dualCoannihilator := by
  conv_lhs => rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := a),
    ← Subspace.dualCoannihilator_dualAnnihilator_eq (W := b)]
  rw [← Submodule.dualAnnihilator_sup_eq, Subspace.dualAnnihilator_dualCoannihilator_eq]
theorem submodule_iff_lem_178 (a b : Submodule K (SubmoduleStruct50 p dep K N)) : matrix_linear_prop_lem_1924 p dep K N (a ⊓ b) = matrix_linear_prop_lem_1924 p dep K N a ⊔ matrix_linear_prop_lem_1924
    p dep K N b := by
  rw [matrix_linear_prop_lem_1924, witt_subspace_eq_of_submodule_lem, Submodule.map_sup]
  rfl
theorem submodule_iff_lem_162 {a b : Submodule K (SubmoduleStruct50 p dep K N)} : a ≤ b ↔ matrix_linear_prop_lem_1924 p dep K N b ≤ matrix_linear_prop_lem_1924 p dep K N a
    := by
  rw [matrix_linear_prop_lem_1924, matrix_linear_prop_lem_1924, Submodule.map_le_map_iff_of_injective (Submodule.injective_subtype _)]
  exact ⟨Submodule.dualCoannihilator_anti, fun h => by
    simpa [Subspace.dualCoannihilator_dualAnnihilator_eq] using Submodule.dualAnnihilator_anti h⟩
private theorem finrank_submodule_eq_lem_42 (b : Submodule K (SubmoduleStruct50 p dep K N)) : Module.Finite K (matrix_linear_prop_lem_1924 p dep K N b) :=
    by
  exact Module.Finite.map _ _
private theorem finrank_eq_of_submodule_lem_38 (b : Submodule K (SubmoduleStruct50 p dep K N)) :
    Module.finrank K b + Module.finrank K (matrix_linear_prop_lem_1924 p dep K N b) = Module.finrank K (submoduleDef_258 p dep K N) := by
  rw [matrix_linear_prop_lem_1924, Submodule.finrank_map_subtype_eq,
    Subspace.finrank_add_finrank_dualCoannihilator_eq]
theorem finrank_le_of_submodule_disjoint_lem {a b : Submodule K (SubmoduleStruct50 p dep K N)} {M : Submodule K (CoreArithmeticNs16 K dep)} (hb : M ≤
    matrix_linear_prop_lem_1924 p dep K N b)
    (ha : Disjoint M (matrix_linear_prop_lem_1924 p dep K N a)) :
    Module.finrank K M + Module.finrank K b ≤ Module.finrank K ↥(a ⊔ b) := by
  have := finrank_submodule_eq_lem_42 a
  have := finrank_submodule_eq_lem_42 b
  have := Submodule.finiteDimensional_of_le hb
  have h1 := finrank_eq_of_submodule_lem_38 b
  have h2 := finrank_eq_of_submodule_lem_38 (a ⊔ b)
  rw [submodule_eq_lem_64] at h2
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq M (matrix_linear_prop_lem_1924 p dep K N a ⊓ matrix_linear_prop_lem_1924 p dep K N b)
  have h4 := Submodule.finrank_mono (sup_le hb (inf_le_right : matrix_linear_prop_lem_1924 p dep K N a ⊓ _ ≤ _))
  rw [(ha.mono_right inf_le_left).eq_bot, finrank_bot] at h3
  omega
private theorem witt_subspace_iff_lem_20 [DecidableEq ι] (γ : ℝ) : ∃ (w : ConvexMeasureNs106 dep → ℕ) (s : ℕ),
    ∀ Q : CoreArithmeticNs16 K dep, Q ∈ IsSubmoduleAbsLtPred6 p dep K 1 γ ↔ WittJetPolynomials.PolynomialRingsNs1090 w s Q := by
  have := Fintype.ofFinite ι
  obtain ⟨M, hM⟩ := Finite.bddAbove_range dep
  refine ⟨IsWittSubspaceLePred124 p M Finset.univ, (⌊γ * p ^ M / p⌋ + 1).toNat,
    fun Q => forall₂_congr fun a _ => ?_⟩
  have h := witt_subspace_eq_lem_3468 (p := p) (fun l => hM ⟨l, rfl⟩) Finset.univ a
  rw [show wittSubspaceDef_564 (Finset.univ : Finset ι) = 1 from
    funext fun l => if_pos (Finset.mem_univ l)] at h
  rw [Int.toNat_le, Int.add_one_le_iff, Int.floor_lt, Int.cast_natCast, div_lt_iff₀ convex_measure_lt_lem_2,
    h]
  exact (mul_lt_mul_iff_left₀ (pow_pos convex_measure_lt_lem_2 M)).symm
theorem witt_subspace_mem_lem_258 [DecidableEq ι] {y : ArtinGaloisNs1088 p ι K} {F Q : CoreArithmeticNs16 K dep} {γ : ℝ} (hF : ev K dep y F ≠ 0)
    (h : F * Q ∈ submoduleDef_36 dep K y 1 γ) : Q ∈ submoduleDef_36 dep K y 1 γ := by
  obtain ⟨w, s, hw⟩ := witt_subspace_iff_lem_20 (p := p) (K := K) (dep := dep) γ
  rw [witt_subspace_iff_lem_58, hw] at h ⊢
  rw [map_mul] at h
  refine WittJetPolynomials.PolynomialRingsNs1090.polynomial_rings_eq_lem_18 h ?_
  rw [constantCoeff_eq, coeff_eq_lem_68, witt_subspace_eq_lem_1384]
  exact hF
end field

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
