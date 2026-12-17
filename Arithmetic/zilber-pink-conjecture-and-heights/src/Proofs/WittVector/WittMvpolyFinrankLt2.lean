module
public import Proofs.WittVector.WittDerivationMvpolyEq9
public import Foundations.WittVector.WittMvpolyPoly9

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem aux_lt_lem_18 : (0 : ℝ) < p := by
  exact_mod_cast (Fact.out : p.Prime).pos
omit [Fact p.Prime] in
private theorem finsupp_eq_lem_38 (ω : ι → ℝ) (v : aux_sym_384 dep) (k : ℕ) :
    aux_sym_377 p ω (Finsupp.single v k) = k * (ω v.1.1 * aux_sym_3308 p v) := by
  simp [aux_sym_377, Finsupp.weight_single]
omit [Fact p.Prime] in
private theorem aux_lem_3835 (ω : ι → ℝ) : aux_sym_377 p ω (0 : aux_sym_87 dep) = 0 := by
  simp [aux_sym_377]
omit [Fact p.Prime] in
private theorem sum_eq_lem_934 (ω : ι → ℝ) (a : aux_sym_87 dep) :
    aux_sym_377 p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * aux_sym_3308 p v) := by
  simp [aux_sym_377, Finsupp.weight_apply, Finsupp.sum]
omit [Fact p.Prime] in
private theorem aux_eq_lem_6948 (ω₁ ω₂ : ι → ℝ) (a : aux_sym_87 dep) :
    aux_sym_377 p (fun l => ω₁ l + ω₂ l) a = aux_sym_377 p ω₁ a + aux_sym_377 p ω₂ a := by
  simp [sum_eq_lem_934, add_mul, mul_add, Finset.sum_add_distrib]
omit [Fact p.Prime] in
private theorem aux_lem_9788 [DecidableEq ι] (l : ι) : aux_sym_8248 p (0 : aux_sym_87 dep) l = 0 := by
  simp [aux_sym_8248]
omit [Fact p.Prime] in
private theorem aux_eq_lem_7971 [DecidableEq ι] (a b : aux_sym_87 dep) (l : ι) : aux_sym_8248 p (a + b) l = aux_sym_8248 p a l + aux_sym_8248 p
    b l := by
  simp [aux_sym_8248]
omit [Fact p.Prime] in
private theorem finsupp_eq_lem_24 [DecidableEq ι] (v : aux_sym_384 dep) (k : ℕ) (l : ι) :
    aux_sym_8248 p (Finsupp.single v k) l = if v.1.1 = l then k * p ^ v.1.2 else 0 := by
  simp [aux_sym_8248, Finsupp.weight_single, smul_ite]
theorem aux_lt_lem_377 (v : aux_sym_384 dep) : 0 < aux_sym_3308 p v := by
  exact div_pos (pow_pos aux_lt_lem_18 _) (pow_pos aux_lt_lem_18 _)
theorem aux_le_lem_3304 (v : aux_sym_384 dep) : aux_sym_3308 p v ≤ 1 := by
  exact div_le_one_of_le₀ (pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) v.2)
    (pow_pos aux_lt_lem_18 _).le
theorem aux_lem_25787 (ω : ι → ℝ) (a b : aux_sym_87 dep) : aux_sym_377 p ω (a + b) = aux_sym_377 p ω a + aux_sym_377 p ω b := by
  simp [aux_sym_377]
theorem aux_le_lem_931 {ω : ι → ℝ} (h : ∀ l, 0 ≤ ω l) (a : aux_sym_87 dep) : 0 ≤ aux_sym_377 p ω a := by
  rw [sum_eq_lem_934]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (h _) (aux_lt_lem_377 v).le)
theorem aux_lem_31732 {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) (a : aux_sym_87 dep) : aux_sym_377 p ω a ≤ aux_sym_377 p ω' a := by
  simp only [sum_eq_lem_934]
  exact Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _) (aux_lt_lem_377 v).le) (Nat.cast_nonneg _)
private theorem finsupp_sum_eq_lem_27 {R : Type} [CommSemiring R] [Fintype ι] [DecidableEq ι] (c : ι → R)
    (a : aux_sym_87 dep) :
    Finsupp.weight (fun v : aux_sym_384 dep => c v.1.1 * (p : R) ^ v.1.2) a = ∑ l, c l * (aux_sym_8248 p a l : R) :=
      by
  induction a using Finsupp.induction_linear with
  | zero => simp [aux_lem_9788]
  | add a b ha hb => simp [aux_eq_lem_7971, ha, hb, mul_add, Finset.sum_add_distrib]
  | single v k => simp [finsupp_eq_lem_24, Finsupp.weight_single] <;> ring
theorem sum_eq_lem_677 [Fintype ι] [DecidableEq ι] (ω : ι → ℝ) (a : aux_sym_87 dep) :
    aux_sym_377 p ω a = ∑ l, ω l * ((aux_sym_8248 p a l : ℝ) * p / (p : ℝ) ^ dep l) := by
  rw [aux_sym_377, show (fun v : aux_sym_384 dep => ω v.1.1 * aux_sym_3308 p v) =
      fun v => ω v.1.1 * p / p ^ dep v.1.1 * (p : ℝ) ^ v.1.2 from funext fun v => by
        rw [aux_sym_3308, pow_succ]; ring, finsupp_sum_eq_lem_27 (fun l => ω l * p / p ^ dep l)]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem aux_le_lem_6122 [Finite ι] (γ : ℝ) : {a : aux_sym_87 dep | aux_sym_377 p 1 a ≤ γ}.Finite := by
  classical
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun v => ⌈γ / aux_sym_3308 p v⌉₊)).subset
    fun a ha => Finsupp.le_def.2 fun v => ?_
  have h : (a v : ℝ) * aux_sym_3308 p v ≤ aux_sym_377 p 1 a := by
    simp only [aux_sym_377, Finsupp.weight_eq_sum, Pi.one_apply, one_mul, nsmul_eq_mul]
    exact Finset.single_le_sum (fun u _ => mul_nonneg (Nat.cast_nonneg _) (aux_lt_lem_377 u).le)
      (Finset.mem_univ v)
  exact_mod_cast ((le_div_iff₀ (aux_lt_lem_377 v)).2 (h.trans ha)).trans (Nat.le_ceil _)
section ring
variable {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} {Q R : AuxStruct4 K dep}

theorem aux_sym_6919 : Q ∈ submoduleDef_45 p dep K ω γ ↔ ∀ a ∈ Q.support, aux_sym_377 p ω a ≤ γ := Iff.rfl
theorem aux_iff_lem_1151 : Q ∈ submoduleDef_41 p dep K ω γ ↔ ∀ a ∈ Q.support, aux_sym_377 p ω a < γ := Iff.rfl
theorem aux_iff_lem_1923 : Q ∈ submoduleDef_52 p dep K ω γ ↔ ∀ a ∈ Q.support, γ ≤ aux_sym_377 p ω a := Iff.rfl
theorem aux_iff_lem_549 : Q ∈ submoduleDef_80 p dep K ω γ ↔ ∀ a ∈ Q.support, γ < aux_sym_377 p ω a := Iff.rfl
theorem aux_iff_lem_956 : Q ∈ submoduleDef_85 p dep K ω γ ↔ ∀ a ∈ Q.support, aux_sym_377 p ω a = γ := Iff.rfl
theorem aux_eq_lem_6317 {a : aux_sym_87 dep} (ha : a ∈ (Q * R).support) :
    ∃ b ∈ Q.support, ∃ c ∈ R.support, a = b + c := by
  classical
  obtain ⟨b, hb, c, hc, e⟩ := Finset.mem_add.1 (support_mul Q R ha)
  exact ⟨b, hb, c, hc, e.symm⟩
theorem aux_sym_3570 (h : Q ∈ submoduleDef_45 p dep K ω γ) (h' : R ∈ submoduleDef_45 p dep K ω γ') : Q * R ∈ submoduleDef_45 p dep K ω (γ +
    γ') := by
  refine aux_sym_6919.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := aux_eq_lem_6317 ha
  rw [aux_lem_25787]; linarith [aux_sym_6919.1 h b hb, aux_sym_6919.1 h' c hc]
theorem aux_mem_lem_2493 (h : Q ∈ submoduleDef_45 p dep K ω γ) (h' : R ∈ submoduleDef_41 p dep K ω γ') : Q * R ∈ submoduleDef_41 p dep K ω
    (γ + γ') := by
  refine aux_iff_lem_1151.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := aux_eq_lem_6317 ha
  rw [aux_lem_25787]; linarith [aux_sym_6919.1 h b hb, aux_iff_lem_1151.1 h' c hc]
theorem aux_mem_lem_766 (h : Q ∈ submoduleDef_52 p dep K ω γ) (h' : R ∈ submoduleDef_52 p dep K ω γ') : Q * R ∈ submoduleDef_52 p dep K ω (γ +
    γ') := by
  refine aux_iff_lem_1923.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := aux_eq_lem_6317 ha
  rw [aux_lem_25787]; linarith [aux_iff_lem_1923.1 h b hb, aux_iff_lem_1923.1 h' c hc]
theorem aux_mem_lem_1528 (h : Q ∈ submoduleDef_80 p dep K ω γ) (h' : R ∈ submoduleDef_52 p dep K ω γ') : Q * R ∈ submoduleDef_80 p dep K ω
    (γ + γ') := by
  refine aux_iff_lem_549.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := aux_eq_lem_6317 ha
  rw [aux_lem_25787]; linarith [aux_iff_lem_549.1 h b hb, aux_iff_lem_1923.1 h' c hc]
theorem aux_mem_lem_745 (h : Q ∈ submoduleDef_85 p dep K ω γ) (h' : R ∈ submoduleDef_85 p dep K ω γ') : Q * R ∈ submoduleDef_85 p dep K ω (γ +
    γ') := by
  refine aux_iff_lem_956.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := aux_eq_lem_6317 ha
  rw [aux_lem_25787]; linarith [aux_iff_lem_956.1 h b hb, aux_iff_lem_956.1 h' c hc]
omit [Fact p.Prime] in
private theorem aux_eq_zero_lem_245 {a : aux_sym_87 dep} (ha : a ∈ (1 : AuxStruct4 K dep).support) : aux_sym_377 p ω a
    = 0 := by
  classical
  rw [mem_support_iff, coeff_one] at ha
  split_ifs at ha with h
  exacts [h ▸ aux_lem_3835 ω, absurd rfl ha]
theorem aux_mem_lem_1507 (h : Q ∈ submoduleDef_45 p dep K ω γ) (k : ℕ) : Q ^ k ∈ submoduleDef_45 p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact aux_sym_6919.2 fun a ha => (aux_eq_zero_lem_245 ha).le
  | succ k ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact aux_sym_3570 ih h
theorem aux_mem_lem_123 (h : Q ∈ submoduleDef_52 p dep K ω γ) (k : ℕ) : Q ^ k ∈ submoduleDef_52 p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact aux_iff_lem_1923.2 fun a ha => (aux_eq_zero_lem_245 ha).ge
  | succ k ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact aux_mem_lem_766 ih h
theorem aux_mem_lem_1686 (h : Q ∈ submoduleDef_85 p dep K ω γ) (k : ℕ) : Q ^ k ∈ submoduleDef_85 p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact aux_iff_lem_956.2 fun a ha => aux_eq_zero_lem_245 ha
  | succ k ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact aux_mem_lem_745 ih h
variable [Fintype ι] [DecidableEq ι]

private theorem aux_eq_lem_13983 {I a : aux_sym_87 dep} (ha : a ∈ (D p K I Q).support) (ω : ι → ℝ) :
    ∃ b ∈ Q.support, aux_sym_377 p ω a = aux_sym_377 p ω b - aux_sym_377 p ω I := by
  obtain ⟨b, hb, e⟩ := aux_eq_lem_3130 ha
  refine ⟨b, hb, ?_⟩
  simp only [sum_eq_lem_677, e, Pi.add_apply, Nat.cast_add, add_mul, add_div, mul_add,
    Finset.sum_add_distrib]
  ring
private theorem aux_le_lem_1075 (hω : ∀ l, 0 ≤ ω l) {y : aux_sym_3628 p ι K} {a : aux_sym_87 dep} (ha : a ∈ (aux_sym_79 dep K y
    Q).support) :
    ∃ b ∈ Q.support, aux_sym_377 p ω a ≤ aux_sym_377 p ω b := by
  obtain ⟨b, hb, h, -⟩ := aux_lem_22578 ha
  refine ⟨b, hb, ?_⟩
  simp only [sum_eq_lem_677]
  exact Finset.sum_le_sum fun l _ => by have := h l; gcongr; exact hω l
private theorem aux_eq_lem_10328 {y : aux_sym_3628 p ι K} (hy : ∀ l, ω l ≠ 0 → y l = 0) {a : aux_sym_87 dep}
    (ha : a ∈ (aux_sym_79 dep K y Q).support) : ∃ b ∈ Q.support, aux_sym_377 p ω a = aux_sym_377 p ω b := by
  obtain ⟨b, hb, -, e⟩ := aux_lem_22578 ha
  refine ⟨b, hb, ?_⟩
  simp only [sum_eq_lem_677]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases eq_or_ne (ω l) 0 with h | h
  · simp [h]
  · rw [e l (hy l h)]
theorem aux_mem_lem_2196 (I : aux_sym_87 dep) (h : Q ∈ submoduleDef_45 p dep K ω γ) : D p K I Q ∈ submoduleDef_45 p dep K ω (γ - aux_sym_377 p ω I)
    := by
  refine aux_sym_6919.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := aux_eq_lem_13983 ha ω
  rw [e]; linarith [aux_sym_6919.1 h b hb]
theorem aux_mem_lem_504 (I : aux_sym_87 dep) (h : Q ∈ submoduleDef_85 p dep K ω γ) : D p K I Q ∈ submoduleDef_85 p dep K ω (γ - aux_sym_377 p ω I)
    := by
  refine aux_iff_lem_956.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := aux_eq_lem_13983 ha ω
  rw [e]; linarith [aux_iff_lem_956.1 h b hb]
theorem aux_mem_lem_2768 (hω : ∀ l, 0 ≤ ω l) (y : aux_sym_3628 p ι K) (h : Q ∈ submoduleDef_41 p dep K ω γ) : aux_sym_79 dep K y Q ∈ submoduleDef_41 p
    dep K ω γ := by
  refine aux_iff_lem_1151.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := aux_le_lem_1075 hω ha
  linarith [aux_iff_lem_1151.1 h b hb]

omit [Fintype ι] [DecidableEq ι] in
private theorem aux_iff_lem_878 {y : aux_sym_3628 p ι K} : Q ∈ submoduleComapDef dep K y ω γ ↔ aux_sym_79 dep K y Q ∈ submoduleDef_80 p dep K ω
    γ := Iff.rfl
theorem aux_iff_lem_394 {y : aux_sym_3628 p ι K} :
    Q ∈ submoduleComapDef dep K y ω γ ↔ ∀ I : aux_sym_87 dep, aux_sym_377 p ω I ≤ γ → ev K dep y (D p K I Q) = 0 := by
  simp only [aux_iff_lem_878, aux_iff_lem_549, mem_support_iff, ← coeff_lem_5, ← not_le, ne_eq, not_imp_not]
theorem aux_eq_lem_5123 : submoduleComapDef dep K (0 : aux_sym_3628 p ι K) ω γ = submoduleDef_80 p dep K ω γ := by
  ext; simp [aux_iff_lem_878, aux_eq_lem_9178]
theorem aux_mem_lem_796 (hω : ∀ l, 0 ≤ ω l) {y : aux_sym_3628 p ι K} (h : Q ∈ submoduleComapDef dep K y ω γ) (R : AuxStruct4 K dep) :
    Q * R ∈ submoduleComapDef dep K y ω γ := by
  rw [aux_iff_lem_878, map_mul, ← add_zero γ]
  exact aux_mem_lem_1528 h (aux_iff_lem_1923.2 fun a _ => aux_le_lem_931 hω a)
theorem aux_mem_lem_270 {y : aux_sym_3628 p ι K} (I : aux_sym_87 dep) (h : Q ∈ submoduleComapDef dep K y ω γ) :
    D p K I Q ∈ submoduleComapDef dep K y ω (γ - aux_sym_377 p ω I) := by
  rw [aux_iff_lem_878, aux_eq_lem_7879]
  refine aux_iff_lem_549.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := aux_eq_lem_13983 ha ω
  rw [e]; linarith [aux_iff_lem_549.1 (aux_iff_lem_878.1 h) b hb]
private theorem le_of_witt_lem_11 {y y' : aux_sym_3628 p ι K}
    (h : ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    submoduleComapDef dep K y ω γ ≤ submoduleComapDef dep K y' ω γ := by
  classical
  intro Q hQ
  let d : aux_sym_3628 p ι K := fun l => if ω l = 0 then y' l - y l else 0
  have e : aux_sym_79 dep K y' = aux_sym_79 dep K (d + y) := aux_eq_lem_2235 fun l => by
    by_cases hl : ω l = 0 <;> simp [d, hl, h]
  rw [aux_iff_lem_878, e, aux_eq_lem_2881]
  exact aux_iff_lem_549.2 fun a ha => by
    obtain ⟨b, hb, hab⟩ := aux_eq_lem_10328 (fun l hl => if_neg hl) ha
    rw [hab]; exact hQ hb
theorem eq_of_witt_lem_23 {y y' : aux_sym_3628 p ι K}
    (h : ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    submoduleComapDef dep K y ω γ = submoduleComapDef dep K y' ω γ := by
  exact le_antisymm (le_of_witt_lem_11 h)
    (le_of_witt_lem_11 fun l hl => (h l hl).symm)
theorem aux_mem_lem_2373 {y : aux_sym_3628 p ι K} {ω₁ ω₂ : ι → ℝ} (h₂ : ∀ l, 0 ≤ ω₂ l) (hω : ∀ l, ω l ≤ ω₁ l + ω₂ l)
    (h : Q ∈ submoduleComapDef dep K y ω (γ + γ')) (h' : Q ∈ submoduleDef_41 p dep K ω₂ γ') : Q ∈ submoduleComapDef dep K y ω₁ γ := by
  rw [aux_iff_lem_878]
  refine aux_iff_lem_549.2 fun a ha => ?_
  obtain ⟨b, hb, hab⟩ := aux_le_lem_1075 h₂ ha
  linarith [aux_iff_lem_549.1 (aux_iff_lem_878.1 h) a ha, aux_iff_lem_1151.1 h' b hb, aux_lem_31732 (p := p) hω a,
    aux_eq_lem_6948 (p := p) ω₁ ω₂ a]

variable (p) in
def aux_sym_6278 (n : ℕ) (T : Finset ι) (v : aux_sym_384 dep) : ℕ := if v.1.1 ∈ T then p ^ (v.1.2 + (n - dep
    v.1.1)) else 0

omit [Fintype ι] in
theorem finsupp_eq_of_finset_lem_6 {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : aux_sym_87 dep) :
    (Finsupp.weight (aux_sym_6278 p n T) a : ℝ) * p = aux_sym_377 p (aux_sym_5845 T) a * (p : ℝ) ^ n := by
  simp only [Finsupp.weight_apply, sum_eq_lem_934, Finsupp.sum, Nat.cast_sum, Finset.sum_mul,
    smul_eq_mul, Nat.cast_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := (aux_lt_lem_18 (p := p)).ne'
  have e : (p : ℝ) ^ n = p ^ (n - dep v.1.1) * p ^ dep v.1.1 := by
    rw [← pow_add, Nat.sub_add_cancel (hn _)]
  simp only [aux_sym_6278, aux_sym_5845, aux_sym_3308, e]
  split_ifs <;> push_cast <;> field_simp <;> ring
variable (p dep K) in
def auxDef_1737 (n : ℕ) (T : Finset ι) : aux_sym_6310.aux_sym_6440 (AuxStruct4 K dep) := aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v => (aux_sym_6278 p n T v : ℤ)

variable (dep K) in
def ringHomFinsetComapDef (n : ℕ) (T : Finset ι) (y : aux_sym_3628 p ι K) : aux_sym_6310.aux_sym_6440 (AuxStruct4 K dep) where
  F x := ((aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v : aux_sym_384 dep => -(aux_sym_6278 p n T v : ℤ)).F x).comap (aux_sym_79 dep K y : AuxStruct4 K dep →+*
    AuxStruct4 K dep).toAddMonoidHom
  one := by simpa using (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v : aux_sym_384 dep => -(aux_sym_6278 p n T v : ℤ)).one
  mul := fun ha hb => by
    simpa using (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v : aux_sym_384 dep => -(aux_sym_6278 p n T v : ℤ)).mul ha hb

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem coeff_lem_44 (l : ι) {j : ℕ} (hj : j < dep l) :
    (aux_sym_3790 p dep K l).coeff j = X (⟨(l, j), hj⟩ : aux_sym_384 dep) := by
  simp [aux_sym_3790, hj]; rfl
omit [Fact p.Prime] [Fintype ι] in
private theorem eq_of_finset_lem_353 (n : ℕ) (T : Finset ι) (l : ι) {j : ℕ} (hj : j < dep l) :
    (aux_sym_6278 p n T (⟨(l, j), hj⟩ : aux_sym_384 dep) : ℤ) = (if l ∈ T then (p : ℤ) ^ (n - dep l) else 0) * (p :
      ℤ) ^ j := by
  simp only [aux_sym_6278]
  split_ifs <;> push_cast [pow_add] <;> ring
theorem mem_of_finset_lem_39 {n : ℕ} (T : Finset ι) (l : ι) (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p dep K n T) (if l ∈ T then (p : ℤ) ^ (n - dep l) else 0) m (aux_sym_3790 p dep K l) :=
      by
  intro j _
  by_cases hj : j < dep l
  · rw [coeff_lem_44 l hj, ← eq_of_finset_lem_353 n T l hj]; exact aux_sym_6310.aux_mem_lem_2527 _ _
  · simp [aux_sym_3790, hj]
omit [Fintype ι] [DecidableEq ι] in
private theorem ring_hom_coeff_eq_lem (y : aux_sym_3628 p ι K) (l : ι) {j : ℕ} (hj : j < dep l) :
    aux_sym_79 dep K y ((aux_sym_3790 p dep K l - aux_sym_3628.map (C : K →+* AuxStruct4 K dep) y l).coeff j) = X (⟨(l, j), hj⟩ : aux_sym_384
      dep) := by
  have h1 : WittVector.truncate (dep l) (WittVector.map (aux_sym_79 dep K y : AuxStruct4 K dep →+* AuxStruct4 K dep)
      (aux_sym_3790 p dep K l)) = WittVector.truncate (dep l)
        ((aux_sym_3628.map (C : K →+* AuxStruct4 K dep) y + aux_sym_3790 p dep K : aux_sym_3628 p ι (AuxStruct4 K dep)) l) :=
    witt_lem_63 _ l
  have hc (c : K) : aux_sym_79 dep K y (C c) = C c := (aux_sym_79 dep K y).commutes c
  have h2 : WittVector.map (aux_sym_79 dep K y : AuxStruct4 K dep →+* AuxStruct4 K dep) (aux_sym_3628.map (C : K →+* AuxStruct4 K dep) y l) =
      aux_sym_3628.map (C : K →+* AuxStruct4 K dep) y l := by
    ext; simp [aux_sym_3628.map, hc]
  have h3 : WittVector.truncate (dep l) (WittVector.map (aux_sym_79 dep K y : AuxStruct4 K dep →+* AuxStruct4 K dep)
      (aux_sym_3790 p dep K l - aux_sym_3628.map (C : K →+* AuxStruct4 K dep) y l)) =
        WittVector.truncate (dep l) (aux_sym_3790 p dep K l) := by
    rw [map_sub, map_sub, h1, h2, Pi.add_apply, map_add, add_sub_cancel_left]
  have h4 := congrArg (fun w => w.coeff ⟨j, hj⟩) h3
  simp only [WittVector.coeff_truncate, WittVector.map_coeff, coeff_lem_44 l hj] at h4
  exact h4
theorem ring_hom_mem_of_finset_lem {n : ℕ} (T : Finset ι) (y : aux_sym_3628 p ι K) (l : ι) {m : ℕ} (hm : m < dep l) :
    aux_sym_6310.aux_sym_3264 (ringHomFinsetComapDef dep K n T y) (if l ∈ T then -(p : ℤ) ^ (n - dep l) else 0) m
      (aux_sym_3790 p dep K l - aux_sym_3628.map (C : K →+* AuxStruct4 K dep) y l) := by
  intro j hj
  refine AddSubgroup.mem_comap.2 ?_
  show aux_sym_79 dep K y _ ∈ _
  rw [ring_hom_coeff_eq_lem y l (hj.trans_lt hm)]
  refine aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.2 fun a ha => ?_
  rw [aux_sym_6310.MvpolyPolyNs22.finsupp_eq_of_mvpoly_lem_2 ha]
  refine (aux_sym_6310.MvpolyPolyNs22.finsupp_eq_lem_10 _ _).trans_le ?_
  simp only [eq_of_finset_lem_353]
  split_ifs <;> simp
theorem mem_of_alg_hom_coeff_lem_2 {S : Type} [CommRing S] [Algebra K S] (Φ : aux_sym_6310.aux_sym_6440 S) (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : aux_sym_3628 p ι S} {g : ι → ℤ}
    (hz : ∀ l, ∀ j < dep l, (z l).coeff j ∈ Φ.F (g l * (p : ℤ) ^ j)) {x : ℤ}
    (hQ : ∀ a ∈ Q.support, ∑ l, g l * (aux_sym_8248 p a l : ℤ) ≤ x) : ev K dep z Q ∈ Φ.F x := by
  exact aux_sym_6310.aux_sym_6440.aeval_of_mvpoly_alg_hom_lem Φ hm hK (fun v : aux_sym_384 dep => g v.1.1 * (p : ℤ) ^ v.1.2) _ x Q
    (fun v _ => hz _ _ v.2) fun a ha => (finsupp_sum_eq_lem_27 g a).trans_le (hQ a ha)
end ring

section field
variable {K : Type} [Field K] [Finite ι] {N : ℝ}

theorem aux_lem_29530 (N : ℝ) : Module.Finite K (aux_sym_8139 p dep K N) := by
  have h : {a : aux_sym_87 dep | aux_sym_377 p 1 a < N}.Finite := (aux_le_lem_6122 (p := p) N).subset
    (Set.setOf_subset_setOf.2 fun _ h => h.le)
  have := h.to_subtype
  change Module.Finite K (restrictSupport K {a : aux_sym_87 dep | aux_sym_377 p 1 a < N})
  exact Module.Finite.of_basis (basisRestrictSupport K _)
instance (N : ℝ) : Module.Finite K (aux_sym_8139 p dep K N) := aux_lem_29530 N

variable (p dep K) in
def aux_sym_8427 (N : ℝ) (b : Submodule K (aux_sym_5392 p dep K N)) : Submodule K (AuxStruct4 K dep) :=
  b.dualCoannihilator.map (aux_sym_8139 p dep K N).subtype

theorem eq_of_submodule_lem_11 (M : Submodule K (AuxStruct4 K dep)) : aux_sym_8427 p dep K N (aux_decl_558 p dep K N M) = M ⊓ aux_sym_8139 p dep K N
    := by
  rw [aux_sym_8427, aux_decl_558, Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.map_comap_subtype,
    inf_comm]
theorem eq_of_submodule_lem_16 (a b : Submodule K (aux_sym_5392 p dep K N)) : aux_sym_8427 p dep K N (a ⊔ b) = aux_sym_8427 p dep K N a ⊓ aux_sym_8427
    p dep K N b := by
  rw [aux_sym_8427, Submodule.dualCoannihilator_sup_eq,
    Submodule.map_inf _ (Submodule.injective_subtype _)]
  rfl
private theorem eq_of_submodule_lem_4 {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (a b : Submodule K (Module.Dual K V)) :
    (a ⊓ b).dualCoannihilator = a.dualCoannihilator ⊔ b.dualCoannihilator := by
  conv_lhs => rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := a),
    ← Subspace.dualCoannihilator_dualAnnihilator_eq (W := b)]
  rw [← Submodule.dualAnnihilator_sup_eq, Subspace.dualAnnihilator_dualCoannihilator_eq]
theorem eq_of_submodule_lem_50 (a b : Submodule K (aux_sym_5392 p dep K N)) : aux_sym_8427 p dep K N (a ⊓ b) = aux_sym_8427 p dep K N a ⊔ aux_sym_8427
    p dep K N b := by
  rw [aux_sym_8427, eq_of_submodule_lem_4, Submodule.map_sup]
  rfl
theorem iff_of_submodule_lem_16 {a b : Submodule K (aux_sym_5392 p dep K N)} : a ≤ b ↔ aux_sym_8427 p dep K N b ≤ aux_sym_8427 p dep K N a
    := by
  rw [aux_sym_8427, aux_sym_8427, Submodule.map_le_map_iff_of_injective (Submodule.injective_subtype _)]
  exact ⟨Submodule.dualCoannihilator_anti, fun h => by
    simpa [Subspace.dualCoannihilator_dualAnnihilator_eq] using Submodule.dualAnnihilator_anti h⟩
private theorem of_submodule_lem_34 (b : Submodule K (aux_sym_5392 p dep K N)) : Module.Finite K (aux_sym_8427 p dep K N b) :=
    by
  exact Module.Finite.map _ _
private theorem finrank_eq_of_submodule_lem_6 (b : Submodule K (aux_sym_5392 p dep K N)) :
    Module.finrank K b + Module.finrank K (aux_sym_8427 p dep K N b) = Module.finrank K (aux_sym_8139 p dep K N) := by
  rw [aux_sym_8427, Submodule.finrank_map_subtype_eq,
    Subspace.finrank_add_finrank_dualCoannihilator_eq]
theorem finrank_le_of_submodule_lem_7 {a b : Submodule K (aux_sym_5392 p dep K N)} {M : Submodule K (AuxStruct4 K dep)} (hb : M ≤
    aux_sym_8427 p dep K N b)
    (ha : Disjoint M (aux_sym_8427 p dep K N a)) :
    Module.finrank K M + Module.finrank K b ≤ Module.finrank K ↥(a ⊔ b) := by
  have := of_submodule_lem_34 a
  have := of_submodule_lem_34 b
  have := Submodule.finiteDimensional_of_le hb
  have h1 := finrank_eq_of_submodule_lem_6 b
  have h2 := finrank_eq_of_submodule_lem_6 (a ⊔ b)
  rw [eq_of_submodule_lem_16] at h2
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq M (aux_sym_8427 p dep K N a ⊓ aux_sym_8427 p dep K N b)
  have h4 := Submodule.finrank_mono (sup_le hb (inf_le_right : aux_sym_8427 p dep K N a ⊓ _ ≤ _))
  rw [(ha.mono_right inf_le_left).eq_bot, finrank_bot] at h3
  omega
private theorem aux_iff_lem_368 [DecidableEq ι] (γ : ℝ) : ∃ (w : aux_sym_384 dep → ℕ) (s : ℕ),
    ∀ Q : AuxStruct4 K dep, Q ∈ submoduleDef_80 p dep K 1 γ ↔ aux_sym_6310.AuxNs3256 w s Q := by
  have := Fintype.ofFinite ι
  obtain ⟨M, hM⟩ := Finite.bddAbove_range dep
  refine ⟨aux_sym_6278 p M Finset.univ, (⌊γ * p ^ M / p⌋ + 1).toNat,
    fun Q => forall₂_congr fun a _ => ?_⟩
  have h := finsupp_eq_of_finset_lem_6 (p := p) (fun l => hM ⟨l, rfl⟩) Finset.univ a
  rw [show aux_sym_5845 (Finset.univ : Finset ι) = 1 from
    funext fun l => if_pos (Finset.mem_univ l)] at h
  rw [Int.toNat_le, Int.add_one_le_iff, Int.floor_lt, Int.cast_natCast, div_lt_iff₀ aux_lt_lem_18,
    h]
  exact (mul_lt_mul_iff_left₀ (pow_pos aux_lt_lem_18 M)).symm
theorem aux_mem_lem_1140 [DecidableEq ι] {y : aux_sym_3628 p ι K} {F Q : AuxStruct4 K dep} {γ : ℝ} (hF : ev K dep y F ≠ 0)
    (h : F * Q ∈ submoduleComapDef dep K y 1 γ) : Q ∈ submoduleComapDef dep K y 1 γ := by
  obtain ⟨w, s, hw⟩ := aux_iff_lem_368 (p := p) (K := K) (dep := dep) γ
  rw [aux_iff_lem_878, hw] at h ⊢
  rw [map_mul] at h
  refine aux_sym_6310.AuxNs3256.aux_lem_43 h ?_
  rw [constantCoeff_eq, coeff_lem_5, aux_lem_13119]
  exact hF
end field

end aux_sym_4249.AuxNs4096.aux_sym_9450
