import Proofs.WittSubspace.WittSubspaceNs48WeightsWittSubspacePred52

section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs48
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section h_step_hyp_6974
variable {σ S : Type} [CommRing S]

def mvpolyPolyDef_1098 (Φ : WittJetPolynomials.FilteredRingGrading S) (w : (σ →₀ ℕ) →+ ℤ) : WittJetPolynomials.FilteredRingGrading (MvPolynomial σ S) where
  F x :=
    { carrier := {P | ∀ J, P.coeff J ∈ Φ.F (x + w J)}
      add_mem' := fun {a b} ha hb J => add_mem (ha J) (hb J)
      zero_mem' := fun J => zero_mem _
      neg_mem' := fun {a} ha J => by rw [coeff_neg]; exact neg_mem (ha J) }
  one J := by
    classical
    show (1 : MvPolynomial σ S).coeff J ∈ Φ.F (0 + w J)
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using Φ.one
    · exact zero_mem _
  mul {x y a b} ha hb J := by
    classical
    show (a * b).coeff J ∈ Φ.F (x + y + w J)
    rw [coeff_mul]
    refine sum_mem fun e he => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at he
    have hxy : x + y + w J = x + w e.1 + (y + w e.2) := by rw [← he, map_add]; ring
    rw [hxy]
    exact Φ.mul (ha e.1) (hb e.2)

theorem coeff_iff_of_mvpoly_poly_lem {Φ : WittJetPolynomials.FilteredRingGrading S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} {P : MvPolynomial σ S} :
    P ∈ (mvpolyPolyDef_1098 Φ w).F x ↔ ∀ J, P.coeff J ∈ Φ.F (x + w J) := Iff.rfl

theorem mono_prop_lem_14 {Φ : WittJetPolynomials.FilteredRingGrading S} (hΦ : Monotone Φ.F) (w : (σ →₀ ℕ) →+ ℤ) :
    Monotone (mvpolyPolyDef_1098 Φ w).F := fun x y h P hP J =>
  hΦ (by linarith) ((coeff_iff_of_mvpoly_poly_lem.1 hP) J)

variable (S) in
def combinatoricsGraphDef_460 : WittJetPolynomials.FilteredRingGrading S where
  F x := if 0 ≤ x then ⊤ else ⊥
  one := by simp
  mul {x y a b} ha hb := by
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · simp [add_nonneg hx hy]
      · simp only [hy, ite_false, AddSubgroup.mem_bot] at hb
        rw [hb, mul_zero]; exact zero_mem _
    · simp only [hx, ite_false, AddSubgroup.mem_bot] at ha
      rw [ha, zero_mul]; exact zero_mem _

theorem mono_iff_lem_4 {x : ℤ} {a : S} : a ∈ (combinatoricsGraphDef_460 S).F x ↔ 0 ≤ x ∨ a = 0 := by
  show a ∈ (if 0 ≤ x then ⊤ else ⊥ : AddSubgroup S) ↔ _
  split_ifs with h <;> simp [h]

theorem mono_eq_lem_44 : Monotone (combinatoricsGraphDef_460 S).F := fun x y h a ha => by
  rw [mono_iff_lem_4] at ha ⊢
  rcases ha with ha | ha
  · exact Or.inl (ha.trans h)
  · exact Or.inr ha

end h_step_hyp_6974

section coreArithmeticDef_2934
variable {p : ℕ} [Fact p.Prime] {σ R : Type} [CommRing R] {F : WittJetPolynomials.FilteredRingGrading R} {m : ℕ}

theorem witt_subspace_eq_of_witt_lem_48 (z : σ → WittVector p R) (γ : σ → ℤ) (hz : ∀ v, WittJetPolynomials.LinearRecurrenceNs54 F (γ v) m (z v))
    (d : σ →₀ ℕ) : WittJetPolynomials.LinearRecurrenceNs54 F (Finsupp.weight γ d) m (d.prod fun v e => z v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simpa using (WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem : WittJetPolynomials.LinearRecurrenceNs54 F 0 m (1 : WittVector p R))
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _), map_add,
          Finsupp.weight_single,
      nsmul_eq_mul]
    exact ((hz v).pow k).mul ih

theorem witt_subspace_prop_of_witt_lem_32 {z z' : WittVector p R} {γ δ : ℤ} (hz : WittJetPolynomials.LinearRecurrenceNs54 F γ m z)
    (hz' : WittJetPolynomials.LinearRecurrenceNs54 F γ m z') (hd : WittJetPolynomials.LinearRecurrenceNs54 F (δ + γ) m (z - z')) (k : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 F (δ + k * γ) m (z ^ k - z' ^ k) := by
  rcases k with _ | k
  · simp only [pow_zero, sub_self]; exact WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem_20
  rw [← geom_sum₂_mul]
  refine ((WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 (γ := k * γ) fun i hi => ?_).mul hd).core_arithmetic_eq_lem_216 (by push_cast; ring)
  have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine ((hz.pow i).mul (hz'.pow (k + 1 - 1 - i))).core_arithmetic_eq_lem_216 ?_
  rw [Nat.add_sub_cancel, Nat.cast_sub hi]; ring

theorem witt_subspace_eq_of_witt_lem_54 (z z' : σ → WittVector p R) (γ : σ → ℤ) (δ : ℤ)
    (hz : ∀ v, WittJetPolynomials.LinearRecurrenceNs54 F (γ v) m (z v)) (hz' : ∀ v, WittJetPolynomials.LinearRecurrenceNs54 F (γ v) m (z' v))
    (hd : ∀ v, WittJetPolynomials.LinearRecurrenceNs54 F (δ + γ v) m (z v - z' v)) (d : σ →₀ ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 F (δ + Finsupp.weight γ d) m
        ((d.prod fun v e => z v ^ e) - d.prod fun v e => z' v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simp only [Finsupp.prod_zero_index, sub_self]; exact WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem_20
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _),
      Finsupp.prod_single_index (h := fun v e => z' v ^ e) (pow_zero _), map_add,
      Finsupp.weight_single, nsmul_eq_mul,
      show ∀ a a' c c' : WittVector p R, a * c - a' * c' = a * (c - c') + (a - a') * c' from
        fun _ _ _ _ => by ring]
    exact ((((hz v).pow k).mul ih).core_arithmetic_eq_lem_216 (by ring)).add
      (((witt_subspace_prop_of_witt_lem_32 (hz v) (hz' v) (hd v) k).mul (witt_subspace_eq_of_witt_lem_48 z' γ hz' b)).core_arithmetic_eq_lem_216 (by ring))

end coreArithmeticDef_2934

section weights
variable {κ : Type} {dep : κ → ℕ}

def primeDef_202 (p : ℕ) (dep : κ → ℕ) : CombinatoricsGraphNs4 dep →+ ℤ :=
  Finsupp.weight fun v : ConvexMeasureNs106 dep => (p : ℤ) ^ v.1.2

theorem sum_eq_lem_1474 (p : ℕ) [Fintype κ] [DecidableEq κ] (J : CombinatoricsGraphNs4 dep) :
    primeDef_202 p dep J = ∑ l, (absDef_436 p J l : ℤ) := by
  induction J using Finsupp.induction_linear with
  | zero => simp [absDef_436]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [absDef_436, map_add, Nat.cast_add]
  | single v k =>
    rw [primeDef_202, Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [absDef_436, Finsupp.weight_single]
    · intro l _ hl
      simp [absDef_436, Finsupp.weight_single, Ne.symm hl]
    · simp

theorem witt_subspace_eq_of_prime_lem_130 {p : ℕ} [Fact p.Prime] [Fintype κ] [DecidableEq κ] {m : ℕ}
    (J : CombinatoricsGraphNs4 fun _ : κ => m + 1) : deg_ne_lem p 1 J = (primeDef_202 p _ J : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [sum_eq_lem_1924, sum_eq_lem_1474]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.one_apply, one_mul]
  rw [pow_succ, mul_div_mul_right _ _ hp]

theorem sum_eq_lem_2478 {ν : Type} [Fintype ν] [Fintype κ] (a b : ℤ) (d : ν ⊕ κ →₀ ℕ) :
    Finsupp.weight (Sum.elim (fun _ : ν => a) fun _ : κ => b) d =
      a * ∑ l, (d (.inl l) : ℤ) + b * ∑ k, (d (.inr k) : ℤ) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, nsmul_eq_mul, mul_comm]

end weights

section points
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem witt_mvpoly_poly_prop_lem_2 {σ : Type} (Φ : WittJetPolynomials.FilteredRingGrading S) (w : (σ →₀ ℕ) →+ ℤ) {γ : ℤ} {m : ℕ}
    {a : WittVector p S}
    (ha : WittJetPolynomials.LinearRecurrenceNs54 Φ γ m a) :
    WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1098 Φ w) γ m (WittVector.map (C : S →+* MvPolynomial σ S) a) := by
  classical
  intro j hj
  rw [WittVector.map_coeff, coeff_iff_of_mvpoly_poly_lem]
  intro J
  rw [coeff_C]
  split_ifs with matrix_eq_zero_lem_168
  · subst matrix_eq_zero_lem_168; simpa using ha j hj
  · exact zero_mem _

omit [Fact p.Prime] in
theorem mvpoly_poly_eq_zero_of_witt_lem_2 {m : ℕ} (a : WittVector p S) : WittJetPolynomials.LinearRecurrenceNs54 (combinatoricsGraphDef_460 S) 0 m a := fun j _ => by
  rw [mono_iff_lem_4]; left; simp

omit [Fact p.Prime] in
theorem combinatorics_graph_mem_lem_132 {σ : Type} {Φ : WittJetPolynomials.FilteredRingGrading S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} (v : σ)
    (h1 : x + w (Finsupp.single v 1) = 0) : (X v : MvPolynomial σ S) ∈ (mvpolyPolyDef_1098 Φ w).F x := by
  classical
  rw [coeff_iff_of_mvpoly_poly_lem]
  intro J
  rw [coeff_X]
  split_ifs with matrix_eq_zero_lem_168
  · subst matrix_eq_zero_lem_168; rw [h1]; exact Φ.one
  · exact zero_mem _

omit [Fact p.Prime] in
theorem witt_subspace_mem_lem_606 {κ : Type} {dep : κ → ℕ} (Φ : WittJetPolynomials.FilteredRingGrading S) (k : ℤ) (v : ConvexMeasureNs106 dep) :
    (X v : CoreArithmeticNs16 S dep) ∈ (mvpolyPolyDef_1098 Φ (k • primeDef_202 p dep)).F (-k * (p : ℤ) ^ v.1.2) :=
  combinatorics_graph_mem_lem_132 v (by simp [primeDef_202, Finsupp.weight_single])

omit [Fact p.Prime] in
theorem witt_subspace_mem_lem_192 {κ : Type} {dep : κ → ℕ} (Φ : WittJetPolynomials.FilteredRingGrading S) (k : ℤ) (m : ℕ) (l : κ) :
    WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1098 Φ (k • primeDef_202 p dep)) (-k) m (threeSiteGhzOrWittVar p dep S l) := by
  intro j _
  show (if h : j < dep l then (X (⟨(l, j), h⟩ : ConvexMeasureNs106 dep) : MvPolynomial (ConvexMeasureNs106 dep) S) else 0) ∈
    (mvpolyPolyDef_1098 Φ (k • primeDef_202 p dep)).F (-k * (p : ℤ) ^ j)
  split_ifs with h
  · exact witt_subspace_mem_lem_606 Φ k ⟨(l, j), h⟩
  · exact zero_mem _

end points

section h_step_hyp_60194
variable {ν κ : Type} [Fintype ν] [Fintype κ]

theorem sum_le_lem_904 {d : ν ⊕ κ →₀ ℕ} (h : (∃ k, d (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, d (.inl l)) :
    2 ≤ ∑ l, (d (.inl l) : ℤ) + 2 * ∑ k, (d (.inr k) : ℤ) ∧
      1 ≤ ∑ l, (d (.inl l) : ℤ) + ∑ k, (d (.inr k) : ℤ) := by
  have hA : 0 ≤ ∑ l, (d (.inl l) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  rcases h with ⟨k, hk⟩ | h
  · have h1 : (1 : ℤ) ≤ d (.inr k) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have h2 : (d (.inr k) : ℤ) ≤ ∑ k, (d (.inr k) : ℤ) :=
      Finset.single_le_sum (f := fun k => (d (.inr k) : ℤ)) (fun _ _ => Int.natCast_nonneg _)
        (Finset.mem_univ k)
    constructor <;> linarith
  · have h2 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
    constructor <;> linarith

theorem sum_le_lem_818 {d : ν ⊕ κ →₀ ℕ}
    (h : (∃ k, d (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, d (.inl l))
    (hl : ∃ l, d (.inl l) ≠ 0) : 2 ≤ ∑ l, (d (.inl l) : ℤ) + ∑ k, (d (.inr k) : ℤ) := by
  have hA : 0 ≤ ∑ l, (d (.inl l) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  obtain ⟨l, hl⟩ := hl
  have h1 : (1 : ℤ) ≤ d (.inl l) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl
  have h2 : (d (.inl l) : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) :=
    Finset.single_le_sum (f := fun l => (d (.inl l) : ℤ)) (fun _ _ => Int.natCast_nonneg _)
        (Finset.mem_univ l)
  rcases h with ⟨k, hk⟩ | h
  · have h3 : (1 : ℤ) ≤ d (.inr k) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have h4 : (d (.inr k) : ℤ) ≤ ∑ k, (d (.inr k) : ℤ) :=
      Finset.single_le_sum (f := fun k => (d (.inr k) : ℤ)) (fun _ _ => Int.natCast_nonneg _)
        (Finset.mem_univ k)
    linarith
  · have h3 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
    linarith

end h_step_hyp_60194

section iteration
variable {p : ℕ} [Fact p.Prime] {S ν κ : Type} [CommRing S]

def wittWittMvpolyDef_6 (m : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S))
    (η : ArtinGaloisNs1088 p ν (CoreArithmeticNs16 S fun _ : κ => m + 1)) (i : ν) : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1) :=
  eval₂ (WittVector.map C) (Sum.elim η (threeSiteGhzOrWittVar p _ S)) (N i)

theorem witt_subspace_prop_of_witt_mvpoly_lem_62 [Fintype ν] [Fintype κ] {Φ : WittJetPolynomials.FilteredRingGrading S} (hΦ : Monotone Φ.F) {m c : ℕ}
    {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)} (hN : ∀ i a, WittJetPolynomials.LinearRecurrenceNs54 Φ c m ((N i).coeff a))
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η : ArtinGaloisNs1088 p ν (CoreArithmeticNs16 S fun _ : κ => m + 1)}
    (hΨ : ∀ i, WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1098 Φ ((2 * c : ℤ) • primeDef_202 p fun _ : κ => m + 1)) (-c) m (η i))
    (hΓ : ∀ i, WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1098 (combinatoricsGraphDef_460 S) (primeDef_202 p fun _ : κ => m + 1)) (-1) m (η i))
    (i : ν) :
    WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1098 Φ ((2 * c : ℤ) • primeDef_202 p fun _ : κ => m + 1)) (-c) m
        (wittWittMvpolyDef_6 m N η i) ∧
      WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1098 (combinatoricsGraphDef_460 S) (primeDef_202 p fun _ : κ => m + 1)) (-1) m
          (wittWittMvpolyDef_6 m N η i) := by
  rw [wittWittMvpolyDef_6, eval₂_eq]
  constructor
  · have hz : ∀ v, WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1098 Φ ((2 * c : ℤ) • primeDef_202 p fun _ : κ => m + 1))
        (Sum.elim (fun _ : ν => -(c : ℤ)) (fun _ : κ => -(2 * c : ℤ)) v) m
            (Sum.elim η (threeSiteGhzOrWittVar p _ S) v) := by
      rintro (l | l)
      · exact hΨ l
      · exact witt_subspace_mem_lem_192 Φ (2 * c) m l
    refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun d hd => ?_
    refine ((witt_mvpoly_poly_prop_lem_2 Φ _ (hN i d)).mul (witt_subspace_eq_of_witt_lem_48 _ _ hz d)).mono (mono_prop_lem_14 hΦ _) ?_
    rw [sum_eq_lem_2478]
    have h2 := (sum_le_lem_904 (hsupp i d hd)).1
    nlinarith [mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg c)]
  · have hz : ∀ v, WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1098 (combinatoricsGraphDef_460 S) (primeDef_202 p fun _ : κ => m + 1))
        (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim η (threeSiteGhzOrWittVar p _ S) v) := by
      rintro (l | l)
      · exact hΓ l
      · simpa using witt_subspace_mem_lem_192 (combinatoricsGraphDef_460 S) 1 m l
    refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun d hd => ?_
    refine ((witt_mvpoly_poly_prop_lem_2 (combinatoricsGraphDef_460 S) _ (mvpoly_poly_eq_zero_of_witt_lem_2 (m := m) ((N i).coeff d))).mul
      (witt_subspace_eq_of_witt_lem_48 _ _ hz d)).mono (mono_prop_lem_14 mono_eq_lem_44 _) ?_
    rw [sum_eq_lem_2478]
    have h1 := (sum_le_lem_904 (hsupp i d hd)).2
    linarith

theorem witt_subspace_prop_of_witt_mvpoly_lem_48 [Fintype ν] [Fintype κ] {m : ℕ}
    {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)}
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η η' : ArtinGaloisNs1088 p ν (CoreArithmeticNs16 S fun _ : κ => m + 1)} {r : ℕ}
    (hη : ∀ i, WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1098 (combinatoricsGraphDef_460 S) (primeDef_202 p fun _ : κ => m + 1)) (-1) m (η i))
    (val_fld_128 : ∀ i, WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1098 (combinatoricsGraphDef_460 S) (primeDef_202 p fun _ : κ => m + 1)) (-1) m (η' i))
    (hd : ∀ i, WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1098 (combinatoricsGraphDef_460 S) (primeDef_202 p fun _ : κ => m + 1)) (-(r : ℤ) - 1) m
      (η i - η' i)) (i : ν) :
    WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1098 (combinatoricsGraphDef_460 S) (primeDef_202 p fun _ : κ => m + 1)) (-(r : ℤ) - 2) m
      (wittWittMvpolyDef_6 m N η i - wittWittMvpolyDef_6 m N η' i) := by
  rw [wittWittMvpolyDef_6, wittWittMvpolyDef_6, eval₂_eq, eval₂_eq, ← Finset.sum_sub_distrib]
  refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun d hd' => ?_
  rw [← mul_sub]
  by_cases hA : ∀ l, d (.inl l) = 0
  · have he : (∏ v ∈ d.support, Sum.elim η (threeSiteGhzOrWittVar p _ S) v ^ d v) =
        ∏ v ∈ d.support, Sum.elim η' (threeSiteGhzOrWittVar p _ S) v ^ d v := by
      refine Finset.prod_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_
      rcases v with l | l
      · exact absurd (hA l) (Finsupp.mem_support_iff.mp core_arithmetic_eq_lem_15176)
      · rfl
    rw [he, sub_self, mul_zero]
    exact WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem_20
  · push Not at hA
    have hz : ∀ ζ : ArtinGaloisNs1088 p ν (CoreArithmeticNs16 S fun _ : κ => m + 1),
        (∀ i, WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1098 (combinatoricsGraphDef_460 S) (primeDef_202 p fun _ : κ => m + 1)) (-1) m (ζ i)) →
        ∀ v, WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1098 (combinatoricsGraphDef_460 S) (primeDef_202 p fun _ : κ => m + 1))
          (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim ζ (threeSiteGhzOrWittVar p _ S) v) := by
      intro ζ hζ v
      rcases v with l | l
      · exact hζ l
      · simpa using witt_subspace_mem_lem_192 (combinatoricsGraphDef_460 S) 1 m l
    have h_step_hyp_42908 : ∀ v, WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1098 (combinatoricsGraphDef_460 S) (primeDef_202 p fun _ : κ => m + 1))
        (-(r : ℤ) + Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m
        (Sum.elim η (threeSiteGhzOrWittVar p _ S) v - Sum.elim η' (threeSiteGhzOrWittVar p _ S) v) := by
      rintro (l | l)
      · exact (hd l).core_arithmetic_eq_lem_216 (by simp only [Sum.elim_inl]; ring)
      · simp only [Sum.elim_inr, sub_self]
        exact WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem_20
    refine ((witt_mvpoly_poly_prop_lem_2 (combinatoricsGraphDef_460 S) _ (mvpoly_poly_eq_zero_of_witt_lem_2 (m := m) ((N i).coeff d))).mul
      (witt_subspace_eq_of_witt_lem_54 _ _ _ _ (hz η hη) (hz η' val_fld_128) h_step_hyp_42908 d)).mono (mono_prop_lem_14 mono_eq_lem_44 _) ?_
    rw [sum_eq_lem_2478]
    have h2 := sum_le_lem_818 (hsupp i d hd') hA
    linarith

end iteration

theorem witt_subspace_eq_lem_26 : ComplexAnalyticNs4 := by
  intro p _ S ν κ _ _ _ _ Φ m c t N hΦ hN hsupp
  have e : ∀ n, (wittWittMvpolyDef_6 m N)^[n + 1] 0 = wittWittMvpolyDef_6 m N ((wittWittMvpolyDef_6 m N)^[n] 0) :=
    fun n => Function.iterate_succ_apply' _ _ _
  have good : ∀ r i,
      WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1098 Φ ((2 * c : ℤ) • primeDef_202 p fun _ : κ => m + 1)) (-c) m
        ((wittWittMvpolyDef_6 m N)^[r] 0 i) ∧
      WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1098 (combinatoricsGraphDef_460 S) (primeDef_202 p fun _ : κ => m + 1)) (-1) m
        ((wittWittMvpolyDef_6 m N)^[r] 0 i) := by
    intro r
    induction r with
    | zero => intro i; exact ⟨WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem_20, WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem_20⟩
    | succ r ih =>
      intro i
      rw [e r]
      exact witt_subspace_prop_of_witt_mvpoly_lem_62 hΦ hN hsupp (fun i => (ih i).1) (fun i => (ih i).2) i
  have diff : ∀ r : ℕ, ∀ i, WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1098 (combinatoricsGraphDef_460 S) (primeDef_202 p fun _ : κ => m + 1))
      (-(r : ℤ) - 1) m
      ((wittWittMvpolyDef_6 m N)^[r + 1] 0 i - (wittWittMvpolyDef_6 m N)^[r] 0 i) := by
    intro r
    induction r with
    | zero => intro i; simpa using (good 1 i).2
    | succ r ih =>
      intro i
      have h := witt_subspace_prop_of_witt_mvpoly_lem_48 hsupp (fun i => (good (r + 1) i).2) (fun i => (good r i).2) ih i
      rw [← e (r + 1), ← e r] at h
      exact h.core_arithmetic_eq_lem_216 (by push_cast; ring)
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have matrix_linear_eq_lem_7668 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  refine ⟨(wittWittMvpolyDef_6 m N)^[t * p ^ m] 0, fun i j hj => ⟨?_, ?_, ?_⟩⟩
  · have h := coeff_iff_of_mvpoly_poly_lem.1 ((good (t * p ^ m) i).2 j hj)
    rw [IsSubmoduleAbsLePred4, mem_restrictSupport_iff]
    intro J matrix_eq_zero_lem_168
    rcases mono_iff_lem_4.1 (h J) with h0 | h0
    · show (p : ℝ) ^ j / (p : ℝ) ^ m ≤ deg_ne_lem p 1 J
      rw [witt_subspace_eq_of_prime_lem_130, div_le_div_iff_of_pos_right matrix_linear_eq_lem_7668]
      have h1 : (p : ℤ) ^ j ≤ primeDef_202 p (fun _ : κ => m + 1) J := by linarith
      exact_mod_cast h1
    · exact absurd h0 (mem_support_iff.mp matrix_eq_zero_lem_168)
  · intro J
    refine hΦ ?_ (coeff_iff_of_mvpoly_poly_lem.1 ((good (t * p ^ m) i).1 j hj) J)
    rw [AddMonoidHom.smul_apply, smul_eq_mul, sum_eq_lem_1474]
    have h0 : (0 : ℤ) ≤ c * p ^ j := by positivity
    linarith
  · have e' : eval₂ (WittVector.map C) (Sum.elim ((wittWittMvpolyDef_6 m N)^[t * p ^ m] 0)
        (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S)) (N i) = (wittWittMvpolyDef_6 m N)^[t * p ^ m + 1] 0 i := by
      rw [e]; rfl
    rw [e', ← neg_sub]
    have h := coeff_iff_of_mvpoly_poly_lem.1 ((diff (t * p ^ m) i).mvpoly_poly_eq_lem_14 j hj)
    rw [IsSubmoduleAbsLePred4, mem_restrictSupport_iff]
    intro J matrix_eq_zero_lem_168
    rcases mono_iff_lem_4.1 (h J) with h0 | h0
    · show (t : ℝ) ≤ deg_ne_lem p 1 J
      rw [witt_subspace_eq_of_prime_lem_130, le_div_iff₀ matrix_linear_eq_lem_7668]
      have h1 : (1 : ℤ) ≤ (p : ℤ) ^ j := one_le_pow₀ hp1
      have h2 : ((t * p ^ m : ℕ) : ℤ) + 1 ≤ (((t * p ^ m : ℕ) : ℤ) + 1) * (p : ℤ) ^ j :=
        le_mul_of_one_le_right (by positivity) h1
      have h3 : ((t * p ^ m : ℕ) : ℤ) ≤ primeDef_202 p (fun _ : κ => m + 1) J := by nlinarith
      push_cast at h3
      exact_mod_cast h3
    · exact absurd h0 (mem_support_iff.mp matrix_eq_zero_lem_168)

end Arithmetic2.V.WittSubspaceNs48
