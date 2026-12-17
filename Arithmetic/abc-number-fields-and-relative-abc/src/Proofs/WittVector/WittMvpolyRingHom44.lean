import Proofs.WittVector.WittMvpolyPoly72

section

noncomputable section
namespace aux_sym_5167.V.AuxNs272
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section h_step_6098
variable {σ S : Type} [CommRing S]

def auxDef_10656 (Φ : aux_sym_6310.aux_sym_6440 S) (w : (σ →₀ ℕ) →+ ℤ) : aux_sym_6310.aux_sym_6440 (MvPolynomial σ S) where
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

theorem aux_sym_665 {Φ : aux_sym_6310.aux_sym_6440 S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} {P : MvPolynomial σ S} :
    P ∈ (auxDef_10656 Φ w).F x ↔ ∀ J, P.coeff J ∈ Φ.F (x + w J) := Iff.rfl

theorem aux_mono_lem_61 {Φ : aux_sym_6310.aux_sym_6440 S} (hΦ : Monotone Φ.F) (w : (σ →₀ ℕ) →+ ℤ) :
    Monotone (auxDef_10656 Φ w).F := fun x y h P hP J =>
  hΦ (by linarith) ((aux_sym_665.1 hP) J)

variable (S) in
def auxDef_8996 : aux_sym_6310.aux_sym_6440 S where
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

theorem aux_sym_6596 {x : ℤ} {a : S} : a ∈ (auxDef_8996 S).F x ↔ 0 ≤ x ∨ a = 0 := by
  show a ∈ (if 0 ≤ x then ⊤ else ⊥ : AddSubgroup S) ↔ _
  split_ifs with h <;> simp [h]

theorem aux_mono_lem_47 : Monotone (auxDef_8996 S).F := fun x y h a ha => by
  rw [aux_sym_6596] at ha ⊢
  rcases ha with ha | ha
  · exact Or.inl (ha.trans h)
  · exact Or.inr ha

end h_step_6098

section aux_sym_10970
variable {p : ℕ} [Fact p.Prime] {σ R : Type} [CommRing R] {F : aux_sym_6310.aux_sym_6440 R} {m : ℕ}

theorem prod_of_witt_lem_2 (z : σ → WittVector p R) (γ : σ → ℤ) (hz : ∀ v, aux_sym_6310.aux_sym_3264 F (γ v) m (z v))
    (d : σ →₀ ℕ) : aux_sym_6310.aux_sym_3264 F (Finsupp.weight γ d) m (d.prod fun v e => z v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simpa using (aux_sym_6310.aux_sym_3264.aux_sym_62 : aux_sym_6310.aux_sym_3264 F 0 m (1 : WittVector p R))
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _), map_add,
          Finsupp.weight_single,
      nsmul_eq_mul]
    exact ((hz v).pow k).mul ih

theorem of_witt_lem_19 {z z' : WittVector p R} {γ δ : ℤ} (hz : aux_sym_6310.aux_sym_3264 F γ m z)
    (hz' : aux_sym_6310.aux_sym_3264 F γ m z') (hd : aux_sym_6310.aux_sym_3264 F (δ + γ) m (z - z')) (k : ℕ) :
    aux_sym_6310.aux_sym_3264 F (δ + k * γ) m (z ^ k - z' ^ k) := by
  rcases k with _ | k
  · simp only [pow_zero, sub_self]; exact aux_sym_6310.aux_sym_3264.aux_sym_256
  rw [← geom_sum₂_mul]
  refine ((aux_sym_6310.aux_sym_3264.aux_sym_39 (γ := k * γ) fun i hi => ?_).mul hd).aux_lem_439 (by push_cast; ring)
  have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine ((hz.pow i).mul (hz'.pow (k + 1 - 1 - i))).aux_lem_439 ?_
  rw [Nat.add_sub_cancel, Nat.cast_sub hi]; ring

theorem finsupp_prod_of_witt_lem (z z' : σ → WittVector p R) (γ : σ → ℤ) (δ : ℤ)
    (hz : ∀ v, aux_sym_6310.aux_sym_3264 F (γ v) m (z v)) (hz' : ∀ v, aux_sym_6310.aux_sym_3264 F (γ v) m (z' v))
    (hd : ∀ v, aux_sym_6310.aux_sym_3264 F (δ + γ v) m (z v - z' v)) (d : σ →₀ ℕ) :
    aux_sym_6310.aux_sym_3264 F (δ + Finsupp.weight γ d) m
        ((d.prod fun v e => z v ^ e) - d.prod fun v e => z' v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simp only [Finsupp.prod_zero_index, sub_self]; exact aux_sym_6310.aux_sym_3264.aux_sym_256
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _),
      Finsupp.prod_single_index (h := fun v e => z' v ^ e) (pow_zero _), map_add,
      Finsupp.weight_single, nsmul_eq_mul,
      show ∀ a a' c c' : WittVector p R, a * c - a' * c' = a * (c - c') + (a - a') * c' from
        fun _ _ _ _ => by ring]
    exact ((((hz v).pow k).mul ih).aux_lem_439 (by ring)).add
      (((of_witt_lem_19 (hz v) (hz' v) (hd v) k).mul (prod_of_witt_lem_2 z' γ hz' b)).aux_lem_439 (by ring))

end aux_sym_10970

section weights
variable {κ : Type} {dep : κ → ℕ}

def aux_sym_8158 (p : ℕ) (dep : κ → ℕ) : aux_sym_87 dep →+ ℤ :=
  Finsupp.weight fun v : aux_sym_384 dep => (p : ℤ) ^ v.1.2

theorem sum_eq_lem_506 (p : ℕ) [Fintype κ] [DecidableEq κ] (J : aux_sym_87 dep) :
    aux_sym_8158 p dep J = ∑ l, (aux_sym_8248 p J l : ℤ) := by
  induction J using Finsupp.induction_linear with
  | zero => simp [aux_sym_8248]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [aux_sym_8248, map_add, Nat.cast_add]
  | single v k =>
    rw [aux_sym_8158, Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [aux_sym_8248, Finsupp.weight_single]
    · intro l _ hl
      simp [aux_sym_8248, Finsupp.weight_single, Ne.symm hl]
    · simp

theorem eq_of_prime_lem_132 {p : ℕ} [Fact p.Prime] [Fintype κ] [DecidableEq κ] {m : ℕ}
    (J : aux_sym_87 fun _ : κ => m + 1) : aux_sym_377 p 1 J = (aux_sym_8158 p _ J : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [sum_eq_lem_677, sum_eq_lem_506]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.one_apply, one_mul]
  rw [pow_succ, mul_div_mul_right _ _ hp]

theorem finsupp_sum_lem_10 {ν : Type} [Fintype ν] [Fintype κ] (a b : ℤ) (d : ν ⊕ κ →₀ ℕ) :
    Finsupp.weight (Sum.elim (fun _ : ν => a) fun _ : κ => b) d =
      a * ∑ l, (d (.inl l) : ℤ) + b * ∑ k, (d (.inr k) : ℤ) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, nsmul_eq_mul, mul_comm]

end weights

section points
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem witt_ring_hom_lem_16 {σ : Type} (Φ : aux_sym_6310.aux_sym_6440 S) (w : (σ →₀ ℕ) →+ ℤ) {γ : ℤ} {m : ℕ}
    {a : WittVector p S}
    (ha : aux_sym_6310.aux_sym_3264 Φ γ m a) :
    aux_sym_6310.aux_sym_3264 (auxDef_10656 Φ w) γ m (WittVector.map (C : S →+* MvPolynomial σ S) a) := by
  classical
  intro j hj
  rw [WittVector.map_coeff, aux_sym_665]
  intro J
  rw [coeff_C]
  split_ifs with aux_sym_5952
  · subst aux_sym_5952; simpa using ha j hj
  · exact zero_mem _

omit [Fact p.Prime] in
theorem of_witt_lem_30 {m : ℕ} (a : WittVector p S) : aux_sym_6310.aux_sym_3264 (auxDef_8996 S) 0 m a := fun j _ => by
  rw [aux_sym_6596]; left; simp

omit [Fact p.Prime] in
theorem aux_mem_lem_874 {σ : Type} {Φ : aux_sym_6310.aux_sym_6440 S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} (v : σ)
    (h1 : x + w (Finsupp.single v 1) = 0) : (X v : MvPolynomial σ S) ∈ (auxDef_10656 Φ w).F x := by
  classical
  rw [aux_sym_665]
  intro J
  rw [coeff_X]
  split_ifs with aux_sym_5952
  · subst aux_sym_5952; rw [h1]; exact Φ.one
  · exact zero_mem _

omit [Fact p.Prime] in
theorem aux_mem_lem_2548 {κ : Type} {dep : κ → ℕ} (Φ : aux_sym_6310.aux_sym_6440 S) (k : ℤ) (v : aux_sym_384 dep) :
    (X v : AuxStruct4 S dep) ∈ (auxDef_10656 Φ (k • aux_sym_8158 p dep)).F (-k * (p : ℤ) ^ v.1.2) :=
  aux_mem_lem_874 v (by simp [aux_sym_8158, Finsupp.weight_single])

omit [Fact p.Prime] in
theorem aux_lem_10328 {κ : Type} {dep : κ → ℕ} (Φ : aux_sym_6310.aux_sym_6440 S) (k : ℤ) (m : ℕ) (l : κ) :
    aux_sym_6310.aux_sym_3264 (auxDef_10656 Φ (k • aux_sym_8158 p dep)) (-k) m (aux_sym_3790 p dep S l) := by
  intro j _
  show (if h : j < dep l then (X (⟨(l, j), h⟩ : aux_sym_384 dep) : MvPolynomial (aux_sym_384 dep) S) else 0) ∈
    (auxDef_10656 Φ (k • aux_sym_8158 p dep)).F (-k * (p : ℤ) ^ j)
  split_ifs with h
  · exact aux_mem_lem_2548 Φ k ⟨(l, j), h⟩
  · exact zero_mem _

end points

section h_step_53283
variable {ν κ : Type} [Fintype ν] [Fintype κ]

theorem sum_le_lem_266 {d : ν ⊕ κ →₀ ℕ} (h : (∃ k, d (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, d (.inl l)) :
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

theorem sum_le_lem_243 {d : ν ⊕ κ →₀ ℕ}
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

end h_step_53283

section iteration
variable {p : ℕ} [Fact p.Prime] {S ν κ : Type} [CommRing S]

def wittMvpolyEvalDef_3 (m : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S))
    (η : aux_sym_3628 p ν (AuxStruct4 S fun _ : κ => m + 1)) (i : ν) : WittVector p (AuxStruct4 S fun _ : κ => m + 1) :=
  eval₂ (WittVector.map C) (Sum.elim η (aux_sym_3790 p _ S)) (N i)

theorem of_witt_mvpoly_lem_16 [Fintype ν] [Fintype κ] {Φ : aux_sym_6310.aux_sym_6440 S} (hΦ : Monotone Φ.F) {m c : ℕ}
    {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)} (hN : ∀ i a, aux_sym_6310.aux_sym_3264 Φ c m ((N i).coeff a))
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η : aux_sym_3628 p ν (AuxStruct4 S fun _ : κ => m + 1)}
    (hΨ : ∀ i, aux_sym_6310.aux_sym_3264 (auxDef_10656 Φ ((2 * c : ℤ) • aux_sym_8158 p fun _ : κ => m + 1)) (-c) m (η i))
    (hΓ : ∀ i, aux_sym_6310.aux_sym_3264 (auxDef_10656 (auxDef_8996 S) (aux_sym_8158 p fun _ : κ => m + 1)) (-1) m (η i))
    (i : ν) :
    aux_sym_6310.aux_sym_3264 (auxDef_10656 Φ ((2 * c : ℤ) • aux_sym_8158 p fun _ : κ => m + 1)) (-c) m
        (wittMvpolyEvalDef_3 m N η i) ∧
      aux_sym_6310.aux_sym_3264 (auxDef_10656 (auxDef_8996 S) (aux_sym_8158 p fun _ : κ => m + 1)) (-1) m
          (wittMvpolyEvalDef_3 m N η i) := by
  rw [wittMvpolyEvalDef_3, eval₂_eq]
  constructor
  · have hz : ∀ v, aux_sym_6310.aux_sym_3264 (auxDef_10656 Φ ((2 * c : ℤ) • aux_sym_8158 p fun _ : κ => m + 1))
        (Sum.elim (fun _ : ν => -(c : ℤ)) (fun _ : κ => -(2 * c : ℤ)) v) m
            (Sum.elim η (aux_sym_3790 p _ S) v) := by
      rintro (l | l)
      · exact hΨ l
      · exact aux_lem_10328 Φ (2 * c) m l
    refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun d hd => ?_
    refine ((witt_ring_hom_lem_16 Φ _ (hN i d)).mul (prod_of_witt_lem_2 _ _ hz d)).mono (aux_mono_lem_61 hΦ _) ?_
    rw [finsupp_sum_lem_10]
    have h2 := (sum_le_lem_266 (hsupp i d hd)).1
    nlinarith [mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg c)]
  · have hz : ∀ v, aux_sym_6310.aux_sym_3264 (auxDef_10656 (auxDef_8996 S) (aux_sym_8158 p fun _ : κ => m + 1))
        (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim η (aux_sym_3790 p _ S) v) := by
      rintro (l | l)
      · exact hΓ l
      · simpa using aux_lem_10328 (auxDef_8996 S) 1 m l
    refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun d hd => ?_
    refine ((witt_ring_hom_lem_16 (auxDef_8996 S) _ (of_witt_lem_30 (m := m) ((N i).coeff d))).mul
      (prod_of_witt_lem_2 _ _ hz d)).mono (aux_mono_lem_61 aux_mono_lem_47 _) ?_
    rw [finsupp_sum_lem_10]
    have h1 := (sum_le_lem_266 (hsupp i d hd)).2
    linarith

theorem of_witt_mvpoly_lem_14 [Fintype ν] [Fintype κ] {m : ℕ}
    {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)}
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η η' : aux_sym_3628 p ν (AuxStruct4 S fun _ : κ => m + 1)} {r : ℕ}
    (hη : ∀ i, aux_sym_6310.aux_sym_3264 (auxDef_10656 (auxDef_8996 S) (aux_sym_8158 p fun _ : κ => m + 1)) (-1) m (η i))
    (aux_sym_600 : ∀ i, aux_sym_6310.aux_sym_3264 (auxDef_10656 (auxDef_8996 S) (aux_sym_8158 p fun _ : κ => m + 1)) (-1) m (η' i))
    (hd : ∀ i, aux_sym_6310.aux_sym_3264 (auxDef_10656 (auxDef_8996 S) (aux_sym_8158 p fun _ : κ => m + 1)) (-(r : ℤ) - 1) m
      (η i - η' i)) (i : ν) :
    aux_sym_6310.aux_sym_3264 (auxDef_10656 (auxDef_8996 S) (aux_sym_8158 p fun _ : κ => m + 1)) (-(r : ℤ) - 2) m
      (wittMvpolyEvalDef_3 m N η i - wittMvpolyEvalDef_3 m N η' i) := by
  rw [wittMvpolyEvalDef_3, wittMvpolyEvalDef_3, eval₂_eq, eval₂_eq, ← Finset.sum_sub_distrib]
  refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun d hd' => ?_
  rw [← mul_sub]
  by_cases hA : ∀ l, d (.inl l) = 0
  · have he : (∏ v ∈ d.support, Sum.elim η (aux_sym_3790 p _ S) v ^ d v) =
        ∏ v ∈ d.support, Sum.elim η' (aux_sym_3790 p _ S) v ^ d v := by
      refine Finset.prod_congr rfl fun v aux_sym_6589 => ?_
      rcases v with l | l
      · exact absurd (hA l) (Finsupp.mem_support_iff.mp aux_sym_6589)
      · rfl
    rw [he, sub_self, mul_zero]
    exact aux_sym_6310.aux_sym_3264.aux_sym_256
  · push Not at hA
    have hz : ∀ ζ : aux_sym_3628 p ν (AuxStruct4 S fun _ : κ => m + 1),
        (∀ i, aux_sym_6310.aux_sym_3264 (auxDef_10656 (auxDef_8996 S) (aux_sym_8158 p fun _ : κ => m + 1)) (-1) m (ζ i)) →
        ∀ v, aux_sym_6310.aux_sym_3264 (auxDef_10656 (auxDef_8996 S) (aux_sym_8158 p fun _ : κ => m + 1))
          (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim ζ (aux_sym_3790 p _ S) v) := by
      intro ζ hζ v
      rcases v with l | l
      · exact hζ l
      · simpa using aux_lem_10328 (auxDef_8996 S) 1 m l
    have h_step_37899 : ∀ v, aux_sym_6310.aux_sym_3264 (auxDef_10656 (auxDef_8996 S) (aux_sym_8158 p fun _ : κ => m + 1))
        (-(r : ℤ) + Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m
        (Sum.elim η (aux_sym_3790 p _ S) v - Sum.elim η' (aux_sym_3790 p _ S) v) := by
      rintro (l | l)
      · exact (hd l).aux_lem_439 (by simp only [Sum.elim_inl]; ring)
      · simp only [Sum.elim_inr, sub_self]
        exact aux_sym_6310.aux_sym_3264.aux_sym_256
    refine ((witt_ring_hom_lem_16 (auxDef_8996 S) _ (of_witt_lem_30 (m := m) ((N i).coeff d))).mul
      (finsupp_prod_of_witt_lem _ _ _ _ (hz η hη) (hz η' aux_sym_600) h_step_37899 d)).mono (aux_mono_lem_61 aux_mono_lem_47 _) ?_
    rw [finsupp_sum_lem_10]
    have h2 := sum_le_lem_243 (hsupp i d hd') hA
    linarith

end iteration

theorem aux_lem_354 : AuxNs229 := by
  intro p _ S ν κ _ _ _ _ Φ m c t N hΦ hN hsupp
  have e : ∀ n, (wittMvpolyEvalDef_3 m N)^[n + 1] 0 = wittMvpolyEvalDef_3 m N ((wittMvpolyEvalDef_3 m N)^[n] 0) :=
    fun n => Function.iterate_succ_apply' _ _ _
  have good : ∀ r i,
      aux_sym_6310.aux_sym_3264 (auxDef_10656 Φ ((2 * c : ℤ) • aux_sym_8158 p fun _ : κ => m + 1)) (-c) m
        ((wittMvpolyEvalDef_3 m N)^[r] 0 i) ∧
      aux_sym_6310.aux_sym_3264 (auxDef_10656 (auxDef_8996 S) (aux_sym_8158 p fun _ : κ => m + 1)) (-1) m
        ((wittMvpolyEvalDef_3 m N)^[r] 0 i) := by
    intro r
    induction r with
    | zero => intro i; exact ⟨aux_sym_6310.aux_sym_3264.aux_sym_256, aux_sym_6310.aux_sym_3264.aux_sym_256⟩
    | succ r ih =>
      intro i
      rw [e r]
      exact of_witt_mvpoly_lem_16 hΦ hN hsupp (fun i => (ih i).1) (fun i => (ih i).2) i
  have diff : ∀ r : ℕ, ∀ i, aux_sym_6310.aux_sym_3264 (auxDef_10656 (auxDef_8996 S) (aux_sym_8158 p fun _ : κ => m + 1))
      (-(r : ℤ) - 1) m
      ((wittMvpolyEvalDef_3 m N)^[r + 1] 0 i - (wittMvpolyEvalDef_3 m N)^[r] 0 i) := by
    intro r
    induction r with
    | zero => intro i; simpa using (good 1 i).2
    | succ r ih =>
      intro i
      have h := of_witt_mvpoly_lem_14 hsupp (fun i => (good (r + 1) i).2) (fun i => (good r i).2) ih i
      rw [← e (r + 1), ← e r] at h
      exact h.aux_lem_439 (by push_cast; ring)
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have aux_sym_6094 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  refine ⟨(wittMvpolyEvalDef_3 m N)^[t * p ^ m] 0, fun i j hj => ⟨?_, ?_, ?_⟩⟩
  · have h := aux_sym_665.1 ((good (t * p ^ m) i).2 j hj)
    rw [submoduleDef_52, mem_restrictSupport_iff]
    intro J aux_sym_5952
    rcases aux_sym_6596.1 (h J) with h0 | h0
    · show (p : ℝ) ^ j / (p : ℝ) ^ m ≤ aux_sym_377 p 1 J
      rw [eq_of_prime_lem_132, div_le_div_iff_of_pos_right aux_sym_6094]
      have h1 : (p : ℤ) ^ j ≤ aux_sym_8158 p (fun _ : κ => m + 1) J := by linarith
      exact_mod_cast h1
    · exact absurd h0 (mem_support_iff.mp aux_sym_5952)
  · intro J
    refine hΦ ?_ (aux_sym_665.1 ((good (t * p ^ m) i).1 j hj) J)
    rw [AddMonoidHom.smul_apply, smul_eq_mul, sum_eq_lem_506]
    have h0 : (0 : ℤ) ≤ c * p ^ j := by positivity
    linarith
  · have e' : eval₂ (WittVector.map C) (Sum.elim ((wittMvpolyEvalDef_3 m N)^[t * p ^ m] 0)
        (aux_sym_3790 p (fun _ : κ => m + 1) S)) (N i) = (wittMvpolyEvalDef_3 m N)^[t * p ^ m + 1] 0 i := by
      rw [e]; rfl
    rw [e', ← neg_sub]
    have h := aux_sym_665.1 ((diff (t * p ^ m) i).aux_sym_191 j hj)
    rw [submoduleDef_52, mem_restrictSupport_iff]
    intro J aux_sym_5952
    rcases aux_sym_6596.1 (h J) with h0 | h0
    · show (t : ℝ) ≤ aux_sym_377 p 1 J
      rw [eq_of_prime_lem_132, le_div_iff₀ aux_sym_6094]
      have h1 : (1 : ℤ) ≤ (p : ℤ) ^ j := one_le_pow₀ hp1
      have h2 : ((t * p ^ m : ℕ) : ℤ) + 1 ≤ (((t * p ^ m : ℕ) : ℤ) + 1) * (p : ℤ) ^ j :=
        le_mul_of_one_le_right (by positivity) h1
      have h3 : ((t * p ^ m : ℕ) : ℤ) ≤ aux_sym_8158 p (fun _ : κ => m + 1) J := by nlinarith
      push_cast at h3
      exact_mod_cast h3
    · exact absurd h0 (mem_support_iff.mp aux_sym_5952)

end aux_sym_5167.V.AuxNs272
