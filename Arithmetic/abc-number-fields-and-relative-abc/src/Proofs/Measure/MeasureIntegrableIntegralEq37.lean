import Proofs.NumberField.NumberFieldMatrixFinrank41

section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_10020

namespace AuxNs2781

private theorem integral_indicator_eq_lem_5 {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') :
    ∫ t, (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t = min c c' := by
  have h : (fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t) =
      (Set.Ioc 0 c ∩ Set.Ioc 0 c').indicator 1 := by
    rw [Set.inter_indicator_one]; rfl
  rw [h, integral_indicator_one (measurableSet_Ioc.inter measurableSet_Ioc), Set.Ioc_inter_Ioc,
      measureReal_def,
    Real.volume_Ioc, max_self, sub_zero, ENNReal.toReal_ofReal (le_min hc hc')]

private theorem integrable_indicator_lem_7 (c c' : ℝ) :
    Integrable fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t := by
  have h : (fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t) =
      (Set.Ioc 0 c ∩ Set.Ioc 0 c').indicator 1 := by
    rw [Set.inter_indicator_one]; rfl
  rw [h, integrable_indicator_iff (measurableSet_Ioc.inter measurableSet_Ioc)]
  exact integrableOn_const (by rw [Set.Ioc_inter_Ioc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

private theorem sum_le_of_finset_lem_10 {α : Type*} (s : Finset α) (u c : α → ℝ) (hc : ∀ k, 0 ≤ c k) :
    0 ≤ ∑ k ∈ s, ∑ l ∈ s, u k * u l * min (c k) (c l) := by
  let f : α → ℝ → ℝ := fun k => (Set.Ioc 0 (c k)).indicator 1
  calc (0 : ℝ) ≤ ∫ t, (∑ k ∈ s, u k * f k t) * (∑ l ∈ s, u l * f l t) :=
        integral_nonneg fun t => mul_self_nonneg _
    _ = ∑ k ∈ s, ∑ l ∈ s, u k * u l * min (c k) (c l) := by
      simp_rw [Finset.sum_mul_sum]
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
        ((integrable_indicator_lem_7 (c k) (c l)).const_mul (u k * u l)).congr
            (Filter.Eventually.of_forall fun t => by
          simp only [f]; ring)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun l _ =>
        ((integrable_indicator_lem_7 (c k) (c l)).const_mul (u k * u l)).congr
            (Filter.Eventually.of_forall fun t => by
          simp only [f]; ring)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← integral_indicator_eq_lem_5 (hc k) (hc l), ← integral_const_mul]
      congr 1; ext t; simp only [f]; ring

private theorem option_lem_14 (a b : ℕ → ℝ) (n m : ℕ) (ha : ∀ j, a j ≤ 1) (hb : ∀ i, b i ≤ 1)
    (t : ℝ) :
    let u : Option (ℕ ⊕ ℕ) → ℝ := fun k =>
        k.elim (-(∑ j ∈ Finset.range n, a j + t * ∑ i ∈ Finset.range m, b i))
      (Sum.elim (fun _ => 1) fun _ => t)
    let c : Option (ℕ ⊕ ℕ) → ℝ := fun k => k.elim 1 (Sum.elim a b)
    ∑ k ∈ ((Finset.range n).disjSum (Finset.range m)).insertNone,
      ∑ l ∈ ((Finset.range n).disjSum (Finset.range m)).insertNone, u k * u l * min (c k) (c l) =
    (∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n,
        min (a j) (a j') - (∑ j ∈ Finset.range n, a j) ^ 2) +
      2 * t * (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
        (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i) +
      t ^ 2 * (∑ i ∈ Finset.range m, ∑ i' ∈ Finset.range m,
          min (b i) (b i') - (∑ i ∈ Finset.range m, b i) ^ 2) := by
  intro u c
  have ha' : ∀ j, min 1 (a j) = a j := fun j => min_eq_right (ha j)
  have ha'' : ∀ j, min (a j) 1 = a j := fun j => min_eq_left (ha j)
  have hb' : ∀ j, min 1 (b j) = b j := fun j => min_eq_right (hb j)
  have h_step_30975 : ∀ j, min (b j) 1 = b j := fun j => min_eq_left (hb j)
  have comm : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, min (b i) (a j) =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) := by
    rw [Finset.sum_comm]; simp_rw [min_comm]
  simp only [Finset.sum_insertNone, Finset.sum_disjSum, u, c, Option.elim, Sum.elim_inl,
      Sum.elim_inr, ha', ha'', hb',
    h_step_30975, min_self, mul_one, one_mul]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, comm]
  ring

private theorem finset_sum_le_lem_87 (a b : ℕ → ℝ) (n m : ℕ) (ha0 : ∀ j, 0 ≤ a j) (ha : ∀ j, a j ≤ 1)
    (aux_sym_989 : ∀ i, 0 ≤ b i)
    (hb : ∀ i, b i ≤ 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hvx : x ^ 2 = ∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n,
        min (a j) (a j') - (∑ j ∈ Finset.range n, a j) ^ 2)
    (hvy : y ^ 2 = ∑ i ∈ Finset.range m, ∑ i' ∈ Finset.range m,
        min (b i) (b i') - (∑ i ∈ Finset.range m, b i) ^ 2) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
      (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i ≤ x * y := by
  set C := ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
      (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i
  have aux_sym_1413 : ∀ t : ℝ, 0 ≤ y ^ 2 * (t * t) + 2 * C * t + x ^ 2 := fun t => by
    have h := sum_le_of_finset_lem_10 ((Finset.range n).disjSum (Finset.range m)).insertNone
      (fun k => k.elim (-(∑ j ∈ Finset.range n, a j + t * ∑ i ∈ Finset.range m, b i))
        (Sum.elim (fun _ => 1) fun _ => t)) (fun k => k.elim 1 (Sum.elim a b))
      (fun k => by rcases k with _ | k | k <;> simp [ha0, aux_sym_989])
    rw [option_lem_14 a b n m ha hb t, ← hvx, ← hvy] at h
    linarith
  have d := discrim_le_zero aux_sym_1413
  rw [discrim] at d
  nlinarith [mul_nonneg hx hy]

private theorem finset_sum_mem_lem_12 {a : ℕ → ℝ} (ha : Monotone a) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n, min (a j) (a j') =
      ∑ j ∈ Finset.range n, (2 * ((n : ℝ) - j) - 1) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have left : ∑ j ∈ Finset.range n, min (a j) (a n) = ∑ j ∈ Finset.range n, a j :=
      Finset.sum_congr rfl fun j hj => min_eq_left (ha (Finset.mem_range.1 hj).le)
    have right : ∑ j ∈ Finset.range n, min (a n) (a j) = ∑ j ∈ Finset.range n, a j :=
      Finset.sum_congr rfl fun j hj => min_eq_right (ha (Finset.mem_range.1 hj).le)
    have shift : ∑ j ∈ Finset.range n, (2 * (((n + 1 : ℕ) : ℝ) - j) - 1) * a j =
        ∑ j ∈ Finset.range n, (2 * ((n : ℝ) - j) - 1) * a j + 2 * ∑ j ∈ Finset.range n, a j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, left, right, ih, min_self, shift]
    push_cast
    ring

private theorem aux_eq_lem_6266 (p q : ℝ) : max (p - q) 0 = p - min p q := by
  rcases le_total p q with h | h
  · rw [max_eq_right (sub_nonpos.2 h), min_eq_left h, sub_self]
  · rw [max_eq_left (sub_nonneg.2 h), min_eq_right h]

variable {A : AuxStruct6}

private theorem aux_le_lem_5396 (y : A.M.F) (s : ℝ) : 0 ≤ aux_sym_3844.aux_sym_6360 (y.step s) ∧
    aux_sym_3844.aux_sym_6360 (y.step s) ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, (aux_sym_3844.aux_sym_4351.monotone le_top).trans_eq ?_⟩
  rw [aux_sym_3844.aux_eq_lem_930, A.aux_sym_127]
  simp

private theorem aux_mono_lem_139 (y : A.M.F) (R : ℕ) : Monotone fun j : ℕ =>
    aux_sym_3844.aux_sym_6360 (y.step ((R : ℝ) - j)) :=
  fun _ _ h => aux_sym_3844.aux_sym_4351.monotone (y.anti (by gcongr))

private theorem finset_sum_eq_lem_11 {y : A.M.F} {R : ℕ} (hy : aux_sym_10033.AuxNs2652 y R) :
    aux_sym_2804 y.aux_sym_2728 ^ 2 = ∑ j ∈ Finset.range (2 * R), ∑ j' ∈ Finset.range (2 * R),
            min (aux_sym_3844.aux_sym_6360 (y.step ((R : ℝ) - j))) (aux_sym_3844.aux_sym_6360 (y.step ((R : ℝ) - j'))) -
      (∑ j ∈ Finset.range (2 * R), aux_sym_3844.aux_sym_6360 (y.step ((R : ℝ) - j))) ^ 2 := by
  have mean := hy.aux_sym_5814
  have norm := hy.aux_sym_9005
  rw [A.aux_sym_127] at mean norm
  have coeff : ∑ j ∈ Finset.range (2 * R),
      (2 * (((2 * R : ℕ) : ℝ) - j) - 1) * aux_sym_3844.aux_sym_6360 (y.step ((R : ℝ) - j)) =
      ∑ j ∈ Finset.range (2 * R), (2 * ((R : ℝ) - j) - 1) * aux_sym_3844.aux_sym_6360 (y.step ((R : ℝ) - j)) +
        2 * R * ∑ j ∈ Finset.range (2 * R), aux_sym_3844.aux_sym_6360 (y.step ((R : ℝ) - j)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [aux_sym_6440.aux_eq_lem_10909 (show aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 from A.aux_sym_127),
      finset_sum_mem_lem_12 (aux_mono_lem_139 y R),
    coeff, ← mean, norm]
  ring

end AuxNs2781

open AuxNs2781 in
theorem aux_lem_30175 : AuxNs2781 := by
  intro A y z R' R hy hz
  have my := hy.aux_sym_5814
  have aux_sym_7331 := hz.aux_sym_5814
  rw [A.aux_sym_127, mul_one] at my aux_sym_7331
  have aux_sym_5928 := finset_sum_le_lem_87 (fun j => aux_sym_3844.aux_sym_6360 (y.step ((R' : ℝ) - j)))
      (fun i => aux_sym_3844.aux_sym_6360 (z.step ((R : ℝ) - i)))
    (2 * R') (2 * R) (fun j => (aux_le_lem_5396 y _).1) (fun j => (aux_le_lem_5396 y _).2)
        (fun i => (aux_le_lem_5396 z _).1)
    (fun i => (aux_le_lem_5396 z _).2) (aux_sym_6881 y.aux_sym_2728) (aux_sym_6881 z.aux_sym_2728) (finset_sum_eq_lem_11 hy)
        (finset_sum_eq_lem_11 hz)
  simp only [aux_eq_lem_6266, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  rw [← my, ← aux_sym_7331] at aux_sym_5928
  rw [← Finset.mul_sum, ← my]
  push_cast
  linarith [aux_sym_5928]

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

open scoped ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 NumberField

private abbrev aux_decl_414 {R : Type} (c : R) : Matrix Unit Unit R := Matrix.of fun _ _ => c

private theorem aux_lem_31078 {R : Type} [CommRing R] (a b : R) : aux_decl_414 (a * b) =
    aux_decl_414 a * aux_decl_414 b := by
  ext i j
  simp [Matrix.mul_apply]

private theorem aux_lem_26658 {R : Type} [CommRing R] (a b : R) : aux_decl_414 (a + b) =
    aux_decl_414 a + aux_decl_414 b := by
  ext i j
  simp

private theorem le_of_matrix_lem_63 (A : AuxStruct6) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι A.AuxStruct4)
    {S S' : (A.aux_sym_68 ℓ).T.toAuxStruct26.Sub ι} (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem aux_le_lem_3428 (A : AuxStruct6) (ℓ : Nat.Primes) (c : A.AuxStruct4) (U : A.M.Sub Unit) :
    A.B.op ℓ (aux_decl_414 c) (A.B.aux_sym_2528 ℓ U) ≤ A.B.aux_sym_2528 ℓ U := by
  refine (A.B.matrix_fld_13 ℓ _ U).trans ((A.B.aux_sym_2528 ℓ).mono ?_)
  have e : aux_sym_137 (aux_decl_414 c) = ((c : A.F)) • (1 : Matrix Unit Unit A.F) := by
    ext i j
    simp
  rw [e]
  exact (AuxStruct26.Sub.aux_le_lem_6595 _ _ U).trans (AuxStruct26.Sub.aux_lem_78 U).le

private theorem aux_lem_20381 (A : AuxStruct6) (ℓ : Nat.Primes) : A.B.aux_sym_2528 ℓ (⊤ : A.M.Sub Unit) =
    (A.aux_sym_68 ℓ).T.o := by
  rw [A.B.fld_2772]
  exact (A.aux_sym_68 ℓ).aux_eq_lem_9487

private theorem aux_le_lem_3776 (A : AuxStruct6) (ℓ : Nat.Primes) (U : A.M.Sub Unit) : A.B.aux_sym_2528 ℓ U ≤
    (A.aux_sym_68 ℓ).T.o := by
  rw [← aux_lem_20381 A ℓ]
  exact (A.B.aux_sym_2528 ℓ).mono le_top

private theorem aux_le_lem_8028 (A : AuxStruct6) (ℓ : Nat.Primes) (c : A.AuxStruct4) :
    A.B.op ℓ (aux_decl_414 c) (A.aux_sym_68 ℓ).T.o ≤ (A.aux_sym_68 ℓ).T.o := by
  rw [← aux_lem_20381 A ℓ]
  exact aux_le_lem_3428 A ℓ c ⊤

private theorem aux_eq_lem_6807 (A : AuxStruct6) (ℓ : Nat.Primes) (m : ℕ) (hm : ¬ (ℓ : ℕ) ∣ m)
    (U : A.M.Sub Unit) :
    A.B.op ℓ (aux_decl_414 (m : A.AuxStruct4)) (A.B.aux_sym_2528 ℓ U) = A.B.aux_sym_2528 ℓ U := by
  have e : aux_decl_414 (m : A.AuxStruct4) = aux_sym_9362 A.AuxStruct4 ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext ⟨⟩ ⟨⟩
    simp [Matrix.natCast_apply]
  have hC : A.B.aux_sym_2528 ℓ U ∈ (A.aux_sym_68 ℓ).T.C Unit := (A.B.fld_288 ℓ U).1.1
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by rw [Int.natCast_eq_zero.1 h]; exact dvd_zero _)
  have aux_sym_6589 : padicValInt ℓ (m : ℤ) = 0 := by
    refine padicValInt.eq_zero_of_not_dvd ?_
    exact_mod_cast hm
  rw [e, A.B.matrix_fld_17, A.B.aux_sym_3447 ℓ _ hC _ hm0, aux_sym_6589, Nat.cast_zero]
  exact aux_sym_223.aux_eq_lem_845 hC

private theorem aux_le_lem_5362 (A : AuxStruct6) (ℓ : Nat.Primes) (c : A.AuxStruct4) {S : (A.aux_sym_68 ℓ).T.toAuxStruct26.Sub Unit}
    (h : S ≤ (A.aux_sym_68 ℓ).T.o) : A.B.op ℓ (aux_decl_414 c) S ≤ A.B.op ℓ (aux_decl_414 c) (A.aux_sym_68 ℓ).T.o :=
  le_of_matrix_lem_63 A ℓ _ h

private theorem aux_le_lem_8957 (A : AuxStruct6) (ℓ : Nat.Primes) (α β : A.AuxStruct4) (hαβ : auxDef_10032 ℓ α β)
    (Y Z : (A.aux_sym_68 ℓ).T.toAuxStruct26.Sub Unit) (hY : A.B.op ℓ (aux_decl_414 α) (A.aux_sym_68 ℓ).T.o ≤ Y)
    (aux_sym_5944 : A.B.op ℓ (aux_decl_414 β) (A.aux_sym_68 ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    A.B.aux_sym_2528 ℓ U ≤ (A.B.aux_sym_2528 ℓ U ⊓ Y) ⊔ (A.B.aux_sym_2528 ℓ U ⊓ Z) := by
  obtain ⟨x, y, m, hm, hxy⟩ := hαβ
  have part : ∀ (c d : A.AuxStruct4) (W : (A.aux_sym_68 ℓ).T.toAuxStruct26.Sub Unit), A.B.op ℓ (aux_decl_414 c) (A.aux_sym_68 ℓ).T.o ≤ W →
      A.B.op ℓ (aux_decl_414 (d * c)) (A.B.aux_sym_2528 ℓ U) ≤ A.B.aux_sym_2528 ℓ U ⊓ W := by
    intro c d W hW
    refine le_inf (aux_le_lem_3428 A ℓ _ U) ?_
    rw [mul_comm, aux_lem_31078, A.B.op_mul]
    exact (aux_le_lem_5362 A ℓ c ((aux_le_lem_3428 A ℓ d U).trans (aux_le_lem_3776 A ℓ U))).trans hW
  calc A.B.aux_sym_2528 ℓ U = A.B.op ℓ (aux_decl_414 (m : A.AuxStruct4)) (A.B.aux_sym_2528 ℓ U) := (aux_eq_lem_6807 A ℓ m hm U).symm
    _ = A.B.op ℓ (aux_decl_414 (x * α) + aux_decl_414 (y * β)) (A.B.aux_sym_2528 ℓ U) := by rw [← aux_lem_26658, hxy]
    _ ≤ _ := (A.B.op_add ℓ _ _ _).trans (sup_le_sup (part α x Y hY) (part β y Z aux_sym_5944))

private theorem aux_lem_21950 (A : AuxStruct6) (ℓ : Nat.Primes) (α β : A.AuxStruct4) (hαβ : auxDef_10032 ℓ α β)
    (Y Z : (A.aux_sym_68 ℓ).T.toAuxStruct26.Sub Unit) (hY : A.B.op ℓ (aux_decl_414 α) (A.aux_sym_68 ℓ).T.o ≤ Y)
    (aux_sym_5944 : A.B.op ℓ (aux_decl_414 β) (A.aux_sym_68 ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ U) Y + (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ U) Z =
      (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ U) (Y ⊓ Z) := by
  have aux_sym_4634 := (A.aux_sym_68 ℓ).T.aux_eq_lem_11512 (A := A.B.aux_sym_2528 ℓ U) (B := A.B.aux_sym_2528 ℓ U)
      (a := A.B.aux_sym_2528 ℓ U ⊓ Y)
    (b := A.B.aux_sym_2528 ℓ U ⊓ Z) inf_le_left inf_le_left
  rw [(A.aux_sym_68 ℓ).T.fld_2898, (A.aux_sym_68 ℓ).T.fld_2898, sup_idem, inf_idem,
    (A.aux_sym_68 ℓ).T.aux_sym_7315 (aux_le_lem_8957 A ℓ α β hαβ Y Z hY aux_sym_5944 U), zero_add] at aux_sym_4634
  rw [aux_sym_4634, ← (A.aux_sym_68 ℓ).T.fld_2898 (A.B.aux_sym_2528 ℓ U) (Y ⊓ Z)]
  congr 1
  rw [inf_inf_inf_comm, inf_idem]

private theorem aux_lem_8452 {R : Type} [CommRing R] (ℓ : Nat.Primes) {a b c : R}
    (hb : auxDef_10032 ℓ a b)
    (hc : auxDef_10032 ℓ a c) : auxDef_10032 ℓ a (b * c) := by
  obtain ⟨x, y, m, hm, h⟩ := hb
  obtain ⟨x', y', m', hm', h'⟩ := hc
  refine ⟨x * x' * a + x * y' * c + y * b * x', y * y', m * m', fun hd => ?_, ?_⟩
  · rcases (Nat.Prime.dvd_mul ℓ.2).1 hd with hd | hd
    exacts [hm hd, hm' hd]
  · push_cast
    rw [← h, ← h']
    ring

private theorem aux_lem_27280 {R : Type} [CommRing R] (ℓ : Nat.Primes) (a : R) : auxDef_10032 ℓ a 1 :=
  ⟨0, 1, 1, ℓ.2.one_lt.ne' ∘ Nat.eq_one_of_dvd_one, by simp⟩

theorem aux_lem_1336 : matrixSumDef_8 := by
  intro A ℓ k a Y X U aux_sym_8282 hY
  classical
  have main : ∀ s : Finset (Fin k), ∑ v ∈ s, (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ U) (Y v) =
      (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ U) (s.inf Y) ∧ A.B.op ℓ (aux_decl_414 (∏ v ∈ s, a v)) (A.aux_sym_68 ℓ).T.o ≤
          s.inf Y := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp [(A.aux_sym_68 ℓ).T.aux_sym_7315 le_top], le_top⟩
    | insert v s aux_sym_6589 ih =>
      have hcop : auxDef_10032 ℓ (a v) (∏ w ∈ s, a w) :=
        Finset.prod_induction _ _ (fun _ _ => aux_lem_8452 ℓ) (aux_lem_27280 ℓ _)
          fun w hw => aux_sym_8282 (fun e => aux_sym_6589 (e ▸ hw))
      rw [Finset.sum_insert aux_sym_6589, Finset.inf_insert, Finset.prod_insert aux_sym_6589, ih.1]
      refine ⟨aux_lem_21950 A ℓ _ _ hcop _ _ (hY v).1 ih.2 U, le_inf ?_ ?_⟩
      · rw [aux_lem_31078, A.B.op_mul]
        exact (le_of_matrix_lem_63 A ℓ _ (aux_le_lem_8028 A ℓ _)).trans (hY v).1
      · rw [mul_comm, aux_lem_31078, A.B.op_mul]
        exact (le_of_matrix_lem_63 A ℓ _ (aux_le_lem_8028 A ℓ _)).trans ih.2
  rw [(main Finset.univ).1]
  exact (A.aux_sym_68 ℓ).T.aux_le_lem_9646 _ (Finset.le_inf fun v _ => (hY v).2)

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249

namespace AuxNs3661

def matrixDef_253 {R : Type} [CommRing R] (s Q : R) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) R :=
  fun i j => if (i : ℕ) < j then s ^ ((j : ℕ) - i - 1) * Q ^ (e - 1 - ((j : ℕ) - i - 1)) else 0

theorem eq_of_matrix_lem_275 {R : Type} [CommRing R] {m e : ℕ} (r : Matrix (Fin m) (Fin (e + 1)) R)
    (α β : R) (i : Fin m) (k : Fin e) :
    (r * aux_sym_10033.auxDef_4167 α β e) i k = r i k.succ * α + r i k.castSucc * β := by
  have h₁ : ∀ j : Fin (e + 1), ((j : ℕ) = k + 1) ↔ j = k.succ := fun j => by simp [Fin.ext_iff]
  have h₂ : ∀ j : Fin (e + 1), ((j : ℕ) = k) ↔ j = k.castSucc := fun j => by simp [Fin.ext_iff]
  simp only [Matrix.mul_apply, aux_sym_10033.auxDef_4167, mul_add, Finset.sum_add_distrib, mul_ite,
      mul_zero, h₁, h₂,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end AuxNs3661

open AuxNs3661 in
theorem aux_lem_20439 : AuxNs3661 := by
  intro R _ s Q e
  refine ⟨matrixDef_253 s Q e, ?_, ?_⟩
  · ext i k
    rw [eq_of_matrix_lem_275]
    simp only [matrixDef_253, Fin.val_succ, Fin.val_castSucc, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    rcases lt_trichotomy (i : ℕ) k with h | h | h
    · have aux_sym_8036 : i ≠ k := fun h' => by rw [h'] at h; exact lt_irrefl _ h
      obtain ⟨c, hc⟩ : ∃ c, (k : ℕ) = i + c + 1 := ⟨k - i - 1, by omega⟩
      have hk := k.isLt
      have h₁ : (k : ℕ) + 1 - i - 1 = c + 1 := by omega
      have h₂ : (k : ℕ) - i - 1 = c := by omega
      have h₃ : e - 1 - c = (e - 1 - (c + 1)) + 1 := by omega
      rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right aux_sym_8036, h₁, h₂, h₃]
      ring
    · have hik : i = k := Fin.ext h
      have hk := k.isLt
      have h₃ : e = (e - 1) + 1 := by omega
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left hik]
      simp only [h, Nat.add_sub_cancel_left, Nat.sub_self, pow_zero, one_mul, Nat.sub_zero, mul_one]
      conv_rhs => rw [h₃]
      ring
    · have aux_sym_8036 : i ≠ k := fun h' => by rw [h'] at h; exact lt_irrefl _ h
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right aux_sym_8036]
      ring
  · intro i j
    by_cases h : (i : ℕ) < j
    · have hj := j.isLt
      exact Or.inr ⟨(j : ℕ) - i - 1, by omega, by simp only [matrixDef_253, ite_eq_left h]⟩
    · exact Or.inl (by simp only [matrixDef_253, ite_eq_right h])

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end
