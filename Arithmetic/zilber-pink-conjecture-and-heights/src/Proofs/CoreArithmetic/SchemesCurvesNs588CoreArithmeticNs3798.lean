import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimura.SchemesCurvesNs588
open Filter PowerSeries Nat
variable {A A' ι ι' : Type} [CommRing A] [CommRing A'] {m : ℕ}

def CoreArithmeticNs3798 (J : ℕ → Ideal A) (a : ι → A) (c : A) : Prop := ∀ k, ∀ᶠ s in atTop, c - ∑ i ∈ s, a i ∈ J k
def CoreArithmeticNs418 (J : ℕ → Ideal A) (a : ι → A) : Prop := ∀ k, ∀ᶠ i in cofinite, a i ∈ J k
section
variable {J : ℕ → Ideal A} {J' : ℕ → Ideal A'} {a b : ι → A} {c e : A}
theorem CoreArithmeticNs3798.add (h : CoreArithmeticNs3798 J a c) (h' : CoreArithmeticNs3798 J b e) : CoreArithmeticNs3798 J (fun i => a i + b i) (c + e) := fun k =>
  ((h k).and (h' k)).mono fun s t => by rw [Finset.sum_add_distrib, add_sub_add_comm]; exact add_mem t.1 t.2
theorem CoreArithmeticNs3798.map (h : CoreArithmeticNs3798 J a c) (f : A →+ A') (hf : ∀ k, ∀ z ∈ J k, f z ∈ J' k) : CoreArithmeticNs3798 J' (fun i => f (a i)) (f c) := fun k =>
  (h k).mono fun s t => by rw [← map_sum, ← map_sub]; exact hf k _ t
theorem CoreArithmeticNs3798.mul (h : CoreArithmeticNs3798 J a c) (r : A) : CoreArithmeticNs3798 J (fun i => r * a i) (r * c) :=
  h.map (.mulLeft r) fun k _ => (J k).mul_mem_left r
theorem CoreArithmeticNs3798.core_arithmetic_prop_lem_8 {s : Finset ι'} {a : ι' → ι → A} {c : ι' → A} (h : ∀ j, CoreArithmeticNs3798 J (a j) (c j)) :
    CoreArithmeticNs3798 J (fun i => ∑ j ∈ s, a j i) (∑ j ∈ s, c j) := fun k => ((eventually_all_finset s).2 fun j _ => h j k).mono fun t u => by
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]; exact sum_mem u
theorem CoreArithmeticNs3798.convex_measure_mem_lem_12 (h : CoreArithmeticNs3798 J a c) {I : Ideal A} {k : ℕ} (l : J k ≤ I) {s : Finset ι} (hs : ∀ i ∉ s, a i ∈ I) :
    c - ∑ i ∈ s, a i ∈ I := by
  classical
  obtain ⟨t, h1, h2⟩ := ((h k).and (eventually_ge_atTop s)).exists
  rw [← Finset.sum_sdiff h2, ← sub_sub, sub_right_comm] at h1
  exact (I.sub_mem_iff_left (sum_mem fun i n => hs i (Finset.mem_sdiff.1 n).2)).1 (l h1)
theorem CoreArithmeticNs3798.inj {g : ι' → ι} (hg : Function.Injective g) (z : ∀ i ∉ Set.range g, a i = 0) (h : CoreArithmeticNs3798 J (fun i => a (g i)) c) :
    CoreArithmeticNs3798 J a c := fun k => by
  have := (eventually_map (P := fun z => c - z ∈ J k) (m := fun s => ∑ i ∈ s, a (g i))).2 (h k)
  rwa [hg.map_atTop_finset_sum_eq z] at this
theorem sum_mem_lem_406 (s : Finset ι) (z : ∀ i ∉ s, a i = 0) : CoreArithmeticNs3798 J a (∑ i ∈ s, a i) := fun k => (eventually_ge_atTop s).mono
  fun t l => by rw [Finset.sum_subset l fun i _ => z i, sub_self]; exact zero_mem _
theorem CoreArithmeticNs418.mul (h : CoreArithmeticNs418 J a) (b : ι → A) : CoreArithmeticNs418 J fun i => a i * b i := fun k => (h k).mono fun _ => (J k).mul_mem_right _
theorem ideal_exists_lem_74 {I : Ideal A} [IsHausdorff I A] (h : ∀ k, c ∈ I ^ k) : c = 0 :=
  IsHausdorff.haus ‹_› c fun k => SModEq.zero.2 (by simpa using h k)
theorem sum_exists_of_ideal_lem_2 {I : Ideal A} [IsPrecomplete I A] (h : CoreArithmeticNs418 (I ^ ·) a) : ∃ c, CoreArithmeticNs3798 (I ^ ·) a c := by
  classical
  have k : ∀ k t, Set.Finite.toFinset (h k) ≤ t → ∑ i ∈ t, a i - ∑ i ∈ Set.Finite.toFinset (h k), a i ∈ I ^ k := fun k t l => by
    rw [← Finset.sum_sdiff l, add_sub_cancel_right]
    exact sum_mem fun i n => not_not.1 (mt (Set.Finite.mem_toFinset (h k)).2 (Finset.mem_sdiff.1 n).2)
  obtain ⟨c, hc⟩ := IsPrecomplete.prec ‹_› (f := fun k => ∑ i ∈ Set.Finite.toFinset (h k), a i) fun l =>
    (SModEq.sub_mem.2 (by
      rw [smul_eq_mul, Ideal.mul_top]
      exact k _ _ (Set.Finite.toFinset_mono fun i n e => n (Ideal.pow_le_pow_right l e)))).symm
  refine ⟨c, fun n => (eventually_ge_atTop (Set.Finite.toFinset (h n))).mono fun t l => ?_⟩
  have := SModEq.sub_mem.1 (hc n).symm
  rw [smul_eq_mul, Ideal.mul_top] at this
  simpa only [sub_sub_sub_cancel_right] using sub_mem this (k n t l)
end
abbrev MatrixLinearRingNs4 (A : Type) [CommRing A] := Derivation ℤ A A
def polynomial_rings_eq_lem_32 (f : A →+ A) (h : ∀ a b, f (a * b) = a * f b + b * f a) : MatrixLinearRingNs4 A := Derivation.mk' f.toIntLinearMap h
theorem sum_prod_mem_lem_26 [DecidableEq ι] (δ : MatrixLinearRingNs4 A) (s : Finset ι) (f : ι → A) :
    δ (∏ i ∈ s, f i) = ∑ j ∈ s, (∏ i ∈ s.erase j, f i) * δ (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih =>
    rw [Finset.prod_insert h, Finset.sum_insert h, δ.leibniz, ih, Finset.erase_insert h, add_comm, Finset.smul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun j n => ?_)
    rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem n h).symm, Finset.prod_insert (mt Finset.mem_of_mem_erase h), mul_assoc]
    rfl

structure CombinatoricsGraphNs812 (A : Type) [CommRing A] where
  J : ℕ → Ideal A
  haus : ∀ a, (∀ k, a ∈ J k) → a = 0
  tendsto_eq_lem_400 : ∀ (ι : Type) (a : ι → A), CoreArithmeticNs418 J a → ∃ c, CoreArithmeticNs3798 J a c
  matrix_linear_eq_zero_of_norm_lem_2 : ∀ (n : ℕ) (a : A), a * (n + 1) = 0 → a = 0
  π : A
  reg : ∀ a, π * a = 0 → a = 0
  q : ℕ → A
  hq : ∀ j, (j + 1)! • q j = π ^ j
  matrix_linear_eq_zero_of_mvpoly_poly_lem_124 : CoreArithmeticNs418 J q
namespace CombinatoricsGraphNs812
variable (F : CombinatoricsGraphNs812 A) {F' : CombinatoricsGraphNs812 A'} {a b : ι → A} {c e : A}
theorem matrix_linear_eq_of_mvpoly_poly_lem_8 (h : CoreArithmeticNs3798 F.J a c) (h' : CoreArithmeticNs3798 F.J a e) : c = e := sub_eq_zero.1 (F.haus _ fun k =>
  ((h k).and (h' k)).exists.elim fun s t => by simpa using sub_mem t.1 t.2)
include F in
theorem matrix_linear_eq_lem_3186 {n : ℕ} (h : n ≠ 0) (t : n • c = n • e) : c = e := by
  obtain ⟨n, rfl⟩ := exists_eq_succ_of_ne_zero h
  exact sub_eq_zero.1 (F.matrix_linear_eq_zero_of_norm_lem_2 n _ (by rw [← cast_succ, mul_comm, ← nsmul_eq_mul, smul_sub, t, sub_self]))
theorem discr_finrank_dvd_lem {r : A} (g : ∀ a, r * a = 0 → a = 0) (d : ∀ i, r ∣ a i) (n : ∀ k, ∀ᶠ i in cofinite, ∃ z ∈ F.J k, a i = r * z) :
    ∃ b, CoreArithmeticNs418 F.J b ∧ ∀ i, a i = r * b i := by
  choose b hb using d
  exact ⟨b, fun k => (n k).mono fun i ⟨z, l, t⟩ => sub_eq_zero.1 (g (z - b i) (by rw [mul_sub, ← t, ← hb, sub_self])) ▸ l, hb⟩
def derivDef : ℕ → A
  | 0 => 1
  | n + 1 => F.π * F.q n
theorem core_arithmetic_prop_of_abs_lem_6 : ∀ n, n ! • F.derivDef n = F.π ^ n
  | 0 => by simp [derivDef]
  | n + 1 => by rw [derivDef, ← mul_smul_comm, F.hq, _root_.pow_succ']
def co (I : Fin m → ℕ) : A := ∏ i, F.derivDef (I i)
theorem matrix_linear_eq_lem_10524 (I : Fin m → ℕ) : (∏ i, (I i)!) • F.co I = F.π ^ ∑ i, I i := by
  rw [co, ← Finset.prod_smul, ← Finset.prod_pow_eq_pow_sum]; simp only [core_arithmetic_prop_of_abs_lem_6]
theorem matrix_linear_mem_of_mvpoly_poly_lem_134 {P : ℕ → Prop} (h : ∀ᶠ n in cofinite, P n) : ∀ᶠ I : Fin m → ℕ in cofinite, ∃ i, P (I i) :=
  (Set.Finite.pi' fun _ : Fin m => h).subset fun _ n i e => n ⟨i, e⟩
theorem core_arithmetic_exists_lem_1034 (k : ℕ) : ∀ᶠ I : Fin m → ℕ in cofinite, I ≠ 0 ∧ ∃ z ∈ F.J k, F.co I = F.π * z := by
  have := F.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 k
  rw [cofinite_eq_atTop] at this
  obtain ⟨N, h⟩ := eventually_atTop.1 this
  refine (matrix_linear_mem_of_mvpoly_poly_lem_134 (cofinite_eq_atTop ▸ eventually_gt_atTop N)).mono fun I ⟨i, l⟩ => ⟨fun e => by simp [e] at l, ?_⟩
  obtain ⟨n, e⟩ := Nat.exists_eq_add_of_lt l
  exact ⟨_, Ideal.mul_mem_right _ _ (h (N + n) le_self_add), by
    rw [co, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), e, derivDef, mul_assoc]⟩
theorem ideal_eq_lem_304 : CoreArithmeticNs418 F.J (F.co (m := m)) := fun k => (F.core_arithmetic_exists_lem_1034 k).mono fun _ ⟨_, _, l, e⟩ => e ▸ Ideal.mul_mem_left _ _ l
theorem mvpoly_poly_supp_eq_zero_lem_18 : F.co (0 : Fin m → ℕ) = 1 := Finset.prod_eq_one fun _ _ => rfl
theorem rho : ∃ ρ : (Fin m → ℕ) → A, CoreArithmeticNs418 F.J ρ ∧ ∀ I, (if I = 0 then 0 else F.co I) = F.π * ρ I :=
  F.discr_finrank_dvd_lem F.reg (fun I => by
    split_ifs with h
    · exact dvd_zero _
    obtain ⟨i, l⟩ := Function.ne_iff.1 h
    obtain ⟨n, e⟩ := exists_eq_succ_of_ne_zero l
    exact Dvd.dvd.trans ⟨_, congrArg F.derivDef e⟩ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
    fun k => (F.core_arithmetic_exists_lem_1034 k).mono fun I h => by rw [if_neg h.1]; exact h.2
def mvpolyPolyDef_182 (u : Fin m → A) (I : Fin m → ℕ) : A := ∏ i, u i ^ I i
theorem core_arithmetic_eq_zero_lem_856 {I : Fin m → ℕ} (h : I ≠ 0) : mvpolyPolyDef_182 (0 : Fin m → A) I = 0 :=
  (Function.ne_iff.1 h).elim fun i l => Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow l)
section
variable {ρ : (Fin m → ℕ) → A} (h : CoreArithmeticNs418 F.J ρ) (u : Fin m → A) (a : (Fin m → ℕ) → A)
def CoreArithmeticNs38 : A := (F.tendsto_eq_lem_400 _ _ (h.mul fun I => mvpolyPolyDef_182 u I * a I)).choose
theorem core_arithmetic_eq_lem_20028 : CoreArithmeticNs3798 F.J (fun I => ρ I * (mvpolyPolyDef_182 u I * a I)) (F.CoreArithmeticNs38 h u a) := (F.tendsto_eq_lem_400 _ _ (h.mul fun I => mvpolyPolyDef_182 u I * a I)).choose_spec
def S : ((Fin m → ℕ) → A) →ₗ[A] A where
  toFun := F.CoreArithmeticNs38 F.ideal_eq_lem_304 u
  map_add' a b := F.matrix_linear_eq_of_mvpoly_poly_lem_8 (F.core_arithmetic_eq_lem_20028 _ u _) (by simpa only [Pi.add_apply, mul_add] using (F.core_arithmetic_eq_lem_20028 _ u a).add (F.core_arithmetic_eq_lem_20028 _ u b))
  map_smul' r a := F.matrix_linear_eq_of_mvpoly_poly_lem_8 (F.core_arithmetic_eq_lem_20028 _ u _) (by
    simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, RingHom.id_apply] using (F.core_arithmetic_eq_lem_20028 _ u a).mul r)
theorem WittSubspaceNs628 : CoreArithmeticNs3798 F.J (fun I => F.co I * (mvpolyPolyDef_182 u I * a I)) (F.S u a) := F.core_arithmetic_eq_lem_20028 F.ideal_eq_lem_304 u a
theorem core_arithmetic_eq_lem_16786 : F.CoreArithmeticNs38 h 0 a = ρ 0 * a 0 := (F.matrix_linear_eq_of_mvpoly_poly_lem_8 (F.core_arithmetic_eq_lem_20028 h 0 a) (sum_mem_lem_406 {0} fun I n => by
  rw [core_arithmetic_eq_zero_lem_856 (Finset.notMem_singleton.1 n), zero_mul, mul_zero])).trans (by simp [mvpolyPolyDef_182])
theorem core_arithmetic_eq_zero_lem_10 : F.S 0 a = a 0 := (F.core_arithmetic_eq_lem_16786 F.ideal_eq_lem_304 a).trans (by rw [mvpoly_poly_supp_eq_zero_lem_18, one_mul])
theorem core_arithmetic_eq_lem_21786 (e : ∀ I, (if I = 0 then 0 else F.co I) = F.π * ρ I) : F.S u a = a 0 + F.π * F.CoreArithmeticNs38 h u a := by
  refine F.matrix_linear_eq_of_mvpoly_poly_lem_8 (F.WittSubspaceNs628 u a) ?_
  convert (sum_mem_lem_406 (a := fun I => if I = 0 then a 0 else 0) {0} fun I n => if_neg (Finset.notMem_singleton.1 n)).add
    ((F.core_arithmetic_eq_lem_20028 h u a).mul F.π) using 2 with I
  · rw [← mul_assoc F.π, ← e]
    split_ifs with t
    · simp [t, mvpoly_poly_supp_eq_zero_lem_18, mvpolyPolyDef_182]
    · rw [zero_add]
  · simp
theorem sum_eq_lem_2542 (δ : MatrixLinearRingNs4 A) (d : δ F.π = 0) (l : ∀ k, ∀ z ∈ F.J k, δ z ∈ F.J k) :
    δ (F.S u a) = F.S u (fun I => δ (a I)) + ∑ j, F.π * δ (u j) * F.S u fun I => a (I + Pi.single j 1) := by
  have z : ∀ I : Fin m → ℕ, δ (F.co I) = 0 := fun I => F.matrix_linear_eq_lem_3186 (Finset.prod_ne_zero_iff.2 fun i _ => factorial_ne_zero (I i)) (by
    rw [← map_nsmul, matrix_linear_eq_lem_10524, δ.leibniz_pow, d, smul_zero, smul_zero, smul_zero])
  refine F.matrix_linear_eq_of_mvpoly_poly_lem_8 ((F.WittSubspaceNs628 u a).map δ.toLinearMap.toAddMonoidHom l) ?_
  convert (F.WittSubspaceNs628 u fun I => δ (a I)).add (CoreArithmeticNs3798.core_arithmetic_prop_lem_8 (a := fun j I => F.co I * ((∏ i ∈ Finset.univ.erase j, u i ^ I i) *
    (I j • u j ^ (I j - 1) • δ (u j)) * a I)) fun j => CoreArithmeticNs3798.inj (add_left_injective (Pi.single j 1)) (fun I n => ?_) ?_)
    using 2 with I
  · change δ _ = _
    simp only [δ.leibniz, z, mvpolyPolyDef_182, sum_prod_mem_lem_26, δ.leibniz_pow, smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  · rw [show I j = 0 from by_contra fun t => n ⟨I - Pi.single j 1, funext fun i => by
      by_cases r : i = j <;> simp [r]; omega⟩, zero_smul, mul_zero, zero_mul, mul_zero]
  convert (F.WittSubspaceNs628 u fun I => a (I + Pi.single j 1)).mul (F.π * δ (u j)) using 2 with I
  have p : ∀ f : Fin m → ℕ → A, ∏ i ∈ Finset.univ.erase j, f i ((I + Pi.single j 1 : Fin m → ℕ) i) =
      ∏ i ∈ Finset.univ.erase j, f i (I i) := fun f => Finset.prod_congr rfl fun i n => by simp [Finset.ne_of_mem_erase n]
  have r : (I j + 1) • F.derivDef (I j + 1) = F.π * F.derivDef (I j) := F.matrix_linear_eq_lem_3186 (factorial_ne_zero (I j)) (by
    rw [smul_smul, mul_comm, ← factorial_succ, core_arithmetic_prop_of_abs_lem_6, ← mul_smul_comm, core_arithmetic_prop_of_abs_lem_6, _root_.pow_succ'])
  rw [co, co, mvpolyPolyDef_182, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), p fun _ => F.derivDef, p fun i => (u i ^ ·)]
  simp only [Pi.add_apply, Pi.single_eq_same, add_tsub_cancel_right, smul_eq_mul, nsmul_eq_mul] at r ⊢
  linear_combination (∏ i ∈ Finset.univ.erase j, F.derivDef (I i)) * (∏ i ∈ Finset.univ.erase j, u i ^ I i) * u j ^ I j *
    δ (u j) * a (I + Pi.single j 1) * r
end
variable (F') in
structure ConvexMeasureGenNs (Γ : Subring (A × A')) : Prop where
  cl : ∀ z : A × A', (∀ k, ∃ w ∈ Γ, z.1 - w.1 ∈ F.J k ∧ z.2 - w.2 ∈ F'.J k) → z ∈ Γ
  dp : ∀ n, (F.derivDef n, F'.derivDef n) ∈ Γ
variable {F} {Γ : Subring (A × A')} {u : Fin m → A} {u' : Fin m → A'} {a : (Fin m → ℕ) → A} {a' : (Fin m → ℕ) → A'}
theorem ConvexMeasureGenNs.CoreArithmeticNs38 (l : F.ConvexMeasureGenNs F' Γ) {ρ ρ'} (h : CoreArithmeticNs418 F.J ρ) (h' : CoreArithmeticNs418 F'.J ρ') (r : ∀ I, (ρ I, ρ' I) ∈ Γ) (hu : ∀ i, (u i, u' i) ∈ Γ)
    (ha : ∀ I, (a I, a' I) ∈ Γ) : (F.CoreArithmeticNs38 h u a, F'.CoreArithmeticNs38 h' u' a') ∈ Γ := l.cl _ fun k =>
  ((F.core_arithmetic_eq_lem_20028 h u a k).and (F'.core_arithmetic_eq_lem_20028 h' u' a' k)).exists.elim fun s t => ⟨(∑ I ∈ s, _, ∑ I ∈ s, _), by
    rw [prod_mk_sum]
    refine sum_mem fun I _ => mul_mem (r I) (mul_mem (?_ : (mvpolyPolyDef_182 u I, mvpolyPolyDef_182 u' I) ∈ Γ) (ha I))
    rw [mvpolyPolyDef_182, mvpolyPolyDef_182, prod_mk_prod]; exact prod_mem fun i _ => pow_mem (hu i) _, t⟩
theorem ConvexMeasureGenNs.S (l : F.ConvexMeasureGenNs F' Γ) (hu : ∀ i, (u i, u' i) ∈ Γ) (ha : ∀ I, (a I, a' I) ∈ Γ) : (F.S u a, F'.S u' a') ∈ Γ :=
  l.CoreArithmeticNs38 F.ideal_eq_lem_304 F'.ideal_eq_lem_304 (fun I => by rw [co, co, prod_mk_prod]; exact prod_mem fun i _ => l.dp _) hu ha
def matrixLinearDef_1292 (f : A →+* A') : Subring (A × A') := (f.comp (.fst _ _)).eqLocus (.snd _ _)
theorem core_arithmetic_eq_lem_19464 (f : A →+* A') (l : ∀ k, ∀ z ∈ F.J k, f z ∈ F'.J k) (e : f F.π = F'.π) : F.ConvexMeasureGenNs F' (matrixLinearDef_1292 f) :=
  ⟨fun z h => sub_eq_zero.1 (F'.haus _ fun k => (h k).elim fun w t => by
    have := sub_mem (l k _ t.2.1) t.2.2
    rwa [map_sub, show f w.1 = w.2 from t.1, sub_sub_sub_cancel_right] at this), fun n =>
    F'.matrix_linear_eq_lem_3186 (factorial_ne_zero n) (show _ • f (F.derivDef n) = _ • F'.derivDef n by rw [← map_nsmul, core_arithmetic_prop_of_abs_lem_6, core_arithmetic_prop_of_abs_lem_6, map_pow, e])⟩

theorem ideal_coeff_iff_lem_2 {I : Ideal A} {f : A⟦X⟧} : f ∈ RingHom.ker (PowerSeries.map (Ideal.Quotient.mk I)) ↔ ∀ n, coeff n f ∈ I := by
  simp only [RingHom.mem_ker, PowerSeries.ext_iff, coeff_map, map_zero, Ideal.Quotient.eq_zero_iff_mem]
theorem ideal_eq_lem_56 {b : ι → A} (h : CoreArithmeticNs418 F.J b) :
    CoreArithmeticNs418 (fun k => RingHom.ker (PowerSeries.map (Ideal.Quotient.mk (F.J k)))) fun i => C (b i) := fun k => (h k).mono fun i t => by
  rw [RingHom.mem_ker, map_C, Ideal.Quotient.eq_zero_iff_mem.2 t, map_zero]
variable (F)
def mvpolyPolyIdealDef_138 : CombinatoricsGraphNs812 A⟦X⟧ where
  J k := RingHom.ker (PowerSeries.map (Ideal.Quotient.mk (F.J k)))
  haus _ h := PowerSeries.ext fun n => F.haus _ fun k => ideal_coeff_iff_lem_2.1 (h k) n
  tendsto_eq_lem_400 ι a h := by
    choose c hc using fun n => F.tendsto_eq_lem_400 ι (fun i => coeff n (a i)) fun k => (h k).mono fun i t => ideal_coeff_iff_lem_2.1 t n
    refine ⟨PowerSeries.mk c, fun k => (eventually_ge_atTop (Set.Finite.toFinset (h k))).mono fun s l => ideal_coeff_iff_lem_2.2 fun n => ?_⟩
    rw [map_sub, map_sum, coeff_mk]
    exact (hc n).convex_measure_mem_lem_12 le_rfl fun i t => ideal_coeff_iff_lem_2.1 (not_not.1 (mt (Set.Finite.mem_toFinset (h k)).2 (mt (@l i) t))) n
  matrix_linear_eq_zero_of_norm_lem_2 n a h := PowerSeries.ext fun j => F.matrix_linear_eq_zero_of_norm_lem_2 n _ (by
    rw [← cast_succ, ← coeff_mul_C, map_natCast, cast_succ, h, map_zero])
  π := C F.π
  reg a h := PowerSeries.ext fun j => F.reg _ (by rw [← coeff_C_mul, h, map_zero])
  q n := C (F.q n)
  hq n := by rw [← map_nsmul, F.hq, map_pow]
  matrix_linear_eq_zero_of_mvpoly_poly_lem_124 := ideal_eq_lem_56 F.matrix_linear_eq_zero_of_mvpoly_poly_lem_124
def mvpoly_poly_tot_deg_le_lem : MatrixLinearRingNs4 A⟦X⟧ := polynomial_rings_eq_lem_32 (derivative (R := A)).toLinearMap.toAddMonoidHom derivative.leibniz
theorem deriv_coeff_eq_zero_lem_6 (a : A) : mvpoly_poly_tot_deg_le_lem (C a) = 0 := derivative_C
theorem deriv_mem_lem_20 : mvpoly_poly_tot_deg_le_lem (X : A⟦X⟧) = 1 := derivative_X
theorem ideal_deriv_coeff_mem_lem (k : ℕ) : ∀ z ∈ F.mvpolyPolyIdealDef_138.J k, mvpoly_poly_tot_deg_le_lem z ∈ F.mvpolyPolyIdealDef_138.J k := fun z h => ideal_coeff_iff_lem_2.2 fun n =>
  (congrArg (· ∈ F.J k) (coeff_derivative z n)).mpr (Ideal.mul_mem_right _ _ (ideal_coeff_iff_lem_2.1 h _))
theorem zmod_exists_lem_22 : F.mvpolyPolyIdealDef_138.ConvexMeasureGenNs F (matrixLinearDef_1292 constantCoeff) := core_arithmetic_eq_lem_19464 _ (fun _ _ h => by simpa using ideal_coeff_iff_lem_2.1 h 0) (constantCoeff_C _)
def ev : Subring (A⟦X⟧ × A) := ⨅ k, (Polynomial.coeToPowerSeries.ringHom.prod (Polynomial.evalRingHom 1)).range.comap
  ((PowerSeries.map (Ideal.Quotient.mk (F.J k))).prodMap (Ideal.Quotient.mk _))
theorem matrix_linear_eq_lem_2896 (a : A) : (C a, a) ∈ F.ev := Subring.mem_iInf.2 fun k => ⟨.C (Ideal.Quotient.mk _ a), by simp⟩
theorem ideal_eq_lem_354 : (X, 1) ∈ F.ev := Subring.mem_iInf.2 fun k => ⟨.X, by simp⟩
theorem log_height_finrank_ne_zero_lem_6 : F.mvpolyPolyIdealDef_138.ConvexMeasureGenNs F F.ev := ⟨fun z h => Subring.mem_iInf.2 fun k => (h k).elim fun w t =>
    (Subring.mem_iInf.1 t.1 k).imp fun _ e => e.trans (Prod.ext ((RingHom.sub_mem_ker_iff _).1 t.2.1).symm
      (Ideal.Quotient.eq.2 t.2.2).symm), fun n => by
  cases n with
  | zero => exact one_mem _
  | succ n => exact mul_mem (F.matrix_linear_eq_lem_2896 _) (F.matrix_linear_eq_lem_2896 _)⟩
theorem wittWittMvpolyDef_10 (h : (0, c) ∈ F.ev) : c = 0 := F.haus _ fun k => (Subring.mem_iInf.1 h k).elim fun P e => by
  obtain rfl : P = 0 := by simpa using congrArg Prod.fst e
  exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using (congrArg Prod.snd e).symm)
include F in
theorem mvpoly_poly_eq_lem_20 {g : ι → A⟦X⟧} (h0 : ∀ i, constantCoeff (g i) = 0) (h : ∀ I : Ideal A⟦X⟧, (∀ i, g i ∈ I) → ∀ i, mvpoly_poly_tot_deg_le_lem (g i) ∈ I)
    (i : ι) : g i = 0 := by
  have : ∀ n i, X ^ n ∣ g i := fun n => by
    induction n with
    | zero => exact fun _ => one_dvd _
    | succ n ih =>
      refine fun i => X_pow_dvd_iff.2 fun j l => ?_
      cases j with
      | zero => simpa using h0 i
      | succ j => exact F.matrix_linear_eq_zero_of_norm_lem_2 j _ ((coeff_derivative _ j).symm.trans (X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1
          (h _ (fun i => Ideal.mem_span_singleton.2 (ih i)) i)) j (by omega)))
  exact PowerSeries.ext fun n => X_pow_dvd_iff.1 (this _ i) n n.lt_succ_self
end CombinatoricsGraphNs812

end PureShimura.SchemesCurvesNs588
