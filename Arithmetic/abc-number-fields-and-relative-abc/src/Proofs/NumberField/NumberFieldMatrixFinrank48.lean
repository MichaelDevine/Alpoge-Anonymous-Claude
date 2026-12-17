import Proofs.NumberField.NumberFieldMatrixFinrank45

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_5167.aux_sym_10058.AuxNs263

namespace AuxNs3717

theorem matrix_lem_48 (A : AuxStruct6) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.B.matrixEnnrealNnrealDef_2 ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.aux_sym_6126 U') =
      (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ (U ⊔ U')) (A.B.aux_sym_2528 ℓ U ⊔ A.B.aux_sym_2528 ℓ U') := by
  have cast : aux_sym_9362 A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp
  simp only [AuxNs4244.matrixEnnrealNnrealDef_2, cast, A.B.fld_2377, AuxStruct26.Sub.matrix_eq_lem_72, AuxStruct26.Sub.aux_lem_78]

theorem matrix_ne_lem_2 (A : AuxStruct6) {U U' : A.M.Sub Unit} (hU : A.AuxNs457 U) (hU' : A.AuxNs457 U') :
    A.B.auxDef_10820 (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.aux_sym_6126 U') ≠ ∞ :=
  A.dg.summable _ _ (AuxStruct26.AuxNs457.aux_sym_6126 hU hU')

theorem ne_of_log_ennreal_lem {f : Nat.Primes → ℝ≥0∞}
    (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞)
    (ℓ : Nat.Primes) :
    f ℓ ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem log_of_ennreal_nnreal_lem {f : Nat.Primes → ℝ≥0∞}
    (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * (f ℓ).toReal := by
  refine (ENNReal.summable_toReal h).congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

end AuxNs3717

open AuxNs3717 in
theorem aux_lem_949 : AuxNs3717 := by
  intro A U U' hU hU'
  have h := matrix_ne_lem_2 A hU hU'
  simp only [AuxNs4244.auxDef_10820, matrix_lem_48] at h
  exact ⟨ne_of_log_ennreal_lem h, log_of_ennreal_nnreal_lem h⟩

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_5167.aux_sym_10058.AuxNs263

theorem aux_lem_5873 (h : AuxNs3717) : logFinsetSumDef_23 := by
  intro A q U U' s hU hU' hq
  have hsum := (h A U U' hU hU').2
  have hle : ∑ ℓ ∈ insert q s, Real.log ℓ * A.B.auxDef_9267 ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.auxDef_9267 ℓ U U' :=
    hsum.sum_le_tsum _ fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Finset.sum_insert hq] at hle
  unfold AuxNs4244.logDef_89 AuxNs4244.aux_decl_345
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328

end

end

section

open scoped ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
open aux_sym_4249

namespace AuxNs5250

theorem aux_eq_lem_5373 {T : aux_sym_223} {ι : Type} [Fintype ι] {X Y : T.Sub ι} (le : Y ≤ X)
    (W : T.Sub ι) :
    T.rel X W = T.rel X (Y ⊔ W) + T.rel Y W := by
  rw [← T.aux_eq_lem_15046 X W, T.rel_add (le_sup_right : W ≤ Y ⊔ W) (sup_le_sup_right le W),
      T.aux_eq_lem_15046 Y W,
    sup_comm X W, T.aux_eq_lem_8750 (le_sup_right : W ≤ Y ⊔ W) X]

end AuxNs5250

theorem aux_lem_6927 : AuxNs5250 := by
  intro A ℓ a U U' ha
  have hY : A.B.aux_sym_2528 ℓ (U ⊓ U') ≤ A.B.aux_sym_2528 ℓ U := (A.B.aux_sym_2528 ℓ).mono inf_le_left
  have hY' : A.B.aux_sym_2528 ℓ (U ⊓ U') ≤ A.B.aux_sym_2528 ℓ U' := (A.B.aux_sym_2528 ℓ).mono inf_le_right
  have split := AuxNs5250.aux_eq_lem_5373 hY
      (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.aux_sym_68 ℓ).T.o)
  rw [A.B.fld_1415 ℓ a U ha, A.B.fld_1415 ℓ a _ ha] at split
  have finite : (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ U)
      (A.B.aux_sym_2528 ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.aux_sym_68 ℓ).T.o) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (split ▸ le_self_add)
  have nonneg : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have real := congrArg ENNReal.toReal split
  rw [ENNReal.toReal_add finite ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg nonneg (aux_sym_3844.aux_le_lem_9167 _)),
    ENNReal.toReal_ofReal (mul_nonneg nonneg (aux_sym_3844.aux_le_lem_9167 _))] at real
  calc A.B.auxDef_13309 ℓ a U U'
      ≤ ((A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ U)
          (A.B.aux_sym_2528 ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.aux_sym_68 ℓ).T.o)).toReal :=
        ENNReal.toReal_mono finite ((A.aux_sym_68 ℓ).T.aux_le_lem_9646 _ (sup_le_sup_right hY' _))
    _ = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * AuxStruct315.rel U U' := by
        rw [AuxStruct315.rel, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150, mul_sub]
        linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328

end

end

section

open scoped ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_5167.aux_sym_10058.AuxNs263

namespace AuxNs2250

theorem le_of_ennreal_nnreal_lem_4 {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞)
    (he : e ≠ ∞) :
    a.toReal ≤ b.toReal + c.toReal + e.toReal := by
  rw [← ENNReal.toReal_add hb hc]
  exact ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he

theorem matrix_ne_lem_3 {A₀ : aux_sym_279} {F : Type} [Field F] [NumberField F] (B : AuxNs4244 A₀ F)
    (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U V : B.M.Sub Unit) :
    (B.pl ℓ).T.rel (B.aux_sym_2528 ℓ U) (B.aux_sym_2528 ℓ V ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a)
        (B.pl ℓ).T.o) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (AuxNs2399.aux_le_lem_9646 _ _ le_sup_right)
  rw [B.fld_1415 ℓ a U ha]
  exact ENNReal.ofReal_ne_top

end AuxNs2250

open AuxNs2250 in
theorem aux_lem_32896 : AuxNs3717 → AuxNs2250 := by
  intro h A ℓ a U U' V ha hU hU'
  unfold AuxNs4244.auxDef_13309 AuxNs4244.auxDef_9267
  exact le_of_ennreal_nnreal_lem_4 (AuxNs6456.aux_le_lem_9290 _ _ _ _)
    (matrix_ne_lem_3 A.B ℓ ha U V) (matrix_ne_lem_3 A.B ℓ ha U' V)
        ((h A U U' hU hU').1 ℓ)

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328

end

end

section

open scoped ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
open aux_sym_4249 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs4507
variable {T : aux_sym_223}

theorem aux_le_lem_4895 (X Y Y' : T.Sub Unit) : T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' := by
  refine (T.aux_le_lem_7259 X (X ⊓ Y') _).trans ?_
  rw [T.fld_2898, add_comm]
  exact add_le_add (T.aux_le_lem_8682 X Y Y') le_rfl

theorem aux_le_lem_1238 {S S' B W : T.Sub Unit} (le : S ⊔ S' ≤ B) (hB : T.rel B W ≠ ∞)
    (hinf : T.rel (S ⊓ S') W ≠ ∞) (aux_sym_4634 : T.rel B W + T.rel (S ⊓ S') W =
        T.rel S W + T.rel S' W) :
    T.rel ((S ⊔ W) ⊓ (S' ⊔ W)) ((S ⊓ S') ⊔ W) ≤ T.rel B (S ⊔ S') := by
  have key := T.aux_eq_lem_11512 (le_sup_right : W ≤ S ⊔ W) (le_sup_right : W ≤ S' ⊔ W)
  rw [sup_idem, inf_idem, T.aux_eq_lem_15046, T.aux_eq_lem_15046, ← sup_sup_distrib_right, T.aux_eq_lem_15046,
    T.rel_add (le_sup_right : W ≤ (S ⊓ S') ⊔ W)
      (le_inf (sup_le_sup_right inf_le_left W) (sup_le_sup_right inf_le_right W)),
    T.aux_eq_lem_15046, ← aux_sym_4634, ← add_assoc, ENNReal.add_left_inj hinf] at key
  have fin : T.rel (S ⊔ S') W ≠ ∞ := ne_top_of_le_ne_top hB (T.aux_le_lem_5168 le W)
  have aux_sym_9805 := T.aux_le_lem_7259 B (S ⊔ S') W
  rw [key, add_comm] at aux_sym_9805
  exact (ENNReal.add_le_add_iff_right fin).1 aux_sym_9805

end AuxNs4507

open AuxNs4507 in
theorem aux_lem_18755 (hb : auxDef_13837) (h : AuxNs3717) : AuxNs4507 := by
  intro A ℓ a U U' V ha hU hU'
  have scalar := fun S => A.B.fld_1415 ℓ a S ha
  have nonneg : ∀ S : A.M.Sub Unit, 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ
      A.F * aux_sym_3844.aux_sym_6360 S :=
    fun S => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (aux_sym_3844.aux_le_lem_9167 S)
  have aux_sym_4634 : (A.B.pl ℓ).T.rel (A.B.aux_sym_2528 ℓ (U ⊔ U'))
      (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.aux_sym_2528 ℓ U ⊓ A.B.aux_sym_2528 ℓ U')
          (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) =
      (A.B.pl ℓ).T.rel (A.B.aux_sym_2528 ℓ U) (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.aux_sym_2528 ℓ U') (A.B.op ℓ (Matrix.of fun _ _ : Unit => a)
          (A.B.pl ℓ).T.o) := by
    rw [← hb A ℓ U U', scalar, scalar, scalar, scalar, ← ENNReal.ofReal_add (nonneg _) (nonneg _),
      ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← mul_add, ← mul_add, aux_sym_3844.aux_eq_lem_14465]
  have h_step_39159 : ∀ S : A.M.Sub Unit, ∀ Y, (A.B.pl ℓ).T.rel (A.B.aux_sym_2528 ℓ S)
      (Y ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ≠ ∞ := fun S Y =>
    ne_top_of_le_ne_top (by rw [scalar]; exact ENNReal.ofReal_ne_top)
        ((A.B.pl ℓ).T.aux_le_lem_9646 _ le_sup_right)
  have bound := (((A.B.pl ℓ).T.aux_le_lem_7259 (A.B.aux_sym_2528 ℓ V)
      ((A.B.aux_sym_2528 ℓ U ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ⊓
        (A.B.aux_sym_2528 ℓ U' ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o)) _).trans
    (add_le_add (aux_le_lem_4895 _ _ _) (aux_le_lem_1238 ((A.B.aux_sym_2528 ℓ).monotone.le_map_sup U U')
      (by rw [scalar]; exact ENNReal.ofReal_ne_top)
      (by rw [← hb A ℓ U U', scalar]; exact ENNReal.ofReal_ne_top) aux_sym_4634)))
  rw [← hb A ℓ U U'] at bound
  unfold AuxNs4244.auxDef_13309 AuxNs4244.auxDef_9267
  rw [← ENNReal.toReal_add (h_step_39159 _ _) (h_step_39159 _ _),
      ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨h_step_39159 _ _, h_step_39159 _ _⟩)
    ((h A U U' hU hU').1 ℓ)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
      ⟨ENNReal.add_ne_top.2 ⟨h_step_39159 _ _, h_step_39159 _ _⟩, (h A U U' hU hU').1 ℓ⟩)
    bound

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328

end

end

section

open scoped ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
open aux_sym_4249 aux_sym_5167.aux_sym_10058

namespace AuxNs6369

private theorem aux_eq_lem_5373 {T : aux_sym_223} {B S' : T.Sub Unit} (le : S' ≤ B) (W : T.Sub Unit) :
    T.rel B W = T.rel B (S' ⊔ W) + T.rel S' W := by
  rw [← T.aux_eq_lem_15046 B, T.rel_add (le_sup_right : W ≤ S' ⊔ W) (sup_le_sup_right le _),
      T.aux_eq_lem_15046, sup_comm B,
    T.aux_eq_lem_8750 le_sup_right]

private theorem ennreal_le_lem_11 {T : aux_sym_223} {B S S' W : T.Sub Unit} (le : S' ≤ B) {c x y : ℝ}
    (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hB : T.rel B W = ENNReal.ofReal (c * x)) (hS' : T.rel S' W = ENNReal.ofReal (c * y)) :
    ENNReal.ofReal (c * (x - y)) ≤ T.rel S (S' ⊔ W) + T.rel B (S ⊔ S') := by
  have split := aux_eq_lem_5373 le W
  rw [hB, hS'] at split
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hc hy), split,
      ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have zero : T.rel S' (S' ⊔ W) = 0 := T.aux_sym_7315 le_sup_left
  simpa only [zero, add_zero] using AuxNs6456.aux_le_lem_9290 B S S' (S' ⊔ W)

end AuxNs6369

open AuxNs6369 in
theorem aux_lem_18419 (h : AuxNs3717) : AuxNs6369 := by
  intro A ℓ a U U' ha hU hU'
  set T := (A.B.pl ℓ).T
  set W := A.B.op ℓ (Matrix.of fun _ _ : Unit => a) T.o
  set c : ℝ := (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F
  have hc : 0 ≤ c := by positivity
  have le : A.B.aux_sym_2528 ℓ U' ≤ A.B.aux_sym_2528 ℓ (U ⊔ U') := (A.B.aux_sym_2528 ℓ).monotone le_sup_right
  have h_step_31029 : A.B.aux_sym_2528 ℓ U ≤ A.B.aux_sym_2528 ℓ (U ⊔ U') := (A.B.aux_sym_2528 ℓ).monotone le_sup_left
  have key := ennreal_le_lem_11 (S := A.B.aux_sym_2528 ℓ U) le hc (aux_sym_3844.aux_le_lem_9167 U')
      (A.B.fld_1415 ℓ a (U ⊔ U') ha)
    (A.B.fld_1415 ℓ a U' ha)
  have h_step_13902 : T.rel (A.B.aux_sym_2528 ℓ (U ⊔ U')) (A.B.aux_sym_2528 ℓ U ⊔ A.B.aux_sym_2528 ℓ U') ≠ ∞ := (h A U U' hU hU').1 ℓ
  have h_step_4803 : T.rel (A.B.aux_sym_2528 ℓ U) (A.B.aux_sym_2528 ℓ U' ⊔ W) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ ((T.aux_le_lem_5168 h_step_31029 _).trans (T.aux_le_lem_9646 _ le_sup_right))
    exact (A.B.fld_1415 ℓ a (U ⊔ U') ha).trans_ne ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.2 ⟨h_step_4803, h_step_13902⟩),
    ENNReal.toReal_add h_step_4803 h_step_13902] at key
  rw [AuxStruct315.aux_eq_lem_12754, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150]
  exact key

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058

namespace AuxNs1377

theorem log_sum_eq_lem_20 (n : ℕ) :
    Real.log n = ∑ ℓ ∈ AuxNs1028.AuxStruct10.aux_decl_429 n, Real.log ℓ * (padicValNat ℓ n : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have h := Finset.sum_subtype_of_mem (fun p : ℕ => Real.log p * (padicValNat p n : ℝ))
    fun p (hp : p ∈ n.primeFactors) => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) h.symm
  rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp), mul_comm]

theorem aux_eq_lem_11188 (p : ℕ) (z : ℤ) : padicValInt p z = padicValNat p z.natAbs := rfl

theorem log_eq_lem_77 {z : ℤ} (hz : z ≠ 0) : aux_sym_17 z = Real.log z.natAbs := by
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  simp only [aux_sym_17, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

end AuxNs1377

open AuxNs1377 in
theorem aux_decl_841 : AuxNs1377 := by
  intro F _ _ q a ha
  have hz : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  have hn : (Algebra.norm ℤ a).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have aux_sym_5417 : aux_sym_4393 a = ∑ ℓ ∈ AuxNs1028.AuxStruct10.aux_decl_429 (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) := by
    rw [aux_sym_4393, log_eq_lem_77 hz, log_sum_eq_lem_20, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [aux_eq_lem_11188, mul_div_assoc]
  refine ⟨aux_sym_5417, ?_⟩
  rw [numberFieldFinrankNormDef_9, aux_sym_5417]
  by_cases hq : q ∈ AuxNs1028.AuxStruct10.aux_decl_429 (Algebra.norm ℤ a).natAbs
  · rw [Finset.sum_erase_eq_sub hq, mul_comm]
  · have aux_sym_6589 : padicValInt q (Algebra.norm ℤ a) = 0 := by
      rw [aux_eq_lem_11188]
      refine padicValNat.eq_zero_of_not_dvd fun hd => hq ?_
      refine Finset.mem_subtype.mpr ?_
      exact Nat.mem_primeFactors.mpr ⟨q.2, hd, hn⟩
    rw [Finset.erase_eq_of_notMem hq, aux_sym_6589]
    simp

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_5167.aux_sym_10058.AuxNs263

namespace AuxNs3170

theorem aux_le_lem_70 {F : Type} [Field F] [NumberField F] (ℓ : Nat.Primes) (a : 𝓞 F) :
    0 ≤ Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) :=
  mul_nonneg (Real.log_natCast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end AuxNs3170

open AuxNs3170 in
theorem aux_lem_27981 : AuxNs3170 := by
  intro le aux_sym_5544 A q a U U' ha
  have hsum := (aux_sym_5544 A.F q a ha).1
  have hrel : 0 ≤ AuxStruct315.rel U U' := AuxStruct315.aux_le_lem_9282 U U'
  refine ⟨?_, ?_⟩
  · unfold AuxNs4244.normLogSumDef
    exact Finset.sum_nonneg fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [hsum, Finset.sum_mul]
    unfold AuxNs4244.normLogSumDef
    calc _ ≤ ∑ ℓ ∈ (AuxNs1028.AuxStruct10.aux_decl_429 (Algebra.norm ℤ a).natAbs).erase q,
            Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F) *
                AuxStruct315.rel U U' := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le A ℓ a U U' ha) (Real.log_natCast_nonneg _)
      _ ≤ _ := by
          convert Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset q _)
            (fun ℓ _ _ => mul_nonneg (aux_le_lem_70 ℓ a) hrel)

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328

end

end
