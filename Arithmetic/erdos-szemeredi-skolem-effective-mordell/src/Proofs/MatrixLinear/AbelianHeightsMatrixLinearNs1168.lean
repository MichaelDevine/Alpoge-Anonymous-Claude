module
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticStruct348
public import Proofs.CoreArithmetic.AbelianHeightsAbs216

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

def MatrixLinearNs1168 (m : ℕ) (F : combinatoricsGraphDef_514 g) : Prop :=
  ∀ x x' : absDef_116 g, (∀ t, t ≠ .inr none → x.1 t = x'.1 t) →
    x'.1 (.inr none) ^ m * F.1 x = x.1 (.inr none) ^ m * F.1 x'

theorem MatrixLinearNs1168.add {m : ℕ} {F G : combinatoricsGraphDef_514 g} (hF : MatrixLinearNs1168 m F)
    (hG : MatrixLinearNs1168 m G) : MatrixLinearNs1168 m (F + G) := fun x x' h => by
  show _ * (F.1 x + G.1 x) = _ * (F.1 x' + G.1 x')
  rw [mul_add, mul_add, hF x x' h, hG x x' h]

theorem MatrixLinearNs1168.mul {m n : ℕ} {F G : combinatoricsGraphDef_514 g} (hF : MatrixLinearNs1168 m F)
    (hG : MatrixLinearNs1168 n G) : MatrixLinearNs1168 (m + n) (F * G) := fun x x' h => by
  show _ * (F.1 x * G.1 x) = _ * (F.1 x' * G.1 x')
  linear_combination (x'.1 (.inr none) ^ n * G.1 x) * hF x x' h + (x.1 (.inr none) ^ m * F.1 x') * hG x x' h

theorem matrix_linear_eq_lem_4442 (m : ℕ) : MatrixLinearNs1168 m (0 : combinatoricsGraphDef_514 g) := fun x x' _ => by
  show _ * 0 = _ * 0
  simp

theorem matrix_linear_eq_lem_7830 (F : combinatoricsGraphDef_64 g) : MatrixLinearNs1168 0 (combinatoricsGraphDef_602 g F) := by
  intro x x' h
  have e : (⟨fun s => x.1 (.inl s), x.2⟩ : absDef_104 g) = ⟨fun s => x'.1 (.inl s), x'.2⟩ :=
    Subtype.ext (funext fun s => h (.inl s) (by simp))
  show _ * F.1 ⟨fun s => x.1 (.inl s), x.2⟩ = _ * F.1 ⟨fun s => x'.1 (.inl s), x'.2⟩
  rw [e, pow_zero, pow_zero]

theorem matrix_linear_prop_lem_1334 (M : ℕ) (c : CoreArithmeticNs3768 g M) :
    MatrixLinearNs1168 1 (combinatoricsGraphDef_348 (g := g) M c) := by
  intro x x' h
  have e1 : (fun t => x.1 (.inl t)) = fun t => x'.1 (.inl t) := funext fun t => h _ (by simp)
  have e2 : (fun j => x.1 (.inr (some j))) = fun j => x'.1 (.inr (some j)) := funext fun j => h _ (by simp)
  show x'.1 (.inr none) ^ 1 * (x.1 (.inr none) * matrixDef_900 0 M (matrixDef_182 fun t => x.1 (.inl t))
      ((1 : ℂ) • fun j => x.1 (.inr (some j))) c) = x.1 (.inr none) ^ 1 * (x'.1 (.inr none) *
      matrixDef_900 0 M (matrixDef_182 fun t => x'.1 (.inl t)) ((1 : ℂ) • fun j => x'.1 (.inr (some j))) c)
  rw [e1, e2]
  ring

theorem card_prod_mem_lem_42 {ι : Type} (s : Finset ι) (f : ι → combinatoricsGraphDef_514 g)
    (hf : ∀ i, MatrixLinearNs1168 1 (f i)) : MatrixLinearNs1168 s.card (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using matrix_linear_eq_lem_7830 (g := g) 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact (hf a).mul ih

abbrev matrixLinearDef_170 (g : ℕ) : Subfield (CoreArithmeticStruct348 g) := (coreArithmeticDef_1292 g).fieldRange

theorem matrix_linear_eq_lem_13668 (F : combinatoricsGraphDef_64 g) :
    coreArithmeticDef_1292 g (algebraMap (combinatoricsGraphDef_64 g) (FractionRing (combinatoricsGraphDef_64 g)) F) = injDef_124 g F :=
  IsFractionRing.lift_algebraMap (g := (injDef_124 g).toRingHom) inj_eq_lem_94 F

theorem matrix_linear_eq_lem_3102 (F : combinatoricsGraphDef_64 g) :
    algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) (combinatoricsGraphDef_602 g F) = injDef_124 g F := rfl

theorem matrix_linear_ne_zero_lem_378 (F : combinatoricsGraphDef_64 g) : injDef_124 g F ∈ matrixLinearDef_170 g :=
  ⟨_, matrix_linear_eq_lem_13668 F⟩

theorem matrix_linear_exists_lem_1458 {F : combinatoricsGraphDef_64 g} (hF : F ≠ 0) : injDef_124 g F ≠ 0 := fun h =>
  hF (inj_eq_lem_94 (h.trans (map_zero (injDef_124 g)).symm))

theorem matrix_linear_ne_zero_lem_604 {r : CoreArithmeticStruct348 g} (hr : r ∈ matrixLinearDef_170 g) :
    ∃ a b : combinatoricsGraphDef_64 g, b ≠ 0 ∧ r * injDef_124 g b = injDef_124 g a := by
  obtain ⟨z, rfl⟩ := hr
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := combinatoricsGraphDef_64 g) z
  refine ⟨a, b, nonZeroDivisors.ne_zero hb, ?_⟩
  rw [map_div₀, matrix_linear_eq_lem_13668, matrix_linear_eq_lem_13668,
    div_mul_cancel₀ (injDef_124 g a) (matrix_linear_exists_lem_1458 (nonZeroDivisors.ne_zero hb))]

def IsMatrixLinearExistsPred286 (x : CoreArithmeticStruct348 g) : Prop :=
  ∃ F t : combinatoricsGraphDef_514 g, absDef_216 g t ≠ 0 ∧
    x * algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) t = algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) F

def matrixLinearDef_70 (g : ℕ) : Subring (CoreArithmeticStruct348 g) where
  carrier := {x | IsMatrixLinearExistsPred286 x}
  mul_mem' := by
    rintro x x' ⟨F, t, ht, h⟩ ⟨F', t', ht', h'⟩
    refine ⟨F * F', t * t', by rw [map_mul]; exact mul_ne_zero ht ht', ?_⟩
    rw [map_mul, map_mul, ← h, ← h']
    ring
  one_mem' := ⟨1, 1, by rw [map_one]; exact one_ne_zero, by simp⟩
  add_mem' := by
    rintro x x' ⟨F, t, ht, h⟩ ⟨F', t', ht', h'⟩
    refine ⟨F * t' + F' * t, t * t', by rw [map_mul]; exact mul_ne_zero ht ht', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']
    ring
  zero_mem' := ⟨0, 1, by rw [map_one]; exact one_ne_zero, by simp⟩
  neg_mem' := by
    rintro x ⟨F, t, ht, h⟩
    exact ⟨-F, t, ht, by rw [map_neg, ← h]; ring⟩

open Classical in
def matrixLinearDef_694 (x : CoreArithmeticStruct348 g) : CoreArithmeticStruct348 g :=
  if h : IsMatrixLinearExistsPred286 x then
    injDef_124 g (absDef_216 g h.choose) / injDef_124 g (absDef_216 g h.choose_spec.choose)
  else 0

theorem matrix_linear_eq_lem_13804 {x : CoreArithmeticStruct348 g} {F t F' t' : combinatoricsGraphDef_514 g} (ht : absDef_216 g t ≠ 0)
    (ht' : absDef_216 g t' ≠ 0)
    (h : x * algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) t = algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) F)
    (h' : x * algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) t' = algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) F') :
    injDef_124 g (absDef_216 g F) / injDef_124 g (absDef_216 g t) =
      injDef_124 g (absDef_216 g F') / injDef_124 g (absDef_216 g t') := by
  rw [div_eq_div_iff (matrix_linear_exists_lem_1458 (g := g) ht) (matrix_linear_exists_lem_1458 (g := g) ht')]
  have key : F * t' = F' * t := by
    apply IsFractionRing.injective (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g)
    rw [map_mul, map_mul, ← h, ← h']
    ring
  simpa only [map_mul] using congrArg (fun u => injDef_124 g (absDef_216 g u)) key

theorem matrix_linear_eq_lem_8506 {x : CoreArithmeticStruct348 g} {F t : combinatoricsGraphDef_514 g} (ht : absDef_216 g t ≠ 0)
    (h : x * algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) t = algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) F) :
    matrixLinearDef_694 x = injDef_124 g (absDef_216 g F) / injDef_124 g (absDef_216 g t) := by
  have hx : IsMatrixLinearExistsPred286 x := ⟨F, t, ht, h⟩
  rw [matrixLinearDef_694, dite_eq_left hx]
  exact matrix_linear_eq_lem_13804 hx.choose_spec.choose_spec.1 ht hx.choose_spec.choose_spec.2 h

theorem matrix_linear_mem_lem_2238 (F : combinatoricsGraphDef_514 g) : algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) F ∈ matrixLinearDef_70 g :=
  ⟨F, 1, by rw [map_one]; exact one_ne_zero, by simp⟩

theorem matrix_linear_eq_lem_8442 (F : combinatoricsGraphDef_514 g) :
    matrixLinearDef_694 (algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) F) = injDef_124 g (absDef_216 g F) := by
  rw [matrix_linear_eq_lem_8506 (F := F) (t := 1) (by rw [map_one]; exact one_ne_zero) (by rw [map_one, mul_one]), map_one,
    map_one, div_one]

theorem matrix_linear_eq_lem_2438 {x x' : CoreArithmeticStruct348 g} (hx : x ∈ matrixLinearDef_70 g) (hx' : x' ∈ matrixLinearDef_70 g) :
    matrixLinearDef_694 (x + x') = matrixLinearDef_694 x + matrixLinearDef_694 x' := by
  obtain ⟨F, t, ht, h⟩ := hx
  obtain ⟨F', t', ht', h'⟩ := hx'
  rw [matrix_linear_eq_lem_8506 ht h, matrix_linear_eq_lem_8506 ht' h', matrix_linear_eq_lem_8506 (F := F * t' + F' * t)
    (by rw [map_mul]; exact mul_ne_zero ht ht') (by rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']; ring)]
  have h1 := matrix_linear_exists_lem_1458 ht
  have h2 := matrix_linear_exists_lem_1458 ht'
  simp only [map_add, map_mul]
  field_simp

theorem matrix_linear_eq_lem_5406 {x x' : CoreArithmeticStruct348 g} (hx : x ∈ matrixLinearDef_70 g) (hx' : x' ∈ matrixLinearDef_70 g) :
    matrixLinearDef_694 (x * x') = matrixLinearDef_694 x * matrixLinearDef_694 x' := by
  obtain ⟨F, t, ht, h⟩ := hx
  obtain ⟨F', t', ht', h'⟩ := hx'
  rw [matrix_linear_eq_lem_8506 ht h, matrix_linear_eq_lem_8506 ht' h', matrix_linear_eq_lem_8506 (F := F * F') (by rw [map_mul]; exact mul_ne_zero ht ht')
    (by rw [map_mul, map_mul, ← h, ← h']; ring), map_mul, map_mul, map_mul, map_mul, mul_div_mul_comm]

theorem sum_mem_lem_1510 {ι : Type} (s : Finset ι) (f : ι → CoreArithmeticStruct348 g) (hf : ∀ i ∈ s, f i ∈ matrixLinearDef_70 g) :
    matrixLinearDef_694 (∑ i ∈ s, f i) = ∑ i ∈ s, matrixLinearDef_694 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using matrix_linear_eq_lem_8442 (g := g) 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, matrix_linear_eq_lem_2438 (hf a (Finset.mem_insert_self a s))
      (sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)), ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem matrix_linear_mem_lem_1980 {r : CoreArithmeticStruct348 g} (hr : r ∈ matrixLinearDef_170 g) :
    r ∈ matrixLinearDef_70 g ∧ matrixLinearDef_694 r = r := by
  obtain ⟨a, b, hb, hab⟩ := matrix_linear_ne_zero_lem_604 hr
  have hb' : absDef_216 g (combinatoricsGraphDef_602 g b) ≠ 0 := by rwa [core_arithmetic_eq_lem_11242]
  refine ⟨⟨combinatoricsGraphDef_602 g a, combinatoricsGraphDef_602 g b, hb', hab⟩, ?_⟩
  rw [matrix_linear_eq_lem_8506 (F := combinatoricsGraphDef_602 g a) hb' hab, core_arithmetic_eq_lem_11242, core_arithmetic_eq_lem_11242, ← hab,
    mul_div_cancel_right₀ r (matrix_linear_exists_lem_1458 hb)]

theorem matrix_linear_mem_lem_2656 (j : Fin g) {x : CoreArithmeticStruct348 g} (hx : x ∈ matrixLinearDef_70 g) :
    coreArithmeticDef_2636 j x ∈ matrixLinearDef_70 g := by
  obtain ⟨F, t, ht, h⟩ := hx
  refine ⟨t * combinatoricsGraphDef_480 j F - F * combinatoricsGraphDef_480 j t, t * t, by rw [map_mul]; exact mul_ne_zero ht ht, ?_⟩
  have hd := congrArg (coreArithmeticDef_2636 j) h
  simp only [Derivation.leibniz, matrix_linear_eq_zero_lem_1430, smul_eq_mul] at hd
  rw [map_sub, map_mul, map_mul, map_mul, ← h]
  linear_combination (algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) t) * hd

theorem det_mem_of_matrix_lem_34 {K : Type} [Field K] (S : Subfield K) {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (hA : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  rw [Matrix.det_apply]
  exact sum_mem fun σ _ => by rw [Units.smul_def]; exact zsmul_mem (prod_mem fun i _ => hA _ _) _

def matrixLinearDef_400 (l : List (Fin g)) (x : CoreArithmeticStruct348 g) : CoreArithmeticStruct348 g :=
  l.foldr (fun j h => coreArithmeticDef_2636 j h) x

theorem matrix_linear_eq_lem_7958 (l : List (Fin g)) (j : Fin g) (x : CoreArithmeticStruct348 g) :
    matrixLinearDef_400 (l ++ [j]) x = matrixLinearDef_400 l (coreArithmeticDef_2636 j x) := by
  simp [matrixLinearDef_400, List.foldr_append]

theorem matrix_linear_eq_lem_6782 (l : List (Fin g)) (x x' : CoreArithmeticStruct348 g) :
    matrixLinearDef_400 l (x + x') = matrixLinearDef_400 l x + matrixLinearDef_400 l x' := by
  induction l with
  | nil => rfl
  | cons j l ih => exact (congrArg (coreArithmeticDef_2636 j) ih).trans (map_add _ _ _)

theorem matrix_linear_eq_lem_9198 (l : List (Fin g)) (F : combinatoricsGraphDef_514 g) :
    matrixLinearDef_400 l (algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) F) =
      algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) (l.foldr (fun j G => combinatoricsGraphDef_480 j G) F) := by
  induction l with
  | nil => rfl
  | cons j l ih => exact (congrArg (coreArithmeticDef_2636 j) ih).trans (matrix_linear_eq_zero_lem_1430 _ _)

theorem matrix_linear_mem_lem_1538 (l : List (Fin g)) {x : CoreArithmeticStruct348 g} (hx : x ∈ matrixLinearDef_70 g) :
    matrixLinearDef_400 l x ∈ matrixLinearDef_70 g := by
  induction l with
  | nil => exact hx
  | cons j l ih => exact matrix_linear_mem_lem_2656 j ih

theorem matrix_linear_eq_zero_lem_28 {a h : CoreArithmeticStruct348 g} (ha : a ∈ matrixLinearDef_70 g) (hh : h ∈ matrixLinearDef_70 g)
    (matrix_eq_zero_lem_168 : ∀ l, matrixLinearDef_694 (matrixLinearDef_400 l h) = 0) (l : List (Fin g)) : matrixLinearDef_694 (matrixLinearDef_400 l (a * h)) = 0 := by
  induction l using List.reverseRecOn generalizing a h with
  | nil => exact (matrix_linear_eq_lem_5406 ha hh).trans (by rw [show matrixLinearDef_694 h = 0 from matrix_eq_zero_lem_168 [], mul_zero])
  | append_singleton l j ih =>
    have h_step_hyp_60666 := matrix_linear_mem_lem_2656 j hh
    have hda := matrix_linear_mem_lem_2656 j ha
    rw [matrix_linear_eq_lem_7958, Derivation.leibniz, smul_eq_mul, smul_eq_mul, matrix_linear_eq_lem_6782,
      matrix_linear_eq_lem_2438 (matrix_linear_mem_lem_1538 l (mul_mem ha h_step_hyp_60666)) (matrix_linear_mem_lem_1538 l (mul_mem hh hda)),
      ih ha h_step_hyp_60666 (fun l' => by rw [← matrix_linear_eq_lem_7958]; exact matrix_eq_zero_lem_168 _), mul_comm h, ih hda hh matrix_eq_zero_lem_168, add_zero]

theorem sum_exists_of_inj_lem {A L ι Λ : Type} [CommRing A] [IsDomain A] [Field L] [Algebra A L]
    (hA : Function.Injective (algebraMap A L)) [DecidableEq ι] (s : Finset ι) (w : ι → Λ → A) (c : ι → L)
    (hc : ∃ i ∈ s, c i ≠ 0) (h : ∀ p, ∑ i ∈ s, c i * algebraMap A L (w i p) = 0) :
    ∃ b : ι → A, (∃ i ∈ s, b i ≠ 0) ∧ ∀ p, ∑ i ∈ s, b i * w i p = 0 := by
  induction s using Finset.induction_on generalizing w c with
  | empty => simp at hc
  | insert j s hj ih =>
    have coeff_ne_zero_of_val_lem : ∀ i ∈ s, i ≠ j := fun i hi => ne_of_mem_of_not_mem hi hj
    by_cases hw : ∀ p, w j p = 0
    · refine ⟨Pi.single j 1, ⟨j, Finset.mem_insert_self j s, by simp⟩, fun p => ?_⟩
      rw [Finset.sum_insert hj, hw p, mul_zero, zero_add]
      exact Finset.sum_eq_zero fun i hi => by rw [Pi.single_eq_of_ne (coeff_ne_zero_of_val_lem i hi), zero_mul]
    push Not at hw
    obtain ⟨p₀, ha⟩ := hw
    by_cases hcs : ∃ i ∈ s, c i ≠ 0
    · obtain ⟨b', ⟨i₀, hi₀, hb'⟩, hrel⟩ := ih (fun i p => w j p₀ * w i p - w j p * w i p₀) c hcs fun p => by
        have e1 := h p
        have e0 := h p₀
        rw [Finset.sum_insert hj] at e1 e0
        simp only [map_sub, map_mul, mul_sub, Finset.sum_sub_distrib, mul_left_comm (c _), ← Finset.mul_sum]
        linear_combination (algebraMap A L (w j p₀)) * e1 - (algebraMap A L (w j p)) * e0
      refine ⟨fun i => if i = j then -∑ k ∈ s, b' k * w k p₀ else w j p₀ * b' i,
        ⟨i₀, Finset.mem_insert_of_mem hi₀, by simp only [ite_eq_right (coeff_ne_zero_of_val_lem i₀ hi₀)]; exact mul_ne_zero ha hb'⟩, fun p => ?_⟩
      have e := hrel p
      simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (b' _), ← Finset.mul_sum] at e
      have witt_subspace_eq_lem_2272 : ∑ i ∈ s, (if i = j then -∑ k ∈ s, b' k * w k p₀ else w j p₀ * b' i) * w i p =
          w j p₀ * ∑ i ∈ s, b' i * w i p := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (coeff_ne_zero_of_val_lem i hi), mul_assoc]
      dsimp only
      rw [Finset.sum_insert hj, ite_eq_left rfl, witt_subspace_eq_lem_2272]
      linear_combination e
    · push Not at hcs
      obtain ⟨i, hi, hci⟩ := hc
      obtain rfl : i = j := (Finset.mem_insert.1 hi).resolve_right fun h' => hci (hcs i h')
      have e0 := h p₀
      rw [Finset.sum_insert hj, Finset.sum_eq_zero fun k hk => by rw [hcs k hk, zero_mul], add_zero] at e0
      exact absurd e0 (mul_ne_zero hci fun h0 => ha (hA (h0.trans (map_zero _).symm)))


end Arithmetic2.AbelianHeights
