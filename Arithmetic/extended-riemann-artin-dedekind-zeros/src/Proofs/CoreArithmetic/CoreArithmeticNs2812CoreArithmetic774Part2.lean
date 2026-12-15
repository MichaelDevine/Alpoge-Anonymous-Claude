module
public import Proofs.ConvexMeasure.MatrixLinearNs370Det2Part2
public import Proofs.PolynomialRings.CoreArithmeticNs2812ContractCoreArithmeticNs82Part2

@[expose] public section

open scoped TensorProduct BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2812
open Matrix
variable {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
variable {P R : Type} [CommRing P] [Algebra K P] [CommRing R] [Algebra K R]

def coreArithmeticDef_774 (A : Type) [Ring A] [Algebra K A] (φ : P →ₐ[K] R) : (P ⊗[K] A)ˣ →* (R ⊗[K] A)ˣ :=
  Units.map (push A φ : P ⊗[K] A →* R ⊗[K] A)

def const (R : Type) [CommRing R] [Algebra K R] : Aˣ →* (R ⊗[K] A)ˣ :=
  Units.map ((Algebra.TensorProduct.includeRight : A →ₐ[K] R ⊗[K] A) : A →* R ⊗[K] A)

@[simp] theorem core_arithmetic_eq_lem_19668 (φ : P →ₐ[K] R) (z : (P ⊗[K] A)ˣ) : (coreArithmeticDef_774 A φ z).1 = push A φ z.1 := rfl
@[simp] theorem core_arithmetic_eq_lem_22354 (a : Aˣ) : (const (K := K) R a).1 = (1 : R) ⊗ₜ a.1 := rfl

theorem CoreArithmeticNs82.core_arithmetic_eq_lem_4892 (hP : CoreArithmeticNs82 K P) {z z' : (P ⊗[K] A)ˣ}
    (h : ∀ φ : P →ₐ[K] K, coreArithmeticDef_774 A φ z = coreArithmeticDef_774 A φ z') : z = z' :=
  Units.ext (hP.ext fun φ => by rw [← core_arithmetic_eq_lem_19668, ← core_arithmetic_eq_lem_19668, h φ])

private theorem transfer [Infinite K]
    (f g : ∀ (R : Type) [CommRing R] [Algebra K R], Rˣ → Rˣ → R → R → R ⊗[K] A)
    (hf : ∀ (R : Type) [CommRing R] [Algebra K R] (φ : GeneralPosition K →ₐ[K] R) s t a b,
      push A φ (f (GeneralPosition K) s t a b) =
        f R (Units.map (φ : GeneralPosition K →* R) s) (Units.map (φ : GeneralPosition K →* R) t) (φ a) (φ b))
    (hg : ∀ (R : Type) [CommRing R] [Algebra K R] (φ : GeneralPosition K →ₐ[K] R) s t a b,
      push A φ (g (GeneralPosition K) s t a b) =
        g R (Units.map (φ : GeneralPosition K →* R) s) (Units.map (φ : GeneralPosition K →* R) t) (φ a) (φ b))
    (hK : ∀ s t a b, f K s t a b = g K s t a b) (R : Type) [CommRing R] [Algebra K R]
    (s t : Rˣ) (a b : R) :
    f R s t a b = g R s t a b := by
  obtain ⟨φ, s', t', a', b', rfl, rfl, rfl, rfl⟩ := mvpoly_poly_eq_zero_lem_108 (K := K) s t a b
  rw [← hf, ← hg]
  exact congrArg _ (polynomial_rings_eq_lem_6464.ext fun ψ => by rw [hf, hg, hK])

structure CoreArithmeticNs496 (K A : Type) [Field K] [Ring A] [Algebra K A] where
  N : ℕ
  U : ℕ → A
  e : K → Aˣ
  core_arithmetic_prop_lem_1244 : ∀ a b, e (a + b) = e a * e b
  polynomial_rings_iff_lem_178 : ∀ a, (e a).1 = ∑ l ∈ Finset.range N, a ^ l • U l

namespace CoreArithmeticNs496
variable (p : CoreArithmeticNs496 K A)

def sumDef_340 (α : R) : R ⊗[K] A := ∑ l ∈ Finset.range p.N, (α ^ l) ⊗ₜ p.U l

theorem core_arithmetic_eq_lem_19430 (φ : P →ₐ[K] R) (α : P) : push A φ (p.sumDef_340 α) = p.sumDef_340 (φ α) := by
  simp [sumDef_340, map_sum]

theorem core_arithmetic_eq_lem_16536 (a : K) : (p.sumDef_340 (algebraMap K R a) : R ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := by
  rw [sumDef_340, p.polynomial_rings_iff_lem_178, TensorProduct.tmul_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [← map_pow, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

theorem core_arithmetic_eq_lem_5830 (a : K) : (p.sumDef_340 a : K ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := p.core_arithmetic_eq_lem_16536 (R := K) a

private theorem supp_coeff_eq_zero_of_mvpoly_poly_lem : p.e 0 = 1 := by simpa using p.core_arithmetic_prop_lem_1244 0 0

theorem core_arithmetic_eq_lem_8326 : (p.sumDef_340 (0 : R) : R ⊗[K] A) = 1 := by
  rw [← map_zero (algebraMap K R), core_arithmetic_eq_lem_16536, supp_coeff_eq_zero_of_mvpoly_poly_lem]
  rfl

theorem core_arithmetic_eq_lem_23480 [Infinite K] (a b : R) : (p.sumDef_340 (a + b) : R ⊗[K] A) = p.sumDef_340 a * p.sumDef_340 b :=
  transfer (fun _ _ _ _ _ a b => p.sumDef_340 (a + b)) (fun _ _ _ _ _ a b => p.sumDef_340 a * p.sumDef_340 b)
    (fun _ _ _ φ _ _ a b => by rw [core_arithmetic_eq_lem_19430, map_add])
    (fun _ _ _ φ _ _ a b => by rw [map_mul, core_arithmetic_eq_lem_19430, core_arithmetic_eq_lem_19430])
    (fun _ _ a b => by
      rw [core_arithmetic_eq_lem_5830, core_arithmetic_eq_lem_5830, core_arithmetic_eq_lem_5830, p.core_arithmetic_prop_lem_1244, Units.val_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul])
    R 1 1 a b

def tensor_liouville_prop_lem_2 [Infinite K] (α : R) : (R ⊗[K] A)ˣ :=
  ⟨p.sumDef_340 α, p.sumDef_340 (-α), by rw [← p.core_arithmetic_eq_lem_23480, add_neg_cancel, p.core_arithmetic_eq_lem_8326],
    by rw [← p.core_arithmetic_eq_lem_23480, neg_add_cancel, p.core_arithmetic_eq_lem_8326]⟩

variable [Infinite K]
@[simp] theorem core_arithmetic_eq_lem_3768 (α : R) : (p.tensor_liouville_prop_lem_2 α).1 = p.sumDef_340 α := rfl
theorem combinatorics_graph_eq_lem_2092 (a b : R) : p.tensor_liouville_prop_lem_2 (a + b) = p.tensor_liouville_prop_lem_2 a * p.tensor_liouville_prop_lem_2 b := Units.ext (p.core_arithmetic_eq_lem_23480 a b)
theorem core_arithmetic_eq_lem_13100 (φ : P →ₐ[K] R) (α : P) : coreArithmeticDef_774 A φ (p.tensor_liouville_prop_lem_2 α) = p.tensor_liouville_prop_lem_2 (φ α) :=
  Units.ext (by rw [core_arithmetic_eq_lem_19668, core_arithmetic_eq_lem_3768, core_arithmetic_eq_lem_3768, core_arithmetic_eq_lem_19430])
theorem core_arithmetic_eq_lem_15116 (a : K) : p.tensor_liouville_prop_lem_2 (algebraMap K R a) = const R (p.e a) :=
  Units.ext (by rw [core_arithmetic_eq_lem_3768, core_arithmetic_eq_lem_22354, core_arithmetic_eq_lem_16536])
theorem core_arithmetic_eq_lem_6964 (a : K) : p.tensor_liouville_prop_lem_2 a = const K (p.e a) :=
  Units.ext (by rw [core_arithmetic_eq_lem_3768, core_arithmetic_eq_lem_22354, core_arithmetic_eq_lem_5830])
end CoreArithmeticNs496

def coreArithmeticDef_1084 {G : Type} [Group G] (u v : R → G) (t : Rˣ) : G := u t * v (-(t⁻¹ : Rˣ)) * u t

theorem matrix_eq_lem_246 {F G : Type} [Field F] [Group G] (u v : F → G) (t : Fˣ) :
    convexMeasureDef_324 u v t = coreArithmeticDef_1084 u v t := by
  simp [convexMeasureDef_324, coreArithmeticDef_1084]

theorem matrix_eq_lem_988 {g h : SpecialLinearGroup (Fin 2) R} (e : (g : Matrix (Fin 2) (Fin 2) R) = h) :
    g = h := Subtype.ext e
theorem matrix_eq_lem_1576 (a : R) : (detDef_2 a : Matrix (Fin 2) (Fin 2) R) = !![1, 0; a, 1] := rfl
theorem matrix_eq_lem_1834 (a : R) : (detDef_8 a : Matrix (Fin 2) (Fin 2) R) = !![1, a; 0, 1] := rfl
theorem matrix_eq_lem_962 (t : Rˣ) :
    (detDef_24 t : Matrix (Fin 2) (Fin 2) R) = !![((t⁻¹ : Rˣ) : R), 0; 0, (t : R)] := rfl

private theorem matrix_eq_lem_536 (g k : SpecialLinearGroup (Fin 2) R) (i j : Fin 2) :
    ((g * k : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) i j =
      (g : Matrix (Fin 2) (Fin 2) R) i 0 * (k : Matrix (Fin 2) (Fin 2) R) 0 j +
        (g : Matrix (Fin 2) (Fin 2) R) i 1 * (k : Matrix (Fin 2) (Fin 2) R) 1 j := by
  change (g.1 * k.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

theorem core_arithmetic_eq_lem_21118 (a b : R) : detDef_2 (a + b) = detDef_2 a * detDef_2 b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix_eq_lem_536, matrix_eq_lem_1576]

theorem core_arithmetic_eq_lem_9800 (a b : R) : detDef_8 (a + b) = detDef_8 a * detDef_8 b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix_eq_lem_536, matrix_eq_lem_1834, add_comm]

theorem matrix_lt_lem_80 (f : P →+* R) (a : P) : SpecialLinearGroup.map f (detDef_2 a) = detDef_2 (f a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix_eq_lem_1576, SpecialLinearGroup.map_apply_coe]

theorem matrix_lt_lem_94 (f : P →+* R) (a : P) : SpecialLinearGroup.map f (detDef_8 a) = detDef_8 (f a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix_eq_lem_1834, SpecialLinearGroup.map_apply_coe]

theorem matrix_eq_lem_1074 (t : Rˣ) :
    ((coreArithmeticDef_1084 detDef_2 detDef_8 t : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      !![0, -((t⁻¹ : Rˣ) : R); (t : R), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coreArithmeticDef_1084, matrix_eq_lem_536, matrix_eq_lem_1576, matrix_eq_lem_1834]

theorem core_arithmetic_eq_lem_9076 (t : Rˣ) (a : R) :
    coreArithmeticDef_1084 detDef_2 detDef_8 t * detDef_2 a = detDef_8 (-a * (t⁻¹ : Rˣ) ^ 2) * coreArithmeticDef_1084 detDef_2 detDef_8 t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix_eq_lem_536, matrix_eq_lem_1074, matrix_eq_lem_1576, matrix_eq_lem_1834]
  linear_combination (-((t⁻¹ : Rˣ) * a)) * t.inv_mul

theorem core_arithmetic_eq_lem_11290 (t : Rˣ) (b : R) :
    coreArithmeticDef_1084 detDef_2 detDef_8 t * detDef_8 b = detDef_2 (-(t ^ 2 * b)) * coreArithmeticDef_1084 detDef_2 detDef_8 t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix_eq_lem_536, matrix_eq_lem_1074, matrix_eq_lem_1576, matrix_eq_lem_1834]
  linear_combination (-((t : R) * b)) * t.mul_inv

theorem core_arithmetic_eq_lem_10392 (t : Rˣ) : coreArithmeticDef_1084 detDef_2 detDef_8 t * (coreArithmeticDef_1084 detDef_2 detDef_8 1)⁻¹ = detDef_24 t := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix_eq_lem_536, matrix_eq_lem_1074, matrix_eq_lem_962]

theorem core_arithmetic_eq_lem_10120 (s t : Rˣ) : detDef_24 (s * t) = detDef_24 s * detDef_24 t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix_eq_lem_536, matrix_eq_lem_962, mul_comm]

structure CoreArithmeticNs42 (K A : Type) [Field K] [Ring A] [Algebra K A] where
  ρ : SpecialLinearGroup (Fin 2) K →* Aˣ
  u : CoreArithmeticNs496 K A
  v : CoreArithmeticNs496 K A
  prop_fld_174 : ∀ a, u.e a = ρ (detDef_2 a)
  prop_fld_652 : ∀ a, v.e a = ρ (detDef_8 a)

namespace CoreArithmeticNs42
variable [Infinite K] (r : CoreArithmeticNs42 K A)

def n₀ (t : Rˣ) : (R ⊗[K] A)ˣ := coreArithmeticDef_1084 r.u.tensor_liouville_prop_lem_2 r.v.tensor_liouville_prop_lem_2 t

theorem core_arithmetic_eq_lem_2630 (φ : P →ₐ[K] R) (t : Pˣ) :
    coreArithmeticDef_774 A φ (r.n₀ t) = r.n₀ (Units.map (φ : P →* R) t) := by
  simp [n₀, coreArithmeticDef_1084, CoreArithmeticNs496.core_arithmetic_eq_lem_13100, Units.coe_map_inv]

theorem core_arithmetic_eq_lem_2820 (t : Kˣ) : r.n₀ t = const K (r.ρ (coreArithmeticDef_1084 detDef_2 detDef_8 t)) := by
  simp only [n₀, coreArithmeticDef_1084, CoreArithmeticNs496.core_arithmetic_eq_lem_6964, r.prop_fld_174, r.prop_fld_652, map_mul]

theorem core_arithmetic_eq_lem_5746 (t : Rˣ) (a : R) : r.n₀ t * r.u.tensor_liouville_prop_lem_2 a = r.v.tensor_liouville_prop_lem_2 (-a * (t⁻¹ : Rˣ) ^ 2) * r.n₀ t :=
  Units.ext <| transfer (fun _ _ _ _ t a _ => (r.n₀ t * r.u.tensor_liouville_prop_lem_2 a).1)
    (fun R _ _ _ t a _ => (r.v.tensor_liouville_prop_lem_2 (-a * (t⁻¹ : Rˣ) ^ 2) * r.n₀ t).1)
    (fun _ _ _ φ _ t a _ => by rw [← core_arithmetic_eq_lem_19668, map_mul, r.core_arithmetic_eq_lem_2630, r.u.core_arithmetic_eq_lem_13100])
    (fun _ _ _ φ _ t a _ => by
      rw [← core_arithmetic_eq_lem_19668, map_mul, r.core_arithmetic_eq_lem_2630, r.v.core_arithmetic_eq_lem_13100]
      simp)
    (fun _ t a _ => by
      rw [r.core_arithmetic_eq_lem_2820, r.u.core_arithmetic_eq_lem_6964, r.v.core_arithmetic_eq_lem_6964, r.prop_fld_174, r.prop_fld_652]
      simp only [← map_mul, core_arithmetic_eq_lem_9076])
    R 1 t a 0

theorem core_arithmetic_eq_lem_9554 (t : Rˣ) (b : R) : r.n₀ t * r.v.tensor_liouville_prop_lem_2 b = r.u.tensor_liouville_prop_lem_2 (-(t ^ 2 * b)) * r.n₀ t :=
  Units.ext <| transfer (fun _ _ _ _ t b _ => (r.n₀ t * r.v.tensor_liouville_prop_lem_2 b).1)
    (fun _ _ _ _ t b _ => (r.u.tensor_liouville_prop_lem_2 (-(t ^ 2 * b)) * r.n₀ t).1)
    (fun _ _ _ φ _ t b _ => by rw [← core_arithmetic_eq_lem_19668, map_mul, r.core_arithmetic_eq_lem_2630, r.v.core_arithmetic_eq_lem_13100])
    (fun _ _ _ φ _ t b _ => by
      rw [← core_arithmetic_eq_lem_19668, map_mul, r.core_arithmetic_eq_lem_2630, r.u.core_arithmetic_eq_lem_13100]
      simp)
    (fun _ t b _ => by
      rw [r.core_arithmetic_eq_lem_2820, r.u.core_arithmetic_eq_lem_6964, r.v.core_arithmetic_eq_lem_6964, r.prop_fld_174, r.prop_fld_652]
      simp only [← map_mul, core_arithmetic_eq_lem_11290])
    R 1 t b 0

def h₀ (t : Rˣ) : (R ⊗[K] A)ˣ := r.n₀ t * (r.n₀ 1)⁻¹

theorem core_arithmetic_eq_lem_10202 (φ : P →ₐ[K] R) (t : Pˣ) :
    coreArithmeticDef_774 A φ (r.h₀ t) = r.h₀ (Units.map (φ : P →* R) t) := by
  simp [h₀, core_arithmetic_eq_lem_2630]

theorem core_arithmetic_eq_lem_24238 (t : Kˣ) : r.h₀ t = const K (r.ρ (detDef_24 t)) := by
  simp only [h₀, core_arithmetic_eq_lem_2820, ← map_inv, ← map_mul, core_arithmetic_eq_lem_10392]

theorem core_arithmetic_eq_lem_12958 (s t : Rˣ) : r.h₀ (s * t) = r.h₀ s * r.h₀ t :=
  Units.ext <| transfer (fun _ _ _ s t _ _ => (r.h₀ (s * t)).1)
    (fun _ _ _ s t _ _ => (r.h₀ s * r.h₀ t).1)
    (fun _ _ _ φ s t _ _ => by rw [← core_arithmetic_eq_lem_19668, r.core_arithmetic_eq_lem_10202, map_mul])
    (fun _ _ _ φ s t _ _ => by rw [← core_arithmetic_eq_lem_19668, map_mul, r.core_arithmetic_eq_lem_10202, r.core_arithmetic_eq_lem_10202])
    (fun s t _ _ => by rw [core_arithmetic_eq_lem_24238, core_arithmetic_eq_lem_24238, core_arithmetic_eq_lem_24238, core_arithmetic_eq_lem_10120, map_mul, map_mul])
    R s t 0 0

theorem sum_mem_lem_888 (I : Finset ℤ) (w : ℤ → ℤ) (π : ℤ → A)
    (h : ∀ t : Kˣ, (r.ρ (detDef_24 t)).1 = ∑ i ∈ I, (t : K) ^ w i • π i) (t : Rˣ) :
    (r.h₀ t).1 = ∑ i ∈ I, ((t ^ w i : Rˣ) : R) ⊗ₜ π i :=
  transfer (fun _ _ _ _ t _ _ => (r.h₀ t).1)
    (fun R _ _ _ t _ _ => ∑ i ∈ I, ((t ^ w i : Rˣ) : R) ⊗ₜ π i)
    (fun _ _ _ φ _ t _ _ => by rw [← core_arithmetic_eq_lem_19668, r.core_arithmetic_eq_lem_10202])
    (fun _ _ _ φ _ t _ _ => by
      simp only [map_sum, polynomial_rings_eq_lem_928, ← map_zpow, Units.coe_map, MonoidHom.coe_coe])
    (fun _ t _ _ => by
      rw [core_arithmetic_eq_lem_24238, core_arithmetic_eq_lem_22354, h t, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one, Units.val_zpow_eq_zpow_val])
    R 1 t 0 0

theorem polynomial_rings_exists_lem_518 (F : Type) [Field F] [Algebra K F] :
    ∃ ϱ : SpecialLinearGroup (Fin 2) F →* (F ⊗[K] A)ˣ, (∀ a, ϱ (detDef_2 a) = r.u.tensor_liouville_prop_lem_2 a) ∧
      (∀ b, ϱ (detDef_8 b) = r.v.tensor_liouville_prop_lem_2 b) ∧ (∀ t, ϱ (detDef_24 t) = r.h₀ t) ∧
      ∀ g, ϱ (SpecialLinearGroup.map (algebraMap K F) g) = const F (r.ρ g) := by
  have hw : ∀ t : Fˣ, convexMeasureDef_324 r.u.tensor_liouville_prop_lem_2 r.v.tensor_liouville_prop_lem_2 (t : F) = r.n₀ t := fun t => matrix_eq_lem_246 _ _ t
  obtain ⟨ϱ, hl, hu⟩ := convex_measure_prop_lem_1228 (F := F) r.u.tensor_liouville_prop_lem_2 r.v.tensor_liouville_prop_lem_2 r.u.combinatorics_graph_eq_lem_2092 r.v.combinatorics_graph_eq_lem_2092
    (fun t ht a => by
      rw [← Units.val_mk0 ht, hw, r.core_arithmetic_eq_lem_5746]
      simp [div_eq_mul_inv])
    (fun t ht b => by rw [← Units.val_mk0 ht, hw, r.core_arithmetic_eq_lem_9554])
    (fun s hs t ht => by
      rw [← Units.val_mk0 hs, ← Units.val_mk0 ht, ← Units.val_one, ← Units.val_mul]
      simp only [hw]
      exact (r.core_arithmetic_eq_lem_12958 _ _).symm)
  have hd : ∀ t, ϱ (detDef_24 t) = r.h₀ t := fun t => by
    simp [← core_arithmetic_eq_lem_10392, coreArithmeticDef_1084, hl, hu, h₀, n₀]
  refine ⟨ϱ, hl, hu, hd, fun g => DFunLike.congr_fun
    (MonoidHom.eq_of_eqOn_dense (convex_measure_prop_lem_494 (A := K))
      (f := ϱ.comp (SpecialLinearGroup.map (algebraMap K F))) (g := (const F).comp r.ρ) ?_) g⟩
  rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
  · simp [matrix_lt_lem_80, hl, r.u.core_arithmetic_eq_lem_15116, r.prop_fld_174]
  · simp [matrix_lt_lem_94, hu, r.v.core_arithmetic_eq_lem_15116, r.prop_fld_652]
end CoreArithmeticNs42
end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2812
