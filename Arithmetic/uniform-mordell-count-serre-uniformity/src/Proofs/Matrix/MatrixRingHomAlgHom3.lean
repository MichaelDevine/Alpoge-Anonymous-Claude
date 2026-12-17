module

public import Proofs.Measure.MeasurePolyMatrix
public import Proofs.MvPolynomial.MvpolyLinearMapLocalization

@[expose] public section

open scoped TensorProduct BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.aux_sym_7583
open Matrix
variable {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
variable {P R : Type} [CommRing P] [Algebra K P] [CommRing R] [Algebra K R]

def algHomDef_69 (A : Type) [Ring A] [Algebra K A] (φ : P →ₐ[K] R) : (P ⊗[K] A)ˣ →* (R ⊗[K] A)ˣ :=
  Units.map (push A φ : P ⊗[K] A →* R ⊗[K] A)

def const (R : Type) [CommRing R] [Algebra K R] : Aˣ →* (R ⊗[K] A)ˣ :=
  Units.map ((Algebra.TensorProduct.includeRight : A →ₐ[K] R ⊗[K] A) : A →* R ⊗[K] A)

@[simp] theorem eq_of_alg_hom_lem_230 (φ : P →ₐ[K] R) (z : (P ⊗[K] A)ˣ) : (algHomDef_69 A φ z).1 = push A φ z.1 := rfl
@[simp] theorem aux_eq_lem_14414 (a : Aˣ) : (const (K := K) R a).1 = (1 : R) ⊗ₜ a.1 := rfl

theorem AuxNs163.aux_eq_lem_3290 (hP : AuxNs163 K P) {z z' : (P ⊗[K] A)ˣ} (h : ∀ φ : P →ₐ[K] K, algHomDef_69 A φ z = algHomDef_69 A φ z') : z = z' :=
  Units.ext (hP.ext fun φ => congrArg Units.val (h φ))

structure AuxNs957 (K A : Type) [Field K] [Ring A] [Algebra K A] where
  N : ℕ
  U : ℕ → A
  e : K → Aˣ
  aux_sym_3639 : ∀ a b, e (a + b) = e a * e b
  aux_sym_3761 : ∀ a, (e a).1 = ∑ l ∈ Finset.range N, a ^ l • U l

namespace AuxNs957
variable (p : AuxNs957 K A)

def aux_sym_5695 (α : R) : R ⊗[K] A := ∑ l ∈ Finset.range p.N, (α ^ l) ⊗ₜ p.U l

theorem eq_of_alg_hom_lem_226 (φ : P →ₐ[K] R) (α : P) : push A φ (p.aux_sym_5695 α) = p.aux_sym_5695 (φ α) := by
  simp [aux_sym_5695, map_sum]

theorem alg_hom_eq_lem_259 (a : K) : (p.aux_sym_5695 (algebraMap K R a) : R ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := by
  rw [p.aux_sym_3761, TensorProduct.tmul_sum, aux_sym_5695]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← TensorProduct.smul_tmul, ← map_pow, Algebra.algebraMap_eq_smul_one]

theorem aux_eq_lem_3849 (a : K) : (p.aux_sym_5695 a : K ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := p.alg_hom_eq_lem_259 a

theorem aux_eq_lem_5374 : (p.aux_sym_5695 (0 : R) : R ⊗[K] A) = 1 := by
  have h : p.e 0 = 1 := by simpa using p.aux_sym_3639 0 0
  have := p.alg_hom_eq_lem_259 (R := R) 0
  rwa [map_zero, h] at this

theorem aux_eq_lem_15177 [Infinite K] (a b : R) : (p.aux_sym_5695 (a + b) : R ⊗[K] A) = p.aux_sym_5695 a * p.aux_sym_5695 b := by
  obtain ⟨φ, -, -, a', b', -, -, rfl, rfl⟩ := aux_lem_9777 (K := K) 1 1 a b
  have : (p.aux_sym_5695 (a' + b') : AuxStruct27 K ⊗[K] A) = p.aux_sym_5695 a' * p.aux_sym_5695 b' := aux_lem_28897.ext fun ψ => by
    simp [eq_of_alg_hom_lem_226, aux_eq_lem_3849, p.aux_sym_3639]
  simpa [eq_of_alg_hom_lem_226] using congrArg (push A φ) this

def aux_sym_303 [Infinite K] (α : R) : (R ⊗[K] A)ˣ :=
  ⟨p.aux_sym_5695 α, p.aux_sym_5695 (-α), by rw [← aux_eq_lem_15177, add_neg_cancel, aux_eq_lem_5374], by rw [← aux_eq_lem_15177, neg_add_cancel, aux_eq_lem_5374]⟩

variable [Infinite K]
@[simp] theorem aux_eq_lem_2565 (α : R) : (p.aux_sym_303 α).1 = p.aux_sym_5695 α := rfl
theorem aux_lem_11522 (a b : R) : p.aux_sym_303 (a + b) = p.aux_sym_303 a * p.aux_sym_303 b := Units.ext (p.aux_eq_lem_15177 a b)
theorem eq_of_alg_hom_lem_159 (φ : P →ₐ[K] R) (α : P) : algHomDef_69 A φ (p.aux_sym_303 α) = p.aux_sym_303 (φ α) := Units.ext (p.eq_of_alg_hom_lem_226 φ α)
theorem alg_hom_eq_lem_234 (a : K) : p.aux_sym_303 (algebraMap K R a) = const R (p.e a) := Units.ext (p.alg_hom_eq_lem_259 a)
theorem aux_eq_lem_4525 (a : K) : p.aux_sym_303 a = const K (p.e a) := p.alg_hom_eq_lem_234 a
end AuxNs957

def auxDef_5152 {G : Type} [Group G] (u v : R → G) (t : Rˣ) : G := u t * v (-(t⁻¹ : Rˣ)) * u t

theorem aux_eq_lem_1140 {F G : Type} [Field F] [Group G] (u v : F → G) (t : Fˣ) : aux_sym_4088 u v t = auxDef_5152 u v t := by
  simp [aux_sym_4088, auxDef_5152]

theorem eq_of_matrix_lem_306 {g h : SpecialLinearGroup (Fin 2) R} (e : (g : Matrix (Fin 2) (Fin 2) R) = h) : g = h :=
  Subtype.ext e
theorem matrix_eq_lem_174 (a : R) : (auxDef_1167 a : Matrix (Fin 2) (Fin 2) R) = !![1, 0; a, 1] := rfl
theorem matrix_eq_lem_207 (a : R) : (auxDef_6312 a : Matrix (Fin 2) (Fin 2) R) = !![1, a; 0, 1] := rfl
theorem matrix_eq_lem_106 (t : Rˣ) : (auxDef_11672 t : Matrix (Fin 2) (Fin 2) R) = !![((t⁻¹ : Rˣ) : R), 0; 0, (t : R)] := rfl

theorem aux_eq_lem_13587 (a b : R) : auxDef_1167 (a + b) = auxDef_1167 a * auxDef_1167 b := by
  apply eq_of_matrix_lem_306
  simp [matrix_eq_lem_174]

theorem aux_eq_lem_6293 (a b : R) : auxDef_6312 (a + b) = auxDef_6312 a * auxDef_6312 b := by
  apply eq_of_matrix_lem_306
  simp [matrix_eq_lem_207, add_comm]

theorem aux_sym_4254 (f : P →+* R) (a : P) : SpecialLinearGroup.map f (auxDef_1167 a) = auxDef_1167 (f a) := by
  apply eq_of_matrix_lem_306
  change (!![1, 0; a, 1] : Matrix (Fin 2) (Fin 2) P).map f = !![1, 0; f a, 1]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem aux_sym_6139 (f : P →+* R) (a : P) : SpecialLinearGroup.map f (auxDef_6312 a) = auxDef_6312 (f a) := by
  apply eq_of_matrix_lem_306
  change (!![1, a; 0, 1] : Matrix (Fin 2) (Fin 2) P).map f = !![1, f a; 0, 1]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem matrix_lem_49 (t : Rˣ) : ((auxDef_5152 auxDef_1167 auxDef_6312 t : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
    !![0, -((t⁻¹ : Rˣ) : R); (t : R), 0] := by
  simp [auxDef_5152, matrix_eq_lem_174, matrix_eq_lem_207]

theorem aux_eq_lem_5822 (t : Rˣ) (a : R) :
    auxDef_5152 auxDef_1167 auxDef_6312 t * auxDef_1167 a = auxDef_6312 (-a * (t⁻¹ : Rˣ) ^ 2) * auxDef_5152 auxDef_1167 auxDef_6312 t := by
  apply eq_of_matrix_lem_306
  simp [matrix_lem_49, matrix_eq_lem_174, matrix_eq_lem_207, pow_two, mul_assoc, mul_comm a]

theorem aux_eq_lem_7243 (t : Rˣ) (b : R) :
    auxDef_5152 auxDef_1167 auxDef_6312 t * auxDef_6312 b = auxDef_1167 (-(t ^ 2 * b)) * auxDef_5152 auxDef_1167 auxDef_6312 t := by
  apply eq_of_matrix_lem_306
  have : (t : R) ^ 2 * b * (t⁻¹ : Rˣ) = t * b := by
    rw [pow_two, mul_right_comm, Units.mul_inv_cancel_right]
  simp [matrix_lem_49, matrix_eq_lem_174, matrix_eq_lem_207, this]

theorem aux_eq_lem_6686 (t : Rˣ) : auxDef_5152 auxDef_1167 auxDef_6312 t * (auxDef_5152 auxDef_1167 auxDef_6312 1)⁻¹ = auxDef_11672 t := by
  rw [mul_inv_eq_iff_eq_mul]
  apply eq_of_matrix_lem_306
  simp [matrix_lem_49, matrix_eq_lem_106]

theorem aux_eq_lem_6509 (s t : Rˣ) : auxDef_11672 (s * t) = auxDef_11672 s * auxDef_11672 t := by
  apply eq_of_matrix_lem_306
  simp [matrix_eq_lem_106, mul_comm]

structure aux_sym_96 (K A : Type) [Field K] [Ring A] [Algebra K A] where
  ρ : SpecialLinearGroup (Fin 2) K →* Aˣ
  u : AuxNs957 K A
  v : AuxNs957 K A
  fld_195 : ∀ a, u.e a = ρ (auxDef_1167 a)
  fld_883 : ∀ a, v.e a = ρ (auxDef_6312 a)

namespace aux_sym_96
variable [Infinite K] (r : aux_sym_96 K A)

def n₀ (t : Rˣ) : (R ⊗[K] A)ˣ := auxDef_5152 r.u.aux_sym_303 r.v.aux_sym_303 t

theorem eq_of_alg_hom_lem_26 (φ : P →ₐ[K] R) (t : Pˣ) : algHomDef_69 A φ (r.n₀ t) = r.n₀ (Units.map (φ : P →* R) t) := by
  simp [n₀, auxDef_5152, AuxNs957.eq_of_alg_hom_lem_159]

theorem aux_eq_lem_1933 (t : Kˣ) : r.n₀ t = const K (r.ρ (auxDef_5152 auxDef_1167 auxDef_6312 t)) := by
  simp only [n₀, auxDef_5152, AuxNs957.aux_eq_lem_4525, r.fld_195, r.fld_883, map_mul]

theorem aux_eq_lem_3792 (t : Rˣ) (a : R) : r.n₀ t * r.u.aux_sym_303 a = r.v.aux_sym_303 (-a * (t⁻¹ : Rˣ) ^ 2) * r.n₀ t := by
  obtain ⟨φ, -, t', a', -, -, rfl, rfl, -⟩ := aux_lem_9777 (K := K) 1 t a 0
  have : r.n₀ t' * r.u.aux_sym_303 a' = r.v.aux_sym_303 (-a' * (t'⁻¹ : (AuxStruct27 K)ˣ) ^ 2) * r.n₀ t' := aux_lem_28897.aux_eq_lem_3290 fun ψ => by
    have := congrArg (fun g => const (K := K) K (r.ρ g)) (aux_eq_lem_5822 (Units.map (ψ : AuxStruct27 K →* K) t') (ψ a'))
    simpa [eq_of_alg_hom_lem_26, AuxNs957.eq_of_alg_hom_lem_159, aux_eq_lem_1933, AuxNs957.aux_eq_lem_4525, r.fld_195, r.fld_883] using this
  simpa [eq_of_alg_hom_lem_26, AuxNs957.eq_of_alg_hom_lem_159] using congrArg (algHomDef_69 A φ) this

theorem aux_eq_lem_6152 (t : Rˣ) (b : R) : r.n₀ t * r.v.aux_sym_303 b = r.u.aux_sym_303 (-(t ^ 2 * b)) * r.n₀ t := by
  obtain ⟨φ, -, t', b', -, -, rfl, rfl, -⟩ := aux_lem_9777 (K := K) 1 t b 0
  have : r.n₀ t' * r.v.aux_sym_303 b' = r.u.aux_sym_303 (-(t' ^ 2 * b')) * r.n₀ t' := aux_lem_28897.aux_eq_lem_3290 fun ψ => by
    have := congrArg (fun g => const (K := K) K (r.ρ g)) (aux_eq_lem_7243 (Units.map (ψ : AuxStruct27 K →* K) t') (ψ b'))
    simpa [eq_of_alg_hom_lem_26, AuxNs957.eq_of_alg_hom_lem_159, aux_eq_lem_1933, AuxNs957.aux_eq_lem_4525, r.fld_195, r.fld_883] using this
  simpa [eq_of_alg_hom_lem_26, AuxNs957.eq_of_alg_hom_lem_159] using congrArg (algHomDef_69 A φ) this

def h₀ (t : Rˣ) : (R ⊗[K] A)ˣ := r.n₀ t * (r.n₀ 1)⁻¹

theorem eq_of_alg_hom_lem_120 (φ : P →ₐ[K] R) (t : Pˣ) : algHomDef_69 A φ (r.h₀ t) = r.h₀ (Units.map (φ : P →* R) t) := by
  simp [h₀, eq_of_alg_hom_lem_26]

theorem aux_eq_lem_15601 (t : Kˣ) : r.h₀ t = const K (r.ρ (auxDef_11672 t)) := by
  simp only [h₀, aux_eq_lem_1933, ← aux_eq_lem_6686, map_mul, map_inv]

theorem aux_eq_lem_8341 (s t : Rˣ) : r.h₀ (s * t) = r.h₀ s * r.h₀ t := by
  obtain ⟨φ, s', t', -, -, rfl, rfl, -, -⟩ := aux_lem_9777 (K := K) s t 0 0
  have : r.h₀ (s' * t') = r.h₀ s' * r.h₀ t' := aux_lem_28897.aux_eq_lem_3290 fun ψ => by
    simp [eq_of_alg_hom_lem_120, aux_eq_lem_15601, aux_eq_lem_6509]
  simpa [eq_of_alg_hom_lem_120] using congrArg (algHomDef_69 A φ) this

theorem sum_eq_of_finset_lem_70 (I : Finset ℤ) (w : ℤ → ℤ) (π : ℤ → A)
    (h : ∀ t : Kˣ, (r.ρ (auxDef_11672 t)).1 = ∑ i ∈ I, (t : K) ^ w i • π i) (t : Rˣ) :
    (r.h₀ t).1 = ∑ i ∈ I, ((t ^ w i : Rˣ) : R) ⊗ₜ π i := by
  obtain ⟨φ, -, t', -, -, -, rfl, -, -⟩ := aux_lem_9777 (K := K) 1 t 0 0
  have hp : ∀ {S : Type} [CommRing S] [Algebra K S] (ψ : AuxStruct27 K →ₐ[K] S),
      push A ψ (∑ i ∈ I, ((t' ^ w i : (AuxStruct27 K)ˣ) : AuxStruct27 K) ⊗ₜ π i) =
        ∑ i ∈ I, ((Units.map (ψ : AuxStruct27 K →* S) t' ^ w i : Sˣ) : S) ⊗ₜ π i := by
    intro S _ _ ψ
    simp only [map_sum, eq_of_alg_hom_lem_28, ← map_zpow]
    rfl
  have : (r.h₀ t').1 = ∑ i ∈ I, ((t' ^ w i : (AuxStruct27 K)ˣ) : AuxStruct27 K) ⊗ₜ π i := aux_lem_28897.ext fun ψ => by
    rw [hp, ← eq_of_alg_hom_lem_230, eq_of_alg_hom_lem_120, aux_eq_lem_15601, aux_eq_lem_14414, h, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← TensorProduct.smul_tmul, Units.val_zpow_eq_zpow_val, smul_eq_mul, mul_one]
  rw [← hp, ← this, ← eq_of_alg_hom_lem_230, eq_of_alg_hom_lem_120]

theorem aux_lem_20466 (F : Type) [Field F] [Algebra K F] :
    ∃ ϱ : SpecialLinearGroup (Fin 2) F →* (F ⊗[K] A)ˣ, (∀ a, ϱ (auxDef_1167 a) = r.u.aux_sym_303 a) ∧
      (∀ b, ϱ (auxDef_6312 b) = r.v.aux_sym_303 b) ∧ (∀ t, ϱ (auxDef_11672 t) = r.h₀ t) ∧
      ∀ g, ϱ (SpecialLinearGroup.map (algebraMap K F) g) = const F (r.ρ g) := by
  have hw : ∀ (t : F) (ht : t ≠ 0), aux_sym_4088 r.u.aux_sym_303 r.v.aux_sym_303 t = r.n₀ (Units.mk0 t ht) := fun t ht =>
    aux_eq_lem_1140 r.u.aux_sym_303 r.v.aux_sym_303 (Units.mk0 t ht)
  have hw₁ : aux_sym_4088 r.u.aux_sym_303 r.v.aux_sym_303 (1 : F) = r.n₀ 1 := aux_eq_lem_1140 r.u.aux_sym_303 r.v.aux_sym_303 (1 : Fˣ)
  obtain ⟨ϱ, hu, aux_sym_6589⟩ := aux_eq_lem_11601 (F := F) r.u.aux_sym_303 r.v.aux_sym_303 r.u.aux_lem_11522 r.v.aux_lem_11522
    (fun t ht a => by rw [hw t ht, aux_eq_lem_3792]; simp [div_eq_mul_inv])
    (fun t ht b => by rw [hw t ht, aux_eq_lem_6152]; simp)
    (fun s hs t ht => by
      rw [hw s hs, hw t ht, hw _ (mul_ne_zero hs ht), hw₁, Units.mk0_mul]
      exact (r.aux_eq_lem_8341 _ _).symm)
  refine ⟨ϱ, hu, aux_sym_6589, fun t => ?_, fun g => ?_⟩
  · simp only [← aux_eq_lem_6686, h₀, n₀, auxDef_5152, map_mul, map_inv, hu, aux_sym_6589]
  · have := MonoidHom.eq_of_eqOn_dense (subgroup_eq_of_local_ring_lem (A := K))
      (f := ϱ.comp (SpecialLinearGroup.map (algebraMap K F))) (g := (const F).comp r.ρ) (by
        rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
        · simp only [MonoidHom.comp_apply, aux_sym_4254, hu, AuxNs957.alg_hom_eq_lem_234, r.fld_195]
        · simp only [MonoidHom.comp_apply, aux_sym_6139, aux_sym_6589, AuxNs957.alg_hom_eq_lem_234, r.fld_883])
    exact DFunLike.congr_fun this g
end aux_sym_96
end aux_sym_4249.aux_sym_1256.aux_sym_7583
