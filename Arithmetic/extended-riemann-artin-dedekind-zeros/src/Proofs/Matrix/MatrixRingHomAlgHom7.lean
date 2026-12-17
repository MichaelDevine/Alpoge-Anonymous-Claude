module
public import Proofs.Measure.MeasurePolyMatrix9
public import Proofs.MvPolynomial.MvpolyLinearMapLocalization2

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

theorem AuxNs163.aux_eq_lem_3290 (hP : AuxNs163 K P) {z z' : (P ⊗[K] A)ˣ}
    (h : ∀ φ : P →ₐ[K] K, algHomDef_69 A φ z = algHomDef_69 A φ z') : z = z' :=
  Units.ext (hP.ext fun φ => by rw [← eq_of_alg_hom_lem_230, ← eq_of_alg_hom_lem_230, h φ])

private theorem transfer [Infinite K]
    (f g : ∀ (R : Type) [CommRing R] [Algebra K R], Rˣ → Rˣ → R → R → R ⊗[K] A)
    (hf : ∀ (R : Type) [CommRing R] [Algebra K R] (φ : AuxStruct27 K →ₐ[K] R) s t a b,
      push A φ (f (AuxStruct27 K) s t a b) =
        f R (Units.map (φ : AuxStruct27 K →* R) s) (Units.map (φ : AuxStruct27 K →* R) t) (φ a) (φ b))
    (hg : ∀ (R : Type) [CommRing R] [Algebra K R] (φ : AuxStruct27 K →ₐ[K] R) s t a b,
      push A φ (g (AuxStruct27 K) s t a b) =
        g R (Units.map (φ : AuxStruct27 K →* R) s) (Units.map (φ : AuxStruct27 K →* R) t) (φ a) (φ b))
    (hK : ∀ s t a b, f K s t a b = g K s t a b) (R : Type) [CommRing R] [Algebra K R]
    (s t : Rˣ) (a b : R) :
    f R s t a b = g R s t a b := by
  obtain ⟨φ, s', t', a', b', rfl, rfl, rfl, rfl⟩ := aux_lem_9777 (K := K) s t a b
  rw [← hf, ← hg]
  exact congrArg _ (aux_lem_28897.ext fun ψ => by rw [hf, hg, hK])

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
  rw [aux_sym_5695, p.aux_sym_3761, TensorProduct.tmul_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [← map_pow, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

theorem aux_eq_lem_3849 (a : K) : (p.aux_sym_5695 a : K ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := p.alg_hom_eq_lem_259 (R := K) a

private theorem aux_sym_3256 : p.e 0 = 1 := by simpa using p.aux_sym_3639 0 0

theorem aux_eq_lem_5374 : (p.aux_sym_5695 (0 : R) : R ⊗[K] A) = 1 := by
  rw [← map_zero (algebraMap K R), alg_hom_eq_lem_259, aux_sym_3256]
  rfl

theorem aux_eq_lem_15177 [Infinite K] (a b : R) : (p.aux_sym_5695 (a + b) : R ⊗[K] A) = p.aux_sym_5695 a * p.aux_sym_5695 b :=
  transfer (fun _ _ _ _ _ a b => p.aux_sym_5695 (a + b)) (fun _ _ _ _ _ a b => p.aux_sym_5695 a * p.aux_sym_5695 b)
    (fun _ _ _ φ _ _ a b => by rw [eq_of_alg_hom_lem_226, map_add])
    (fun _ _ _ φ _ _ a b => by rw [map_mul, eq_of_alg_hom_lem_226, eq_of_alg_hom_lem_226])
    (fun _ _ a b => by
      rw [aux_eq_lem_3849, aux_eq_lem_3849, aux_eq_lem_3849, p.aux_sym_3639, Units.val_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul])
    R 1 1 a b

def aux_sym_303 [Infinite K] (α : R) : (R ⊗[K] A)ˣ :=
  ⟨p.aux_sym_5695 α, p.aux_sym_5695 (-α), by rw [← p.aux_eq_lem_15177, add_neg_cancel, p.aux_eq_lem_5374],
    by rw [← p.aux_eq_lem_15177, neg_add_cancel, p.aux_eq_lem_5374]⟩

variable [Infinite K]
@[simp] theorem aux_eq_lem_2565 (α : R) : (p.aux_sym_303 α).1 = p.aux_sym_5695 α := rfl
theorem aux_lem_11522 (a b : R) : p.aux_sym_303 (a + b) = p.aux_sym_303 a * p.aux_sym_303 b := Units.ext (p.aux_eq_lem_15177 a b)
theorem eq_of_alg_hom_lem_159 (φ : P →ₐ[K] R) (α : P) : algHomDef_69 A φ (p.aux_sym_303 α) = p.aux_sym_303 (φ α) :=
  Units.ext (by rw [eq_of_alg_hom_lem_230, aux_eq_lem_2565, aux_eq_lem_2565, eq_of_alg_hom_lem_226])
theorem alg_hom_eq_lem_234 (a : K) : p.aux_sym_303 (algebraMap K R a) = const R (p.e a) :=
  Units.ext (by rw [aux_eq_lem_2565, aux_eq_lem_14414, alg_hom_eq_lem_259])
theorem aux_eq_lem_4525 (a : K) : p.aux_sym_303 a = const K (p.e a) :=
  Units.ext (by rw [aux_eq_lem_2565, aux_eq_lem_14414, aux_eq_lem_3849])
end AuxNs957

def auxDef_5152 {G : Type} [Group G] (u v : R → G) (t : Rˣ) : G := u t * v (-(t⁻¹ : Rˣ)) * u t

theorem aux_eq_lem_1140 {F G : Type} [Field F] [Group G] (u v : F → G) (t : Fˣ) :
    aux_sym_4088 u v t = auxDef_5152 u v t := by
  simp [aux_sym_4088, auxDef_5152]

theorem eq_of_matrix_lem_306 {g h : SpecialLinearGroup (Fin 2) R} (e : (g : Matrix (Fin 2) (Fin 2) R) = h) :
    g = h := Subtype.ext e
theorem matrix_eq_lem_174 (a : R) : (auxDef_1167 a : Matrix (Fin 2) (Fin 2) R) = !![1, 0; a, 1] := rfl
theorem matrix_eq_lem_207 (a : R) : (auxDef_6312 a : Matrix (Fin 2) (Fin 2) R) = !![1, a; 0, 1] := rfl
theorem matrix_eq_lem_106 (t : Rˣ) :
    (auxDef_11672 t : Matrix (Fin 2) (Fin 2) R) = !![((t⁻¹ : Rˣ) : R), 0; 0, (t : R)] := rfl

private theorem matrix_lem_25 (g k : SpecialLinearGroup (Fin 2) R) (i j : Fin 2) :
    ((g * k : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) i j =
      (g : Matrix (Fin 2) (Fin 2) R) i 0 * (k : Matrix (Fin 2) (Fin 2) R) 0 j +
        (g : Matrix (Fin 2) (Fin 2) R) i 1 * (k : Matrix (Fin 2) (Fin 2) R) 1 j := by
  change (g.1 * k.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

theorem aux_eq_lem_13587 (a b : R) : auxDef_1167 (a + b) = auxDef_1167 a * auxDef_1167 b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix_lem_25, matrix_eq_lem_174]

theorem aux_eq_lem_6293 (a b : R) : auxDef_6312 (a + b) = auxDef_6312 a * auxDef_6312 b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix_lem_25, matrix_eq_lem_207, add_comm]

theorem aux_sym_4254 (f : P →+* R) (a : P) : SpecialLinearGroup.map f (auxDef_1167 a) = auxDef_1167 (f a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix_eq_lem_174, SpecialLinearGroup.map_apply_coe]

theorem aux_sym_6139 (f : P →+* R) (a : P) : SpecialLinearGroup.map f (auxDef_6312 a) = auxDef_6312 (f a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix_eq_lem_207, SpecialLinearGroup.map_apply_coe]

theorem matrix_lem_49 (t : Rˣ) :
    ((auxDef_5152 auxDef_1167 auxDef_6312 t : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      !![0, -((t⁻¹ : Rˣ) : R); (t : R), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [auxDef_5152, matrix_lem_25, matrix_eq_lem_174, matrix_eq_lem_207]

theorem aux_eq_lem_5822 (t : Rˣ) (a : R) :
    auxDef_5152 auxDef_1167 auxDef_6312 t * auxDef_1167 a = auxDef_6312 (-a * (t⁻¹ : Rˣ) ^ 2) * auxDef_5152 auxDef_1167 auxDef_6312 t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix_lem_25, matrix_lem_49, matrix_eq_lem_174, matrix_eq_lem_207]
  linear_combination (-((t⁻¹ : Rˣ) * a)) * t.inv_mul

theorem aux_eq_lem_7243 (t : Rˣ) (b : R) :
    auxDef_5152 auxDef_1167 auxDef_6312 t * auxDef_6312 b = auxDef_1167 (-(t ^ 2 * b)) * auxDef_5152 auxDef_1167 auxDef_6312 t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix_lem_25, matrix_lem_49, matrix_eq_lem_174, matrix_eq_lem_207]
  linear_combination (-((t : R) * b)) * t.mul_inv

theorem aux_eq_lem_6686 (t : Rˣ) : auxDef_5152 auxDef_1167 auxDef_6312 t * (auxDef_5152 auxDef_1167 auxDef_6312 1)⁻¹ = auxDef_11672 t := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix_lem_25, matrix_lem_49, matrix_eq_lem_106]

theorem aux_eq_lem_6509 (s t : Rˣ) : auxDef_11672 (s * t) = auxDef_11672 s * auxDef_11672 t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix_lem_25, matrix_eq_lem_106, mul_comm]

structure aux_sym_96 (K A : Type) [Field K] [Ring A] [Algebra K A] where
  ρ : SpecialLinearGroup (Fin 2) K →* Aˣ
  u : AuxNs957 K A
  v : AuxNs957 K A
  fld_195 : ∀ a, u.e a = ρ (auxDef_1167 a)
  fld_883 : ∀ a, v.e a = ρ (auxDef_6312 a)

namespace aux_sym_96
variable [Infinite K] (r : aux_sym_96 K A)

def n₀ (t : Rˣ) : (R ⊗[K] A)ˣ := auxDef_5152 r.u.aux_sym_303 r.v.aux_sym_303 t

theorem eq_of_alg_hom_lem_26 (φ : P →ₐ[K] R) (t : Pˣ) :
    algHomDef_69 A φ (r.n₀ t) = r.n₀ (Units.map (φ : P →* R) t) := by
  simp [n₀, auxDef_5152, AuxNs957.eq_of_alg_hom_lem_159, Units.coe_map_inv]

theorem aux_eq_lem_1933 (t : Kˣ) : r.n₀ t = const K (r.ρ (auxDef_5152 auxDef_1167 auxDef_6312 t)) := by
  simp only [n₀, auxDef_5152, AuxNs957.aux_eq_lem_4525, r.fld_195, r.fld_883, map_mul]

theorem aux_eq_lem_3792 (t : Rˣ) (a : R) : r.n₀ t * r.u.aux_sym_303 a = r.v.aux_sym_303 (-a * (t⁻¹ : Rˣ) ^ 2) * r.n₀ t :=
  Units.ext <| transfer (fun _ _ _ _ t a _ => (r.n₀ t * r.u.aux_sym_303 a).1)
    (fun R _ _ _ t a _ => (r.v.aux_sym_303 (-a * (t⁻¹ : Rˣ) ^ 2) * r.n₀ t).1)
    (fun _ _ _ φ _ t a _ => by rw [← eq_of_alg_hom_lem_230, map_mul, r.eq_of_alg_hom_lem_26, r.u.eq_of_alg_hom_lem_159])
    (fun _ _ _ φ _ t a _ => by
      rw [← eq_of_alg_hom_lem_230, map_mul, r.eq_of_alg_hom_lem_26, r.v.eq_of_alg_hom_lem_159]
      simp)
    (fun _ t a _ => by
      rw [r.aux_eq_lem_1933, r.u.aux_eq_lem_4525, r.v.aux_eq_lem_4525, r.fld_195, r.fld_883]
      simp only [← map_mul, aux_eq_lem_5822])
    R 1 t a 0

theorem aux_eq_lem_6152 (t : Rˣ) (b : R) : r.n₀ t * r.v.aux_sym_303 b = r.u.aux_sym_303 (-(t ^ 2 * b)) * r.n₀ t :=
  Units.ext <| transfer (fun _ _ _ _ t b _ => (r.n₀ t * r.v.aux_sym_303 b).1)
    (fun _ _ _ _ t b _ => (r.u.aux_sym_303 (-(t ^ 2 * b)) * r.n₀ t).1)
    (fun _ _ _ φ _ t b _ => by rw [← eq_of_alg_hom_lem_230, map_mul, r.eq_of_alg_hom_lem_26, r.v.eq_of_alg_hom_lem_159])
    (fun _ _ _ φ _ t b _ => by
      rw [← eq_of_alg_hom_lem_230, map_mul, r.eq_of_alg_hom_lem_26, r.u.eq_of_alg_hom_lem_159]
      simp)
    (fun _ t b _ => by
      rw [r.aux_eq_lem_1933, r.u.aux_eq_lem_4525, r.v.aux_eq_lem_4525, r.fld_195, r.fld_883]
      simp only [← map_mul, aux_eq_lem_7243])
    R 1 t b 0

def h₀ (t : Rˣ) : (R ⊗[K] A)ˣ := r.n₀ t * (r.n₀ 1)⁻¹

theorem eq_of_alg_hom_lem_120 (φ : P →ₐ[K] R) (t : Pˣ) :
    algHomDef_69 A φ (r.h₀ t) = r.h₀ (Units.map (φ : P →* R) t) := by
  simp [h₀, eq_of_alg_hom_lem_26]

theorem aux_eq_lem_15601 (t : Kˣ) : r.h₀ t = const K (r.ρ (auxDef_11672 t)) := by
  simp only [h₀, aux_eq_lem_1933, ← map_inv, ← map_mul, aux_eq_lem_6686]

theorem aux_eq_lem_8341 (s t : Rˣ) : r.h₀ (s * t) = r.h₀ s * r.h₀ t :=
  Units.ext <| transfer (fun _ _ _ s t _ _ => (r.h₀ (s * t)).1)
    (fun _ _ _ s t _ _ => (r.h₀ s * r.h₀ t).1)
    (fun _ _ _ φ s t _ _ => by rw [← eq_of_alg_hom_lem_230, r.eq_of_alg_hom_lem_120, map_mul])
    (fun _ _ _ φ s t _ _ => by rw [← eq_of_alg_hom_lem_230, map_mul, r.eq_of_alg_hom_lem_120, r.eq_of_alg_hom_lem_120])
    (fun s t _ _ => by rw [aux_eq_lem_15601, aux_eq_lem_15601, aux_eq_lem_15601, aux_eq_lem_6509, map_mul, map_mul])
    R s t 0 0

theorem sum_eq_of_finset_lem_70 (I : Finset ℤ) (w : ℤ → ℤ) (π : ℤ → A)
    (h : ∀ t : Kˣ, (r.ρ (auxDef_11672 t)).1 = ∑ i ∈ I, (t : K) ^ w i • π i) (t : Rˣ) :
    (r.h₀ t).1 = ∑ i ∈ I, ((t ^ w i : Rˣ) : R) ⊗ₜ π i :=
  transfer (fun _ _ _ _ t _ _ => (r.h₀ t).1)
    (fun R _ _ _ t _ _ => ∑ i ∈ I, ((t ^ w i : Rˣ) : R) ⊗ₜ π i)
    (fun _ _ _ φ _ t _ _ => by rw [← eq_of_alg_hom_lem_230, r.eq_of_alg_hom_lem_120])
    (fun _ _ _ φ _ t _ _ => by
      simp only [map_sum, eq_of_alg_hom_lem_28, ← map_zpow, Units.coe_map, MonoidHom.coe_coe])
    (fun _ t _ _ => by
      rw [aux_eq_lem_15601, aux_eq_lem_14414, h t, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one, Units.val_zpow_eq_zpow_val])
    R 1 t 0 0

theorem aux_lem_20466 (F : Type) [Field F] [Algebra K F] :
    ∃ ϱ : SpecialLinearGroup (Fin 2) F →* (F ⊗[K] A)ˣ, (∀ a, ϱ (auxDef_1167 a) = r.u.aux_sym_303 a) ∧
      (∀ b, ϱ (auxDef_6312 b) = r.v.aux_sym_303 b) ∧ (∀ t, ϱ (auxDef_11672 t) = r.h₀ t) ∧
      ∀ g, ϱ (SpecialLinearGroup.map (algebraMap K F) g) = const F (r.ρ g) := by
  have hw : ∀ t : Fˣ, aux_sym_4088 r.u.aux_sym_303 r.v.aux_sym_303 (t : F) = r.n₀ t := fun t => aux_eq_lem_1140 _ _ t
  obtain ⟨ϱ, hl, hu⟩ := aux_eq_lem_11601 (F := F) r.u.aux_sym_303 r.v.aux_sym_303 r.u.aux_lem_11522 r.v.aux_lem_11522
    (fun t ht a => by
      rw [← Units.val_mk0 ht, hw, r.aux_eq_lem_3792]
      simp [div_eq_mul_inv])
    (fun t ht b => by rw [← Units.val_mk0 ht, hw, r.aux_eq_lem_6152])
    (fun s hs t ht => by
      rw [← Units.val_mk0 hs, ← Units.val_mk0 ht, ← Units.val_one, ← Units.val_mul]
      simp only [hw]
      exact (r.aux_eq_lem_8341 _ _).symm)
  have hd : ∀ t, ϱ (auxDef_11672 t) = r.h₀ t := fun t => by
    simp [← aux_eq_lem_6686, auxDef_5152, hl, hu, h₀, n₀]
  refine ⟨ϱ, hl, hu, hd, fun g => DFunLike.congr_fun
    (MonoidHom.eq_of_eqOn_dense (subgroup_eq_of_local_ring_lem (A := K))
      (f := ϱ.comp (SpecialLinearGroup.map (algebraMap K F))) (g := (const F).comp r.ρ) ?_) g⟩
  rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
  · simp [aux_sym_4254, hl, r.u.alg_hom_eq_lem_234, r.fld_195]
  · simp [aux_sym_6139, hu, r.v.alg_hom_eq_lem_234, r.fld_883]
end aux_sym_96
end aux_sym_4249.aux_sym_1256.aux_sym_7583
