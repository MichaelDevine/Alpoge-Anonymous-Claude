import Proofs.MvPolynomial.MvpolyMatrixFinrank16

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace aux_sym_918

theorem aux_lem_739 {ι : Type} [Fintype ι] (q : ι → ℚ) : ∃ F : ℕ, 0 < F ∧ ∃ r : ι → ℤ, ∀ i, (F : ℚ) * q i = r i := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, ?_⟩
  have : ∀ i, ∃ r : ℤ, ((∏ i, (q i).den : ℕ) : ℚ) * q i = r := fun i => by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
    refine ⟨k * (q i).num, ?_⟩
    rw [hk]; push_cast
    rw [← Rat.mul_den_eq_num]; ring
  choose r hr using this
  exact ⟨r, hr⟩
theorem aux_lem_509 (A : AuxNs196 g ℚ) : ∃ D : ℕ, 0 < D ∧ ∃ B : AuxNs196 g ℤ, aux_sym_345 B = (D : ℚ) • A := by
  obtain ⟨F, hF, r, hr⟩ := aux_lem_739 fun p : aux_sym_6975 g × aux_sym_6975 g => A p.1 p.2
  exact ⟨F, hF, Matrix.of fun i j => r (i, j), by ext i j; exact (hr (i, j)).symm⟩
theorem aux_sym_5009 {A B : AuxNs196 g ℤ} (h : aux_sym_345 A = aux_sym_345 B) : A = B := by
  ext i j; exact Int.cast_injective (α := ℚ) (congrFun (congrFun h i) j)
theorem aux_eq_lem_7101 (A B : AuxNs196 g ℤ) : aux_sym_345 (A + B) = aux_sym_345 A + aux_sym_345 B := by ext i j; simp [aux_sym_345]
theorem aux_eq_lem_11200 (A B : AuxNs196 g ℤ) : aux_sym_345 (A - B) = aux_sym_345 A - aux_sym_345 B := by ext i j; simp [aux_sym_345]
theorem aux_eq_lem_8133 (n : ℤ) (A : AuxNs196 g ℤ) : aux_sym_345 (n • A) = (n : ℚ) • aux_sym_345 A := by
  ext i j; simp only [aux_sym_345, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
theorem sum_eq_of_finset_lem_26 {ι : Type} (s : Finset ι) (A : ι → AuxNs196 g ℤ) : aux_sym_345 (∑ i ∈ s, A i) = ∑ i ∈ s, aux_sym_345 (A i) := by
  ext i j; simp [aux_sym_345, Matrix.sum_apply]
theorem aux_eq_lem_577 {N : ℕ} {A B : AuxNs196 g ℤ} (h : AuxNs1940 N A B) : ∃ Z : AuxNs196 g ℤ, aux_sym_345 A - (N : ℚ) • aux_sym_345 Z = aux_sym_345 B := by
  choose z hz using h
  refine ⟨Matrix.of z, ?_⟩
  ext i j
  have := congrArg (Int.cast : ℤ → ℚ) (hz i j)
  simp only [Matrix.sub_apply] at this
  push_cast at this
  simp only [aux_sym_345, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  linarith
theorem sum_lt_lem_19 (φ : Module.Dual ℚ (AuxNs196 g ℚ)) : ∃ F : ℕ, 0 < F ∧ ∃ r : aux_sym_6975 g × aux_sym_6975 g → ℤ,
    ∀ Z : AuxNs196 g ℤ, (F : ℚ) * φ (aux_sym_345 Z) = (∑ p, r p * Z p.1 p.2 : ℤ) := by
  obtain ⟨F, hF, r, hr⟩ := aux_lem_739 fun p : aux_sym_6975 g × aux_sym_6975 g => φ (Matrix.single p.1 p.2 1)
  refine ⟨F, hF, r, fun Z => ?_⟩
  have : aux_sym_345 Z = ∑ p : aux_sym_6975 g × aux_sym_6975 g, (Z p.1 p.2 : ℚ) • Matrix.single p.1 p.2 (1 : ℚ) := by
    rw [Fintype.sum_prod_type]
    conv_lhs => rw [Matrix.matrix_eq_sum_single (aux_sym_345 Z)]
    simp [aux_sym_345]
  rw [this, map_sum, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, ← hr p, smul_eq_mul]; ring

theorem aux_sym_3679 (aux_sym_5918 : matrixDef_101) (PP : Set ((AuxNs196 g ℚ →ₗ[ℚ] AuxNs196 g ℚ) × Submodule ℚ (AuxNs196 g ℚ))) (a : ℕ → AuxNs196 g ℤ)
    (h : ∀ p ∈ PP, ∃ E : ℕ, 0 < E ∧ ∀ N : ℕ, 0 < N → ∃ Z : AuxNs196 g ℤ,
      (E : ℚ) • p.1 (aux_sym_345 (a N)) - (N : ℚ) • aux_sym_345 Z ∈ p.2) :
    ∃ D : ℕ, 0 < D ∧ ∀ N, 0 < N → ∃ B, (∀ p ∈ PP, p.1 (aux_sym_345 B) ∈ p.2) ∧ AuxNs1940 N (a (D * N)) B := by
  let Φ : Set (Module.Dual ℚ (AuxNs196 g ℚ)) := {φ | ∃ p ∈ PP, ∃ l ∈ p.2.dualAnnihilator, φ = l ∘ₗ p.1}
  obtain ⟨T, hT, eT⟩ := (Submodule.fg_span_iff_fg_span_finset_subset Φ).1
    (IsNoetherian.noetherian (Submodule.span ℚ Φ))
  have row : ∀ φ : T, ∃ F : ℕ, 0 < F ∧ ∃ r : aux_sym_6975 g × aux_sym_6975 g → ℤ,
      (∀ Z : AuxNs196 g ℤ, (F : ℚ) * φ.1 (aux_sym_345 Z) = (∑ p, r p * Z p.1 p.2 : ℤ)) ∧
      ∀ N : ℕ, 0 < N → (N : ℤ) ∣ ∑ p, r p * a N p.1 p.2 := by
    intro φ
    obtain ⟨p, hp, l, hl, e⟩ := hT φ.2
    obtain ⟨E, hE, aux_sym_5944⟩ := h p hp
    obtain ⟨F, hF, r, hr⟩ := sum_lt_lem_19 φ.1
    obtain ⟨F', hF', r', hr'⟩ := sum_lt_lem_19 l
    have k : ∀ Z : AuxNs196 g ℤ, ((E * F' * F : ℕ) : ℚ) * φ.1 (aux_sym_345 Z) =
        (∑ p, ((E * F' : ℕ) * r p) * Z p.1 p.2 : ℤ) := fun Z => by
      simp only [mul_assoc ((E * F' : ℕ) : ℤ), ← Finset.mul_sum]
      rw [Int.cast_mul, ← hr Z]; push_cast; ring
    refine ⟨E * F' * F, by positivity, fun p => (E * F' : ℕ) * r p, k, fun N hN => ?_⟩
    obtain ⟨Z, aux_sym_5944⟩ := aux_sym_5944 N hN
    have z := (Submodule.mem_dualAnnihilator l).1 hl _ aux_sym_5944
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at z
    refine ⟨F * ∑ p, r' p * Z p.1 p.2, Int.cast_injective (α := ℚ) ?_⟩
    rw [← k, Int.cast_mul, Int.cast_mul, ← hr' Z, e, LinearMap.comp_apply]
    push_cast
    linear_combination ((F' : ℚ) * F) * z
  choose F hF r hr hd using row
  obtain ⟨D, hD, hy⟩ := aux_sym_5918 (aux_sym_6975 g × aux_sym_6975 g) T (Matrix.of r)
  refine ⟨D, hD, fun N hN => ?_⟩
  obtain ⟨y, aux_sym_3129, aux_sym_3429⟩ := hy N (fun p => a (D * N) p.1 p.2) fun i => hd i (D * N) (Nat.mul_pos hD hN)
  refine ⟨Matrix.of fun i j => y (i, j), fun p hp => ?_, fun i j => aux_sym_3429 (i, j)⟩
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff p.2 _).1 fun l hl => ?_
  have m : l ∘ₗ p.1 ∈ Submodule.span ℚ (T : Set (Module.Dual ℚ (AuxNs196 g ℚ))) :=
    eT ▸ Submodule.subset_span ⟨p, hp, l, hl, rfl⟩
  have : ∀ φ ∈ Submodule.span ℚ (T : Set (Module.Dual ℚ (AuxNs196 g ℚ))),
      φ (aux_sym_345 (Matrix.of fun i j => y (i, j))) = 0 := by
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem φ hφ =>
      have e := hr ⟨φ, hφ⟩ (Matrix.of fun i j => y (i, j))
      have e0 : (∑ p, r ⟨φ, hφ⟩ p * y p : ℤ) = 0 := congrFun aux_sym_3129 ⟨φ, hφ⟩
      simp only [Matrix.of_apply, Prod.mk.eta, e0, Int.cast_zero] at e
      exact (mul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 (hF _).ne')
    | zero => rfl
    | add _ _ _ _ a b => rw [LinearMap.add_apply, a, b, add_zero]
    | smul _ _ _ a => rw [LinearMap.smul_apply, a, smul_zero]
  exact this _ m

theorem eq_of_ring_hom_lem_8 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : f.mapMatrix (J (Fin g) R) = J (Fin g) S := by
  ext (i | i) (j | j) <;> simp [J, Matrix.one_apply, apply_ite f]
theorem aux_lem_22712 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : AuxNs196 g R) :
    f.mapMatrix (Aᵀ * J (Fin g) R + J (Fin g) R * A) =
      (f.mapMatrix A)ᵀ * J (Fin g) S + J (Fin g) S * f.mapMatrix A := by
  rw [map_add, map_mul, map_mul, eq_of_ring_hom_lem_8]; rfl
theorem aux_iff_lem_1888 {A : AuxNs196 g ℤ} : aux_sym_2941 (aux_sym_345 A) ↔ aux_sym_2941 A := by
  have := aux_lem_22712 (Int.castRingHom ℚ) A
  constructor
  · intro h; exact aux_sym_5009 (this.trans (h.trans (by ext i j; simp [aux_sym_345])))
  · intro h; unfold aux_sym_2941 at h; rw [h, map_zero] at this; exact this.symm
theorem aux_lem_21522 (N : ℕ) {A : AuxNs196 g ℤ} (h : aux_sym_2941 A) : aux_sym_2941 (aux_sym_3555 N A) := by
  have := aux_lem_22712 (Int.castRingHom (ZMod N)) A
  unfold aux_sym_2941 at h; rw [h, map_zero] at this; exact this.symm
theorem aux_lem_25237 {R : Type} [CommRing R] {u v A : AuxNs196 g R} {k : ℤ} (h : u * v = 1)
    (hu : uᵀ * J (Fin g) R * u = k • J (Fin g) R) (hA : aux_sym_2941 A) : aux_sym_2941 (u * A * v) := by
  have h' : vᵀ * uᵀ = 1 := by rw [← transpose_mul, h, transpose_one]
  have : (u * A * v)ᵀ * J (Fin g) R + J (Fin g) R * (u * A * v) =
      vᵀ * (Aᵀ * (uᵀ * J (Fin g) R * u) + uᵀ * J (Fin g) R * u * A) * v := by
    simp only [transpose_mul, mul_add, add_mul, mul_assoc, h, mul_one]
    rw [← mul_assoc vᵀ uᵀ, h', one_mul]
  unfold aux_sym_2941 at *
  rw [this, hu, mul_smul_comm, smul_mul_assoc, ← smul_add, hA, smul_zero, mul_zero, zero_mul]
theorem of_ring_hom_complex_lem_7 {ρ : ℂ ≃+* ℂ} {a b : aux_sym_3628 g} {u : ℕ → AuxNs196 g ℤ} (m : AuxNs1714 ρ a b u) {N : ℕ} (hN : 0 < N)
    {v A : AuxNs196 g ℤ} (h : AuxNs1940 N (u N * v) 1) (hA : aux_sym_2941 A) : aux_sym_2941 (aux_sym_3555 N (u N * A * v)) := by
  obtain ⟨k, -, c⟩ := m.mul N hN
  have e := aux_sym_4059.1 c
  have e' := aux_sym_4059.1 h
  have j : aux_sym_3555 N (J (Fin g) ℤ) = J (Fin g) (ZMod N) := eq_of_ring_hom_lem_8 _
  rw [map_mul, map_mul, map_zsmul, j] at e
  rw [map_mul, map_one] at e'
  rw [map_mul, map_mul]
  exact aux_lem_25237 e' e (aux_lem_21522 N hA)
theorem aux_lem_26816 {R : Type} [CommRing R] (W : AuxNs196 g R) : aux_sym_2941 (W + J (Fin g) R * Wᵀ * J (Fin g) R) := by
  unfold aux_sym_2941
  simp only [transpose_add, transpose_mul, transpose_transpose, J_transpose, add_mul, mul_add, neg_mul, mul_neg,
    neg_neg, mul_assoc, J_squared, mul_one]
  rw [← mul_assoc (J (Fin g) R) (J (Fin g) R), J_squared]; simp
theorem aux_eq_lem_7831 {R : Type} [CommRing R] {W : AuxNs196 g R} (h : aux_sym_2941 W) : J (Fin g) R * Wᵀ * J (Fin g) R = W := by
  rw [mul_assoc, eq_neg_of_add_eq_zero_left h, mul_neg, ← mul_assoc, J_squared]; simp
def aux_sym_1028 (Y : AuxNs196 g ℚ) : AuxNs196 g ℚ →ₗ[ℚ] AuxNs196 g ℚ := LinearMap.mulRight ℚ Y - LinearMap.mulLeft ℚ Y
def aux_sym_8947 (g : ℕ) : AuxNs196 g ℚ →ₗ[ℚ] AuxNs196 g ℚ :=
  LinearMap.mulRight ℚ (J (Fin g) ℚ) ∘ₗ (transposeLinearEquiv _ _ ℚ ℚ).toLinearMap + LinearMap.mulLeft ℚ (J (Fin g) ℚ)
theorem aux_eq_lem_8142 (Y A : AuxNs196 g ℚ) : aux_sym_1028 Y A = A * Y - Y * A := rfl
theorem aux_eq_lem_12288 (A : AuxNs196 g ℚ) : aux_sym_8947 g A = Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A := rfl
theorem submodule_mem_lem_44 {N : ℕ} {A : AuxNs196 g ℤ} (h : aux_sym_2941 (aux_sym_3555 N A)) :
    ∃ Z : AuxNs196 g ℤ, ((1 : ℕ) : ℚ) • aux_sym_8947 g (aux_sym_345 A) - (N : ℚ) • aux_sym_345 Z ∈ (⊥ : Submodule ℚ (AuxNs196 g ℚ)) := by
  have : AuxNs1940 N (Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A) 0 :=
    aux_sym_4059.2 ((aux_lem_22712 (Int.castRingHom (ZMod N)) A).trans (h.trans (map_zero _).symm))
  obtain ⟨Z, aux_sym_5944⟩ := aux_eq_lem_577 this
  have e : aux_sym_345 (Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A) = aux_sym_8947 g (aux_sym_345 A) := aux_lem_22712 (Int.castRingHom ℚ) A
  refine ⟨Z, ?_⟩
  rw [Nat.cast_one, one_smul, ← e, aux_sym_5944, Submodule.mem_bot]
  ext i j; simp [aux_sym_345]

end aux_sym_918
end aux_sym_9078
