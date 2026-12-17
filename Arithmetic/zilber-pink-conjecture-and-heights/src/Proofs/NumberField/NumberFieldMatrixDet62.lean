import Proofs.NumberField.NumberFieldMatrixDet66
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Measure.MeasureMatrixSubmodule15
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4354
open Matrix Module NumberField aux_sym_6671.L aux_sym_6671.E.AuxNs2752
open W (auxDef_194 auxDef_2239)
open aux_sym_7836 (aux_sym_3395)
theorem aux_lem_1011 : aux_sym_10278.AuxNs3924 := fun n => ⟨(1 + (2 * (n * n) + 2) * (n * n)) * 2, fun D X hn s hX => by
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 s.1).nonempty
  have f : IsField (aux_decl_138 D.L ℚ) := ⟨exists_pair_ne _, fun x y => Subtype.ext (aux_eq_lem_2951 D.mem x.2 y.2), fun {a} h =>
    let ⟨b, m, e⟩ := aux_sym_9457 s a.2 fun z => h (Subtype.ext z)
    ⟨⟨b, m⟩, Subtype.ext e⟩⟩
  have e : auxDef_2239 D = aux_decl_138 D.L ℚ := Set.ext fun _ => aux_sym_3892.symm
  refine ⟨by rwa [e, Algebra.adjoin_eq], ?_⟩
  obtain ⟨K, _, ρ, h⟩ : ∃ (K : Type) (_ : Field K) (ρ : K →+* aux_sym_5046 D.n ℚ), ∀ ω, ω ∈ aux_decl_138 D.L ℚ ↔ ∃ x, ρ x = ω :=
    ⟨aux_decl_138 D.L ℚ, f.toField, (aux_decl_138 D.L ℚ).val.toRingHom, fun ω => ⟨fun h => ⟨⟨ω, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩⟩
  have : CharZero K := ρ.charZero
  have : FiniteDimensional ℚ K := Module.Finite.of_injective ρ.toRatAlgHom.toLinearMap ρ.injective
  have : NumberField K := {}
  have m : ∀ x, ρ x ∈ aux_decl_138 D.L ℚ := fun x => (h _).2 ⟨x, rfl⟩
  have rk : finrank ℚ K ≤ n * n := (LinearMap.finrank_le_finrank_of_injective (f := ρ.toRatAlgHom.toLinearMap) ρ.injective).trans
    (by rw [finrank_matrix]; simpa using Nat.mul_le_mul hn hn)
  let z : aux_sym_5046 D.n ℤ →+* aux_sym_5046 D.n ℚ := (Int.castRingHom ℚ).mapMatrix
  have aux_sym_2279 : ∀ A, IsIntegral ℤ (z A) := fun A => (Matrix.isIntegral A).map z.toIntAlgHom
  have aux_sym_8706 : z (aux_sym_9261 D.L ℤ) = aux_sym_9261 D.L ℚ := Matrix.ext fun _ _ => rfl
  have d0 : (aux_sym_9261 D.L ℤ).det ≠ 0 := fun q => det_ne_zero_lem_7 (R := ℚ) D.mem (by rw [← aux_sym_8706, ← RingHom.map_det, q, map_zero])
  have k : ∀ ξ : K, (∀ t, IsIntegral ℤ t → ∃ z : ℤ, Algebra.trace ℚ K (ξ * t) = z) → ∃ A, z A = ρ ((aux_sym_9261 D.L ℤ).det • ξ) := fun ξ a => by
    have : ∀ i j, ∃ u : ℤ, (aux_sym_9261 D.L ℚ * ρ ξ) i j = u := fun i j => by
      have c : ∀ i, ad D.L ℚ (Pi.single i 1) = z (D.L.c i) := fun i => by simp [ad, Pi.single_apply, z]
      obtain ⟨t, t1, t2⟩ := trace_eq_of_matrix_ring_hom_lem_3 ρ (aux_sym_2279 (D.L.c i * D.L.c j)) fun x => by
        rw [map_mul, ← c, ← c, ← mul_assoc, aux_sym_3892.1 (m x), mul_assoc, aux_sym_3892.1 (m x), mul_assoc]
      refine (a t t1).imp fun u hu => Eq.trans ?_ ((t2 ξ).trans hu)
      rw [map_mul, ← c, ← c, ← mul_assoc, aux_sym_3892.1 (m ξ), mul_assoc, ← aux_eq_lem_2242 (m ξ), ← trace_eq_lem_82, mulVec_mulVec]
      simp
    choose u hu using this
    refine ⟨(aux_sym_9261 D.L ℤ).adjugate * of u, ?_⟩
    rw [map_mul, show z (of u) = z (aux_sym_9261 D.L ℤ) * ρ ξ from Matrix.ext fun i j => (hu i j).symm, ← mul_assoc, ← map_mul, adjugate_mul,
      map_zsmul, map_one, map_zsmul, smul_mul_assoc, one_mul]
  have aux_sym_3308 := Int.natAbs_le_of_dvd_ne_zero (finrank_of_trace_lem _ fun ξ a => (k ξ a).elim fun A q =>
    (isIntegral_algHom_iff ρ.toIntAlgHom ρ.injective).1 (q ▸ aux_sym_2279 A :)) (pow_ne_zero _ d0)
  rw [Int.natAbs_pow] at aux_sym_3308
  obtain ⟨b, hb⟩ := aux_sym_6929.aux_sym_1633.small K
  choose A hA using fun i => k (b i) fun t a => (IsIntegrallyClosed.isIntegral_iff.1
    (Algebra.isIntegral_trace ((hb i).1.mul a))).imp fun _ => Eq.symm
  refine ⟨Set.range A, e ▸ Set.Subset.antisymm ((Submodule.span_le (p := (aux_decl_138 D.L ℚ).toSubmodule)).2 ?_) fun ω q => ?_, ?_⟩
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact (congrArg (· ∈ aux_decl_138 D.L ℚ) (hA i)).mpr (m _)
  · obtain ⟨x, rfl⟩ := (h ω).1 q
    rw [← b.sum_repr x, map_sum]
    refine sum_mem (S := Submodule.span ℚ (aux_sym_3395 '' Set.range A)) fun i _ => ?_
    rw [map_rat_smul]
    refine Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ ((Int.cast_ne_zero (α := ℚ)).2 d0)).1 ?_)
    rw [Int.cast_smul_eq_zsmul, ← map_zsmul, ← hA]
    exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, rfl⟩
  rintro _ ⟨i, rfl⟩ y hy v
  have r : (A i).map (Int.cast : ℤ → ℝ) = (ρ ((aux_sym_9261 D.L ℤ).det • b i)).map (algebraMap ℚ ℝ) := by rw [← hA]; ext; simp [z]
  have c : (A i).map (Int.cast : ℤ → ℝ) ∈ aux_decl_138 D.L ℝ := r ▸ aux_mem_lem_1184 (m _)
  obtain ⟨P, P', d, u, q, w⟩ := aux_lem_15494 (Q := D.aux_sym_6532 y) (T := (A i).map Int.cast) (connectedComponentIn_subset _ _ hy).2 (by
    generalize (A i).map (Int.cast : ℤ → ℝ) = T at c
    have k : Tᵀ * aux_sym_9261 D.L ℝ = aux_sym_9261 D.L ℝ * T := aux_lem_10768 fun u v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, aux_eq_lem_11030 c]
    have c' := (Commute.one_right T).add_right ((Commute.pow_right (aux_sym_3892.1 c y) 2).smul_right (2 : ℝ))
    rw [AuxStruct54.aux_sym_6532, mul_neg, neg_mul, ← mul_assoc, k, mul_assoc, mul_assoc, c'.eq])
  rw [aux_sym_10278.aux_sym_8639, aux_sym_10278.aux_sym_8639, q, w, pow_mul]
  refine aux_sym_2672 u (fun j => ?_) v
  obtain ⟨φ, hφ⟩ := ring_hom_complex_eq_of_matrix_lem_2 ρ _ u (by rw [← r, w, mul_assoc, mul_eq_one_comm.1 u, mul_one]) j
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hφ, map_zsmul, zsmul_eq_mul, norm_mul, Complex.norm_intCast, ← Int.cast_abs,
    ← Nat.cast_natAbs]
  exact (mul_le_mul_of_nonneg_left ((hb i).2 φ) (Nat.cast_nonneg _)).trans (by
    exact_mod_cast aux_le_lem_107 rk (by rw [Int.abs_eq_natAbs] at hX; exact_mod_cast hX) aux_sym_3308)⟩
end aux_sym_6671.aux_sym_4354
