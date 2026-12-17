module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix35

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open aux_sym_4157 AuxNs3019 Matrix
open scoped MatrixGroups Classical

namespace AuxNs3184

variable {p : ℕ} [Fact p.Prime]

theorem eq_of_matrix_zmod_lem_83 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (n g : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : aux_sym_9481 ρ n (aux_sym_9481 ρ g φ) = aux_sym_9481 ρ (n * g) φ := by
  funext x
  simp only [aux_sym_9481, map_mul, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

theorem mem_of_matrix_zmod_lem_10 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {a b : SL(2, ZMod p)}
    (ha : a ∈ matrixZmodFinsetDef_7 J) (hb : b ∈ matrixZmodFinsetDef_7 J) : a * b ∈ matrixZmodFinsetDef_7 J := by
  simp only [matrixZmodFinsetDef_7, Finset.mem_filter, Finset.mem_univ, true_and,
    Matrix.SpecialLinearGroup.coe_mul] at *
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · left; rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
  · right; rw [Matrix.mul_assoc, hb, Matrix.mul_neg, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
  · right; rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.neg_mul, Matrix.mul_assoc]
  · left; rw [Matrix.mul_assoc, hb, Matrix.mul_neg, ← Matrix.mul_assoc, ha, Matrix.neg_mul, neg_neg,
      Matrix.mul_assoc]

theorem mem_of_matrix_zmod_lem_4 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {a : SL(2, ZMod p)}
    (ha : a ∈ matrixZmodFinsetDef_7 J) : a⁻¹ ∈ matrixZmodFinsetDef_7 J := by
  have h1 : (a⁻¹ : SL(2, ZMod p)).1 * a.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have h2 : a.1 * (a⁻¹ : SL(2, ZMod p)).1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  simp only [matrixZmodFinsetDef_7, Finset.mem_filter, Finset.mem_univ, true_and] at *
  have e1 : (a⁻¹ : SL(2, ZMod p)).1 * J = (a⁻¹ : SL(2, ZMod p)).1 * (J * a.1) * (a⁻¹ : SL(2, ZMod p)).1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
  rcases ha with ha | ha
  · left
    rw [e1, ← ha, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  · right
    rw [e1, neg_eq_iff_eq_neg.mp ha.symm, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, h1,
      Matrix.one_mul]

theorem sum_eq_of_zmod_lem_8 {M : Type*} [AddCommMonoid M] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {g : SL(2, ZMod p)} (hg : g ∈ matrixZmodFinsetDef_7 J) (h : SL(2, ZMod p) → M) :
    ∑ n ∈ matrixZmodFinsetDef_7 J, h (n * g) = ∑ n ∈ matrixZmodFinsetDef_7 J, h n :=
  Finset.sum_nbij' (fun n => n * g) (fun n => n * g⁻¹)
    (fun _ hn => mem_of_matrix_zmod_lem_10 hn hg)
    (fun _ hn => mem_of_matrix_zmod_lem_10 hn (mem_of_matrix_zmod_lem_4 hg))
    (fun n _ => by simp [mul_assoc]) (fun n _ => by simp [mul_assoc]) (fun _ _ => rfl)


theorem eq_of_matrix_zmod_lem_75 {M : Type*} [AddCommGroup M] (e : (Fin 2 → ZMod p) →+ M)
    (he : Function.Injective e) (A : M →+ M) (g J : Matrix (Fin 2) (Fin 2) (ZMod p)) (s : ℤˣ)
    (hg : ∀ u, A (e u) = e (u ᵥ* g)) (aux_sym_5952 : ∀ u, A (e (u ᵥ* J)) = (s : ℤ) • e ((u ᵥ* g) ᵥ* J)) :
    g * J = J * g ∨ g * J = -(J * g) := by
  have key : J * g = (s : ℤ) • (g * J) := by
    refine Matrix.ext_of_single_vecMul fun i => ?_
    have h := aux_sym_5952 (Pi.single i 1)
    rw [hg, ← map_zsmul] at h
    rw [← Matrix.vecMul_vecMul, he h, Matrix.vecMul_vecMul, Matrix.vecMul_smul]
  rcases Int.units_eq_one_or s with rfl | rfl
  · left; simpa using key.symm
  · right; simp only [Units.val_neg, Units.val_one, neg_smul, one_smul] at key; rw [key, neg_neg]

theorem of_matrix_zmod_lem_11 {J P Q : Matrix (Fin 2) (Fin 2) (ZMod p)} (hPQ : P * Q = 1) (aux_sym_5952 : AuxNs6298 J) :
    AuxNs6298 (Q * J * P) := by
  have aux_sym_6395 : (Q * J * P).det = J.det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, ← Matrix.det_mul, hPQ, Matrix.det_one,
      one_mul]
  refine ⟨?_, fun a => aux_sym_6395 ▸ aux_sym_5952.2 a⟩
  rw [Matrix.trace_mul_cycle, hPQ, Matrix.one_mul]
  exact aux_sym_5952.1

theorem linear_map_zmod_eq_lem_2 {M : Type*} [AddCommGroup M] (e e₀ : (Fin 2 → ZMod p) →+ M)
    (he : Function.Injective e) (he₀ : Function.Injective e₀) (hr : ∀ a, e₀ a ∈ e.range) :
    ∃ φ : (Fin 2 → ZMod p) ≃ₗ[ZMod p] (Fin 2 → ZMod p), ∀ a, e₀ a = e (φ a) := by
  choose φ hφ using hr
  let ψ : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) := AddMonoidHom.mk' φ fun a b => he (by
    rw [map_add, hφ, hφ, hφ, map_add])
  have hinj : Function.Injective (ψ.toZModLinearMap p) := fun a b hab => he₀ (by
    rw [← hφ, ← hφ]; exact congrArg e hab)
  exact ⟨LinearEquiv.ofInjectiveEndo _ hinj, fun a => (hφ a).symm⟩

theorem of_ring_hom_zmod_lem_6 {K : Type*} [Field K] (ι : K →+* ℂ) (ζ : K)
    (hζ : ι ζ = ZMod.stdAddChar (1 : ZMod p)) : IsPrimitiveRoot ζ p := by
  refine IsPrimitiveRoot.of_map_of_injective (f := ι) ?_ ι.injective
  rw [hζ, ← Int.cast_one, ZMod.stdAddChar_coe, Int.cast_one, mul_one]
  exact Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero

theorem eq_of_zmod_lem {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) {t : ZMod p}
    (h : ζ = ζ ^ t.val) : t = 1 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have := hζ.pow_inj (ZMod.val_lt t) hp (by rw [pow_one]; exact h.symm)
  exact (ZMod.val_eq_one hp t).mp this

theorem aux_lem_25460 {F K : Type*} [Field F] [Field K] [Algebra F K] (ι : K →+* ℂ) (ζ : K)
    (hζ : ι ζ = ZMod.stdAddChar (1 : ZMod p)) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (hρ : matrixZmodComplexDef_7 ρ) (g : SL(2, ZMod p)) (x y : ZMod p) :
    ∃ c ∈ IntermediateField.adjoin F {ζ}, ι c = ρ g x y := by
  have hmem := hρ.2.1 g x y
  rw [aux_sym_540, ← hζ, ← Set.image_singleton, ← RingHom.map_closure] at hmem
  obtain ⟨d, hd, h_step_42111⟩ := hmem
  have hp : (p : K) ≠ 0 := by
    intro h0
    have : ((p : ℂ)) = 0 := by rw [← map_natCast ι, h0, map_zero]
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) this
  refine ⟨d / (p : K) ^ 2, ?_, ?_⟩
  · refine div_mem ?_ (pow_mem (natCast_mem _ _) _)
    have hle : Subring.closure {ζ} ≤ (IntermediateField.adjoin F {ζ}).toSubalgebra.toSubring :=
      Subring.closure_le.mpr (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self F ζ))
    exact hle hd
  · have h_step_20161 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [map_div₀, map_pow, map_natCast, h_step_42111]
    field_simp

end AuxNs3184

open AuxNs3184 in
theorem aux_lem_30802 : AuxNs3184 := by
  intro h_step_17311 F _ _ W p n s k _ κ ρ ι τ μ hΔ h_step_44895 hT hS hW hM hNN
  obtain ⟨e, f, ζ, ⟨he, aux_sym_3326⟩, hf, hζ, hσ⟩ := h_step_17311 F W p n s k κ ρ ι τ μ hΔ h_step_44895 hT hS hW hM
  obtain ⟨e₀, J₀, ⟨he₀, -⟩, hJ₀, hN⟩ := hNN
  have hr : ∀ a, e₀ a ∈ e.range := fun a => aux_sym_3326 _ (by
    rw [← map_nsmul, show p • a = 0 from funext fun i => by simp [nsmul_eq_mul], map_zero])
  obtain ⟨φ, hφ⟩ := linear_map_zmod_eq_lem_2 e e₀ he he₀ hr
  set P := (LinearMap.toMatrix' (φ : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p)))ᵀ with h_step_45036
  set Q := (LinearMap.toMatrix' (φ.symm : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p)))ᵀ with h_step_49587
  have hP : ∀ a, a ᵥ* P = φ a := fun a => by
    rw [h_step_45036, Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]; rfl
  have hQ : ∀ a, a ᵥ* Q = φ.symm a := fun a => by
    rw [h_step_49587, Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]; rfl
  have hPQ : P * Q = 1 := Matrix.ext_of_single_vecMul fun i => by
    rw [← Matrix.vecMul_vecMul, hP, hQ, φ.symm_apply_apply, Matrix.vecMul_one]
  have hQP : ∀ u, (u ᵥ* Q) ᵥ* P = u := fun u => by rw [hQ, hP, φ.apply_symm_apply]
  have h_step_2418 : ∀ a, e₀ a = e (a ᵥ* P) := fun a => by rw [hP, hφ]
  set J := Q * J₀ * P with h_step_5234
  have aux_sym_5952 : AuxNs6298 J := of_matrix_zmod_lem_11 hPQ hJ₀
  have hprim : IsPrimitiveRoot ζ p := of_ring_hom_zmod_lem_6 ι ζ hζ
  set K := IntermediateField.adjoin F {ζ} with h_step_23840
  choose c h_step_55273 hc using aux_lem_25460 (F := F) ι ζ hζ ρ hW
  let Z : ((Fin 3 → ZMod p) → AlgebraicClosure F) → (Fin 3 → ZMod p) → AlgebraicClosure F :=
    fun h x => ∑ m ∈ matrixZmodFinsetDef_7 J, ∑ y, (∏ i, c m (x i) (y i)) * h y
  have aux_sym_5944 : ∀ h x, ι (Z h x) = ∑ m ∈ matrixZmodFinsetDef_7 J, aux_sym_9481 ρ m (fun y => ι (h y)) x := by
    intro h x
    simp only [Z, aux_sym_9481, map_sum, map_mul, map_prod, hc]
  have hfix : ∀ σ ∈ K.fixingSubgroup, ∀ x, σ (Z f x) = Z f x := by
    intro σ h_step_45491 x
    have h_step_34771 : ∀ a ∈ K, σ a = a := fun a ha => (IntermediateField.mem_fixingSubgroup_iff _ _).mp h_step_45491 a ha
    obtain ⟨t, g, h_step_43630, hg, hfg⟩ := hσ σ
    rw [h_step_34771 ζ (IntermediateField.mem_adjoin_simple_self F ζ)] at h_step_43630
    obtain rfl : t = 1 := eq_of_zmod_lem hprim h_step_43630
    have hg' : ∀ u, aux_sym_5431 W σ (e u) = e (u ᵥ* g.1) := fun u => by
      rw [hg]; congr 2; funext i; fin_cases i <;> simp
    obtain ⟨sg, hsg⟩ := hN σ
    have h_step_8379 : ∀ u, aux_sym_5431 W σ (e (u ᵥ* J)) = (sg : ℤ) • e ((u ᵥ* g.1) ᵥ* J) := by
      intro u
      have h := hsg (u ᵥ* Q) ((u ᵥ* g.1) ᵥ* Q) (by rw [h_step_2418, h_step_2418, hQP, hQP, hg'])
      rw [h_step_2418, h_step_2418] at h
      simpa only [h_step_5234, ← Matrix.vecMul_vecMul] using h
    have h_step_26496 : g ∈ matrixZmodFinsetDef_7 J := by
      simp only [matrixZmodFinsetDef_7, Finset.mem_filter, Finset.mem_univ, true_and]
      exact eq_of_matrix_zmod_lem_75 e he (aux_sym_5431 W σ) g.1 J sg hg' h_step_8379
    have h_step_28405 : σ (Z f x) = Z (fun y => σ (f y)) x := by
      simp only [Z, map_sum, map_mul, map_prod]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => ?_
      congr 1
      exact Finset.prod_congr rfl fun i _ => h_step_34771 _ (h_step_55273 _ _ _)
    apply ι.injective
    rw [h_step_28405, aux_sym_5944, aux_sym_5944]
    simp_rw [hfg]
    rw [show (fun y => aux_sym_9481 ρ g (fun y => ι (f y)) y) = aux_sym_9481 ρ g (fun y => ι (f y)) from rfl]
    simp_rw [eq_of_matrix_zmod_lem_83]
    exact sum_eq_of_zmod_lem_8 h_step_26496 (fun m => aux_sym_9481 ρ m (fun y => ι (f y)) x)
  have hmem : ∀ x, Z f x ∈ K := by
    intro x
    rw [← InfiniteGalois.fixedField_fixingSubgroup K]
    exact (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ' => hfix σ hσ' x
  have : FiniteDimensional F K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  refine ⟨J, K, inferInstance, NumberField.of_module_finite F K, inferInstance,
    ι.comp (algebraMap K (AlgebraicClosure F)), fun x => ⟨Z f x, hmem x⟩,
    hprim.intermediateField_adjoin_isCyclotomicExtension F, aux_sym_5952, fun a => rfl, fun x => ?_⟩
  show ι (Z f x) = _
  rw [aux_sym_5944]
  simp only [hf, matrixZmodComplexDef_8, aux_sym_9481, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => ?_
  ring


end aux_sym_5167.AuxNs105.aux_sym_66
