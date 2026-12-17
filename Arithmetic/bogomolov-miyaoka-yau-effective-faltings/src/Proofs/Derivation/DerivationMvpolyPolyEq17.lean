import Proofs.General.AuxLemmas941

noncomputable section

open Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.aux_sym_279
open AuxNs5459 (AuxStruct22 aux_decl_1015 auxDef_7241)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {n : ℕ}

private lemma poly_aeval_eq_of_mvpoly_lem_7 (ξ : Fin n → K) (t : K) (a : MvPolynomial (Fin n) k) :
    auxDef_7241 ξ t (Polynomial.C a) = MvPolynomial.aeval ξ a := by
  simp [auxDef_7241]

private lemma mvpoly_poly_eq_zero_lem_4 (ξ : Fin n → K) (t : K) :
    auxDef_7241 ξ t (0 : Polynomial (MvPolynomial (Fin n) k)) = 0 := by
  simp [auxDef_7241]

private lemma eq_of_mvpoly_poly_lem_8 (ξ : Fin n → K) (t : K) (p q : Polynomial (MvPolynomial (Fin n) k)) :
    auxDef_7241 ξ t (p + q) = auxDef_7241 ξ t p + auxDef_7241 ξ t q := by
  simp [auxDef_7241, Polynomial.eval₂_add]

private lemma eq_of_mvpoly_poly_lem_37 (ξ : Fin n → K) (t : K) (p q : Polynomial (MvPolynomial (Fin n) k)) :
    auxDef_7241 ξ t (p * q) = auxDef_7241 ξ t p * auxDef_7241 ξ t q := by
  simp [auxDef_7241, Polynomial.eval₂_mul]

private lemma poly_eq_of_mvpoly_lem_2 (ξ : Fin n → K) (t : K) (p : Polynomial (MvPolynomial (Fin n) k)) :
    auxDef_7241 ξ t (p * Polynomial.X) = auxDef_7241 ξ t p * t := by
  simp [auxDef_7241]

private lemma poly_eq_of_mvpoly_lem_18 (p : Polynomial (MvPolynomial (Fin n) k)) :
    Polynomial.derivative (p * Polynomial.X) = Polynomial.derivative p * Polynomial.X + p := by
  simp [Polynomial.derivative_mul]

private lemma mem_of_derivation_lem_12 (D : Derivation k K K) {S : Set K} (hS : S ⊆ R)
    (hD : ∀ s ∈ S, D s ∈ R) {s : K} (hs : s ∈ Algebra.adjoin k S) : D s ∈ R := by
  induction hs using Algebra.adjoin_induction with
  | mem x hx => exact hD x hx
  | algebraMap r => simp [R.zero_mem]
  | add x y _ _ ihx ihy => rw [map_add]; exact R.add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact R.add_mem (R.mul_mem (Algebra.adjoin_le hS hx) ihy) (R.mul_mem (Algebra.adjoin_le hS hy) ihx)

private lemma poly_mem_of_derivation_mvpoly_lem (D : Derivation k K K) (ξ : Fin n → K) (t : K)
    (hξ : ∀ a : MvPolynomial (Fin n) k, D (MvPolynomial.aeval ξ a) ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) :
    D (auxDef_7241 ξ t S) - auxDef_7241 ξ t (Polynomial.derivative S) * D t ∈ R := by
  induction S using Polynomial.induction_on with
  | C a => simpa [poly_aeval_eq_of_mvpoly_lem_7, mvpoly_poly_eq_zero_lem_4] using hξ a
  | add p q hp hq =>
    rw [eq_of_mvpoly_poly_lem_8, map_add, Polynomial.derivative_add, eq_of_mvpoly_poly_lem_8]
    convert R.add_mem hp hq using 1
    ring
  | monomial m a ih =>
    rw [pow_succ, ← mul_assoc, poly_eq_of_mvpoly_lem_2, poly_eq_of_mvpoly_lem_18, eq_of_mvpoly_poly_lem_8, poly_eq_of_mvpoly_lem_2,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    convert R.mul_mem ht ih using 1
    ring

private lemma aeval_mem_lem_8 (ξ : Fin n → K) (a : MvPolynomial (Fin n) k) :
    MvPolynomial.aeval ξ a ∈ Algebra.adjoin k (range ξ) := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨a, rfl⟩

variable [Algebra k ℂ]

private lemma aux_sym_6400 (φ : aux_sym_7939 R) {s : K} (h : s ∈ R) :
    φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, h⟩ := by
  simp [aux_sym_7939.val, h]

private lemma aux_lem_530 (φ : aux_sym_7939 R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    φ.val (x + y) = φ.val x + φ.val y := by
  rw [aux_sym_6400 φ hx, aux_sym_6400 φ hy, aux_sym_6400 φ (R.add_mem hx hy), ← map_add]
  rfl

private lemma aux_lem_585 (φ : aux_sym_7939 R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    φ.val (x * y) = φ.val x * φ.val y := by
  rw [aux_sym_6400 φ hx, aux_sym_6400 φ hy, aux_sym_6400 φ (R.mul_mem hx hy), ← map_mul]
  rfl

private lemma alg_hom_eq_lem_4 (φ : aux_sym_7939 R) (c : k) : φ.val (algebraMap k K c) = algebraMap k ℂ c := by
  rw [aux_sym_6400 φ (R.algebraMap_mem c)]
  exact (show R →ₐ[k] ℂ from φ).commutes c

private lemma aux_sym_290 (φ : aux_sym_7939 R) : φ.val (0 : K) = 0 := by
  simpa using alg_hom_eq_lem_4 φ 0

private lemma aux_lem_319 (φ : aux_sym_7939 R) : φ.val (1 : K) = 1 := by
  simpa using alg_hom_eq_lem_4 φ 1

private def aux_sym_3781 (D : Derivation k K K) (τ : AuxStruct22 n → aux_sym_7939 R) (ζ : AuxStruct22 n) (j : Fin n) (s : K) : ℂ :=
  fderiv ℂ (aux_sym_7939.val s ∘ τ) ζ (aux_decl_1015 j) - (τ ζ).val (D s)

section auxDef_3405
variable (D : Derivation k K K) (τ : AuxStruct22 n → aux_sym_7939 R) (ζ : AuxStruct22 n) (j : Fin n)

private lemma alg_hom_eq_zero_lem_11 (c : k) : aux_sym_3781 D τ ζ j (algebraMap k K c) = 0 := by
  have hf : aux_sym_7939.val (algebraMap k K c) ∘ τ = fun _ => algebraMap k ℂ c :=
    funext fun z => alg_hom_eq_lem_4 (τ z) c
  simp [aux_sym_3781, hf, aux_sym_290]

private lemma aux_lem_13889 : aux_sym_3781 D τ ζ j 0 = 0 := by
  simpa using alg_hom_eq_zero_lem_11 D τ ζ j 0

private lemma aux_lem_3819 : aux_sym_3781 D τ ζ j 1 = 0 := by
  simpa using alg_hom_eq_zero_lem_11 D τ ζ j 1

variable (hdiff : ∀ s ∈ R, DifferentiableAt ℂ (aux_sym_7939.val s ∘ τ) ζ) (h_step_3064 : ∀ s ∈ R, D s ∈ R)
include hdiff h_step_3064

private lemma aux_eq_lem_9397 {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    aux_sym_3781 D τ ζ j (x + y) = aux_sym_3781 D τ ζ j x + aux_sym_3781 D τ ζ j y := by
  have hf : aux_sym_7939.val (x + y) ∘ τ = aux_sym_7939.val x ∘ τ + aux_sym_7939.val y ∘ τ :=
    funext fun z => aux_lem_530 (τ z) hx hy
  simp only [aux_sym_3781]
  rw [hf, fderiv_add (hdiff x hx) (hdiff y hy), map_add, aux_lem_530 _ (h_step_3064 x hx) (h_step_3064 y hy)]
  simp only [FunLike.coe_add, Pi.add_apply]
  ring

private lemma aux_lem_20300 {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    aux_sym_3781 D τ ζ j (x * y) = (τ ζ).val x * aux_sym_3781 D τ ζ j y + (τ ζ).val y * aux_sym_3781 D τ ζ j x := by
  have hf : aux_sym_7939.val (x * y) ∘ τ = (aux_sym_7939.val x ∘ τ) * (aux_sym_7939.val y ∘ τ) :=
    funext fun z => aux_lem_585 (τ z) hx hy
  simp only [aux_sym_3781]
  rw [hf, fderiv_mul (hdiff x hx) (hdiff y hy), Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    aux_lem_530 _ (R.mul_mem hx (h_step_3064 y hy)) (R.mul_mem hy (h_step_3064 x hx)), aux_lem_585 _ hx (h_step_3064 y hy),
    aux_lem_585 _ hy (h_step_3064 x hx)]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Function.comp_apply]
  ring

private lemma aux_eq_zero_lem_1719 {S : Set K} (hS : S ⊆ R) (h : ∀ s ∈ S, aux_sym_3781 D τ ζ j s = 0)
    {s : K} (hs : s ∈ Algebra.adjoin k S) : aux_sym_3781 D τ ζ j s = 0 := by
  induction hs using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r => exact alg_hom_eq_zero_lem_11 D τ ζ j r
  | add x y hx hy ihx ihy =>
    rw [aux_eq_lem_9397 D τ ζ j hdiff h_step_3064 (Algebra.adjoin_le hS hx) (Algebra.adjoin_le hS hy), ihx, ihy, add_zero]
  | mul x y hx hy ihx ihy =>
    rw [aux_lem_20300 D τ ζ j hdiff h_step_3064 (Algebra.adjoin_le hS hx) (Algebra.adjoin_le hS hy), ihx, ihy]
    ring

private lemma poly_eq_of_mvpoly_aeval_lem (ξ : Fin n → K) (t : K) (hξ : ∀ a : MvPolynomial (Fin n) k, aux_sym_3781 D τ ζ j (MvPolynomial.aeval ξ a) = 0)
    (aux_sym_1515 : ∀ S : Polynomial (MvPolynomial (Fin n) k), auxDef_7241 ξ t S ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) :
    aux_sym_3781 D τ ζ j (auxDef_7241 ξ t S) = (τ ζ).val (auxDef_7241 ξ t (Polynomial.derivative S)) * aux_sym_3781 D τ ζ j t := by
  induction S using Polynomial.induction_on with
  | C a => simp [poly_aeval_eq_of_mvpoly_lem_7, mvpoly_poly_eq_zero_lem_4, hξ, aux_sym_290]
  | add p q hp hq =>
    rw [eq_of_mvpoly_poly_lem_8, aux_eq_lem_9397 D τ ζ j hdiff h_step_3064 (aux_sym_1515 p) (aux_sym_1515 q), hp, hq, Polynomial.derivative_add,
      eq_of_mvpoly_poly_lem_8, aux_lem_530 _ (aux_sym_1515 _) (aux_sym_1515 _)]
    ring
  | monomial m a ih =>
    have hp := aux_sym_1515 (Polynomial.C a * Polynomial.X ^ m)
    rw [pow_succ, ← mul_assoc, poly_eq_of_mvpoly_lem_2, aux_lem_20300 D τ ζ j hdiff h_step_3064 hp ht, ih, poly_eq_of_mvpoly_lem_18,
      eq_of_mvpoly_poly_lem_8, poly_eq_of_mvpoly_lem_2, aux_lem_530 _ (R.mul_mem (aux_sym_1515 _) ht) hp, aux_lem_585 _ (aux_sym_1515 _) ht]
    ring

end auxDef_3405

theorem aux_lem_25889 : auxDef_3452 := by
  intro h_step_12801 h_step_28285 k K _ _ _ _ n ξ t Δ Z aux_sym_5944 D hD
  obtain ⟨-, -, hδ, aux_sym_1515, -⟩ := h_step_12801 k K n ξ t Δ Z aux_sym_5944
  obtain ⟨-, -, aux_sym_3024⟩ := h_step_28285 k K n ξ t Δ Z aux_sym_5944
  obtain ⟨-, ⟨P, -, ⟨a, b, hab⟩, hdvd⟩, -⟩ := aux_sym_5944
  set δ := MvPolynomial.aeval ξ Δ with h_step_52427
  have aux_sym_1515 : ∀ S, auxDef_7241 ξ t S ∈ mvpolySubalgebraAevalDef_3 ξ t Δ := fun S => (aux_sym_1515 S).1
  have ht : t ∈ mvpolySubalgebraAevalDef_3 ξ t Δ := Algebra.subset_adjoin (mem_insert _ _)
  have hinv : δ⁻¹ ∈ mvpolySubalgebraAevalDef_3 ξ t Δ := Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert _ _))
  have hrange : range ξ ⊆ mvpolySubalgebraAevalDef_3 ξ t Δ := fun _ hx =>
    Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert_of_mem _ hx))
  have hgen : insert t (insert δ⁻¹ (range ξ)) ⊆ mvpolySubalgebraAevalDef_3 ξ t Δ := Algebra.subset_adjoin
  have hP0 : auxDef_7241 ξ t P = 0 := (hdvd P).2 dvd_rfl
  have h_step_20222 : auxDef_7241 ξ t b * auxDef_7241 ξ t (Polynomial.derivative P) = δ := by
    have := congrArg (auxDef_7241 ξ t) hab
    rwa [eq_of_mvpoly_poly_lem_8, eq_of_mvpoly_poly_lem_37, eq_of_mvpoly_poly_lem_37, hP0, mul_zero, zero_add, poly_aeval_eq_of_mvpoly_lem_7] at this
  have h_step_5999 : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ
  have hunit : auxDef_7241 ξ t (Polynomial.derivative P) * (auxDef_7241 ξ t b * δ⁻¹) = 1 := by
    rw [← h_step_5999, ← h_step_20222]
    ring
  have h_step_3064 : ∀ j, ∀ s ∈ mvpolySubalgebraAevalDef_3 ξ t Δ, D j s ∈ mvpolySubalgebraAevalDef_3 ξ t Δ := by
    intro j
    have h_step_14463 : ∀ a, D j (MvPolynomial.aeval ξ a) ∈ mvpolySubalgebraAevalDef_3 ξ t Δ := fun a =>
      mem_of_derivation_lem_12 (D j) hrange
        (by rintro _ ⟨i, rfl⟩; rw [hD]; split_ifs <;> simp)
        (aeval_mem_lem_8 ξ a)
    have h_step_21322 : D j t ∈ mvpolySubalgebraAevalDef_3 ξ t Δ := by
      have h := poly_mem_of_derivation_mvpoly_lem (D j) ξ t h_step_14463 ht P
      rw [hP0, map_zero, zero_sub] at h
      have he : D j t = -(-(auxDef_7241 ξ t (Polynomial.derivative P) * D j t) * (auxDef_7241 ξ t b * δ⁻¹)) := by
        linear_combination (-(D j t)) * hunit
      rw [he]
      exact Subalgebra.neg_mem _ (Subalgebra.mul_mem _ h (Subalgebra.mul_mem _ (aux_sym_1515 b) hinv))
    have h_step_12262 : D j δ⁻¹ ∈ mvpolySubalgebraAevalDef_3 ξ t Δ := by
      have h := congrArg (D j) h_step_5999
      rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
      have he : D j δ⁻¹ = -(δ⁻¹ * δ⁻¹ * D j δ) := by
        linear_combination δ⁻¹ * h - D j δ⁻¹ * h_step_5999
      rw [he]
      exact Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hinv hinv) (h_step_14463 Δ))
    intro s hs
    refine mem_of_derivation_lem_12 (D j) hgen ?_ hs
    rintro _ (rfl | rfl | ⟨i, rfl⟩)
    · exact h_step_21322
    · exact h_step_12262
    · simpa using h_step_14463 (MvPolynomial.X i)
  intro s hs j
  refine ⟨h_step_3064 j s hs, fun O τ hτ ζ hζ => ?_⟩
  have hdiff : ∀ s ∈ mvpolySubalgebraAevalDef_3 ξ t Δ, DifferentiableAt ℂ (aux_sym_7939.val s ∘ τ) ζ := fun s hs =>
    ((aux_sym_3024 s hs).1 O τ hτ).differentiableAt (hτ.1.mem_nhds hζ)
  have hξ : ∀ i, aux_sym_3781 (D j) τ ζ j (ξ i) = 0 := by
    intro i
    have aux_sym_398 : aux_sym_7939.val (ξ i) ∘ τ =ᶠ[𝓝 ζ] fun z : AuxStruct22 n => z i := by
      filter_upwards [hτ.1.mem_nhds hζ] with z hz
      exact congrFun (hτ.2.2 z hz).2 i
    have h_step_23906 : (fun z : AuxStruct22 n => z i) = ⇑(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i) :=
      rfl
    simp only [aux_sym_3781]
    rw [aux_sym_398.fderiv_eq, h_step_23906, ContinuousLinearMap.fderiv, hD]
    split_ifs with h
    · subst h; simp [aux_decl_1015, aux_lem_319]
    · simp [aux_decl_1015, h, aux_sym_290]
  have aux_sym_8159 : ∀ a, aux_sym_3781 (D j) τ ζ j (MvPolynomial.aeval ξ a) = 0 := fun a =>
    aux_eq_zero_lem_1719 (D j) τ ζ j hdiff (h_step_3064 j) hrange (by rintro _ ⟨i, rfl⟩; exact hξ i)
      (aeval_mem_lem_8 ξ a)
  have h_step_31799 : (τ ζ).val (auxDef_7241 ξ t (Polynomial.derivative P)) ≠ 0 := by
    intro h0
    have := congrArg (τ ζ).val hunit
    rw [aux_lem_585 _ (aux_sym_1515 _) (Subalgebra.mul_mem _ (aux_sym_1515 b) hinv), h0, zero_mul, aux_lem_319] at this
    exact zero_ne_one this
  have hdt : aux_sym_3781 (D j) τ ζ j t = 0 := by
    have h := poly_eq_of_mvpoly_aeval_lem (D j) τ ζ j hdiff (h_step_3064 j) ξ t aux_sym_8159 aux_sym_1515 ht P
    rw [hP0, aux_lem_13889 (D j) τ ζ j] at h
    exact (mul_eq_zero.1 h.symm).resolve_left h_step_31799
  have h_step_10356 : aux_sym_3781 (D j) τ ζ j δ⁻¹ = 0 := by
    have h_step_50717 : δ ∈ mvpolySubalgebraAevalDef_3 ξ t Δ := Algebra.adjoin_le hrange (aeval_mem_lem_8 ξ Δ)
    have h := aux_lem_20300 (D j) τ ζ j hdiff (h_step_3064 j) h_step_50717 hinv
    rw [h_step_5999, aux_lem_3819 (D j) τ ζ j, aux_sym_8159 Δ, mul_zero, add_zero] at h
    have h_step_32545 : (τ ζ).val δ ≠ 0 := by
      intro h0
      have := congrArg (τ ζ).val h_step_5999
      rw [aux_lem_585 _ h_step_50717 hinv, h0, zero_mul, aux_lem_319] at this
      exact zero_ne_one this
    exact (mul_eq_zero.1 h.symm).resolve_left h_step_32545
  have aux_sym_3246 := aux_eq_zero_lem_1719 (D j) τ ζ j hdiff (h_step_3064 j) hgen
    (by rintro _ (rfl | rfl | ⟨i, rfl⟩); exacts [hdt, h_step_10356, hξ i]) hs
  exact sub_eq_zero.1 aux_sym_3246

end aux_sym_5167.aux_sym_7962.aux_sym_279
