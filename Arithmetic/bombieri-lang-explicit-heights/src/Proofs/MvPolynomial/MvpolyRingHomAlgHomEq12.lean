module
public import Proofs.NumberField.NumberFieldPlaceMvpoly32

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs6103.AuxNs377
open aux_sym_4157 MvPolynomial

section Value
variable {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F)

theorem aux_lem_611 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := dif_pos h

theorem aux_sym_290 : z.val 0 = 0 := by rw [aux_lem_611 z (zero_mem _)]; exact map_zero z.φ

theorem aux_lem_319 : z.val 1 = 1 := by rw [aux_lem_611 z (one_mem _)]; exact map_one z.φ

theorem aux_lem_530 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [aux_lem_611 z ha, aux_lem_611 z hb, aux_lem_611 z (add_mem ha hb), ← map_add]; rfl

theorem aux_lem_585 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [aux_lem_611 z ha, aux_lem_611 z hb, aux_lem_611 z (mul_mem ha hb), ← map_mul]; rfl

theorem aux_lem_531 {a : K} (ha : a ∈ z.A) (n : ℕ) : z.val (a ^ n) = z.val a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, aux_lem_319]
  | succ n ih => rw [pow_succ, pow_succ, aux_lem_585 z (pow_mem ha n) ha, ih]

theorem aux_eq_lem_4 (n : ℕ) : z.val (n : K) = n := by
  induction n with
  | zero => rw [Nat.cast_zero, Nat.cast_zero, aux_sym_290]
  | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, aux_lem_530 z (natCast_mem _ n) (one_mem _), ih, aux_lem_319]

theorem sum_lem_4 {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i, g i ∈ z.A) :
    z.val (∑ i ∈ s, g i) = ∑ i ∈ s, z.val (g i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, aux_sym_290]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, aux_lem_530 z (h a) (sum_mem fun i _ => h i), ih]

theorem aux_lem_14696 {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i, g i ∈ z.A) :
    z.val (∏ i ∈ s, g i) = ∏ i ∈ s, z.val (g i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.prod_empty, Finset.prod_empty, aux_lem_319]
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha, aux_lem_585 z (h a) (prod_mem fun i _ => h i), ih]

theorem aux_sym_63 {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) (h0 : a ≠ 0) :
    z.val a⁻¹ = (z.val a)⁻¹ ∧ z.val a ≠ 0 := by
  have h : z.val a * z.val a⁻¹ = 1 := by rw [← aux_lem_585 z ha ha', mul_inv_cancel₀ h0, aux_lem_319]
  exact ⟨(inv_eq_of_mul_eq_one_right h).symm, left_ne_zero_of_mul_eq_one h⟩

theorem aux_sym_10227 {σ : Type} (ξ : σ → K) (hξ : ∀ i, ξ i ∈ z.A) (p : MvPolynomial σ ℤ) :
    aeval ξ p ∈ z.A ∧ z.val (aeval ξ p) = aeval (fun i => z.val (ξ i)) p := by
  let h_step_40291 : σ → z.A := fun i => ⟨ξ i, hξ i⟩
  have h1 : aeval ξ p = z.A.subtype (aeval h_step_40291 p) := by
    simp only [aeval_def]
    rw [eval₂_comp_left, RingHom.ext_int (z.A.subtype.comp (algebraMap ℤ z.A)) (algebraMap ℤ K)]
    rfl
  have hmem : aeval ξ p ∈ z.A := by rw [h1]; exact (aeval h_step_40291 p).2
  refine ⟨hmem, ?_⟩
  have h2 : (⟨aeval ξ p, hmem⟩ : z.A) = aeval h_step_40291 p := Subtype.ext h1
  have h3 : (⇑z.φ ∘ h_step_40291) = fun i => z.val (ξ i) := funext fun i => (aux_lem_611 z (hξ i)).symm
  rw [aux_lem_611 z hmem, h2]
  simp only [aeval_def]
  rw [eval₂_comp_left, RingHom.ext_int (z.φ.comp (algebraMap ℤ z.A)) (algebraMap ℤ F), h3]

end Value

section Cover
variable (P : Pair) {F : Type} [Field F] (z : AuxStruct13 P.K F)

theorem aeval_eq_of_mvpoly_lem_118 (hx : ∀ b, P.x b ∈ z.A) (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (b : Fin (P.M + 1))
    (p : MvPolynomial (Fin (P.M + 1)) ℤ) :
    aux_decl_909 P b p ∈ z.A ∧ z.val (aux_decl_909 P b p) = aeval (fun i => z.val (P.x i) / z.val (P.x b)) p := by
  have hξ : ∀ i, P.x i / P.x b ∈ z.A := fun i => by rw [div_eq_mul_inv]; exact mul_mem (hx i) (hxi b)
  obtain ⟨h1, h2⟩ := aux_sym_10227 z _ hξ p
  refine ⟨h1, ?_⟩
  have h3 : (fun i => z.val (P.x i / P.x b)) = fun i => z.val (P.x i) / z.val (P.x b) := by
    funext i
    rw [div_eq_mul_inv (P.x i), aux_lem_585 z (hx i) (hxi b), (aux_sym_63 z (hx b) (hxi b) (P.x_ne b)).1,
      div_eq_mul_inv (z.val (P.x i))]
  rw [aux_decl_909, h2, h3]

theorem aeval_sum_eq_lem_13 {m k N : ℕ} {f : Fin N → P.K} (C : aux_sym_280 P m k f) (hx : ∀ b, P.x b ∈ z.A)
    (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (b : Fin (P.M + 1)) :
    ∑ t with C.aux_sym_7565 t = b, aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.r t * C.s t) = (C.den : F) := by
  rw [← aux_eq_lem_4 z C.den, ← C.partition b,
    sum_lem_4 z _ (fun t => aux_decl_909 P b (C.r t * C.s t)) fun t => (aeval_eq_of_mvpoly_lem_118 P z hx hxi b _).1]
  exact Finset.sum_congr rfl fun t _ => ((aeval_eq_of_mvpoly_lem_118 P z hx hxi b _).2).symm

theorem aeval_sum_lem_15 {m k N : ℕ} {f : Fin N → P.K} (C : aux_sym_280 P m k f) (hx : ∀ b, P.x b ∈ z.A)
    (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (hf : ∀ i, f i ∈ z.A) (aux_sym_5952 : ∀ t a l, P.aux_sym_10671 (C.u t a l) ∈ z.A)
    (t : Fin C.aux_sym_5798) (i : Fin N) :
    aeval (fun j => z.val (P.x j) / z.val (P.x (C.aux_sym_7565 t))) (C.s t) *
        (z.val (f i) / z.val (P.x (C.aux_sym_7565 t)) ^ k) =
      ∑ a, aeval (fun j => z.val (P.x j) / z.val (P.x (C.aux_sym_7565 t))) (C.c t i a) *
        ∏ l, z.val (P.aux_sym_10671 (C.u t a l)) := by
  have he : f i / P.x (C.aux_sym_7565 t) ^ k = f i * (P.x (C.aux_sym_7565 t))⁻¹ ^ k := by rw [inv_pow, div_eq_mul_inv]
  have hm : f i / P.x (C.aux_sym_7565 t) ^ k ∈ z.A := by rw [he]; exact mul_mem (hf i) (pow_mem (hxi _) k)
  have hL : z.val (aux_decl_909 P (C.aux_sym_7565 t) (C.s t) * (f i / P.x (C.aux_sym_7565 t) ^ k)) =
      aeval (fun j => z.val (P.x j) / z.val (P.x (C.aux_sym_7565 t))) (C.s t) *
        (z.val (f i) / z.val (P.x (C.aux_sym_7565 t)) ^ k) := by
    rw [aux_lem_585 z (aeval_eq_of_mvpoly_lem_118 P z hx hxi _ _).1 hm, (aeval_eq_of_mvpoly_lem_118 P z hx hxi _ _).2, he,
      aux_lem_585 z (hf i) (pow_mem (hxi _) k), aux_lem_531 z (hxi _), (aux_sym_63 z (hx _) (hxi _) (P.x_ne _)).1,
      div_eq_mul_inv (z.val (f i)), inv_pow]
  have hR : z.val (∑ a, aux_decl_909 P (C.aux_sym_7565 t) (C.c t i a) * ∏ l, P.aux_sym_10671 (C.u t a l)) =
      ∑ a, aeval (fun j => z.val (P.x j) / z.val (P.x (C.aux_sym_7565 t))) (C.c t i a) *
        ∏ l, z.val (P.aux_sym_10671 (C.u t a l)) := by
    rw [sum_lem_4 z _ (fun a => aux_decl_909 P (C.aux_sym_7565 t) (C.c t i a) * ∏ l, P.aux_sym_10671 (C.u t a l))
      fun a => mul_mem (aeval_eq_of_mvpoly_lem_118 P z hx hxi _ _).1 (prod_mem fun l _ => aux_sym_5952 t a l)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [aux_lem_585 z (aeval_eq_of_mvpoly_lem_118 P z hx hxi _ _).1 (prod_mem fun l _ => aux_sym_5952 t a l), (aeval_eq_of_mvpoly_lem_118 P z hx hxi _ _).2,
      aux_lem_14696 z _ _ fun l => aux_sym_5952 t a l]
  rw [← hL, ← hR, C.expand t i]

theorem aux_lem_24957 {m k N : ℕ} {f : Fin N → P.K} (C : aux_sym_280 P m k f) (hx : ∀ b, P.x b ∈ z.A)
    (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (hu : ∀ t a l i, C.u t a l i ∈ z.A) (hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A)
    (t : Fin C.aux_sym_5798) (a : Fin C.aux_sym_10853) (l : Fin m) (i : Fin P.n) (j : Fin P.r) :
    z.val (C.u t a l i) ≠ 0 ∧ ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
      aeval (fun j => z.val (P.x j) / z.val (P.x (C.aux_sym_7565 t))) (C.s t) *
          aeval (fun j => z.val (P.x j) / z.val (P.x (C.aux_sym_7565 t))) (P.g j) ^ n * z.val (C.u t a l i) =
        aeval (fun j => z.val (P.x j) / z.val (P.x (C.aux_sym_7565 t))) p ∧
      aeval (fun j => z.val (P.x j) / z.val (P.x (C.aux_sym_7565 t))) (C.s t) *
          aeval (fun j => z.val (P.x j) / z.val (P.x (C.aux_sym_7565 t))) (P.g j) ^ n * (z.val (C.u t a l i))⁻¹ =
        aeval (fun j => z.val (P.x j) / z.val (P.x (C.aux_sym_7565 t))) p' := by
  obtain ⟨hu0, hj⟩ := C.unit t a l i
  obtain ⟨n, p, p', e1, e2⟩ := hj j
  have aux_sym_6589 := aux_sym_63 z (hu t a l i) (hui t a l i) hu0
  refine ⟨aux_sym_6589.2, n, p, p', ?_, ?_⟩
  · have h := congrArg z.val e1
    rw [aux_lem_585 z (aeval_eq_of_mvpoly_lem_118 P z hx hxi _ _).1 (hu t a l i), (aeval_eq_of_mvpoly_lem_118 P z hx hxi _ _).2,
      (aeval_eq_of_mvpoly_lem_118 P z hx hxi _ _).2, map_mul, map_pow] at h
    exact h
  · have h := congrArg z.val e2
    rw [aux_lem_585 z (aeval_eq_of_mvpoly_lem_118 P z hx hxi _ _).1 (hui t a l i), (aeval_eq_of_mvpoly_lem_118 P z hx hxi _ _).2,
      (aeval_eq_of_mvpoly_lem_118 P z hx hxi _ _).2, map_mul, map_pow, aux_sym_6589.1] at h
    exact h

end Cover

end aux_sym_5167.V.AuxNs6103.AuxNs377
