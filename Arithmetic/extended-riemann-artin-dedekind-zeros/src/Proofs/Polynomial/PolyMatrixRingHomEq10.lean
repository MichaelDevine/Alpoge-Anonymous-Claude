module
public import Proofs.Polynomial.PolyMatrixSubmodule12
public import Proofs.Measure.MeasurePolyMatrixDefs8
public import Proofs.Measure.MeasurePolyFilterLe5

@[expose] public section

open Polynomial Matrix
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5370
variable {K : Type} [Field K] {k : ℕ} {b : Fin k → K} {l : Fin k → OnePoint K} {n : Fin k → ℕ}

section Entries
variable {A : Type} [CommRing A] (g g' : SpecialLinearGroup (Fin 2) A) (t : Aˣ)
theorem aux_sym_7718 (i j : Fin 2) : (g * g') i j = g i 0 * g' 0 j + g i 1 * g' 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem aux_eq_lem_14531 : g⁻¹ 0 0 = g 1 1 ∧ g⁻¹ 0 1 = -g 0 1 ∧ g⁻¹ 1 0 = -g 1 0 ∧ g⁻¹ 1 1 = g 0 0 := by
  simp [adjugate_fin_two]
theorem aux_eq_lem_6675 (j : Fin 2) :
    ((auxDef_11672 t)⁻¹ * g) 0 j = t * g 0 j ∧ ((auxDef_11672 t)⁻¹ * g) 1 j = (t⁻¹ : Aˣ) * g 1 j := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := aux_eq_lem_14531 (auxDef_11672 t)
  rw [aux_sym_7718, aux_sym_7718, h₀, h₁, h₂, h₃]
  simp [auxDef_11672]
theorem aux_eq_lem_5122 (i : Fin 2) :
    (g * (auxDef_11672 t)⁻¹) i 0 = t * g i 0 ∧ (g * (auxDef_11672 t)⁻¹) i 1 = (t⁻¹ : Aˣ) * g i 1 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := aux_eq_lem_14531 (auxDef_11672 t)
  rw [aux_sym_7718, aux_sym_7718, h₀, h₁, h₂, h₃]
  simp [auxDef_11672, mul_comm]
end Entries

theorem finset_eq_lem_11 : polyProdDef_10 n Finset.univ (fun v => (b v : OnePoint K)) = polyProdDef_2 b n * polyProdDef_2 b n := by
  rw [polyProdDef_10, polyProdDef_2, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => by rw [← pow_add, ← two_mul]; rfl

theorem of_poly_finset_lem_10 {D : ℕ} {x y : K[X]} (h : auxDef_8598 n Finset.univ (fun v => (b v : OnePoint K)) l D x y) (v : Fin k) :
    (X - C (b v)) ^ (2 * n v) ∣ C ((auxDef_7944 (l v))⁻¹ 1 0) * x + C ((auxDef_7944 (l v))⁻¹ 1 1) * y := by
  obtain ⟨-, -, h⟩ := h
  have key : (X - C (b v)) ^ (2 * n v) ∣ aux_sym_5435 (l v) x y := by
    rcases h v (Finset.mem_univ v) with h | h
    · rw [h]; exact dvd_zero _
    · exact (pow_dvd_pow _ h).trans (pow_rootMultiplicity_dvd _ _)
  obtain ⟨-, -, h₁₀, h₁₁⟩ := aux_eq_lem_14531 (auxDef_7944 (l v))
  rw [h₁₀, h₁₁]
  generalize l v = s at key
  induction s using OnePoint.rec with
  | infty =>
    convert key.neg_right using 1
    rw [show auxDef_7944 (OnePoint.infty : OnePoint K) 1 0 = 1 from rfl,
      show auxDef_7944 (OnePoint.infty : OnePoint K) 0 0 = 0 from rfl]
    simp [aux_sym_5435]
  | coe w =>
    convert key using 1
    rw [show auxDef_7944 (w : OnePoint K) 1 0 = w from rfl, show auxDef_7944 (w : OnePoint K) 0 0 = 1 from rfl]
    simp [aux_sym_5435]
    ring

private theorem aux_lem_21016 {c : K} {r : RatFunc K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0)
    (h : r * aux_sym_5331 q = aux_sym_5331 p) : r ∈ AuxStruct4 (c : OnePoint K) := by
  rw [eq_div_of_mul_eq (aux_lem_23658 fun e => hq (by simp [e])) h]
  exact aux_lem_535 p hq

theorem of_poly_finset_lem_8 (hb : Function.Injective b) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) {D : Fin 2 → ℕ}
    {x y : Fin 2 → K[X]} (h : ∀ j, auxDef_8598 n Finset.univ (fun v => (b v : OnePoint K)) l (D j) (x j) (y j))
    (h₀ : ∀ j, g 0 j = aux_sym_5331 (x j) / aux_sym_5331 (polyProdDef_2 b n)) (h₁ : ∀ j, g 1 j = aux_sym_5331 (y j) / aux_sym_5331 (polyProdDef_2 b n)) (v : Fin k) :
    auxDef_5161 (b v : OnePoint K) ((aux_sym_2745 (auxDef_7944 (l v)) * auxDef_11672 (aux_decl_634 (b v) (n v)))⁻¹ * g) := by
  obtain ⟨q, hq, hP⟩ := poly_eval_ne_zero_lem_4 n hb v
  have aux_sym_2439 : aux_sym_5331 q ≠ 0 := aux_lem_23658 fun e => hq (by simp [e])
  have hP' : aux_sym_5331 (polyProdDef_2 b n) = aux_sym_3790 (b v) ^ n v * aux_sym_5331 q := by rw [hP, map_mul, map_pow, aux_eq_lem_2693]
  have row : ∀ i j, ((aux_sym_2745 (auxDef_7944 (l v)))⁻¹ * g) i j =
      aux_sym_5331 (C ((auxDef_7944 (l v))⁻¹ i 0) * x j + C ((auxDef_7944 (l v))⁻¹ i 1) * y j) /
        aux_sym_5331 (polyProdDef_2 b n) := fun i j => by
    rw [aux_sym_7718, h₀, h₁]
    fin_cases i <;> simp [adjugate_fin_two, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C] <;> ring
  rw [auxDef_5161, _root_.mul_inv_rev, Fin.forall_fin_two]
  refine ⟨fun j => ?_, fun j => ?_⟩
  · refine aux_lem_21016 (C ((auxDef_7944 (l v))⁻¹ 0 0) * x j + C ((auxDef_7944 (l v))⁻¹ 0 1) * y j) hq ?_
    rw [mul_assoc, (aux_eq_lem_6675 _ _ j).1, row, hP']
    simp only [aux_decl_634, Units.val_mk0]
    field_simp [aux_ne_zero_lem_234]
  · obtain ⟨r, hr⟩ := of_poly_finset_lem_10 (h j) v
    refine aux_lem_21016 r hq ?_
    rw [mul_assoc, (aux_eq_lem_6675 _ _ j).2, row, hP', hr, map_mul, map_pow, aux_eq_lem_2693]
    simp only [aux_decl_634, Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp [aux_ne_zero_lem_234]
    ring

theorem aux_lem_24495 (hb : Function.Injective b) {G : ℕ} {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : auxDef_8598 n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : auxDef_8598 n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = polyProdDef_10 n Finset.univ fun v => (b v : OnePoint K)) :
    ∃ g, aux_sym_9908 b (fun v => auxDef_7944 (l v)) n G g ∧ g 0 0 = aux_sym_5331 x / aux_sym_5331 (polyProdDef_2 b n) ∧ g 1 0 = aux_sym_5331 y / aux_sym_5331 (polyProdDef_2 b n) := by
  have hP := aux_lem_23658 (aux_ne_zero_lem_532 b n)
  have aux_sym_6395 : aux_sym_5331 x * aux_sym_5331 y' - aux_sym_5331 x' * aux_sym_5331 y = aux_sym_5331 (polyProdDef_2 b n) * aux_sym_5331 (polyProdDef_2 b n) := by
    rw [← map_mul aux_sym_5331 (polyProdDef_2 b n), ← finset_eq_lem_11, ← hd]
    simp only [map_sub, map_mul]
    ring
  let g : SpecialLinearGroup (Fin 2) (RatFunc K) :=
    ⟨!![aux_sym_5331 x / aux_sym_5331 (polyProdDef_2 b n), aux_sym_5331 x' / aux_sym_5331 (polyProdDef_2 b n);
      aux_sym_5331 y / aux_sym_5331 (polyProdDef_2 b n), aux_sym_5331 y' / aux_sym_5331 (polyProdDef_2 b n)], by
        rw [det_fin_two_of, div_mul_div_comm, div_mul_div_comm, ← sub_div, aux_sym_6395,
          div_self (mul_ne_zero hP hP)]⟩
  have h₀ : ∀ j, g 0 j = aux_sym_5331 (![x, x'] j) / aux_sym_5331 (polyProdDef_2 b n) := fun j => by fin_cases j <;> rfl
  have h₁ : ∀ j, g 1 j = aux_sym_5331 (![y, y'] j) / aux_sym_5331 (polyProdDef_2 b n) := fun j => by fin_cases j <;> rfl
  have hs : ∀ j, auxDef_8598 n Finset.univ (fun v => (b v : OnePoint K)) l
      (![∑ v, n v - G, ∑ v, n v + G] j)
      (![x, x'] j) (![y, y'] j) := fun j => by fin_cases j <;> assumption
  have hN := poly_sum_eq_lem_3 b n
  obtain ⟨hx, hy, -⟩ := h
  obtain ⟨hx', hy', -⟩ := h'
  refine ⟨g, ⟨fun v => ⟨_, of_poly_finset_lem_8 hb g hs h₀ h₁ v, (mul_inv_cancel_left _ _).symm⟩,
    fun s hs i j => ?_,
    ⟨g * (auxDef_11672 (aux_sym_7238 K G))⁻¹, ?_, (inv_mul_cancel_right _ _).symm⟩⟩, rfl, rfl⟩
  · fin_cases i <;> fin_cases j <;> exact aux_lem_535 _ (eval_ne_zero_lem_11 n hs)
  · simp only [auxDef_5161, Fin.forall_fin_two, aux_eq_lem_5122, h₀, h₁, aux_sym_7238, Units.val_inv_eq_inv_val,
      Units.val_mk0, ← zpow_natCast, ← _root_.zpow_neg]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> exact mem_of_poly_lem_14 _ (aux_ne_zero_lem_532 b n) (by simp; omega)

theorem aux_lem_52 {x y : K[X]} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ f f' : K[X], IsCoprime f f' ∧ f * y = f' * x := by
  classical
  refine ⟨x / gcd x y, y / gcd x y, isCoprime_div_gcd_div_gcd_of_gcd_ne_zero ?_, ?_⟩
  · rw [Ne, gcd_eq_zero_iff]; tauto
  rw [mul_comm (x / _), mul_comm (y / _), ← EuclideanDomain.mul_div_assoc _ (gcd_dvd_left x y),
    ← EuclideanDomain.mul_div_assoc _ (gcd_dvd_right x y), mul_comm]

theorem aux_lem_6728 {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {f f' : K[X]} (hf : IsCoprime f f')
    (h : aux_sym_5331 f * g 1 0 = aux_sym_5331 f' * g 0 0) (s : K) :
    ∃ (t : (RatFunc K)ˣ) (β : RatFunc K) (g₀ : SpecialLinearGroup (Fin 2) K), g₀ 0 0 = f.eval s ∧ g₀ 1 0 = f'.eval s ∧
      ∀ i j, auxDef_6210 (s : OnePoint K) ((g * (auxDef_11672 t * auxDef_6312 β)) i j) ∧
        g₀ i j = RatFunc.eval (RingHom.id K) s ((g * (auxDef_11672 t * auxDef_6312 β)) i j) := by
  obtain ⟨a, c, hac⟩ := hf
  have h_step_51276 : aux_sym_5331 a * aux_sym_5331 f + aux_sym_5331 c * aux_sym_5331 f' = 1 := by simpa using congrArg aux_sym_5331 hac
  have aux_sym_6395 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← det_fin_two]; exact g.det_coe
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = aux_sym_5331 a * g 0 0 + aux_sym_5331 c * g 1 0 := ⟨_, rfl⟩
  have e₀ : g 0 0 = aux_sym_5331 f * ℓ := by linear_combination (-g 0 0) * h_step_51276 - aux_sym_5331 c * h - aux_sym_5331 f * hℓ
  have e₁ : g 1 0 = aux_sym_5331 f' * ℓ := by linear_combination (-g 1 0) * h_step_51276 + aux_sym_5331 a * h - aux_sym_5331 f' * hℓ
  have h_step_6812 : ℓ ≠ 0 := fun h0 => by simp [e₀, e₁, h0] at aux_sym_6395
  have hinv : ℓ⁻¹ * ℓ = 1 := inv_mul_cancel₀ h_step_6812
  obtain ⟨β, hβ⟩ : ∃ β, β = -ℓ * (aux_sym_5331 a * g 0 1 + aux_sym_5331 c * g 1 1) := ⟨_, rfl⟩
  have hM : ∀ i j, (g * (auxDef_11672 (Units.mk0 ℓ h_step_6812) * auxDef_6312 β)) i j = aux_sym_5331 (!![f, -c; f', a] i j) := by
    simp only [Fin.forall_fin_two, aux_sym_7718]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [auxDef_11672, auxDef_6312]
    · linear_combination ℓ⁻¹ * e₀ + aux_sym_5331 f * hinv
    · linear_combination (-(g 0 0) * (aux_sym_5331 a * g 0 1 + aux_sym_5331 c * g 1 1)) * hinv - aux_sym_5331 c * aux_sym_6395
        + g 0 1 * hℓ + g 0 0 * ℓ⁻¹ * hβ
    · linear_combination ℓ⁻¹ * e₁ + aux_sym_5331 f' * hinv
    · linear_combination (-(g 1 0) * (aux_sym_5331 a * g 0 1 + aux_sym_5331 c * g 1 1)) * hinv + aux_sym_5331 a * aux_sym_6395
        + g 1 1 * hℓ + g 1 0 * ℓ⁻¹ * hβ
  have hs := congrArg (eval s) hac
  simp only [eval_add, eval_mul, eval_one] at hs
  refine ⟨Units.mk0 ℓ h_step_6812, β, ⟨!![f.eval s, -c.eval s; f'.eval s, a.eval s], by
    rw [det_fin_two_of]; linear_combination hs⟩, rfl, rfl, fun i j => ?_⟩
  rw [hM]
  refine ⟨aux_lem_8092.1 (mem_of_poly_lem_28 s _), ?_⟩
  rw [RatFunc.eval_algebraMap]
  fin_cases i <;> fin_cases j <;> simp

end aux_sym_4249.aux_sym_1256.AuxNs5370
