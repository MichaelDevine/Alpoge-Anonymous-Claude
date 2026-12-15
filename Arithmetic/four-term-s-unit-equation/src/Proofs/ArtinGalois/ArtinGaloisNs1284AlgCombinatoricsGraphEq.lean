import Proofs.ArtinGalois.ArtinGaloisNs1284AbsSumNe

noncomputable section

namespace Arithmetic2.ArtinGaloisNs1284

open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 IntermediateField

namespace CombinatoricsGraphNs136

theorem combinatorics_graph_eq_zero_lem_506 : IsPolynomialRingsIffPred48 (0 : Γ) = 0 := by simp [IsPolynomialRingsIffPred48]

theorem combinatorics_graph_eq_lem_802 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    IsPolynomialRingsIffPred48 (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  simp [IsPolynomialRingsIffPred48]

theorem norm_eventually_lem_12 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, combinatorics_graph_eq_lem_802]; simp

theorem artin_galois_ne_zero_lem_252 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) : IsPolynomialRingsIffPred48 (x * y) = IsPolynomialRingsIffPred48 x + IsPolynomialRingsIffPred48 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, combinatorics_graph_eq_lem_802, combinatorics_graph_eq_lem_802, combinatorics_graph_eq_lem_802, toAdd_mul]
  simp only [ofLex_add, Prod.snd_add]
  ring

theorem polynomial_rings_eq_lem_1778 (x : Γ) : IsPolynomialRingsIffPred48 x⁻¹ = -IsPolynomialRingsIffPred48 x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [combinatorics_graph_eq_zero_lem_506]
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv, combinatorics_graph_eq_lem_802, combinatorics_graph_eq_lem_802, toAdd_inv]
  simp only [ofLex_neg, Prod.snd_neg]

theorem matrix_linear_lt_lem_252 {x y : Γ} (hx : 0 ≤ IsPolynomialRingsIffPred48 x) (hy : 0 ≤ IsPolynomialRingsIffPred48 y) : 0 ≤ IsPolynomialRingsIffPred48 (x * y) := by
  rcases eq_or_ne x 0 with rfl | h1
  · simp [combinatorics_graph_eq_zero_lem_506]
  rcases eq_or_ne y 0 with rfl | h2
  · simp [combinatorics_graph_eq_zero_lem_506]
  rw [artin_galois_ne_zero_lem_252 _ _ h1 h2]; omega

theorem abs_lt_lem_516 {x y : Γ} (hx : IsPolynomialRingsIffPred48 x = 0) (hy : IsPolynomialRingsIffPred48 y = 0) : IsPolynomialRingsIffPred48 (x * y) = 0 := by
  rcases eq_or_ne x 0 with rfl | h1
  · simp [combinatorics_graph_eq_zero_lem_506]
  rcases eq_or_ne y 0 with rfl | h2
  · simp [combinatorics_graph_eq_zero_lem_506]
  rw [artin_galois_ne_zero_lem_252 _ _ h1 h2]; omega

theorem artin_galois_eq_zero_lem_956 {x y : Γ} (hx : 0 ≤ IsPolynomialRingsIffPred48 x) (hy : IsPolynomialRingsIffPred48 y = 0) : 0 ≤ IsPolynomialRingsIffPred48 (x / y) := by
  rw [div_eq_mul_inv]; exact matrix_linear_lt_lem_252 hx (by rw [polynomial_rings_eq_lem_1778, hy]; simp)

theorem artin_galois_eq_lem_10416 {x y : Γ} (hx : IsPolynomialRingsIffPred48 x = 0) (hy : IsPolynomialRingsIffPred48 y = 0) : IsPolynomialRingsIffPred48 (x / y) = 0 := by
  rw [div_eq_mul_inv]; exact abs_lt_lem_516 hx (by rw [polynomial_rings_eq_lem_1778, hy]; simp)

theorem abs_eq_zero_lem_264 {x : Γ} (hx : 0 ≤ IsPolynomialRingsIffPred48 x) (n : ℕ) : 0 ≤ IsPolynomialRingsIffPred48 (x ^ n) := by
  induction n with
  | zero => simp [norm_eventually_lem_12]
  | succ n ih => rw [pow_succ]; exact matrix_linear_lt_lem_252 ih hx

theorem abs_eq_lem_742 {x : Γ} (hx : IsPolynomialRingsIffPred48 x = 0) (n : ℕ) : IsPolynomialRingsIffPred48 (x ^ n) = 0 := by
  induction n with
  | zero => simp [norm_eventually_lem_12]
  | succ n ih => rw [pow_succ]; exact abs_lt_lem_516 ih hx

theorem abs_eq_zero_lem_12 {x y : Γ} (hx : 0 ≤ IsPolynomialRingsIffPred48 x) (hy : 0 ≤ IsPolynomialRingsIffPred48 y) : 0 ≤ IsPolynomialRingsIffPred48 (max x y) := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem abs_eq_lem_1022 {x y : Γ} (hx : IsPolynomialRingsIffPred48 x = 0) (hy : IsPolynomialRingsIffPred48 y = 0) : IsPolynomialRingsIffPred48 (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem artin_galois_le_lem_382 {ι : Type*} (s : Finset ι) (f : ι → Γ) (h : ∀ i, 0 ≤ IsPolynomialRingsIffPred48 (f i)) :
    0 ≤ IsPolynomialRingsIffPred48 (s.sup f) :=
  Finset.sup_induction (p := fun γ => 0 ≤ IsPolynomialRingsIffPred48 γ) (by show 0 ≤ IsPolynomialRingsIffPred48 0; rw [combinatorics_graph_eq_zero_lem_506])
    (fun _ h1 _ h2 => abs_eq_zero_lem_12 h1 h2) (fun i _ => h i)

theorem artin_galois_eq_zero_lem_328 {ι : Type*} (s : Finset ι) (f : ι → Γ) (h : ∀ i, IsPolynomialRingsIffPred48 (f i) = 0) :
    IsPolynomialRingsIffPred48 (s.sup f) = 0 :=
  Finset.sup_induction (p := fun γ => IsPolynomialRingsIffPred48 γ = 0) (by show IsPolynomialRingsIffPred48 0 = 0; rw [combinatorics_graph_eq_zero_lem_506])
    (fun _ h1 _ h2 => abs_eq_lem_1022 h1 h2) (fun i _ => h i)

theorem artin_galois_le_lem_2896 {x : Γ} (h : IsPolynomialRingsIffPred48 x = 0) : 0 ≤ IsPolynomialRingsIffPred48 x := h.ge


section alg
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def U (R : Subalgebra K F) (g : F) : Prop := g ∈ R ∧ g⁻¹ ∈ R

variable {R : Subalgebra K F}

theorem combinatorics_graph_eq_lem_2164 {x y : F} (hx : U R x) (hy : U R y) : U R (x * y) :=
  ⟨mul_mem hx.1 hy.1, by rw [mul_inv]; exact mul_mem hx.2 hy.2⟩

theorem combinatorics_graph_eq_lem_2150 {x : F} (hx : U R x) : U R x⁻¹ := ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

theorem combinatorics_graph_eq_lem_1552 {x y : F} (hx : U R x) (hy : U R y) : U R (x / y) := by
  rw [div_eq_mul_inv]; exact combinatorics_graph_eq_lem_2164 hx (combinatorics_graph_eq_lem_2150 hy)

theorem combinatorics_graph_eq_lem_2362 {x : F} (hx : U R x) (n : ℕ) : U R (x ^ n) :=
  ⟨pow_mem hx.1 n, by rw [← inv_pow]; exact pow_mem hx.2 n⟩

theorem combinatorics_graph_eq_lem_4066 {x : F} (hx : U R x) : U R (-x) :=
  ⟨neg_mem hx.1, by rw [inv_neg]; exact neg_mem hx.2⟩

theorem artin_galois_eq_lem_3480 (c : K) : U R (algebraMap K F c) :=
  ⟨R.algebraMap_mem c, by rw [← map_inv₀]; exact R.algebraMap_mem _⟩

theorem combinatorics_graph_eq_lem_4904 : U R (2 : F) := by
  have := artin_galois_eq_lem_3480 (R := R) (2 : K); rwa [map_ofNat] at this

theorem artin_galois_mem_lem_872 : (4 : F) ∈ R := by
  have := R.algebraMap_mem (4 : K); rwa [map_ofNat] at this

theorem artin_galois_mem_lem_466 {x y : F} (hx : x ∈ R) (hy : U R y) : x / y ∈ R := by
  rw [div_eq_mul_inv]; exact mul_mem hx hy.2

theorem matrix_det_mem_lem_26 {x : F} (hx : U R x) : x ∈ R := hx.1

theorem det_card_mem_of_submodule_matrix_lem (M : Matrix (Fin 3) (Fin 3) F) (h : ∀ i j, M i j ∈ R) : M.det ∈ R := by
  rw [Matrix.det_fin_three]
  apply_rules (maxDepth := 400) [sub_mem, add_mem, mul_mem]

variable (D : Derivation K F F) (δ : F → F) (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R)
include hD

theorem polynomial_rings_exists_lem_466 {b : Fin 4 → F} (hb : ∀ i, b i ∈ R) (i j : Fin 4) : mvpoly_poly_coeff_ne_zero_lem D b i j ∈ R :=
  sub_mem (mul_mem (hb i) (hD _ (hb j))) (mul_mem (hb j) (hD _ (hb i)))

include hδ

theorem core_arithmetic_mem_lem_292 {b : Fin 4 → F} (hb : ∀ i, b i ∈ R) (k : Fin 4) : polynomial_rings_eq_lem D δ b k ∈ R := by
  unfold polynomial_rings_eq_lem mvpolyPolyMvpolyDef
  refine mul_mem artin_galois_mem_lem_872 (det_card_mem_of_submodule_matrix_lem _ fun i j => ?_)
  simp only [Matrix.of_apply]
  fin_cases j
  · simpa using hb _
  · simpa using hD _ (hb _)
  · simpa using hδ _ (hb _)

theorem artin_galois_mem_lem_1324 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (hbe : U R (artinGaloisDef_44 b)) : coreArithmeticDef_576 D δ b ∈ R := by
  unfold coreArithmeticDef_576 lam symbol
  have hm : ∀ i, b i ∈ R := fun i => (hb i).1
  apply_rules (maxDepth := 400)
    [mul_mem, sub_mem, artin_galois_mem_lem_466, polynomial_rings_exists_lem_466, hD, hδ, matrix_det_mem_lem_26, combinatorics_graph_eq_lem_2164, combinatorics_graph_eq_lem_1552, combinatorics_graph_eq_lem_2362, combinatorics_graph_eq_lem_4904]

theorem artin_galois_mem_lem_1354 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : coreArithmeticDef_394 D δ b ∈ R := by
  unfold coreArithmeticDef_394
  have hm : ∀ i, b i ∈ R := fun i => (hb i).1
  have hmi : ∀ k, polynomial_rings_eq_lem D δ b k ∈ R := core_arithmetic_mem_lem_292 D δ hD hδ hm
  have matrix_linear_eq_lem_8968 : ∀ i j, mvpoly_poly_coeff_ne_zero_lem D b i j ∈ R := polynomial_rings_exists_lem_466 D hD hm
  apply_rules (maxDepth := 400) [hmi, matrix_linear_eq_lem_8968, mul_mem, add_mem, pow_mem, artin_galois_mem_lem_466, combinatorics_graph_eq_lem_2362]

theorem artin_galois_mem_lem_1306 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : coreArithmeticDef_1270 D δ b ∈ R := by
  unfold coreArithmeticDef_1270 artinGaloisDef_44
  have hm : ∀ i, b i ∈ R := fun i => (hb i).1
  have hmi : ∀ k, polynomial_rings_eq_lem D δ b k ∈ R := core_arithmetic_mem_lem_292 D δ hD hδ hm
  have matrix_linear_eq_lem_8968 : ∀ i j, mvpoly_poly_coeff_ne_zero_lem D b i j ∈ R := polynomial_rings_exists_lem_466 D hD hm
  apply_rules (maxDepth := 400) [hmi, matrix_linear_eq_lem_8968, mul_mem, add_mem, sub_mem, pow_mem, artin_galois_mem_lem_466, combinatorics_graph_eq_lem_2362]

end alg


section val
variable {K F : Type} [Field K] [Field F] [Algebra K F] {R : Subalgebra K F}
  (D : Derivation K F F) (δ : F → F) (w : Valuation F Γ)
  (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ IsPolynomialRingsIffPred48 (w g))

theorem artin_galois_eq_lem_3248 : U R (4 : F) := by
  have := artin_galois_eq_lem_3480 (R := R) (4 : K); rwa [map_ofNat] at this

include hw

theorem artin_galois_eq_zero_lem_156 {g : F} (hg : U R g) : IsPolynomialRingsIffPred48 (w g) = 0 := by
  have h1 := hw g hg.1
  have h2 := hw _ hg.2
  rw [map_inv₀, polynomial_rings_eq_lem_1778] at h2
  omega

theorem artin_galois_eq_zero_lem_470 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : IsPolynomialRingsIffPred48 (norm_le_lem w b) = 0 :=
  artin_galois_eq_zero_lem_328 _ _ fun i => artin_galois_eq_zero_lem_156 w hw (hb i)

theorem artin_galois_eq_zero_lem_308 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred w b) = 0 :=
  artin_galois_eq_lem_10416 (abs_eq_lem_1022 (artin_galois_eq_zero_lem_156 w hw (hb 0)) (artin_galois_eq_zero_lem_156 w hw (hb 1))) (artin_galois_eq_zero_lem_470 w hw hb)

theorem artin_galois_eq_zero_lem_1002 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (hbe : U R (artinGaloisDef_44 b)) : IsPolynomialRingsIffPred48 (absDef w b) = 0 :=
  artin_galois_eq_lem_10416 (artin_galois_eq_zero_lem_156 w hw hbe) (abs_eq_lem_742 (artin_galois_eq_zero_lem_470 w hw hb) 8)

include hD

theorem artin_galois_le_lem_2446 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ IsPolynomialRingsIffPred48 (tensor_liouville_eq_lem D w b) :=
  artin_galois_eq_zero_lem_956 (artin_galois_le_lem_382 _ _ fun _ => hw _ (polynomial_rings_exists_lem_466 D hD (fun i => (hb i).1) _ _)) (abs_eq_lem_742 (artin_galois_eq_zero_lem_470 w hw hb) 2)

theorem artin_galois_le_lem_2388 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ IsPolynomialRingsIffPred48 (polynomial_rings_eq_lem_2 D w b) :=
  artin_galois_eq_zero_lem_956 (abs_eq_zero_lem_12 (hw _ (polynomial_rings_exists_lem_466 D hD (fun i => (hb i).1) _ _))
    (hw _ (polynomial_rings_exists_lem_466 D hD (fun i => (hb i).1) _ _))) (abs_eq_lem_742 (artin_galois_eq_zero_lem_470 w hw hb) 2)

theorem artin_galois_le_lem_2266 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ IsPolynomialRingsIffPred48 (suppCoeffSumDef_2 D w b) :=
  artin_galois_eq_zero_lem_956 (hw _ (polynomial_rings_exists_lem_466 D hD (fun i => (hb i).1) _ _)) (abs_eq_lem_742 (artin_galois_eq_zero_lem_470 w hw hb) 2)

include hδ

theorem artin_galois_le_lem_3528 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (k : Fin 4) : 0 ≤ IsPolynomialRingsIffPred48 (mvpolyPolySumDef_62 D w δ b k) :=
  artin_galois_eq_zero_lem_956 (hw _ (core_arithmetic_mem_lem_292 D δ hD hδ (fun i => (hb i).1) k)) (abs_eq_lem_742 (artin_galois_eq_zero_lem_470 w hw hb) 3)

theorem artin_galois_le_lem_2048 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ IsPolynomialRingsIffPred48 (matrix_linear_ne_zero_lem_760 D w δ b) :=
  artin_galois_le_lem_382 _ _ fun k => artin_galois_le_lem_3528 D δ w hD hδ hw hb k

theorem artin_galois_le_lem_2318 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (hbe : U R (artinGaloisDef_44 b)) :
    0 ≤ IsPolynomialRingsIffPred48 (IsCoreArithmeticLtPred20 D w δ b) := by
  unfold IsCoreArithmeticLtPred20 coreArithmeticDef
  have hn := artin_galois_le_lem_2388 D w hD hw hb
  have he := artin_galois_le_lem_2446 D w hD hw hb
  have hm := artin_galois_eq_zero_lem_308 w hw hb
  have hnb := artin_galois_eq_zero_lem_1002 w hw hb hbe
  refine abs_eq_zero_lem_12 (abs_eq_zero_lem_12 (abs_eq_zero_lem_264 (matrix_linear_lt_lem_252 hn he) 2) (artin_galois_eq_zero_lem_956 (matrix_linear_lt_lem_252 (abs_eq_zero_lem_264 he 4) (abs_eq_zero_lem_264 (artin_galois_le_lem_2896 hnb) 2))
    (abs_lt_lem_516 (abs_eq_lem_742 hm 4) (abs_eq_lem_1022 hnb (abs_lt_lem_516 (artin_galois_eq_zero_lem_156 w hw artin_galois_eq_lem_3248) (abs_eq_lem_742 hm 8)))))) ?_
  split_ifs
  · exact abs_eq_zero_lem_264 (hw _ (artin_galois_mem_lem_1324 D δ hD hδ hb hbe)) 2
  · rw [combinatorics_graph_eq_zero_lem_506]

theorem artin_galois_le_lem_668 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ IsPolynomialRingsIffPred48 (derivDef_100 D w δ b) := by
  unfold derivDef_100
  refine matrix_linear_lt_lem_252 (artin_galois_le_lem_2896 (artin_galois_eq_zero_lem_470 w hw hb)) ?_
  have hb' : ∀ i, U R (![b 0, b 2, b 1, b 3] i) := by
    intro i; fin_cases i <;> simp <;> exact hb _
  split_ifs
  · exact hw _ (artin_galois_mem_lem_1354 D δ hD hδ hb)
  · exact hw _ (artin_galois_mem_lem_1306 D δ hD hδ hb)
  · exact hw _ (artin_galois_mem_lem_1306 D δ hD hδ hb')

omit hD hδ hw in
theorem artin_galois_le_lem_2096 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (k i : Fin 4) : U R (coreArithmeticDef_182 k b i) := by
  fin_cases k <;> fin_cases i <;> simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170] <;> exact hb _

theorem artin_galois_le_lem_1758 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ IsPolynomialRingsIffPred48 (coreArithmeticDef_458 D w δ b) :=
  artin_galois_le_lem_382 _ _ fun k => artin_galois_le_lem_668 D δ w hD hδ hw (artin_galois_le_lem_2096 hb k)

theorem artin_galois_le_lem_3186 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ IsPolynomialRingsIffPred48 (IsCoreArithmeticLePred184 D w δ b) := by
  unfold IsCoreArithmeticLePred184
  split_ifs
  · exact matrix_linear_lt_lem_252 (artin_galois_le_lem_2388 D w hD hw hb) (artin_galois_le_lem_2446 D w hD hw hb)
  · exact artin_galois_le_lem_1758 D δ w hD hδ hw hb

end val

section artin_galois_iff_of_mvpoly_poly_lem_72
variable {K F : Type} [Field K] [Field F] [Algebra K F] {R : Subalgebra K F}

theorem artin_galois_prop_lem_672 {a : Fin 4 → F} {ζ : F} (ha : ∀ i, U R (a i)) (hζ : U R ζ) (q : Fin 3 × Bool)
    (i : Fin 4) : U R (complex_analytic_eq_lem_4 a ζ q i) := by
  rcases q with ⟨j, s⟩
  fin_cases j <;> cases s <;> fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170] <;>
    first | exact ha _ | exact combinatorics_graph_eq_lem_2164 hζ (ha _)

theorem artin_galois_prop_lem_1522 (D : Derivation K F F) {a : Fin 4 → F} {ζ : F} (hA : ∀ g ∈ ArtinGaloisStruct12 D a, U R g)
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) : U R (artinGaloisDef_44 (complex_analytic_eq_lem_4 a ζ q)) := by
  rcases q with ⟨j, s⟩
  fin_cases j <;> cases s <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, artinGaloisDef_44, mul_pow, hζ] <;>
    first | exact hA _ ⟨_, _, Or.inr (Or.inr (Or.inl rfl))⟩ | exact hA _ ⟨_, _, Or.inr (Or.inl rfl)⟩

end artin_galois_iff_of_mvpoly_poly_lem_72

end CombinatoricsGraphNs136

theorem CombinatoricsGraphNs136 : IsWittSubspaceLePred176 := by
  intro K F _ _ _ _ _ D S a z X hz _ d B hB h_supp_mem_hyp_54
  obtain ⟨R, h_le_hyp_8554, hR⟩ := h_supp_mem_hyp_54
  have hD : ∀ g ∈ R, D g ∈ R := fun g hg => (hR g hg).1
  have hδ : ∀ g ∈ R, S.δ d g ∈ R := fun g hg => (hR g hg).2.1
  have hw : ∀ g ∈ R, 0 ≤ IsPolynomialRingsIffPred48 (S.w d g) := fun g hg => (hR g hg).2.2
  have hA : ∀ g ∈ ArtinGaloisStruct12 D a, CombinatoricsGraphNs136.U R g := fun g hg => h_le_hyp_8554 g (hB hg)
  have ha : ∀ i, CombinatoricsGraphNs136.U R (a i) := fun i => hA _ ⟨i, i, Or.inl rfl⟩
  have hζ : CombinatoricsGraphNs136.U R (algebraMap K F z) := CombinatoricsGraphNs136.artin_galois_eq_lem_3480 z
  have h_step_hyp_20354 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hc := CombinatoricsGraphNs136.artin_galois_prop_lem_672 ha hζ
  have hcb := CombinatoricsGraphNs136.artin_galois_prop_lem_1522 D hA h_step_hyp_20354
  refine ⟨?_, ?_, fun g hg => CombinatoricsGraphNs136.artin_galois_eq_zero_lem_156 (S.w d) hw (hA g hg)⟩
  · unfold IsCoreArithmeticExistsPred278
    split_ifs with h1 h2
    · exact CombinatoricsGraphNs136.artin_galois_le_lem_2318 D _ _ hD hδ hw (hc _) (hcb _)
    · exact CombinatoricsGraphNs136.abs_eq_zero_lem_264 (CombinatoricsGraphNs136.abs_eq_zero_lem_12
        (CombinatoricsGraphNs136.matrix_linear_lt_lem_252 (CombinatoricsGraphNs136.artin_galois_le_lem_2266 D _ hD hw (hc _))
          (CombinatoricsGraphNs136.artin_galois_le_lem_2446 D _ hD hw ha))
        (CombinatoricsGraphNs136.abs_eq_zero_lem_264 (CombinatoricsGraphNs136.artin_galois_le_lem_3528 D _ _ hD hδ hw (hc _) 2) 2)) 2
    · exact CombinatoricsGraphNs136.abs_eq_zero_lem_264 (CombinatoricsGraphNs136.abs_eq_zero_lem_12 (CombinatoricsGraphNs136.artin_galois_le_lem_2446 D _ hD hw ha)
        (CombinatoricsGraphNs136.artin_galois_le_lem_2048 D _ _ hD hδ hw ha)) 4
  · unfold matrix_linear_eq_lem_166
    split_ifs with h1 h2
    · exact CombinatoricsGraphNs136.artin_galois_le_lem_3186 D _ _ hD hδ hw (hc _)
    · exact CombinatoricsGraphNs136.artin_galois_le_lem_1758 D _ _ hD hδ hw (hc _)
    · exact CombinatoricsGraphNs136.artin_galois_le_lem_1758 D _ _ hD hδ hw ha

end Arithmetic2.ArtinGaloisNs1284
