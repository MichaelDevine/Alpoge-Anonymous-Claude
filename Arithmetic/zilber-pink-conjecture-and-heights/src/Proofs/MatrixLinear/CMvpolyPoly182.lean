import Proofs.TensorLiouville.CMvpolyPolyEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.C
open Matrix Complex MatrixLinearNs2372 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}
open Finsupp (degree mapDomain)

section
variable {κ : Type} (x : κ → ℂ)
def mvpolyPolyDef_182 (β : κ →₀ ℕ) : ℂ := β.prod fun k e => x k ^ e
@[simp] theorem matrix_linear_eq_lem_4290 : mvpolyPolyDef_182 x 0 = 1 := rfl
@[simp] theorem matrix_linear_eq_lem_2014 (β β' : κ →₀ ℕ) : mvpolyPolyDef_182 x (β + β') = mvpolyPolyDef_182 x β * mvpolyPolyDef_182 x β' :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
@[simp] theorem matrix_linear_eq_lem_1586 (k : κ) (e : ℕ) : mvpolyPolyDef_182 x (Finsupp.single k e) = x k ^ e := Finsupp.prod_single_index (pow_zero _)
theorem matrix_linear_eq_lem_8246 (n : ℕ) (β : κ →₀ ℕ) : mvpolyPolyDef_182 x (n • β) = mvpolyPolyDef_182 x β ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, matrix_linear_eq_lem_2014, ih, pow_succ]
theorem abs_sum_prod_mem_lem_2 {ι : Type} (s : Finset ι) (f : ι → κ →₀ ℕ) : mvpolyPolyDef_182 x (∑ i ∈ s, f i) = ∏ i ∈ s, mvpolyPolyDef_182 x (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih => rw [Finset.sum_cons, Finset.prod_cons, matrix_linear_eq_lem_2014, ih]
theorem deg_eq_lem_64 (y : κ → ℂ) (β : κ →₀ ℕ) : mvpolyPolyDef_182 (fun k => x k * y k) β = mvpolyPolyDef_182 x β * mvpolyPolyDef_182 y β := by
  simp only [mvpolyPolyDef_182, mul_pow, Finsupp.prod_mul]
theorem deg_abs_eq_lem_8 (s : ℂ) (β : κ →₀ ℕ) : mvpolyPolyDef_182 (s • x) β = s ^ degree β * mvpolyPolyDef_182 x β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b h h' => rw [matrix_linear_eq_lem_2014, matrix_linear_eq_lem_2014, h, h', map_add, pow_add]; ring
  | single k e => simp [mul_pow]
theorem matrix_linear_eq_lem_2352 {κ' : Type} (f : κ' → κ) (β : κ' →₀ ℕ) : mvpolyPolyDef_182 x (mapDomain f β) = mvpolyPolyDef_182 (fun k => x (f k)) β :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
theorem supp_iff_lem_56 (β : κ →₀ ℕ) (a : ℂ) : eval x (monomial β a) = a * mvpolyPolyDef_182 x β := eval_monomial
variable {x}
theorem supp_deg_iff_lem {β : κ →₀ ℕ} : mvpolyPolyDef_182 x β ≠ 0 ↔ ∀ k ∈ β.support, x k ≠ 0 :=
  Finset.prod_ne_zero_iff.trans (forall₂_congr fun _ h => pow_ne_zero_iff (Finsupp.mem_support_iff.1 h))
theorem matrix_linear_prop_of_deg_lem {ι : Type} {α : ι → κ →₀ ℕ} {N : ℕ} (h : ∀ i, degree (α i) = N) {y : κ → ℂ} (p : ConvexMeasureNs1122 x y) :
    ConvexMeasureNs1122 (prod_eq_lem_2 α x) (prod_eq_lem_2 α y) := by
  obtain ⟨s, s0, rfl⟩ := p
  exact ⟨s ^ N, pow_ne_zero _ s0, funext fun i => h i ▸ deg_abs_eq_lem_8 x s (α i)⟩
end

theorem submodule_exists_of_sum_prod_lem {O : Type} [Fintype O] (G : Set (O → ℚ)) (y : O → ℂ) (sumDef_200 : ∀ o, y o ≠ 0)
    (h : ∀ p q : O → ℕ, (∀ v ∈ G, ∑ o, (p o : ℚ) * v o = ∑ o, (q o : ℚ) * v o) → ∏ o, y o ^ p o = ∏ o, y o ^ q o) :
    ∃ w ∈ Submodule.span ℂ ((fun (v : O → ℚ) o => (v o : ℂ)) '' G), ∀ o, y o = ex (w o) := by
  choose w hw using fun o => (⟨_, polynomial_rings_exists_lem_828 (sumDef_200 o)⟩ : ∃ w, ex w = y o)
  have e : ∀ (R : Type) [CommRing R] (a : O → ℤ) (v : O → R), ∑ o, (a o : R) * v o =
      ∑ o, ((a o).toNat : R) * v o - ∑ o, ((-a o).toNat : R) * v o := fun R _ a v => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun o _ => by
      rw [← sub_mul, ← Int.cast_natCast, ← Int.cast_natCast (-a o).toNat, ← Int.cast_sub, Int.toNat_sub_toNat_neg]
  obtain ⟨n, hn⟩ := det_sum_exists_lem G w fun a ha => by
    rw [e]
    refine complex_analytic_eq_lem_660 ?_
    simp only [matrix_sum_prod_eq_lem, matrix_linear_le_lem_2392, hw]
    exact h _ _ fun v core_arithmetic_eq_lem_15176 => sub_eq_zero.1 ((e ℚ a v).symm.trans (ha v core_arithmetic_eq_lem_15176))
  exact ⟨_, hn, fun o => by rw [sub_eq_add_neg, artin_galois_eq_lem_10166, ← Int.cast_neg, artin_galois_ne_zero_lem_124, mul_one, hw]⟩

def IsMvpolyPolyCardExistsPred10 : (tensorLiouvilleDef_74 g r M →₀ ℕ) →+ (complexAnalyticDef_96 r → ℕ) := Finsupp.liftAddHom fun k => AddMonoidHom.single (fun _ => ℕ) k.1
@[simp] theorem combinatorics_graph_prop_lem_1212 (k : tensorLiouvilleDef_74 g r M) (e : ℕ) : IsMvpolyPolyCardExistsPred10 (Finsupp.single k e) = Pi.single k.1 e :=
  Finsupp.liftAddHom_apply_single _ _ _
def matrix_det_eq_lem (c : complexAnalyticDef_96 r → MatrixLinearNs1568 g M) : (complexAnalyticDef_96 r → ℕ) →+ (tensorLiouvilleDef_74 g r M →₀ ℕ) :=
  ⟨⟨fun d => ∑ o, Finsupp.single (o, c o) (d o), by simp⟩, fun a b => by
    simp only [Pi.add_apply, Finsupp.single_add, Finset.sum_add_distrib]⟩
theorem sum_eq_lem_464 (c : complexAnalyticDef_96 r → MatrixLinearNs1568 g M) (d : complexAnalyticDef_96 r → ℕ) : matrix_det_eq_lem c d = ∑ o, Finsupp.single (o, c o) (d o) := rfl
@[simp] theorem matrix_linear_eq_lem_12092 (c : complexAnalyticDef_96 r → MatrixLinearNs1568 g M) (o : complexAnalyticDef_96 r) (e : ℕ) : matrix_det_eq_lem c (Pi.single o e) = Finsupp.single (o, c o) e := by
  rw [sum_eq_lem_464, Finset.sum_eq_single o (fun b _ h => by simp [h]) (by simp), Pi.single_eq_same]
@[simp] theorem prod_eq_lem_68 (c : complexAnalyticDef_96 r → MatrixLinearNs1568 g M) (d : complexAnalyticDef_96 r → ℕ) : IsMvpolyPolyCardExistsPred10 (matrix_det_eq_lem c d) = d := by
  simp only [sum_eq_lem_464, map_sum, combinatorics_graph_prop_lem_1212, Finset.univ_sum_single]
theorem prod_eq_lem_58 (x : tensorLiouvilleDef_74 g r M → ℂ) (c : complexAnalyticDef_96 r → MatrixLinearNs1568 g M) (d : complexAnalyticDef_96 r → ℕ) : mvpolyPolyDef_182 x (matrix_det_eq_lem c d) = ∏ o, x (o, c o) ^ d o := by
  simp only [sum_eq_lem_464, abs_sum_prod_mem_lem_2, matrix_linear_eq_lem_1586]
def wt {R : Type} [CommRing R] (v : complexAnalyticDef_96 r → R) : (tensorLiouvilleDef_74 g r M →₀ ℕ) →+ R :=
  ⟨⟨fun β => ∑ o, (IsMvpolyPolyCardExistsPred10 β o : R) * v o, by simp⟩, fun a b => by
    simp only [map_add, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]⟩
theorem sum_eq_lem_1496 {R : Type} [CommRing R] (v : complexAnalyticDef_96 r → R) (β : tensorLiouvilleDef_74 g r M →₀ ℕ) : wt v β = ∑ o, (IsMvpolyPolyCardExistsPred10 β o : R) * v o := rfl
@[simp] theorem polynomial_rings_eq_zero_lem_274 {R : Type} [CommRing R] (v : complexAnalyticDef_96 r → R) (k : tensorLiouvilleDef_74 g r M) (e : ℕ) :
    wt v (Finsupp.single k e) = e * v k.1 := by
  rw [sum_eq_lem_1496, combinatorics_graph_prop_lem_1212, Finset.sum_eq_single k.1 (fun b _ h => by simp [h]) (by simp), Pi.single_eq_same]
theorem sum_eq_lem_1000 (v : complexAnalyticDef_96 r → ℚ) (β : tensorLiouvilleDef_74 g r M →₀ ℕ) : (β.sum fun k e => (e : ℚ) * v k.1) = wt v β := by
  conv_rhs => rw [← β.sum_single, map_finsuppSum]
  simp only [polynomial_rings_eq_zero_lem_274]
theorem core_arithmetic_prop_lem_2660 (β : tensorLiouvilleDef_74 g r M →₀ ℕ) : wt (1 : complexAnalyticDef_96 r → ℚ) β = degree β := by
  rw [← sum_eq_lem_1000]; simp [Finsupp.sum, Finsupp.degree_apply]
theorem abs_eq_lem_658 (w : complexAnalyticDef_96 r → ℂ) (β : tensorLiouvilleDef_74 g r M →₀ ℕ) : mvpolyPolyDef_182 (fun k => ex (w k.1)) β = ex (wt w β) := by
  induction β using Finsupp.induction_linear with
  | zero => simp [torus_fourier_ne_zero_lem]
  | add a b h h' => rw [matrix_linear_eq_lem_2014, h, h', map_add, artin_galois_eq_lem_10166]
  | single k e => simp [matrix_linear_le_lem_2392]
def matrix_linear_prop_of_prime_lem_26 (S : MatrixLinearNs1734 r ℚ) (o : complexAnalyticDef_96 r) : ℚ := suppCoeffDef o ⬝ᵥ S *ᵥ suppCoeffDef o
def SchemesCurvesNs400 (𝔲 : Sub r) : Set (complexAnalyticDef_96 r → ℚ) := insert 1 (matrix_linear_prop_of_prime_lem_26 '' 𝔲)
theorem matrix_linear_iff_lem_942 {𝔲 : Sub r} {β β' : tensorLiouvilleDef_74 g r M →₀ ℕ} : IsDegMemPred 𝔲 β β' ↔ ∀ v ∈ SchemesCurvesNs400 𝔲, wt v β = wt v β' := by
  rw [SchemesCurvesNs400, Set.forall_mem_insert, Set.forall_mem_image, core_arithmetic_prop_lem_2660, core_arithmetic_prop_lem_2660, Nat.cast_inj]
  exact and_congr_right' (forall₂_congr fun S _ => by rw [← sum_eq_lem_1000, ← sum_eq_lem_1000]; rfl)
theorem matrix_linear_eq_lem_11870 {𝔲 : Sub r} {β β' : tensorLiouvilleDef_74 g r M →₀ ℕ} (h : IsMvpolyPolyCardExistsPred10 β = IsMvpolyPolyCardExistsPred10 β') : IsDegMemPred 𝔲 β β' :=
  matrix_linear_iff_lem_942.2 fun v _ => by rw [sum_eq_lem_1496, sum_eq_lem_1496, h]
theorem matrix_linear_eq_lem_9764 (S S' : ArtinGaloisNs1088 r) (o : complexAnalyticDef_96 r) : complex_analytic_eq_lem_4 (S + S') o = complex_analytic_eq_lem_4 S o + complex_analytic_eq_lem_4 S' o := by
  rw [complex_analytic_eq_lem_4, complex_analytic_eq_lem_4, complex_analytic_eq_lem_4, add_mulVec, dotProduct_add, add_div]
theorem matrix_linear_iff_lem_566 (a : ℂ) (S : ArtinGaloisNs1088 r) (o : complexAnalyticDef_96 r) : complex_analytic_eq_lem_4 (a • S) o = a * complex_analytic_eq_lem_4 S o := by
  rw [complex_analytic_eq_lem_4, complex_analytic_eq_lem_4, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_div_assoc]
theorem matrix_linear_eq_zero_lem_704 (S : MatrixLinearNs1734 r ℚ) (o : complexAnalyticDef_96 r) : complex_analytic_eq_lem_4 (S.map Rat.cast) o = matrix_linear_prop_of_prime_lem_26 S o / 2 := by
  simp [complex_analytic_eq_lem_4, matrix_linear_prop_of_prime_lem_26, dotProduct, mulVec]
theorem matrix_linear_eq_zero_lem_790 (S : ArtinGaloisNs1088 r) : complex_analytic_eq_lem_4 S none = 0 := by simp [complex_analytic_eq_lem_4, suppCoeffDef, dotProduct]
theorem matrix_linear_ne_lem_98 (S : ArtinGaloisNs1088 r) (i : Fin r) (h) : complex_analytic_eq_lem_4 S (some ⟨(i, i), h⟩) = S i i / 2 := by
  simp [complex_analytic_eq_lem_4, suppCoeffDef, dotProduct, mulVec, apply_ite (Rat.cast : ℚ → ℂ)]
theorem matrix_linear_eq_lem_5856 (S : ArtinGaloisNs1088 r) {i j : Fin r} (n : i ≠ j) (h) :
    complex_analytic_eq_lem_4 S (some ⟨(i, j), h⟩) = (S i i + S i j + S j i + S j j) / 2 := by
  rw [complex_analytic_eq_lem_4, show (fun k => (suppCoeffDef (some ⟨(i, j), h⟩) k : ℂ)) = Pi.single i 1 + Pi.single j 1 from funext fun k => by
    by_cases a : k = i
    · simp [suppCoeffDef, a, n]
    · by_cases b : k = j <;> simp [suppCoeffDef, a, b, n.symm]]
  simp [mulVec_add]
  ring
theorem matrix_linear_eq_lem_5976 (w : complexAnalyticDef_96 r → ℂ) : ∃ S : ArtinGaloisNs1088 r, S.IsSymm ∧ ∀ o, w o = w none + complex_analytic_eq_lem_4 S o := by
  let u : Fin r → Fin r → ℂ := fun i j => w (some ⟨(min i j, max i j), min_le_max⟩) - w none
  have IsMatrixSumEqPred2 : ∀ i j, u j i = u i j := fun i j => by simp only [u, min_comm j, max_comm j]
  refine ⟨Matrix.of fun i j => if i = j then 2 * u i i else u i j - u i i - u j j, ?_, ?_⟩
  · ext i j
    by_cases h : i = j
    · simp [h]
    · simp only [transpose_apply, of_apply, h, Ne.symm h, if_false, IsMatrixSumEqPred2 i j]; ring
  · rintro (_ | ⟨⟨i, j⟩, h⟩)
    · rw [matrix_linear_eq_zero_lem_790, add_zero]
    have : u i j = w (some ⟨(i, j), h⟩) - w none := by
      have h' : i ≤ j := h
      simp only [u, min_eq_left h', max_eq_right h']
    by_cases n : i = j
    · subst n; rw [matrix_linear_ne_lem_98, of_apply, if_pos rfl, this]; ring
    · rw [matrix_linear_eq_lem_5856 _ n]
      simp only [of_apply, n, Ne.symm n, if_false, if_true, IsMatrixSumEqPred2 i j, this]; ring
theorem matrix_inj_eq_lem_8 {S : MatrixLinearNs1734 r ℚ} (h : S.IsSymm) (e : matrix_linear_prop_of_prime_lem_26 S = 0) : S = 0 := by
  have z : ∀ o, complex_analytic_eq_lem_4 (S.map Rat.cast) o = 0 := fun o => by simp [matrix_linear_eq_zero_lem_704, e]
  have d : ∀ i, S i i = 0 := fun i => by simpa [matrix_linear_ne_lem_98] using z (some ⟨(i, i), le_rfl⟩)
  have o : ∀ i j, i < j → S i j = 0 := fun i j a => by
    simpa [matrix_linear_eq_lem_5856 _ a.ne, d, h.apply i j] using z (some ⟨(i, j), a.le⟩)
  ext i j
  rcases lt_trichotomy i j with a | rfl | a
  exacts [o i j a, d i, (h.apply j i).trans (o j i a)]
def core_arithmetic_le_lem_114 (β : tensorLiouvilleDef_74 g r M →₀ ℕ) : ArtinGaloisNs1088 r →ₗ[ℂ] ℂ where
  toFun S := wt (complex_analytic_eq_lem_4 S) β
  map_add' S S' := by simp only [sum_eq_lem_1496, matrix_linear_eq_lem_9764, mul_add, Finset.sum_add_distrib]
  map_smul' a S := by simp only [sum_eq_lem_1496, matrix_linear_iff_lem_566, Finset.mul_sum, mul_left_comm, smul_eq_mul, RingHom.id_apply]
theorem matrix_linear_mem_lem_554 (β : tensorLiouvilleDef_74 g r M →₀ ℕ) (S : MatrixLinearNs1734 r ℚ) : core_arithmetic_le_lem_114 β (S.map Rat.cast) = (wt (matrix_linear_prop_of_prime_lem_26 S) β / 2 : ℚ) := by
  change wt _ _ = _
  simp only [sum_eq_lem_1496, matrix_linear_eq_zero_lem_704, Finset.sum_div, mul_div_assoc]
  push_cast; rfl
theorem submodule_exists_lem_32 {𝔲 : Sub r} {β β' : tensorLiouvilleDef_74 g r M →₀ ℕ} (h : IsDegMemPred 𝔲 β β') {S : ArtinGaloisNs1088 r} (m : S ∈ submoduleMatrixSubmoduleDef ℂ 𝔲) : core_arithmetic_le_lem_114 β S = core_arithmetic_le_lem_114 β' S :=
  LinearMap.eqOn_span (by rintro _ ⟨A, a, rfl⟩; rw [matrix_linear_mem_lem_554, matrix_linear_mem_lem_554, matrix_linear_iff_lem_942.1 h _ (.inr ⟨A, a, rfl⟩)]) m
theorem matrix_linear_exists_of_submodule_lem_2 {𝔲 : Sub r} {w : complexAnalyticDef_96 r → ℂ} (h : w ∈ Submodule.span ℂ ((fun (v : complexAnalyticDef_96 r → ℚ) o => (v o : ℂ)) '' SchemesCurvesNs400 𝔲)) :
    ∃ a, ∃ S ∈ submoduleMatrixSubmoduleDef ℂ 𝔲, ∀ o, w o = a + complex_analytic_eq_lem_4 S o := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨_, rfl | ⟨A, a, rfl⟩, rfl⟩ := hx
    · exact ⟨1, 0, zero_mem _, fun o => by simp [complex_analytic_eq_lem_4]⟩
    · exact ⟨0, (2 : ℂ) • A.map Rat.cast, Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, a, rfl⟩), fun o => by
        rw [matrix_linear_iff_lem_566, matrix_linear_eq_zero_lem_704]; ring⟩
  | zero => exact ⟨0, 0, zero_mem _, fun o => by simp [complex_analytic_eq_lem_4]⟩
  | add x y _ _ a b =>
    obtain ⟨a, S, m, e⟩ := a
    obtain ⟨a', S', m', e'⟩ := b
    exact ⟨a + a', _, add_mem m m', fun o => by rw [Pi.add_apply, e, e', matrix_linear_eq_lem_9764]; ring⟩
  | smul t x _ a =>
    obtain ⟨a, S, m, e⟩ := a
    exact ⟨t * a, _, Submodule.smul_mem _ t m, fun o => by rw [Pi.smul_apply, e, matrix_linear_iff_lem_566, smul_eq_mul]; ring⟩
theorem matrix_linear_eq_lem_7250 (l : coreArithmeticDef_1042) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) {S : ArtinGaloisNs1088 r} (hS : S.IsSymm)
    (β : tensorLiouvilleDef_74 g r M →₀ ℕ) : mvpolyPolyDef_182 (co M (T + IsMatrixCoeffMatrixEqZeroPred g S)) β = ex (core_arithmetic_le_lem_114 β S) * mvpolyPolyDef_182 (co M T) β := by
  rw [funext ((matrix_linear_mem_lem_2646 l mvpoly_poly_eq_lem_1986 h hS).2 M), deg_eq_lem_64, abs_eq_lem_658 (complex_analytic_eq_lem_4 S)]; rfl
theorem abs_exists_lem_138 (l : coreArithmeticDef_1042) {𝔲 : Sub r} (h : ∀ S ∈ 𝔲, S.IsSymm) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) :
    submoduleAbsDef (subsetEqualIndicator g 𝔲) T = {T' | ∃ S ∈ submoduleMatrixSubmoduleDef ℂ 𝔲, T' = T + IsMatrixCoeffMatrixEqZeroPred g S} := (((l.val_fld_3830 g r).2.2 T hT).2.2.2.2.2 𝔲 h).2.2.2
theorem IsAbsExistsPred358 {𝔲 : Sub r} {x : tensorLiouvilleDef_74 g r M → ℂ} {n : ℕ} {α : Fin n → tensorLiouvilleDef_74 g r M →₀ ℕ}
    (h : ∀ s : Finset (tensorLiouvilleDef_74 g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, IsDegMemPred 𝔲 β β') → ∃ (γ : tensorLiouvilleDef_74 g r M →₀ ℕ) (e : ℕ),
      (∀ k ∈ γ.support, x k ≠ 0) ∧ ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ i, α (j i)) {β β' : tensorLiouvilleDef_74 g r M →₀ ℕ}
    (k : IsDegMemPred 𝔲 β β') : ∃ (γ : tensorLiouvilleDef_74 g r M →₀ ℕ) (e : ℕ) (j j' : Fin e → Fin n), mvpolyPolyDef_182 x γ ≠ 0 ∧ ∀ y,
      mvpolyPolyDef_182 y β * mvpolyPolyDef_182 y γ = ∏ i, prod_eq_lem_2 α y (j i) ∧ mvpolyPolyDef_182 y β' * mvpolyPolyDef_182 y γ = ∏ i, prod_eq_lem_2 α y (j' i) := by
  classical
  obtain ⟨γ, e, a, b⟩ := h {β, β'} (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl) _ (rfl | rfl)
    exacts [matrix_linear_eq_lem_11870 rfl, k, matrix_linear_iff_lem_942.2 fun v h => (matrix_linear_iff_lem_942.1 k v h).symm, matrix_linear_eq_lem_11870 rfl])
  obtain ⟨j, hj⟩ := b β (by simp)
  obtain ⟨j', hj'⟩ := b β' (by simp)
  exact ⟨γ, e, j, j', supp_deg_iff_lem.2 a, fun y => ⟨by rw [← matrix_linear_eq_lem_2014, hj, abs_sum_prod_mem_lem_2]; rfl, by rw [← matrix_linear_eq_lem_2014, hj', abs_sum_prod_mem_lem_2]; rfl⟩⟩

end OptimalSubvarieties.C
