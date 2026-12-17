module

public import Proofs.MvPolynomial.MvpolyPolyAlgHom14

@[expose] public section

open Polynomial
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4329

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def aux_sym_60 (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : k[X] :=
  aux_sym_198 D q (C (γ 0 0) * X + C (γ 0 1)) (C (γ 1 0) * X + C (γ 1 1))

variable (γ : GL (Fin 2) k)

theorem poly_le_lem (D : ℕ) (q : k[X]) : (aux_sym_60 γ D q).natDegree ≤ D :=
  poly_le_lem_7 D q natDegree_linear_le natDegree_linear_le

theorem alg_hom_of_poly_lem_12 (D : ℕ) (q : k[X]) (x y : A) : aux_sym_198 D (aux_sym_60 γ D q) x y =
    aux_sym_198 D q (algebraMap k A (γ 0 0) * x + algebraMap k A (γ 0 1) * y)
      (algebraMap k A (γ 1 0) * x + algebraMap k A (γ 1 1) * y) := by
  rw [aux_sym_60, eq_of_poly_lem_160 D q natDegree_linear_le natDegree_linear_le, alg_hom_eq_lem_142, alg_hom_eq_lem_142]

theorem eq_of_poly_lem_3 (γ' : GL (Fin 2) k) (D : ℕ) (q : k[X]) : aux_sym_60 γ' D (aux_sym_60 γ D q) = aux_sym_60 (γ * γ') D q := by
  rw [aux_sym_60, alg_hom_of_poly_lem_12, aux_sym_60]
  congr 1 <;> simp only [algebraMap_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, C_add, C_mul] <;> ring

theorem eq_of_poly_lem_135 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : aux_sym_60 1 D q = q := by
  simpa [aux_sym_60] using eq_of_poly_lem_162 hq

theorem aux_lem_12561 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : aux_sym_60 γ⁻¹ D (aux_sym_60 γ D q) = q := by
  rw [eq_of_poly_lem_3, mul_inv_cancel, eq_of_poly_lem_135 hq]

theorem aux_eq_zero_lem (D : ℕ) : aux_sym_60 γ D 0 = 0 := by
  simp [aux_sym_60, aux_sym_198]

theorem iff_of_poly_lem_2 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : aux_sym_60 γ D q = 0 ↔ q = 0 :=
  ⟨fun h => by rw [← aux_lem_12561 γ hq, h, aux_eq_zero_lem], fun h => h ▸ aux_eq_zero_lem γ D⟩

theorem eq_of_poly_lem_2 {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    aux_sym_60 γ (D + E) (p * q) = aux_sym_60 γ D p * aux_sym_60 γ E q := aux_lem_3844 hp hq _ _

theorem eq_of_poly_lem {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : aux_sym_60 γ n (L ^ n) = aux_sym_60 γ 1 L ^ n := aux_lem_11466 hL n _ _

theorem eq_of_poly_lem_286 (D : ℕ) (l : OnePoint k) (f g : k[X]) :
    aux_sym_5435 l (aux_sym_60 γ D f) (aux_sym_60 γ D g) = aux_sym_60 γ D (aux_sym_5435 l f g) := by
  cases l with
  | infty => rfl
  | coe v => simp only [aux_sym_5435, OnePoint.elim_some, aux_sym_60, eq_of_poly_lem_290, alg_hom_eq_of_poly_lem_6, algebraMap_eq]

theorem aux_ne_zero_lem_582 {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ 0 0 * x + γ 0 1 * y ≠ 0 ∨ γ 1 0 * x + γ 1 1 * y ≠ 0 := by
  by_contra hc
  push Not at hc
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using γ.det_ne_zero
  rcases h with h | h
  · exact mul_ne_zero hd h (by linear_combination γ 1 1 * hc.1 - γ 0 1 * hc.2)
  · exact mul_ne_zero hd h (by linear_combination γ 0 0 * hc.2 - γ 1 0 * hc.1)

theorem aux_ne_zero_lem_675 (s : OnePoint k) : aux_sym_3843 s ≠ 0 ∨ aux_sym_10818 s ≠ 0 := by
  cases s <;> simp [aux_sym_3843, aux_sym_10818]

variable [DecidableEq k]

theorem aux_eq_lem_12823 (s : OnePoint k) :
    γ • s = aux_sym_177 (γ 1 0 * aux_sym_3843 s + γ 1 1 * aux_sym_10818 s) (γ 0 0 * aux_sym_3843 s + γ 0 1 * aux_sym_10818 s) := by
  cases s with
  | infty => rw [OnePoint.smul_infty_eq_ite]; simp [aux_sym_177, aux_sym_3843, aux_sym_10818]
  | coe v => rw [OnePoint.smul_some_eq_ite]; simp [aux_sym_177, aux_sym_3843, aux_sym_10818]

theorem aux_eq_lem_14700 {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ • aux_sym_177 x y = aux_sym_177 (γ 1 0 * y + γ 1 1 * x) (γ 0 0 * y + γ 0 1 * x) := by
  obtain ⟨c, hc, hy, hx⟩ := aux_ne_zero_lem_748 h
  rw [aux_eq_lem_12823, ← aux_lem_206 hc]
  congr 1
  · linear_combination -γ 1 0 * hy - γ 1 1 * hx
  · linear_combination -γ 0 0 * hy - γ 0 1 * hx

theorem poly_ne_zero_lem_11 (s : OnePoint k) :
    ∃ c : k, c ≠ 0 ∧ ∀ (D : ℕ) (q : k[X]), val D (aux_sym_60 γ D q) s = c ^ D * val D q (γ • s) := by
  obtain ⟨c, hc, hx, hy⟩ := aux_ne_zero_lem_748 (aux_ne_zero_lem_582 γ (aux_ne_zero_lem_675 s)).symm
  rw [← aux_eq_lem_12823] at hx hy
  refine ⟨c, hc, fun D q => ?_⟩
  rw [val, alg_hom_of_poly_lem_12, val, ← eq_of_poly_lem_288, ← hx, ← hy]
  rfl

theorem aux_ne_zero_lem_103 (b : OnePoint k) : ∃ c : k, c ≠ 0 ∧ aux_sym_60 γ 1 (aux_sym_378 (γ • b)) = C c * aux_sym_378 b := by
  obtain ⟨c, -, hc⟩ := poly_ne_zero_lem_11 γ b
  obtain ⟨e, he⟩ := eq_of_poly_lem_211 (poly_le_lem γ 1 (aux_sym_378 (γ • b))) (by rw [hc, aux_eq_zero_lem_1448, mul_zero])
  refine ⟨e, ?_, he⟩
  rintro rfl
  rw [C_0, zero_mul, iff_of_poly_lem_2 γ (poly_le_lem_183 _)] at he
  exact aux_ne_zero_lem_252 _ he

theorem le_of_poly_lem_48 (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    aux_sym_7900 (γ • b) D q ≤ aux_sym_7900 b D (aux_sym_60 γ D q) := by
  obtain ⟨E, r, hD, hr, hqr⟩ := (poly_iff_lem_8 hq h₀).mp (le_refl (aux_sym_7900 (γ • b) D q))
  obtain ⟨c, -, hc⟩ := aux_ne_zero_lem_103 γ b
  generalize aux_sym_7900 (γ • b) D q = m at hD hqr
  rw [poly_iff_lem_8 (poly_le_lem γ D q) ((iff_of_poly_lem_2 γ hq).not.mpr h₀)]
  refine ⟨E, C (c ^ m) * aux_sym_60 γ E r, hD, (natDegree_C_mul_le _ _).trans (poly_le_lem γ E r), ?_⟩
  rw [hqr, hD, eq_of_poly_lem_2 γ (poly_le_lem_18 (poly_le_lem_183 _) m) hr, eq_of_poly_lem γ (poly_le_lem_183 _), hc,
    C_pow]
  ring

theorem eq_of_poly_lem_126 (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    aux_sym_7900 b D (aux_sym_60 γ D q) = aux_sym_7900 (γ • b) D q := by
  refine le_antisymm ?_ (le_of_poly_lem_48 γ b hq h₀)
  have h := le_of_poly_lem_48 γ⁻¹ (γ • b) (poly_le_lem γ D q) ((iff_of_poly_lem_2 γ hq).not.mpr h₀)
  rwa [inv_smul_smul, aux_lem_12561 γ hq] at h

theorem aux_sym_657 {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (aux_sym_6382 f g) (aux_sym_60 γ (aux_sym_6382 f g) f) s ≠ 0 ∨ val (aux_sym_6382 f g) (aux_sym_60 γ (aux_sym_6382 f g) g) s ≠ 0 := by
  obtain ⟨c, hc, aux_sym_1515⟩ := poly_ne_zero_lem_11 γ s
  rw [aux_sym_1515, aux_sym_1515]
  exact (ne_zero_of_poly_lem_22 h (γ • s)).imp (mul_ne_zero (pow_ne_zero _ hc)) (mul_ne_zero (pow_ne_zero _ hc))

theorem eq_of_poly_lem_199 {f g : k[X]} (h : IsCoprime f g) :
    aux_sym_6382 (aux_sym_60 γ (aux_sym_6382 f g) f) (aux_sym_60 γ (aux_sym_6382 f g) g) = aux_sym_6382 f g :=
  eq_of_poly_lem_273 (poly_le_lem _ _ _) (poly_le_lem _ _ _) (aux_sym_657 γ h _)

theorem aux_lem_15197 {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (aux_sym_60 γ (aux_sym_6382 f g) f) (aux_sym_60 γ (aux_sym_6382 f g) g) := by
  obtain ⟨u, v, huv⟩ := id h
  obtain ⟨c, hc, aux_sym_8385⟩ := aux_ne_zero_lem_103 γ (γ⁻¹ • OnePoint.infty)
  rw [smul_inv_smul] at aux_sym_8385
  set s : OnePoint k := γ⁻¹ • OnePoint.infty
  set n := aux_sym_6382 u v + aux_sym_6382 f g
  have aux_sym_1393 : aux_sym_60 γ (aux_sym_6382 u v) u * aux_sym_60 γ (aux_sym_6382 f g) f + aux_sym_60 γ (aux_sym_6382 u v) v * aux_sym_60 γ (aux_sym_6382 f g) g =
      (C c * aux_sym_378 s) ^ n := by
    rw [← eq_of_poly_lem_2 γ (poly_le_lem_100 u v) (poly_le_lem_100 f g),
      ← eq_of_poly_lem_2 γ (poly_le_lem_95 u v) (poly_le_lem_95 f g), ← aux_sym_8385,
      ← eq_of_poly_lem γ (poly_le_lem_183 _), aux_sym_60, aux_sym_60, ← aux_lem_32335, huv]
    simp [aux_sym_60, aux_sym_378, n]
  have aux_sym_1175 : ∀ q : k[X], val (aux_sym_6382 f g) (aux_sym_60 γ (aux_sym_6382 f g) q) s ≠ 0 →
      IsCoprime ((C c * aux_sym_378 s) ^ n) (aux_sym_60 γ (aux_sym_6382 f g) q) := fun q hq =>
    ((isCoprime_mul_unit_left_left (isUnit_C.mpr hc.isUnit) _ _).mpr
      (of_poly_lem_223 (poly_le_lem _ _ _) hq)).pow_left
  refine IsRelPrime.isCoprime fun z hf hg => ?_
  have hz : z ∣ (C c * aux_sym_378 s) ^ n := aux_sym_1393 ▸ dvd_add (hf.mul_left _) (hg.mul_left _)
  rcases aux_sym_657 γ h s with hs | hs
  · exact (aux_sym_1175 f hs).isUnit_of_dvd' hz hf
  · exact (aux_sym_1175 g hs).isUnit_of_dvd' hz hg

omit [DecidableEq k] in
theorem poly_le_lem_77 (l : OnePoint k) (f g : k[X]) : (aux_sym_5435 l f g).natDegree ≤ aux_sym_6382 f g := by
  cases l with
  | infty => exact poly_le_lem_100 f g
  | coe v =>
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (poly_le_lem_95 f g) ((natDegree_C_mul_le _ _).trans (poly_le_lem_100 f g)))

theorem eq_of_poly_lem_106 (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    aux_sym_2126 a b l (aux_sym_60 γ (aux_sym_6382 f g) f) (aux_sym_60 γ (aux_sym_6382 f g) g) = aux_sym_2126 a (γ • b) l f g := by
  rw [aux_sym_2126, aux_sym_2126, eq_of_poly_lem_199 γ h, eq_of_poly_lem_286]
  by_cases h₀ : aux_sym_5435 l f g = 0
  · simp [aux_eq_zero_lem, h₀]
  · simp [iff_of_poly_lem_2 γ (poly_le_lem_77 l f g), h₀, eq_of_poly_lem_126 γ b (poly_le_lem_77 l f g) h₀]

theorem eq_of_poly_lem_163 {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    polyCoeffEvalDef_11 (aux_sym_60 γ (aux_sym_6382 f g) f) (aux_sym_60 γ (aux_sym_6382 f g) g) s = polyCoeffEvalDef_11 f g (γ • s) := by
  obtain ⟨c, hc, aux_sym_1515⟩ := poly_ne_zero_lem_11 γ s
  rw [eq_of_poly_lem_100, eq_of_poly_lem_100, eq_of_poly_lem_199 γ h, aux_sym_1515, aux_sym_1515, aux_lem_206 (pow_ne_zero _ hc)]

omit [DecidableEq k] in
theorem aux_lem_6052 (D : ℕ) (a b : k) (f g : k[X]) (s : OnePoint k) :
    val D (C a * g + C b * f) s = a * val D g s + b * val D f s := by
  simp only [val, aux_lem_32335, alg_hom_eq_of_poly_lem_6, Algebra.algebraMap_self_apply]

omit [DecidableEq k] in
theorem poly_le_lem_4 (a b : k) (f g : k[X]) : (C a * g + C b * f).natDegree ≤ aux_sym_6382 f g :=
  natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (poly_le_lem_95 f g))
    ((natDegree_C_mul_le _ _).trans (poly_le_lem_100 f g))

omit [DecidableEq k] in
theorem eq_of_poly_lem_191 {f g : k[X]} (h : IsCoprime f g) :
    aux_sym_6382 (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = aux_sym_6382 f g := by
  refine eq_of_poly_lem_273 (poly_le_lem_4 _ _ f g) (poly_le_lem_4 _ _ f g) ?_
  rw [aux_lem_6052, aux_lem_6052]
  exact (aux_ne_zero_lem_582 γ (ne_zero_of_poly_lem_22 h _).symm).symm

omit [DecidableEq k] in
theorem of_poly_lem_70 {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) := by
  obtain ⟨u, v, huv⟩ := h
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using γ.det_ne_zero
  obtain ⟨e, he⟩ := hd.isUnit.exists_right_inv
  have aux_sym_7719 : (C (γ 0 0) * C (γ 1 1) - C (γ 0 1) * C (γ 1 0)) * C e = (1 : k[X]) := by
    rw [← C_mul, ← C_mul, ← C_sub, ← C_mul, he, C_1]
  exact ⟨C e * (C (γ 0 0) * u - C (γ 0 1) * v), C e * (C (γ 1 1) * v - C (γ 1 0) * u),
    by linear_combination huv + (u * f + v * g) * aux_sym_7719⟩

theorem ne_zero_of_poly_lem_12 (l : OnePoint k) (f g : k[X]) : ∃ c : k, c ≠ 0 ∧
    aux_sym_5435 (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = C c * aux_sym_5435 l f g := by
  obtain ⟨c, hc, aux_sym_8385⟩ := aux_ne_zero_lem_103 γ l
  refine ⟨c, hc, ?_⟩
  have h := alg_hom_of_poly_lem_12 γ 1 (aux_sym_378 (γ • l)) g f
  rw [aux_sym_8385, alg_hom_eq_of_poly_lem_6, algebraMap_eq] at h
  rw [eq_of_poly_lem_260, eq_of_poly_lem_260, h]

theorem eq_of_poly_lem_25 (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    aux_sym_2126 a b (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = aux_sym_2126 a b l f g := by
  obtain ⟨c, hc, hl⟩ := ne_zero_of_poly_lem_12 γ l f g
  by_cases h₀ : aux_sym_5435 l f g = 0 <;> simp [aux_sym_2126, eq_of_poly_lem_191 γ h, hl, eq_of_poly_lem_83 b _ hc, hc, h₀]

theorem eq_of_poly_lem_15 {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    polyCoeffEvalDef_11 (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) s = γ • polyCoeffEvalDef_11 f g s := by
  rw [eq_of_poly_lem_100, eq_of_poly_lem_100, eq_of_poly_lem_191 γ h, aux_lem_6052, aux_lem_6052, aux_eq_lem_14700 γ (ne_zero_of_poly_lem_22 h s)]

end aux_sym_4249.aux_sym_1256.AuxNs4329
