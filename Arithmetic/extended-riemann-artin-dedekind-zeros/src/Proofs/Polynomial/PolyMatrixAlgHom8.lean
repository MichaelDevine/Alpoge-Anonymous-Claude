module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom55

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
  rw [aux_sym_60, eq_of_poly_lem_160 _ _ natDegree_linear_le natDegree_linear_le, alg_hom_eq_lem_142, alg_hom_eq_lem_142]

theorem eq_of_poly_lem_3 (γ' : GL (Fin 2) k) (D : ℕ) (q : k[X]) : aux_sym_60 γ' D (aux_sym_60 γ D q) = aux_sym_60 (γ * γ') D q := by
  rw [aux_sym_60, alg_hom_of_poly_lem_12, aux_sym_60]
  congr 1 <;> simp only [Polynomial.algebraMap_eq, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two, C_add, C_mul] <;> ring

theorem eq_of_poly_lem_135 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : aux_sym_60 1 D q = q := by
  simpa [aux_sym_60] using eq_of_poly_lem_162 hq

theorem aux_lem_12561 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : aux_sym_60 γ⁻¹ D (aux_sym_60 γ D q) = q := by
  rw [eq_of_poly_lem_3, mul_inv_cancel, eq_of_poly_lem_135 hq]

theorem aux_eq_zero_lem (D : ℕ) : aux_sym_60 γ D 0 = 0 := by
  show aux_sym_198 D 0 _ _ = 0
  simpa using eq_of_poly_lem_290 D (0 : k[X]) 0 (C (γ 0 0) * X + C (γ 0 1)) (C (γ 1 0) * X + C (γ 1 1))

theorem iff_of_poly_lem_2 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : aux_sym_60 γ D q = 0 ↔ q = 0 :=
  ⟨fun h => by rw [← aux_lem_12561 γ hq, h, aux_eq_zero_lem], fun h => h ▸ aux_eq_zero_lem γ D⟩

theorem eq_of_poly_lem_2 {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    aux_sym_60 γ (D + E) (p * q) = aux_sym_60 γ D p * aux_sym_60 γ E q := aux_lem_3844 hp hq _ _

theorem eq_of_poly_lem {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : aux_sym_60 γ n (L ^ n) = aux_sym_60 γ 1 L ^ n :=
  aux_lem_11466 hL n _ _

private theorem eq_of_poly_lem_225 (D : ℕ) (p q : k[X]) : aux_sym_60 γ D (p + q) = aux_sym_60 γ D p + aux_sym_60 γ D q :=
  aux_lem_32335 _ _ _ _ _

theorem eq_of_poly_lem_286 (D : ℕ) (l : OnePoint k) (f g : k[X]) :
    aux_sym_5435 l (aux_sym_60 γ D f) (aux_sym_60 γ D g) = aux_sym_60 γ D (aux_sym_5435 l f g) := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v => simp [aux_sym_5435, aux_sym_60, eq_of_poly_lem_290, alg_hom_eq_of_poly_lem_6, Polynomial.algebraMap_eq]

private theorem aux_sym_8781 : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by
  simpa [Matrix.det_fin_two] using γ.det_ne_zero

theorem aux_ne_zero_lem_582 {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ 0 0 * x + γ 0 1 * y ≠ 0 ∨ γ 1 0 * x + γ 1 1 * y ≠ 0 := by
  by_contra! H
  refine h.elim (fun hx => hx ?_) fun hy => hy ?_
  · exact (mul_eq_zero.1 (show (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) * x = 0 by
      linear_combination γ 1 1 * H.1 - γ 0 1 * H.2)).resolve_left (aux_sym_8781 γ)
  · exact (mul_eq_zero.1 (show (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) * y = 0 by
      linear_combination γ 0 0 * H.2 - γ 1 0 * H.1)).resolve_left (aux_sym_8781 γ)

theorem aux_ne_zero_lem_675 (s : OnePoint k) : aux_sym_3843 s ≠ 0 ∨ aux_sym_10818 s ≠ 0 := by
  induction s using OnePoint.rec <;> simp [aux_sym_3843, aux_sym_10818]

variable [DecidableEq k]

theorem aux_eq_lem_12823 (s : OnePoint k) :
    γ • s = aux_sym_177 (γ 1 0 * aux_sym_3843 s + γ 1 1 * aux_sym_10818 s) (γ 0 0 * aux_sym_3843 s + γ 0 1 * aux_sym_10818 s) := by
  induction s using OnePoint.rec with
  | infty => simp [OnePoint.smul_infty_eq_ite, aux_sym_177, aux_sym_3843, aux_sym_10818]
  | coe v => simp [OnePoint.smul_some_eq_ite, aux_sym_177, aux_sym_3843, aux_sym_10818]

theorem aux_eq_lem_14700 {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ • aux_sym_177 x y = aux_sym_177 (γ 1 0 * y + γ 1 1 * x) (γ 0 0 * y + γ 0 1 * x) := by
  obtain ⟨c, hc, hy, hx⟩ := aux_ne_zero_lem_748 h
  rw [aux_eq_lem_12823]
  refine (aux_lem_206 hc _ _).symm.trans (congrArg₂ aux_sym_177 ?_ ?_)
  · linear_combination -(γ 1 0) * hy - γ 1 1 * hx
  · linear_combination -(γ 0 0) * hy - γ 0 1 * hx

theorem poly_ne_zero_lem_11 (s : OnePoint k) :
    ∃ c : k, c ≠ 0 ∧ ∀ (D : ℕ) (q : k[X]), val D (aux_sym_60 γ D q) s = c ^ D * val D q (γ • s) := by
  obtain ⟨c, hc, ha, hb⟩ := aux_ne_zero_lem_748 (aux_ne_zero_lem_582 γ (aux_ne_zero_lem_675 s)).symm
  refine ⟨c, hc, fun D q => ?_⟩
  rw [aux_eq_lem_12823]
  unfold val
  rw [alg_hom_of_poly_lem_12, ← eq_of_poly_lem_288, ← ha, ← hb]
  simp

theorem aux_ne_zero_lem_103 (b : OnePoint k) : ∃ c : k, c ≠ 0 ∧ aux_sym_60 γ 1 (aux_sym_378 (γ • b)) = C c * aux_sym_378 b := by
  obtain ⟨c', -, hc'⟩ := poly_ne_zero_lem_11 γ b
  obtain ⟨c, hc⟩ := eq_of_poly_lem_211 (poly_le_lem γ 1 _) (by rw [hc', aux_eq_zero_lem_1448, mul_zero])
  refine ⟨c, fun h0 => aux_ne_zero_lem_252 (γ • b) ?_, hc⟩
  rwa [h0, C_0, zero_mul, AuxNs4329.iff_of_poly_lem_2 γ (poly_le_lem_183 _)] at hc

theorem le_of_poly_lem_48 (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    aux_sym_7900 (γ • b) D q ≤ aux_sym_7900 b D (aux_sym_60 γ D q) := by
  obtain ⟨E, r, hD, hr, hqr⟩ := (poly_iff_lem_8 hq h₀).1 le_rfl
  generalize aux_sym_7900 (γ • b) D q = m at hD hqr ⊢
  obtain ⟨c, -, hc⟩ := aux_ne_zero_lem_103 γ b
  subst hD hqr
  refine (poly_iff_lem_8 (poly_le_lem γ _ _) (mt (AuxNs4329.iff_of_poly_lem_2 γ hq).1 h₀)).2
    ⟨E, C (c ^ m) * aux_sym_60 γ E r, rfl, (natDegree_C_mul_le _ _).trans (poly_le_lem γ E r), ?_⟩
  rw [eq_of_poly_lem_2 γ (poly_le_lem_18 (poly_le_lem_183 _) m) hr, eq_of_poly_lem γ (poly_le_lem_183 _),
    hc, mul_pow, ← C_pow]
  ring

theorem eq_of_poly_lem_126 (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    aux_sym_7900 b D (aux_sym_60 γ D q) = aux_sym_7900 (γ • b) D q := by
  have := le_of_poly_lem_48 γ⁻¹ (γ • b) (poly_le_lem γ D q) (mt (AuxNs4329.iff_of_poly_lem_2 γ hq).1 h₀)
  rw [inv_smul_smul, aux_lem_12561 γ hq] at this
  exact le_antisymm this (le_of_poly_lem_48 γ b hq h₀)

theorem aux_sym_657 {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (aux_sym_6382 f g) (aux_sym_60 γ (aux_sym_6382 f g) f) s ≠ 0 ∨ val (aux_sym_6382 f g) (aux_sym_60 γ (aux_sym_6382 f g) g) s ≠ 0 := by
  obtain ⟨c, hc, aux_sym_6589⟩ := poly_ne_zero_lem_11 γ s
  simpa [aux_sym_6589, hc] using ne_zero_of_poly_lem_22 h (γ • s)

theorem eq_of_poly_lem_199 {f g : k[X]} (h : IsCoprime f g) :
    aux_sym_6382 (aux_sym_60 γ (aux_sym_6382 f g) f) (aux_sym_60 γ (aux_sym_6382 f g) g) = aux_sym_6382 f g :=
  eq_of_poly_lem_273 (poly_le_lem γ _ f) (poly_le_lem γ _ g) (aux_sym_657 γ h OnePoint.infty)

omit [DecidableEq k] in
private theorem of_poly_lem_117 {P Q w a b : k[X]} (hw : a * P + b * Q = w)
    (h : IsCoprime w P ∨ IsCoprime w Q) : IsCoprime P Q := by
  rcases h with ⟨α, β, h⟩ | ⟨α, β, h⟩
  · exact ⟨α * a + β, α * b, by rw [← h, ← hw]; ring⟩
  · exact ⟨α * a, α * b + β, by rw [← h, ← hw]; ring⟩

theorem aux_lem_15197 {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (aux_sym_60 γ (aux_sym_6382 f g) f) (aux_sym_60 γ (aux_sym_6382 f g) g) := by
  obtain ⟨a, b, hab⟩ := id h
  obtain ⟨c, hc0, hc⟩ := aux_ne_zero_lem_103 γ (γ⁻¹ • OnePoint.infty)
  rw [smul_inv_smul] at hc
  change aux_sym_60 γ 1 1 = _ at hc
  have h1 := eq_of_poly_lem γ (L := 1) (by simp) (max a.natDegree b.natDegree + aux_sym_6382 f g)
  rw [one_pow, hc, ← hab, eq_of_poly_lem_225, eq_of_poly_lem_2 γ (le_max_left _ _) (poly_le_lem_100 f g),
    eq_of_poly_lem_2 γ (le_max_right _ _) (poly_le_lem_95 f g)] at h1
  refine of_poly_lem_117 h1 ((aux_sym_657 γ h (γ⁻¹ • OnePoint.infty)).imp ?_ ?_) <;>
    intro aux_sym_6589 <;>
    exact ((isCoprime_mul_unit_left_left (isUnit_C.2 hc0.isUnit) _ _).2
      (of_poly_lem_223 (poly_le_lem γ _ _) aux_sym_6589)).pow_left

omit [DecidableEq k] in
theorem poly_le_lem_77 (l : OnePoint k) (f g : k[X]) : (aux_sym_5435 l f g).natDegree ≤ aux_sym_6382 f g := by
  induction l using OnePoint.rec with
  | infty => exact poly_le_lem_100 f g
  | coe v => exact (Polynomial.natDegree_sub_le _ _).trans (max_le (poly_le_lem_95 f g)
      ((natDegree_C_mul_le _ _).trans (poly_le_lem_100 f g)))

theorem eq_of_poly_lem_106 (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    aux_sym_2126 a b l (aux_sym_60 γ (aux_sym_6382 f g) f) (aux_sym_60 γ (aux_sym_6382 f g) g) = aux_sym_2126 a (γ • b) l f g := by
  simp only [aux_sym_2126, eq_of_poly_lem_199 γ h, eq_of_poly_lem_286, AuxNs4329.iff_of_poly_lem_2 γ (poly_le_lem_77 l f g)]
  by_cases h0 : aux_sym_5435 l f g = 0 <;> simp [h0, eq_of_poly_lem_126 γ b (poly_le_lem_77 l f g)]

theorem eq_of_poly_lem_163 {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    polyCoeffEvalDef_11 (aux_sym_60 γ (aux_sym_6382 f g) f) (aux_sym_60 γ (aux_sym_6382 f g) g) s = polyCoeffEvalDef_11 f g (γ • s) := by
  obtain ⟨c, hc, aux_sym_6589⟩ := poly_ne_zero_lem_11 γ s
  rw [eq_of_poly_lem_100, eq_of_poly_lem_100, eq_of_poly_lem_199 γ h, aux_sym_6589, aux_sym_6589, aux_lem_206 (pow_ne_zero _ hc)]

omit [DecidableEq k] in
theorem aux_lem_6052 (D : ℕ) (a b : k) (f g : k[X]) (s : OnePoint k) :
    val D (C a * g + C b * f) s = a * val D g s + b * val D f s := by
  simp [val, aux_lem_32335, alg_hom_eq_of_poly_lem_6]

omit [DecidableEq k] in
theorem poly_le_lem_4 (a b : k) (f g : k[X]) : (C a * g + C b * f).natDegree ≤ aux_sym_6382 f g :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (poly_le_lem_95 f g))
    ((natDegree_C_mul_le _ _).trans (poly_le_lem_100 f g)))

omit [DecidableEq k] in
theorem eq_of_poly_lem_191 {f g : k[X]} (h : IsCoprime f g) :
    aux_sym_6382 (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = aux_sym_6382 f g :=
  eq_of_poly_lem_273 (poly_le_lem_4 _ _ f g) (poly_le_lem_4 _ _ f g) (by
    simpa only [aux_lem_6052] using (aux_ne_zero_lem_582 γ (ne_zero_of_poly_lem_22 h OnePoint.infty).symm).symm)

omit [DecidableEq k] in
theorem of_poly_lem_70 {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) := by
  obtain ⟨a, b, hab⟩ := h
  set d := γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0
  have e : C d⁻¹ * (C (γ 0 0) * C (γ 1 1) - C (γ 0 1) * C (γ 1 0)) = 1 := by
    rw [← C_mul, ← C_mul, ← C_sub, ← C_mul, inv_mul_cancel₀ (aux_sym_8781 γ), C_1]
  refine ⟨C d⁻¹ * (C (γ 0 0) * a - C (γ 0 1) * b), C d⁻¹ * (C (γ 1 1) * b - C (γ 1 0) * a), ?_⟩
  linear_combination (C d⁻¹ * (C (γ 0 0) * C (γ 1 1) - C (γ 0 1) * C (γ 1 0))) * hab + e

theorem ne_zero_of_poly_lem_12 (l : OnePoint k) (f g : k[X]) : ∃ c : k, c ≠ 0 ∧
    aux_sym_5435 (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = C c * aux_sym_5435 l f g := by
  obtain ⟨c, hc, h⟩ := aux_ne_zero_lem_103 γ l
  have := alg_hom_of_poly_lem_12 γ 1 (aux_sym_378 (γ • l)) g f
  rw [h, alg_hom_eq_of_poly_lem_6] at this
  simp only [Polynomial.algebraMap_eq] at this
  exact ⟨c, hc, by rw [eq_of_poly_lem_260, eq_of_poly_lem_260]; exact this.symm⟩

theorem eq_of_poly_lem_25 (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    aux_sym_2126 a b (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = aux_sym_2126 a b l f g := by
  obtain ⟨c, hc, hl⟩ := ne_zero_of_poly_lem_12 γ l f g
  simp [aux_sym_2126, eq_of_poly_lem_191 γ h, hl, eq_of_poly_lem_83 _ _ hc, hc]

theorem eq_of_poly_lem_15 {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    polyCoeffEvalDef_11 (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) s = γ • polyCoeffEvalDef_11 f g s := by
  rw [eq_of_poly_lem_100, eq_of_poly_lem_100, eq_of_poly_lem_191 γ h, aux_lem_6052, aux_lem_6052, aux_eq_lem_14700 γ (ne_zero_of_poly_lem_22 h s)]

end aux_sym_4249.aux_sym_1256.AuxNs4329
