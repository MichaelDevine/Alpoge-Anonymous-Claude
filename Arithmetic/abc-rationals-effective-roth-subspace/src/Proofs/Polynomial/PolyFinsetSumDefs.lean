module

public import Proofs.Polynomial.PolyFinsetCoeff4

@[expose] public section

open Polynomial
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs6099

variable {k : Type} [Field k] {ι : Type}

structure aux_sym_4509 (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (D : ℕ) (x y : k[X]) : Prop where
  aux_sym_3501 : x.natDegree ≤ D
  aux_sym_8322 : y.natDegree ≤ D
  aux_sym_7754 : ∀ v ∈ N, AuxNs6466 (b v) D (m v) (aux_sym_5435 (l v) x y)

def polyDef_118 (l : OnePoint k) (x y : k[X]) : k[X] := l.elim (-y) fun _ => x

theorem eq_of_poly_lem_259 (l : OnePoint k) (c x y : k[X]) : aux_sym_5435 l (c * x) (c * y) = c * aux_sym_5435 l x y := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v =>
    change c * y - C v * (c * x) = c * (y - C v * x)
    ring

theorem eq_of_poly_lem_286 (l : OnePoint k) (x y x' y' : k[X]) :
    aux_sym_5435 l (x - x') (y - y') = aux_sym_5435 l x y - aux_sym_5435 l x' y' := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v =>
    change y - y' - C v * (x - x') = y - C v * x - (y' - C v * x')
    ring

theorem poly_le_lem_45 (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (aux_sym_5435 l x y).natDegree ≤ D := by
  induction l using OnePoint.rec with
  | infty => exact hx
  | coe v => exact (natDegree_sub_le _ _).trans (max_le hy ((natDegree_C_mul_le _ _).trans hx))

theorem poly_le_lem_20 (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (polyDef_118 l x y).natDegree ≤ D := by
  induction l using OnePoint.rec with
  | infty => exact (natDegree_neg y).trans_le hy
  | coe v => exact hx

theorem aux_lem_137 (l : OnePoint k) (x y x' y' : k[X]) :
    x * y' - y * x' = polyDef_118 l x y * aux_sym_5435 l x' y' - aux_sym_5435 l x y * polyDef_118 l x' y' := by
  induction l using OnePoint.rec with
  | infty =>
    change _ = -y * x' - x * -y'
    ring
  | coe v =>
    change _ = x * (y' - C v * x') - (y - C v * x) * x'
    ring

variable {m : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' : k[X]}

theorem aux_iff_lem_793 {n : ι → ℕ} : auxDef_8598 n N b l D x y ↔ aux_sym_4509 (fun v => 2 * n v) N b l D x y :=
  ⟨fun h => ⟨h.1, h.2.1, fun v aux_sym_6589 => (aux_iff_lem_1017 (poly_le_lem_45 _ h.1 h.2.1)).2 (h.2.2 v aux_sym_6589)⟩,
    fun h => ⟨h.aux_sym_3501, h.aux_sym_8322, fun v aux_sym_6589 => (aux_iff_lem_1017 (poly_le_lem_45 _ h.aux_sym_3501 h.aux_sym_8322)).1 (h.aux_sym_7754 v aux_sym_6589)⟩⟩

theorem aux_sym_4509.aux_decl_102 (h : aux_sym_4509 m N b l D x y) (v : ι) : (aux_sym_5435 (l v) x y).natDegree ≤ D := poly_le_lem_45 _ h.aux_sym_3501 h.aux_sym_8322

theorem aux_sym_4509.mul {m' : ι → ℕ} (h : aux_sym_4509 m N b l D x y) {E : ℕ} {c : k[X]} (hc : c.natDegree ≤ E) {e : ι → ℕ}
    (he : ∀ v ∈ N, AuxNs6466 (b v) E (e v) c) (hm : ∀ v ∈ N, m' v ≤ e v + m v) :
    aux_sym_4509 m' N b l (E + D) (c * x) (c * y) :=
  ⟨natDegree_mul_le.trans (add_le_add hc h.aux_sym_3501), natDegree_mul_le.trans (add_le_add hc h.aux_sym_8322), fun v aux_sym_6589 => by
    rw [eq_of_poly_lem_259]
    exact (AuxNs6466.mul hc (h.aux_decl_102 v) (he v aux_sym_6589) (h.aux_sym_7754 v aux_sym_6589)).mono (hm v aux_sym_6589)⟩

theorem aux_sym_4509.aux_lem_207 (h : aux_sym_4509 m N b l D x y) (a : k) : aux_sym_4509 m N b l D (C a * x) (C a * y) :=
  ⟨(natDegree_C_mul_le _ _).trans h.aux_sym_3501, (natDegree_C_mul_le _ _).trans h.aux_sym_8322, fun v aux_sym_6589 => by
    rw [eq_of_poly_lem_259]
    exact (h.aux_sym_7754 v aux_sym_6589).aux_lem_207 a⟩

theorem aux_sym_4509.aux_sym_60 (h : aux_sym_4509 m N b l D x y) (h' : aux_sym_4509 m N b l D x' y') : aux_sym_4509 m N b l D (x - x') (y - y') :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.aux_sym_3501 h'.aux_sym_3501), (natDegree_sub_le _ _).trans (max_le h.aux_sym_8322 h'.aux_sym_8322),
    fun v aux_sym_6589 => by
      rw [eq_of_poly_lem_286]
      exact (h.aux_sym_7754 v aux_sym_6589).aux_sym_60 (h'.aux_sym_7754 v aux_sym_6589)⟩

theorem aux_sym_4509.poly_sum_le_lem_4 (hb : Set.InjOn b N) (h : aux_sym_4509 m N b l D x y) (h' : aux_sym_4509 m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∃ (e : ℕ) (r : k[X]), D + D' = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧
      x * y' - y * x' = polyDef_6 m N b * r := by
  refine poly_sum_le_of_finset_lem_6 m b N hb hd ((natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans (add_le_add h.aux_sym_3501 h'.aux_sym_8322)) (natDegree_mul_le.trans (add_le_add h.aux_sym_8322 h'.aux_sym_3501))))
    fun v aux_sym_6589 => ?_
  rw [aux_lem_137 (l v)]
  refine AuxNs6466.aux_sym_60 ?_ ?_
  · simpa using AuxNs6466.mul (poly_le_lem_20 (l v) h.aux_sym_3501 h.aux_sym_8322) (h'.aux_decl_102 v) (of_poly_lem_184 _ _ _) (h'.aux_sym_7754 v aux_sym_6589)
  · exact AuxNs6466.mul (m' := 0) (h.aux_decl_102 v) (poly_le_lem_20 (l v) h'.aux_sym_3501 h'.aux_sym_8322) (h.aux_sym_7754 v aux_sym_6589) (of_poly_lem_184 _ _ _)

theorem aux_sym_4509.aux_lem_504 (hb : Set.InjOn b N) (h : aux_sym_4509 m N b l D x y) (h' : aux_sym_4509 m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∑ v ∈ N, m v ≤ D + D' := by
  obtain ⟨e, -, he, -⟩ := h.poly_sum_le_lem_4 hb h' hd
  omega

section Step
variable [DecidableEq ι] {v : ι}

theorem aux_sym_4509.aux_decl_132 (h : aux_sym_4509 m N b l D x y) (aux_sym_6589 : AuxNs6466 (b v) D (m v + 1) (aux_sym_5435 (l v) x y)) :
    aux_sym_4509 (m + Pi.single v 1) N b l D x y :=
  ⟨h.aux_sym_3501, h.aux_sym_8322, fun w hw => by
    by_cases e : w = v
    · subst e
      simpa using aux_sym_6589
    · simpa [e] using h.aux_sym_7754 w hw⟩

theorem aux_sym_4509.aux_lem_8164 (h : aux_sym_4509 m N b l D x y) (v : ι) :
    aux_sym_4509 (m + Pi.single v 1) N b l (1 + D) (aux_sym_378 (b v) * x) (aux_sym_378 (b v) * y) := by
  refine h.mul (poly_le_lem_88 (b v)) (e := Pi.single v 1) (fun w _ => ?_) fun w _ => by simp [add_comm]
  by_cases e : w = v
  · subst e
    simpa using aux_lem_22946 (b w) 1
  · simpa [e] using of_poly_lem_184 _ _ _

theorem aux_sym_4509.aux_sym_302 (h : aux_sym_4509 m N b l D x y) (h' : aux_sym_4509 m N b l D' x' y') (hD : D ≤ D') (hd : x * y' - y * x' ≠ 0)
    (aux_sym_6589 : v ∈ N) : ∃ (E E' : ℕ) (z w z' w' : k[X]), E + E' = D + D' + 1 ∧ aux_sym_4509 (m + Pi.single v 1) N b l E z w ∧
      aux_sym_4509 (m + Pi.single v 1) N b l E' z' w' ∧ z * w' - w * z' ≠ 0 := by
  have hl : aux_sym_378 (b v) * (x * y' - y * x') ≠ 0 := mul_ne_zero (poly_lem_144 _).ne_zero hd
  by_cases hx : AuxNs6466 (b v) D (m v + 1) (aux_sym_5435 (l v) x y)
  · refine ⟨D, 1 + D', _, _, _, _, by omega, h.aux_decl_132 hx, h'.aux_lem_8164 v, fun e => hl ?_⟩
    rw [← e]
    ring
  · obtain ⟨e, rfl⟩ : ∃ e, D' = e + D := ⟨D' - D, by omega⟩
    have hu : aux_sym_4509 m N b l (e + D) (auxDef_4668 (b v) e * x) (auxDef_4668 (b v) e * y) :=
      h.mul (poly_le_lem_58 _ _) (e := 0) (fun w _ => of_poly_lem_184 _ _ _) fun w _ => by simp
    have hu' : ¬ AuxNs6466 (b v) (e + D) (m v + 1) (aux_sym_5435 (l v) (auxDef_4668 (b v) e * x) (auxDef_4668 (b v) e * y)) := by
      rwa [eq_of_poly_lem_259, AuxNs6466, aux_lem_10792 _ (poly_le_lem_58 _ _) (h.aux_decl_102 v), aux_eq_lem_5252, one_mul]
    obtain ⟨a, ha⟩ := (hu.aux_sym_7754 v aux_sym_6589).exists_of_poly_lem (h'.aux_sym_7754 v aux_sym_6589) hu'
    rw [← eq_of_poly_lem_259, ← eq_of_poly_lem_286] at ha
    refine ⟨1 + D, e + D, _, _, _, _, by omega, h.aux_lem_8164 v, (h'.aux_sym_60 (hu.aux_lem_207 a)).aux_decl_132 ha, fun e => hl ?_⟩
    rw [← e]
    ring

end Step

theorem aux_sym_4509.order (h : aux_sym_4509 m N b l D x y) (h' : aux_sym_4509 m N b l D' x' y') (hd : x * y' - y * x' ≠ 0) :
    ∃ (E E' : ℕ) (z w z' w' : k[X]), E ≤ E' ∧ E + E' = D + D' ∧ aux_sym_4509 m N b l E z w ∧ aux_sym_4509 m N b l E' z' w' ∧
      z * w' - w * z' ≠ 0 := by
  rcases le_total D D' with hD | hD
  · exact ⟨D, D', x, y, x', y', hD, rfl, h, h', hd⟩
  · refine ⟨D', D, x', y', x, y, hD, add_comm _ _, h', h, fun e => hd ?_⟩
    rw [← neg_eq_zero, ← e]
    ring

theorem aux_lem_5438 (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ aux_sym_4509 m N b l D x y ∧ aux_sym_4509 m N b l D' x' y' ∧
      x * y' - y * x' ≠ 0 := by
  classical
  induction hs : ∑ v ∈ N, m v generalizing m with
  | zero =>
    have hm : ∀ v ∈ N, m v = 0 := Finset.sum_eq_zero_iff.1 hs
    refine ⟨0, 0, 1, 0, 0, 1, le_rfl, rfl, ⟨by simp, by simp, fun v aux_sym_6589 => ?_⟩, ⟨by simp, by simp, fun v aux_sym_6589 => ?_⟩,
      by simp⟩
    all_goals
      rw [hm v aux_sym_6589]
      exact of_poly_lem_184 _ _ _
  | succ s ih =>
    obtain ⟨v, aux_sym_6589, hm⟩ : ∃ v ∈ N, m v ≠ 0 := Finset.exists_ne_zero_of_sum_ne_zero (by omega)
    obtain ⟨m', rfl⟩ : ∃ m' : ι → ℕ, m = m' + Pi.single v 1 := by
      refine ⟨m - Pi.single v 1, funext fun w => ?_⟩
      by_cases e : w = v
      · subst e
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [e]
    have hs' : ∑ w ∈ N, m' w = s := by
      simpa [Finset.sum_add_distrib, Finset.sum_pi_single', aux_sym_6589] using hs
    obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := ih m' hs'
    obtain ⟨E, E', z, w, z', w', hE, g, g', aux_sym_1573⟩ := h.aux_sym_302 h' hD hd aux_sym_6589
    obtain ⟨F, F', p, q, p', q', hF, hF', f, f', fd⟩ := g.order g' aux_sym_1573
    exact ⟨F, F', p, q, p', q', hF, by omega, f, f', fd⟩

theorem aux_lem_44 (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ aux_sym_4509 m N b l D x y ∧ aux_sym_4509 m N b l D' x' y' ∧
      x * y' - y * x' = polyDef_6 m N b := by
  obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := aux_lem_5438 m N b l
  obtain ⟨e, r, he, hr, aux_sym_6395⟩ := h.poly_sum_le_lem_4 hb h' hd
  obtain ⟨c, rfl⟩ : ∃ c, C c = r := natDegree_eq_zero.1 (by omega)
  have hc : c ≠ 0 := fun e => hd (by rw [aux_sym_6395, e, C_0, mul_zero])
  refine ⟨D, D', x, y, C c⁻¹ * x', C c⁻¹ * y', hD, hsum, h, h'.aux_lem_207 _, ?_⟩
  calc x * (C c⁻¹ * y') - y * (C c⁻¹ * x') = C c⁻¹ * (x * y' - y * x') := by ring
    _ = polyDef_6 m N b * C (c * c⁻¹) := by rw [aux_sym_6395, C_mul]; ring
    _ = polyDef_6 m N b := by rw [mul_inv_cancel₀ hc, C_1, mul_one]

end aux_sym_4249.aux_sym_1256.AuxNs6099
