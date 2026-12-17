module
public import Proofs.Polynomial.PolyFinsetCoeff16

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

private theorem eq_of_poly_lem_33 (f g : k[X]) : aux_sym_5435 OnePoint.infty f g = f := rfl
private theorem eq_of_poly_lem_137 (c : k) (f g : k[X]) : aux_sym_5435 (c : OnePoint k) f g = g - C c * f := rfl

theorem eq_of_poly_lem_259 (l : OnePoint k) (c x y : k[X]) : aux_sym_5435 l (c * x) (c * y) = c * aux_sym_5435 l x y := by
  induction l using OnePoint.rec <;> simp [eq_of_poly_lem_33, eq_of_poly_lem_137]
  ring

theorem eq_of_poly_lem_286 (l : OnePoint k) (x y x' y' : k[X]) :
    aux_sym_5435 l (x - x') (y - y') = aux_sym_5435 l x y - aux_sym_5435 l x' y' := by
  induction l using OnePoint.rec <;> simp [eq_of_poly_lem_33, eq_of_poly_lem_137]
  ring

theorem poly_le_lem_45 (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (aux_sym_5435 l x y).natDegree ≤ D := by
  induction l using OnePoint.rec
  · simpa [eq_of_poly_lem_33] using hx
  · exact (natDegree_sub_le _ _).trans (max_le hy ((natDegree_C_mul_le _ _).trans hx))

theorem poly_le_lem_20 (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (polyDef_118 l x y).natDegree ≤ D := by
  induction l using OnePoint.rec <;> simpa [polyDef_118]

theorem aux_lem_137 (l : OnePoint k) (x y x' y' : k[X]) :
    x * y' - y * x' = polyDef_118 l x y * aux_sym_5435 l x' y' - aux_sym_5435 l x y * polyDef_118 l x' y' := by
  induction l using OnePoint.rec <;> simp [eq_of_poly_lem_33, eq_of_poly_lem_137, polyDef_118] <;> ring

variable {m : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' : k[X]}

theorem aux_iff_lem_793 {n : ι → ℕ} : auxDef_8598 n N b l D x y ↔ aux_sym_4509 (fun v => 2 * n v) N b l D x y :=
  ⟨fun ⟨hx, hy, h⟩ => ⟨hx, hy, fun v aux_sym_6589 => (aux_iff_lem_1017 (poly_le_lem_45 _ hx hy)).2 (h v aux_sym_6589)⟩,
    fun h => ⟨h.aux_sym_3501, h.aux_sym_8322, fun v aux_sym_6589 => (aux_iff_lem_1017 (poly_le_lem_45 _ h.aux_sym_3501 h.aux_sym_8322)).1 (h.aux_sym_7754 v aux_sym_6589)⟩⟩

theorem aux_sym_4509.aux_decl_102 (h : aux_sym_4509 m N b l D x y) (v : ι) : (aux_sym_5435 (l v) x y).natDegree ≤ D :=
  poly_le_lem_45 _ h.aux_sym_3501 h.aux_sym_8322

theorem aux_sym_4509.mul {m' : ι → ℕ} (h : aux_sym_4509 m N b l D x y) {E : ℕ} {c : k[X]} (hc : c.natDegree ≤ E) {e : ι → ℕ}
    (he : ∀ v ∈ N, AuxNs6466 (b v) E (e v) c) (hm : ∀ v ∈ N, m' v ≤ e v + m v) :
    aux_sym_4509 m' N b l (E + D) (c * x) (c * y) :=
  ⟨natDegree_mul_le_of_le hc h.aux_sym_3501, natDegree_mul_le_of_le hc h.aux_sym_8322, fun v aux_sym_6589 => by
    rw [eq_of_poly_lem_259]
    exact (AuxNs6466.mul hc (h.aux_decl_102 v) (he v aux_sym_6589) (h.aux_sym_7754 v aux_sym_6589)).mono (hm v aux_sym_6589)⟩

theorem aux_sym_4509.aux_lem_207 (h : aux_sym_4509 m N b l D x y) (a : k) : aux_sym_4509 m N b l D (C a * x) (C a * y) :=
  ⟨(natDegree_C_mul_le _ _).trans h.aux_sym_3501, (natDegree_C_mul_le _ _).trans h.aux_sym_8322, fun v aux_sym_6589 => by
    rw [eq_of_poly_lem_259]
    exact AuxNs6466.aux_lem_207 a (h.aux_sym_7754 v aux_sym_6589)⟩

theorem aux_sym_4509.aux_sym_60 (h : aux_sym_4509 m N b l D x y) (h' : aux_sym_4509 m N b l D x' y') : aux_sym_4509 m N b l D (x - x') (y - y') :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.aux_sym_3501 h'.aux_sym_3501), (natDegree_sub_le _ _).trans (max_le h.aux_sym_8322 h'.aux_sym_8322),
    fun v aux_sym_6589 => by rw [eq_of_poly_lem_286]; exact AuxNs6466.aux_sym_60 (h.aux_sym_7754 v aux_sym_6589) (h'.aux_sym_7754 v aux_sym_6589)⟩

theorem aux_sym_4509.poly_sum_le_lem_4 (hb : Set.InjOn b N) (h : aux_sym_4509 m N b l D x y) (h' : aux_sym_4509 m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∃ (e : ℕ) (r : k[X]), D + D' = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧
      x * y' - y * x' = polyDef_6 m N b * r := by
  refine poly_sum_le_of_finset_lem_6 m b N hb hd ((natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le_of_le h.aux_sym_3501 h'.aux_sym_8322) (natDegree_mul_le_of_le h.aux_sym_8322 h'.aux_sym_3501))) fun v aux_sym_6589 => ?_
  rw [aux_lem_137 (l v) x y x' y']
  exact AuxNs6466.aux_sym_60 ((AuxNs6466.mul (poly_le_lem_20 _ h.aux_sym_3501 h.aux_sym_8322) (h'.aux_decl_102 v) (of_poly_lem_184 _ _ _) (h'.aux_sym_7754 v aux_sym_6589)).mono (by omega))
    ((AuxNs6466.mul (h.aux_decl_102 v) (poly_le_lem_20 _ h'.aux_sym_3501 h'.aux_sym_8322) (h.aux_sym_7754 v aux_sym_6589) (of_poly_lem_184 _ _ _)).mono (by omega))

theorem aux_sym_4509.aux_lem_504 (hb : Set.InjOn b N) (h : aux_sym_4509 m N b l D x y) (h' : aux_sym_4509 m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∑ v ∈ N, m v ≤ D + D' := by
  obtain ⟨e, _, he, -⟩ := h.poly_sum_le_lem_4 hb h' hd
  omega

section Step
variable [DecidableEq ι] {v : ι}

theorem aux_sym_4509.aux_decl_132 (h : aux_sym_4509 m N b l D x y) (aux_sym_6589 : AuxNs6466 (b v) D (m v + 1) (aux_sym_5435 (l v) x y)) :
    aux_sym_4509 (m + Pi.single v 1) N b l D x y :=
  ⟨h.aux_sym_3501, h.aux_sym_8322, fun w hw => by
    rcases eq_or_ne w v with rfl | aux_sym_8036
    · simpa using aux_sym_6589
    · simpa [aux_sym_8036] using h.aux_sym_7754 w hw⟩

theorem aux_sym_4509.aux_lem_8164 (h : aux_sym_4509 m N b l D x y) (v : ι) :
    aux_sym_4509 (m + Pi.single v 1) N b l (1 + D) (aux_sym_378 (b v) * x) (aux_sym_378 (b v) * y) :=
  h.mul (poly_le_lem_88 _) (e := Pi.single v 1) (fun w _ => by
    rcases eq_or_ne w v with rfl | aux_sym_8036
    · simpa using aux_lem_22946 (b w) 1
    · simpa [aux_sym_8036] using of_poly_lem_184 (b w) 1 (aux_sym_378 (b v))) fun w _ => (add_comm (m w) _).le

theorem aux_sym_4509.aux_sym_302 (h : aux_sym_4509 m N b l D x y) (h' : aux_sym_4509 m N b l D' x' y') (hD : D ≤ D') (hd : x * y' - y * x' ≠ 0)
    (aux_sym_6589 : v ∈ N) : ∃ (E E' : ℕ) (z w z' w' : k[X]), E + E' = D + D' + 1 ∧ aux_sym_4509 (m + Pi.single v 1) N b l E z w ∧
      aux_sym_4509 (m + Pi.single v 1) N b l E' z' w' ∧ z * w' - w * z' ≠ 0 := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have hl : aux_sym_378 (b v) ≠ 0 := (poly_lem_144 _).ne_zero
  by_cases hp : AuxNs6466 (b v) D (m v + 1) (aux_sym_5435 (l v) x y)
  · exact ⟨D, 1 + (e + D), x, y, _, _, by omega, h.aux_decl_132 hp, h'.aux_lem_8164 v,
      fun h0 => mul_ne_zero hl hd (by linear_combination h0)⟩
  have hu := h.mul (poly_le_lem_58 (b v) e) (fun _ _ => of_poly_lem_184 _ _ _) fun _ _ => (zero_add _).ge
  have hn : ¬ AuxNs6466 (b v) (e + D) (m v + 1) (aux_sym_5435 (l v) (auxDef_4668 (b v) e * x) (auxDef_4668 (b v) e * y)) := by
    rwa [AuxNs6466, eq_of_poly_lem_259, aux_lem_10792 _ (poly_le_lem_58 _ _) (h.aux_decl_102 v), aux_eq_lem_5252, one_mul]
  obtain ⟨a, ha⟩ := AuxNs6466.exists_of_poly_lem (hu.aux_sym_7754 v aux_sym_6589) (h'.aux_sym_7754 v aux_sym_6589) hn
  refine ⟨1 + D, e + D, _, _, _, _, by omega, h.aux_lem_8164 v, (h'.aux_sym_60 (hu.aux_lem_207 a)).aux_decl_132 ?_,
    fun h0 => mul_ne_zero hl hd (by linear_combination h0)⟩
  rwa [eq_of_poly_lem_286, eq_of_poly_lem_259]

end Step

theorem aux_sym_4509.order (h : aux_sym_4509 m N b l D x y) (h' : aux_sym_4509 m N b l D' x' y') (hd : x * y' - y * x' ≠ 0) :
    ∃ (E E' : ℕ) (z w z' w' : k[X]), E ≤ E' ∧ E + E' = D + D' ∧ aux_sym_4509 m N b l E z w ∧ aux_sym_4509 m N b l E' z' w' ∧
      z * w' - w * z' ≠ 0 := by
  rcases le_total D D' with hD | hD
  · exact ⟨D, D', x, y, x', y', hD, rfl, h, h', hd⟩
  · exact ⟨D', D, x', y', x, y, hD, add_comm _ _, h', h, fun h0 => hd (by linear_combination -h0)⟩

theorem aux_lem_5438 (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ aux_sym_4509 m N b l D x y ∧ aux_sym_4509 m N b l D' x' y' ∧
      x * y' - y * x' ≠ 0 := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, ∑ v ∈ N, m v = s := ⟨_, rfl⟩
  induction s generalizing m with
  | zero =>
    have h0 (x y : k[X]) (hx : x.natDegree ≤ 0) (hy : y.natDegree ≤ 0) : aux_sym_4509 m N b l 0 x y :=
      ⟨hx, hy, fun v aux_sym_6589 => by rw [Finset.sum_eq_zero_iff.1 hs v aux_sym_6589]; exact of_poly_lem_184 _ _ _⟩
    exact ⟨0, 0, 1, 0, 0, 1, le_rfl, hs.symm, h0 _ _ (by simp) (by simp), h0 _ _ (by simp) (by simp), by simp⟩
  | succ s ih =>
    obtain ⟨v, aux_sym_6589, hm⟩ : ∃ v ∈ N, m v ≠ 0 := by
      by_contra! H
      rw [Finset.sum_eq_zero H] at hs
      omega
    obtain ⟨m, rfl⟩ : ∃ m₀, m = m₀ + Pi.single v 1 := ⟨Function.update m v (m v - 1), funext fun w => by
      rcases eq_or_ne w v with rfl | hw
      · simp
        omega
      · simp [hw]⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', aux_sym_6589, ite_true] at hs ⊢
    obtain ⟨D, D', x, y, x', y', hD, hDs, h, h', hd⟩ := ih m (by omega)
    obtain ⟨E, E', z, w, z', w', hE, hz, hz', h_step_43703⟩ := h.aux_sym_302 h' hD hd aux_sym_6589
    obtain ⟨F, F', p, q, p', q', hF, hFE, hp, hp', hpd⟩ := hz.order hz' h_step_43703
    exact ⟨F, F', p, q, p', q', hF, by omega, hp, hp', hpd⟩

theorem aux_lem_44 (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ aux_sym_4509 m N b l D x y ∧ aux_sym_4509 m N b l D' x' y' ∧
      x * y' - y * x' = polyDef_6 m N b := by
  obtain ⟨D, D', x, y, x', y', hD, hs, h, h', hd⟩ := aux_lem_5438 m N b l
  obtain ⟨e, r, he, hr, hw⟩ := h.poly_sum_le_lem_4 hb h' hd
  obtain rfl : e = 0 := by omega
  rw [eq_C_of_natDegree_le_zero hr] at hw
  have hc : r.coeff 0 ≠ 0 := fun h0 => hd (by rw [hw, h0, C_0, mul_zero])
  have hC : C (r.coeff 0)⁻¹ * C (r.coeff 0) = 1 := by rw [← C_mul, inv_mul_cancel₀ hc, C_1]
  exact ⟨D, D', _, _, x', y', hD, hs, h.aux_lem_207 (r.coeff 0)⁻¹, h',
    by linear_combination C (r.coeff 0)⁻¹ * hw + polyDef_6 m N b * hC⟩

end aux_sym_4249.aux_sym_1256.AuxNs6099
