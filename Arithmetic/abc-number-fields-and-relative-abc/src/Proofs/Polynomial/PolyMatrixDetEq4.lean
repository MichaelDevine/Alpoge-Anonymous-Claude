module

public import Proofs.Polynomial.PolyMatrixTendstoEq
public import Proofs.Polynomial.PolyMatrixDetSurjective
import Proofs.Matrix.MatrixLinearMapEq

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_10033
namespace AuxNs2650
open AuxStruct26.Sub aux_sym_3844 AuxNs777
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem eq_of_poly_lem_164 (p q : K[X]) (e e' : ℕ) : polyMatrixCoeffDef_3 (p + q) e e' = polyMatrixCoeffDef_3 p e e' + polyMatrixCoeffDef_3 q e e' := by
  ext i j
  simp [polyMatrixCoeffDef_3, add_mul]

theorem eq_of_poly_lem_55 (c : K) (p : K[X]) (e e' : ℕ) : polyMatrixCoeffDef_3 (C c * p) e e' = c • polyMatrixCoeffDef_3 p e e' := by
  ext i j
  simp [polyMatrixCoeffDef_3, mul_assoc]

theorem aux_eq_lem_14380 (p : K × K) {d j : ℕ} (h : j ≤ d) : AuxNs1672.val p d (X ^ j) = p.1 ^ j * p.2 ^ (d - j) := by
  rw [AuxNs1672.sum_lem_207, Finset.sum_eq_single ⟨j, by omega⟩ (fun i _ hi => ?_) (by simp)]
  · simp
  · rw [coeff_X_pow, ite_eq_right fun h' => hi (Fin.ext h'), mul_zero]

theorem eq_of_poly_lem_177 (p : K × K) {q : K[X]} {m e e' : ℕ} (hq : q.natDegree ≤ m) (he : e' = e + m) :
    aux_sym_8762 p e' * polyMatrixCoeffDef_3 q e e' = AuxNs1672.val p m q • aux_sym_8762 p e := by
  ext u j
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by have := j.2; omega⟩
  obtain rfl : e' = m + d + 1 := by omega
  have hj : (j : ℕ) ≤ d := Nat.lt_succ_iff.1 j.2
  have h := AuxNs1672.aux_lem_585 p hq ((natDegree_X_pow_le (j : ℕ)).trans hj)
  rw [AuxNs1672.sum_lem_207, aux_eq_lem_14380 p hj] at h
  exact h

theorem aux_ne_zero_lem_764 {p : K × K} (hp : p ≠ 0) (m : ℕ) : ∃ j ≤ m, AuxNs1672.val p m (X ^ j) ≠ 0 := by
  by_cases h : p.1 = 0
  · refine ⟨0, m.zero_le, ?_⟩
    rw [aux_eq_lem_14380 p m.zero_le, pow_zero, one_mul]
    exact pow_ne_zero _ fun h₂ => hp (Prod.ext h h₂)
  · exact ⟨m, le_rfl, by simp [aux_eq_lem_14380 p le_rfl, h]⟩

theorem aux_lem_21029 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {n : ℕ} {p : K[X]}
    (hp : p.natDegree ≤ n + 1) :
    ∃ (u : K[X]) (c : K), u.natDegree ≤ n ∧ p = polyMatrixDef_9 g 0 * u + C c * polyMatrixDef_9 g 1 ^ (n + 1) := by
  obtain ⟨y, hy⟩ := AuxNs1672.eq_of_det_lem hg (AuxNs1672.aux_decl_138 (n + 2) p)
  rw [AuxNs1672.sum_eq_of_matrix_lem_30] at hy
  have deg : p.degree < (n + 2 : ℕ) := degree_le_natDegree.trans_lt (Nat.cast_lt.2 (by omega))
  refine ⟨_, y 0, natDegree_le_iff_degree_le.2
    (Order.le_of_lt_succ (AuxNs1672.sum_lt_of_matrix_lem g fun j : Fin (n + 1) => y j.succ)), ?_⟩
  rw [AuxNs1672.eq_of_poly_lem_36 deg (AuxNs1672.sum_lt_of_matrix_lem g y) hy, Fin.sum_univ_succ, add_comm, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_succ, show n + 2 - 1 - (j + 1) = n + 1 - 1 - j by omega]
    ring
  · simp

theorem eq_of_matrix_det_lem_68 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q m : ℕ) :
    aux_sym_254 (matrixDef_76 g q (m + q)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (polyMatrixCoeffDef_3 (polyMatrixDef_9 g 0 ^ q) m (m + q)) := by
  refine eq_of_matrix_lem_789 ?_ fun x hx => ?_
  · ext i j
    exact congrFun (AuxNs1672.eq_zero_of_poly_det_lem hg q (AuxNs1672.poly_lt_lem_22 j)) i
  · obtain ⟨f, hf, rfl⟩ := AuxNs1672.poly_lt_lem_29 x
    obtain ⟨u, hu, rfl⟩ := AuxNs1672.aux_lem_29245 hg hf hx
    exact ⟨_, AuxNs1672.eq_of_poly_lem_123 _ hu _⟩

section aux_sym_8238
variable {𝒰 : Set (M.Sub Unit)} {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι}

theorem i_inf_lem_4 (h : ∀ j, AuxStruct26.AuxNs457 𝒰 ι (A j)) : AuxStruct26.AuxNs457 𝒰 ι (⨅ j, A j : M.Sub ι) :=
  Finset.inf_univ_eq_iInf A ▸ AuxStruct26.AuxNs457.of_finset_lem_2 _ fun j _ => h j

theorem i_sup_lem_4 (h : ∀ j, AuxStruct26.AuxNs457 𝒰 ι (A j)) : AuxStruct26.AuxNs457 𝒰 ι (⨆ j, A j : M.Sub ι) :=
  Finset.sup_univ_eq_iSup A ▸ AuxStruct26.AuxNs457.of_finset_lem _ fun j _ => h j
end aux_sym_8238

variable {e e' e'' : ℕ}

def aux_decl_369 (A : M.Sub (Fin e)) (e' : ℕ) : M.Sub (Fin e') :=
  ⨆ i : Fin (e' - e + 1), A.map (polyMatrixCoeffDef_3 (X ^ (i : ℕ)) e e')

variable {A : M.Sub (Fin e)}

theorem aux_le_lem (he : e ≤ e') {B : M.Sub (Fin e')}
    (h : ∀ i, i + e ≤ e' → A.map (polyMatrixCoeffDef_3 (X ^ i) e e') ≤ B) : aux_decl_369 A e' ≤ B :=
  iSup_le fun i => h i (by have := i.2; omega)

theorem aux_le_lem_10551 {p : K[X]} (hp : p.natDegree + e ≤ e') : A.map (polyMatrixCoeffDef_3 p e e') ≤ aux_decl_369 A e' := by
  have sum : polyMatrixCoeffDef_3 p e e' = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • polyMatrixCoeffDef_3 (X ^ i) e e' := by
    ext i j
    conv_lhs => rw [polyMatrixCoeffDef_3, p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp only [Matrix.sum_apply, Matrix.smul_apply, polyMatrixCoeffDef_3, mul_assoc, coeff_C_mul, smul_eq_mul]
  rw [sum]
  refine sum_le_of_matrix_finset_lem _ _ fun i hi => (aux_le_lem_6595 _ _ _).trans ?_
  exact le_iSup_of_le (α := M.Sub _) ⟨i, by have := Finset.mem_range.1 hi; omega⟩ le_rfl

theorem aux_lem_17713 (A : M.Sub (Fin e)) : aux_decl_369 A e = A := by
  refine le_antisymm (aux_le_lem le_rfl fun i hi => ?_) ?_
  · rw [show i = 0 by omega, pow_zero, aux_sym_7607, AuxStruct26.Sub.aux_lem_78]
  · simpa [aux_sym_7607] using aux_le_lem_10551 (A := A) (p := 1) (e' := e) (by simp)

theorem aux_eq_lem_15085 (e e' : ℕ) : aux_decl_369 (⊥ : M.Sub (Fin e)) e' = ⊥ := by simp [aux_decl_369]

theorem aux_le_lem_24 {A B : M.Sub (Fin e)} (h : A ≤ B) (e' : ℕ) : aux_decl_369 A e' ≤ aux_decl_369 B e' :=
  iSup_mono fun _ => aux_lem_91 _ h

theorem aux_le_lem_10155 {a : AuxStruct302 M} (ha : a.AuxNs387) (he : e ≤ e') : aux_decl_369 (a e) e' ≤ a e' :=
  aux_le_lem he fun i hi => le_of_poly_lem_65 ha fun j hj => by rw [natDegree_X_pow]; omega

theorem le_of_poly_lem (he : e ≤ e') {q : K[X]} (hq : q.natDegree + e' ≤ e'') :
    (aux_decl_369 A e').map (polyMatrixCoeffDef_3 q e' e'') ≤ aux_decl_369 A e'' := by
  refine iff_of_matrix_lem_7.2 (aux_le_lem he fun i hi => iff_of_matrix_lem_7.1 ?_)
  rw [aux_eq_lem_195, eq_of_poly_lem_68 q (by simpa using hi)]
  exact aux_le_lem_10551 (by have := poly_le_lem_84 q i; omega)

theorem aux_le_lem_9285 (he : e ≤ e') (aux_sym_7719 : e' ≤ e'') : aux_decl_369 A e'' ≤ aux_decl_369 (aux_decl_369 A e') e'' := by
  refine aux_le_lem (he.trans aux_sym_7719) fun i hi => ?_
  obtain ⟨a, b, rfl, ha, hb⟩ : ∃ a b, i = b + a ∧ a + e ≤ e' ∧ b + e' ≤ e'' :=
    ⟨min i (e' - e), i - min i (e' - e), by omega, by omega, by omega⟩
  rw [pow_add, ← eq_of_poly_lem_68 _ (e' := e') (by simpa using ha), ← aux_eq_lem_195]
  exact (aux_lem_91 _ (aux_le_lem_10551 (by simpa using ha))).trans (aux_le_lem_10551 (by simpa using hb))

theorem aux_eq_lem_6880 {p : K × K} (hp : p ≠ 0) (he : e ≤ e') : (aux_decl_369 A e').map (aux_sym_8762 p e') = A.map (aux_sym_8762 p e) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le he
  apply le_antisymm
  · refine iff_of_matrix_lem_7.2 (aux_le_lem he fun i hi => iff_of_matrix_lem_7.1 ?_)
    rw [aux_eq_lem_195, eq_of_poly_lem_177 p (m := m) (by rw [natDegree_X_pow]; omega) rfl]
    exact aux_le_lem_6595 _ _ _
  · obtain ⟨j, hj, val⟩ := aux_ne_zero_lem_764 hp m
    rw [← eq_of_matrix_lem_555 val.isUnit, ← eq_of_poly_lem_177 p (by simpa using hj) rfl, ← aux_eq_lem_195]
    exact aux_lem_91 _ (aux_le_lem_10551 (by rw [natDegree_X_pow]; omega))

section Pair
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem aux_le_lem_6417 (j : ℕ) : aux_decl_369 A (e + j + 1) ≤
    (aux_decl_369 A (e + j)).map (auxDef_4167 (g 0 0) (g 0 1) (e + j)) ⊔ A.map (polyMatrixCoeffDef_3 (polyMatrixDef_9 g 1 ^ (j + 1)) e (e + j + 1)) := by
  refine aux_le_lem (by omega) fun i hi => ?_
  obtain ⟨u, c, hu, eq⟩ := aux_lem_21029 hg (p := X ^ i) (n := j) (by rw [natDegree_X_pow]; omega)
  rw [eq, eq_of_poly_lem_164, eq_of_poly_lem_55]
  refine (le_of_matrix_lem _ _ _).trans (sup_le_sup ?_ (aux_le_lem_6595 _ _ _))
  rw [← eq_of_poly_lem_68 _ (e' := e + j) (by omega), ← aux_eq_lem_195, aux_sym_1805]
  exact aux_lem_91 _ (aux_le_lem_10551 (by omega))

theorem aux_le_lem_4093 (n : ℕ) :
    aux_sym_254 (polyMatrixCoeffDef_3 (polyMatrixDef_9 g 1 ^ n) (e + 1) (e + n + 1)) ((⊤ : M.Sub _).map (auxDef_4167 (g 0 0) (g 0 1) (e + n))) ≤
      (⊤ : M.Sub _).map (auxDef_4167 (g 0 0) (g 0 1) e) := by
  have hp : aux_sym_1536 g ≠ 0 := fun h => hg (by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₁, neg_eq_zero.1 h₀])
  have ker : ∀ d, (⊤ : M.Sub _).map (auxDef_4167 (g 0 0) (g 0 1) d) = aux_sym_254 (aux_sym_8762 (aux_sym_1536 g) (d + 1)) ⊥ := fun d => by
    rw [aux_eq_lem_10214 hp, aux_sym_1536, neg_neg]
  have val : AuxNs1672.val (aux_sym_1536 g) n (polyMatrixDef_9 g 1 ^ n) ≠ 0 := by
    rw [AuxNs1672.eq_of_matrix_lem_947]
    refine pow_ne_zero _ fun h => hg ?_
    rw [Matrix.det_fin_two]
    simp only [aux_sym_1536] at h
    linear_combination h
  rw [ker, ker, aux_eq_lem_255, eq_of_poly_lem_177 _ (AuxNs1672.poly_le_of_matrix_lem_3 g 1 n) (by omega),
    eq_of_matrix_lem_911 val.isUnit]

theorem aux_le_lem_5685 {a : AuxStruct302 M} (ha : a.AuxNs387) (sat : AuxNs809 a (polyMatrixDef_9 g 1) 1) (e j : ℕ) :
    aux_decl_369 (a e) (e + j + 1) ⊓ (a (e + j)).map (auxDef_4167 (g 0 0) (g 0 1) (e + j)) ≤
      (aux_decl_369 (a e) (e + j)).map (auxDef_4167 (g 0 0) (g 0 1) (e + j)) := by
  have hl : (g 0 0, g 0 1) ≠ 0 := fun h => hg (by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₀, h₁])
  have low := aux_lem_91 (auxDef_4167 (g 0 0) (g 0 1) (e + j)) (aux_le_lem_10155 ha (Nat.le_add_right e j))
  refine (inf_le_inf_right _ (aux_le_lem_6417 hg j)).trans ((sup_inf_assoc_of_le _ low).trans_le (sup_le le_rfl ?_))
  rcases e with _ | d
  · rw [aux_eq_lem_13290 (a 0) ⊥, AuxStruct26.Sub.eq_of_matrix_lem_14, bot_inf_eq]
    exact bot_le
  rintro _ ⟨⟨f, hf, rfl⟩, f₁, hf₁, e₁⟩
  have deg := AuxNs1672.poly_le_of_matrix_lem_3 g 1
  have aux_sym_2076 := AuxNs1672.poly_le_of_matrix_lem_2 g 0
  have aux_sym_3360 := AuxNs1672.poly_le_of_matrix_lem_2 g 1
  obtain ⟨f₂, -, rfl⟩ : f ∈ ((⊤ : M.Sub _).map (auxDef_4167 (g 0 0) (g 0 1) d)).1 := by
    have := aux_le_lem_4093 (M := M) hg (e := d) (j + 1)
    rw [show d + (j + 1) = d + 1 + j by omega] at this
    exact this (iff_of_matrix_lem.2 ⟨f₁, aux_lem_554 _, e₁⟩)
  have comm : polyMatrixCoeffDef_3 (polyMatrixDef_9 g 1 ^ (j + 1)) (d + 1) (d + 1 + j + 1) * auxDef_4167 (g 0 0) (g 0 1) d =
      auxDef_4167 (g 0 0) (g 0 1) (d + 1 + j) * polyMatrixCoeffDef_3 (polyMatrixDef_9 g 1 ^ (j + 1)) d (d + 1 + j) := by
    rw [aux_sym_1805, aux_sym_1805, eq_of_poly_lem_68 _ (by have := poly_le_lem_183 (g 0 0) (g 0 1); omega),
      eq_of_poly_lem_68 _ (by have := deg (j + 1); omega), mul_comm]
  rw [aux_sym_2966, comm, ← aux_sym_2966] at e₁ ⊢
  have e₂ : f₁ = aux_sym_47 M.W (polyMatrixCoeffDef_3 (polyMatrixDef_9 g 1 ^ (j + 1)) d (d + 1 + j)) f₂ :=
    sub_eq_zero.1 (aux_sym_334.1 ((AuxNs1519.aux_eq_lem_16261 hl _).le (iff_of_matrix_lem.2 (aux_sym_334.2 (by rw [map_sub, e₁, sub_self])))))
  have hf₂ : f₂ ∈ (a d).1 := ((sat.pow (j + 1)).comap_eq d _ (by omega)).le (iff_of_matrix_lem.2 (e₂ ▸ hf₁))
  refine ⟨_, ?_, rfl⟩
  rw [pow_succ, ← eq_of_poly_lem_68 _ (e' := d + 1) (by omega), ← aux_sym_2966]
  exact aux_le_lem_10551 (by have := deg j; omega) ⟨_, (sat.comap_eq d _ rfl).ge hf₂, rfl⟩
end Pair

end AuxNs2650
end aux_sym_10033
end aux_sym_4249
