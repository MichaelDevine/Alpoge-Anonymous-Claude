module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs740PolyCoeffEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart18
public import Proofs.MatrixLinear.MatrixLinearOneNsCoeffEq6

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CombinatoricsGraphPolyNs2.CombinatoricsGraphPolyNs

open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial
open PlacedTensorLiouville.MatrixLinearNs110 hiding X

section Poly

def mvpoly_poly_eq_lem_4 (i : ℕ) (f : ℚ[X]) : ℚ[X] := ∑ r : Fin i, C (f.coeff r) * X ^ (r : ℕ)

theorem coeff_eq_lem_68 (i : ℕ) (f : ℚ[X]) (d : ℕ) : (mvpoly_poly_eq_lem_4 i f).coeff d = if d < i then f.coeff d else 0 := by
  simp only [mvpoly_poly_eq_lem_4, finset_sum_coeff, coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨d, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h'
      exact hb (Fin.ext h'.symm)
    · simp
  · refine Finset.sum_eq_zero fun r _ => ?_
    rw [if_neg]
    intro h'
    exact h (h' ▸ r.isLt)

theorem deg_nat_deg_le_lem_2 (i : ℕ) (f : ℚ[X]) : (mvpoly_poly_eq_lem_4 i f).degree < i := degree_sum_fin_lt _

theorem nat_deg_le_lem_266 (i : ℕ) (f : ℚ[X]) : (mvpoly_poly_eq_lem_4 i f).natDegree ≤ i - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro r _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := r.isLt; omega)

theorem coeff_dvd_lem_12 (i : ℕ) (f : ℚ[X]) : X ^ i ∣ f - mvpoly_poly_eq_lem_4 i f := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [coeff_sub, coeff_eq_lem_68, if_pos hd, sub_self]

theorem combinatorics_graph_dvd_lem_8 {i : ℕ} {g : ℚ[X]} (a : ℚ) (h : X ^ i ∣ g) :
    (X - C a) ^ i ∣ g.comp (X - C a) := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t.comp (X - C a), by rw [mul_comp, X_pow_comp]⟩

theorem combinatorics_graph_dvd_of_coeff_lem {i : ℕ} (a : ℚ) (P q : ℚ[X])
    (hq : ∀ j < i, (q * P.comp (X + C a) ^ i).coeff j = if j = 0 then 1 else 0) (c : ℕ) :
    (X - C a) ^ i ∣ (mvpoly_poly_eq_lem_4 i (q * mvpoly_poly_eq_lem_4 i ((X + C a) ^ c))).comp (X - C a) * P ^ i - X ^ c := by
  have h1 : X ^ i ∣ q * P.comp (X + C a) ^ i - 1 := by
    rw [X_pow_dvd_iff]
    intro d hd
    rw [coeff_sub, hq d hd, coeff_one]
    simp
  have h2 := coeff_dvd_lem_12 i (q * mvpoly_poly_eq_lem_4 i ((X + C a) ^ c))
  have h3 := coeff_dvd_lem_12 i ((X + C a) ^ c)
  have h4 : X ^ i ∣ mvpoly_poly_eq_lem_4 i (q * mvpoly_poly_eq_lem_4 i ((X + C a) ^ c)) * P.comp (X + C a) ^ i - (X + C a) ^ c := by
    have e : mvpoly_poly_eq_lem_4 i (q * mvpoly_poly_eq_lem_4 i ((X + C a) ^ c)) * P.comp (X + C a) ^ i - (X + C a) ^ c =
        mvpoly_poly_eq_lem_4 i ((X + C a) ^ c) * (q * P.comp (X + C a) ^ i - 1) - ((X + C a) ^ c - mvpoly_poly_eq_lem_4 i ((X + C a) ^ c))
          - (q * mvpoly_poly_eq_lem_4 i ((X + C a) ^ c) - mvpoly_poly_eq_lem_4 i (q * mvpoly_poly_eq_lem_4 i ((X + C a) ^ c))) * P.comp (X + C a) ^ i := by
      ring
    rw [e]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right h1 _) h3) (dvd_mul_of_dvd_left h2 _)
  have h5 := combinatorics_graph_dvd_lem_8 a h4
  have e2 : (X + C a).comp (X - C a) = X := by simp
  simpa only [sub_comp, mul_comp, pow_comp, comp_assoc, e2, comp_X] using h5

theorem sum_prod_mem_of_inj_coeff_lem_2 {k : ℕ} (a : Fin k → ℚ) (ha : Function.Injective a) {s i : ℕ} (q : Fin k → ℚ[X])
    (hq : ∀ v, ∀ j < i, (q v * (∏ w ∈ Finset.univ.erase v, (X - C (a w))).comp (X + C (a v)) ^ i).coeff j
      = if j = 0 then 1 else 0) (c : ℕ) :
    (∏ w, (X - C (a w))) ^ (s + i) ∣ ∑ v, (X - C (a v)) ^ s *
        (mvpoly_poly_eq_lem_4 i (q v * mvpoly_poly_eq_lem_4 i ((X + C (a v)) ^ c))).comp (X - C (a v)) *
        (∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ (s + i) - (∏ w, (X - C (a w))) ^ s * X ^ c := by
  have hL : (∏ w, (X - C (a w))) ^ (s + i) = ∏ w, (X - C (a w)) ^ (s + i) :=
    (Finset.prod_pow _ _ _).symm
  rw [hL]
  refine Finset.prod_dvd_of_coprime (fun x _ y _ hxy => ((pairwise_coprime_X_sub_C ha) hxy).pow)
    fun v _ => ?_
  obtain ⟨t, ht⟩ := combinatorics_graph_dvd_of_coeff_lem (a v) (∏ w ∈ Finset.univ.erase v, (X - C (a w))) (q v) (hq v) c
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), add_sub_right_comm]
  refine dvd_add ⟨(∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ s * t, ?_⟩
    (Finset.dvd_sum fun w hw => ?_)
  · rw [← Finset.mul_prod_erase Finset.univ (fun w => X - C (a w)) (Finset.mem_univ v)]
    rw [mul_pow, pow_add, pow_add]
    linear_combination ((X - C (a v)) ^ s * (∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ s) * ht
  · apply Dvd.dvd.mul_left
    apply pow_dvd_pow_of_dvd
    exact Finset.dvd_prod_of_mem (fun w' => X - C (a w'))
      (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hw).symm, Finset.mem_univ v⟩)

theorem sum_prod_mem_of_inj_coeff_lem {k : ℕ} (hk : 0 < k) (a : Fin k → ℚ) (ha : Function.Injective a) {s i : ℕ}
    (hsi : 0 < s + i) (q : Fin k → ℚ[X])
    (hq : ∀ v, ∀ j < i, (q v * (∏ w ∈ Finset.univ.erase v, (X - C (a w))).comp (X + C (a v)) ^ i).coeff j
      = if j = 0 then 1 else 0) (c : ℕ) :
    ∑ v, (X - C (a v)) ^ s * (mvpoly_poly_eq_lem_4 i (q v * mvpoly_poly_eq_lem_4 i ((X + C (a v)) ^ c))).comp (X - C (a v)) *
        (∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ (s + i) =
      ((∏ w, (X - C (a w))) ^ s * X ^ c) %ₘ (∏ w, (X - C (a w))) ^ (s + i) := by
  have hm : (∏ w, (X - C (a w))).Monic := monic_prod_of_monic _ _ fun w _ => monic_X_sub_C (a w)
  have h_step_hyp_18768 : ((∏ w, (X - C (a w))) ^ (s + i)).Monic := hm.pow _
  rw [← modByMonic_eq_of_dvd_sub h_step_hyp_18768 (sum_prod_mem_of_inj_coeff_lem_2 a ha q hq c), (modByMonic_eq_self_iff h_step_hyp_18768).2]
  apply degree_lt_degree
  rw [hm.natDegree_pow, natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C (a w)]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one]
  have hb : ∀ v ∈ (Finset.univ : Finset (Fin k)), natDegree ((X - C (a v)) ^ s *
      (mvpoly_poly_eq_lem_4 i (q v * mvpoly_poly_eq_lem_4 i ((X + C (a v)) ^ c))).comp (X - C (a v)) *
      (∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ (s + i)) ≤ s + i - 1 + (s + i) * (k - 1) := by
    intro v _
    have e1 : ((X - C (a v)) ^ s).natDegree = s := by
      rw [(monic_X_sub_C (a v)).natDegree_pow, natDegree_X_sub_C, mul_one]
    have e2 : ((mvpoly_poly_eq_lem_4 i (q v * mvpoly_poly_eq_lem_4 i ((X + C (a v)) ^ c))).comp (X - C (a v))).natDegree ≤ i - 1 := by
      rw [natDegree_comp, natDegree_X_sub_C, mul_one]
      exact nat_deg_le_lem_266 _ _
    have matrix_linear_eq_lem_9940 : ((∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ (s + i)).natDegree = (s + i) * (k - 1) := by
      rw [(monic_prod_of_monic _ _ fun w _ => monic_X_sub_C (a w)).natDegree_pow,
        natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C (a w)]
      simp [natDegree_X_sub_C, Finset.card_erase_of_mem]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      simp [mvpoly_poly_eq_lem_4]
    · calc _ ≤ _ := natDegree_mul_le
        _ ≤ _ := add_le_add natDegree_mul_le le_rfl
        _ ≤ _ := by
          rw [e1, matrix_linear_eq_lem_9940]
          generalize (s + i) * (k - 1) = M at *
          omega
  refine (natDegree_sum_le_of_forall_le _ _ hb).trans_lt ?_
  show s + i - 1 + (s + i) * (k - 1) < (s + i) * k
  have h1 : (s + i) * k = (s + i) * (k - 1) + (s + i) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    ring
  rw [h1]
  generalize (s + i) * (k - 1) = M
  omega

theorem sum_eq_lem_1128 {p : ℚ[X]} {R : ℕ} (hp : p.degree < R) (r : ℚ[X]) :
    p.comp r = ∑ j : Fin R, C (p.coeff j) * r ^ (j : ℕ) := by
  conv_lhs => rw [← MatrixLinearOneNs.coeff_eq_of_deg_sum_lem_10 hp]
  simp only [sum_comp, mul_comp, C_comp, X_pow_comp]

theorem matrix_coeff_deg_lt_lem (s i : ℕ) (f : ℚ[X]) : (X ^ s * mvpoly_poly_eq_lem_4 i f).degree < ((s + i : ℕ) : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro d hd
  rw [coeff_X_pow_mul', coeff_eq_lem_68]
  split_ifs <;> first | rfl | omega

end Poly

theorem combinatorics_graph_eq_of_matrix_lem_10 {α β γ : Type} [Fintype β] (M : Matrix α β ℚ) (N : Matrix β γ ℚ)
    (x : α) (y : γ) : (M * N) x y = (M *ᵥ fun l => N l y) x := rfl

theorem coeff_eq_lem_844 (a : ℚ) (i e : ℕ) (l : Fin i) (c : Fin e) :
    (trunc ℚ i e * matrixDef_736 !![1, a; 0, 1] e) l c = ((X + C a) ^ (c : ℕ)).coeff l := by
  rw [Matrix.mul_apply]
  have hf : ∀ m : Fin e, matrixDef_736 !![1, a; 0, 1] e m c = ((X + C a) ^ (c : ℕ)).coeff m := by
    intro m
    simp [matrixDef_736, matrixMatrixDef_274]
  simp only [hf, trunc]
  by_cases hle : (l : ℕ) < e
  · rw [Finset.sum_eq_single ⟨l, hle⟩ (fun b _ hb => by rw [if_neg (fun h => hb (Fin.ext h.symm)), zero_mul])
      (by simp)]
    simp
  · rw [Finset.sum_eq_zero (fun b _ => by rw [if_neg (fun h : (l : ℕ) = b => hle (by rw [h]; exact b.isLt)), zero_mul])]
    rw [coeff_eq_zero_of_natDegree_lt]
    exact lt_of_le_of_lt (natDegree_pow_le_of_le _ (natDegree_X_add_C a).le) (by have := c.isLt; omega)

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

def polyMatrixCoeffDef_6 (q : Fin k → ℚ[X]) (i e : ℕ) : Matrix (Fin (2 * F.MatrixLinearNs1918) × Fin k) (Fin e) ℚ :=
  Matrix.of fun artinGaloisDef_1574 n => (matrixCoeffDef_6 ((Polynomial.X : ℚ[X]) ^ (2 * F.MatrixLinearNs1918 - i)) i (2 * F.MatrixLinearNs1918) *
    matrixCoeffDef_6 (q artinGaloisDef_1574.2) i i * matrixMatrixDef_86 (F.E.g artinGaloisDef_1574.2) i e) artinGaloisDef_1574.1 n

theorem coeff_eq_lem_56 (q : Fin k → ℚ[X]) (i e : ℕ) (j : Fin (2 * F.MatrixLinearNs1918)) (v : Fin k) (c : Fin e) :
    polyMatrixCoeffDef_6 F q i e (j, v) c =
      (X ^ (2 * F.MatrixLinearNs1918 - i) * mvpoly_poly_eq_lem_4 i (q v * mvpoly_poly_eq_lem_4 i ((X + C (F.node v : ℚ)) ^ (c : ℕ)))).coeff j := by
  have hg : F.E.g v = !![1, -(F.node v : ℚ); 0, 1] := by
    rw [F.E.cast v, F.prop_fld_1092 v]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [ArtinDedekindLSeries.CoreArithmeticNs1810.convexMeasureDef_306, matrixMatrixDef_262]
  have matrix_eq_zero_lem_168 : (fun l => matrixMatrixDef_86 (F.E.g v) i e l c) =
      MatrixLinearOneNs.coeff_eq_lem_6 i (mvpoly_poly_eq_lem_4 i ((X + C (F.node v : ℚ)) ^ (c : ℕ))) := by
    funext l
    rw [hg, AnalyticZeroFree.convex_measure_eq_lem_4320, coeff_eq_lem_844]
    simp only [MatrixLinearOneNs.coeff_eq_lem_6, coeff_eq_lem_68, if_pos l.isLt]
  have hcol : (fun l => (matrixCoeffDef_6 (q v) i i * matrixMatrixDef_86 (F.E.g v) i e) l c) =
      MatrixLinearOneNs.coeff_eq_lem_6 i (mvpoly_poly_eq_lem_4 i (q v * mvpoly_poly_eq_lem_4 i ((X + C (F.node v : ℚ)) ^ (c : ℕ)))) := by
    funext l
    rw [combinatorics_graph_eq_of_matrix_lem_10, matrix_eq_zero_lem_168, MatrixLinearOneNs.polynomial_rings_eq_of_deg_lem_8 _ (deg_nat_deg_le_lem_2 _ _)]
    simp only [MatrixLinearOneNs.coeff_eq_lem_6, coeff_eq_lem_68, if_pos l.isLt]
  unfold polyMatrixCoeffDef_6
  rw [Matrix.of_apply, Matrix.mul_assoc, combinatorics_graph_eq_of_matrix_lem_10, hcol,
    MatrixLinearOneNs.polynomial_rings_eq_of_deg_lem_8 _ (deg_nat_deg_le_lem_2 _ _)]
  rfl

theorem combinatorics_graph_eq_of_poly_coeff_lem {i : ℕ} (hi : i ≤ 2 * F.MatrixLinearNs1918) (q : Fin k → ℚ[X])
    (hq : ∀ v, ∀ j < i, (q v * ((F.polyProdDef_6 v).map (Int.castRingHom ℚ)).comp
      (Polynomial.X + Polynomial.C (F.node v : ℚ)) ^ i).coeff j = if j = 0 then 1 else 0) (e : ℕ) :
    matrixMatrixDef_262 ℚ (lift F (2 * F.MatrixLinearNs1918 - i) e) = matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * polyMatrixCoeffDef_6 F q i e := by
  obtain ⟨a, h_step_hyp_7092⟩ : ∃ a : Fin k → ℚ, a = fun v => (F.node v : ℚ) := ⟨_, rfl⟩
  have hav : ∀ v, (F.node v : ℚ) = a v := fun v => by rw [h_step_hyp_7092]
  have ha : Function.Injective a := by
    intro x y h
    rw [← hav, ← hav] at h
    exact F.inj (by exact_mod_cast h)
  have h_step_hyp_25606 : ∀ v, (F.polyProdDef_6 v).map (Int.castRingHom ℚ) = ∏ w ∈ Finset.univ.erase v, (X - C (a w)) := by
    intro v
    simp only [WittSubspaceNs1028.polyProdDef_6, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, Int.coe_castRingHom, hav]
  have hPi : F.polyProdDef_4.map (Int.castRingHom ℚ) = ∏ w, (X - C (a w)) := by
    simp only [WittSubspaceNs1028.polyProdDef_4, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, Int.coe_castRingHom, hav]
  obtain ⟨s, hs⟩ : ∃ s, 2 * F.MatrixLinearNs1918 = s + i := ⟨2 * F.MatrixLinearNs1918 - i, by omega⟩
  have hsub : 2 * F.MatrixLinearNs1918 - i = s := by omega
  have hk : 0 < k := by have := F.two_le; omega
  have hsi : 0 < s + i := by have := F.prop_fld_2390; omega
  have hq' : ∀ v, ∀ j < i, (q v * (∏ w ∈ Finset.univ.erase v, (X - C (a w))).comp (X + C (a v)) ^ i).coeff j
      = if j = 0 then 1 else 0 := by
    intro v j hj
    rw [← h_step_hyp_25606, ← hav]
    exact hq v j hj
  have h_step_hyp_18768 : (F.polyProdDef_4 ^ (2 * F.MatrixLinearNs1918)).Monic :=
    (monic_prod_of_monic _ _ fun w _ => monic_X_sub_C _).pow _
  have h_step_hyp_1450 : ∀ (n : Fin (k * (2 * F.MatrixLinearNs1918))) (j : Fin (2 * F.MatrixLinearNs1918)) (v : Fin k), matrixMatrixDef_262 ℚ F.MatrixLinearNs16 n (j, v) =
      ((X - C (a v)) ^ (j : ℕ) * (∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ (s + i)).coeff n := by
    intro n j v
    have hm : ((X - C (F.node v)) ^ (j : ℕ) * F.polyProdDef_6 v ^ (2 * F.MatrixLinearNs1918)).map (Int.castRingHom ℚ) =
        (X - C (a v)) ^ (j : ℕ) * (∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ (s + i) := by
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, h_step_hyp_25606, Polynomial.map_sub, map_X,
        map_C, ← hs, eq_intCast, hav]
    rw [← hm, coeff_map]
    rfl
  ext n c
  have hL : matrixMatrixDef_262 ℚ (lift F (2 * F.MatrixLinearNs1918 - i) e) n c =
      (((∏ w, (X - C (a w))) ^ s * X ^ (c : ℕ)) %ₘ (∏ w, (X - C (a w))) ^ (s + i)).coeff n := by
    have hm : ((F.polyProdDef_4 ^ s * X ^ (c : ℕ)) %ₘ F.polyProdDef_4 ^ (2 * F.MatrixLinearNs1918)).map (Int.castRingHom ℚ) =
        ((∏ w, (X - C (a w))) ^ s * X ^ (c : ℕ)) %ₘ (∏ w, (X - C (a w))) ^ (s + i) := by
      rw [map_modByMonic _ h_step_hyp_18768, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow,
        Polynomial.map_pow, map_X, hPi, hs]
    rw [← hm, coeff_map, ← hsub]
    rfl
  rw [hL, ← sum_prod_mem_of_inj_coeff_lem hk a ha hsi q hq' (c : ℕ), Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm,
    finset_sum_coeff]
  refine Finset.sum_congr rfl fun v _ => ?_
  have IsPolyCoeffNatDegLePred6 := matrix_coeff_deg_lt_lem s i (q v * mvpoly_poly_eq_lem_4 i ((X + C (a v)) ^ (c : ℕ)))
  rw [← hs] at IsPolyCoeffNatDegLePred6
  have hc := sum_eq_lem_1128 IsPolyCoeffNatDegLePred6 (X - C (a v))
  rw [mul_comp, X_pow_comp] at hc
  rw [hc, Finset.sum_mul, finset_sum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h_step_hyp_1450, coeff_eq_lem_56, hav, hsub, mul_assoc, coeff_C_mul, mul_comm]

end ArtinDedekindLSeries.CoreArithmeticNs1810.CombinatoricsGraphPolyNs2.CombinatoricsGraphPolyNs
