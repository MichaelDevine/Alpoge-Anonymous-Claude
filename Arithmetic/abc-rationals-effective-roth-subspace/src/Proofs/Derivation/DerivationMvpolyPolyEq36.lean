import Proofs.WittVector.WittDerivationMvpoly11
import Proofs.WittVector.WittNumberFieldDerivation2

noncomputable section

namespace aux_sym_4781.AuxNs6255

open Polynomial aux_sym_4249 aux_sym_5167 aux_sym_5167.D aux_sym_4249.AuxNs4096.aux_sym_9450

section
variable {K : Type} [Field K]

theorem eq_of_mvpoly_eval_lem_5 [Infinite K] {σ : Type} {F F' : MvPolynomial σ K} (i : σ)
    (h : ∀ ξ : σ → K, ξ i ≠ 0 → MvPolynomial.eval ξ F = MvPolynomial.eval ξ F') :
    F = F' := by
  refine mul_left_cancel₀ (MvPolynomial.X_ne_zero i) (MvPolynomial.funext fun ξ => ?_)
  by_cases hξ : ξ i = 0
  · simp [hξ]
  · simp [h ξ hξ]

private theorem mvpoly_eval_eq_lem_29 {σ : Type} {w : σ → ℕ} {n : ℕ} {F : MvPolynomial σ K}
    (hF : F.IsWeightedHomogeneous w n) (c : K) (x : σ → K) :
    MvPolynomial.eval (fun i => c ^ w i * x i) F = c ^ n * MvPolynomial.eval x F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hc : (m.prod fun i e => (c ^ w i) ^ e) = c ^ n := by
    rw [← hF (MvPolynomial.mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.prod,
      Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, smul_eq_mul, mul_comm]
  simp only [MvPolynomial.eval_monomial, mul_pow, Finsupp.prod_mul, hc]
  ring

theorem mvpoly_eval_of_poly_lem {a e : ℕ} {u : K[X][X]} (hu : aux_sym_5568 a e u) (ξ : Fin 3 × Fin 2 → K)
    (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (mvpolySumDef_27 a e u) =
      ξ (0, 0) ^ e * polyEvalDef_24 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  rw [polyEvalDef_24, eval_eq_sum (p := u), sum_def, eval_finsetSum, mvpolySumDef_27, sum_def, map_sum,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [sum_def, map_sum, eval_mul, eval_pow, eval_C, eval_eq_sum (p := u.coeff i), sum_def,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 := hu i (mem_support_iff.mp hi)
  have h2 := le_natDegree_of_mem_supp j hj
  obtain ⟨m, rfl⟩ : ∃ m, e = m + j + a * i := ⟨e - j - a * i, by omega⟩
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    show m + j + a * i - j - a * i = m by omega]
  rw [div_pow, div_pow, ← pow_mul, pow_add, pow_add]
  have := pow_ne_zero j h0
  have := pow_ne_zero (a * i) h0
  field_simp

theorem of_poly_lem_237 {a e : ℕ} (p : ℕ) {u : K[X][X]} (hu : aux_sym_5568 a e u) :
    (mvpolySumDef_27 a e u).IsWeightedHomogeneous (aux_sym_9031 a p) e := by
  rw [mvpolySumDef_27, sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have h1 := hu i (mem_support_iff.mp hi)
  have h2 := le_natDegree_of_mem_supp j hj
  have hX (v : Fin 3 × Fin 2) (k : ℕ) :=
    (MvPolynomial.isWeightedHomogeneous_X K (aux_sym_9031 a p) v).pow k
  convert (((MvPolynomial.isWeightedHomogeneous_C (aux_sym_9031 a p) ((u.coeff i).coeff j)).mul
    (hX (0, 0) (e - j - a * i))).mul (hX (2, 0) j)).mul (hX (1, 0) i) using 1
  simp only [aux_sym_9031, aux_sym_9140]
  simp
  have := Nat.mul_comm i a
  omega

theorem mvpoly_of_poly_lem_3 {a e : ℕ} {n : ℤ} {u : K[X][X]} (hu : aux_sym_5568 a n u) (m : ℕ) (hm : n + m ≤ e) :
    (MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) : mvpolyDef_105 K) ^ m ∣ mvpolySumDef_27 a e u := by
  rw [mvpolySumDef_27, sum_def]
  refine Finset.dvd_sum fun i hi => ?_
  rw [sum_def]
  refine Finset.dvd_sum fun j hj => ?_
  have h1 := hu i (mem_support_iff.mp hi)
  have h2 := le_natDegree_of_mem_supp j hj
  exact ((Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _).mul_right _).mul_right _

private theorem mvpoly_eval_eq_lem_15 (F : MvPolynomial (Fin 3) K) (t0 s0 : K) :
    polyEvalDef_24 (mvpolyPolyAevalDef F) t0 s0 = MvPolynomial.eval ![1, s0, t0] F := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyAevalDef, polyEvalDef_24]
  | add f g hf hg => simp only [mvpolyPolyAevalDef, map_add, polyEvalDef_24, eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [mvpolyPolyAevalDef, map_mul, polyEvalDef_24, eval_mul, MvPolynomial.aeval_X,
        MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

private theorem mvpoly_eval_eq_lem_17 (c : AuxStruct153 K) (t0 : K) :
    (mvpolyPolyAevalDef_6 c).eval t0 = MvPolynomial.eval ![1, t0] c := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyAevalDef_6]
  | add f g hf hg => simp only [mvpolyPolyAevalDef_6, map_add, eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [mvpolyPolyAevalDef_6, map_mul, eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

private theorem mvpoly_eq_lem_63 (c : AuxStruct153 K) : mvpolyPolyAevalDef_6 (MvPolynomial.pderiv 1 c) = derivative
    (mvpolyPolyAevalDef_6 c) := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyAevalDef_6]
  | add f g hf hg => simp only [mvpolyPolyAevalDef_6, map_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [mvpolyPolyAevalDef_6, map_mul, Derivation.leibniz, MvPolynomial.aeval_X, derivative_mul,
      smul_eq_mul, map_add] at *
    rw [hf]
    fin_cases i
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]
      ring

private theorem aux_sym_4573 (u : K[X][X]) (n : ℕ) : (polySumDef_37 u).coeff n = derivative (u.coeff n) := by
  rw [polySumDef_37, sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem mvpoly_coeff_eq_lem_26 (i : Fin 2) (G : (AuxStruct153 K)[X]) (n : ℕ) :
    (aux_sym_3308 i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  rw [aux_sym_5167.D.aux_sym_3308, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

theorem aux_eq_lem_2677 (G : (AuxStruct153 K)[X]) : AuxNs6255.aux_sym_3584 (aux_sym_3308 1 G) = polySumDef_37 (AuxNs6255.aux_sym_3584 G) := by
  ext1 n
  rw [aux_sym_4573, AuxNs6255.aux_sym_3584, AuxNs6255.aux_sym_3584, coeff_map, coeff_map,
      mvpoly_coeff_eq_lem_26]
  exact mvpoly_eq_lem_63 _

theorem aux_eq_lem_14610 (G : (AuxStruct153 K)[X]) : AuxNs6255.aux_sym_3584 (derivative G) = derivative
    (AuxNs6255.aux_sym_3584 G) :=
  (derivative_map G _).symm

private theorem aux_lem_9765 {a d : ℕ} {c : AuxStruct153 K} (hc : c.IsHomogeneous d) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] c).IsWeightedHomogeneous (aux_sym_9140 a) d := by
  conv_lhs => rw [c.as_sum]
  rw [map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
  rw [MvPolynomial.rename_monomial]
  refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← hc (MvPolynomial.mem_support_iff.mp hs), Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun (i : Fin 3) (k : ℕ) => k • aux_sym_9140 a i)
      (fun _ => zero_smul ℕ _) (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun j _ => ?_
  fin_cases j <;> simp [aux_sym_9140]

def AuxNs2396 (a w : ℕ) (H : (AuxStruct153 K)[X]) : Prop :=
  (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) ∧ ∀ i, w < a * i → H.coeff i = 0

private theorem AuxNs2396.aux_le_lem_5949 {a w : ℕ} {H : (AuxStruct153 K)[X]} (hH : AuxNs2396 a w H)
    {i : ℕ} (hi : i ∈ H.support) : a * i ≤ w :=
  not_lt.mp fun h => mem_support_iff.mp hi (hH.2 i h)

theorem aux_lem_642 {a w : ℕ} {H : (AuxStruct153 K)[X]} (hH : AuxNs2396 a w H) :
    (mvpolyEvalDef_25 H).IsWeightedHomogeneous (aux_sym_9140 a) w := by
  rw [mvpolyEvalDef_25, eval₂_eq_sum, sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hle := hH.aux_le_lem_5949 hi
  convert (aux_lem_9765 (a := a) (hH.1 i)).mul
    ((MvPolynomial.isWeightedHomogeneous_X K (aux_sym_9140 a) (1 : Fin 3)).pow i) using 1
  simp [aux_sym_9140]
  have := Nat.mul_comm i a
  omega

theorem mvpoly_eval_lem_13 {a w : ℕ} {H : (AuxStruct153 K)[X]} (hH : AuxNs2396 a w H)
    (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (aux_decl_236 K (mvpolyEvalDef_25 H)) =
      ξ (0, 0) ^ w * polyEvalDef_24 (AuxNs6255.aux_sym_3584 H) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^
          a) := by
  rw [aux_decl_236, MvPolynomial.eval_rename, mvpolyEvalDef_25, hom_eval₂, eval₂_eq_sum, sum_def,
      polyEvalDef_24, AuxNs6255.aux_sym_3584,
    eval_map, eval₂_eq_sum, sum_def, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle := hH.aux_le_lem_5949 hi
  have aux_sym_2202 : (fun j : Fin 2 => ξ (0, 0) ^ (1 : Fin 2 → ℕ) j * ![1, ξ (2, 0) / ξ (0, 0)] j) =
      ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  have aux_sym_9897 := mvpoly_eval_eq_lem_29 (hH.1 i) (ξ (0, 0)) ![1, ξ (2, 0) / ξ (0, 0)]
  rw [aux_sym_2202] at aux_sym_9897
  have hcomp : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) =
      ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> rfl
  have hd := mvpoly_eval_eq_lem_17 (H.coeff i) (ξ (2, 0) / ξ (0, 0))
  rw [mvpolyPolyAevalDef_6] at hd
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    MvPolynomial.eval_rename, MvPolynomial.eval_X, eval_mul, eval_pow, eval_C] at *
  rw [hcomp, aux_sym_9897, hd]
  obtain ⟨m, rfl⟩ : ∃ m, w = m + a * i := ⟨w - a * i, by omega⟩
  rw [Nat.add_sub_cancel, div_pow, ← pow_mul, pow_add]
  have := pow_ne_zero (a * i) h0
  field_simp

theorem AuxNs2396.aux_lem_224 {a w : ℕ} {H : (AuxStruct153 K)[X]} (hH : AuxNs2396 a w H) :
    AuxNs2396 a (w - a) (derivative H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [coeff_derivative]
    have h1 := (hH.1 (i + 1)).mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : K) + 1))
    rw [add_zero, show w - a * (i + 1) = w - a - a * i by rw [Nat.mul_succ]; omega] at h1
    simpa using h1
  · rw [coeff_derivative, hH.2 (i + 1) (by rw [Nat.mul_succ]; omega), zero_mul]

theorem AuxNs2396.aux_lem_27431 {a w : ℕ} {H : (AuxStruct153 K)[X]} (hH : AuxNs2396 a w H) :
    AuxNs2396 a (w - 1) (aux_sym_3308 1 H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [mvpoly_coeff_eq_lem_26, show w - 1 - a * i = w - a * i - 1 by omega]
    exact (hH.1 i).pderiv
  · rw [mvpoly_coeff_eq_lem_26]
    rcases Nat.lt_or_ge w (a * i) with h | h
    · rw [hH.2 i h, map_zero]
    · have h0 : (H.coeff i).IsHomogeneous 0 := by simpa [show w - a * i = 0 by omega] using hH.1 i
      by_cases hc : H.coeff i = 0
      · rw [hc, map_zero]
      · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (h0.totalDegree hc),
          MvPolynomial.pderiv_C]

private theorem aux_eq_lem_566 (G H : (AuxStruct153 K)[X]) : mvpolyEvalDef_25 (G + H) = mvpolyEvalDef_25 G +
    mvpolyEvalDef_25 H :=
  eval₂_add _ _

theorem mvpoly_eq_lem_160 (H : (AuxStruct153 K)[X]) :
    MvPolynomial.pderiv (1 : Fin 3) (mvpolyEvalDef_25 H) = mvpolyEvalDef_25 (derivative H) := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq => rw [derivative_add, aux_eq_lem_566, aux_eq_lem_566, map_add, hp, hq]
  | monomial n c =>
    have hr : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0 := by
      induction c using MvPolynomial.induction_on with
      | C k => simp
      | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
      | mul_X f j hf =>
        rw [map_mul, Derivation.leibniz, hf, MvPolynomial.rename_X]
        fin_cases j <;> simp [MvPolynomial.pderiv_X]
    simp only [mvpolyEvalDef_25, eval₂_monomial, derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, hr, MvPolynomial.pderiv_X_self, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul]
    ring

theorem mvpoly_eq_lem_142 (H : (AuxStruct153 K)[X]) :
    MvPolynomial.pderiv (2 : Fin 3) (mvpolyEvalDef_25 H) = mvpolyEvalDef_25 (aux_sym_3308 1 H) := by
  have hinj : Function.Injective ![(0 : Fin 3), 2] := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all
  induction H using Polynomial.induction_on' with
  | add p q hp hq =>
    have aux_sym_1264 : aux_sym_3308 1 (p + q) = aux_sym_3308 1 p + aux_sym_3308 1 q := by
      ext1 n
      simp only [mvpoly_coeff_eq_lem_26, coeff_add, map_add]
    rw [aux_sym_1264, aux_eq_lem_566, aux_eq_lem_566, map_add, hp, hq]
  | monomial n c =>
    have h_step_16576 : aux_sym_3308 1 (monomial n c) = monomial n (MvPolynomial.pderiv 1 c) := by
      ext1 m
      rw [mvpoly_coeff_eq_lem_26, coeff_monomial, coeff_monomial]
      split_ifs <;> simp
    have hr := MvPolynomial.pderiv_rename hinj (1 : Fin 2) c
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hr
    rw [h_step_16576]
    simp only [mvpolyEvalDef_25, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hr, MvPolynomial.pderiv_X, smul_eq_mul]
    simp
    ring

theorem mvpoly_eq_of_ring_hom_lem_25 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (mvpolyEvalDef_25 G) = mvpolyEvalDef_25 (G.map (MvPolynomial.map f)) := by
  rw [mvpolyEvalDef_25, mvpolyEvalDef_25, hom_eval₂, eval₂_map, MvPolynomial.map_X]
  congr 1
  exact RingHom.ext fun c => by simp [MvPolynomial.map_rename]

theorem mvpoly_lem_131 {p : ℕ} [Fact p.Prime] [CharP K p] {a e : ℕ} {W : MvPolynomial (Fin 3) K}
    (C0 : MvPolynomial (Fin 3) K) (hW : W.IsWeightedHomogeneous (aux_sym_9140 a) e) :
    MvPolynomial.X (0, 0) ^ p *
        (∑ j, aux_decl_236 K (MvPolynomial.pderiv j W ^ p) * MvPolynomial.X (j, 1) + aux_decl_236 K C0) -
      aux_decl_236 K (MvPolynomial.pderiv 1 W) ^ p * mvpolyDef_253 p a - aux_decl_236 K (MvPolynomial.pderiv 2
          W) ^ p * mvpolyDef_328 p -
      MvPolynomial.X (0, 0) ^ p * aux_decl_236 K C0 = (e : mvpolyDef_105 K) * MvPolynomial.X (0, 1) *
          aux_decl_236 K W ^ p := by
  have aux_sym_1276 (n : ℕ) : (n : mvpolyDef_105 K) ^ p = n := by rw [← frobenius_def, map_natCast]
  have hE := congrArg (aux_decl_236 K) hW.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_three, aux_sym_9140, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, nsmul_eq_mul, map_add,
    map_mul, map_natCast, aux_decl_236, MvPolynomial.rename_X] at hE
  have hP := congrArg (· ^ p) hE
  simp only [add_pow_char, mul_pow, aux_sym_1276] at hP
  simp only [map_pow, Fin.sum_univ_three, mvpolyDef_253, mvpolyDef_328, aux_decl_236]
  linear_combination MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * hP

theorem aux_eq_lem_16108 (u v : K[X][X]) (t0 s0 : K) :
    polyEvalDef_24 (u - v) t0 s0 = polyEvalDef_24 u t0 s0 - polyEvalDef_24 v t0 s0 := by
  simp [polyEvalDef_24]

theorem aux_eq_lem_3116 (u v : K[X][X]) (t0 s0 : K) :
    polyEvalDef_24 (u * v) t0 s0 = polyEvalDef_24 u t0 s0 * polyEvalDef_24 v t0 s0 := by
  simp [polyEvalDef_24]

theorem aux_eq_lem_3929 (u : K[X][X]) (n : ℕ) (t0 s0 : K) : polyEvalDef_24 (u ^ n) t0 s0 = polyEvalDef_24 u t0 s0 ^
    n := by
  simp [polyEvalDef_24]

theorem aux_eq_lem_7426 (h : K[X]) (t0 s0 : K) : polyEvalDef_24 (C h) t0 s0 = h.eval t0 := by
  simp [polyEvalDef_24]

theorem mvpoly_eval_lem_17 {a e : ℕ} {F : MvPolynomial (Fin 3) K}
    (hF : F.IsWeightedHomogeneous (aux_sym_9140 a) e) (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (aux_decl_236 K F) =
      ξ (0, 0) ^ e * polyEvalDef_24 (mvpolyPolyAevalDef F) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^
          a) := by
  have ha : ξ (0, 0) ^ a ≠ 0 := pow_ne_zero _ h0
  have aux_sym_2202 : (ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) = fun i =>
      ξ (0, 0) ^ aux_sym_9140 a i * ![1, ξ (1, 0) / ξ (0, 0) ^ a, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [aux_sym_9140, mul_div_cancel₀ _ h0, mul_div_cancel₀ _ ha]
  rw [mvpoly_eval_eq_lem_15, aux_decl_236, MvPolynomial.eval_rename, aux_sym_2202, mvpoly_eval_eq_lem_29 hF]

theorem mvpoly_eval_lem_19 {d : ℕ} {r : AuxStruct153 K} (hr : r.IsHomogeneous d)
    (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (aux_decl_236 K (MvPolynomial.rename ![(0 : Fin 3), 2] r)) =
      ξ (0, 0) ^ d * (mvpolyPolyAevalDef_6 r).eval (ξ (2, 0) / ξ (0, 0)) := by
  have aux_sym_2202 : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = fun i =>
      ξ (0, 0) ^ (1 : Fin 2 → ℕ) i * ![1, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  rw [aux_decl_236, MvPolynomial.eval_rename, MvPolynomial.eval_rename, mvpoly_eval_eq_lem_17, aux_sym_2202,
      mvpoly_eval_eq_lem_29 hr]

end

end aux_sym_4781.AuxNs6255
