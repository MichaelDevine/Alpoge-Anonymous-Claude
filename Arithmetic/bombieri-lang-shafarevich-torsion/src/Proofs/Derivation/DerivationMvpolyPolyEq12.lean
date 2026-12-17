import Proofs.WittVector.WittDerivationMvpoly6

noncomputable section
namespace aux_sym_5167.D
open Polynomial

section
variable {K : Type} [Field K]

theorem eq_of_mvpoly_eval_lem_5 [Infinite K] {σ : Type} {F F' : MvPolynomial σ K} (i : σ)
    (h : ∀ ξ : σ → K, ξ i ≠ 0 → MvPolynomial.eval ξ F = MvPolynomial.eval ξ F') : F = F' := by
  have hX : (MvPolynomial.X i : MvPolynomial σ K) * F = MvPolynomial.X i * F' := by
    apply MvPolynomial.funext
    intro ξ
    by_cases hξ : ξ i = 0
    · simp [hξ]
    · simp [h ξ hξ]
  exact mul_left_cancel₀ (MvPolynomial.X_ne_zero i) hX

theorem mvpoly_eval_eq_lem_29 {σ : Type} {w : σ → ℕ} {n : ℕ} {F : MvPolynomial σ K}
    (hF : F.IsWeightedHomogeneous w n) (c : K) (x : σ → K) :
    MvPolynomial.eval (fun i => c ^ w i * x i) F = c ^ n * MvPolynomial.eval x F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = n := hF (MvPolynomial.mem_support_iff.mp hm)
  have hc : (m.prod fun i e => (c ^ w i) ^ e) = c ^ Finsupp.weight w m := by
    rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, smul_eq_mul, mul_comm]
  rw [hw] at hc
  simp only [MvPolynomial.eval_monomial, mul_pow, Finsupp.prod_mul, hc]
  ring

theorem mvpoly_eval_of_poly_lem {a e : ℕ} {u : K[X][X]} (hu : aux_sym_7418 a e u) (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (mvpolyPolySumDef_6 a e u) =
      ξ (0, 0) ^ e * aux_sym_7609 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  rw [aux_sym_7609, Polynomial.eval_eq_sum (p := u), Polynomial.sum_def, Polynomial.eval_finset_sum, mvpolyPolySumDef_6, Polynomial.sum_def,
    map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Polynomial.sum_def, map_sum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_eq_sum (p := u.coeff i), Polynomial.sum_def, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle : j + a * i ≤ e := by
    have h1 := hu i (Polynomial.mem_support_iff.mp hi)
    have h2 := Polynomial.le_natDegree_of_mem_supp j hj
    omega
  obtain ⟨m, rfl⟩ : ∃ m, e = m + j + a * i := ⟨e - j - a * i, by omega⟩
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    show m + j + a * i - j - a * i = m by omega]
  rw [div_pow, div_pow, ← pow_mul, pow_add, pow_add]
  have hj' : ξ (0, 0) ^ j ≠ 0 := pow_ne_zero _ h0
  have hi' : ξ (0, 0) ^ (a * i) ≠ 0 := pow_ne_zero _ h0
  field_simp

theorem of_poly_lem_237 {a e : ℕ} (p : ℕ) {u : K[X][X]} (hu : aux_sym_7418 a e u) :
    (mvpolyPolySumDef_6 a e u).IsWeightedHomogeneous (aux_sym_2875 a p) e := by
  rw [mvpolyPolySumDef_6, Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have hle : j + a * i ≤ e := by
    have h1 := hu i (Polynomial.mem_support_iff.mp hi)
    have h2 := Polynomial.le_natDegree_of_mem_supp j hj
    omega
  have hx : ∀ (v : Fin 3 × Fin 2) (k : ℕ), ((MvPolynomial.X v : aux_sym_1455 K) ^ k).IsWeightedHomogeneous (aux_sym_2875 a p) (k * aux_sym_2875 a p v) :=
    fun v k => (MvPolynomial.isWeightedHomogeneous_X K (aux_sym_2875 a p) v).pow k
  have := (((MvPolynomial.isWeightedHomogeneous_C (aux_sym_2875 a p) (((u.coeff i).coeff j) : K)).mul
    (hx (0, 0) (e - j - a * i))).mul (hx (2, 0) j)).mul (hx (1, 0) i)
  convert this using 1
  simp [aux_sym_2875, aux_sym_9490]
  have := Nat.mul_comm i a
  omega

theorem mvpoly_of_poly_lem_3 {a e : ℕ} {n : ℤ} {u : K[X][X]} (hu : aux_sym_7418 a n u) (m : ℕ) (hm : n + m ≤ e) :
    (MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) : aux_sym_1455 K) ^ m ∣ mvpolyPolySumDef_6 a e u := by
  rw [mvpolyPolySumDef_6, Polynomial.sum_def]
  refine Finset.dvd_sum fun i hi => ?_
  rw [Polynomial.sum_def]
  refine Finset.dvd_sum fun j hj => ?_
  have h1 := hu i (Polynomial.mem_support_iff.mp hi)
  have h2 := Polynomial.le_natDegree_of_mem_supp j hj
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _) _) _

theorem mvpoly_eval_eq_lem_30 (F : MvPolynomial (Fin 3) K) (t0 s0 : K) :
    aux_sym_7609 (mvpolyPolyAevalDef_21 F) t0 s0 = MvPolynomial.eval ![1, s0, t0] F := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyAevalDef_21, aux_sym_7609]
  | add f g hf hg => simp only [mvpolyPolyAevalDef_21, map_add, aux_sym_7609, Polynomial.eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [mvpolyPolyAevalDef_21, map_mul, aux_sym_7609, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

private theorem mvpoly_eval_eq_lem_17 (c : AuxStruct153 K) (t0 : K) : (mvpolyPolyAevalDef_23 c).eval t0 = MvPolynomial.eval ![1, t0] c := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyAevalDef_23]
  | add f g hf hg => simp only [mvpolyPolyAevalDef_23, map_add, Polynomial.eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [mvpolyPolyAevalDef_23, map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

theorem mvpoly_eq_lem_63 (c : AuxStruct153 K) : mvpolyPolyAevalDef_23 (MvPolynomial.pderiv 1 c) = derivative (mvpolyPolyAevalDef_23 c) := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyAevalDef_23]
  | add f g hf hg => simp only [mvpolyPolyAevalDef_23, map_add, derivative_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [mvpolyPolyAevalDef_23, map_mul, Derivation.leibniz, MvPolynomial.aeval_X, derivative_mul, smul_eq_mul, map_add] at *
    rw [hf]
    fin_cases i <;> simp [MvPolynomial.pderiv_X] <;> ring

private theorem aux_sym_4573 (u : K[X][X]) (n : ℕ) : (aux_decl_179 u).coeff n = derivative (u.coeff n) := by
  rw [aux_decl_179, Polynomial.sum_def, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, derivative_zero]

private theorem mvpoly_coeff_eq_lem_25 (i : Fin 2) (G : (AuxStruct153 K)[X]) (n : ℕ) : (aux_sym_3308 i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  rw [aux_sym_3308, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, map_zero]

theorem aux_eq_lem_2677 (G : (AuxStruct153 K)[X]) : aux_sym_3706 (aux_sym_3308 1 G) = aux_decl_179 (aux_sym_3706 G) := by
  ext1 n
  rw [aux_sym_4573, aux_sym_3706, aux_sym_3706, Polynomial.coeff_map, Polynomial.coeff_map, mvpoly_coeff_eq_lem_25]
  exact mvpoly_eq_lem_63 _

theorem aux_eq_lem_14610 (G : (AuxStruct153 K)[X]) : aux_sym_3706 (derivative G) = derivative (aux_sym_3706 G) :=
  (Polynomial.derivative_map G _).symm

private theorem mvpoly_lem_2 {a d : ℕ} {c : AuxStruct153 K} (hc : c.IsHomogeneous d) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] c).IsWeightedHomogeneous (aux_sym_9490 a) d := by
  conv_lhs => rw [c.as_sum]
  rw [map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
  rw [MvPolynomial.rename_monomial]
  refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
  have hd : Finsupp.weight 1 s = d := hc (MvPolynomial.mem_support_iff.mp hs)
  rw [← hd, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index
    (h := fun (i : Fin 3) (k : ℕ) => k • aux_sym_9490 a i) (fun _ => zero_smul ℕ _) (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun j _ => ?_
  fin_cases j <;> simp [aux_sym_9490]

def AuxNs2396 (a w : ℕ) (H : (AuxStruct153 K)[X]) : Prop :=
  (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) ∧ ∀ i, w < a * i → H.coeff i = 0

theorem aux_lem_642 {a w : ℕ} {H : (AuxStruct153 K)[X]} (hH : AuxNs2396 a w H) :
    (mvpolyEvalDef_53 H).IsWeightedHomogeneous (aux_sym_9490 a) w := by
  rw [mvpolyEvalDef_53, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hle : a * i ≤ w := by
    by_contra h
    exact Polynomial.mem_support_iff.mp hi (hH.2 i (by omega))
  have := (mvpoly_lem_2 (a := a) (hH.1 i)).mul
    ((MvPolynomial.isWeightedHomogeneous_X K (aux_sym_9490 a) (1 : Fin 3)).pow i)
  convert this using 1
  simp [aux_sym_9490]
  have := Nat.mul_comm i a
  omega

theorem mvpoly_eval_lem_18 {a w : ℕ} {H : (AuxStruct153 K)[X]} (hH : AuxNs2396 a w H) (ξ : Fin 3 × Fin 2 → K)
    (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (mvpolyAlgHomDef_11 K (mvpolyEvalDef_53 H)) =
      ξ (0, 0) ^ w * aux_sym_7609 (aux_sym_3706 H) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  rw [mvpolyAlgHomDef_11, MvPolynomial.eval_rename, mvpolyEvalDef_53, Polynomial.hom_eval₂, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
    aux_sym_7609, aux_sym_3706, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.eval_finset_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : a * i ≤ w := by
    by_contra h
    exact Polynomial.mem_support_iff.mp hi (hH.2 i (by omega))
  have aux_sym_2202 : (fun j : Fin 2 => ξ (0, 0) ^ (1 : Fin 2 → ℕ) j * ![1, ξ (2, 0) / ξ (0, 0)] j) =
      ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  have aux_sym_9897 := mvpoly_eval_eq_lem_29 (hH.1 i) (ξ (0, 0)) ![1, ξ (2, 0) / ξ (0, 0)]
  rw [aux_sym_2202] at aux_sym_9897
  have hcomp : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> rfl
  have hd := mvpoly_eval_eq_lem_17 (H.coeff i) (ξ (2, 0) / ξ (0, 0))
  rw [mvpolyPolyAevalDef_23] at hd
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval_rename, MvPolynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, map_mul, map_pow] at *
  rw [hcomp, aux_sym_9897, hd]
  obtain ⟨m, rfl⟩ : ∃ m, w = m + a * i := ⟨w - a * i, by omega⟩
  rw [Nat.add_sub_cancel, div_pow, ← pow_mul, pow_add]
  have hi' : ξ (0, 0) ^ (a * i) ≠ 0 := pow_ne_zero _ h0
  field_simp

theorem AuxNs2396.aux_lem_224 {a w : ℕ} {H : (AuxStruct153 K)[X]} (hH : AuxNs2396 a w H) :
    AuxNs2396 a (w - a) (derivative H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [Polynomial.coeff_derivative]
    have h1 := (hH.1 (i + 1)).mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : K) + 1))
    rw [add_zero, show w - a * (i + 1) = w - a - a * i by rw [Nat.mul_succ]; omega] at h1
    simpa using h1
  · rw [Polynomial.coeff_derivative, hH.2 (i + 1) (by rw [Nat.mul_succ]; omega), zero_mul]

theorem AuxNs2396.aux_sym_3308 {a w : ℕ} {H : (AuxStruct153 K)[X]} (hH : AuxNs2396 a w H) : AuxNs2396 a (w - 1) (aux_sym_3308 1 H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [mvpoly_coeff_eq_lem_25]
    have h1 := (hH.1 i).pderiv (i := (1 : Fin 2))
    rwa [show w - a * i - 1 = w - 1 - a * i by omega] at h1
  · rw [mvpoly_coeff_eq_lem_25]
    rcases Nat.lt_or_ge w (a * i) with h | h
    · rw [hH.2 i h, map_zero]
    · have h0 : (H.coeff i).IsHomogeneous 0 := by
        have h1 := hH.1 i
        rwa [show w - a * i = 0 by omega] at h1
      by_cases hc : H.coeff i = 0
      · rw [hc, map_zero]
      · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (h0.totalDegree hc), MvPolynomial.pderiv_C]

theorem aux_eq_lem_566 (G H : (AuxStruct153 K)[X]) : mvpolyEvalDef_53 (G + H) = mvpolyEvalDef_53 G + mvpolyEvalDef_53 H := Polynomial.eval₂_add _ _

theorem mvpoly_eq_lem_160 (H : (AuxStruct153 K)[X]) :
    MvPolynomial.pderiv (1 : Fin 3) (mvpolyEvalDef_53 H) = mvpolyEvalDef_53 (derivative H) := by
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
    simp only [mvpolyEvalDef_53, Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, hr, MvPolynomial.pderiv_X_self, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul, smul_zero, add_zero]
    ring

theorem mvpoly_eq_lem_142 (H : (AuxStruct153 K)[X]) :
    MvPolynomial.pderiv (2 : Fin 3) (mvpolyEvalDef_53 H) = mvpolyEvalDef_53 (aux_sym_3308 1 H) := by
  have aux_sym_1264 : ∀ p q : (AuxStruct153 K)[X], aux_sym_3308 1 (p + q) = aux_sym_3308 1 p + aux_sym_3308 1 q := fun p q => by
    ext1 n
    simp only [mvpoly_coeff_eq_lem_25, Polynomial.coeff_add, map_add]
  have h_step_16576 : ∀ (n : ℕ) (c : AuxStruct153 K), aux_sym_3308 1 (monomial n c) = monomial n (MvPolynomial.pderiv 1 c) := fun n c => by
    ext1 m
    rw [mvpoly_coeff_eq_lem_25, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    split_ifs <;> simp
  have hinj : Function.Injective ![(0 : Fin 3), 2] := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all
  induction H using Polynomial.induction_on' with
  | add p q hp hq => rw [aux_sym_1264, aux_eq_lem_566, aux_eq_lem_566, map_add, hp, hq]
  | monomial n c =>
    have hr := MvPolynomial.pderiv_rename hinj (1 : Fin 2) c
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero] at hr
    rw [h_step_16576]
    simp only [mvpolyEvalDef_53, Polynomial.eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hr, MvPolynomial.pderiv_X, smul_eq_mul]
    simp [Pi.single_apply]
    ring

theorem mvpoly_eq_of_ring_hom_lem_25 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (mvpolyEvalDef_53 G) = mvpolyEvalDef_53 (G.map (MvPolynomial.map f)) := by
  rw [mvpolyEvalDef_53, mvpolyEvalDef_53, Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  exact RingHom.ext fun c => by simp [MvPolynomial.map_rename]

theorem mvpoly_lem_131 {p : ℕ} [Fact p.Prime] [CharP K p] {a e : ℕ} {W : MvPolynomial (Fin 3) K}
    (C0 : MvPolynomial (Fin 3) K) (hW : W.IsWeightedHomogeneous (aux_sym_9490 a) e) :
    MvPolynomial.X (0, 0) ^ p *
        (∑ j, mvpolyAlgHomDef_11 K (MvPolynomial.pderiv j W ^ p) * MvPolynomial.X (j, 1) + mvpolyAlgHomDef_11 K C0) -
      mvpolyAlgHomDef_11 K (MvPolynomial.pderiv 1 W) ^ p * mvpolyDef_297 p a - mvpolyAlgHomDef_11 K (MvPolynomial.pderiv 2 W) ^ p * AuxNs475 p -
      MvPolynomial.X (0, 0) ^ p * mvpolyAlgHomDef_11 K C0 = (e : aux_sym_1455 K) * MvPolynomial.X (0, 1) * mvpolyAlgHomDef_11 K W ^ p := by
  have aux_sym_1276 : ∀ n : ℕ, ((n : aux_sym_1455 K)) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  have h_step_4308 := hW.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_three, aux_sym_9490, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, one_smul, nsmul_eq_mul] at h_step_4308
  have hE := congrArg (mvpolyAlgHomDef_11 K) h_step_4308
  simp only [map_add, map_mul, map_natCast, mvpolyAlgHomDef_11, MvPolynomial.rename_X] at hE
  have hP := congrArg (· ^ p) hE
  simp only [add_pow_char, mul_pow, aux_sym_1276] at hP
  simp only [map_pow, Fin.sum_univ_three, mvpolyDef_297, AuxNs475, mvpolyAlgHomDef_11]
  linear_combination MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * hP

theorem eq_of_poly_lem_16 (u v : K[X][X]) (t0 s0 : K) : aux_sym_7609 (u - v) t0 s0 = aux_sym_7609 u t0 s0 - aux_sym_7609 v t0 s0 := by simp [aux_sym_7609]

theorem eq_of_poly_lem_236 (u v : K[X][X]) (t0 s0 : K) : aux_sym_7609 (u * v) t0 s0 = aux_sym_7609 u t0 s0 * aux_sym_7609 v t0 s0 := by simp [aux_sym_7609]

theorem eq_of_poly_lem_180 (u : K[X][X]) (n : ℕ) (t0 s0 : K) : aux_sym_7609 (u ^ n) t0 s0 = aux_sym_7609 u t0 s0 ^ n := by simp [aux_sym_7609]

theorem eval_eq_of_poly_lem_4 (h : K[X]) (t0 s0 : K) : aux_sym_7609 (C h) t0 s0 = h.eval t0 := by simp [aux_sym_7609]

theorem mvpoly_eval_lem_5 {a e : ℕ} {F : MvPolynomial (Fin 3) K}
    (hF : F.IsWeightedHomogeneous (aux_sym_9490 a) e) (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (mvpolyAlgHomDef_11 K F) =
      ξ (0, 0) ^ e * aux_sym_7609 (mvpolyPolyAevalDef_21 F) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  have ha : ξ (0, 0) ^ a ≠ 0 := pow_ne_zero _ h0
  have aux_sym_2202 : (ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) = fun i =>
      ξ (0, 0) ^ aux_sym_9490 a i * ![1, ξ (1, 0) / ξ (0, 0) ^ a, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [aux_sym_9490, mul_div_cancel₀ _ h0, mul_div_cancel₀ _ ha]
  rw [mvpoly_eval_eq_lem_30, mvpolyAlgHomDef_11, MvPolynomial.eval_rename, aux_sym_2202, mvpoly_eval_eq_lem_29 hF]

theorem mvpoly_eval_lem_14 {d : ℕ} {r : AuxStruct153 K} (hr : r.IsHomogeneous d) (ξ : Fin 3 × Fin 2 → K)
    (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (mvpolyAlgHomDef_11 K (MvPolynomial.rename ![(0 : Fin 3), 2] r)) =
      ξ (0, 0) ^ d * (mvpolyPolyAevalDef_23 r).eval (ξ (2, 0) / ξ (0, 0)) := by
  have aux_sym_2202 : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = fun i =>
      ξ (0, 0) ^ (1 : Fin 2 → ℕ) i * ![1, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  rw [mvpolyAlgHomDef_11, MvPolynomial.eval_rename, MvPolynomial.eval_rename, mvpoly_eval_eq_lem_17, aux_sym_2202, mvpoly_eval_eq_lem_29 hr]

end

end aux_sym_5167.D
