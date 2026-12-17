import Proofs.Matrix.MatrixTraceSubmoduleLe10

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.R
open Matrix Complex aux_sym_6671.L
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822 aux_sym_9036 aux_sym_1179 toR aux_sym_345 matrixDef_73 aux_sym_2941 aux_sym_2528 aux_lem_18853 aux_lem_15994)
open aux_sym_9078.AuxNs6879 (aux_sym_267)
open W (aux_sym_1830 AuxNs173 aux_sym_4831 aux_sym_1372 aux_sym_816 AuxNs5263 auxDef_194 matrixDef_334)
open aux_sym_10665 (aux_decl_156 aux_sym_6806 aux_sym_364)
open aux_sym_9078.aux_sym_7320.T (aux_eq_lem_13430 aux_eq_lem_446 aux_eq_lem_6066 up)
open W (aux_sym_5458)
open aux_sym_6671.aux_sym_10278.T (aux_decl_80 clear)
variable {D : AuxStruct54} {g B : ℕ} {q : ℚ} {l : aux_sym_5046 D.n ℚ} {r : Fin D.n → AuxNs196 g ℚ} {τ : aux_sym_3583 D.n ℝ → aux_sym_3628 g} {x y v : aux_sym_3583 D.n ℝ} {T : ℝ}
  {m : ℕ} {V : aux_sym_5046 D.n ℤ} {R : Fin D.n → AuxNs196 g ℤ}

theorem eq_of_matrix_lem_735 {κ : Type} {A A' : Matrix κ κ ℤ} (h : matrixDef_73 A = matrixDef_73 A') : A = A' :=
  Matrix.ext fun i j => Int.cast_injective (α := ℝ) (congrFun (congrFun h i) j)
theorem sum_eq_lem_956 {a : ℕ} {κ : Type} [Fintype κ] (c : κ → ℤ) (b : κ → aux_sym_3583 a ℤ) : aux_sym_3459 (∑ i, c i • b i) = ∑ i, (c i : ℝ) • aux_sym_3459 (b i) :=
  funext fun j => by simp [aux_sym_3459, aux_sym_8218, aux_sym_7755]
theorem aux_sym_10957 {U : aux_sym_5898 D.n} (a : D.aux_sym_7570 U y) (b : ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ D.aux_decl_364 y) (s : D.sd y = 0) :
    ∀ u ∈ aux_sym_4713 U, ∀ u' ∈ aux_sym_4713 U, ad D.L ℝ u *ᵥ u' = 0 := by
  have c := mem_of_submodule_lem_51 (L := D.L) fun x m x' m' => aux_sym_7515 (b x m x' m')
  have z : aux_sym_4713 (D.aux_decl_364 y) ⊓ D.pp y = ⊥ := Submodule.finrank_eq_zero.1 ((finrank_eq_lem_40 (aux_lem_4423 (aux_lem_32166 a.1))).trans (congrArg (2 * ·) s))
  have k : ∀ u ∈ aux_sym_4713 U, ad D.L ℝ y *ᵥ u = 0 := fun u m => z.le ⟨c y a.2.2 u m, u, rfl⟩
  have e : D.aux_decl_364 y ≤ D.aux_sym_5619 U := sInf_le ⟨fun x m x' m' => aux_iff_lem_1823.2 fun w n => by
    rw [aux_sym_211, aux_iff_lem_1823.1 m w n, aux_iff_lem_1823.1 m' w n, aux_eq_zero_lem_1359, zero_mulVec, mulVec_zero, add_zero],
    aux_iff_lem_1689.2 fun u m => by rw [aux_eq_lem_10312, k u m, neg_zero]⟩
  refine fun u m u' m' => aux_eq_zero_lem_1808 a.1 ?_
  rw [aux_eq_lem_9650 (k (ad D.L ℝ u *ᵥ u') (aux_lem_13239 a.2.1 u m u' m')), aux_eq_lem_8861, aux_iff_lem_1689.1 (aux_sym_2070.2 e (c u m u' m')) u m, mulVec_zero, dotProduct_zero,
    neg_neg]
variable (D l) in
def AuxNs104 (y : aux_sym_3583 D.n ℝ) (T : ℝ) (U : Set (aux_sym_3583 D.n ℤ)) : Prop := y ∈ Submodule.span ℝ (aux_sym_3459 '' U) ∧ ∀ u ∈ U, aux_sym_1372 l *ᵥ aux_sym_3459 u = aux_sym_3459 u ∧
  ad D.L ℝ y *ᵥ aux_sym_3459 u = 0 ∧ aux_sym_8639 D y (aux_sym_3459 u) ≤ T ∧ ∀ u' ∈ U, ad D.L ℝ (aux_sym_3459 u) *ᵥ aux_sym_3459 u' = 0
theorem tor (nu : AuxNs1720) (aux_sym_7392 : auxDef_961) (n : ℕ) : ∃ c : ℕ, ∀ (D : AuxStruct54) g l r τ B q m V R y (Z : ℕ) (T : ℝ) (P : aux_sym_5527 D.n), D.n ≤ n →
    aux_sym_8690 (g := g) D l r τ B q → aux_sym_9732 l r m V R → y ∈ aux_sym_4831 D (aux_sym_1372 l) → aux_sym_5458 D Z y → 2 ≤ T → D.n ≤ T → m ≤ T → Z ≤ T →
    (∀ i, aux_sym_8639 D y (aux_sym_3459 (P.1ᵀ i)) ≤ T) → ∃ U, AuxNs104 D l y (T ^ c) U := by
  obtain ⟨c₀, aux_sym_7392⟩ := aux_sym_4795 aux_sym_7392 n
  obtain ⟨c₁, -, nu⟩ := nu n
  refine ⟨1 + (6 * c₀ + (1 + (6 * c₀ + 3))), fun D g l r τ B q m V R y Z T P n1 h z hy ⟨_, s, N, aux_sym_10678, U, u1, aux_sym_8753, aux_sym_3759, aux_sym_10939⟩ t t1 t2 aux_sym_9222 hP => ?_⟩
  obtain ⟨c, c1, aux_sym_7392⟩ := aux_sym_7392 D.n n1
  have cs := fun v w => ((nu D n1 y hy.1 y hy.1).2.2.2.2.2.2.2 v w).2
  have aux_sym_1303 := aux_sym_10957 u1 aux_sym_8753 s
  choose b aux_sym_8407 aux_sym_6691 using fun i => aux_sym_10939 (P.1ᵀ i)
  replace aux_sym_8407 : ∀ i, aux_sym_3459 (b i) ∈ aux_sym_4713 U := fun i => aux_sym_7515 (aux_sym_8407 i)
  have aux_sym_5404 : ∀ i, ∀ x ∈ aux_sym_4713 U, ((N : ℝ) • aux_sym_3459 (P.1ᵀ i) - aux_sym_3459 (b i)) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x = 0 := fun i x m => LinearMap.mem_ker
    (f := dotProductBilin ℝ ℝ ((N : ℝ) • aux_sym_3459 (P.1ᵀ i) - aux_sym_3459 (b i)) ∘ₗ (aux_sym_9261 D.L ℝ).mulVecLin).1 (aux_lem_31391.2 (fun x m => by
      have := congrArg (Rat.cast : ℚ → ℝ) (aux_sym_6691 i x m)
      change ((N : ℝ) • aux_sym_3459 (P.1ᵀ i) - aux_sym_3459 (b i)) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_sym_8218 x = 0
      simpa [aux_sym_3459, aux_sym_8218, aux_sym_7755, dotProduct, mulVec, aux_sym_9261] using this) m)
  have N2 : (N : ℝ) ≤ T := (Nat.cast_le.2 aux_sym_10678).trans aux_sym_9222
  have aux_sym_9087 : ∀ i, aux_sym_8639 D y (aux_sym_3459 (b i)) ≤ T ^ 3 := fun i => by
    have e := aux_sym_5404 i _ (aux_sym_8407 i)
    have := cs (aux_sym_3459 (P.1ᵀ i)) (aux_sym_3459 (b i))
    rw [sub_dotProduct, smul_dotProduct, ← neg_eq_iff_eq_neg.2 (aux_eq_lem_9650 (aux_sym_1303 y u1.2.2 _ (aux_sym_8407 i))), smul_eq_mul] at e
    refine (aux_le_lem_5219 hy.1 (aux_sym_3459 (b i))).eq_or_lt.elim (fun o => o ▸ by positivity) fun o => le_of_mul_le_mul_right ?_ o
    calc _ = N ^ 2 * (aux_sym_3459 (P.1ᵀ i) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_sym_3459 (b i)) ^ 2 := by
          linear_combination (aux_sym_8639 D y (aux_sym_3459 (b i)) - N * (aux_sym_3459 (P.1ᵀ i) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_sym_3459 (b i))) * e
      _ ≤ T ^ 2 * (T * aux_sym_8639 D y (aux_sym_3459 (b i))) := by
          gcongr
          exact this.trans (mul_le_mul_of_nonneg_right (hP i) o.le)
      _ = _ := by ring
  obtain ⟨ρ, e0⟩ : ∃ ρ : Fin D.n → aux_sym_3583 D.n ℤ, ∀ j i, (ρ j i : ℝ) = m * aux_sym_3459 (P.1ᵀ j) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ (aux_sym_1372 l *ᵥ aux_sym_3459 (b i) - aux_sym_3459 (b i)) :=
    ⟨fun j i => P.1ᵀ j ⬝ᵥ aux_sym_9261 D.L ℤ *ᵥ V *ᵥ b i - 2 * m * P.1ᵀ j ⬝ᵥ aux_sym_9261 D.L ℤ *ᵥ b i, fun j i => by
      rw [Int.cast_sub, Int.cast_mul, ← aux_eq_lem_11333, ← aux_eq_lem_11333, aux_eq_lem_7753, show V.map _ = _ from z.hV]
      simp only [smul_mulVec, add_mulVec, one_mulVec, mulVec_smul, mulVec_add, mulVec_sub, dotProduct_smul, dotProduct_add,
        dotProduct_sub, smul_eq_mul]
      push_cast
      ring⟩
  have w : ∀ x : aux_sym_3583 D.n ℝ, (∀ s ∈ Set.range ρ, aux_sym_3459 s ⬝ᵥ x = 0) ↔ aux_sym_1372 l *ᵥ ∑ i, x i • aux_sym_3459 (b i) = ∑ i, x i • aux_sym_3459 (b i) := fun x => by
    have : ∀ j, aux_sym_3459 (ρ j) ⬝ᵥ x = m * aux_sym_3459 (P.1ᵀ j) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ (aux_sym_1372 l *ᵥ ∑ i, x i • aux_sym_3459 (b i) - ∑ i, x i • aux_sym_3459 (b i)) := fun j => by
      rw [mulVec_sum, ← Finset.sum_sub_distrib, mulVec_sum, dotProduct_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [mulVec_smul, ← smul_sub, mulVec_smul, dotProduct_smul, smul_eq_mul, mul_left_comm, ← e0, mul_comm, aux_sym_3459, aux_sym_8218, aux_sym_7755, Rat.cast_intCast]
    simp only [Set.forall_mem_range, this, mul_eq_zero_iff_left (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne')]
    refine ⟨fun k => sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 D.mem) (dotProduct_eq_zero _ fun v => ?_)),
      fun k j => by rw [k, sub_self, mulVec_zero, dotProduct_zero]⟩
    obtain ⟨c, rfl⟩ := sum_eq_lem_505 P v
    rw [dotProduct_comm, sum_dotProduct]
    exact Finset.sum_eq_zero fun j _ => by rw [smul_dotProduct, k, smul_zero]
  obtain ⟨v, v1, v2, -⟩ := aux_sym_7392 ⌊T ^ 4⌋₊ (Set.range ρ) (by
    rintro _ ⟨j, rfl⟩ i
    have k : ∀ u, aux_sym_8639 D y u ≤ T ^ 3 → |aux_sym_3459 (P.1ᵀ j) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ u| ≤ T ^ 2 := fun u h =>
      aux_le_lem_7554 t ((cs _ _).trans (aux_le_lem_395 (i := 1) (j := 3) t ((hP j).trans_eq (pow_one T).symm) h (aux_le_lem_5219 hy.1 u)))
    rw [Int.natCast_floor_eq_floor (by positivity), Int.le_floor, Int.cast_abs, e0, abs_mul, Nat.abs_cast, mulVec_sub, dotProduct_sub]
    exact aux_le_lem_395 t (t2.trans_eq (pow_one T).symm) ((abs_sub _ _).trans ((add_le_add (k _ ((aux_eq_lem_1310 h hy _).trans_le (aux_sym_9087 i))) (k _ (aux_sym_9087 i))).trans
      (aux_decl_287 t 2))) (abs_nonneg _))
  have v3 : ∀ j i, |(v j i : ℝ)| ≤ T ^ (6 * c₀) := fun j i => le_trans (by exact_mod_cast (v1 j).1 i)
    ((up t (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) c).trans (aux_sym_5684 t (by omega)))
  have aux_sym_5719 : ∀ j, aux_sym_3459 (∑ i, v j i • b i) ∈ aux_sym_4713 U := fun j => Set.mem_of_eq_of_mem (sum_eq_lem_956 (v j) b)
    (sum_mem fun i _ => Submodule.smul_mem _ _ (aux_sym_8407 i))
  have aux_sym_3314 : ∀ j, aux_sym_3459 (∑ i, v j i • b i) = ∑ i, aux_sym_3459 (v j) i • aux_sym_3459 (b i) := fun j => (sum_eq_lem_956 _ _).trans (by simp only [aux_sym_3459, aux_sym_8218, aux_sym_7755, Rat.cast_intCast])
  refine ⟨Set.range fun j => ∑ i, v j i • b i, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := sum_eq_lem_505 P y
    have m1 := sub_mem (Submodule.smul_mem _ (N : ℝ) u1.2.2) (sum_mem (t := Finset.univ) fun i _ => Submodule.smul_mem _ (c i) (aux_sym_8407 i))
    have e : (N : ℝ) • y = ∑ i, c i • aux_sym_3459 (b i) := sub_eq_zero.1 (aux_eq_zero_lem_1808 hy.1 (by
      rw [aux_eq_lem_9650 (aux_sym_1303 y u1.2.2 _ m1), neg_eq_zero]
      nth_rw 1 [hc]
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib, sum_dotProduct]
      exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, ← smul_sub, smul_dotProduct, aux_sym_5404 i _ m1, smul_zero]))
    refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ).2 aux_sym_3759.ne')).1 (Set.mem_of_eq_of_mem e (Submodule.mem_comap
      (f := Fintype.linearCombination ℝ fun i => aux_sym_3459 (b i)).1 (Submodule.span_le.2 ?_ (v2 c ((w c).2 (by rw [← e, mulVec_smul, hy.2]))))))
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨j, rfl⟩, aux_sym_3314 j⟩
  rintro _ ⟨j, rfl⟩
  refine ⟨(aux_sym_3314 j).symm ▸ (w _).1 fun s hs => ?_, aux_sym_1303 y u1.2.2 _ (aux_sym_5719 j), ?_, Set.forall_mem_range.2 fun i => aux_sym_1303 _ (aux_sym_5719 j) _ (aux_sym_5719 i)⟩
  · simpa [aux_sym_3459, aux_sym_8218, aux_sym_7755, dotProduct] using congrArg (Int.cast : ℤ → ℝ) ((v1 j).2 s hs)
  have aux_sym_6682 : ∀ (f : Fin D.n → ℝ) k, (∀ i, |f i| ≤ T ^ k) → |∑ i, v j i * f i| ≤ T ^ (1 + (6 * c₀ + k)) := fun f k h =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (abs_mul _ _).trans_le
      (aux_le_lem_395 t (v3 j i) (h i) (abs_nonneg _))).trans (by
        rw [nsmul_eq_mul, Finset.card_fin]; exact aux_le_lem_395 t (t1.trans_eq (pow_one T).symm) le_rfl (by positivity)))
  rw [aux_eq_lem_9650 (aux_sym_1303 y u1.2.2 _ (aux_sym_5719 j)), sum_eq_lem_956]
  simp only [mulVec_sum, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  simp only [dotProduct_sum, mulVec_smul, dotProduct_smul, smul_eq_mul]
  exact (neg_le_abs _).trans (aux_sym_6682 _ _ fun i => aux_sym_6682 _ _ fun i' => aux_le_lem_7554 t ((cs _ _).trans (aux_le_lem_395 t (aux_sym_9087 i) (aux_sym_9087 i') (aux_le_lem_5219 hy.1 _))))
theorem submodule_le_lem_12 (h : aux_sym_8690 D l r τ B q) (z : aux_sym_9732 l r m V R) (hy : y ∈ aux_sym_4831 D (aux_sym_1372 l)) {U : Set (aux_sym_3583 D.n ℤ)} {k : ℕ} (u : AuxNs104 D l y (T ^ k) U)
    (t : 2 ≤ T) (t1 : m ≤ T) (t2 : B + q ≤ T) : ∃ U' : Set (AuxNs196 g ℤ), aux_sym_822 (τ y) ∈ Submodule.span ℝ (matrixDef_73 '' U') ∧ ∀ A ∈ U',
      aux_sym_2941 (matrixDef_73 A) ∧ aux_sym_822 (τ y) * matrixDef_73 A = matrixDef_73 A * aux_sym_822 (τ y) ∧ ((aux_decl_777 A : ℤ) : ℝ) ≤ T ^ (1 + (2 + k)) ∧ ∀ A' ∈ U', A * A' = A' * A := by
  obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ := aux_sym_5619 h
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  have aux_sym_5336 : ∀ a ∈ U, ∀ A ∈ Z, A * aux_sym_8374 R a = aux_sym_8374 R a * A := fun a m A m' => eq_of_matrix_lem_735 (by
    rw [aux_eq_lem_13430, aux_eq_lem_13430, z.hR, mul_smul_comm, smul_mul_assoc, (aux_sym_7014 A m').2.2.2 _ (u.2 a m).1])
  refine ⟨_, (aux_sym_619 y hy).2 m V R z U u.1, ?_⟩
  rintro A (⟨a, m, rfl⟩ | m)
  · obtain ⟨a1, a2, a3, aux_sym_6438⟩ := u.2 a m
    obtain ⟨aux_sym_8407, aux_sym_6691⟩ := z.aux_sym_225 h hy a1
    have c : aux_sym_822 (τ y) * matrixDef_73 (aux_sym_8374 R a) = matrixDef_73 (aux_sym_8374 R a) * aux_sym_822 (τ y) := by rw [z.hR, mul_smul_comm, smul_mul_assoc, aux_sym_10253 h hy a1 a2]
    refine ⟨aux_sym_8407, c, (aux_eq_lem_7106 (aux_sym_178 h hy) aux_sym_8407 c).ge.trans (aux_sym_6691.trans (aux_le_lem_395 t (t2.trans_eq (pow_one T).symm) (aux_le_lem_395 t (pow_le_pow_left₀
      (Nat.cast_nonneg _) t1 2) a3 (aux_le_lem_5219 hy.1 _)) (mul_nonneg (sq_nonneg _) (aux_le_lem_5219 hy.1 _)))), ?_⟩
    rintro A' (⟨a', m', rfl⟩ | m')
    · have := (h.lie _ _ a1 (u.2 a' m').1).2
      rw [aux_sym_6438 a' m', aux_eq_lem_11820, aux_eq_lem_11820, aux_eq_lem_11820, map_zero, sub_eq_zero] at this
      exact eq_of_matrix_lem_735 (by rw [aux_eq_lem_13430, aux_eq_lem_13430, z.hR, z.hR, smul_mul_smul_comm, smul_mul_smul_comm, this])
    · exact (aux_sym_5336 a m A' m').symm
  · refine ⟨(aux_sym_7014 A m).2.1, (aux_sym_619 y hy).1 A m, le_trans (by exact_mod_cast (aux_sym_7014 A m).2.2.1) (le_trans (a := (B : ℝ)) (by linarith)
      (le_self_pow₀ (one_le_two.trans t) (by omega))), ?_⟩
    rintro A' (⟨a', m', rfl⟩ | m')
    exacts [aux_sym_5336 a' m' A m, (aux_sym_7014 A m).1 A' m']
theorem inj (h : aux_sym_8690 D l r τ B q) : Set.InjOn τ (aux_sym_4831 D (aux_sym_1372 l)) := fun x hx y hy e => by
  have d := aux_sym_3635 h hx hy
  rw [e, sub_self, eq_comm, smul_eq_zero_iff_right two_ne_zero] at d
  have f : aux_sym_1372 l *ᵥ (x - y) = x - y := by rw [mulVec_sub, hx.2, hy.2]
  have b := aux_eq_lem_3631 h hx f
  rw [d, mul_zero, zero_mul, sub_self, eq_comm, smul_eq_zero_iff_right two_ne_zero] at b
  have t := (h.aux_sym_752 x hx _ (aux_eq_lem_14110 h hx.2 f)).1 ⟨_, rfl⟩
  rw [aux_eq_lem_11820, b, zero_pow two_ne_zero, trace_zero, eq_comm, mul_eq_zero_iff_left (by exact_mod_cast h.inv.2.2.2.2.ne')] at t
  replace t := aux_eq_zero_lem_1808 hx.1 t
  rw [mulVec_sub, aux_sym_6513, zero_sub, neg_eq_zero] at t
  exact aux_eq_lem_14891 hy.1 hx.1 hy.1 ((aux_sym_6847 t).trans (aux_sym_6847 (aux_sym_6513 y)).symm)

theorem aux_lem_12767 (k : aux_sym_8323) : auxDef_13913 := fun aux_sym_3555 nu aux_sym_4711 aux_sym_7392 n g q => by
  obtain ⟨c, aux_sym_4982⟩ := aux_sym_4982 aux_sym_3555 aux_sym_4711 n g q
  obtain ⟨c', tr⟩ := tor nu aux_sym_7392 n
  refine ⟨c * (1 + (2 + c')), fun D l r τ B n1 s1 aux_sym_5336 h => ⟨aux_sym_5811 h k, inj h, fun y hy => ⟨fun x hx => ?_, fun Z aux_sym_5944 => ?_⟩⟩⟩
  · have e := aux_sym_3937 ((Matrix.mul_assoc _ _ _).trans (aux_eq_zero_lem_61 h hx hy))
    refine ⟨_, left_ne_zero_of_mul (b := (aux_sym_9036 (τ y) * ((1 - aux_sym_9299 r (D.co y x)) * fromRows (1 : aux_sym_3628 g) (0 : aux_sym_3628 g) :) :).det) ?_, e⟩
    rw [← det_mul, ← Matrix.mul_assoc, ← e, Matrix.mul_assoc, ← Matrix.mul_assoc (1 + _),
      mul_eq_one_comm.1 (low h hy (aux_sym_56 h hx hy).1 (aux_sym_56 h hx hy).2).2, Matrix.one_mul, aux_sym_9036, fromCols_mul_fromRows]
    simp
  obtain ⟨m, V, R, z, aux_sym_4982⟩ := aux_sym_4982 D l r τ B n1 s1 aux_sym_5336 h
  obtain ⟨⟨t, t1, t2, aux_sym_9222, aux_sym_8421⟩, aux_sym_4982⟩ := aux_sym_4982 Z
  obtain ⟨P, δ, aux_sym_4982⟩ := aux_sym_4982 y hy aux_sym_5944
  refine ⟨⟨δ, fun i j => (aux_sym_4982.aux_sym_5952 i j).trans ((le_self_pow₀ (one_le_two.trans t) (by omega)).trans_eq (pow_mul _ _ _).symm)⟩, fun s => ?_⟩
  obtain ⟨U, u⟩ := tr D g l r τ B q m V R y Z _ P n1 h z hy s t t1 t2 aux_sym_9222 aux_sym_4982.hP
  obtain ⟨U', u1, aux_sym_8753⟩ := submodule_le_lem_12 h z hy u t t2 aux_sym_8421
  exact ⟨U', u1, fun A a => ⟨aux_iff_lem_1934.1 (aux_sym_8753 A a).1, by exact_mod_cast (aux_sym_8753 A a).2.2.1.trans_eq (pow_mul _ _ _).symm, (aux_sym_8753 A a).2.2.2⟩⟩

end aux_sym_6671.aux_sym_10278.R
