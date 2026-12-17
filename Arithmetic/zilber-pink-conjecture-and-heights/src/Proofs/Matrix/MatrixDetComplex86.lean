import Proofs.Matrix.MatrixComplexFilter20
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_5475.aux_sym_8961
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def aux_sym_3363 {G : ℕ} (a n : Fin G) : aux_sym_3628 G := single a n 1 + single n a 1
theorem aux_lem_957 {G : ℕ} (a n : Fin G) : (aux_sym_3363 a n).IsSymm := by
  rw [aux_sym_3363, IsSymm, transpose_add, transpose_single, transpose_single, add_comm]

theorem aux_sym_5807 {M L : ℕ} (hL : 0 < L) (h : M ∣ L) : ∃ ι : aux_sym_6119 g M → aux_sym_6119 g L, ∀ (T : aux_sym_3628 (g + r)) o c,
    co M T (o, c) = co L T (o, ι c) := by
  obtain ⟨q, rfl⟩ := h
  have hq : 0 < q := Nat.pos_of_mul_pos_left hL
  have e : ∀ a : ℕ, ((a * q : ℕ) : ℚ) / (M * q : ℕ) = (a : ℚ) / M := fun a => by
    push_cast
    exact mul_div_mul_right _ _ (by exact_mod_cast hq.ne')
  exact ⟨fun c i => ⟨c i * q, Nat.mul_lt_mul_of_pos_right (c i).2 hq⟩, fun T o c => by simp only [co, e]⟩

theorem aux_lem_21341 (aux_sym_1247 : AuxNs459) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) {γ : aux_sym_5458 (g + r)} (hγ : AuxNs3229 γ) : ∃ γ₀ : aux_sym_5458 g, γ₀.1 = aux_sym_8626 γ.1 ∧
    ∀ T ∈ aux_sym_10858 g r, aux_sym_358 (aux_sym_47 γ.1 T) = aux_sym_47 γ₀.1 (aux_sym_358 T) ∧ aux_sym_47 γ₀.1 (aux_sym_358 T) ∈ aux_sym_5808 g ∧ (den γ.1 T).det ≠ 0 ∧
      (den γ₀.1 (aux_sym_358 T)).det ≠ 0 ∧ (∀ i a, den γ.1 T (Fin.natAdd g i) a = (1 : aux_sym_3628 (g + r)) (Fin.natAdd g i) a) ∧
      ∀ a b, den γ.1 T (Fin.castAdd r a) (Fin.castAdd r b) = den γ₀.1 (aux_sym_358 T) a b := by
  obtain ⟨aux_sym_1323, γ₀, -, -, aux_sym_1492, -⟩ := (aux_sym_1112 g r).2.2.1 γ hγ
  obtain ⟨aux_sym_5336, -, aux_sym_5555⟩ := (aux_sym_1112 g r).1 ℚ
  obtain ⟨γ', h1, b, c, h2, h3⟩ := (aux_sym_5336 _).1 aux_sym_1323
  have h5 : γ' = aux_sym_345 γ₀.1 := by rw [← (aux_sym_5555 γ' h1 b c).1, ← h3, aux_sym_1492]; rfl
  subst h5
  have row : ∀ i x, γ.1 (.inr (Fin.natAdd g i)) x = (1 : AuxNs196 (g + r) ℤ) (.inr (Fin.natAdd g i)) x := fun i x => by
    obtain ⟨x, rfl⟩ := (aux_sym_7858 g r).surjective x
    have h4 := congrFun (congrFun h3 (aux_sym_7858 g r (.inr (.inr i)))) (aux_sym_7858 g r x)
    change γ.1 (aux_sym_7858 g r (.inr (.inr i))) _ = (1 : AuxNs196 (g + r) ℤ) (aux_sym_7858 g r (.inr (.inr i))) _
    apply Int.cast_injective (α := ℚ)
    refine h4.trans ?_
    simp only [aux_sym_175, aux_sym_7739, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Matrix.one_apply,
      EmbeddingLike.apply_eq_iff_eq]
    rcases x with x | x | x <;> simp [Matrix.one_apply]
  have col : ∀ a j, γ.1 (.inr a) (.inl (Fin.natAdd g j)) = 0 := fun a j => by
    simpa [low] using congrFun (hγ j) (.inr a)
  refine ⟨γ₀, aux_sym_1492, fun T hm => ?_⟩
  have hτ : aux_sym_358 T ∈ aux_sym_5808 g := hm.2
  have d := (((aux_sym_1247 g).2.1 γ₀).2 _ hτ).1
  refine ⟨?_, ?_, by rwa [(aux_sym_9946 g r).2.2.1 γ hγ, ← aux_sym_1492], d, fun i a => ?_, fun a b => ?_⟩
  · obtain ⟨a1, a2, -⟩ := (aux_sym_9946 g r).1 T hm
    rw [(aux_sym_1247 g).1]
    conv_lhs => rw [(aux_sym_1247 _).1, h3, ← a1, ((aux_sym_9946 g r).2.1 _ hτ _ _ a2).2.2.2.2 _ h1 b c h2]
    ext i j
    simp [aux_sym_358, aux_sym_283]
  · rw [(aux_sym_1247 g).1]
    exact (((aux_sym_1247 g).2.2.2 _ h1).2 _ hτ).1
  · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, row, Matrix.one_apply]
  · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_add, col, aux_sym_1492, aux_sym_8626, aux_sym_358]

theorem aux_lem_25143 : auxDef_6632 := by
  intro aux_sym_1247 aux_sym_1112 aux_sym_9946 aux_sym_4350 aux_sym_4723 aux_sym_8407 aux_sym_9404 aux_sym_4537 h_step_2821 g r M L c 𝒯 good hM h2 hL c₀ y k
  have B := aux_sym_9404 g r L c 𝒯 good
  obtain ⟨op, -, 𝓗, hH, -, -, aux_sym_8282, -⟩ := aux_sym_4537 g r
  obtain ⟨ι, hι⟩ := aux_sym_5807 (g := g) (r := r) good.aux_sym_5190.1 ((dvd_pow_self M two_ne_zero).trans hL)
  have nu : ∀ T ∈ aux_sym_10858 g r, co M T (none, c₀) = aux_sym_9136 M (aux_sym_358 T) c₀ :=
    fun T hT => (((aux_sym_8407 g r).1 T hT).2.2.2 M (none, c₀)).2
  have aux_sym_3724 : ∀ v ∈ aux_sym_7695 g r, aux_sym_9136 M (aux_sym_358 (sym v)) c₀ ≠ 0 → ∀ κ,
      DifferentiableAt ℂ (fun x => F.aux_sym_138 (co M) (none, c₀) (sym x) κ) v := fun v aux_sym_6589 h0 κ =>
    (AnalyticAt.div (g := fun v => co M (sym v) (none, c₀)) (((hH _).1 (aux_sym_8282 M κ)).1 v aux_sym_6589)
      (((hH _).1 (aux_sym_8282 M (none, c₀))).1 v aux_sym_6589) ((nu _ aux_sym_6589).trans_ne h0)).differentiableAt
  have st : ∀ γ ∈ aux_sym_5353 g r L, ∀ v ∈ aux_sym_7695 g r, sym (auxDef_2809 γ v) = aux_sym_47 γ.1 (sym v) ∧ auxDef_2809 γ v ∈ aux_sym_7695 g r ∧
      ∃ s : ℂ, s ≠ 0 ∧ co L (aux_sym_47 γ.1 (sym v)) = s • co L (sym v) ∧
        ∀ κ, co M (sym (auxDef_2809 γ v)) κ = s * co M (sym v) κ := fun γ hγ v aux_sym_6589 => by
    obtain ⟨p1, p2⟩ := (B.mem γ).1 hγ
    obtain ⟨γ₀, -, h⟩ := aux_lem_21341 aux_sym_1247 aux_sym_1112 aux_sym_9946 p1
    obtain ⟨a1, a2, a3, -⟩ := h _ aux_sym_6589
    have e := ((aux_sym_4350 _ v).2 γ a3).2.1
    obtain ⟨s, s0, s1⟩ := p2 _ aux_sym_6589
    refine ⟨e, ⟨aux_lem_5282 _, ?_⟩, s, s0, s1, fun κ => ?_⟩
    · change aux_sym_358 _ ∈ _
      rwa [e, a1]
    · rw [e, ← Prod.mk.eta (p := κ), hι, hι, s1]; rfl
  refine ⟨fun γ hγ => ?_, fun v aux_sym_6589 h0 hk hw => ?_, ?_⟩
  · obtain ⟨γ₀, q, h⟩ := aux_lem_21341 aux_sym_1247 aux_sym_1112 aux_sym_9946 ((B.mem γ).1 hγ).1
    obtain ⟨ε, e1, e2, aux_sym_7858⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ AuxNs1940 (2 * M ^ 2) γ₀.1 (ε • 1) ∧ (0 < r → ε = 1) := by
      have d : ((2 * M ^ 2 : ℕ) : ℤ) ∣ (2 * L : ℕ) := Int.natCast_dvd_natCast.2 (mul_dvd_mul_left 2 hL)
      rcases (B.aux_sym_6874 γ hγ).1 with h1 | ⟨h0, h1⟩
      · exact ⟨1, .inl rfl, fun i j => d.trans (by rw [q, one_smul]; exact h1 i j), fun _ => rfl⟩
      · exact ⟨-1, .inr rfl, fun i j => d.trans (by rw [q, neg_one_smul]; exact h1 i j), fun h => absurd h0 h.ne'⟩
    refine ⟨ε, by rcases e1 with rfl | rfl <;> simp, fun v aux_sym_6589 h0 => ?_⟩
    obtain ⟨a1, -, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩ := h _ aux_sym_6589
    obtain ⟨s1, s2, s, s0, -, aux_sym_7098⟩ := st γ hγ v aux_sym_6589
    have n0 : aux_sym_9136 M (aux_sym_358 (sym (auxDef_2809 γ v))) c₀ ≠ 0 := by
      rw [← nu _ s2, aux_sym_7098, nu _ aux_sym_6589]; exact mul_ne_zero s0 h0
    ext a b
    rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    induction b using Fin.addCases with
    | left b =>
      induction a using Fin.addCases with
      | left a =>
        have t1 : sym (aux_sym_1184 (aux_sym_358 (sym v))) = aux_sym_358 (sym v) := aux_eq_lem_13595 aux_sym_6589.2.1
        have t2 := congrFun ((h_step_2821 g M hM h2).2 γ₀ ε e1 e2 (aux_sym_1184 (aux_sym_358 (sym v))) (by
          change sym _ ∈ aux_sym_5808 g
          rw [t1]; exact aux_sym_6589.2) c₀ (y b)) a
        rw [((aux_sym_4350 _ _).2 γ₀ (by rwa [t1])).2.1, t1, ← a1, ← s1] at t2
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at t2
        simp only [aux_sym_3730, of_apply, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, mul_zero,
          Finset.sum_const_zero, add_zero, aux_sym_1912, ← mul_div_assoc, ← Finset.sum_div]
        rw [div_eq_div_iff n0 h0]
        linear_combination t2
      | right a =>
        simp only [aux_sym_6135]
        rw [← Matrix.mul_apply, Matrix.one_mul]
        simp only [aux_sym_3730, of_apply, Fin.addCases_left, Fin.addCases_right, mul_zero]
    | right i =>
      simp only [aux_sym_3730, of_apply, Fin.addCases_right, aux_sym_7858 i.pos, Int.cast_one, one_mul]
      generalize ((some ⟨(i, i), le_rfl⟩, k i) : aux_sym_3063 g r M) = κ
      have t1 : (fun x => F.aux_sym_138 (co M) (none, c₀) (sym x) κ) =ᶠ[𝓝 v]
          (fun x => F.aux_sym_138 (co M) (none, c₀) (sym x) κ) ∘ auxDef_2809 γ :=
        (op.eventually_mem aux_sym_6589).mono fun x hx => by
          obtain ⟨-, -, s, s0, -, aux_sym_7098⟩ := st γ hγ x hx
          simp only [Function.comp_apply, F.aux_sym_138, aux_sym_7098, mul_div_mul_left _ _ s0]
      have t2 : ∑ x, den γ.1 (sym v) a x • aux_sym_1184 (aux_sym_3363 x (Fin.natAdd g i)) =
          aux_sym_1184 ((den γ.1 (sym v))ᵀ * aux_sym_3363 a (Fin.natAdd g i) * den γ.1 (sym v)) := by
        generalize den γ.1 (sym v) = j at aux_sym_6135
        funext p
        simp only [Finset.sum_apply, Pi.smul_apply, aux_sym_1184, aux_sym_3363, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,
          smul_eq_mul, mul_add, Finset.sum_add_distrib, single_eq_single_vecMulVec_single, mul_vecMulVec, vecMulVec_mul,
          vecMulVec_apply]
        simp [aux_sym_6135, Pi.single_apply, Matrix.one_apply, eq_comm]
      have aux_sym_9222 := aux_sym_4723 _ γ v (aux_sym_1184 ((den γ.1 (sym v))ᵀ * aux_sym_3363 a (Fin.natAdd g i) * den γ.1 (sym v))) a3
      have u := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 a3)
      have u' : IsUnit (den γ.1 (sym v))ᵀ := by rwa [Matrix.isUnit_transpose]
      rw [aux_eq_lem_13595 (by rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, (aux_lem_957 _ _).eq,
        Matrix.mul_assoc]), u.mul_left_inj, u'.mul_right_inj] at aux_sym_9222
      have aux_sym_8421 := congrArg (fderiv ℂ (fun x => F.aux_sym_138 (co M) (none, c₀) (sym x) κ) v) t2
      simp only [map_sum, map_smul, smul_eq_mul] at aux_sym_8421
      refine Eq.trans ?_ aux_sym_8421.symm
      rw [t1.fderiv_eq, fderiv_comp v (aux_sym_3724 _ s2 n0 κ) ((aux_sym_4350 _ v).2 γ a3).1.differentiableAt,
        ContinuousLinearMap.comp_apply, ← aux_eq_lem_569 (fderiv ℂ (auxDef_2809 γ) v _), aux_sym_9222]
      rfl
  · have t1 : ∀ i' i : Fin r, aux_sym_3730 M c₀ y k v (Fin.natAdd g i') (Fin.natAdd g i) =
        F.aux_sym_138 (co M) (none, c₀) (sym v) (some ⟨(i, i), le_rfl⟩, k i) * (2 * Real.pi * I * (aux_sym_3363 i' i i i / 2)) := by
      intro i' i
      have e : ∀ t : ℂ, F.aux_sym_138 (co M) (none, c₀) (sym (v + t • aux_sym_1184 (aux_sym_3363 (Fin.natAdd g i') (Fin.natAdd g i))))
          (some ⟨(i, i), le_rfl⟩, k i) = F.aux_sym_138 (co M) (none, c₀) (sym v) (some ⟨(i, i), le_rfl⟩, k i) *
            exp (2 * Real.pi * I * (aux_sym_3363 i' i i i / 2) * t) := fun t => by
        obtain ⟨-, a2, -, aux_sym_6438⟩ := (aux_sym_9946 g r).1 _ aux_sym_6589
        have aux_sym_6135 : t • aux_sym_3363 (Fin.natAdd g i') (Fin.natAdd g i) = aux_sym_161 g (t • aux_sym_3363 i' i) := by
          have ne : ∀ (j : Fin r) (p : Fin g), Fin.natAdd g j ≠ Fin.castAdd r p := fun j p e =>
            Sum.inr_ne_inl (finSumFinEquiv.injective (a₁ := .inr j) (a₂ := .inl p) e)
          ext p q
          induction p using Fin.addCases <;> induction q using Fin.addCases <;>
            simp [aux_sym_161, aux_sym_3363, Matrix.single_apply, ne, mul_add]
        obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046, -⟩ := (aux_sym_9946 g r).2.1 (aux_sym_358 (sym v)) aux_sym_6589.2 (aux_sym_4028 (sym v)) _ (a2.add ((aux_lem_957 i' i).smul t))
        have aux_sym_4032 : (fun j => (aux_sym_317 (some ⟨(i, i), le_rfl⟩) j : ℂ)) = Pi.single i 1 := funext fun j => by
          simp [aux_sym_317, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
        rw [eq_of_complex_lem_642, aux_eq_lem_13595 (aux_lem_957 _ _), aux_sym_6135, aux_sym_6438, F.aux_sym_138, F.aux_sym_138, nu _ c1, nu _ aux_sym_6589, (((aux_sym_8407 g r).1 _ c1).2.2.2 M _).1,
          (((aux_sym_8407 g r).1 _ aux_sym_6589).2.2.2 M _).1, c2, aux_sym_10146, aux_sym_10046, aux_sym_4032, ex, ex, div_mul_eq_mul_div _ (aux_sym_9136 M _ _), mul_assoc (aux_sym_347 _ _ _ _),
          ← exp_add]
        congr 3
        simp
        ring
      have d1 := (aux_sym_3724 v aux_sym_6589 h0 (some ⟨(i, i), le_rfl⟩, k i)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
        (((hasDerivAt_id (0 : ℂ)).smul_const (aux_sym_1184 (aux_sym_3363 (Fin.natAdd g i') (Fin.natAdd g i)))).const_add v) (by simp)
      have d2 := ((((hasDerivAt_id (0 : ℂ)).const_mul (2 * Real.pi * I * (aux_sym_3363 i' i i i / 2))).cexp).const_mul
        (F.aux_sym_138 (co M) (none, c₀) (sym v) (some ⟨(i, i), le_rfl⟩, k i))).congr_of_eventuallyEq (.of_forall e)
      have d3 := d1.unique d2
      simp only [one_smul, id, mul_zero, exp_zero, mul_one, one_mul] at d3
      simp only [aux_sym_3730, of_apply, Fin.addCases_right]
      exact d3
    have t2 : (aux_sym_3730 M c₀ y k v).submatrix finSumFinEquiv finSumFinEquiv = fromBlocks
        ((aux_sym_9136 M (aux_sym_358 (sym v)) c₀)⁻¹ • of fun j a => aux_sym_10000 (aux_sym_358 (sym v)) (fun i => ((y a i : ℕ) : ℂ) / M) j)
        ((aux_sym_3730 M c₀ y k v).submatrix (Fin.castAdd r) (Fin.natAdd g)) 0
        (diagonal fun i => F.aux_sym_138 (co M) (none, c₀) (sym v) (some ⟨(i, i), le_rfl⟩, k i) * (2 * Real.pi * I)) := by
      ext (a | a) (b | b)
      · simp [aux_sym_3730, div_eq_inv_mul]
      · rfl
      · simp [aux_sym_3730]
      · refine (t1 a b).trans ?_
        by_cases e : a = b
        · simp [e, aux_sym_3363]
        · simp [e, aux_sym_3363]
    rw [← det_submatrix_equiv_self finSumFinEquiv, t2, det_fromBlocks_zero₂₁, det_smul, det_diagonal]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) hw) (Finset.prod_ne_zero_iff.2 fun i _ =>
      mul_ne_zero (div_ne_zero (hk i) (by rwa [nu _ aux_sym_6589])) two_pi_I_ne_zero)
  · obtain ⟨e, e0, he⟩ := B.mono
    have n0 : 0 < e * Fintype.card (Equiv.Perm (aux_sym_6119 g L)) := Nat.mul_pos e0 Fintype.card_pos
    refine ⟨_, n0, fun γ hγ v aux_sym_6589 => ?_⟩
    obtain ⟨π, ζ, aux_sym_7014, -, aux_sym_619⟩ := he γ ((B.mem γ).1 hγ).1
    obtain ⟨s₀, aux_sym_2634, aux_sym_6603⟩ := aux_sym_619 _ aux_sym_6589
    obtain ⟨-, s2, s, -, s1, aux_sym_7098⟩ := st γ hγ v aux_sym_6589
    have it : ∀ (j : ℕ) c, (s ^ e) ^ j * co L (sym v) (none, ((show Equiv.Perm (aux_sym_6119 g L) from π none) ^ j) c) ^ e =
        (s₀ ^ e) ^ j * co L (sym v) (none, c) ^ e := fun j => by
      induction j with
      | zero => exact fun _ => rfl
      | succ j ih =>
        intro c
        have h1 := congrArg (· ^ e) (aux_sym_6603 (none, c))
        simp only [s1, Pi.smul_apply, smul_eq_mul, mul_pow, aux_sym_7014, mul_one] at h1
        rw [pow_succ' (s ^ e), pow_succ (show Equiv.Perm (aux_sym_6119 g L) from π none), Equiv.Perm.mul_apply, mul_assoc, ih,
          mul_left_comm, h1, pow_succ, mul_assoc]
    have h1 := it (Fintype.card (Equiv.Perm (aux_sym_6119 g L))) (ι c₀)
    rw [pow_card_eq_one, Equiv.Perm.one_apply, ← hι] at h1
    rw [← nu _ s2, ← nu _ aux_sym_6589, aux_sym_7098, mul_pow]
    by_cases h0 : co M (sym v) (none, c₀) = 0
    · rw [h0, zero_pow (by omega), mul_zero, mul_zero]
    rw [pow_mul' s, pow_mul s, mul_right_cancel₀ (pow_ne_zero e h0) h1, pow_mul (det _), ← aux_sym_2634, pow_mul' s₀,
      pow_right_comm]

end aux_sym_2832.aux_sym_5475.aux_sym_8961
