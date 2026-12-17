import Proofs.Matrix.MatrixDetSubmodule56
import Proofs.Matrix.MatrixSubgroupFinset

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxStruct26
open Matrix Finset NormedSpace Filter Topology
open W (aux_sym_816 aux_sym_1372 auxDef_2239 auxDef_194 aux_sym_11009 Pair matrixDef_334 AuxNs5263 aux_sym_8415 aux_sym_2678)
open aux_sym_10278 (aux_sym_8639 aux_sym_3395 AuxNs2478 AuxStruct249 auxDef_11276)
open aux_sym_10278.A
variable {D : AuxStruct54} {m : ℕ} {ρ : Fin D.n → aux_sym_5046 m ℚ} {ψ a : aux_sym_5046 m ℚ} {z A B : aux_sym_5046 m ℝ} {t : Fin 2 → aux_sym_5046 D.n ℚ} {e : Fin 2 → aux_sym_5046 m ℚ}
  {g h : aux_sym_5046 D.n ℝ} {x y : aux_sym_3583 D.n ℝ}
open aux_sym_10278 (auxDef_4082 auxDef_5048)
open aux_sym_6529.aux_sym_7990
variable {X : ℕ} {q : ℚ}

theorem aux_lem_15790 {c : aux_sym_5046 m ℚ} {N : ℕ} : matrixDef_334 N c ↔ ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ k • aux_sym_1372 c ∈ aux_sym_833.range :=
  aux_iff_lem_1642.trans (exists_congr fun k => and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => by
    choose f hf using fun i j => Subring.mem_bot.1 (h i j)
    exact ⟨of f, Matrix.ext fun i j => by simpa [aux_sym_833, aux_sym_1372] using congrArg ((↑) : ℚ → ℝ) (hf i j)⟩,
  fun ⟨f, h⟩ i j => Subring.mem_bot.2 ⟨f i j, Rat.cast_injective (α := ℝ) (by simpa [aux_sym_833, aux_sym_1372] using congrFun₂ h i j)⟩⟩)
theorem aux_eq_lem_4940 (A : aux_sym_5046 m ℤ) : aux_sym_1372 (aux_sym_7836.aux_sym_3395 A) = aux_sym_833 A := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem aux_eq_lem_14925 {n : ℕ} (γ : aux_sym_5046 n ℤ) (v : aux_sym_3583 n ℤ) : aux_sym_8218 (aux_sym_7755 (γ *ᵥ v)) = aux_sym_833 γ *ᵥ aux_sym_8218 (aux_sym_7755 v) := funext fun i => by
  simp [aux_sym_8218, aux_sym_7755, aux_sym_833, mulVec, dotProduct]
theorem aux_eq_lem_9007 {n : ℕ} (α : aux_sym_5046 n ℚ) (v : aux_sym_3583 n ℚ) : aux_sym_1372 α *ᵥ aux_sym_8218 v = aux_sym_8218 (α *ᵥ v) := funext fun i => by simp [aux_sym_8218, aux_sym_1372, mulVec, dotProduct]
variable (ρ a) in
def aux_sym_9917 (d : ℕ) : Set (aux_sym_5046 m ℝ) := {1, aux_sym_1372 a} ∪ Set.range fun v : aux_sym_3583 D.n ℤ => d • aux_sym_248 ρ (aux_sym_8218 (aux_sym_7755 v))
theorem submodule_eq_lem_35 {d k r : ℕ} (u : Lift ρ ψ a g A) (i : B * A = 1) (aux_sym_5336 : k = 1 ∨ r = 1)
    (h : ∀ v, ∃ v', k • g *ᵥ aux_sym_8218 (aux_sym_7755 v) = aux_sym_8218 (aux_sym_7755 v) + r • aux_sym_8218 (aux_sym_7755 v')) {j : ℕ} : ∀ x ∈ Submodule.span ℤ (aux_sym_9917 ρ a d) ^ j,
    ∃ y ∈ Submodule.span ℤ (aux_sym_9917 ρ a d) ^ j, k ^ j • (A * x * B) = x + r • y := fun x => aux_sym_9569 (aux_sym_4629 i) k r (by
  have i' := mul_eq_one_comm.1 i
  have f : ∀ x ∈ aux_sym_9917 ρ a d, A * x = x * A → ∃ y ∈ Submodule.span ℤ (aux_sym_9917 ρ a d), k • (A * x * B) = x + r • y := fun x m c =>
    ⟨((k : ℤ) - 1) • x, Submodule.smul_mem _ _ (Submodule.subset_span m), by
      rw [c, mul_assoc, i', mul_one]
      rcases aux_sym_5336 with rfl | rfl <;> module⟩
  rintro _ ((rfl | rfl) | ⟨v, rfl⟩)
  exacts [f _ (.inl (.inl rfl)) (by simp), f _ (.inl (.inr rfl)) u.2.1, let ⟨v', e⟩ := h v
    ⟨_, Submodule.subset_span (.inr ⟨v', rfl⟩), show k • (A * (d • _) * B) = d • _ + r • d • _ by
      rw [mul_smul_comm, u.2.2, smul_mul_assoc, mul_assoc, i', mul_one, smul_comm, smul_comm r, ← smul_add, aux_eq_lem_11820, aux_eq_lem_11820, aux_eq_lem_11820,
        ← map_nsmul _ k, e, map_add, map_nsmul]⟩]) aux_sym_5336

theorem aux_sym_1026 (R : aux_sym_8586 ρ ψ a z y t e X q) (hx : x ∈ D.X) (v) : -(aux_sym_248 ρ (L.aux_sym_2332 D.L x *ᵥ v) * aux_sym_248 ρ v).trace ≤ X * aux_sym_8639 D x v := by
  have k : ∀ v, |(aux_sym_248 ρ v ^ 2).trace| ≤ X * aux_sym_8639 D x v := fun v => by
    obtain ⟨u, -, h, -⟩ := aux_sym_2787 hx R.cut.2.1
    have l := exp_lem_3 R.pair.1 u
    obtain ⟨i, j, -⟩ := aux_lem_29857 R.pair.1 l
    have := R.aux_sym_752.2.2 (exp (ad D.L ℝ u) *ᵥ v)
    rwa [h, show aux_sym_8639 D _ _ = aux_sym_8639 D x v from (aux_lem_20006 (aux_sym_2952 (exp_mem_lem_11 u))).aux_sym_8639 x v, ← mul_one (_ ^ 2), ← j, sq, ← mul_assoc, mul_assoc _ _ (exp _),
      ← l.2.2, ← mul_assoc, ← l.2.2, trace_mul_comm, ← mul_assoc, ← mul_assoc, i, one_mul, ← sq] at this
  have h := (L.aux_sym_10142 hx).1
  have n : aux_sym_8639 D x (L.aux_sym_2332 D.L x *ᵥ v) = aux_sym_8639 D x v := by
    simpa only [L.aux_eq_lem_13542] using Is.aux_sym_8639 (a := D.y₀) (a' := D.y₀) (m := D.mem) (m' := D.mem) ⟨L.aux_eq_lem_5418 h, L.aux_lem_19859 h⟩ x v
  have aux_sym_5336 := (abs_le.1 (k (L.aux_sym_2332 D.L x *ᵥ v + v))).1
  have aux_sym_5555 := (abs_le.1 (k (L.aux_sym_2332 D.L x *ᵥ v - v))).2
  generalize L.aux_sym_2332 D.L x *ᵥ v = u at *
  simp only [aux_sym_8639, aux_eq_lem_11820, map_add, map_sub, sq, mul_add, add_mul, mul_sub, sub_mul, trace_add, trace_sub, trace_mul_comm (aux_sym_3178 ρ v) (aux_sym_3178 ρ u),
    mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub] at n aux_sym_5336 aux_sym_5555 ⊢
  rw [n] at aux_sym_5336 aux_sym_5555
  linarith

theorem aux_decl_384 (aux_sym_10937 : auxDef_4082) (aux_sym_4473 : auxDef_5048) (n m : ℕ) : ∃ c : ℕ, ∀ (D : AuxStruct54) ρ ψ a z y t e X q, D.n ≤ n → aux_sym_8586 (D := D) (m := m) ρ ψ a z y t e X q →
    ∃ x d P P' N w w' Δ, P * P' = 1 ∧ aux_sym_1372 ψ * aux_sym_10634 ρ z x = Pᵀ * P ∧ (∀ b ∈ aux_sym_9917 ρ a d, b ∈ aux_sym_833.range) ∧ aux_sym_7815 (N := N) {b | Commute b (aux_sym_1372 a)}
      (Submodule.span ℤ (aux_sym_9917 ρ a d) ^ (m * m + 1)) (P * · * P') (X + 2) c w w' Δ := by
  obtain ⟨⟨c1, h1⟩, ⟨c2, h2⟩, aux_sym_10146, h3⟩ := And.intro (aux_sym_4473 n) (And.intro (aux_sym_10937 n) (aux_sym_4681 m))
  refine ⟨(n + (2 * c1 + 2) * c2 + 1) * aux_sym_10146, fun D ρ ψ a z y t e X q l R => ?_⟩
  obtain ⟨p, a0, aux_sym_6886⟩ := R.pair
  have o : D.AuxNs199 D 1 := (p.inv 0).2.1 ▸ aux_lem_28435 (p.inv 0).1 (p.inv 0).1
  obtain ⟨x, ⟨hx, -⟩, aux_sym_5344, -⟩ := h1 D X l R.cut.1 R.cut.2.2.1 1 1 y o (aux_lem_15790.2 ⟨1, one_pos, le_rfl, 1, by simp [aux_eq_lem_6269]⟩)
    ⟨R.cut.2.1, by simp [aux_eq_lem_6269]⟩
  obtain ⟨⟨U, hU⟩, -⟩ := h2 D X l R.cut.1 R.cut.2.2.1 3 _ x aux_sym_5344
  obtain ⟨P, P', i, aux_sym_1855⟩ := aux_eq_lem_9100 (show (aux_sym_1372 ψ * aux_sym_10634 ρ z x).PosDef from aux_lem_12690 p R.cut.2.1 aux_sym_6886 hx)
  have i' := mul_eq_one_comm.1 i
  choose k aux_sym_5270 aux_sym_5336 aux_sym_5555 using fun j => aux_lem_15790.1 (R.den.1 j)
  have aux_sym_5471 : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  obtain ⟨d, d0, d1, d2⟩ : ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ (X + 2) ^ n ∧ ∀ j, d • aux_sym_1372 (ρ j) ∈ aux_sym_833.range := ⟨∏ j, k j, prod_pos fun j _ => aux_sym_5270 j,
    by exact_mod_cast (prod_le_pow_card _ _ _ fun j _ => (aux_sym_5336 j).trans (le_add_right le_rfl)).trans
        (Nat.pow_le_pow_right (by omega) (by simpa using l)),
    fun j => by rw [← prod_erase_mul _ _ (mem_univ j), mul_smul]; exact nsmul_mem (aux_sym_5555 j) _⟩
  have int : ∀ b ∈ aux_sym_9917 ρ a d, b ∈ aux_sym_833.range := by
    rintro _ ((rfl | rfl) | ⟨v, rfl⟩)
    · exact one_mem _
    · obtain ⟨k, u, v, w⟩ := aux_lem_15790.1 R.den.2.2.2.1
      rwa [le_antisymm v u, one_smul] at w
    · simp only [aux_sym_248, smul_sum, smul_comm d, aux_sym_8218, aux_sym_7755, Rat.cast_intCast, Int.cast_smul_eq_zsmul]
      exact sum_mem fun j _ => zsmul_mem (d2 j) _
  let s := {1, aux_sym_1372 a} ∪ Set.range fun j => d • aux_sym_248 ρ (aux_sym_8218 (aux_sym_7755 (U.1ᵀ j)))
  have s1 : s ⊆ aux_sym_9917 ρ a d := Set.union_subset_union_right _ (Set.range_subset_iff.2 fun j => ⟨_, rfl⟩)
  have aQ : (aux_sym_1372 a)ᵀ * (Pᵀ * P) = Pᵀ * P * -aux_sym_1372 a := by
    rw [← aux_sym_1855, ← mul_assoc, aux_eq_lem_3069 p, neg_mul, mul_neg, mul_assoc, mul_assoc, (aux_lem_6290 p (.refl _) (aux_lem_7826 p x).symm).eq]
  have ad : (Algebra.adjoin ℝ s : Set (aux_sym_5046 m ℝ)) = {b | Commute b (aux_sym_1372 a)} := Set.ext fun b => ⟨fun u =>
    (Algebra.commute_of_mem_adjoin_of_forall_mem_commute u (by
      rintro _ ((rfl | rfl) | ⟨v, rfl⟩)
      exacts [.one_right _, .refl _, (aux_lem_7826 p _).symm.smul_right _])).symm, fun u => Algebra.adjoin_le (Set.forall_mem_image.2
        (Set.forall_mem_insert.2 ⟨Algebra.subset_adjoin (.inl (.inr rfl)), Set.forall_mem_range.2 fun j => by
      rw [← aux_eq_lem_6269, ← aux_eq_lem_2489, ← one_mulVec (Pi.single j 1), ← map_one aux_sym_833, ← U.mul_inv, map_mul, ← mulVec_mulVec, mulVec_eq_sum, aux_eq_lem_11820, map_sum]
      refine sum_mem fun k _ => ?_
      rw [op_smul_eq_smul, map_smul, ← inv_smul_smul₀ (Nat.cast_ne_zero.2 d0.ne' : (d : ℝ) ≠ 0) (aux_sym_3178 ρ _), Nat.cast_smul_eq_nsmul]
      exact Subalgebra.smul_mem _ (Subalgebra.smul_mem _ (Algebra.subset_adjoin (.inr ⟨k, congrArg (d • aux_sym_248 ρ ·)
        (funext fun _ => Rat.cast_intCast _)⟩)) _) _⟩)) (aux_sym_1773 p aux_sym_6886 R.aux_sym_947 u)⟩
  have T1 : ∀ k, (X + 2 : ℝ) ≤ (X + 2) ^ (k + 1) := fun k => le_self_pow₀ (by linarith) k.succ_ne_zero
  obtain ⟨N, w, w', Δ, W⟩ := h3 s (aux_sym_4629 i') ((X + 2) ^ (n + (2 * c1 + 2) * c2 + 1)) (aux_sym_5471.trans (T1 _)) (.inl (.inl rfl))
    (fun b => (trace_mul_cycle P b P').trans (by rw [i', one_mul])) (fun b u => ⟨int b (s1 u), by
      rcases u with (rfl | rfl) | ⟨j, rfl⟩
      · rw [map_one]
        exact fun p q => le_trans (by rw [one_apply]; split_ifs <;> simp) (one_le_pow₀ (one_le_pow₀ (by linarith)))
      · refine of_trace_lem_8 i aQ (by positivity) (le_trans ?_ ((T1 _).trans (le_self_pow₀ (one_le_pow₀ (by linarith)) two_ne_zero)))
        have : ((-(a * a).trace : ℚ) : ℝ) ≤ (X : ℚ) := Rat.cast_le.2 R.den.2.2.2.2.1
        exact le_add_of_le_of_nonneg (by simpa [aux_sym_1372, trace, mul_apply] using this) two_pos.le
      refine of_trace_lem_8 (y := -(d • aux_sym_248 ρ (L.aux_sym_2332 D.L x *ᵥ aux_sym_8218 (aux_sym_7755 (U.1ᵀ j))))) i (by
        simp only [← aux_sym_1855, transpose_smul, smul_mul_assoc, ← mul_assoc, aux_lem_25425 p, neg_mul, mul_neg, mul_smul_comm, smul_neg]
        rw [mul_assoc, aux_eq_lem_5410 p hx, mul_assoc]) (by positivity) ?_
      have aux_sym_8407 := (aux_sym_1026 R hx _).trans (mul_le_mul (le_add_of_nonneg_right two_pos.le) ((hU j).trans (pow_le_pow_left₀ (by positivity)
        (?_ : _ ≤ (X + 2 : ℝ) ^ (2 * c1 + 2)) c2)) (aux_le_lem_9115 hx _) (by positivity))
      · simp only [neg_mul, smul_mul_assoc, mul_smul_comm, trace_neg, trace_smul, nsmul_eq_mul d (_ : ℝ), ← mul_neg]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left aux_sym_8407 d.cast_nonneg) d.cast_nonneg).trans
          ((mul_le_mul d1 (mul_le_mul_of_nonneg_right d1 (by positivity)) (by positivity) (by positivity)).trans ?_)
        rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_add, ← pow_add]
        exact aux_sym_5684 aux_sym_5471 (by omega)
      · have : ((X : ℝ) + 1 + 2) ^ c1 ≤ (X + 2) ^ (2 * c1) := pow_mul (X + 2 : ℝ) 2 c1 ▸ pow_le_pow_left₀ (by positivity) (by nlinarith) _
        have := one_le_pow₀ (n := 2 * c1) (one_le_two.trans aux_sym_5471)
        push_cast
        rw [pow_add]
        nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : (X + 2 : ℝ) + 1 ≤ (X + 2) ^ 2) (one_pos.le.trans this),
          mul_nonneg (sub_nonneg.2 this) (two_pos.le.trans aux_sym_5471)]⟩) fun b u v => by
      have e1 : bᵀ * (Pᵀ * P) = Pᵀ * P * (P' * P'ᵀ * bᵀ * (Pᵀ * P)) := by
        simp only [← mul_assoc, mul_assoc _ P P', i, mul_one, ← transpose_mul P' P, i', transpose_one, one_mul]
      generalize P' * P'ᵀ * bᵀ * (Pᵀ * P) = y at e1
      have c : (aux_sym_1372 a)ᵀ * bᵀ = bᵀ * (aux_sym_1372 a)ᵀ := by rw [← transpose_mul, ← transpose_mul, (ad.le u).eq]
      have h_step_36518 : IsUnit (Pᵀ * P) := ((isUnit_transpose P).2 (.of_mul_eq_one _ i)).mul (.of_mul_eq_one _ i)
      have e2 := (aux_sym_484 i e1).symm.trans ((trace_mul_comm _ _).trans (v _ (ad.ge (show y * aux_sym_1372 a = aux_sym_1372 a * y from h_step_36518.mul_left_cancel (by
        linear_combination (norm := noncomm_ring) bᵀ * aQ - e1 * aux_sym_1372 a - aQ * y - (aux_sym_1372 a)ᵀ * e1 + c * (Pᵀ * P))))))
      simp only [sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _, sum_eq_zero_iff_of_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _,
        mem_univ, true_imp_iff, pow_eq_zero_iff two_ne_zero] at e2
      rw [← one_mul b, ← mul_one (1 * b), ← i', mul_assoc P', mul_assoc P', ← mul_assoc _ P', show P * b * P' = 0 from
        Matrix.ext fun p q => e2 q p, zero_mul, mul_zero]
  have le := pow_le_pow_left' (Submodule.span_mono (R := ℤ) s1) (m * m + 1)
  exact ⟨x, d, P, P', N, w, w', Δ, i, aux_sym_1855, int, ⟨W.le.1.trans (Nat.le_mul_of_pos_left _ (by omega)), W.le.2.1, pow_mul (X + 2 : ℝ) _ _ ▸
    W.le.2.2⟩, fun j => ⟨le (W.mem j).1, le (W.mem j).2.1, fun p q => pow_mul (X + 2 : ℝ) _ _ ▸ (W.mem j).2.2.1 p q,
      fun p q => pow_mul (X + 2 : ℝ) _ _ ▸ (W.mem j).2.2.2.1 p q, (W.mem j).2.2.2.2⟩, ad ▸ W.eq⟩

end aux_sym_6671.aux_sym_6529.AuxStruct26
