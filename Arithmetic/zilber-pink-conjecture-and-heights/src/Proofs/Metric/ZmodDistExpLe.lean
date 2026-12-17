import Proofs.Matrix.MatrixDistNnrealLe
import Proofs.General.ExpLogNnrealDefs
import Proofs.Measure.MeasureFilterDistLe14
import Proofs.Matrix.MatrixAlgHomZmodLe4

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 AuxNs355
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)

namespace AuxNs4321
variable {A : AuxStruct6} {n : ℕ} {S : AuxNs218 A n} {P : A.aux_sym_7730} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {w : 𝒜 → A.AuxStruct4} {j : Fin n}
  {K : ℕ} {N : Fin (K + 2) → ℤ} {s : A.AuxStruct4} {E : aux_sym_7357 A n P (𝒜 ⊕ 𝒜)} {u y : Fin (K + 2) → (A.aux_sym_81 P).M.F} {x : (A.aux_sym_81 P).M.F}
  {e : ℝ} (hP : P ∈ S.W) (aux_sym_4795 : AuxNs2909 fun ω α => E α ω) (frame : AuxNs6901 P (aux_sym_3472 w 0))
  (inj : Function.Injective fun v => (N v : ZMod P.1)) (unit : ∀ v, IsUnit (P.2 s - (N v : AuxNs265 P.1)))
  (hd : ∀ v, dist (y v) (S.aux_sym_283 (aux_sym_3472 w (N v)) (nnrealDef_161 j) P E) ≤ e) (hu : ∀ v, dist (u v) (aux_sym_182 v • y v) ≤ 2)
  (hx : dist x (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1)) u (auxDef_5373 (P.2 s))) ≤ 1)
include hP aux_sym_4795 frame inj unit hd hu hx

theorem dist_sum_le_lem_21 : dist x ((∑ v : Fin (K + 2), aux_sym_182 v) • S.aux_sym_283 (aux_sym_3472 w s) (nnrealDef_161 j) P E) ≤
    (2 + K / 2) * e + (1 + 2 * (K + 2) + √(2 * S.κ)) := by
  have exact := (S.cont P hP).fibre E _ j K N aux_sym_182 (P.2 s) aux_sym_4795 frame inj unit (if_pos (by simp)) (if_pos (by simp))
    fun v => by unfold aux_sym_182; split_ifs <;> norm_num
  simp only [← map_intCast P.2, ← matrix_lem_27] at exact
  have aux_sym_10973 := (dist_sum_le_lem_23 (A.aux_sym_81 P).mass P.1 (N := fun v => algHomZmodDef_7 (N v : ZMod P.1)) (AuxNs2799.aux_injective_lem_13.comp inj) u
    (fun v => aux_sym_182 v • S.aux_sym_283 (aux_sym_3472 w (N v)) (nnrealDef_161 j) P E) (auxDef_5373 (P.2 s))).1
  have sum : ∑ v, dist (u v) (aux_sym_182 v • S.aux_sym_283 (aux_sym_3472 w (N v)) (nnrealDef_161 j) P E) ≤ (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (aux_sym_182 v : ℝ) * e + 2) fun v _ => ?_).trans_eq ?_
    · have aux_sym_9805 := dist_triangle (u v) (aux_sym_182 v • y v) (aux_sym_182 v • S.aux_sym_283 (aux_sym_3472 w (N v)) (nnrealDef_161 j) P E)
      rw [aux_sym_10020.dist_eq_of_nnreal_lem] at aux_sym_9805
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (aux_sym_182 v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_eq_lem_825]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (aux_sym_10973.trans sum)) exact).trans_eq (by ring))

theorem aux_le_lem_9781 (aux_sym_8482 : distNnrealDef_2) {r ρ : ℝ} (aux_sym_6612 : 0 < r) (he : 2 * e ≤ r) (hy : ∀ v, aux_sym_2804 (y v) = ρ)
    (hr : ∀ t, aux_sym_2804 (S.aux_sym_283 (aux_sym_3472 w t) (nnrealDef_161 j) P E) = r ∧ (S.aux_sym_283 (aux_sym_3472 w t) (nnrealDef_161 j) P E).aux_sym_181 = 0) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - S.κ ≤ aux_sym_2804 x.aux_sym_2728 * r := by
  have hm : aux_sym_4249.aux_sym_127 ((A.aux_sym_81 P).M.Sub Unit) = 1 := (A.aux_sym_81 P).mass
  have aux_sym_5632 := (S.cont P hP).aux_sym_5632 E _ (nnrealDef_161 j) (fun _ : Unit => false) (fun _ => true) (K + 2) N u (P.2 s) aux_sym_4795 frame
    (by rintro (_ | _) (_ | _) h <;> simp_all) (fun _ => aux_sym_10025 j) inj unit
  simp only [← map_intCast P.2, ← matrix_lem_27, aux_eq_lem_7075, Finset.univ_unique, Finset.sum_singleton] at aux_sym_5632
  have h_step_47267 : ∑ v, r * (r - dist (u v) (S.aux_sym_283 (aux_sym_3472 w (N v)) (nnrealDef_161 j) P E)) - S.κ ≤
      aux_sym_6129 (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1)) u (auxDef_5373 (P.2 s))) (S.aux_sym_283 (aux_sym_3472 w s) (nnrealDef_161 j) P E) :=
    (hr 0).1 ▸ aux_sym_5632
  have aux_sym_4169 := dist_sum_le_lem_9 aux_sym_8482 aux_sym_6612 he (fun v => (hr (N v)).1) hy hd hu
  have aux_sym_3679 := dist_le_lem_5 (S.aux_sym_283 (aux_sym_3472 w s) (nnrealDef_161 j) P E)
    (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1)) u (auxDef_5373 (P.2 s))) x
  have cs := (abs_le.1 (aux_le_lem_2748 x.aux_sym_2728 (S.aux_sym_283 (aux_sym_3472 w s) (nnrealDef_161 j) P E).aux_sym_2728)).2
  have c₂ := mul_le_mul_of_nonneg_left ((aux_sym_6440.aux_le_lem_2853 hm _).trans_eq (hr s).1) (aux_sym_6881 x.aux_sym_2728)
  rw [aux_sym_6440.aux_eq_lem_6867 hm, (hr s).2, mul_zero, sub_zero, aux_sym_876] at cs
  rw [(hr s).1, dist_comm, aux_sym_876] at aux_sym_3679
  linarith [mul_le_mul_of_nonneg_left hx aux_sym_6612.le]
end AuxNs4321
open AuxNs4321

theorem aux_lem_30954 : auxDef_12903 := by
  intro aux_sym_1167 house point move aux_sym_1260 aux_sym_9363 aux_sym_8482 finish A n L hN 𝒜 _ _ z z' w j u D c ok aux_sym_10411 u0 hu lift Z aux_sym_662
  have zero : (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0) : Bool → 𝒜 ⊕ 𝒜 → A.AuxStruct4) = aux_sym_3472 w 0 := by
    funext b l
    cases b <;> cases l <;> simp [aux_sym_3472]
  rw [zero] at lift
  obtain ⟨y, ⟨fin, aux_sym_5829, hD⟩, rep⟩ := lift Z aux_sym_662
  obtain ⟨K, un⟩ : ∃ K, AuxNs220 L K := ⟨_, aux_sym_112 hN⟩
  have M := aux_sym_1167 L.S
  have card : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast ok.card
  have h_step_24890 : (c : ℝ) ≤ L.U := by exact_mod_cast ok.aux_sym_4293
  have h_step_47251 := hN.aux_sym_10912.1
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have aux_sym_425 : L.S.AuxStruct302 Z L.π := fun P hP => ((aux_sym_1260 Z _ L.x aux_sym_662).1 L.S ok.aux_sym_7269 P hP).imp fun E h => ⟨h.1, h.2.trans
    ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.aux_sym_10912.1)⟩
  obtain ⟨N, h_step_34140⟩ : ∃ N : Fin (K + 2) → ℤ, ∀ v : Fin (K + 2), N v = -(((v : ℕ) : ℤ) + 1) := ⟨_, fun _ => rfl⟩
  have neg : ∀ v, N v < 0 := fun v => by rw [h_step_34140]; omega
  have le : ∀ v, |N v| ≤ (K + 2 : ℕ) := fun v => by
    have := v.2
    rw [abs_of_neg (neg v), h_step_34140]
    omega
  have aux_sym_8187 : ∀ v, ∃ g : aux_sym_4202, aux_sym_10349 (auxDef_1178 g Z) (aux_sym_387 (fun x => x + shift (N v) x) Z) L.π := fun v => by
    refine ((aux_sym_1260 Z _ L.x aux_sym_662).2 (Set.range Sum.inl) (shift (N v)) ?_ ?_ ?_).imp fun g h => le_trans h
      ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.aux_sym_10912.2)
    · rintro (α | α) x x' h
      · exact congrArg (N v * ·) (h (.inr α) (by simp))
      · rfl
    · rintro x (α | α) h
      · simp at h
      · rfl
    · rintro x hx (α | α)
      · have h₁ : |(N v : ℝ)| ≤ Real.exp L.x := le_trans (by exact_mod_cast le v) un.range.2.2.1
        simp only [shift, Sum.elim_inl, Int.cast_mul, abs_mul]
        refine (mul_le_mul h₁ (hx (.inr α)) (abs_nonneg _) (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp, Sum.elim_inr]
        linarith [aux_sym_10411 α]
      · simpa [shift] using (Real.exp_pos _).le
  choose g off using aux_sym_8187
  have aux_sym_5798 : ∀ v : Fin (K + 2), ∃ y', A.AuxNs12 L.ρ (aux_sym_182 v * A.D y) y' ∧ dist y' (aux_sym_182 v • y) ≤ 2 := fun v => by
    unfold aux_sym_182
    split_ifs
    · exact ⟨y, ⟨fin, aux_sym_5829, by simp⟩, by simp⟩
    · obtain ⟨y', f, l, d, aux_sym_3679⟩ := A.dist_le_of_nnreal_lem_53 fin aux_sym_5829.aux_sym_7862 2⁻¹
      refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := L.ρ) ?_))), d⟩, aux_sym_3679⟩
      · have : (4 : ℝ) ≤ L.ρ := by exact_mod_cast un.range.2.2.2
        rw [Nat.cast_sub (by have := un.range.2.2.2; omega)]
        push_cast
        linarith
      · have := un.range.2.2.2
        omega
  choose p obj aux_sym_3679 using aux_sym_5798
  obtain ⟨C⟩ := L.S.aux_sym_8186.aux_sym_5632.aux_sym_7923 (K + 2) L.ρ (K + 2) N (fun v => g v • p v)
    (fun v v' h => Fin.ext (by rw [h_step_34140, h_step_34140] at h; omega)) le (by omega)
    fun v => ⟨(obj v).1.aux_sym_192 _, AuxNs2793.aux_lem_1490 (obj v).2.1 _⟩
  have h_step_46820 : ∑ v, A.D (g v • p v) ≤ (2 + K / 2) * (D + c * L.h) := by
    refine (Finset.sum_le_sum fun v _ => (A.aux_eq_lem_5493 (g v) (obj v).1).trans_le (obj v).2.2).trans ?_
    rw [← Finset.sum_mul, sum_eq_lem_825]
    exact mul_le_mul_of_nonneg_left hD (by positivity)
  have ne : ∀ v, (u : A.AuxStruct4) ≠ N v := fun v h => by
    have : (u : ℤ) = N v := by exact_mod_cast h
    have := neg v
    omega
  have u1 : (0 : ℝ) < u := by exact_mod_cast u0
  have h_step_44782 : aux_sym_349.aux_sym_2211 (u : A.AuxStruct4) ≤ L.J := by
    have := (house (0 : A.AuxStruct4) 0).2.2.2.2.2.2.1 u L.J ((Real.log_natCast_nonneg u).trans hu)
      (by simpa using (Real.log_le_iff_le_exp u1).1 hu)
    rwa [Int.cast_natCast] at this
  have ch := mul_le_mul_of_nonneg_right h_step_24890 un.height.1
  have red := aux_sym_9363 L.S C u _ (2 * L.J) ne un.range.2.1 (le_trans (add_le_add (h_step_46820.trans (mul_le_mul_of_nonneg_left
    (show _ ≤ L.top by linarith [ok.ht, un.height.2.1]) (by positivity))) le_rfl) un.height.2.2.2) (by linarith [un.aux_sym_5341.2.1])
  have good := M.mono (M.and rep red) (m' := ((c + 1 : ℕ) : ℝ) * L.μ₁) (by rw [Nat.cast_succ c]; linarith [un.aux_sym_5341.1]) fun _ _ h => h
  have aux_sym_4169 : ∀ P ∈ L.S.W, L.S.AuxNs4076 P Z (aux_sym_3472 w 0) (nnrealDef_161 j) y (c * L.ε) (100 * L.π) → ∀ E,
      zmodDef_125 ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (∀ v, dist (A.auxDef_6224 P (g v • y)) (L.S.aux_sym_283 (aux_sym_3472 w (N v)) (nnrealDef_161 j) P E) ≤ c * L.ε) ∧
      ∀ v, dist (A.auxDef_6224 P (g v • p v)) (aux_sym_182 v • A.auxDef_6224 P (g v • y)) ≤ 2 := fun P hP h E hE =>
    ⟨fun v => ((move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g v) _ aux_sym_662.1 (off v) (aux_lem_26369 w (N v))).2 E
      ⟨hE.1, hE.2.trans (by linarith)⟩, fun v => by
      rw [← AuxStruct6.eq_of_nnreal_lem_449, show (aux_sym_182 v • g v • y : A.M.F) = g v • aux_sym_182 v • y from (A.toAuxStruct53.eq_of_nnreal_lem_290 _ _ _).symm]
      refine ((AuxStruct6.aux_lem_20003 P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, _root_.dist_smul]
      exact aux_sym_3679 v⟩
  have frames : ∀ P ∈ L.S.W, AuxNs6901 P (aux_sym_3472 w 0) → ∀ t, AuxNs6901 P (aux_sym_3472 w t) := fun P hP f t => by
    obtain ⟨E, hE⟩ := aux_sym_425 P hP
    have := ((point L.S P _ E hP f hE.1).aux_sym_4519 (fun _ : Unit => false) (fun _ => true) (fun _ => t)
      ⟨fun _ _ _ => rfl, by simp⟩).1
    rwa [show auxDef_653 (fun _ : Unit => false) (fun _ => true) (fun _ => t) (aux_sym_3472 w 0) = aux_sym_3472 w t by
      funext b l; cases b <;> cases l <;> simp [aux_sym_3472, auxDef_653]] at this
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, k = ∑ v : Fin (K + 2), aux_sym_182 v := ⟨_, rfl⟩
  have aux_sym_6527 : (k : ℝ) = 2 + K / 2 := by rw [hk, NNReal.coe_sum, sum_eq_lem_825]
  have aux_sym_3494 : ∀ P ∈ L.S.W, L.S.AuxNs4076 P Z (aux_sym_3472 w 0) (nnrealDef_161 j) y (c * L.ε) (100 * L.π) ∧
      Function.Injective (fun v => (N v : ZMod P.1)) ∧ (∀ v, IsUnit (P.2 u - (N v : AuxNs265 P.1))) ∧ dist (A.auxDef_6224 P (C.aux_sym_347 u))
        (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1)) (fun v => A.auxDef_6224 P (g v • p v)) (auxDef_5373 (P.2 u))) ≤ 1 → ∀ E, zmodDef_125 ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      dist (A.auxDef_6224 P (C.aux_sym_347 u)) (k • L.S.aux_sym_283 (aux_sym_3472 w u) (nnrealDef_161 j) P E) ≤ k * (c * L.ε + L.ε / 2) :=
    fun P hP h E hE => by
      have := dist_sum_le_lem_21 (x := A.auxDef_6224 P (C.aux_sym_347 u)) (s := (u : A.AuxStruct4)) hP hE.1 h.1.1 h.2.1 h.2.2.1
        (aux_sym_4169 P hP h.1 E hE).1 (aux_sym_4169 P hP h.1 E hE).2 h.2.2.2
      rw [aux_sym_6527, hk]
      linarith [un.aux_sym_3494.2.2]
  have height : A.D (C.aux_sym_347 u) ≤ k * (D + L.κ₁ * Real.log u + (c + 1 : ℕ) * L.h) := by
    obtain ⟨P, hP, h, inj, unit, hx⟩ := M.aux_sym_7923 good
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by push_cast; linarith) un.aux_sym_5341.2.2.2) un.aux_sym_5341.2.2.1)
    obtain ⟨E, h_step_35869⟩ := aux_sym_425 P hP
    have hE : zmodDef_125 ((P.1 : ℕ) ^ n) Z E (90 * L.π) := ⟨h_step_35869.1, h_step_35869.2.trans (by linarith)⟩
    have hx := hx.trans un.aux_sym_3494.2.1
    have hm : aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 := A.aux_sym_127
    have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) un.aux_sym_3494.1.le
    have aux_sym_5639 := sum_le_lem_244 j L.S
    obtain ⟨aux_sym_1964, lo, small, G₁, G₂⟩ := un.aux_sym_5421 (aux_sym_1573 L.S (nnrealDef_161 j) 0) _ (Real.sqrt_nonneg _) e0 (mul_le_mul_of_nonneg_right h_step_24890 un.aux_sym_3494.1.le)
      aux_sym_5639.1 (aux_sym_5639.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ok.sum 2)
        (mul_nonneg (Nat.cast_nonneg _) L.S.fld_2906)))
    have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (nnrealDef_161 j) (nnrealDef_161 j)).2
    have aux_sym_864 : ∀ (a : aux_sym_4202) (x : A.M.F), aux_sym_2804 (a • x) = aux_sym_2804 x := fun a x =>
      (pow_left_inj₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero).1 (by rw [← aux_sym_2604, ← aux_sym_2604]; exact A.toAuxStruct53.aux_eq_lem_13580 a x x)
    have aux_sym_6612 := (half_pos aux_sym_1964).trans_le lo
    have low := aux_le_lem_9781 hP hE.1 h.1 inj unit (aux_sym_4169 P hP h E hE).1 (aux_sym_4169 P hP h E hE).2 hx aux_sym_8482 aux_sym_6612 small
      (fun v => (AuxStruct6.aux_eq_lem_7953 P _).trans (aux_sym_864 _ y)) fun t => ⟨(hr t).1, (hr t).2.1⟩
    have aux_sym_1626 : aux_sym_2804 (A.auxDef_6224 P (C.aux_sym_347 u)).aux_sym_2728 = aux_sym_2804 (C.aux_sym_347 u).aux_sym_2728 := by
      rw [aux_sym_6440.aux_sym_2728, AuxStruct6.aux_eq_lem_3563, ← AuxStruct6.aux_eq_lem_16622, AuxStruct6.aux_eq_lem_7953, aux_sym_6440.aux_sym_2728]
    have up : aux_sym_2804 (C.aux_sym_347 u).aux_sym_2728 ≤ k * (aux_sym_1573 L.S (nnrealDef_161 j) 0 + (c * L.ε + L.ε / 2)) := by
      have aux_sym_9805 : aux_sym_2804 (A.auxDef_6224 P (C.aux_sym_347 u)) ≤ _ + aux_sym_10020.aux_sym_2804 (k • L.S.aux_sym_283 (aux_sym_3472 w u) (nnrealDef_161 j) P E) :=
        dist_triangle (A.auxDef_6224 P (C.aux_sym_347 u)) (k • L.S.aux_sym_283 (aux_sym_3472 w u) (nnrealDef_161 j) P E) 0
      rw [AuxStruct6.aux_eq_lem_7953, aux_eq_lem_14871, (hr u).1] at aux_sym_9805
      linarith [aux_sym_6440.aux_le_lem_2853 hm (C.aux_sym_347 u), aux_sym_3494 P hP ⟨h, inj, unit, hx⟩ E hE]
    have aux_sym_480 : ∑ v, aux_sym_2804 (g v • p v).aux_sym_2728 ≤ (2 + K / 2) * aux_sym_2804 y + 2 * (K + 2) := by
      refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (aux_sym_182 v : ℝ) * aux_sym_2804 y + 2) fun v _ => ?_).trans_eq ?_
      · have aux_sym_9805 : aux_sym_2804 (p v) ≤ _ + aux_sym_10020.aux_sym_2804 (aux_sym_182 v • y) := dist_triangle (p v) (aux_sym_182 v • y) 0
        rw [aux_eq_lem_14871] at aux_sym_9805
        linarith [aux_sym_6440.aux_le_lem_2853 hm (g v • p v), aux_sym_864 (g v) (p v), aux_sym_3679 v]
      · rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_eq_lem_825]
        simp
        ring
    rw [aux_sym_1626] at low
    have aux_sym_5270 := L.S.fld_2906
    have aux_sym_5421 := aux_le_lem_10386 (S := ∑ v, aux_sym_2804 (g v • p v).aux_sym_2728) (aux_sym_6881 _) k.coe_nonneg (by linarith [un.aux_sym_3494.1]) aux_sym_1964 lo up
      (by linarith [mul_le_mul_of_nonneg_right aux_sym_480 aux_sym_6612.le]) (by positivity) G₁ G₂
    have law := L.S.aux_sym_8186.aux_sym_5632.aux_sym_5421 C u u0 neg
    have := mul_le_mul_of_nonneg_left aux_sym_5421 (Real.log_natCast_nonneg u)
    have one := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 + K / 2 by linarith) un.height.1
    rw [aux_sym_6527] at this ⊢
    push_cast at law ⊢
    have err := un.height.2.2.1
    push_cast at err
    linarith
  obtain ⟨y', obj', aux_sym_2317⟩ := finish L hN Z Z id (aux_sym_3472 w u) (aux_sym_3472 w u) (nnrealDef_161 j) (C.aux_sym_347 u) 1 k _ (c * L.ε + L.ε / 2) _
    (by rw [← NNReal.coe_pos, aux_sym_6527]; positivity) (L.S.aux_sym_8186.aux_sym_5632.height C u ne).1 height
    (M.mono good le_rfl fun P hP h => ⟨frames P hP h.1.1 u, fun E hE => by
      rw [AuxNs218.aux_sym_283, (L.S.cont P hP).aux_sym_5969.smul E _ k _ hE.1 (frames P hP h.1.1 u)]
      exact aux_sym_3494 P hP ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans un.aux_sym_3494.2.1⟩ E hE⟩) aux_sym_425 aux_sym_662.1
    (le_trans (show aux_sym_297 (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [aux_sym_1256.aux_sym_297]) h_step_47251.le)
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y', obj', ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring] at aux_sym_2317

end aux_sym_5167.aux_sym_10058.AuxNs4887
