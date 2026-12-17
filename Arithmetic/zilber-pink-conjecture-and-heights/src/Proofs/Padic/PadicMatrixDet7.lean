import Proofs.Valuation.ValuationPolyMatrixMem2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix AuxStruct54
open IsNilpotent (exp)
section
variable {n : ℕ} {F : Type} [NormedField F] [IsUltrametricDist F] {r s : ℝ} {A B : aux_sym_5046 n F}
def aux_sym_4879 (r : ℝ) (A : aux_sym_5046 n F) : Prop := ∀ i j, ‖A i j‖ ≤ r
theorem aux_sym_4879.mul (h : aux_sym_4879 r A) (h' : aux_sym_4879 s B) (hr : 0 ≤ r) (hs : 0 ≤ s) : aux_sym_4879 (r * s) (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs) fun k _ =>
    (norm_mul _ _).trans_le (mul_le_mul (h i k) (h' k j) (norm_nonneg _) hr)
theorem aux_sym_4879.aux_sym_317 (h : aux_sym_4879 r A) (hr : 0 ≤ r) (v : aux_sym_3583 n F) : ‖A *ᵥ v‖ ≤ r * ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    rw [mulVec, dotProduct]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      fun k _ => (norm_mul _ _).trans_le (mul_le_mul (h i k) (norm_le_pi_norm v k) (norm_nonneg _) hr)
theorem aux_sym_3742 (a b : F) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)
theorem aux_sym_4879.aux_sym_369 (h : aux_sym_4879 1 A) (h' : aux_sym_4879 1 B) (e : B * A = 1) (v : aux_sym_3583 n F) : ‖A *ᵥ v‖ = ‖v‖ :=
  ((h.aux_sym_317 one_pos.le v).trans_eq (one_mul _)).antisymm (by
    have := h'.aux_sym_317 one_pos.le (A *ᵥ v)
    rwa [mulVec_mulVec, e, one_mulVec, one_mul] at this)
omit [IsUltrametricDist F] in
theorem aux_sym_4879.smul (h : aux_sym_4879 r A) (c : F) : aux_sym_4879 (‖c‖ * r) (c • A) := fun i j =>
  (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (h i j) (norm_nonneg c))
omit [IsUltrametricDist F] in
theorem aux_lt_lem_1093 (A : aux_sym_5046 n F) : ∃ r, 0 < r ∧ aux_sym_4879 r A := ⟨∑ i, ∑ j, ‖A i j‖ + 1, by positivity, fun i j =>
  ((Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans (Finset.single_le_sum
    (f := fun i => ∑ j, ‖A i j‖) (fun _ _ => by positivity) (Finset.mem_univ i))).trans (le_add_of_nonneg_right one_pos.le)⟩
theorem exp_le_lem_265 [CharZero F] (h : IsNilpotent A) : ∃ r, 0 ≤ r ∧ ∀ t : F, ‖t‖ ≤ 1 → aux_sym_4879 r (exp (t • A)) := by
  obtain ⟨m, hm⟩ := h
  choose r aux_sym_6612 hr using fun i : ℕ => aux_lt_lem_1093 ((i.factorial : ℚ)⁻¹ • A ^ i)
  have h0 := Finset.sum_nonneg fun i (_ : i ∈ Finset.range m) => (aux_sym_6612 i).le
  refine ⟨_, h0, fun t ht a b => ?_⟩
  rw [IsNilpotent.exp_eq_sum (k := m) (by rw [smul_pow, hm, smul_zero]), Matrix.sum_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun i hi => ?_
  rw [smul_pow, smul_comm]
  exact ((hr i).smul _ a b).trans ((mul_le_of_le_one_left (aux_sym_6612 i).le ((norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) ht))).trans
    (Finset.single_le_sum (fun i _ => (aux_sym_6612 i).le) hi))
end
theorem small (l : ℕ) [Fact l.Prime] (r : ℝ) : ∃ m : ℕ, ‖((l ^ m : ℕ) : ℚ_[l])‖ * r ≤ 1 := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt r (Nat.one_lt_cast.2 (Fact.out : l.Prime).one_lt : (1 : ℝ) < l)
  refine ⟨m, ?_⟩
  rw [Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow]
  exact inv_mul_le_one_of_le₀ hm.le (by positivity)
section
variable {p n : ℕ}
def aux_sym_1686 (q : auxDef_9580 p) : aux_sym_5046 n (aux_sym_1633 p) →+* aux_sym_5046 n ℚ_[q.1.1] := (Pi.evalRingHom (fun q : auxDef_9580 p => ℚ_[q.1.1]) q).mapMatrix
theorem aux_iff_lem_2030 {q : auxDef_9580 p} {r : ℝ} {a : aux_sym_5046 n (aux_sym_1633 p)} : aux_sym_2031 q r a ↔ aux_sym_4879 r (aux_sym_1686 q a) := Iff.rfl
theorem aux_eq_lem_11073 {a b : aux_sym_5046 n (aux_sym_1633 p)} (h : ∀ q, aux_sym_1686 q a = aux_sym_1686 q b) : a = b :=
  Matrix.ext fun i j => funext fun q => congrFun (congrFun (h q) i) j
theorem aux_lem_14767 {N : ℕ} {a a' : aux_sym_5046 n (aux_sym_1633 p)} (h0 : 0 < N) (e : a * a' = 1)
    (h : ∀ q : auxDef_9580 p, aux_sym_4879 1 ((N : ℚ_[q.1.1]) • aux_sym_1686 q a) ∧ aux_sym_4879 1 ((N : ℚ_[q.1.1]) • aux_sym_1686 q a')) : AuxNs3969 N a :=
  ⟨h0, .of_mul_eq_one _ e, aux_iff_lem_186.2 fun q => (h q).1, aux_iff_lem_186.2 fun q => by rw [inv_eq_right_inv e]; exact (h q).2⟩
theorem aux_lem_21868 {Lt : MatrixSumStruct n} {a : aux_sym_5046 n (aux_sym_1633 p)} (h : Lie.AuxNs120 Lt a) (q : auxDef_9580 p) : Lie.AuxNs120 Lt (aux_sym_1686 q a) :=
  ⟨h.1.map _, aux_lem_29620 h.2 _⟩
theorem aux_lem_10046 {q : auxDef_9580 p} {A : aux_sym_5046 n ℚ_[q.1.1]} (h : aux_sym_4879 1 A) (N : ℕ) : aux_sym_4879 1 ((N : ℚ_[q.1.1]) • A) := fun i j =>
  (h.smul _ i j).trans ((mul_one _).trans_le (aux_sym_10707 q N))
variable {D : AuxStruct54} [Fact p.Prime]
theorem aux_mem_lem_2534 {a : aux_sym_5046 D.n (aux_sym_1633 p)} (h : a ∈ aux_sym_2902 D p) (k : ℕ) : a ^ k ∈ aux_sym_2902 D p :=
  Nat.rec (pow_zero a ▸ K.aux_mem_lem_1902 K.aux_lem_10156) (fun k ih => pow_succ a k ▸ K.aux_mem_lem_2510 ih h) k
theorem aux_lem_25683 {k : aux_sym_5046 D.n (aux_sym_1633 p)} (h3 : 3 < p) (h : k ∈ aux_sym_8795 D p 3) : AuxNs3969 1 k :=
  aux_lem_14767 one_pos (K.aux_eq_lem_4967 h3 h.1) fun q => ⟨aux_lem_10046 (aux_lem_12701 h q).1 1, aux_lem_10046 (aux_lem_12701 h q).2 1⟩
theorem AuxStruct50.aux_decl_7 {C : D.AuxNs171} {e : aux_sym_6649 D C p} {P : aux_sym_3628 e} {b γ} (h : AuxStruct50 P b γ) : P.AuxNs149 :=
  let ⟨_, _, _, _, _, _, _, a, _⟩ := h.2.1
  a.2.1
end

theorem aux_sym_4127 (grp : auxDef_14198) (aux_sym_9570 : auxDef_4023) (red : auxDef_12687) (rat : auxDef_4220) (aux_sym_6291 : finsetCardDef_4) : auxDef_5794 := fun D C g aux_sym_10991 => by
  obtain ⟨c1, h1, grp⟩ := grp D C g aux_sym_10991
  obtain ⟨c2, -, aux_sym_9570⟩ := aux_sym_9570 D C g aux_sym_10991
  obtain ⟨aux_sym_10146, -, red⟩ := red D C g aux_sym_10991
  obtain ⟨aux_sym_10046, -, rat⟩ := rat D C g aux_sym_10991
  obtain ⟨aux_sym_4544, -, aux_sym_6291⟩ := aux_sym_6291 D C g aux_sym_10991
  refine ⟨c1 + c2 + aux_sym_10146 + aux_sym_10046 + aux_sym_4544 + 3, by omega, fun p _ e eg hc P b γ bs q => by_contra fun aux_sym_1793 => ?_⟩
  obtain ⟨-, sub, -, -, tau⟩ := grp p e eg (by omega)
  replace aux_sym_9570 := fun a h => aux_lem_21868 ((aux_sym_9570 p e eg (by omega)).2 a h).1 q
  have aux_sym_838 : 3 < p := by omega
  have h_step_28931 := bs.2.2.2.1
  have u : (aux_sym_9261 D.L ℚ).det ≠ 0 := L.det_ne_zero_lem_7 D.mem
  obtain ⟨s, z, h, aux_sym_7167, aux_sym_4350, aux_sym_1545, e1, aux_sym_5336, aux_sym_5555, aux_sym_725, aux_sym_5151, -⟩ := poly_exp_eq_zero_of_det_lem u (aux_sym_9570 γ h_step_28931.1)
  obtain ⟨τ, h_step_31902, h_step_21510, h_step_5878⟩ := tau q h aux_sym_7167
  obtain ⟨aux_sym_7635, h_step_33880⟩ := K.aux_eq_lem_11680 aux_sym_838 (sub h_step_31902)
  have aux_sym_4725 : ∀ j : ℕ, τ ^ j * τ⁻¹ ^ j = 1 := fun j => by
    rw [← (show Commute τ τ⁻¹ from aux_sym_7635.trans (mul_eq_one_comm.1 aux_sym_7635).symm).mul_pow, aux_sym_7635, one_pow]
  have aux_sym_5959 : ∀ j : ℕ, γ ^ j * γ⁻¹ ^ j = 1 := fun j => by
    rw [← (show Commute γ γ⁻¹ from (K.aux_eq_lem_4967 aux_sym_838 h_step_28931.1).trans (K.aux_eq_lem_16587 aux_sym_838 h_step_28931.1).symm).mul_pow, K.aux_eq_lem_4967 aux_sym_838 h_step_28931.1, one_pow]
  obtain ⟨l, aux_sym_7933, l1, h_step_54193⟩ : ∃ l : ℚ_[q.1.1], l ≠ 0 ∧ ‖l‖ < 1 ∧ aux_sym_1686 q τ *ᵥ z = l • z := by
    have h0 : (q.1.1 : ℚ_[q.1.1]) ≠ 0 := Nat.cast_ne_zero.2 q.1.2.ne_zero
    exact ⟨_, zpow_ne_zero _ h0, (norm_zpow _ _).trans_lt (zpow_lt_one₀ (norm_pos_iff.2 h0) Padic.norm_p_lt_one (by omega)),
      h_step_5878 z 2 (by exact_mod_cast aux_sym_4350)⟩
  have h_step_25731 : ∀ j : ℕ, aux_sym_1686 q (τ ^ j) *ᵥ z = l ^ j • z := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, map_mul, ← mulVec_mulVec, h_step_54193, mulVec_smul, ih, smul_smul, pow_succ']
  have h_step_3669 : Commute (aux_sym_1686 q τ) s := aux_eq_lem_5356 aux_sym_7167 fun i x a => by
    have : ad D.L _ h *ᵥ s *ᵥ x = (i : ℚ_[q.1.1]) • s *ᵥ x := by rw [mulVec_mulVec, ← aux_sym_5336.eq, ← mulVec_mulVec, a, mulVec_smul]
    rw [← mulVec_mulVec, ← mulVec_mulVec, show aux_sym_1686 q τ *ᵥ x = _ from h_step_5878 x i a, show aux_sym_1686 q τ *ᵥ s *ᵥ x = _ from h_step_5878 _ i this,
      mulVec_smul]
  have aux_sym_8729 : ∀ t t' : ℚ_[q.1.1], exp (t • ad D.L _ z) * exp (t' • ad D.L _ z) = exp ((t + t') • ad D.L _ z) := fun t t' => by
    rw [add_smul, IsNilpotent.exp_add_of_commute (((Commute.refl _).smul_left t).smul_right t') (aux_sym_1545.smul t) (aux_sym_1545.smul t')]
  have aux_sym_5471 : ∀ k : ℕ, aux_sym_1686 q (γ ^ k) = s ^ k * exp ((k : ℚ_[q.1.1]) • ad D.L _ z) := fun k => by
    rw [map_pow, e1, (aux_sym_5566.aux_sym_5531.exp_lem_35 aux_sym_5555).mul_pow]
    congr 1
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, Nat.cast_succ, ← aux_sym_8729, one_smul]
  have aux_sym_5185 : ∀ j k : ℕ, aux_sym_1686 q (τ ^ j * γ ^ k * τ⁻¹ ^ j) = aux_sym_1686 q (γ ^ k) * exp ((k * l ^ j - k) • ad D.L _ z) := fun j k => by
    have : aux_sym_1686 q (τ ^ j) * exp ((k : ℚ_[q.1.1]) • ad D.L _ z) = exp ((k * l ^ j) • ad D.L _ z) * aux_sym_1686 q (τ ^ j) :=
      AuxNs2718.aux_sym_1933 (by rw [Matrix.mul_smul, (aux_sym_9570 _ (aux_mem_lem_2534 (sub h_step_31902) j)).2, h_step_25731, L.aux_sym_8511, mul_smul, Matrix.smul_mul (k : ℚ_[q.1.1])])
        (aux_sym_1545.smul _) (aux_sym_1545.smul _)
    rw [map_mul, map_mul, aux_sym_5471, ← Matrix.mul_assoc, show aux_sym_1686 q (τ ^ j) * s ^ k = s ^ k * aux_sym_1686 q (τ ^ j) from
      map_pow (aux_sym_1686 q) τ j ▸ (h_step_3669.pow_pow j k).eq, Matrix.mul_assoc (s ^ k), this, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, aux_sym_4725,
      map_one, Matrix.mul_one, Matrix.mul_assoc, aux_sym_8729, add_sub_cancel]
  obtain ⟨r, aux_sym_6612, hr⟩ := exp_le_lem_265 aux_sym_1545
  obtain ⟨m, hm⟩ := small q.1.1 r
  have aux_sym_9054 : ∀ j k : ℕ, AuxNs3969 (q.1.1 ^ m) (τ ^ j * γ ^ k * τ⁻¹ ^ j) := fun j k => by
    have e2 : τ ^ j * γ ^ k * τ⁻¹ ^ j * (τ ^ j * γ⁻¹ ^ k * τ⁻¹ ^ j) = 1 :=
      (map_mul (aux_sym_4629 (aux_sym_4725 j) (mul_eq_one_comm.1 (aux_sym_4725 j))) _ _).symm.trans (by rw [aux_sym_5959, map_one])
    refine aux_lem_14767 (pow_pos q.1.2.pos m) e2 fun q' => ?_
    have aux_sym_8407 := aux_iff_lem_2030.1 ((aux_lem_12701 h_step_28931 q').1.pow k)
    have aux_sym_6691 := aux_iff_lem_2030.1 ((aux_lem_12701 h_step_28931 q').2.pow k)
    by_cases a : q' = q
    · subst a
      have t1 : ‖(k * l ^ j - k : ℚ_[q'.1.1])‖ ≤ 1 := (aux_sym_3742 _ _).trans (max_le
        ((norm_mul _ _).trans_le (mul_le_one₀ (aux_sym_10707 _ k) (norm_nonneg _) ((norm_pow _ _).trans_le
          (pow_le_one₀ (norm_nonneg _) l1.le)))) (aux_sym_10707 _ k))
      have aux_sym_7858 := congrArg (aux_sym_1686 q') e2
      rw [map_mul, map_one, aux_sym_5185] at aux_sym_7858
      rw [aux_sym_5185, ← left_inv_eq_right_inv (b := exp (-(k * l ^ j - k) • ad D.L _ z) * aux_sym_1686 q' (γ⁻¹ ^ k)) (by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (aux_sym_1686 q' _), ← map_mul, mul_eq_one_comm.1 (aux_sym_5959 k), map_one, Matrix.one_mul, aux_sym_8729,
          neg_add_cancel, zero_smul, IsNilpotent.exp_zero]) aux_sym_7858]
      exact ⟨fun a b => ((aux_sym_8407.mul (hr _ t1) one_pos.le aux_sym_6612).smul _ a b).trans (by rwa [one_mul]),
        fun a b => (((hr _ ((norm_neg _).trans_le t1)).mul aux_sym_6691 aux_sym_6612 one_pos.le).smul _ a b).trans (by rwa [mul_one])⟩
    · have t1 : aux_sym_1686 q' τ = 1 := h_step_21510 q' a
      have t2 : aux_sym_1686 q' τ⁻¹ = 1 := by rw [← Matrix.one_mul (aux_sym_1686 q' _), ← t1, ← map_mul, aux_sym_7635, map_one, t1]
      simp only [map_mul, map_pow (aux_sym_1686 q') τ, map_pow (aux_sym_1686 q') τ⁻¹, t1, t2, one_pow, Matrix.one_mul, Matrix.mul_one]
      exact ⟨aux_lem_10046 aux_sym_8407 _, aux_lem_10046 aux_sym_6691 _⟩
  obtain ⟨B, aux_sym_6291⟩ := aux_sym_6291 p e eg (by omega) (q.1.1 ^ m) 3 1
  obtain ⟨i, -, j, -, ne, κ, h_step_29649, h_step_17050, h_step_25330, -⟩ := aux_sym_6291 γ 1 ℕ (Finset.range (B + 1)) (fun _ => P) (fun j => τ⁻¹ ^ j)
    ⟨three_pos, dvd_rfl, K.aux_sym_10146 aux_sym_838⟩ (by simp) (K.aux_mem_lem_1902 K.aux_lem_10156) fun i _ => ⟨(rat p e eg (by omega) P b γ bs).1,
      by rw [aux_eq_lem_9541]; exact ((red p e eg (by omega)).1 P bs.aux_decl_7).1, aux_mem_lem_2534 h_step_33880 i, fun k => by rw [inv_eq_left_inv (aux_sym_4725 i)]; exact aux_sym_9054 i k,
      by rw [inv_eq_left_inv (aux_sym_4725 i), Matrix.mul_one, aux_sym_4725]; exact aux_lem_25683 aux_sym_838 K.aux_mem_lem_2615⟩
  have f := congrArg (fun x => ‖aux_sym_1686 q (τ ^ i) *ᵥ x‖) (aux_lem_11789 u (aux_sym_9570 _ (sub h_step_17050)) (aux_sym_5151 _ (Commute.map h_step_25330 (aux_sym_1686 q))))
  simp only [inv_eq_left_inv (aux_sym_4725 j)] at f
  rw [mulVec_mulVec, ← map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_4725, Matrix.one_mul, map_mul, ← mulVec_mulVec,
    aux_sym_4879.aux_sym_369 (aux_iff_lem_2030.1 (aux_lem_12701 h_step_29649 q).1) (aux_iff_lem_2030.1 (aux_lem_12701 h_step_29649 q).2) (by rw [← map_mul, K.aux_eq_lem_16587 aux_sym_838 h_step_29649.1, map_one]), h_step_25731, h_step_25731, norm_smul,
    norm_smul, norm_pow, norm_pow] at f
  exact ne (pow_right_injective₀ (norm_pos_iff.2 aux_sym_7933) l1.ne (mul_right_cancel₀ (norm_ne_zero_iff.2 (mt aux_sym_725 aux_sym_1793)) f)).symm

section
variable {p : ℕ} {e : Loc p} {b h : aux_sym_5046 e.s.N e.K}
theorem aux_eq_lem_13654 (σb : b.map e.σ = b) (N : ℕ) : (b ^ N).map e.σ = b ^ N := (map_pow e.σ.mapMatrix b N).trans (congrArg (· ^ N) σb)
theorem aux_eq_lem_11423 (u : IsUnit b) (σb : b.map e.σ = b) : b⁻¹.map e.σ = b⁻¹ := (map_inv' u e.σ.toRingHom).trans (congrArg _ σb)
theorem aux_eq_lem_4911 (σb : b.map e.σ = b) (h_step_37364 : h.map e.σ = h) (N : ℕ) : e.aux_sym_6220 b N h = b ^ N * h := by
  induction N with
  | zero => rw [pow_zero, Matrix.one_mul]; rfl
  | succ N ih => rw [Loc.aux_sym_6220, ih, Matrix.map_mul, aux_eq_lem_13654 σb, h_step_37364, pow_succ', Matrix.mul_assoc]
theorem Loc.AuxNs4741.left {h'} (x : e.AuxNs4741 h h') (g) : e.AuxNs4741 (g * h) (g * h') := let ⟨k, a, b⟩ := x
  ⟨k, a, by rw [b, Matrix.mul_assoc]⟩
theorem exists_of_prime_lem [hp : Fact p.Prime] (h : aux_sym_5046 e.s.N e.K) : ∃ N, e.aux_sym_1601 N h := by
  obtain ⟨N, hN⟩ := aux_decl_977 (p := p) e.v.ν (e.C h)
  refine ⟨N, fun i j => (e.aux_sym_3482 _).2 (show e.v.ν ((p : ℂ) ^ N * e.C h i j) ≤ 1 from ?_)⟩
  rw [map_mul, map_pow, e.v.hp.2, inv_pow]
  exact inv_mul_le_one_of_le₀ (hN i j) (by positivity)
end
theorem aux_sym_7539 {n : ℕ} {R : Type} [CommRing R] {g x : aux_sym_5046 n R} (u : IsUnit g) (h : Commute g x) : Commute g⁻¹ x := by
  obtain ⟨g, rfl⟩ := u
  rw [← Matrix.coe_units_inv]
  exact h.units_inv_left

theorem aux_sym_8436 (para : auxDef_2314) (aux_sym_886 : auxDef_4256) (grp : auxDef_14198) (red : auxDef_12687) (aux_sym_847 : auxDef_996) (aux_sym_2177 : ringHomDef_156) (rat : auxDef_4220) (aux_sym_6291 : auxDef_1768) : auxDef_12168 :=
    fun D C g aux_sym_10991 => by
  obtain ⟨c0, -, para⟩ := para g.toAuxStruct242
  obtain ⟨c1, -, grp⟩ := grp D C g aux_sym_10991
  obtain ⟨c2, -, red⟩ := red D C g aux_sym_10991
  obtain ⟨aux_sym_10146, -, aux_sym_847⟩ := aux_sym_847 D C g aux_sym_10991
  obtain ⟨aux_sym_10046, -, aux_sym_2177⟩ := aux_sym_2177 D C g aux_sym_10991
  obtain ⟨aux_sym_4544, -, rat⟩ := rat D C g aux_sym_10991
  obtain ⟨aux_sym_6327, -, aux_sym_6291⟩ := aux_sym_6291 D C g aux_sym_10991
  obtain ⟨aux_sym_6317, -, aux_sym_886⟩ := aux_sym_886 D C g aux_sym_10991
  refine ⟨c0 + c1 + c2 + aux_sym_10146 + aux_sym_10046 + aux_sym_4544 + aux_sym_6327 + aux_sym_6317 + 3, by omega, fun p _ e eg hc P b γ bs => ?_⟩
  obtain ⟨gp, sub, aux_sym_9054, -⟩ := grp p e eg (by omega)
  have gi := gp _ (.inl (.inr rfl))
  obtain ⟨-, r2, -⟩ := red p e eg (by omega)
  obtain ⟨n1, aux_sym_6544⟩ := aux_sym_847 p e eg (by omega)
  obtain ⟨Y, aux_sym_886⟩ := aux_sym_886 p e eg (by omega)
  replace rat := (rat p e eg (by omega) P b γ bs).2.1
  replace aux_sym_2177 := aux_sym_2177 p e eg (by omega) 1
  rw [pow_one, pow_one] at aux_sym_2177
  obtain ⟨-, ⟨h₀, -, -, -, m0⟩, σb, h_step_28931, aux_sym_4629, wn⟩ := bs
  have aux_sym_838 : 3 < p := by omega
  have σ := e.hH.1
  have hγ := aux_mem_lem_2506 (e := e) h_step_28931
  have aux_sym_4960 : ∀ {P Q : aux_sym_3628 e}, aux_sym_7106 P Q → aux_sym_7106 Q P := fun a => (n1 _ _ a).1
  have tr : ∀ {P Q T : aux_sym_3628 e}, aux_sym_7106 P Q → aux_sym_7106 Q T → aux_sym_7106 P T := fun a b => (n1 _ _ a).2.1 _ (.inl b)
  have hk : ∀ {P Q : aux_sym_3628 e} {η}, η ∈ e.aux_sym_6952 → aux_sym_7106 P Q → aux_sym_7106 (P.aux_decl_212 η) (Q.aux_decl_212 η) := fun m a => (n1 _ _ a).2.2.1 _ m
  have fr : ∀ {P Q : aux_sym_3628 e} g, aux_sym_7106 P Q → aux_sym_7106 (P.aux_sym_53 g) (Q.aux_sym_53 g) := fun g a => (n1 _ _ a).2.2.2.1 g
  suffices ∀ η j, AuxStruct23 P η j → η * γ = γ * η → ∀ x, x = b ∨ x = j → aux_sym_8373 x from
    ⟨this 1 1 ⟨gi.1, one_mem _, by rw [aux_eq_lem_9541, aux_eq_lem_13736]; exact (aux_sym_6544 _ _ _ m0).1⟩ (by simp) b (.inl rfl),
      fun η j pp => this η j pp.1 pp.2.1 j (.inr rfl)⟩
  intro η j s k x hx
  obtain ⟨aux_sym_2693, h_step_14926, aux_sym_6384, -⟩ := (rat η j s).2 k
  have aux_sym_822 : ∀ g, Commute g b → Commute g j → Commute g x := fun g a a' => hx.elim (· ▸ a) (· ▸ a')
  have aux_sym_3409 := aux_sym_822 b (.refl b) aux_sym_6384.symm
  by_contra aux_sym_1793
  obtain ⟨h, hh⟩ := para p e.toLoc (congrArg AuxStruct292.toAuxStruct242 eg) (by omega) x b j (hx.elim (· ▸ (aux_mem_lem_1077 wn).1) (· ▸ s.2.1))
    (hx.elim (· ▸ σb) (· ▸ h_step_14926)) σb h_step_14926 aux_sym_3409 (aux_sym_822 j aux_sym_6384 (.refl j)) (aux_mem_lem_1077 wn).2 aux_sym_2693 aux_sym_1793
  choose N hN using fun i => exists_of_prime_lem (h₀⁻¹ * h i)
  choose Q y using fun i => aux_sym_886.ex (N i) P h₀ b (h i) m0 (hh i).2.1 (hN i)
  choose h' aux_sym_3042 s1 using fun i => aux_sym_886.mk' _ _ _ _ _ _ m0 (y i)
  choose Q' aux_sym_8218 using fun i => (aux_sym_3042 i).2.elim fun _ a => a.elim fun _ a => (aux_sym_2177 (Q i)).1 _ _ _ a.1
  have fx : ∀ i, aux_sym_7106 (Q' i) ((Q i).aux_decl_212 γ) := fun i => aux_sym_886.uniq _ _ _ _ _ _ _ (aux_sym_886.aux_sym_4629 _ _ _ _ _ _ (y i) aux_sym_4629 (aux_sym_8218 i))
    (aux_sym_886.hk _ _ _ _ γ hγ (y i)) (hk hγ (aux_sym_6544 _ _ _ m0).1) ⟨1, one_mem _, by rw [(hh i).1, Matrix.mul_one]⟩
  have st : ∀ i, aux_sym_7106 ((Q i).aux_decl_212 η) ((Q i).aux_sym_53 j) := fun i => aux_sym_886.uniq _ _ _ _ _ _ _ (aux_sym_886.hk _ _ _ _ η s.1 (y i))
    (aux_sym_886.fr _ _ _ _ j s.2.1 (y i)) s.2.2 (hh i).2.2.1
  have aux_sym_403 : ∀ i, aux_sym_1963 (Q i) γ := fun i => by
    obtain ⟨_, _, _, _, -, -, -, y', u, u', E, m, l, q⟩ := aux_sym_8218 i
    exact ⟨h_step_28931.1, y', u, u', E, m, l, ((r2 _ _).2 (((r2 _ _).2 ((r2 _ _).2 (fx i).1).1).2.1 _ (.inr ((r2 _ _).1 q)))).1⟩
  obtain ⟨M, hM⟩ := (aux_sym_9054 η (sub s.1)).1
  obtain ⟨i, -, i', -, ne, κ, -, h_step_29649, h_step_34223, h_step_965, h_step_40104⟩ := aux_sym_6291 p e eg (by omega) 3 M γ η ℕ (Finset.range ((3 * M * p) ^ aux_sym_6327 + 1)) Q
    (fun _ => 1) ⟨three_pos, dvd_rfl, K.aux_sym_10146 aux_sym_838⟩ (by simp) (sub s.1) fun i _ => ⟨aux_sym_403 i, ((r2 _ _).2 ((st i).1.aux_sym_288 (Q i).E)).1,
      sub gi.1, by rw [inv_one, Matrix.one_mul, Matrix.mul_one]; exact aux_lem_25683 aux_sym_838 h_step_28931,
      by rwa [inv_one, Matrix.one_mul, Matrix.mul_one]⟩
  generalize 1 * κ * (1 : aux_sym_5046 D.n (aux_sym_1633 p))⁻¹ = κ at h_step_29649 h_step_34223 h_step_965 h_step_40104
  have ex : ∀ a ∈ e.aux_sym_6952, aux_sym_22 ((Q i).aux_decl_212 a) (Q i') → ∃! g, g ∈ aux_sym_5566.G e.H ⊤ ⊤ ∧ aux_sym_7106 ((Q i).aux_decl_212 a) ((Q i').aux_sym_53 g) := fun a m r =>
    let ⟨_, m', _⟩ := (aux_sym_6544 _ _ _ (aux_sym_3042 i)).2.2.1 a m
    ((aux_sym_6544 _ _ _ m').2.2.2.2.1 _ _ _ (aux_sym_3042 i')).2 r
  obtain ⟨g, ⟨g1, g2⟩, aux_sym_8244⟩ := ex κ h_step_29649 h_step_40104
  obtain ⟨h3, aux_sym_9946, aux_sym_7098⟩ := (aux_sym_6544 _ _ _ (aux_sym_3042 i)).2.2.1 κ h_step_29649
  obtain ⟨e1, aux_sym_9858⟩ := ((aux_sym_6544 _ _ _ aux_sym_9946).2.2.2.2.1 _ _ _ ((aux_sym_6544 _ _ _ (aux_sym_3042 i')).2.2.2.1 g g1)).1 g2
  have aux_sym_7058 : g.map e.σ = g := by
    have a := (((aux_sym_2177 _).2 _ (((aux_sym_2177 _).2 _ (aux_sym_8218 i)).2.1 κ h_step_29649)).1 _ _ (((aux_sym_2177 _).2 _ (aux_sym_8218 i')).2.2.1 g)).2.2 g2
    have a' := hk (gi.2 _ hγ).2.1 (tr (tr (aux_sym_4960 (hk h_step_29649 (fx i))) a) (fr _ (fx i')))
    rw [aux_eq_lem_12382, aux_eq_lem_12382, ← Matrix.mul_assoc, ← h_step_34223, Matrix.mul_assoc, K.aux_eq_lem_4967 aux_sym_838 h_step_28931.1, Matrix.mul_one,
      show (((Q i').aux_decl_212 γ).aux_sym_53 _).aux_decl_212 γ⁻¹ = (((Q i').aux_decl_212 γ).aux_decl_212 γ⁻¹).aux_sym_53 _ from rfl, aux_eq_lem_12382, K.aux_eq_lem_4967 aux_sym_838 h_step_28931.1, aux_eq_lem_9541] at a'
    exact aux_sym_8244 _ ⟨mem_of_ring_hom_lem_11 two_ne_zero.isUnit e.σ.toRingHom (fun _ _ => Subring.mem_top _) g1, a'⟩
  have gj : Commute g j := by
    have a := tr (hk s.1 g2) (fr g (st i'))
    have a' := tr (hk h_step_29649 (st i)) (fr j g2)
    rw [aux_eq_lem_12382, aux_eq_lem_15775] at a a'
    rw [← h_step_965] at a'
    exact (ex _ ((gi.2 _ h_step_29649).2.2 _ s.1) (a.1.aux_sym_288 (Q i').E)).unique ⟨mul_mem g1 s.2.1, a⟩ ⟨mul_mem s.2.1 g1, a'⟩
  have aux_sym_5889 := aux_sym_822 g (((congrArg (· * g) e1).trans (by rw [aux_sym_7058, Matrix.mul_assoc, (aux_lem_26682 σ g1).2.2, Matrix.mul_one])).symm) gj
  have bN := fun N => pow_mem (aux_mem_lem_1077 wn).1 N
  have aux_sym_4813 := ((((s1 i).trans aux_sym_7098).trans aux_sym_9858).trans ((s1 i').symm.left g)).left (b ^ N i)⁻¹
  rw [aux_eq_lem_4911 σb (hh i).1, aux_eq_lem_4911 σb (hh i').1, ← Matrix.mul_assoc, (aux_lem_26682 σ (bN _)).2.2, Matrix.one_mul, ← Matrix.mul_assoc g,
    ← Matrix.mul_assoc] at aux_sym_4813
  have t1 := mul_mem (aux_lem_26682 σ (bN (N i))).1 (mul_mem g1 (bN (N i')))
  have t2 : ((b ^ N i)⁻¹ * (g * b ^ N i')).map e.σ = (b ^ N i)⁻¹ * (g * b ^ N i') := by
    rw [Matrix.map_mul, Matrix.map_mul, aux_sym_7058, aux_eq_lem_13654 σb, aux_eq_lem_11423 (of_subring_lem_10 σ (bN _)) (aux_eq_lem_13654 σb _)]
  have aux_sym_9222 := (aux_sym_7539 (of_subring_lem_10 σ (bN (N i))) (aux_sym_3409.pow_left _)).mul_left (aux_sym_5889.mul_left (aux_sym_3409.pow_left (N i')))
  rcases ne.lt_or_gt with lt | lt
  · exact (hh i).2.2.2 i' lt _ t1 t2 aux_sym_9222 aux_sym_4813
  · have := (aux_sym_4813.left ((b ^ N i)⁻¹ * (g * b ^ N i'))⁻¹).symm
    rw [← Matrix.mul_assoc, (aux_lem_26682 σ t1).2.2, Matrix.one_mul] at this
    exact (hh i').2.2.2 i lt _ (aux_lem_26682 σ t1).1 (aux_eq_lem_11423 (of_subring_lem_10 σ t1) t2) (aux_sym_7539 (of_subring_lem_10 σ t1) aux_sym_9222) this

end aux_sym_6671.aux_sym_4504
