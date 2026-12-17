import Proofs.Galois.GaloisMatrixDetNeZero
import Proofs.Matrix.MatrixFinrankSubmodule38

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_10271
open Matrix Module Complex aux_sym_6671.L aux_sym_6671.Top.U IntermediateField
open AuxNs5964 (aux_sym_5908 aux_sym_638)
open aux_sym_7836 (AuxNs5604)
open AuxNs6498 (aux_sym_10430)
open aux_sym_9078 (aux_sym_5591)
open aux_sym_2902.aux_sym_6501 (aux_le_lem_4116 aux_le_lem_1669)

def aux_sym_1965 (S : aux_sym_10109) : Prop := ∀ D, Top.auxDef_13952 D → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ ∀ p (v : AuxNs5604 p) x δ, c < p → AuxNs2424.aux_sym_7783 v → v.σ ζ = ζ →
  D.aux_sym_3590 x → aux_sym_7723 D v x δ → ∀ x' u, (S.C D).AuxNs1714 v.σ x x' u → ∃ α, (∃ j, aux_sym_10430 D D (p ^ j) α) ∧ AuxNs6498.aux_sym_79 α x = x' ∧
    ∀ d β, Nat.Coprime d p → aux_sym_10430 D D d β → AuxNs6498.aux_sym_79 β x' = x → ∀ (z : aux_sym_3583 D.n ℂ) (k : ℤ) (a : ℂ), z ≠ 0 →
      ad D.L ℂ (I • aux_sym_135 x) *ᵥ z = (k : ℂ) • z → AuxNs6498.aux_decl_38 (β * α) *ᵥ z = a • z → v.ν a = v.ν p ^ k
def detNormDef_2 : Prop := ∀ (D : AuxStruct54), ∀ x ∈ D.X, ∀ δ, D.Hom D δ → δ.det ≠ 0 → aux_sym_4062 δ *ᵥ x = x → (minpoly ℚ δ).Separable ∧ ∀ b ∈ aux_sym_638 δ, ‖b‖ = 1

theorem AuxNs4222.aux_lem_9 {Y Y' M M' T} (h : AuxNs4222 Y M) (h' : AuxNs4222 Y' M') (a : M ∣ T) (b : M' ∣ T) (t : 0 < T) : AuxNs4222 (Y ∪ Y') T :=
  ⟨t, fun l O σ p v i d x m => m.elim (h.2 l O σ p v i (fun e => d (e.trans a)) x) (h'.2 l O σ p v i (fun e => d (e.trans b)) x)⟩
theorem aux_sym_4935 {κ : Type} {x : κ → ℂ} (h : x ≠ 0) {σ τ : aux_sym_5908} (e : ∀ i j, σ (x i / x j) = τ (x i / x j)) :
    aux_sym_5591 (fun i => σ (x i)) fun i => τ (x i) := by
  obtain ⟨j, a : x j ≠ 0⟩ := Function.ne_iff.1 h
  have b := (map_ne_zero τ).2 a
  exact ⟨τ (x j) / σ (x j), div_ne_zero b ((map_ne_zero σ).2 a), funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← map_div₀, e, map_div₀, div_mul_cancel₀ _ b]⟩
theorem aux_sym_373 (C C₀ c n : ℕ) (c0 : 0 < C₀) : ∃ a : ℕ, ∀ d N q E : ℕ, 0 < d → 0 < N → N ≤ C * E ^ 2 → E ≤ ((q * 2) ^ n) ^ n →
    q ≤ (⌈Real.log (C₀ * N : ℕ)⌉₊ + d + 2) ^ c → (N : ℝ) ≤ (d * Real.log (3 * N) + 2) ^ a := by
  refine ⟨C + ((C₀ + 1 + 1 + 1 + 1) * c + 1) * n * n * 2, fun d N q E d0 aux_sym_3759 h1 h2 h3 => ?_⟩
  obtain ⟨l1, aux_sym_1247⟩ := aux_sym_3425 aux_sym_3759
  have d1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 d0
  have t := (Nat.ceil_lt_add_one (Real.log_natCast_nonneg (C₀ * N))).le
  generalize ⌈Real.log (C₀ * N : ℕ)⌉₊ = m at t h3
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 c0.ne') (Nat.cast_ne_zero.2 aux_sym_3759.ne')] at t
  have aux_sym_2187 := Real.log_le_sub_one_of_pos (Nat.cast_pos.2 c0)
  have x1 : Real.log N ≤ (d * Real.log (3 * N) + 2) ^ 1 := by nlinarith
  have aux_sym_9368 : (d : ℝ) + 2 ≤ (d * Real.log (3 * N) + 2) ^ 1 := by nlinarith
  have x0 : 2 ≤ d * Real.log (3 * N) + 2 := by nlinarith
  generalize d * Real.log (3 * N) + 2 = X at *
  have aux_sym_2778 : (q : ℝ) ≤ _ := (show (q : ℝ) ≤ (m + d + 2 : ℝ) ^ c by exact_mod_cast h3).trans (aux_le_lem_1669 (by positivity)
    (le_trans (by linarith) (aux_le_lem_4116 x0 (aux_le_lem_4116 x0 (aux_sym_10746 x0 C₀) x1) aux_sym_9368)) c)
  have y2 : (E : ℝ) ≤ _ := (show (E : ℝ) ≤ ((q * 2 : ℝ) ^ n) ^ n by exact_mod_cast h2).trans (aux_le_lem_1669 (by positivity)
    (aux_le_lem_1669 (by positivity) ((mul_le_mul aux_sym_2778 x0 zero_le_two (by positivity)).trans_eq (pow_succ X _).symm) n) n)
  rw [pow_add]
  exact (show (N : ℝ) ≤ C * (E : ℝ) ^ 2 by exact_mod_cast h1).trans
    (mul_le_mul (aux_sym_10746 x0 C) (aux_le_lem_1669 (by positivity) y2 2) (by positivity) (by positivity))
theorem aux_lem_14459 {p : ℕ} (v : AuxNs5604 p) {k : ℤ} (h : |k| ≤ 1) {a : ℂ} (e : v.ν a = v.ν p ^ k) : v.ν (p * a) ≤ 1 := by
  have := v.ν.pos (Nat.cast_ne_zero.2 v.hp.1.ne_zero)
  rw [map_mul, e, ← zpow_one_add₀ this.ne']
  exact zpow_le_one₀ this (AuxNs5964.aux_lem_102 v).le (by have := abs_le.1 h; omega)
theorem aux_lem_12298 {D : AuxStruct54} (α β : aux_sym_5046 D.n ℚ) (x) : AuxNs6498.aux_sym_79 (α * β) x = AuxNs6498.aux_sym_79 α (AuxNs6498.aux_sym_79 β x) :=
  (congrArg (· *ᵥ x) (aux_eq_lem_15563 α β)).trans (mulVec_mulVec _ _ _).symm
theorem aux_lem_23535 {D : AuxStruct54} {α β : aux_sym_5046 D.n ℚ} (h : α * β = 1) (x) : AuxNs6498.aux_sym_79 α (AuxNs6498.aux_sym_79 β x) = x :=
  (aux_lem_12298 α β x).symm.trans (h ▸ (congrArg (· *ᵥ x) aux_eq_lem_4667).trans (one_mulVec x))

theorem aux_lem_13135 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_712 : aux_sym_9078.aux_sym_7320.AuxNs1892) (f1 : aux_sym_2859.aux_sym_5369) (aux_sym_4711 : aux_sym_9078.aux_sym_6091.auxDef_2625) (aux_sym_5985 : aux_sym_9078.aux_sym_6091.auxDef_3853) (ch : E.aux_sym_8136) (pl : AuxNs2424.auxDef_6416)
    (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_1524 : detNormDef_2) (S : aux_sym_10109) (fr : aux_sym_1965 S) {D : AuxStruct54} (aux_sym_10991 : Top.auxDef_13952 D) : finrankDef_5 S D := by
  classical
  obtain ⟨c₀, ζ, h_step_12334, fr⟩ := fr D aux_sym_10991
  obtain ⟨B, a3⟩ := (S.C D).base 3 three_pos dvd_rfl
  obtain ⟨f, aux_sym_1305, h_step_14247, h_step_22422, aux_sym_2616⟩ : ∃ f : Polynomial ℚ, f ≠ 0 ∧ I ∈ f.rootSet ℂ ∧ ζ ∈ f.rootSet ℂ ∧ (S.C D).ζ 3 ∈ f.rootSet ℂ := by
    obtain ⟨f, a, b⟩ : IsAlgebraic ℚ I := (IsIntegral.of_pow two_pos ((congrArg _ I_sq).mpr isIntegral_one.neg)).isAlgebraic
    obtain ⟨⟨g, a', b'⟩, h, a'', b''⟩ := And.intro h_step_12334 a3
    have := mul_ne_zero (mul_ne_zero a a') a''
    exact ⟨_, this, by simp only [Polynomial.mem_rootSet_of_ne this, map_mul, b, b', b'', mul_zero, zero_mul, and_self]⟩
  obtain ⟨M₀, u0⟩ := aux_lem_25419 (f.rootSet_finite ℂ) (fun σ _ => AuxNs5964.aux_decl_216 σ) fun a m => ⟨f, aux_sym_1305, (Polynomial.mem_rootSet.1 m).2⟩
  obtain ⟨c, two⟩ := aux_sym_105 aux_sym_712 f1 aux_sym_4711 aux_sym_5985 ch pl ((f.rootSet ℂ).ncard + (2 * D.n + 1) ^ D.n * D.n)
  have C0 : 0 < M₀ * (6 * c₀.factorial) * ((2 * D.n).factorial * (aux_sym_9261 D.L ℤ).det.natAbs) := by
    have := u0.1; have := Int.natAbs_pos.2 (det_lem_24 D); positivity
  obtain ⟨a, nm⟩ := aux_sym_373 (D.n.factorial * (D.n + 1) ^ D.n * (aux_sym_9261 D.L ℤ).det.natAbs) _ c D.n C0
  obtain ⟨b, g⟩ := aux_sym_712.2 a
  refine ⟨b, fun x k hk cm => ?_⟩
  have ex := (aux_sym_10256 D _ x (aux_lem_4423 (aux_lem_32166 cm.1))).1
  have aux_sym_9054 := Nat.find_spec ex
  have aux_sym_6281 := fun N' => Nat.find_min' ex (m := N')
  generalize Nat.find ex = N at aux_sym_9054 aux_sym_6281
  refine ⟨N, ⟨_, aux_lem_32166 cm.1, (aux_lem_32166 cm.1).2.1, aux_sym_9054⟩, g _ _ ?_⟩
  have aux_sym_7699 : {a | ∃ σ i, aux_sym_260 x σ i = a} = (fun q : aux_sym_3583 D.n ℂ × Fin D.n => q.1 q.2) ''
      (Set.range (aux_sym_260 x) ×ˢ Set.univ) := Set.ext fun a => by simp
  have aux_sym_4598 := (aux_lem_23118 cm).1.prod (Set.finite_univ (α := Fin D.n))
  have aux_sym_2809 : (2 * D.n).factorial * (N * (aux_sym_9261 D.L ℤ).det).natAbs ∣
      M₀ * (6 * c₀.factorial) * ((2 * D.n).factorial * (aux_sym_9261 D.L ℤ).det.natAbs) * N :=
    ⟨M₀ * (6 * c₀.factorial), by rw [Int.natAbs_mul, Int.natAbs_natCast]; ring⟩
  obtain ⟨_, _, two⟩ := two _ _ ((f.rootSet_finite ℂ).union (aux_sym_7699.symm ▸ aux_sym_4598.image _ : {a | ∃ σ i, aux_sym_260 x σ i = a}.Finite))
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left ((congrArg Set.ncard aux_sym_7699).trans_le ((Set.ncard_image_le aux_sym_4598).trans
      (Set.ncard_prod.trans_le (Nat.mul_le_mul (aux_lem_23118 cm).2 (by simp))))) _))
    (fun σ a m => m.imp (AuxNs5964.aux_decl_216 σ) fun ⟨ρ, i, e⟩ => ⟨ρ.trans σ, i, congrArg σ e⟩)
    (u0.aux_lem_9 (det_eq_lem_71 cm aux_sym_9054) (((dvd_mul_right _ _).mul_right _).mul_right N) aux_sym_2809 (mul_pos C0 aux_sym_9054.1))
  have aux_sym_9204 := subset_adjoin ℚ (f.rootSet ℂ ∪ {a | ∃ σ i, aux_sym_260 x σ i = a})
  generalize adjoin ℚ (f.rootSet ℂ ∪ {a | ∃ σ i, aux_sym_260 x σ i = a}) = K at *
  have aux_sym_4128 : ∀ i, aux_sym_135 x i ∈ K := fun i => (congrArg (· ∈ K) (inv_mul_cancel_left₀ I_ne_zero _)).mp
    (mul_mem (inv_mem (aux_sym_9204 (.inl h_step_14247))) (aux_sym_9204 (.inr ⟨.refl ℂ, i, rfl⟩)))
  have step := fun p (v : AuxNs5604 p) (h : ¬ p ∣ _ * N ∧ AuxNs5964.One v K) =>
    have t : ¬ p ∣ 6 * c₀.factorial := fun z => h.1 (((z.mul_left M₀).mul_right _).mul_right N)
    have e := (S.C D).ex 3 v.σ three_pos dvd_rfl (h.2.aux_sym_35 _ (aux_sym_9204 (.inl aux_sym_2616)))
    (e.1 x cm.1).imp fun x' m => And.intro (e.2 _ _ _ m.choose_spec.1 m.choose_spec.2)
      (fr p v x _ (not_le.1 fun z => t ((v.hp.1.dvd_factorial.2 z).mul_left 6)) h.2.1 (h.2.aux_sym_35 _ (aux_sym_9204 (.inl h_step_22422))) cm
        (aux_decl_305 cm aux_sym_9054 v (fun z => t (z.mul_right _)) (fun z => h.1 (((Int.natCast_dvd.1 z).mul_left _).trans aux_sym_2809)) K
          (aux_sym_9204 (.inl h_step_14247)) aux_sym_4128 h.2).choose_spec x' _ m.choose_spec.1)
  obtain ⟨p, p', v, v', pp, h, h', e, le⟩ := two k hk.2.1
  obtain ⟨_, aux_sym_4629, α, ⟨j, hα⟩, rfl, fα⟩ := step p v h
  obtain ⟨_, aux_sym_539, α', ⟨j', hα'⟩, rfl, h_step_24150⟩ := step p' v' h'
  obtain ⟨γ, hγ, eγ⟩ := (B.sep _ aux_sym_4629.2.1 _ aux_sym_539.2.1).1 (aux_lem_29024 (aux_lem_29024 (aux_lem_7253 aux_sym_4629.2.2)
    (aux_sym_4935 (B.model.ne x cm.1) fun i j => e _ (hk.2.2.2 i j))) aux_sym_539.2.2)
  replace eγ : AuxNs6498.aux_sym_79 α' x = AuxNs6498.aux_sym_79 (aux_sym_5088 γ) (AuxNs6498.aux_sym_79 α x) := eγ.trans (congrFun (aux_sym_122.aux_eq_lem_9447 γ) _).symm
  obtain ⟨β, hβ, h_step_11483⟩ := aux_lem_33225 hα
  obtain ⟨β', hβ', h_step_53907⟩ := aux_lem_33225 hα'
  have co := (Nat.coprime_primes v.hp.1 v'.hp.1).2 pp
  have e1 : AuxNs6498.aux_sym_79 (β' * aux_sym_5088 γ) (AuxNs6498.aux_sym_79 α x) = x := by rw [aux_lem_12298, ← eγ, aux_lem_23535 h_step_53907]
  have h_step_29008 : aux_sym_5088 γ⁻¹ * aux_sym_5088 γ = 1 := (aux_eq_lem_10532 γ).2
  replace fα := fα _ _ (by simpa using co.symm.pow_left j') (aux_lem_5129 hβ' (aux_lem_15935 lv hγ)) e1
  replace h_step_24150 := h_step_24150 _ _ (by simpa using co.pow_left j) (aux_lem_5129 hβ (aux_lem_15935 lv (inv_mem hγ)))
    (by rw [aux_lem_12298, eγ, aux_lem_23535 h_step_29008, aux_lem_23535 h_step_11483])
  have hη := aux_lem_5129 (aux_lem_5129 hβ' (aux_lem_15935 lv hγ)) hα
  have h_step_8695 : β * aux_sym_5088 γ⁻¹ * α' * (β' * aux_sym_5088 γ * α) = 1 := by
    rw [mul_assoc β', mul_assoc, ← mul_assoc α', mul_eq_one_comm.1 h_step_53907, one_mul, mul_assoc, ← mul_assoc _ (aux_sym_5088 γ), h_step_29008, one_mul, h_step_11483]
  rw [← aux_lem_12298] at e1
  generalize β' * aux_sym_5088 γ * α = η, β * aux_sym_5088 γ⁻¹ * α' = η' at *
  obtain ⟨s, aux_sym_10648⟩ := aux_sym_1524 D x cm.1 η hη.2.1 (isUnit_det_of_left_inverse h_step_8695).ne_zero e1
  have aux_sym_8320 := complex_eq_lem_184 hη.2.1 e1 (.refl ℂ)
  have ev := fun a (m : a ∈ aux_sym_638 η) => (aux_lem_29810.1 m).elim fun z w => aux_lem_305 (complex_eq_lem_272 cm.1 _) (mem_of_complex_lem_169 aux_sym_8320 a) w.2 w.1
  obtain ⟨A, hA⟩ := aux_sym_10118.1 fun i j => (hη.2.2.choose_spec.2.2.2 i j).1
  obtain ⟨E, aux_sym_5432, aux_sym_10280, E2⟩ := aux_sym_8326 a2 s aux_sym_10648 v v' (fun a m => let ⟨u, u1, u0, k, aux_sym_5336, aux_sym_5555⟩ := ev a m; aux_lem_14459 v aux_sym_5336 (fα u k a u0 aux_sym_5555 u1))
    (fun a m => by
      obtain ⟨u, u1 : aux_sym_3042 ℂ η *ᵥ u = a • u, u0, k, aux_sym_5336, aux_sym_5555⟩ := ev a m
      have t := congrArg (aux_sym_3042 ℂ η' *ᵥ ·) u1
      simp only [mulVec_mulVec, ← eq_of_matrix_lem_643, h_step_8695, aux_eq_lem_9661, one_mulVec, mulVec_smul] at t
      have := h_step_24150 u k a⁻¹ u0 aux_sym_5555 ((eq_inv_smul_iff₀ (norm_ne_zero_iff.1 ((aux_sym_10648 a m).trans_ne one_ne_zero))).2 t.symm)
      exact aux_lem_14459 v' (k := -k) (by rwa [abs_neg]) (by rw [_root_.zpow_neg, ← this, map_inv₀, inv_inv]))
    (j := j + j') (A := (p ^ j' * p' ^ j : ℤ) • A) (Matrix.ext fun i l => by
      have : ((A i l : ℚ) : ℂ) = (((p' ^ j' * 1 * p ^ j : ℕ) * η i l : ℚ) : ℂ) := congrArg _ (congrFun₂ hA i l)
      simp only [map_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast at this ⊢
      rw [this]; ring)
    (κ := fun a => Classical.epsilon fun k : ℤ => v.ν a = v.ν p ^ k) fun a z => wt (complex_eq_lem_272 cm.1 (.refl ℂ)) aux_sym_8320
      fun u k u0 _ u1 aux_sym_8753 => zpow_right_injective₀ (v.ν.pos (Nat.cast_ne_zero.2 v.hp.1.ne_zero)) (AuxNs5964.aux_lem_102 v).ne
        ((fα u k a u0 aux_sym_8753 u1).symm.trans (Classical.epsilon_spec (p := fun k : ℤ => v.ν a = v.ν p ^ k) ⟨k, fα u k a u0 aux_sym_8753 u1⟩))
  obtain ⟨N', n1, aux_sym_6544⟩ := den cm aux_sym_9054 (((v.hp.1.coprime_iff_not_dvd.2 fun z => h.1 (z.mul_left _)).mul_left
    (v'.hp.1.coprime_iff_not_dvd.2 fun z => h'.1 (z.mul_left _))).symm) aux_sym_5432 (by rw [aux_decl_427, ← aux_sym_8511]; exact E2)
  have := hk.2.1
  exact nm _ _ _ _ finrank_pos aux_sym_9054.1 ((aux_sym_6281 N' aux_sym_6544).trans n1) aux_sym_10280 le

theorem aux_lem_484 {D : AuxStruct54} (C : D.AuxNs171) {k y} (h : C.AuxStruct101 k y) : ∃ η, C.AuxNs211 k y η := by
  obtain ⟨j, a : C.θ 3 y j ≠ 0⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y h.1)
  have := h.2.1
  obtain ⟨M, M0, e⟩ := lt_of_complex_lem_29 (Set.finite_range fun i => C.θ 3 y i / C.θ 3 y j) (Set.forall_mem_range.2 fun i =>
    (Algebra.IsAlgebraic.isAlgebraic (⟨_, h.2.2.2 i j⟩ : k)).algHom k.val)
  have m := fun i => mul_mem (k.natCast_mem M) (h.2.2.2 i j)
  obtain ⟨B, hB⟩ := (Set.finite_range fun q : (k →ₐ[ℚ] ℂ) × _ => ‖q.1 ⟨_, m q.2⟩‖).bddAbove
  refine ⟨|B|, abs_nonneg B, M / C.θ 3 y j, div_ne_zero (Nat.cast_ne_zero.2 M0.ne') a, fun i => ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact ⟨m i, e _ ⟨i, rfl⟩, fun σ => (hB ⟨(σ.toRingHom.toRatAlgHom.comp k.val, i), rfl⟩).trans
    (by linarith [le_abs_self B, Real.add_one_le_exp |B|])⟩
theorem aux_lem_2216 (en : Top.auxDef_407) (dg : Top.finrankDef_59) (cd : Top.auxDef_12990) (S : aux_sym_10109) (h : ∀ D, Top.auxDef_13952 D → finrankDef_5 S D) (D : AuxStruct54) : finrankDef_5 S D := by
  obtain ⟨D', α, z, U, l, ⟨-, E, p, s, -⟩, -⟩ := en D
  obtain ⟨a, h⟩ := h D' ⟨E, p, s⟩
  obtain ⟨b, dg⟩ := dg D D' (S.C D) (S.C D') α z l
  obtain ⟨c, cd⟩ := cd D D' α z l
  refine ⟨((b + 1 + 1 + 1) * a + 1 + 1) * c, fun y k i cm => ?_⟩
  obtain ⟨η, hη⟩ := aux_lem_484 _ i
  obtain ⟨k', -, d, i', -⟩ := dg y k η i hη
  obtain ⟨N', x', n'⟩ := h _ k' i' ⟨i'.1, linear_map_iff_lem_11.2 fun φ ψ => by
    have c : ∀ (ψ : ℝ →ₗ[ℚ] ℚ) x, ad D'.L ℚ (ψ ∘ z) *ᵥ α *ᵥ x = 0 := fun ψ x => by
      rw [← aux_eq_lem_3564, ← eq_of_matrix_lem_481, mulVec_mulVec, l.aux_sym_5619.1, zero_mulVec, aux_sym_1870]
    have d : ∀ ψ : ℝ →ₗ[ℚ] ℚ, ψ ∘ (aux_sym_4062 α *ᵥ y + z) = α *ᵥ (ψ ∘ y) + ψ ∘ z := fun ψ => by
      rw [← eq_of_matrix_linear_map_lem_13]; exact funext fun _ => ψ.map_add _ _
    rw [d, d, aux_sym_5935, add_mulVec, mulVec_add, mulVec_add, c, ← aux_sym_10518.aux_sym_1028 l.lie, linear_map_iff_lem_11.1 cm.2, linear_map_iff_lem_11.1 l.aux_sym_5619.2, aux_eq_lem_10312, c]
    simp⟩
  obtain ⟨N, x, n⟩ := cd y i.1 N' x'
  refine ⟨N, x, ?_⟩
  have aux_sym_5270 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have x0 : (2 : ℝ) ≤ finrank ℚ k + 2 := by linarith
  have x1 := x0.trans_eq (pow_one _).symm
  have aux_sym_2778 : (finrank ℚ k' : ℝ) ≤ _ := (show (finrank ℚ k' : ℝ) ≤ b * finrank ℚ k by exact_mod_cast d).trans
    ((mul_le_mul (aux_sym_10746 x0 b) (le_add_of_nonneg_right zero_le_two) aux_sym_5270 (by positivity)).trans_eq (pow_succ _ _).symm)
  have y2 : (N' : ℝ) ≤ _ := (show (N' : ℝ) ≤ (finrank ℚ k' + 2 : ℝ) ^ a by exact_mod_cast n').trans
    (aux_le_lem_1669 (by positivity) (aux_le_lem_4116 x0 aux_sym_2778 x1) a)
  exact_mod_cast (show (N : ℝ) ≤ (N' + 2 : ℝ) ^ c by exact_mod_cast n).trans (aux_le_lem_1669 (by positivity) (aux_le_lem_4116 x0 y2 x1) c)
end aux_sym_6671.aux_sym_10271
