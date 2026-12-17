import Mathlib
import Proofs.Calculus.ComplexDerivFilterLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs1566.K.FinrankComplexNs

open Metric Set Module AuxNs2291 FinrankLinearMapNs2 MatrixDetNs42 AuxNs4438

theorem aux_sym_7090 (r x L : ℝ) (A : ℕ) (hr : 0 < r) (hx : 0 ≤ x) (hL : x ≤ L) (hA : L / r < A) :
    ∃ i : Fin A, (i : ℝ) * r ≤ x ∧ x < i * r + r := by
  have h0 : 0 ≤ x / r := by positivity
  have h1 : ⌊x / r⌋₊ < A := (Nat.floor_lt h0).2 (lt_of_le_of_lt (by gcongr) hA)
  refine ⟨⟨_, h1⟩, (le_div_iff₀ hr).1 (Nat.floor_le h0), ?_⟩
  have := (div_lt_iff₀ hr).1 (Nat.lt_floor_add_one (x / r))
  show x < (⌊x / r⌋₊ : ℝ) * r + r
  linarith

theorem aux_sym_5798 (h2 : aux_sym_2033) (h3 : aux_sym_8014) : ∃ (n : ℕ) (D : Fin n → AuxStruct76 ℂ), n ≤ 65536 ^ 100 ∧ (∀ i, aux_sym_8100 (D i)) ∧
    ∀ z : ℂ, |z.re| < 1 → 3 / 4 < z.im → ∃ i, z ∈ (D i).U := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 10 ^ 226 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / 10 ^ 224 / 2 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have h_step_25218 : 20 / r < A := by rw [hA, hr]; norm_num
  have hd : ∀ p : Fin A × Fin A, ∃ D, aux_sym_8100 D ∧ (3 / 4 + (p.2 : ℝ) * r ≤ 20 →
      ball (⟨-1 + (p.1 : ℝ) * r, 3 / 4 + (p.2 : ℝ) * r⟩ : ℂ) (2 * r) ⊆ D.U) := by
    intro p
    by_cases h : 3 / 4 + (p.2 : ℝ) * r ≤ 20
    · obtain ⟨D, hD, hb⟩ := h2 ⟨-1 + (p.1 : ℝ) * r, 3 / 4 + (p.2 : ℝ) * r⟩
        (le_add_of_nonneg_right (by positivity)) h
      exact ⟨D, hD, fun _ => by rw [show 2 * r = 1 / 10 ^ 224 by rw [hr]; ring]; exact hb⟩
    · obtain ⟨D, hD, -⟩ := h3 0
      exact ⟨D, hD, fun h' => absurd h' h⟩
  choose D₁ h_step_41229 hb₁ using hd
  choose D₂ h_step_1551 hb₂ using fun k : Fin 17 => h3 (-1 + (k : ℝ) * (1 / 8))
  let e := Fintype.equivFin ((Fin A × Fin A) ⊕ Fin 17)
  refine ⟨_, fun i => Sum.elim D₁ D₂ (e.symm i), ?_, fun i => ?_, fun z aux_sym_10234 hz2 => ?_⟩
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hA]; norm_num
  · show aux_sym_8100 (Sum.elim D₁ D₂ (e.symm i))
    rcases e.symm i with p | k
    · exact h_step_41229 p
    · exact h_step_1551 k
  · obtain ⟨a1, a2⟩ := abs_lt.1 aux_sym_10234
    by_cases h : 20 ≤ z.im
    · obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := aux_sym_7090 (1 / 8) (z.re + 1) 2 17 (by norm_num) (by linarith) (by linarith)
        (by norm_num)
      refine ⟨e (.inr k), ?_⟩
      simp only [Equiv.symm_apply_apply, Sum.elim_inr]
      exact hb₂ k ⟨by rw [abs_le]; constructor <;> linarith, h⟩
    · obtain ⟨i, aux_sym_7635, aux_sym_4725⟩ := aux_sym_7090 r (z.re + 1) 20 A hr0 (by linarith) (by linarith) h_step_25218
      obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := aux_sym_7090 r (z.im - 3 / 4) 20 A hr0 (by linarith) (by linarith) h_step_25218
      refine ⟨e (.inl (i, k)), ?_⟩
      simp only [Equiv.symm_apply_apply, Sum.elim_inl]
      refine hb₁ (i, k) (by show 3 / 4 + (k : ℝ) * r ≤ 20; linarith) ?_
      rw [mem_ball, dist_eq_norm]
      refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
      simp only [Complex.sub_re, Complex.sub_im]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith

def aux_sym_1749 (c : ℕ) : ℕ → ℕ → ℕ
  | 0, M => (M + 2) ^ (4 * (M + 1) ^ 2)
  | N + 1, M => (M + 100) ^ c * aux_sym_1749 c N ((M + 100) ^ c)

theorem aux_mono_lem_93 (c N : ℕ) : Monotone (aux_sym_1749 c N) := by
  induction N with
  | zero =>
    intro a b h
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by gcongr))
  | succ N ih =>
    intro a b h
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (ih (Nat.pow_le_pow_left (by omega) _))

theorem aux_le_lem_7811 (c : ℕ) (hc : 1 ≤ c) (N : ℕ) : ∀ M y, (M + 100) ^ (c + 1) ^ N ≤ y →
    aux_sym_1749 c N M ≤ y ^ N * aux_sym_1749 c 0 y := by
  induction N with
  | zero =>
    intro M y h
    rw [pow_zero, pow_one] at h
    rw [pow_zero, one_mul]
    exact aux_mono_lem_93 c 0 (by omega)
  | succ N ih =>
    intro M y h
    have h1 : M + 100 ≤ (M + 100) ^ c := Nat.le_self_pow (by omega) _
    have h2 : (M + 100) ^ c + 100 ≤ (M + 100) ^ (c + 1) := by rw [pow_succ]; nlinarith
    have h3 : ((M + 100) ^ c + 100) ^ (c + 1) ^ N ≤ y := by
      refine (Nat.pow_le_pow_left h2 _).trans ?_
      rwa [← pow_mul, ← pow_succ']
    have h4 : (M + 100) ^ c ≤ y :=
      le_trans (le_trans (by omega) (Nat.le_self_pow (by positivity) _)) h3
    calc aux_sym_1749 c (N + 1) M = (M + 100) ^ c * aux_sym_1749 c N ((M + 100) ^ c) := rfl
      _ ≤ y * (y ^ N * aux_sym_1749 c 0 y) := Nat.mul_le_mul h4 (ih _ y h3)
      _ = _ := by rw [pow_succ' y N, mul_assoc]

theorem aux_lem_324 (c n N M : ℕ) (hc : 1 ≤ c) (hc' : c + 1 ≤ 2 ^ 11) (hn : n ≤ 65536 ^ 100) (hN : N ≤ M) :
    n ^ N * aux_sym_1749 c N (6 * M) ≤ aux_sym_8248 6 (M + 16) := by
  obtain ⟨M', hM'⟩ : ∃ M', M' = 2 ^ (M + 16) := ⟨_, rfl⟩
  have h_step_24407 : M < 2 ^ M := Nat.lt_two_pow_self
  have e1 : M' = 2 ^ M * 65536 := by rw [hM', pow_add]; norm_num
  have hB : aux_sym_6058 M' := by show 65536 ≤ M'; omega
  have aux_sym_8197 : aux_sym_8248 6 (M + 16) = aux_sym_8248 5 M' := by rw [hM']; exact (aux_eq_lem_8616 5 1 _).symm
  have hNM : N ≤ M' := by omega
  have hy : (6 * M + 100) ^ (c + 1) ^ N ≤ aux_sym_8248 2 M' := by
    refine aux_lem_23716 (k := 0) (c := 11) hB (by norm_num) (le_trans (by omega) (aux_le_lem_8309 1 M')) ?_
    calc (c + 1) ^ N ≤ (2 ^ 11) ^ N := Nat.pow_le_pow_left hc' _
      _ = (2 ^ N) ^ 11 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ M' ^ 11 := Nat.pow_le_pow_left (by
          have : 2 ^ N ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hN
          omega) _
  obtain ⟨Y, hY⟩ : ∃ Y, Y = aux_sym_8248 2 M' := ⟨_, rfl⟩
  have h_step_5484 : 65536 ≤ Y := by rw [hY]; exact hB.aux_sym_8248 2
  have a1 : n ^ N ≤ aux_sym_8248 4 M' := by
    refine le_trans (aux_lem_23716 (k := 0) (c := 1) hB (by norm_num) (up (k := 0) (c := 100) hB (by norm_num)
      (hn.trans (Nat.pow_le_pow_left hB _))) (by rw [pow_one]; exact hNM)) (aux_le_lem_2757 (by omega) _)
  have a2 : Y ^ N ≤ aux_sym_8248 4 M' := aux_lem_23716 (k := 2) (c := 1) hB (by norm_num)
    (by rw [hY]; exact aux_le_lem_9098 2 _) (by rw [pow_one]; exact hNM.trans (aux_le_lem_8309 2 _))
  have a3 : aux_sym_1749 c 0 Y ≤ aux_sym_8248 4 M' := aux_lem_23716 (k := 2) (c := 3) hB (by norm_num)
    (up (k := 2) (c := 2) hB (by norm_num) (by rw [← hY]; nlinarith)) (by
      rw [← hY]
      have : Y ^ 3 = Y * Y ^ 2 := by ring
      nlinarith)
  rw [aux_sym_8197]
  refine up (k := 4) (c := 3) hB (by norm_num) ?_
  calc n ^ N * aux_sym_1749 c N (6 * M) ≤ aux_sym_8248 4 M' * (aux_sym_8248 4 M' * aux_sym_8248 4 M') :=
        Nat.mul_le_mul a1 ((aux_le_lem_7811 c hc N _ Y (hY ▸ hy)).trans (Nat.mul_le_mul a2 a3))
    _ = _ := by ring

def AuxNs57 (c : ℕ) (D : AuxStruct76 ℂ) : Prop :=
  aux_sym_8530 D 30 complexDef_610 ∧ ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (C : AuxStruct76 X) (ξ : X → X →L[ℝ] X) (b : ℕ → ℕ), Monotone b → aux_sym_8530 C 30 ξ → aux_sym_8569 C b →
      aux_sym_8569 (C.aux_decl_100 D) (fun M => (M + 100) ^ c * b ((M + 100) ^ c))

theorem aux_sym_8097 (h3 : aux_sym_5953) (c N : ℕ) : ∀ D : Fin N → AuxStruct76 ℂ, (∀ i, AuxNs57 c (D i)) →
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : FiniteDimensional ℝ X)
      (C : AuxStruct76 X) (ξ : X → X →L[ℝ] X) (φ : (Fin N → ℂ) →L[ℝ] X), aux_sym_8530 C 30 ξ ∧ aux_sym_8569 C (aux_sym_1749 c N) ∧
      Function.Bijective φ ∧ (∀ z, (∀ i, z i ∈ (D i).U) → φ z ∈ C.U) ∧
      ∀ i d g, aux_sym_7951 (D i) d g → ∃ f, aux_sym_7951 C d f ∧ ∀ z, g (z i) = f (φ z) := by
  induction N with
  | zero =>
    intro D _
    refine ⟨Fin 0 → ℂ, inferInstance, inferInstance, inferInstance, ⟨univ, ∅⟩, fun _ => .id ℝ _,
      .id ℝ _, ⟨⟨isOpen_univ, fun _ h => h.elim⟩, fun _ _ => Function.bijective_id, fun _ h => h.elim,
        ⟨_, .mono (Nat.zero_le _) (.const 0), fun _ _ => le_rfl, fun _ => (toFinite _).isCompact⟩,
        fun _ _ ζ hζ => absurd (Subsingleton.elim _ _) hζ⟩, h3, Function.bijective_id,
      fun _ _ => mem_univ _, fun i => i.elim0⟩
  | succ N ih =>
    intro D hD
    obtain ⟨X, aux_sym_7635, aux_sym_4725, aux_sym_5959, C, ξ, φ, hN, hK, hφ, hU, hG⟩ := ih (fun i => D i.succ) fun i => hD i.succ
    refine ⟨X × ℂ, inferInstance, inferInstance, inferInstance, C.aux_decl_100 (D 0), _,
      (φ.comp (ContinuousLinearMap.pi fun i : Fin N =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) => ℂ) i.succ)).prod (.proj 0),
      aux_lem_11124 hN (hD 0).1, (hD 0).2 X C ξ _ (aux_mono_lem_93 c N) hN hK, ⟨fun z w h => ?_, fun p => ?_⟩,
      fun z hz => ⟨hU (fun i => z i.succ) fun i => hz i.succ, hz 0⟩, fun i => ?_⟩
    · funext i
      refine Fin.cases (Prod.ext_iff.1 h).2 (fun j => ?_) i
      exact congrFun (hφ.1 (Prod.ext_iff.1 h).1) j
    · obtain ⟨w, hw⟩ := hφ.2 p.1
      exact ⟨Fin.cons p.2 w, Prod.ext hw rfl⟩
    · refine Fin.cases (fun d g hg => ⟨_, aux_lem_22880 hg, fun _ => rfl⟩) (fun j d g hg => ?_) i
      obtain ⟨f, hf, he⟩ := hG j d g hg
      exact ⟨_, aux_lem_28565 hf, fun z => he fun i => z i.succ⟩

end AuxNs1566.K.FinrankComplexNs

namespace AuxNs1566.K

open Set Module AuxNs2291 FinrankLinearMapNs2 MatrixDetNs42 AuxNs4438 FinrankComplexNs

theorem aux_lem_6865 (h3 : aux_sym_5953) (aux_sym_7167 : aux_sym_6704) (aux_sym_4350 : aux_sym_2033) (aux_sym_725 : aux_sym_8014) : auxDef_10674 := by
  intro N
  obtain ⟨n, D, hn, hD, hcov⟩ := aux_sym_5798 aux_sym_4350 aux_sym_725
  choose D' hU hN p1 p2 aux_sym_838 aux_sym_2364 aux_sym_7726 hst using fun i => aux_sym_7167 (D i) (hD i)
  have aux_sym_5952 : IsOpen (complex_aux_3 N).U := by
    show IsOpen {z : Fin N → ℂ | ∀ i, |(z i).re| < 1 ∧ 3 / 4 < (z i).im}
    rw [setOf_forall]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt (f := fun z : Fin N → ℂ => |(z i).re|) (by fun_prop) continuous_const).inter
        (isOpen_lt (g := fun z : Fin N → ℂ => (z i).im) continuous_const (by fun_prop))
  have key : aux_sym_8569 (complex_aux_3 N) (fun M => n ^ N * aux_sym_1749 2000 N (6 * M)) := by
    refine of_i_union_lem_3 (b := fun M => aux_sym_1749 2000 N (6 * M)) (n ^ N)
      (fun k => {z | ∀ i, z i ∈ (D' (finFunctionFinEquiv.symm k i)).U}) (fun z hz => ?_) fun k => ?_
    · choose f hf using fun i => hcov (z i) (hz i).1 (hz i).2
      refine mem_iUnion.2 ⟨finFunctionFinEquiv f, fun i => ?_⟩
      rw [Equiv.symm_apply_apply, hU]; exact hf i
    · obtain ⟨X, aux_sym_7635, aux_sym_4725, aux_sym_5959, C, ξ, φ, hC, hK, hφ, hm, hG⟩ := aux_sym_8097 h3 2000 N
        (fun i => D' (finFunctionFinEquiv.symm k i)) fun i => ⟨hN _, hst _⟩
      refine of_deriv_lem_5 φ 6 (by norm_num) hC.smooth (aux_sym_5952.inter ?_) (fun z hz => hm z hz.2) hφ.1.injOn
        (fun z _ => ⟨φ.differentiableAt, by rw [φ.fderiv]; exact hφ⟩) ?_ hK
      · rw [setOf_forall]
        exact isOpen_iInter_of_finite fun i => (hN _).smooth.1.preimage (continuous_apply i)
      · rintro h ⟨i, f, hf, hh⟩
        have hP : normDef_36 (D' (finFunctionFinEquiv.symm k i)) 6 f := by
          rcases hf with rfl | rfl | rfl | rfl | rfl
          exacts [p1 _, p2 _, aux_sym_838 _, aux_sym_2364 _, aux_sym_7726 _]
        rcases hh with rfl | rfl
        · obtain ⟨g, hg, he⟩ := hG i 6 _ ((iff_of_complex_lem_19 _ _).1 hP).1
          exact ⟨g, hg, fun z _ => he z⟩
        · obtain ⟨g, hg, he⟩ := hG i 6 _ ((iff_of_complex_lem_19 _ _).1 hP).2
          exact ⟨g, hg, fun z _ => he z⟩
  intro M W _ _ _ hM V _ _ _ F hF Z aux_sym_5944
  refine (key M W hM V F hF Z aux_sym_5944).trans (aux_lem_324 2000 n N M (by norm_num) (by norm_num) hn ?_)
  have : finrank ℝ (Fin N → ℂ) = N * 2 := by
    rw [Module.finrank_pi_fintype]; simp
  omega

end AuxNs1566.K
