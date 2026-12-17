import Proofs.Submodule.FinrankSubmoduleFinset2
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero
import Proofs.Submodule.SubmoduleNnrealFinset2

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs1402

open Module AuxNs6291

namespace AuxNs215

theorem aux_le_lem_2730 {s u c : ℝ} (h : ∀ n : ℕ, s * n ^ 2 ≤ u * n ^ 2 + c * (n + 1)) : s ≤ u := by
  by_contra hs
  have hd : 0 < s - u := sub_pos.mpr (not_le.mp hs)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * |c| / (s - u))
  rw [div_lt_iff₀ hd] at hn
  have h1 := h (n + 1)
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h2 : c * (n + 1 + 1) ≤ |c| * (2 * (n + 1)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c))
  have h3 := mul_lt_mul_of_pos_right (show 2 * |c| < (n + 1) * (s - u) by linarith) (show (0 : ℝ) < n + 1 by linarith)
  push_cast at h1
  linarith

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem aux_sym_3679 {ν : aux_sym_3292 L t → F → NNReal} {V : Submodule Ω F} (h0 : aux_sym_2348 ν (⊥ : Submodule Ω F) = 0)
    (hV : 0 < finrank Ω V) {η a₀ : ℝ} (hη : 0 < η) (h : finrankSubmoduleNnrealDef_4 ν V a₀) : ∃ a ≤ a₀, finrankSubmoduleNnrealDef_4 ν V a ∧ ¬finrankSubmoduleNnrealDef_4 ν V (a - η) := by
  by_contra hc
  push Not at hc
  have all : ∀ n : ℕ, finrankSubmoduleNnrealDef_4 ν V (a₀ - n * η) := fun n => by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have := hc _ (sub_le_self _ (by positivity)) ih
      convert this using 1
      push_cast
      ring
  have r : (0 : ℝ) < η * finrank Ω V := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((aux_sym_2348 ν V + a₀ * finrank Ω V) / (η * finrank Ω V))
  have := all n ⊥ bot_le
  rw [div_lt_iff₀ r] at hn
  rw [h0, finrank_bot] at this
  push_cast at this
  linarith

theorem of_submodule_nnreal_lem_6 {ν : aux_sym_3292 L t → F → NNReal} {V : Submodule Ω F} [FiniteDimensional Ω V] {a a' : ℝ} (h : finrankSubmoduleNnrealDef_4 ν V a)
    (ha : a ≤ a') : finrankSubmoduleNnrealDef_4 ν V a' := fun W hW => by
  have r : (finrank Ω W : ℝ) ≤ finrank Ω V := by exact_mod_cast Submodule.finrank_mono hW
  have := h W hW
  nlinarith

theorem finrank_of_submodule_nnreal_lem {ν : aux_sym_3292 L t → F → NNReal} {U V : Submodule Ω F} [FiniteDimensional Ω V] {a η : ℝ} (hη : 0 ≤ η)
    (h : finrankSubmoduleNnrealDef_4 ν V a) (hU : U ≤ V) (hd : aux_sym_2348 ν V - aux_sym_2348 ν U ≤ -((a - η) * (finrank Ω V - finrank Ω U))) :
    finrankSubmoduleNnrealDef_4 ν U (a + η * finrank Ω V) := fun W hW => by
  have := Submodule.finiteDimensional_of_le hU
  rcases hW.eq_or_lt with rfl | hW'
  · simp
  have r : (finrank Ω W : ℝ) + 1 ≤ finrank Ω U := by exact_mod_cast Submodule.finrank_lt_finrank_of_lt hW'
  have h1 := h W (hW.trans hU)
  have h2 : 0 ≤ η * finrank Ω U := by positivity
  have h3 := mul_le_mul_of_nonneg_left r (show 0 ≤ η * finrank Ω V by positivity)
  linarith

variable (C : AuxNs409 L F t)

structure aux_sym_190 : Prop where
  cl : AuxNs2638
  two : 2 ≤ aux_sym_2928 Ω F
  dl : aux_decl_653 L t F F F
  ad : ∀ n ≥ (1 : ℤ), AuxNs1126 (C.ν n) (aux_sym_2217 Ω (n • C.X.K))
  bot : ∀ n ≥ (1 : ℤ), aux_sym_2348 (C.ν n) (⊥ : Submodule Ω F) = 0
  mul : ∀ b, ∀ n ≥ (0 : ℤ), ∀ q ∈ aux_sym_2217 Ω C.X.K, ∀ q' ∈ aux_sym_2217 Ω (n • C.X.K),
    C.ν (n + 1) b (q * q') ≤ C.ν 1 b q * C.ν n b q'
  deg : ∀ n ≥ (1 : ℤ), aux_sym_2348 (C.ν n) (aux_sym_2217 Ω (n • C.X.K)) = C.la + n * (n - 1) / 2 * C.aux_sym_5702

structure aux_sym_8606 (m : ℤ) (B : AuxNs84 Ω F) (c : ℝ) : Prop where
  one : 1 ≤ m
  le : B ≤ m • C.X.K
  deg : 6 * (aux_sym_2928 Ω F : ℤ) - 6 ≤ B.aux_sym_377
  aux_sym_3640 : finrankSubmoduleNnrealDef_4 (C.ν m) (aux_sym_2217 Ω B) c

def AuxNs387 (D : AuxNs84 Ω F) (a : ℝ) : Prop := ∀ m B c, aux_sym_8606 C m B c → aux_sym_8606 C (m + 1) (B + D) (c + a)

def aux_sym_6058 (D : AuxNs84 Ω F) (s : ℝ) : Prop :=
  ∃ c : ℝ, ∀ n : ℕ, s * n ^ 2 ≤ 2 * aux_sym_2348 (C.ν (3 + n)) (aux_sym_2217 Ω ((3 : ℤ) • C.X.K + (n : ℤ) • D)) + c * (n + 1)

variable {C}

theorem aux_sym_6058.mono {D : AuxNs84 Ω F} {s s' : ℝ} (h : aux_sym_6058 C D s) (hs : s' ≤ s) : aux_sym_6058 C D s' :=
  h.imp fun _ hc n => (mul_le_mul_of_nonneg_right hs (by positivity)).trans (hc n)

theorem AuxNs387.aux_decl_214 {D B : AuxNs84 Ω F} {a c : ℝ} {m : ℤ} (h : AuxNs387 C D a) (hB : aux_sym_8606 C m B c) (n : ℕ) :
    aux_sym_8606 C (m + n) (B + (n : ℤ) • D) (c + n * a) := by
  induction n with
  | zero => simpa using hB
  | succ n ih =>
    convert h _ _ _ ih using 1
    · push_cast
      ring
    · push_cast
      module
    · push_cast
      ring

variable [AuxNs699 Ω F] (h : aux_sym_190 C)
include h

theorem aux_sym_190.aux_lem_2 {V : Submodule Ω F} {D : AuxNs84 Ω F} {a : ℝ} (hV : V ≠ ⊥) (hF : aux_sym_311 V D) (hD : D ≤ C.X.K)
    (hN : finrankSubmoduleNnrealDef_4 (C.ν 1) V a) : AuxNs387 C D a := fun m B c hB => by
  have d0 := aux_le_lem_931 h.cl (ne_bot_of_le_ne_bot hV hF.1)
  have d1 := aux_lem_31732 hD
  have d2 := hB.deg
  have d3 := h.two
  have m1 := hB.one
  rw [h.cl.fld_1093] at d1
  have le : B + D ≤ (m + 1) • C.X.K := by
    rw [add_smul, one_smul]
    exact add_le_add hB.le hD
  refine ⟨by omega, le, by rw [AuxNs84.aux_lem_25787]; omega, ?_⟩
  have e : Submodule.map₂ (LinearMap.mul Ω F) V (aux_sym_2217 Ω B) = aux_sym_2217 Ω (B + D) := by
    rw [← Submodule.mul_eq_map₂, hF.mul h.cl C.X (by omega), add_comm]
  have hK := hF.1.trans (aux_le_lem_9854 h.cl.aux_sym_3971 hD)
  have hm := aux_le_lem_9854 h.cl.aux_sym_3971 hB.le
  rw [← e, add_comm c]
  exact h.dl.tensor _ _ _ _ _ _ _ _ (h.dl.sub _ _ _ (h.ad 1 le_rfl) (by rwa [one_smul])) (h.dl.sub _ _ _ (h.ad m m1) hm)
    (h.dl.sub _ _ _ (h.ad (m + 1) (by omega)) (e ▸ aux_le_lem_9854 h.cl.aux_sym_3971 le))
    (fun b v aux_sym_6589 v' hv' => h.mul b m (by omega) v (hK aux_sym_6589) v' (hm hv')) hN hB.aux_sym_3640

theorem aux_sym_190.aux_sym_162 : ∃ c, aux_sym_8606 C 3 ((3 : ℤ) • C.X.K) c :=
  (h.dl.bounded _ _ (h.ad 3 (by norm_num))).imp fun _ hc =>
    ⟨by norm_num, le_rfl, by rw [AuxNs84.aux_lem_9692, h.cl.fld_1093]; omega, hc⟩

theorem aux_sym_190.aux_decl_128 {B : AuxNs84 Ω F} (hB : 6 * (aux_sym_2928 Ω F : ℤ) - 6 ≤ B.aux_sym_377) :
    (finrank Ω (aux_sym_2217 Ω B) : ℝ) = B.aux_sym_377 + 1 - aux_sym_2928 Ω F := by
  have := h.two
  exact_mod_cast h.cl.fld_1690 Ω F B (by omega)

theorem aux_sym_190.aux_sym_363 {D : AuxNs84 Ω F} {a : ℝ} (hD : AuxNs387 C D a) : aux_sym_6058 C D (-(2 * D.aux_sym_377 * a)) := by
  obtain ⟨c, hc⟩ := h.aux_sym_162
  refine ⟨2 * (|c * D.aux_sym_377 + a * (5 * aux_sym_2928 Ω F - 5)| + |c * (5 * aux_sym_2928 Ω F - 5)|), fun n => ?_⟩
  have g := hD.aux_decl_214 hc n
  have k := g.aux_sym_3640 ⊥ bot_le
  rw [h.bot _ g.one, finrank_bot, h.aux_decl_128 g.deg, AuxNs84.aux_lem_25787, AuxNs84.aux_lem_9692, AuxNs84.aux_lem_9692, h.cl.fld_1093] at k
  push_cast at k
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith [mul_le_mul_of_nonneg_right (le_abs_self (c * D.aux_sym_377 + a * (5 * aux_sym_2928 Ω F - 5))) n0,
    le_abs_self (c * (5 * aux_sym_2928 Ω F - 5)), abs_nonneg (c * D.aux_sym_377 + a * (5 * aux_sym_2928 Ω F - 5)),
    mul_nonneg (abs_nonneg (c * (5 * aux_sym_2928 Ω F - 5))) n0]

theorem aux_sym_190.aux_sym_302 {D D' : AuxNs84 Ω F} {a a' s : ℝ} (hD : AuxNs387 C D a) (hD' : AuxNs387 C D' a') (le : D ≤ D')
    (hs : aux_sym_6058 C D s) : aux_sym_6058 C D' (s - (D'.aux_sym_377 - D.aux_sym_377) * (a + a')) := by
  obtain ⟨c, hc⟩ := h.aux_sym_162
  obtain ⟨c', hs⟩ := hs
  have key : ∀ (j i n : ℕ), n = i + j → aux_sym_2348 (C.ν (3 + n)) (aux_sym_2217 Ω ((3 : ℤ) • C.X.K + (n : ℤ) • D)) -
      (D'.aux_sym_377 - D.aux_sym_377) * (c * j + a * (i * j + j * (j - 1) / 2) + a' * (j * (j + 1) / 2)) ≤
      aux_sym_2348 (C.ν (3 + n)) (aux_sym_2217 Ω ((3 : ℤ) • C.X.K + (i : ℤ) • D + (j : ℤ) • D')) := fun j => by
    induction j with
    | zero =>
      rintro i n rfl
      simp
    | succ j ih =>
      intro i n hn
      have k := ih (i + 1) n (by omega)
      have g := hD'.aux_decl_214 (hD.aux_decl_214 hc i) (j + 1)
      have g' := hD'.aux_decl_214 (hD.aux_decl_214 hc (i + 1)) j
      have k' := g.aux_sym_3640 _ (aux_le_lem_9854 h.cl.aux_sym_3971 (D := (3 : ℤ) • C.X.K + ((i + 1 : ℕ) : ℤ) • D + (j : ℤ) • D') (by
        rw [← sub_nonneg]
        convert sub_nonneg.mpr le using 1
        push_cast
        module))
      rw [h.aux_decl_128 g.deg, h.aux_decl_128 g'.deg, show (3 : ℤ) + i + (j + 1 : ℕ) = 3 + n by omega] at k'
      simp only [AuxNs84.aux_lem_25787, AuxNs84.aux_lem_9692] at k'
      generalize aux_sym_2348 (C.ν (3 + n)) (aux_sym_2217 Ω ((3 : ℤ) • C.X.K + ((i + 1 : ℕ) : ℤ) • D + (j : ℤ) • D')) = x at k k'
      generalize aux_sym_2348 (C.ν (3 + n)) (aux_sym_2217 Ω ((3 : ℤ) • C.X.K + (i : ℤ) • D + ((j + 1 : ℕ) : ℤ) • D')) = y at k' ⊢
      push_cast at k k' ⊢
      linarith
  refine ⟨c' + |(D'.aux_sym_377 - D.aux_sym_377) * (2 * c - a + a')|, fun n => ?_⟩
  have k := key n 0 n (by omega)
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  simp only [Nat.cast_zero, zero_smul, add_zero] at k
  linarith [hs n, mul_le_mul_of_nonneg_right (le_abs_self ((D'.aux_sym_377 - D.aux_sym_377) * (2 * c - a + a'))) n0,
    abs_nonneg ((D'.aux_sym_377 - D.aux_sym_377) * (2 * c - a + a'))]

omit [AuxNs699 Ω F] in
theorem aux_sym_190.top {s : ℝ} (hs : aux_sym_6058 C C.X.K s) : s ≤ C.aux_sym_5702 := by
  obtain ⟨c, hs⟩ := hs
  refine aux_le_lem_2730 (c := c + |5 * C.aux_sym_5702| + |2 * C.la + 6 * C.aux_sym_5702|) fun n => ?_
  have k := hs n
  rw [← add_smul, h.deg _ (by omega)] at k
  push_cast at k
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith [mul_le_mul_of_nonneg_right (le_abs_self (5 * C.aux_sym_5702)) n0, le_abs_self (2 * C.la + 6 * C.aux_sym_5702),
    abs_nonneg (5 * C.aux_sym_5702), mul_nonneg (abs_nonneg (2 * C.la + 6 * C.aux_sym_5702)) n0]

theorem aux_sym_190.aux_decl_49 (r : ℕ) : ∀ (V : Submodule Ω F) (D : AuxNs84 Ω F), finrank Ω V = r → V ≠ ⊥ → aux_sym_311 V D → D ≤ C.X.K →
    ∀ η > (0 : ℝ), ∀ a₀, finrankSubmoduleNnrealDef_4 (C.ν 1) V a₀ → ∃ a ≤ a₀ + η, finrankSubmoduleNnrealDef_4 (C.ν 1) V a ∧ ∃ D₁ ≤ D, ∃ a₁ ≤ a, 0 ≤ D₁.aux_sym_377 ∧
      AuxNs387 C D₁ a₁ ∧ aux_sym_6058 C D (-(2 * D.aux_sym_377 * a) + 4 * (aux_sym_2348 (C.ν 1) V + r * a) - 2 * (a - a₁) - η) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro V D hr hV hF hD η hη a₀ h₀
  have := h.cl.fld_1753 Ω F D
  have := Submodule.finiteDimensional_of_le hF.1
  have aux_sym_6612 : (0 : ℝ) ≤ r := r.cast_nonneg
  obtain ⟨e, e0, he⟩ : ∃ e > (0 : ℝ), η = e * (4 * r * (r + 2) + r + 1) :=
    ⟨η / (4 * r * (r + 2) + r + 1), by positivity, by field_simp⟩
  have e1 : 0 ≤ e * r := by positivity
  have e2 : 0 ≤ e * r ^ 2 := by positivity
  obtain ⟨a, a0, a1, a2⟩ := aux_sym_3679 (h.bot 1 le_rfl)
    (Nat.pos_of_ne_zero fun e => hV (Submodule.finrank_eq_zero.mp e)) e0 h₀
  unfold finrankSubmoduleNnrealDef_4 at a2
  push Not at a2
  obtain ⟨U, u1, aux_sym_8753⟩ := a2
  by_cases hU : U = ⊥
  · have m := h.aux_lem_2 hV hF hD a1
    refine ⟨a, by linarith, a1, D, le_rfl, a, le_rfl, aux_le_lem_931 h.cl (ne_bot_of_le_ne_bot hV hF.1), m,
      (h.aux_sym_363 m).mono ?_⟩
    rw [hU, h.bot 1 le_rfl, finrank_bot, hr] at aux_sym_8753
    push_cast at aux_sym_8753
    linarith
  have lt : finrank Ω U < r :=
    hr ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne u1 (by rintro rfl; simp at aux_sym_8753))
  obtain ⟨E, aux_sym_7858, aux_sym_755⟩ := le_of_submodule_lem_26 h.cl hU (u1.trans hF.1)
  obtain ⟨b, aux_sym_3389, aux_sym_8407, D₁, d1, a₁, d2, d3, aux_sym_5663, aux_sym_6133⟩ :=
    ih _ lt U E rfl hU aux_sym_755 (aux_sym_7858.trans hD) e e0 _ (finrank_of_submodule_nnreal_lem e0.le a1 u1 aux_sym_8753.le)
  rw [hr] at aux_sym_3389 aux_sym_8753
  have n := of_submodule_nnreal_lem_6 a1 (show a ≤ a + e * r + e by linarith)
  refine ⟨a + e * r + e, by linarith, n, D₁, d1.trans aux_sym_7858, a₁, d2.trans aux_sym_3389, d3, aux_sym_5663,
    (h.aux_sym_302 (h.aux_lem_2 hU aux_sym_755 (aux_sym_7858.trans hD) aux_sym_8407) (h.aux_lem_2 hV hF hD n) aux_sym_7858 aux_sym_6133).mono ?_⟩
  have c1 := finrank_le_of_submodule_lem_9 h.cl C.X hV hF.1 hD
  have c2 := finrank_le_of_submodule_lem_9 h.cl C.X hU aux_sym_755.1 (aux_sym_7858.trans hD)
  have aux_sym_10146 : (4 * finrank Ω U - 2 : ℝ) ≤ D.aux_sym_377 + E.aux_sym_377 := by
    have : 4 * (finrank Ω U : ℤ) - 2 ≤ D.aux_sym_377 + E.aux_sym_377 := by omega
    exact_mod_cast this
  have aux_sym_10046 := mul_le_mul_of_nonneg_right aux_sym_10146 (sub_nonneg.mpr aux_sym_3389)
  have aux_sym_4544 : 0 ≤ e * (r + 2) * finrank Ω U := by positivity
  linarith

theorem aux_sym_190.AuxNs336 : 4 * (aux_sym_2928 Ω F - 1) * C.la ≤ aux_sym_2928 Ω F * C.aux_sym_5702 := by
  have g2 : (2 : ℝ) ≤ aux_sym_2928 Ω F := by exact_mod_cast h.two
  have hr := finrank_eq_lem_87 h.cl C.X
  have hV : aux_sym_2217 Ω C.X.K ≠ ⊥ := (finrank_iff_lem h.cl).mpr (by have := h.two; omega)
  obtain ⟨D, hD, hF⟩ := le_of_submodule_lem_26 h.cl hV le_rfl
  obtain rfl : C.X.K = D := by
    by_contra hn
    obtain ⟨P, hP⟩ := not_forall.mp fun hp => hn (le_antisymm (Finsupp.le_def.mpr hp) hD)
    have c1 := finrank_le_of_submodule_lem_9 h.cl C.X hV hF.1 hD
    have c2 := aux_lem_31732 (A := D) (B := C.X.K - Finsupp.single P 1) (Finsupp.le_def.mpr fun Q => by
      classical
      have := Finsupp.le_def.mp hD Q
      rw [Finsupp.sub_apply, Finsupp.single_apply]
      split_ifs with e
      · subst e
        omega
      · omega)
    rw [finsupp_eq_lem_102, h.cl.fld_1093] at c2
    omega
  have ad := h.ad 1 le_rfl
  have dg := h.deg 1 le_rfl
  rw [one_smul] at ad dg
  obtain ⟨a₀, h₀⟩ := h.dl.bounded _ _ ad
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨e, e0, he⟩ : ∃ e > (0 : ℝ), η = e * (aux_sym_2928 Ω F - 1) :=
    ⟨η / (aux_sym_2928 Ω F - 1), div_pos hη (by linarith), by rw [div_mul_cancel₀ _ (by linarith)]⟩
  obtain ⟨a, -, a1, D₁, d1, a₁, d2, d3, aux_sym_5663, aux_sym_6133⟩ := h.aux_decl_49 _ _ _ hr hV hF le_rfl e e0 a₀ h₀
  have aux_sym_5336 := h.top aux_sym_6133
  have aux_sym_5555 := h.top (h.aux_sym_302 aux_sym_5663 (h.aux_lem_2 hV hF le_rfl a1) d1 (h.aux_sym_363 aux_sym_5663))
  rw [h.cl.fld_1093] at aux_sym_5336 aux_sym_5555
  rw [dg] at aux_sym_5336
  push_cast at aux_sym_5336 aux_sym_5555
  have aux_sym_3657 := mul_le_mul_of_nonneg_left aux_sym_5336 (show (0 : ℝ) ≤ aux_sym_2928 Ω F - 1 by linarith)
  have aux_sym_9236 := mul_nonneg (show (0 : ℝ) ≤ D₁.aux_sym_377 by exact_mod_cast d3) (sub_nonneg.mpr d2)
  linarith

end AuxNs215

theorem aux_lem_23805 (aux_sym_6199 : AuxStruct41) (hN : auxDef_12150) : auxDef_11391 := by
  intro L Ω F _ _ _ _ _ _ t hB hg C
  obtain ⟨n1, aux_sym_6544, aux_sym_1186⟩ := hN L Ω F t hB hg C
  have R : ∀ n : ℤ, C.X.R n 0 = aux_sym_2217 Ω (n • C.X.K) := fun n => by rw [Frame.R, add_zero]
  have ad : ∀ n ≥ (1 : ℤ), AuxNs1126 (C.ν n) (aux_sym_2217 Ω (n • C.X.K)) := fun n hn => by
    rw [← R]
    rcases hn.eq_or_lt with rfl | hn
    exacts [n1, (aux_sym_6199.aux_sym_6983 L Ω F t hB hg C n hn).1]
  refine AuxNs215.aux_sym_190.AuxNs336 ⟨aux_sym_6199.aux_sym_5632, hg, aux_sym_6199.fld_761.degree L Ω t hB F F F, ad,
    fun n hn => (aux_sym_6199.fld_841 L Ω t hB F _ _ 0 (ad n hn)).1, fun b n hn q hq q' hq' => ?_, fun n hn => ?_⟩
  · rw [add_comm]
    exact ((AuxNs6143.aux_lem_8779 ⟨aux_sym_6199.aux_sym_5632, aux_sym_6199.fld_761, aux_sym_6199.aux_sym_3533⟩ aux_sym_6199.loc aux_sym_6199.nodal aux_sym_6199.form.aux_sym_5384 L Ω F t hB hg C b 1
      zero_le_one).2 n hn q (by rwa [R, one_smul]) q' (by rwa [R])).2
  · rw [← R, aux_sym_1186 n hn, aux_sym_6544, AuxNs409.aux_sym_5702]
    ring

end aux_sym_5167.AuxNs6225.AuxNs1402
