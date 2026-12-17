import Proofs.Valuation.ValuationFinrankSubmodule4
import Proofs.Valuation.ValuationRingHomAlgHomEq
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6291.Height

open Module AuxNs253
open scoped NNReal Classical

namespace LinearMapRingHomNs

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F]

theorem aux_iff_lem_1671 (hC : AuxNs2638) (X : Frame Ω F) (n : ℤ) (D : AuxNs84 Ω F) (q : F) :
    q ∈ X.R n D ↔ ∀ P : aux_sym_9762 Ω F, P.aux_decl_218 (-(n * X.K P) - D P) q := by
  unfold Frame.R
  rw [hC.aux_sym_3971 Ω F]
  refine forall_congr' fun P => ?_
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [neg_add, sub_eq_add_neg]

omit [AuxNs699 Ω F] in
theorem aux_iff_lem_2082 {P : aux_sym_9762 Ω F} {a a' : ℤ} {q : F} (h : a = a') : P.aux_decl_218 a q ↔ P.aux_decl_218 a' q := by
  rw [h]

theorem finsupp_iff_lem_5 (hC : AuxNs2638) (h_step_46992 : algHomDef_52) (X : Frame Ω F) (x : aux_sym_9762 Ω F) (n : ℤ)
    (E : AuxNs84 Ω F) (q : F) :
    q ∈ X.R n (-(E + Finsupp.single x 1)) ↔ q ∈ X.R n (-E) ∧ aux_decl_138 X n x.aux_sym_350 x (E x) q = 0 := by
  have hz := x.aux_eq_lem_12895 hC.fld_1474
  obtain ⟨-, -, -, -, h5, -, -, -, h_step_256, -⟩ := h_step_46992 Ω F X x x.aux_sym_350 hz
  have hx : x.aux_decl_218 (-(n * X.K x) - (-(E + Finsupp.single x 1) : AuxNs84 Ω F) x) q ↔
      x.aux_decl_218 (E x) (q / X.D x.aux_sym_350 ^ n) ∧ aux_decl_138 X n x.aux_sym_350 x (E x) q = 0 := by
    rw [aux_iff_lem_2082 (a' := (E x + 1) - n * X.K x) (by simp; ring), h_step_256, h5, h5]
    unfold aux_decl_138
    constructor
    · intro h
      exact ⟨fun l hl => h l (by omega), h (E x) (by omega)⟩
    · rintro ⟨h, h'⟩ l hl
      rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hl) with hl | rfl
      · exact h l hl
      · exact h'
  rw [aux_iff_lem_1671 hC, aux_iff_lem_1671 hC]
  constructor
  · intro h
    refine ⟨fun P => ?_, (hx.mp (h x)).2⟩
    by_cases hP : P = x
    · subst hP
      rw [aux_iff_lem_2082 (a' := E P - n * X.K P) (by simp; ring), h_step_256]
      exact (hx.mp (h P)).1
    · have := h P
      rwa [aux_iff_lem_2082 (a' := -(n * X.K P) - (-E) P) (by simp [Ne.symm hP])] at this
  · rintro ⟨h, h'⟩ P
    by_cases hP : P = x
    · subst hP
      refine hx.mpr ⟨?_, h'⟩
      have := h P
      rwa [aux_iff_lem_2082 (a' := E P - n * X.K P) (by simp; ring), h_step_256] at this
    · have := h P
      rwa [aux_iff_lem_2082 (a' := -(n * X.K P) - (-E) P) (by simp [Ne.symm hP])]

theorem aux_le_lem_8863 (hC : AuxNs2638) (X : Frame Ω F) (n : ℤ) {E : AuxNs84 Ω F} (hE : 0 ≤ E) :
    X.R n (-E) ≤ X.R n 0 := by
  intro q hq
  rw [aux_iff_lem_1671 hC] at hq ⊢
  intro P
  have h1 := Finsupp.le_def.mp hE P
  exact P.aux_lem_27824 (by simp at h1 ⊢; omega) (hq P)

theorem linear_map_eq_lem_11 (hC : AuxNs2638) (h_step_46992 : algHomDef_52) (X : Frame Ω F) (x : aux_sym_9762 Ω F) (n i : ℤ) :
    ∃ l : F →ₗ[Ω] Ω, ∀ q, l q = aux_decl_138 X n x.aux_sym_350 x i q := by
  obtain ⟨h1, h2, -⟩ := h_step_46992 Ω F X x x.aux_sym_350 (x.aux_eq_lem_12895 hC.fld_1474)
  refine ⟨{ toFun := fun q => aux_decl_138 X n x.aux_sym_350 x i q, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro a a'
    simp only [aux_decl_138, add_div]
    exact h1 _ _ _
  · intro c a
    simp only [aux_decl_138, smul_div_assoc, RingHom.id_apply]
    exact h2 _ _ _

theorem aux_ne_zero_lem_984 (hC : AuxNs2638) (h_step_46992 : algHomDef_52) (X : Frame Ω F) (x : aux_sym_9762 Ω F) (n : ℤ)
    (E : AuxNs84 Ω F) (aux_sym_8921 : 2 * (aux_sym_2928 Ω F : ℤ) ≤ (n • X.K + -E).aux_sym_377) :
    ∃ u ∈ X.R n (-E), aux_decl_138 X n x.aux_sym_350 x (E x) u ≠ 0 := by
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  have hnb := hC.fld_2718 Ω F (n • X.K + -E) x aux_sym_8921
  have heq : X.R n (-(E + Finsupp.single x 1)) = X.R n (-E) := by
    apply le_antisymm
    · intro q hq
      exact ((finsupp_iff_lem_5 hC h_step_46992 X x n E q).mp hq).1
    · intro q hq
      exact (finsupp_iff_lem_5 hC h_step_46992 X x n E q).mpr ⟨hq, aux_sym_8036 q hq⟩
  have hd : n • X.K + -E - Finsupp.single x 1 = n • X.K + -(E + Finsupp.single x 1) := by
    rw [neg_add, ← add_assoc, sub_eq_add_neg]
  unfold Frame.R at heq
  rw [hd, heq] at hnb
  omega

theorem aux_eq_lem_14764 (hC : AuxNs2638) (h_step_46992 : algHomDef_52) (X : Frame Ω F) (x : aux_sym_9762 Ω F) {m : ℤ}
    {E : AuxNs84 Ω F} {u s : F} (hu : u ∈ X.R m (-E)) (hs : s ∈ X.R 3 0) :
    u * s ∈ X.R (m + 3) (-E) ∧
      aux_decl_138 X (m + 3) x.aux_sym_350 x (E x) (u * s) = aux_decl_138 X m x.aux_sym_350 x (E x) u * aux_decl_138 X 3 x.aux_sym_350 x 0 s := by
  have hz := x.aux_eq_lem_12895 hC.fld_1474
  obtain ⟨-, -, -, -, -, -, -, h_step_21241, h_step_256, -⟩ := h_step_46992 Ω F X x x.aux_sym_350 hz
  have hD := X.aux_ne_zero_lem_598 hC.fld_124 hC.aux_sym_4124 hC.fld_949 x hz
  rw [aux_iff_lem_1671 hC] at hu hs
  refine ⟨?_, ?_⟩
  · rw [aux_iff_lem_1671 hC]
    intro P
    have := P.aux_sym_1014 hC.aux_sym_7194 (hu P) (hs P)
    exact (aux_iff_lem_2082 (by simp; ring)).mp this
  · have hu' : x.aux_decl_218 (E x) (u / X.D x.aux_sym_350 ^ m) :=
      (h_step_256 m (E x) u).mp ((aux_iff_lem_2082 (by simp; ring)).mp (hu x))
    have hs' : x.aux_decl_218 0 (s / X.D x.aux_sym_350 ^ (3 : ℤ)) :=
      (h_step_256 3 0 s).mp ((aux_iff_lem_2082 (by simp)).mp (hs x))
    have := h_step_21241 (E x) 0 _ _ hu' hs'
    rw [add_zero, div_mul_div_comm, ← zpow_add₀ hD] at this
    exact this

theorem aux_lem_26813 (hC : AuxNs2638) (h_step_46992 : algHomDef_52) (X : Frame Ω F) (x : aux_sym_9762 Ω F) (ν : ℤ → F → ℝ≥0)
    (hν : ∀ n ≥ (2 : ℤ), ∀ q ∈ X.R n 0, ∀ q' ∈ X.R 3 0, ν (n + 3) (q * q') ≤ ν n q * ν 3 q')
    {m : ℤ} (hm : 2 ≤ m) {E : AuxNs84 Ω F} (hE : 0 ≤ E) {u s : F} (hu : u ∈ X.R m (-E))
    (hs : s ∈ X.R 3 0) (j : ℕ) :
    u * s ^ j ∈ X.R (m + 3 * j) (-E) ∧
      aux_decl_138 X (m + 3 * j) x.aux_sym_350 x (E x) (u * s ^ j) = aux_decl_138 X m x.aux_sym_350 x (E x) u * aux_decl_138 X 3 x.aux_sym_350 x 0 s ^ j ∧
      ν (m + 3 * j) (u * s ^ j) ≤ ν m u * ν 3 s ^ j := by
  induction j with
  | zero => simpa using hu
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨aux_sym_5336, aux_sym_5555⟩ := aux_eq_lem_14764 hC h_step_46992 X x h1 hs
    have e1 : m + 3 * ((j + 1 : ℕ) : ℤ) = m + 3 * j + 3 := by push_cast; ring
    rw [e1, pow_succ, ← mul_assoc]
    refine ⟨aux_sym_5336, by rw [aux_sym_5555, h2, pow_succ, mul_assoc], ?_⟩
    calc ν (m + 3 * j + 3) (u * s ^ j * s) ≤ ν (m + 3 * j) (u * s ^ j) * ν 3 s :=
          hν _ (by omega) _ (aux_le_lem_8863 hC X _ hE h1) _ hs
      _ ≤ ν m u * ν 3 s ^ j * ν 3 s := mul_le_mul_of_nonneg_right h3 zero_le
      _ = ν m u * ν 3 s ^ (j + 1) := by rw [pow_succ, mul_assoc]

end LinearMapRingHomNs

end aux_sym_5167.AuxNs6291.Height
