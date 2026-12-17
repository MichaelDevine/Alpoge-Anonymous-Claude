import Proofs.Finset.LogNnrealFinset3
import Proofs.General.AuxLemmas1305

open scoped NNReal
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

namespace AuxNs3387
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {K : AuxNs3387 d n}
  {σ : Type} [Fintype σ] [DecidableEq σ]


private theorem aux_lem_28957 : AuxNs6801.auxDef_13831 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := AuxNs6801.aux_lem_16667; exact h

private theorem aux_lem_10105 : AuxNs6801.auxDef_6734 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
      AuxNs6801.aux_lem_16667; exact h

private theorem aux_lem_3673 : AuxNs6801.auxDef_4743 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
      AuxNs6801.aux_lem_16667; exact h

private theorem aux_lem_24746 : AuxNs6801.nnrealDef_18 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := AuxNs6801.aux_lem_16667; exact h

private theorem aux_lem_33481 : AuxNs6801.nnrealDef_207 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
      AuxNs6801.aux_lem_16667
  exact h

private theorem aux_lem_19934 : AuxNs6801.nnrealDef_205 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    AuxNs6801.aux_lem_16667
  exact h

private theorem aux_lem_1786 : AuxNs6801.nnrealDef_199 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    AuxNs6801.aux_lem_16667
  exact h

private theorem aux_lem_29754 : AuxNs6801.distNnrealCardDef := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    AuxNs6801.aux_lem_16667
  exact h

private theorem aux_lem_17055 : AuxNs6801.nnrealCardDef_2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    AuxNs6801.aux_lem_16667
  exact h

private theorem aux_lem_25388 : AuxNs6801.nnrealCardDef_3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    h, -⟩ := AuxNs6801.aux_lem_16667
  exact h

private theorem aux_lem_10586 : AuxNs6801.expSumDef_6 :=
    AuxNs6801.aux_lem_16667.1

private theorem aux_lem_18767 : AuxNs114.zmodDef_220 := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := AuxNs114.aux_lem_27620 aux_lem_26229 aux_lem_15950
      AuxNs6801.aux_lem_16667; exact h

private theorem aux_sym_6756 {S : AuxNs2854 d n} {Z : σ → auxDef_3536} {p p' m : ℝ} (aux_sym_5944 :
    AuxNs6801.aux_decl_738 S Z p m)
    (hp : p ≤ p') : AuxNs6801.aux_decl_738 S Z p' m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_30786, -⟩ :=
    aux_lem_26229
  obtain ⟨B, hB, hW⟩ := aux_sym_5944
  exact ⟨B, hB, fun P hP h_step_55255 => (hW P hP h_step_55255).imp fun E hE => h_step_30786 _ Z E p p' hE hp⟩

private theorem aux_lem_17753 {S : AuxNs2854 d n} {Z : σ → auxDef_3536} {p m : ℝ} (aux_sym_5944 :
    AuxNs6801.aux_decl_738 S Z p m)
    (hL : ∀ α, Loc (Z α)) (g : aux_sym_4202) : AuxNs6801.aux_decl_738 S (auxDef_14037 g Z) p m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_54861, -⟩ := aux_lem_26229
  obtain ⟨B, hB, hW⟩ := aux_sym_5944
  exact ⟨B, hB, fun P hP h_step_55255 => (hW P hP h_step_55255).elim fun E hE => ⟨_, h_step_54861 _ Z E p hE hL g⟩⟩

private theorem aux_lem_15270 {S : AuxNs2854 d n} {Z Z' : σ → auxDef_3536} {p m π : ℝ} (aux_sym_5944 :
    AuxNs6801.aux_decl_738 S Z p m)
    (hZ' : auxDef_8549 Z Z' π) : AuxNs6801.aux_decl_738 S Z' (p + π) m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, aux_sym_5603, -⟩ := aux_lem_26229
  obtain ⟨B, hB, hW⟩ := aux_sym_5944
  exact ⟨B, hB, fun P hP h_step_55255 => (hW P hP h_step_55255).imp fun E hE => aux_sym_5603 _ Z Z' E p π hE hZ'⟩

private theorem aux_lem_22483 (S : AuxNs2854 d n) (Z : σ → auxDef_3536) (p m : ℝ) (hm : 0 ≤ m) :
    AuxNs6801.AuxNs4748 S Z 0 0 0 p m := by
  refine ⟨∅, by simpa using hm, fun P hP _ E hE => ?_⟩
  have hζ := (S.fld_76 P hP).smul E 0 0 hE.1
  simp only [_root_.smul_zero, aux_sym_10020.zero_smul'] at hζ
  have hr := aux_sym_279.eq_of_nnreal_lem_449 P (0 : ℝ≥0) (0 : A.M.F)
  simp only [aux_sym_10020.zero_smul'] at hr
  simp [hζ, hr]

theorem AuxNs6121.mono (h : K.AuxNs6394) {Z : σ → auxDef_3536} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e e' : ℝ} {i i' c c' : ℕ} (hy : K.AuxNs6121 Z a y e i c) (he : e ≤ e') (hi : i' ≤ i)
    (hc : c ≤ c') : K.AuxNs6121 Z a y e' i' c' :=
  ⟨hy.1.mono h hc, aux_lem_28957 _ _ _ _ _ _ _ _ _ _ hy.2 he
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) h.aux_sym_10912.1.le)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h.aux_le_lem_9047)⟩

theorem AuxNs6121.smul (h : K.AuxNs6394) {Z : σ → auxDef_3536} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e : ℝ} {i c : ℕ} (g : aux_sym_4202) (aux_sym_5944 : ∀ α, Loc (Z α)) (hy : K.AuxNs6121 Z a y e i c) :
    K.AuxNs6121 (auxDef_14037 g Z) a (g • y) e i c :=
  ⟨hy.1.smul h g, aux_lem_10105 _ _ _ _ _ _ _ g hy.2 (aux_lem_24746 K.level a).1 aux_sym_5944⟩

theorem AuxNs6121.aux_lem_20695 (h : K.AuxNs6394) {Z Z' : σ → auxDef_3536} {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e : ℝ} {i c : ℕ} (aux_sym_5944 : auxDef_8549 Z Z' K.π) (hy : K.AuxNs6121 Z a y e (i + 1) c) :
    K.AuxNs6121 Z' a y e i c := by
  refine ⟨hy.1, ?_⟩
  have h' := aux_lem_3673 _ _ _ _ _ _ _ Z' K.π hy.2 aux_sym_5944
  rwa [Nat.cast_succ, add_one_mul, add_sub_cancel_right] at h'

theorem AuxNs6121.aux_sym_5842 (h : K.AuxNs6394) {Z : σ → auxDef_3536} {a b : σ × Fin n → ℝ≥0}
    {y y' : A.M.F} {e e' : ℝ} {i c c' : ℕ} (hy : K.AuxNs6121 Z a y e i c)
    (hy' : K.AuxNs6121 Z b y' e' i c') (hc : c + c' ≤ K.Q ^ 60) :
    K.AuxNs6121 Z (a + b) (y ⊞₂ y') (e + e' + 1) i (c + c' + 1) := by
  have aux_sym_8976 := hy.1.low h ((Nat.le_add_right c c').trans hc)
  have h_step_7295 := hy'.1.low h ((Nat.le_add_left c' c).trans hc)
  refine ⟨hy.1.aux_sym_5842 h hy'.1 hc, aux_lem_28957 _ _ _ _ _ _ _ _ _ _
    (aux_lem_19934 _ _ _ _ _ _ _ _ _ _ _ hy.2 hy'.2 aux_sym_8976 h_step_7295) ?_ le_rfl ?_⟩
  · linarith [h.aux_le_lem_8032]
  · push_cast
    linarith [h.aux_sym_5341.2.1]

theorem AuxNs6121.aux_lem_143 (h : K.AuxNs6394) {Z : σ → auxDef_3536} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e : ℝ} {i c : ℕ} (N : ℕ) (hy : K.AuxNs6121 Z a y e i c) :
    K.AuxNs6121 Z ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c) := by
  have hrep := aux_lem_1786 _ _ _ _ _ _ _ (N : ℝ≥0) hy.2
  rw [NNReal.coe_natCast] at hrep
  refine ⟨(hy.1.aux_lem_143 h N).mono h (Nat.mul_le_mul_right c N.le_succ),
    aux_lem_28957 _ _ _ _ _ _ _ _ _ _ hrep le_rfl le_rfl ?_⟩
  have := mul_nonneg (mul_nonneg N.cast_nonneg c.cast_nonneg) h.aux_le_lem_9047
  push_cast
  linarith

theorem AuxNs6121.nnreal_lem_8 (h : K.AuxNs6394) {Z : σ → auxDef_3536} {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e : ℝ} {i : ℕ} (hs : K.AuxNs1034 y) (hy : K.AuxNs6121 Z a y e i 1) :
    K.AuxNs6121 Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1 := by
  have hrep := aux_lem_1786 _ _ _ _ _ _ _ (K.k : ℝ≥0) hy.2
  rw [NNReal.coe_natCast] at hrep
  exact ⟨hs.nnreal_lem_61 h hy.1.1, hrep⟩

theorem aux_lem_907 (h : K.AuxNs6394) (Z : σ → auxDef_3536) (i : ℕ) : K.AuxNs6121 Z 0 0 0 i 0 :=
  ⟨aux_lem_14933 h, aux_lem_22483 _ _ _ _ (by simp)⟩

theorem AuxNs6121.aux_lem_181 (h : K.AuxNs6394) {τ : Type} [Fintype τ] [DecidableEq τ] {f : τ → σ}
    {Z : σ → auxDef_3536} {a : σ × Fin n → ℝ≥0} {b : τ × Fin n → ℝ≥0} {y : A.M.F} {e : ℝ} {i c : ℕ}
    (hf : Function.Injective f) (hab : ∀ β j, a (f β, j) = b (β, j))
    (ha : ∀ x, x.1 ∉ Set.range f → a x = 0) (hy : K.AuxNs6121 (Z ∘ f) b y e i c) :
    K.AuxNs6121 Z a y e i c := by
  have hb : (fun x : τ × Fin n => a (f x.1, x.2)) = b := funext fun x => hab x.1 x.2
  refine ⟨hy.1, aux_lem_33481 _ ⟨f, hf⟩ _ _ _ _ _ _ ?_ ha⟩
  change AuxNs6801.AuxNs4748 K.level (Z ∘ f)
      (fun x : τ × Fin n => a (f x.1, x.2)) y e _ _
  rw [hb]
  exact hy.2

theorem AuxNs6121.aux_sym_1785 (h : K.AuxNs6394) {Z : σ → auxDef_3536} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e : ℝ} {i c : ℕ} (hy : K.AuxNs6121 Z a y e i c) :
    AuxNs114.auxDef_12039 K.level Z y e (i * K.π) (c * K.μ) := by
  have hs := aux_lem_18767 K.level Z Z _ y e _ _ 0 (fun _ => AddMonoidHom.id _) hy.2
    (aux_lem_24746 K.level a).1 ⟨∅, by simp, fun _ _ _ => ⟨fun x => ⟨x, rfl⟩, fun _ => rfl⟩⟩
  rwa [add_zero] at hs

theorem of_card_lem_104 (h : K.AuxNs6394) {Z Z' : σ → auxDef_3536} {z : σ → ℝ} (g : aux_sym_4202)
    (aux_sym_5944 : measureDef_6 Z z 0) (hz : ∀ α, K.aux_sym_6269 ≤ z α) (hcard : Fintype.card σ ≤ K.Q ^ 15) :
    AuxNs6801.aux_decl_738 K.level Z K.π 0 ∧ AuxNs6801.aux_decl_738 K.level Z (10 * K.π) 0 ∧
      (auxDef_8549 (auxDef_14037 g Z) Z' K.π → AuxNs6801.aux_decl_738 K.level Z' (10 * K.π) 0) := by
  have hsum : ∑ α, 2 * Real.exp (n * K.level.fld_2324 - z α) ≤ K.π := calc
    _ ≤ ∑ _α : σ, 2 * Real.exp (n * K.level.fld_2324 - K.aux_sym_6269) :=
        Finset.sum_le_sum fun α _ => by have := hz α; gcongr
    _ = Fintype.card σ * (2 * Real.exp (n * K.level.fld_2324 - K.aux_sym_6269)) := by simp
    _ ≤ 100 * (K.Q : ℝ) ^ 15 * Real.exp (n * K.level.fld_2324 - K.aux_sym_6269) := by
        have hc : (Fintype.card σ : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hcard
        nlinarith [Real.exp_pos (n * K.level.fld_2324 - K.aux_sym_6269), h.aux_lt_lem_170 15]
    _ ≤ (K.Q : ℝ) ^ 60 * Real.exp (n * K.level.fld_2324 - K.aux_sym_6269) := by
        gcongr; exact h.aux_le_lem_5181 (by norm_num)
    _ ≤ K.π := h.aux_sym_10912.2.2
  have hπ := h.aux_sym_10912.1
  have h₁ : AuxNs6801.aux_decl_738 K.level Z K.π 0 := aux_sym_6756 (aux_lem_10586 K.level Z z 0
      aux_sym_5944) (by linarith)
  exact ⟨h₁, aux_sym_6756 h₁ (by linarith),
    fun hZ' => aux_sym_6756 (aux_lem_15270 (aux_lem_17753 h₁ aux_sym_5944.1 g) hZ') (by linarith)⟩

theorem AuxNs6121.dist_eq_zero_of_nnreal_lem_4 (h : K.AuxNs6394) {Z : σ → auxDef_3536} {a b : σ × Fin n → ℝ≥0}
    {y y' : A.M.F} {e e' : ℝ} {i i' c c' : ℕ} (aux_sym_5944 : AuxNs6801.aux_decl_738 K.level Z (10 * K.π) 0)
    (hy : K.AuxNs6121 Z a y e i c) (hy' : K.AuxNs6121 Z b y' e' i' c') (hi : 10 ≤ i)
    (hi' : 10 ≤ i') (hc : c + c' ≤ K.Q ^ 59) :
    |dist y y' - AuxNs6801.nnrealDef_119 K.level a b| ≤ e + e' + 1 ∧
      |aux_sym_6129 y.aux_sym_2728 y'.aux_sym_2728 - AuxNs6801.sumDef_16 K.level (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
        e * AuxNs6801.nnrealDef_119 K.level b 0 + e' * (AuxNs6801.nnrealDef_119 K.level a 0 + 2 *
            e) + 1 ∧
      |aux_sym_2804 y.aux_sym_2728 - AuxNs6801.nnrealDef_119 K.level a 0| ≤ e ∧ |y.aux_sym_181| ≤ e ∧
          AuxNs6801.nnrealDef_119 K.level a a = 0 := by
  have hμ := h.aux_le_lem_9047
  have h_step_42612 : c + c' ≤ K.Q ^ 60 :=
    hc.trans (Nat.pow_le_pow_right (by linarith [h.fld_374]) (by norm_num))
  have h_step_4520 : (c : ℝ) * K.μ + c' * K.μ + 0 + K.level.auxDef_1307 < K.level.aux_sym_5528.card := by
    refine h.card_lt_lem_20 ?_
    have h_step_36781 : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have hQ := h.aux_le_lem_5181 (i := 59) (j := 60) (by norm_num)
    push_cast at h_step_36781
    nlinarith [h.aux_sym_5341.2.1, h.aux_le_lem_4665 59]
  have h_step_34317 : (c : ℝ) * K.μ + 0 < K.level.aux_sym_5528.card := by
    nlinarith [h.aux_sym_5341.1, c'.cast_nonneg (α := ℝ)]
  have h_step_24380 : (c' : ℝ) * K.μ + 0 < K.level.aux_sym_5528.card := by
    nlinarith [h.aux_sym_5341.1, c.cast_nonneg (α := ℝ)]
  have aux_sym_8976 := hy.1.low h ((Nat.le_add_right c c').trans h_step_42612)
  have h_step_7295 := hy'.1.low h ((Nat.le_add_left c' c).trans h_step_42612)
  have hp : ∀ j : ℕ, 10 ≤ j → 10 * K.π ≤ j * K.π := fun j hj =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) h.aux_sym_10912.1.le
  have r : AuxNs6801.AuxNs4748 K.level Z a y e (10 * K.π) (c * K.μ) :=
    aux_lem_28957 _ _ _ _ _ _ _ _ _ _ hy.2 le_rfl (hp i hi) le_rfl
  have r' : AuxNs6801.AuxNs4748 K.level Z b y' e' (10 * K.π) (c' * K.μ) :=
    aux_lem_28957 _ _ _ _ _ _ _ _ _ _ hy'.2 le_rfl (hp i' hi') le_rfl
  have hD := aux_lem_29754 _ _ _ _ _ _ _ _ _ _ _ _ r r' aux_sym_8976 h_step_7295 aux_sym_5944 h_step_4520
  have hI := aux_lem_25388 _ _ _ _ _ _ _ _ _ _ _ _ r r' aux_sym_8976 h_step_7295 aux_sym_5944 h_step_4520
  have hN := aux_lem_17055 _ _ _ _ _ _ _ _ r aux_sym_5944 h_step_34317
  have hN' := aux_lem_17055 _ _ _ _ _ _ _ _ r' aux_sym_5944 h_step_24380
  have aux_sym_6778 := h.aux_le_lem_8032
  have h_step_10901 : 0 ≤ K.level.auxDef_9810 := Real.sqrt_nonneg _
  have aux_sym_7719 : 0 ≤ e' := (abs_nonneg _).trans hN'.2.2
  have hny : aux_sym_2804 y ≤ AuxNs6801.nnrealDef_119 K.level a 0 + e := by linarith [(abs_le.1 hN.1).2]
  refine ⟨hD.1.trans
      (by linarith), hI.trans ?_, hN.2.1, hN.2.2,
      by simp [AuxNs6801.nnrealDef_119, AuxNs6801.sumDef_16]⟩
  nlinarith [mul_le_mul_of_nonneg_left hny aux_sym_7719]

end AuxNs3387

end aux_sym_4781.AuxStruct286
