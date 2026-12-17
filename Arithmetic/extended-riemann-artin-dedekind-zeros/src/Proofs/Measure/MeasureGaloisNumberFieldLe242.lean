module

public import Proofs.Measure.MeasureGaloisNumberField39
public import Proofs.Measure.MeasureGaloisNumberField169
public import Proofs.Measure.MeasurableMeasureGalois7
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureDistLogLe13

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2213.MeasureGaloisNs57
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs155

variable {E : AuxNs3964 L}

theorem aux_le_lem_3726 (x y : E.w.W.M.F) : aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y := by
  have h := dist_lem_19 x y (0 : E.w.W.M.F) 0
  have h0 : (0 : E.w.W.M.F) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem aux_le_lem_284 (M : ℝ) : ∀ l : List E.w.W.M.F, (∀ x ∈ l, aux_sym_2804 x ≤ M) →
    aux_sym_2804 (l.foldr (· ⊞₂ ·) 0) ≤ l.length * M
  | [], _ => by
    show dist (0 : E.w.W.M.F) 0 ≤ ((0 : ℕ) : ℝ) * M
    simp
  | x :: l, h => by
    have h1 := h x (by simp)
    have h2 := aux_le_lem_284 M l (fun y hy => h y (by simp [hy]))
    have h3 := aux_le_lem_3726 (E := E) x (l.foldr (· ⊞₂ ·) 0)
    simp only [List.foldr_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem le_of_finset_lem_146 {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) (M : ℝ) (h : ∀ i ∈ s, aux_sym_2804 (u i) ≤ M) :
    aux_sym_2804 (aux_sym_4518 s u) ≤ s.card * M := by
  have h1 := aux_le_lem_284 (E := E) M (s.toList.map u) (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact h i (Finset.mem_toList.1 hi))
  rw [List.length_map, Finset.length_toList] at h1
  exact h1

theorem aux_lem_12231 (F : E.AuxNs1635) : AuxNs2909 (F.X.X 0) := by
  have h := F.X.aux_lem_18355 0 (Nat.zero_le _)
  have h1 := AuxNs2909.aux_decl_90 (AuxNs2909.snd h)
  exact (aux_iff_lem_1763.1 h1).1 ⟨0, by omega⟩

theorem aux_lem_27952 (F : E.AuxNs1635) : AuxNs2909 fun ω (j : Fin F.S.r) => (aux_sym_9732 F j ω, F.X.U ω j) := by
  have h := F.X.aux_lem_18355 F.S.r le_rfl
  let e : ((i : Fin F.S.r) → aux_sym_8728 E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → aux_sym_8728 E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → aux_sym_8728 E.w.D F.S.aux_sym_3030) ≃
      ((j : Fin F.S.r) → aux_sym_8728 E.w.D (F.S.N j) × aux_sym_8728 E.w.D F.S.aux_sym_3030) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → aux_sym_8728 E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => (fun j => (p.1 j - aux_sym_141.AuxNs5544.zmodDef_91 (F.S.N j) (p.2.2 j), p.2.2 j), p.2.1)
      invFun := fun q => (fun j => (q.1 j).1 + aux_sym_141.AuxNs5544.zmodDef_91 (F.S.N j) (q.1 j).2, q.2,
        fun j => (q.1 j).2)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨a, b⟩ := q
        refine Prod.ext (funext fun j => ?_) rfl
        simp }
  have h2 : AuxNs2909 (aux_sym_352 (fun ω (j : Fin F.S.r) => (aux_sym_9732 F j ω, F.X.U ω j))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    aux_sym_1069.aux_lem_17925 h e
  exact AuxNs2909.aux_decl_90 h2

theorem log_card_le_lem_69 (E : AuxNs3964 L) (q : ℕ) [NeZero q] (hq : q ≤ E.top) :
    Real.log (Fintype.card (aux_sym_8728 E.w.D q)) ≤ E.Z ^ 8 := by
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hcard : (Fintype.card (aux_sym_8728 E.w.D q) : ℝ) = (q : ℝ) ^ Fintype.card E.w.D := by
    simp [aux_sym_8728, Fintype.card_pi, ZMod.card]
  have h_step_25930 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.aux_sym_10850
  have h_step_660 : 0 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have h_step_41887 : (Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) E.pow_le
  have h_step_55398 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ 2 * E.Z ^ 5 := by
    have := Nat.ceil_lt_add_one (pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 5)
    have h1 : (1 : ℝ) ≤ E.Z ^ 5 := one_le_pow₀ aux_sym_1266
    linarith
  have h_step_30806 : ((E.top : ℕ) : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
    simp [AuxNs3964.top]
  have hqt : (q : ℝ) ≤ ((E.top : ℕ) : ℝ) := by exact_mod_cast hq
  have hlq : Real.log q ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) := by
    rw [← Real.log_pow, ← h_step_30806]; exact Real.log_le_log aux_sym_2439 hqt
  rw [hcard, Real.log_pow]
  have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have h2 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith
  calc (Fintype.card E.w.D : ℝ) * Real.log q
      ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hlq aux_sym_6653
    _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ)) := by ring
    _ ≤ 2 * E.Z ^ 5 * E.Z :=
        mul_le_mul hceil (h_step_41887.trans h_step_55398) (mul_nonneg aux_sym_6653 h_step_660) (by positivity)
    _ ≤ E.Z ^ 2 * E.Z ^ 5 * E.Z := by gcongr
    _ = E.Z ^ 8 := by ring

theorem aux_le_lem_6676 (E : AuxNs3964 L) (q : ℕ) [NeZero q] (hq : q ≤ E.top) (V : aux_sym_1797 → aux_sym_8728 E.w.D q)
    (hV : AuxNs2909 V) : aux_sym_2804 (aux_sym_9505 E.w.W V) ≤ E.Z ^ 4 := by
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h := AuxNs3964.log_card_eq_lem_20 E V hV
  have h2 : aux_sym_2804 (aux_sym_9505 E.w.W V) ^ 2 ≤ (E.Z ^ 4) ^ 2 := by
    rw [h, ← pow_mul]; exact log_card_le_lem_69 E q hq
  exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 h2

theorem finset_le_lem_17 (E : AuxNs3964 L) (F : E.AuxNs1635) (q : Fin F.S.r → ℕ) [∀ j, NeZero (q j)]
    (hq : ∀ j, q j ≤ E.top) (V : ∀ j, aux_sym_1797 → aux_sym_8728 E.w.D (q j)) (hV : ∀ j, AuxNs2909 (V j)) :
    aux_sym_2804 (E.A⁻¹ • aux_sym_4518 Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • aux_sym_9505 E.w.W (V j)) ≤ E.Z ^ 5 := by
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have h_step_45916 : 0 < E.g.β := E.g.fld_2271
  have h_step_37854 : E.A ≠ 0 := by
    unfold AuxNs3964.A; exact (Real.toNNReal_pos.2 (mul_pos h_step_45916 h_step_1054)).ne'
  have h_step_25315 : (F.S.r : ℝ) ≤ E.Z := by rw [F.r_eq]; exact (Nat.cast_le.2 F.r_le).trans F.fld_2145
  rw [aux_sym_9833.aux_sym_670]
  have h_step_12338 : ∀ j ∈ (Finset.univ : Finset (Fin F.S.r)),
      aux_sym_2804 (E.A⁻¹ • ((F.σ j).toNNReal • aux_sym_9505 E.w.W (V j))) ≤ E.Z ^ 4 := by
    intro j _
    have hle : (F.σ j).toNNReal ≤ E.A := by
      unfold AuxNs3964.A; exact Real.toNNReal_le_toNNReal (F.fld_1136 j)
    have h1 : E.A⁻¹ * (F.σ j).toNNReal ≤ 1 :=
      (mul_le_mul_of_nonneg_left hle (by positivity)).trans (inv_mul_cancel₀ h_step_37854).le
    have h_step_48525 : ((E.A⁻¹ * (F.σ j).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast h1
    rw [smul_smul, aux_sym_10020.aux_eq_lem_14871]
    have hF := aux_le_lem_6676 E (q j) (hq j) (V j) (hV j)
    calc ((E.A⁻¹ * (F.σ j).toNNReal : ℝ≥0) : ℝ) * aux_sym_2804 (aux_sym_9505 E.w.W (V j)) ≤ 1 * E.Z ^ 4 :=
          mul_le_mul h_step_48525 hF dist_nonneg zero_le_one
      _ = E.Z ^ 4 := one_mul _
  have h := le_of_finset_lem_146 Finset.univ _ (E.Z ^ 4) h_step_12338
  rw [Finset.card_univ, Fintype.card_fin] at h
  calc _ ≤ (F.S.r : ℝ) * E.Z ^ 4 := h
    _ ≤ E.Z * E.Z ^ 4 := by gcongr
    _ = E.Z ^ 5 := by ring

end MeasureGaloisNs155

open MeasureGaloisNs155 in
theorem aux_sym_9458 : ∃ κ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs1635,
    aux_sym_2804 F.B ≤ E.Z ^ κ ∧
      aux_sym_2804 (E.finsetDef_88 (fun j : Fin F.S.r => F.e j) (fun _ => F.S.aux_sym_3030) (fun j ω => F.X.U ω j) ⊞₂
        E.A⁻¹ • AuxNs2213.finsetDef_253 F) ≤ E.Z ^ κ ∧
      aux_sym_2804 (E.A⁻¹ • AuxNs2213.finsetDef_158 F) ≤ E.Z ^ κ := by
  obtain ⟨c₂, h₂⟩ := AuxNs3964.aux_le_lem_8427 (L := L)
  obtain ⟨c₃, h₃⟩ := AuxNs3964.card_le_lem_311 (L := L) 1
  refine ⟨10, c₂ + c₃, ?_⟩
  intro E hE F
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have h_step_25315 : (F.S.r : ℝ) ≤ E.Z := by rw [F.r_eq]; exact (Nat.cast_le.2 F.r_le).trans F.fld_2145
  have h_step_33826 := aux_lem_27952 F
  have h_step_54534 : ∀ i : Fin F.S.r, AuxNs2909 fun ω => (aux_sym_9732 F i ω, F.X.U ω i) := fun i => (aux_iff_lem_1763.1 h_step_33826).1 i
  have h_step_42166 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_step_20634 : ∀ j, j ≤ F.r → F.S.N j ≤ E.top := by
    intro j hj
    rcases (F.side j hj).2.2 with h | h
    · exact (Nat.le_mul_of_pos_right _ h_step_42166).trans h
    · exact h.le
  have h_step_17474 : F.S.aux_sym_3030 ≤ E.top :=
    ((Nat.le_mul_of_pos_left _ h_step_42166).trans F.aux_sym_2393).trans (h_step_20634 F.r le_rfl)
  have h_step_26009 : E.Z ≤ E.Z ^ 10 := le_self_pow₀ aux_sym_1266 (by norm_num)
  have h_step_41528 : E.Z ^ 5 ≤ E.Z ^ 10 := pow_le_pow_right₀ aux_sym_1266 (by norm_num)
  have hB := h₂ E (hE.mono (by omega)) F.m (F.S.N 0) (E.aux_sym_8338 F.v) (F.X.X 0) F.aux_sym_10919 (aux_lem_12231 F)
  have hnB : aux_sym_2804 F.B ≤ E.Z := (pow_le_pow_iff_left₀ dist_nonneg h_step_1054.le two_ne_zero).1 hB
  have hS := h₃ E (hE.mono (by omega)) F.m' (fun j : Fin F.S.r => F.e j) (fun _ => F.S.aux_sym_3030)
    (fun j ω => F.X.U ω j) (by rw [Fintype.card_fin, pow_one]; exact h_step_25315)
    (fun j => ⟨F.fld_1701.trans F.aux_sym_2600, F.fld_2649, F.fld_2145, AuxNs2764.AuxNs1879.aux_lem_20776 F j, F.fld_755⟩)
    (fun j => AuxNs2909.snd (h_step_54534 j))
  have h_step_27368 : aux_sym_2804 (E.A⁻¹ • AuxNs2213.finsetDef_253 F) ≤ E.Z ^ 5 :=
    finset_le_lem_17 E F (fun j => F.S.N j)
      (fun j => h_step_20634 j (by have := j.isLt; have := F.r_eq; omega)) (aux_sym_9732 F) (fun j => AuxNs2909.aux_decl_90 (h_step_54534 j))
  have h_step_34917 : aux_sym_2804 (E.A⁻¹ • AuxNs2213.finsetDef_158 F) ≤ E.Z ^ 5 :=
    finset_le_lem_17 E F (fun _ => F.S.aux_sym_3030) (fun _ => h_step_17474) (fun j ω => F.X.U ω j)
      (fun j => AuxNs2909.snd (h_step_54534 j))
  refine ⟨hnB.trans h_step_26009, ?_, h_step_34917.trans h_step_41528⟩
  have h := aux_le_lem_3726 (E := E) (E.finsetDef_88 (fun j : Fin F.S.r => F.e j) (fun _ => F.S.aux_sym_3030) (fun j ω => F.X.U ω j))
    (E.A⁻¹ • AuxNs2213.finsetDef_253 F)
  have h_step_24191 : E.Z ^ (1 + 1) ≤ E.Z ^ 5 := pow_le_pow_right₀ aux_sym_1266 (by norm_num)
  have h2 : (2 : ℝ) ≤ E.Z ^ 5 := by linarith [le_self_pow₀ aux_sym_1266 (by norm_num : (5 : ℕ) ≠ 0)]
  have aux_sym_10106 : 2 * E.Z ^ 5 ≤ E.Z ^ 10 := by
    calc 2 * E.Z ^ 5 ≤ E.Z ^ 5 * E.Z ^ 5 := by gcongr
      _ = E.Z ^ 10 := by ring
  linarith

end aux_sym_10207.AuxNs3964.AuxNs2213.MeasureGaloisNs57

end
