module
public import Proofs.Measure.MeasureZmodPrime168
public import Proofs.Measure.MeasureIntegralZmodLe7
public import Proofs.Measure.MeasureZmodPrimeEq78

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.Cone aux_sym_9833.AuxNs6633 aux_sym_9833.AuxNs1532

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (aux_sym_9860 : aux_sym_10109 D)

namespace AuxNs5255

variable {n : ℕ} {v : ℤ} {h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)} {I₀ : Finset aux_sym_247} {L L' : aux_sym_1797 → ℤ} {η : ℝ}

open MeasureZmodNs2

omit [W.IsDense] in
private theorem zmod_lem_142 (aux_sym_6412 : AuxNs5255 W n v h_step_36706 h_step_26997 I₀ L L' η) :
    AuxNs2909 (fun o => (((aux_sym_6412.E₁ o).val : ℕ) : ZMod (p ^ n))) ∧
      Indep (fun o => (((aux_sym_6412.E₁ o).val : ℕ) : ZMod (p ^ n)))
        (fun o => (h_step_26997 o, zmodDef_29 p n (aux_sym_6412.E₁ o), aux_sym_6412.R o, aux_sym_6412.R' o)) := by
  have hU : AuxNs2909 (aux_sym_352 aux_sym_6412.E₁ fun o => (aux_sym_6412.E₂ o, aux_sym_6412.R o, aux_sym_6412.R' o)) := aux_sym_6412.aux_sym_4795
  obtain ⟨aux_sym_4735, -, hind⟩ := aux_sym_3104.1 hU
  have h_step_16059 : AuxNs2909 (aux_sym_352 (fun o => (((aux_sym_6412.E₁ o).val : ℕ) : ZMod (p ^ n))) fun o => zmodDef_29 p n (aux_sym_6412.E₁ o)) :=
    aux_sym_1069.aux_lem_17925 aux_sym_4735 (zmodPrimeCardDef_3 p n)
  obtain ⟨h_step_32379, -, aux_sym_1417⟩ := aux_sym_3104.1 h_step_16059
  have hY : Indep (fun o => (aux_sym_6412.E₂ o, aux_sym_6412.R o, aux_sym_6412.R' o))
      (aux_sym_352 (fun o => (((aux_sym_6412.E₁ o).val : ℕ) : ZMod (p ^ n))) fun o => zmodDef_29 p n (aux_sym_6412.E₁ o)) :=
    hind.symm.mono (aux_sym_1069.aux_lem_22342 _) fun ω ω' h => by simp [aux_sym_352, h]
  have h3 := (Indep.aux_lem_58 hY aux_sym_1417).2
  refine ⟨h_step_32379, h3.mono (aux_sym_1069.aux_lem_22342 _) fun ω ω' h => ?_⟩
  simp only [aux_sym_352, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  simp only [Prod.mk.injEq, h2, h3, h4, and_true]
  rw [← aux_sym_6412.aux_sym_1497 ω, ← aux_sym_6412.aux_sym_1497 ω', h1]

private theorem of_zmod_nnreal_lem_91 (aux_sym_6412 : AuxNs5255 W n v h_step_36706 h_step_26997 I₀ L L' η) {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a)
    (c : ZMod (p ^ n)) :
    aux_sym_6129 (aux_sym_9505 W fun o => (aux_sym_6412.E₁ o, h_step_26997 o, aux_sym_6412.R o, aux_sym_6412.R' o)) (zmodPrimeNnrealDef_6 aux_sym_9860 n a fun o => h_step_36706 o + c * h_step_26997 o) =
      aux_sym_127 p n a := by
  obtain ⟨h_step_32379, hI⟩ := zmod_lem_142 aux_sym_6412
  set Z := fun o => (h_step_26997 o, zmodDef_29 p n (aux_sym_6412.E₁ o), aux_sym_6412.R o, aux_sym_6412.R' o) with aux_sym_5944
  have h_step_45126 := Indep.aux_sym_4519 h_step_32379 hI fun z => Equiv.addRight ((c - v) * z.1)
  have hL : (fun ω => (Equiv.addRight ((c - v) * (Z ω).1)) (((aux_sym_6412.E₁ ω).val : ℕ) : ZMod (p ^ n))) =
      fun o => h_step_36706 o + c * h_step_26997 o := by
    funext ω
    simp only [Equiv.coe_addRight, aux_sym_5944, aux_sym_6412.aux_sym_3282 ω]
    ring
  rw [hL] at h_step_45126
  have hF : aux_sym_9505 W (fun o => (aux_sym_6412.E₁ o, h_step_26997 o, aux_sym_6412.R o, aux_sym_6412.R' o)) =
      aux_sym_9505 W (aux_sym_352 (fun o => h_step_36706 o + c * h_step_26997 o) Z) := by
    apply aux_eq_lem_12077
    · intro ω ω' h
      simp only [aux_sym_352, aux_sym_5944, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      have e1 : h_step_36706 ω = h_step_36706 ω' := by rw [h2] at h1; exact add_right_cancel h1
      have e2 : (((aux_sym_6412.E₁ ω).val : ℕ) : ZMod (p ^ n)) = (((aux_sym_6412.E₁ ω').val : ℕ) : ZMod (p ^ n)) := by
        rw [aux_sym_6412.aux_sym_3282, aux_sym_6412.aux_sym_3282, e1, h2]
      simp only [eq_of_zmod_lem_29 e2 h3, h2, h4, h5]
    · intro ω ω' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have e1 : h_step_36706 ω = h_step_36706 ω' := by
        have a1 := aux_sym_6412.aux_sym_3282 ω
        have a2 := aux_sym_6412.aux_sym_3282 ω'
        rw [h1, a2, h2] at a1
        exact (add_right_cancel a1).symm
      simp only [aux_sym_352, aux_sym_5944, e1, h1, h2, h3, h4]
  rw [hF]
  exact aux_eq_lem_3433 aux_sym_9860 ha h_step_45126.1 h_step_45126.2

private theorem eq_of_nnreal_lem_364 (aux_sym_6412 : AuxNs5255 W n v h_step_36706 h_step_26997 I₀ L L' η) (h_step_53101 : AuxNs2909 (aux_sym_352 h_step_36706 h_step_26997))
    {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) :
    aux_sym_6129 (aux_sym_9505 W fun o => (aux_sym_6412.E₁ o, h_step_26997 o, aux_sym_6412.R o, aux_sym_6412.R' o)) (zmodPrimeNnrealDef_6 aux_sym_9860 n a h_step_26997) = aux_sym_127 p n a := by
  have hU : AuxNs2909 (aux_sym_352 aux_sym_6412.E₁ (aux_sym_352 aux_sym_6412.E₂ fun o => (aux_sym_6412.R o, aux_sym_6412.R' o))) := aux_sym_6412.aux_sym_4795
  obtain ⟨-, hY, hind⟩ := aux_sym_3104.1 hU
  obtain ⟨-, -, h2⟩ := aux_sym_3104.1 hY
  have hI : Indep h_step_26997 (aux_sym_352 aux_sym_6412.E₁ fun o => (aux_sym_6412.R o, aux_sym_6412.R' o)) :=
    (Indep.aux_lem_58 hind h2).2.mono (fun ω ω' h => by rw [← aux_sym_6412.aux_sym_1497 ω, ← aux_sym_6412.aux_sym_1497 ω', h])
      (aux_sym_1069.aux_lem_22342 _)
  have hF : aux_sym_9505 W (fun o => (aux_sym_6412.E₁ o, h_step_26997 o, aux_sym_6412.R o, aux_sym_6412.R' o)) =
      aux_sym_9505 W (aux_sym_352 h_step_26997 (aux_sym_352 aux_sym_6412.E₁ fun o => (aux_sym_6412.R o, aux_sym_6412.R' o))) := by
    apply aux_eq_lem_12077
    · intro ω ω' h
      simp only [aux_sym_352, Prod.mk.injEq] at h
      simp only [h]
    · intro ω ω' h
      simp only [Prod.mk.injEq] at h
      simp only [aux_sym_352, h]
  rw [hF]
  exact aux_eq_lem_3433 aux_sym_9860 ha (aux_sym_3104.1 h_step_53101).2.1 hI

theorem aux_lem_8906 (aux_sym_6412 : AuxNs5255 W n v h_step_36706 h_step_26997 I₀ L L' η) (hW : auxDef_5356) {t lam e aux_sym_5898 : ℝ} {k i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (h : NnrealStruct4 t lam e aux_sym_5898 k i₀ n om) (h_step_53101 : AuxNs2909 (aux_sym_352 h_step_36706 h_step_26997)) :
    (zmodPrimeNnrealDef_6 aux_sym_9860 n (aux_sym_5446 t lam e om n) (fun o => h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o) ⊞₂
        zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_222 t lam e om n) h_step_26997) ⊞₂ aux_sym_9505 W aux_sym_6412.aux_sym_8101 = aux_sym_6412.auxDef_15 aux_sym_9860 t lam e om ∧
      (zmodPrimeNnrealDef_6 aux_sym_9860 n (aux_sym_5446 t lam e om n) (fun o => h_step_36706 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_step_26997 o) ⊞₂
        zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_222 t lam e om n) h_step_26997) ⊞₂ aux_sym_9505 W aux_sym_6412.zmodDef_20 = aux_sym_6412.zmodNnrealDef_9 aux_sym_9860 t lam e om := by
  obtain ⟨-, -, h_step_13127, haS⟩ := aux_lem_14819 h
  have hpos : ∀ μ ∈ aux_decl_165 p, 0 < μ := fun μ hμ => by
    rw [hW.1 p] at hμ
    linarith [hμ.1]
  have hi₀ : i₀ ≤ n := by
    have h1 := h.fld_2754
    have h2 : 0 < 1 / (2 * e) := by
      have := h.aux_sym_1729
      positivity
    have : (i₀ : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have aux_sym_4153 : ∀ i ≤ n, ∀ μ ∈ aux_decl_165 p, 1 ≤ aux_sym_6180 t lam e om n i μ := fun i hi μ hμ => by
    have hc := (aux_le_lem_7806 h (hpos μ hμ) i).2.2.2 hi
    have hy := aux_lem_7883 h (hpos μ hμ)
    have hq := (AuxNs4213.aux_le_lem_4025 hy i).1
    have hω := hy.fld_2652 i
    rw [← NNReal.coe_le_coe, hc, NNReal.coe_one]
    simp only [AuxNs4213.a']
    linarith
  have han : ∀ μ ∈ aux_decl_165 p, aux_sym_6180 t lam e om n n μ ≤ 1 := fun μ hμ => by
    have hc := (aux_le_lem_7806 h (hpos μ hμ) n).2.2.2 le_rfl
    have hy := aux_lem_7883 h (hpos μ hμ)
    have hT := (AuxNs4213.aux_eq_zero_lem_1415 hy).2 n (Nat.sub_le n 1)
    have hk : AuxNs4213.aux_sym_10288 e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) n = 0 := by
      unfold AuxNs4213.aux_sym_10288
      rw [hT]
      split_ifs
      · rfl
      · exact min_eq_left hy.fld_2558.le
    rw [← NNReal.coe_le_coe, hc, NNReal.coe_one]
    simp only [AuxNs4213.a', AuxNs4213.q, hk, Finset.Ioo_self, Finset.sum_empty, hy.aux_sym_954 n hi₀]
    norm_num
  have h_step_29993 : AuxNs2909 (aux_sym_352 aux_sym_6412.E₁ (aux_sym_352 aux_sym_6412.E₂ fun o => (aux_sym_6412.R o, aux_sym_6412.R' o))) := aux_sym_6412.aux_sym_4795
  obtain ⟨aux_sym_4735, hY, -⟩ := aux_sym_3104.1 h_step_29993
  obtain ⟨aux_sym_2947, -, -⟩ := aux_sym_3104.1 hY
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp0.ne'⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp0.ne'⟩
  have hd : p ^ n ∣ p ^ (n + 1) := pow_dvd_pow p (Nat.le_succ n)
  have hcast : ∀ x : ZMod (p ^ (n + 1)), ((x.val : ℕ) : ZMod (p ^ n)) = ZMod.castHom hd (ZMod (p ^ n)) x :=
    fun x => by rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  constructor
  · have hU := of_zmod_lem_228 aux_sym_6412.aux_lem_22693.1 (v : ZMod (p ^ n))
    exact lt_of_zmod_nnreal_lem aux_sym_9860 hW haS h_step_13127 aux_sym_4153 han aux_sym_4735 aux_sym_2947 aux_sym_6412.aux_sym_3282 aux_sym_6412.aux_sym_1497 hU
  · have hU := of_zmod_lem_228 aux_sym_6412.aux_lem_22693.2 ((v + p : ℤ) : ZMod (p ^ n))
    have h_step_45126 := AuxNs2909.aux_sym_4519 h_step_29993 fun y => Equiv.addRight ((p : ZMod (p ^ (n + 1))) * y.1)
    have hF : AuxNs2909 fun o => aux_sym_6412.E₁ o + (p : ZMod (p ^ (n + 1))) * aux_sym_6412.E₂ o := by
      have := (aux_sym_3104.1 h_step_45126).1
      simpa only [aux_sym_352, Equiv.coe_addRight] using this
    have hr : ∀ o, (((aux_sym_6412.E₁ o + (p : ZMod (p ^ (n + 1))) * aux_sym_6412.E₂ o).val : ℕ) : ZMod (p ^ n)) =
        h_step_36706 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_step_26997 o := fun o => by
      rw [hcast, map_add, map_mul, map_natCast, ← hcast, ← hcast, aux_sym_6412.aux_sym_3282, aux_sym_6412.aux_sym_1497]
      push_cast
      ring
    exact lt_of_zmod_nnreal_lem aux_sym_9860 hW haS h_step_13127 aux_sym_4153 han hF aux_sym_2947 hr aux_sym_6412.aux_sym_1497 hU


theorem le_of_zmod_log_lem_7 (aux_sym_6412 : AuxNs5255 W n v h_step_36706 h_step_26997 I₀ L L' η) (hW : auxDef_5356) {t lam e aux_sym_5898 : ℝ} {k i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (h : NnrealStruct4 t lam e aux_sym_5898 k i₀ n om) (h_step_53101 : AuxNs2909 (aux_sym_352 h_step_36706 h_step_26997)) {M : ℝ} (hM : 1 ≤ M)
    (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M) (hSM : aux_sym_5898 ≤ M) (hη : 0 ≤ η) (s' : OnePoint (ZMod p)) :
    aux_sym_127 p n (pS t lam e om n) + aux_sym_127 p n (aux_sym_6561 t lam e om n) - 6 * η * M ^ 2 ≤
      aux_sym_6129 (aux_sym_9505 W (aux_sym_9859 I₀)) (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 s') := by
  obtain ⟨hpS, h_step_32101, -, -⟩ := aux_lem_19954 h
  set X := fun o => (aux_sym_6412.E₁ o, h_step_26997 o, aux_sym_6412.R o, aux_sym_6412.R' o) with hX
  set y := zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 s' with hy
  have aux_sym_903 := aux_lem_27896 (aux_sym_9505 W X) (zmodPrimeNnrealDef_6 aux_sym_9860 n (pS t lam e om n) (aux_sym_4010 h_step_36706 h_step_26997 s'))
    (zmodPrimeNnrealDef_6 aux_sym_9860 n (aux_sym_6561 t lam e om n) (aux_sym_8286 h_step_36706 h_step_26997 s'))
  have hA : aux_sym_6129 (aux_sym_9505 W X) (zmodPrimeNnrealDef_6 aux_sym_9860 n (pS t lam e om n) (aux_sym_4010 h_step_36706 h_step_26997 s')) = aux_sym_127 p n (pS t lam e om n) := by
    rcases s' with _ | s
    · exact eq_of_nnreal_lem_364 aux_sym_9860 aux_sym_6412 h_step_53101 hpS
    · exact of_zmod_nnreal_lem_91 aux_sym_9860 aux_sym_6412 hpS _
  have hB : aux_sym_6129 (aux_sym_9505 W X) (zmodPrimeNnrealDef_6 aux_sym_9860 n (aux_sym_6561 t lam e om n) (aux_sym_8286 h_step_36706 h_step_26997 s')) = aux_sym_127 p n (aux_sym_6561 t lam e om n) := by
    rcases s' with _ | s
    · have e0 : h_step_36706 = fun o => h_step_36706 o + (0 : ZMod (p ^ n)) * h_step_26997 o := by
        funext o
        simp
      show aux_sym_6129 (aux_sym_9505 W X) (zmodPrimeNnrealDef_6 aux_sym_9860 n (aux_sym_6561 t lam e om n) h_step_36706) = _
      have h0 := of_zmod_nnreal_lem_91 aux_sym_9860 aux_sym_6412 h_step_32101 0
      rw [← e0] at h0
      exact h0
    · exact eq_of_nnreal_lem_364 aux_sym_9860 aux_sym_6412 h_step_53101 h_step_32101
  have h_step_9984 : aux_sym_127 p n (pS t lam e om n) + aux_sym_127 p n (aux_sym_6561 t lam e om n) ≤ aux_sym_6129 (aux_sym_9505 W X) y := by
    rw [← hA, ← hB]
    exact aux_sym_903
  have h_step_34045 : ∀ i μ, (pS t lam e om n i μ : ℝ) ≤ 4 * M ∧ (aux_sym_6561 t lam e om n i μ : ℝ) ≤ 4 * M := fun i μ => by
    have hb := aux_le_lem_1851 h i μ
    constructor <;> linarith [hb.1, hb.2.1]
  have hny : aux_sym_2804 y ≤ 6 * M ^ 2 :=
    le_of_zmod_log_lem_9 aux_sym_9860 hW hM hn hnp hpS h_step_32101 (fun i μ => (h_step_34045 i μ).1) (fun i μ => (h_step_34045 i μ).2)
      (aux_lem_14401 (p := p) h_step_53101 s').1
  have hd : dist (aux_sym_9505 W X) (aux_sym_9505 W (aux_sym_9859 I₀)) ≤ η := by
    rw [dist_comm]
    exact aux_sym_6412.dist_fld_2
  have hab := aux_le_lem_3977 y (aux_sym_9505 W X) (aux_sym_9505 W (aux_sym_9859 I₀))
  rw [aux_sym_876 y, aux_sym_876 y] at hab
  have aux_sym_8200 : aux_sym_2804 y * dist (aux_sym_9505 W X) (aux_sym_9505 W (aux_sym_9859 I₀)) ≤ 6 * M ^ 2 * η :=
    mul_le_mul hny hd dist_nonneg (by positivity)
  have := (abs_le.1 hab).2
  linarith [aux_sym_8200, this, h_step_9984]

theorem aux_le_lem_3084 (aux_sym_6412 : AuxNs5255 W n v h_step_36706 h_step_26997 I₀ L L' η) :
    aux_sym_2804 (aux_sym_9505 W aux_sym_6412.aux_sym_8101) ≤ aux_sym_2804 (aux_sym_9505 W (aux_sym_9859 I₀)) + η ∧ aux_sym_2804 (aux_sym_9505 W aux_sym_6412.zmodDef_20) ≤ aux_sym_2804 (aux_sym_9505 W (aux_sym_9859 I₀)) + η := by
  set X : aux_sym_1797 → ZMod (p ^ (n + 1)) × ZMod (p ^ n) × aux_sym_6412.ρ × aux_sym_6412.ρ := fun o => (aux_sym_6412.E₁ o, h_step_26997 o, aux_sym_6412.R o, aux_sym_6412.R' o)
    with h_step_47152
  have hX : Loc X := by
    refine Loc.aux_decl_1006 aux_sym_6412.aux_sym_4795.1 fun ω ω' h => ?_
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [h_step_47152, Prod.mk.injEq, h1, h3, h4, and_true, true_and]
    rw [← aux_sym_6412.aux_sym_1497 ω, ← aux_sym_6412.aux_sym_1497 ω', h2]
  have hp2 : ∀ ω ω', h_step_26997 ω = h_step_26997 ω' →
      (p : ZMod (p ^ (n + 1))) * aux_sym_6412.E₂ ω = (p : ZMod (p ^ (n + 1))) * aux_sym_6412.E₂ ω' := by
    intro ω ω' h
    rw [← aux_sym_6412.aux_sym_1497 ω, ← aux_sym_6412.aux_sym_1497 ω', ZMod.natCast_eq_natCast_iff] at h
    rw [← ZMod.natCast_zmod_val (aux_sym_6412.E₂ ω), ← ZMod.natCast_zmod_val (aux_sym_6412.E₂ ω')]
    have h' := Nat.ModEq.mul_left' p h
    rw [← pow_succ'] at h'
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).2 h'
  have key : ∀ {Δ : Type} (Z : aux_sym_1797 → Δ), auxDef_10189 Z X → aux_sym_2804 (aux_sym_9505 W Z) ≤ aux_sym_2804 (aux_sym_9505 W (aux_sym_9859 I₀)) + η := by
    intro Δ Z aux_sym_5944
    have h_step_40506 : Loc Z := Loc.aux_decl_1006 hX aux_sym_5944
    have h1 : aux_sym_2804 (aux_sym_9505 W Z) ≤ aux_sym_2804 (aux_sym_9505 W X) := by
      have hsq : aux_sym_2804 (aux_sym_9505 W Z) ^ 2 ≤ aux_sym_2804 (aux_sym_9505 W X) ^ 2 := by
        rw [aux_eq_lem_12804 h_step_40506, aux_eq_lem_12804 hX]
        exact aux_le_lem_9674 hX aux_sym_5944
      exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 hsq
    have h2 : aux_sym_2804 (aux_sym_9505 W X) ≤ aux_sym_2804 (aux_sym_9505 W (aux_sym_9859 I₀)) + η := by
      have ht := dist_triangle (aux_sym_9505 W X) (aux_sym_9505 W (aux_sym_9859 I₀)) 0
      have hn : dist (aux_sym_9505 W X) (aux_sym_9505 W (aux_sym_9859 I₀)) ≤ η := by
        rw [dist_comm]
        exact aux_sym_6412.dist_fld_2
      unfold aux_sym_2804
      linarith
    linarith
  refine ⟨key _ fun ω ω' h => ?_, key _ fun ω ω' h => ?_⟩
  · simp only [h_step_47152, Prod.mk.injEq] at h
    simp only [AuxNs5255.aux_sym_8101, h.1, h.2.2.1]
  · simp only [h_step_47152, Prod.mk.injEq] at h
    simp only [AuxNs5255.zmodDef_20, h.1, h.2.2.2, hp2 ω ω' h.2.1]

end AuxNs5255

theorem zmod_lem_35 {n : ℕ} (h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)) (v : ℤ) :
    AuxNs6901 h_step_36706 h_step_26997 ((v : ZMod p) : OnePoint (ZMod p)) (fun o => h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o) h_step_26997 := by
  refine ⟨!![1, (v : ZMod (p ^ n)); 0, 1], by simp [Matrix.det_fin_two_of], ?_, ?_, 1, fun ω => ?_⟩
  · funext ω
    simp [aux_sym_378, Fin.sum_univ_two]
  · funext ω
    simp [aux_sym_378, Fin.sum_univ_two]
  · simp only [Units.val_one, one_mul, aux_sym_4010]
    simp only [aux_sym_1611, pow_zero, Nat.div_one]
    rcases n with _ | n
    · have h0 : ∀ x : ZMod (p ^ 0), x.val = 0 := fun x => by
        have := ZMod.val_lt x
        simp only [pow_zero] at this
        omega
      rw [h0, h0]
    · have hd : p ∣ p ^ (n + 1) := dvd_pow_self p (Nat.succ_ne_zero n)
      rw [← ZMod.cast_eq_val, ← ZMod.cast_eq_val]
      have hc : ∀ x : ZMod (p ^ (n + 1)), (ZMod.cast x : ZMod p) = ZMod.castHom hd (ZMod p) x := fun x => rfl
      rw [hc, hc, map_add, map_add, map_mul, map_mul, map_intCast, map_natCast, ZMod.natCast_zmod_val]

theorem zmod_of_nnreal_lem_11 {n : ℕ} {h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)} (h_step_53101 : AuxNs2909 (aux_sym_352 h_step_36706 h_step_26997)) {om : ℕ → ℝ → ℝ≥0}
    (hom : AuxNs5949 n om) (v : ℤ) :
    zmodPrimeNnrealDef_6 aux_sym_9860 n om (fun o => h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o) ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om h_step_26997 =
      zmodPrimeNnrealDef_6 aux_sym_9860 n om h_step_36706 ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om h_step_26997 := by
  have hs := zmod_lem_72 aux_sym_9860 hom hom 0 (fun m μ _ => by simp) 1 (v : ZMod (p ^ n)) h_step_53101
  have he : (fun ω => ((1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * h_step_36706 ω +
      (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * (v : ZMod (p ^ n)) * h_step_26997 ω) =
      fun o => h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o := by
    funext ω
    simp
  rw [he] at hs
  exact hs

end aux_sym_9833
