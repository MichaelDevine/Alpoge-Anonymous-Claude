import Proofs.General.AuxLemmas933
import Proofs.General.CardLe3
import Proofs.Measure.MeasureTendstoEventually7
import Proofs.Measure.MeasureFilterDist
import Proofs.General.ExpLogNnrealLe5

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387 aux_sym_7135 AuxNs163 aux_sym_6278 nnrealDef_157)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

namespace AuxNs248

private theorem aux_eq_zero_lem_1817 {ι : Type} {dep : ι → ℕ} {l : ι} (hl : dep l = 1) :
    ∃ b₀ : aux_sym_788 dep, G.aux_sym_788.aux_sym_73 b₀ = l ∧ G.aux_sym_788.aux_decl_404 b₀ = 0 ∧ ∀ β : aux_sym_788 dep, G.aux_sym_788.aux_sym_73 β = l → β = b₀ := by
  refine ⟨⟨(l, 0), by change 0 < dep l; omega⟩, rfl, rfl, ?_⟩
  rintro ⟨⟨l', j⟩, hj⟩ hβ
  have hl' : l' = l := hβ
  subst hl'
  have hj' : j < dep l' := hj
  have hj0 : j = 0 := by omega
  subst hj0
  rfl

private theorem nnreal_lem_58 {n o : ℕ} (ho : o < n) (i : ℕ) :
    (aux_sym_6278 (n := n) o i : Fin n → ℝ≥0) = nnrealDef_31 ⟨o, ho⟩ i := by
  funext j
  unfold aux_sym_6278 nnrealDef_31
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]

variable {A : AuxStruct6} {n : ℕ}

private theorem aux_lem_530 (K : aux_sym_190 A n) (c d : K.C → ℤ) : K.val (c + d) = K.val c + K.val d := by
  simp [aux_sym_190.val, add_mul, Finset.sum_add_distrib]

private theorem aux_sym_290 (K : aux_sym_190 A n) : K.val (0 : K.C → ℤ) = 0 := by
  simp [aux_sym_190.val]

private theorem aux_eq_lem_3154 (K : aux_sym_190 A n) (m : ℤ) : K.val (Pi.single (∅ : K.C) m) = (m : A.AuxStruct4) := by
  simp [aux_sym_190.val, Pi.single_apply, K.fld_1778]

private theorem aux_eq_lem_13922 {ι : Type} [DecidableEq ι] (K : aux_sym_190 A n) {dep : ι → ℕ} {l : ι}
    {b₀ : aux_sym_788 dep} (hb₀ : G.aux_sym_788.aux_sym_73 b₀ = l) (huniq : ∀ β : aux_sym_788 dep, G.aux_sym_788.aux_sym_73 β = l → β = b₀)
    (z z' : ι → K.C → ℤ) (c : A.AuxStruct4) (hoff : ∀ l', l' ≠ l → z' l' = z l')
    (aux_sym_1515 : K.val (z' l) = K.val (z l) + c) :
    auxDef_653 (fun _ : Unit => ((b₀, false) : AuxStruct196 dep)) (fun _ => (b₀, true)) (fun _ => c)
      (auxDef_5215 K dep z) = auxDef_5215 K dep z' := by
  funext x x'
  obtain ⟨β, e⟩ := x
  cases e with
  | true => simp [auxDef_653, auxDef_5215, G.aux_sym_53]
  | false =>
    by_cases hβ : β = b₀
    · subst hβ
      simp only [auxDef_653, auxDef_5215, G.aux_sym_53, hb₀, aux_sym_1515, Finset.univ_unique, Finset.sum_singleton,
        ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · have hl : G.aux_sym_788.aux_sym_73 β ≠ l := fun h => hβ (huniq β h)
      have aux_sym_8036 : ((b₀, false) : AuxStruct196 dep) ≠ (β, false) := fun h => hβ (Prod.mk.inj h).1.symm
      simp [auxDef_653, auxDef_5215, G.aux_sym_53, aux_sym_8036, hoff _ hl]

private theorem aux_le_lem_8463 (X Y : A.M.Sub Unit) : AuxStruct315.rel X Y ≤ 1 := by
  have mass : aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 := A.aux_sym_127
  have h₁ := aux_sym_7861.aux_sym_630 X
  have h₂ := aux_sym_7861.aux_sym_10201 (X ⊓ Y)
  rw [AuxStruct315.rel]
  linarith

private theorem le_of_exp_lem_20 (house : AuxNs2119) (K : aux_sym_190 A n) (hN : K.AuxNs2514) (c : K.C → ℤ) (X : ℝ)
    (hX : ∀ I, 0 ≤ X - K.aux_sym_90 I) (hc : ∀ I, |(c I : ℝ)| ≤ Real.exp (X - K.aux_sym_90 I)) :
    aux_sym_2211 (K.val c) ≤ X + 2 * (K.J / K.Q) + 1 := by
  have h_step_23533 : 0 ≤ K.J / K.Q := div_nonneg hN.aux_lt_lem_956.le hN.aux_lt_lem_1298.le
  have h_step_54353 : 0 ≤ X := by linarith [hX ∅, (hN.aux_le_lem_10540 ∅).1]
  have h_step_12338 : ∀ I, aux_sym_2211 ((c I : A.AuxStruct4) * K.mon I) ≤ X + K.J / K.Q := fun I => by
    have h₁ := (house ((c I : ℤ) : A.AuxStruct4) (K.mon I)).2.2.1
    have h₂ := (house (0 : A.AuxStruct4) 0).2.2.2.2.2.2.1 (c I) (X - K.aux_sym_90 I) (hX I) (hc I)
    have h₃ := hN.field.2.2 I
    linarith
  have hsum := ((house (0 : A.AuxStruct4) 0).2.2.2.2.2.2.2.2 (fun I => (c I : A.AuxStruct4) * K.mon I)
    (X + K.J / K.Q) (add_nonneg h_step_54353 h_step_23533) h_step_12338).1
  have hcard : Real.log (Fintype.card K.C + 1) ≤ K.J / K.Q + 1 := by
    rw [Fintype.card_finset, Fintype.card_fin]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have aux_sym_5406 : ((2 ^ K.r : ℕ) : ℝ) + 1 ≤ Real.exp (K.r + 1) := by
      push_cast
      have h1 : (1 : ℝ) ≤ 2 ^ K.r := one_le_pow₀ (by norm_num)
      calc (2 : ℝ) ^ K.r + 1 ≤ 2 ^ (K.r + 1) := by rw [pow_succ]; linarith
        _ ≤ Real.exp 1 ^ (K.r + 1) := pow_le_pow_left₀ (by norm_num) h2 _
        _ = Real.exp (K.r + 1) := by rw [← Real.exp_nat_mul, mul_one]; push_cast; rfl
    have := (Real.log_le_iff_le_exp (by positivity)).2 aux_sym_5406
    have hr := hN.field.2.1
    linarith
  simp only [aux_sym_190.val]
  linarith

private theorem aux_le_lem_5236 {K : aux_sym_190 A n} (hN : K.AuxNs2514) {len G aux_sym_6587 r : ℝ}
    (hlen : len ≤ G * aux_sym_6587 * r) (h_step_41509 : 0 ≤ G) (h_step_11323 : G ≤ K.Q * K.lam) (h_step_16254 : 0 ≤ aux_sym_6587)
    (hlu : aux_sym_6587 ≤ K.aux_sym_10236) (hr : r ≤ 1) : len ≤ 3 * K.aux_sym_5656 2 * K.J := by
  have h_step_15765 := hN.aux_lt_lem_956
  have h_step_37400 : K.aux_sym_10236 ≤ K.J / (K.Q : ℝ) ^ 60 := by linarith [hN.aux_sym_9445.2.1, hN.aux_sym_9445.2.2.1]
  have e : K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) = K.aux_sym_5656 59 * K.J := by
    rw [aux_sym_190.AuxNs2514.aux_eq_lem_12762]
    have := (hN.aux_lt_lem_883 59).ne'
    field_simp
  have h₁ : G * aux_sym_6587 * r ≤ G * K.aux_sym_10236 := by
    have := mul_le_mul_of_nonneg_left hlu h_step_41509
    have h0 : 0 ≤ G * aux_sym_6587 := mul_nonneg h_step_41509 h_step_16254
    nlinarith
  have h₂ : G * K.aux_sym_10236 ≤ K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) :=
    mul_le_mul h_step_11323 h_step_37400 (by linarith [hN.aux_sym_9445.1]) (mul_nonneg hN.aux_lt_lem_1298.le hN.aux_sym_9855.le)
  have h₃ := mul_le_mul_of_nonneg_right (hN.aux_le_lem_9100 (i := 2) (j := 59) (by norm_num)) h_step_15765.le
  have h₄ := mul_pos (hN.aux_lt_lem_457 2) h_step_15765
  linarith

private theorem aux_le_lem_10451 {K : aux_sym_190 A n} (hN : K.AuxNs2514) {mid Lw aux_sym_2727 aux_sym_7622 hg aux_sym_9945 : ℝ}
    (hk : (1 : ℝ) ≤ K.k) (h0 : 0 ≤ mid) (hL : K.k * K.aux_sym_5656 4 ≤ Lw)
    (aux_sym_10160 : Lw * mid ≤ K.k * aux_sym_2727 - aux_sym_7622 + aux_sym_9945) (hHL : K.k * (hg - 3 * K.aux_sym_5656 9 * K.lam * K.J) ≤ aux_sym_7622)
    (h_step_14152 : aux_sym_2727 ≤ hg + K.aux_sym_5656 60 * K.lam * K.J) (aux_sym_6613 : aux_sym_9945 ≤ K.J) : mid ≤ 5 * K.aux_sym_5656 5 * K.J := by
  have h_step_53081 : (0 : ℝ) < K.k := one_pos.trans_le hk
  have h_step_15765 := hN.aux_lt_lem_956
  have aux_sym_8200 : K.aux_sym_5656 4 * K.aux_sym_5656 5 = K.aux_sym_5656 9 * K.lam := aux_sym_190.AuxNs2514.aux_eq_lem_7133 4 5
  have h_step_4333 : K.J ≤ K.k * K.aux_sym_5656 9 * K.lam * K.J := by
    have h₂ : (1 : ℝ) ≤ K.k * K.aux_sym_5656 9 * K.lam :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk
        (hN.aux_le_lem_8983 (by norm_num))) hN.aux_le_lem_6335
    exact le_mul_of_one_le_left h_step_15765.le h₂
  have h_step_14821 : (K.k : ℝ) * (K.aux_sym_5656 60 * K.lam * K.J) ≤ K.k * (K.aux_sym_5656 9 * K.lam * K.J) := by
    have h₁ := hN.aux_le_lem_9100 (i := 9) (j := 60) (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hN.aux_sym_9855.le) h_step_15765.le
    exact mul_le_mul_of_nonneg_left h₂ h_step_53081.le
  have h_step_41247 := mul_le_mul_of_nonneg_left h_step_14152 h_step_53081.le
  have h_step_35783 : (K.k : ℝ) * K.aux_sym_5656 4 * mid ≤ Lw * mid := mul_le_mul_of_nonneg_right hL h0
  have key : (K.k : ℝ) * K.aux_sym_5656 4 * mid ≤ (K.k : ℝ) * K.aux_sym_5656 4 * (5 * K.aux_sym_5656 5 * K.J) := by
    have e : (K.k : ℝ) * K.aux_sym_5656 4 * (5 * K.aux_sym_5656 5 * K.J) = 5 * (K.k * K.aux_sym_5656 9 * K.lam * K.J) := by
      rw [show (K.k : ℝ) * K.aux_sym_5656 4 * (5 * K.aux_sym_5656 5 * K.J) = 5 * (K.k * (K.aux_sym_5656 4 * K.aux_sym_5656 5) * K.J) by
        ring, aux_sym_8200]
      ring
    rw [e]
    linarith
  exact le_of_mul_le_mul_left key (mul_pos h_step_53081 (hN.aux_lt_lem_457 4))

private theorem aux_le_lem_7119 {K : aux_sym_190 A n} (hN : K.AuxNs2514)
    {h_step_11783 h_step_19665 h_step_3581 h_step_3065 h_step_39556 G r₁ r₂ d₁ d₂ : ℝ} (t₁ : h_step_11783 ≤ h_step_19665 + h_step_3581) (t₂ : h_step_3581 ≤ h_step_3065 + h_step_39556)
    (l₁ : h_step_19665 ≤ G * r₁) (l₂ : h_step_39556 ≤ G * r₂) (hmid : h_step_3065 ≤ 5 * K.aux_sym_5656 5 * K.J)
    (hG : G ≤ K.Q * K.lam * (3 * K.J)) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hd₁ : r₁ ≤ d₁)
    (hd₂ : r₂ ≤ d₂)
    (dA : d₁ ≤ 2 * (1 / (K.Q : ℝ) ^ 32 + (1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.aux_sym_5656 4) / K.lam) +
      1 / (K.Q : ℝ) ^ 60))
    (h_step_10505 : d₂ ≤ 2 * (1 / (K.Q : ℝ) ^ 32 + 2 * (5 * K.aux_sym_5656 4) / K.lam + 1 / (K.Q : ℝ) ^ 32 +
      1 / (K.Q : ℝ) ^ 60)) : h_step_11783 ≤ 3 * K.aux_sym_5656 2 * K.J := by
  have h_step_15765 := hN.aux_lt_lem_956
  have hw : (1 : ℝ) / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.aux_le_lem_17 (x := 1) zero_le_one (i := 4) (j := 32) (by norm_num)
    linarith
  have hw' : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.aux_le_lem_17 (x := 1) zero_le_one (i := 4) (j := 60) (by norm_num)
    linarith
  have hq4 := (hN.aux_lt_lem_883 4).ne'
  have h_step_17229 := hN.aux_sym_9855.ne'
  have hr₁' : 2 * (2 * K.aux_sym_5656 4) / K.lam = 4 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [aux_sym_190.AuxNs2514.aux_eq_lem_12762]
    field_simp
    ring
  have hr₂' : 2 * (5 * K.aux_sym_5656 4) / K.lam = 10 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [aux_sym_190.AuxNs2514.aux_eq_lem_12762]
    field_simp
    ring
  rw [hr₁'] at dA
  rw [hr₂'] at h_step_10505
  have hw0 : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 4 := by positivity
  have hsum : r₁ + r₂ ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by linarith
  have h_step_38694 : 0 ≤ K.Q * K.lam * (3 * K.J) := by
    have := hN.aux_lt_lem_1298
    have := hN.aux_sym_9855
    positivity
  have h₂ := mul_le_mul hG hsum (add_nonneg hr₁ hr₂) h_step_38694
  have e : K.Q * K.lam * (3 * K.J) * (30 * (1 / (K.Q : ℝ) ^ 4)) = 90 * K.aux_sym_5656 3 * K.J := by
    rw [aux_sym_190.AuxNs2514.aux_eq_lem_12762]
    have := (hN.aux_lt_lem_883 3).ne'
    field_simp
    ring
  have hfin : 90 * K.aux_sym_5656 3 * K.J + 5 * K.aux_sym_5656 5 * K.J ≤ 3 * K.aux_sym_5656 2 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (hN.aux_le_lem_760 (i := 2) (j := 3) (by norm_num)) h_step_15765.le
    have h₃ := mul_le_mul_of_nonneg_right (hN.aux_le_lem_760 (i := 2) (j := 5) (by norm_num)) h_step_15765.le
    have h₄ := mul_pos (hN.aux_lt_lem_457 2) h_step_15765
    linarith
  linarith

end AuxNs248

theorem aux_lem_15271 : auxDef_11770 := by
  intro house aux_sym_2777 aux_sym_9045 aux_sym_9893 aux_sym_3173 aux_sym_2161 aux_sym_4060 aux_sym_7680 aux_sym_9546 aux_sym_8871 A n ι
    _ _ K dep τ a hN shape V z l u G₀ g b s hz h_step_32633 aux_sym_6589 hu h_step_6405 h_step_16691 hG₁ hG₂ hs
  obtain ⟨b₀, h_step_26172, h_step_42055, h_step_44284⟩ := AuxNs248.aux_eq_zero_lem_1817 h_step_32633
  have aux_sym_8090 : ∀ β, s β = if β = b₀ then 1 else 0 := by
    intro β
    rw [hs β]
    by_cases hβ : β = b₀
    · subst hβ
      simp [h_step_26172]
    · have h_step_3434 : G.aux_sym_788.aux_sym_73 β ≠ l := fun h => hβ (h_step_44284 β h)
      simp [hβ, h_step_3434]
  have hwk : ∀ β, s β ≤ 1 ∧ (0 : aux_sym_788 dep → ℝ≥0) β ≤ 1 := by
    intro β
    rw [aux_sym_8090 β]
    constructor
    · split_ifs <;> simp
    · simp
  have h_step_33818 : nnrealDef_157 s (0 : aux_sym_788 dep → ℝ≥0) := ⟨hwk, b₀, Or.inl (by rw [aux_sym_8090 b₀]; simp)⟩
  have mk := aux_sym_2777 K hN
  obtain ⟨-, hframe⟩ := aux_sym_9893 K
  have aux_sym_8186 := K.S.aux_sym_8186
  obtain ⟨h_step_10209, h_step_14293, h_step_14152, -, -⟩ := V.rep s 0 hwk
  have hloc : ∀ α, aux_sym_4249.aux_sym_1256.Loc (a.F α) := a.aux_sym_662.1
  have h_step_18664 := hN.aux_lt_lem_1298
  have h_step_15765 := hN.aux_lt_lem_956
  have aux_sym_969 : 2 ≤ K.k := by
    have h₁ := hN.nodes.1
    have h₂ := hN.aux_le_lem_7539 (i := 0) (j := 122) (by norm_num)
    simp at h₂
    omega
  have h_step_17142 : 0 < K.k := by omega
  have h_step_53081 : (0 : ℝ) < K.k := by exact_mod_cast h_step_17142
  have h_step_55835 : (K.k : ℝ) ≤ Real.exp K.aux_sym_10236 := hN.nodes.2.2.2.2.1
  have h_step_48842 : K.aux_sym_10236 ≤ K.J / (K.Q : ℝ) ^ 12 := by
    have := div_le_div_of_nonneg_left h_step_15765.le (hN.aux_lt_lem_883 12)
      (hN.aux_le_lem_42 (i := 12) (j := 60) (by norm_num))
    linarith [hN.aux_sym_9445.2.1, hN.aux_sym_9445.2.2.1]
  have h_step_7331 : K.sig ≤ K.lam := by linarith [hN.aux_le_lem_9301.2, hN.aux_sym_9855]
  have h_step_9114 := hN.aux_lem_27493
  have h_step_11323 : (G₀ : ℝ) ≤ K.Q * K.lam := hG₁.trans (mul_le_mul h_step_16691 h_step_7331 h_step_9114.le h_step_18664.le)
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact aux_sym_6589 (zero_dvd_iff.1 hu)
  have huG : u ^ G₀ ≠ 0 := pow_ne_zero _ hu0
  have h_step_30686 := aux_sym_8186.len.le a.q (u ^ G₀)
  have h_step_1845 : ∀ X Y : A.M.Sub Unit,
      A.B.normLogSumDef a.q (u ^ G₀) X Y ≤ G₀ * aux_sym_4393 u * AuxStruct315.rel X Y := by
    intro X Y
    rw [← h_step_6405]
    exact (h_step_30686 X Y huG).2
  have h_step_9957 : ∀ z' : ι → K.C → ℤ, a.aux_sym_7570 z' → expDef_79 K a.q a.aux_sym_9930 2 z' := fun z' h l' I =>
    (h l' I).trans (by gcongr; norm_num)
  have h_step_16254 : 0 ≤ aux_sym_4393 u := (house u 0).1
  have h_step_27044 : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have h_step_27059 : 3 * K.x ≤ a.aux_sym_9930 l * Real.log ((a.q : ℕ) : ℝ) := by
    by_contra hlt'
    have hlt := not_le.1 hlt'
    apply aux_sym_6589
    have h0 : z l = 0 := by
      funext I
      have h₁ := hz l I
      rw [← Real.exp_log (pow_pos h_step_27044 (a.aux_sym_9930 l)), Real.log_pow] at h₁
      exact hN.eq_zero_of_exp_lem_2 hlt (by norm_num) h₁
    rw [h0]
    exact AuxNs248.aux_sym_290 K
  have h_step_20228 : K.aux_sym_7415 (a.aux_sym_9930 l * Real.log ((a.q : ℕ) : ℝ)) ∅ = K.J / (K.Q : ℝ) ^ 12 := by
    rw [aux_sym_190.aux_sym_7415, if_pos h_step_27059, aux_sym_190.aux_sym_90, if_pos rfl, sub_zero]
  let aux_sym_529 : Fin K.k → ι → K.C → ℤ := fun v => z + Pi.single l (Pi.single ∅ ((v : ℤ) + 1))
  let aux_sym_4774 : Fin K.k → ℤ := fun v => (v : ℤ) + 1
  have aux_sym_6804 : ∀ v, aux_sym_4774 v ≠ 0 := fun v => by simp only [aux_sym_4774]; omega
  by_cases aux_sym_10268 : ∃ v, -K.val (z l) = ((aux_sym_4774 v : ℤ) : A.AuxStruct4)
  ·
    obtain ⟨v, hv'⟩ := aux_sym_10268
    have h_step_34727 : K.val (z l) = ((-(aux_sym_4774 v) : ℤ) : A.AuxStruct4) := by rw [Int.cast_neg, ← hv', neg_neg]
    have h_step_41736 : aux_sym_4393 u ≤ K.aux_sym_10236 := by
      have h₁ := (house u (K.val (z l))).2.2.2.2.2.1 aux_sym_6589 hu
      have h₂ := (house (K.val (z l)) 0).2.1
      have h₃ := (house (0 : A.AuxStruct4) 0).2.2.2.2.2.2.1 (-(aux_sym_4774 v)) K.aux_sym_10236 (by linarith [hN.aux_sym_9445.1]) (by
        have hv1 : ((v : ℕ) : ℝ) + 1 ≤ K.k := by exact_mod_cast v.2
        simp only [aux_sym_4774]
        push_cast
        rw [abs_neg, abs_of_nonneg (by positivity)]
        linarith)
      rw [h_step_34727] at h₁ h₂
      linarith
    exact AuxNs248.aux_le_lem_5236 hN (h_step_1845 _ _) (Nat.cast_nonneg G₀) h_step_11323 h_step_16254 h_step_41736
      (AuxNs248.aux_le_lem_8463 _ _)
  simp only [not_exists] at aux_sym_10268
  have aux_sym_6080 : ∀ v, expDef_79 K a.q a.aux_sym_9930 2 (aux_sym_529 v) := by
    intro v l' I
    have h₁ := hz l' I
    have aux_sym_1386 : (1 : ℝ) ≤ ((a.q : ℕ) : ℝ) ^ a.aux_sym_9930 l' :=
      one_le_pow₀ (by exact_mod_cast a.q.2.one_lt.le)
    have he1 : Real.exp K.aux_sym_10236 ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := Real.exp_le_exp.2 h_step_48842
    have hB : (0 : ℝ) ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := (Real.exp_pos _).le
    have hv1 : ((v : ℕ) : ℝ) + 1 ≤ K.k := by exact_mod_cast v.2
    have h_step_13455 : |((Pi.single l (Pi.single (∅ : K.C) ((v : ℤ) + 1)) : ι → K.C → ℤ) l' I : ℝ)| ≤
        ((a.q : ℕ) : ℝ) ^ a.aux_sym_9930 l' * Real.exp (K.aux_sym_7415 (a.aux_sym_9930 l' * Real.log ((a.q : ℕ) : ℝ)) I) := by
      by_cases hl' : l' = l
      · subst hl'
        by_cases hI : I = ∅
        · subst hI
          rw [h_step_20228]
          simp only [Pi.single_eq_same]
          push_cast
          rw [abs_of_nonneg (by positivity)]
          nlinarith
        · rw [Pi.single_eq_same, Pi.single_eq_of_ne hI, Int.cast_zero, abs_zero]
          positivity
      · rw [Pi.single_eq_of_ne hl', Pi.zero_apply, Int.cast_zero, abs_zero]
        positivity
    simp only [Nat.cast_one, one_mul] at h₁
    calc |((aux_sym_529 v l' I : ℤ) : ℝ)| ≤ |((z l' I : ℤ) : ℝ)| +
          |((Pi.single l (Pi.single (∅ : K.C) ((v : ℤ) + 1)) : ι → K.C → ℤ) l' I : ℝ)| := by
          simp only [aux_sym_529, Pi.add_apply]
          push_cast
          exact abs_add_le _ _
      _ ≤ 2 * (((a.q : ℕ) : ℝ) ^ a.aux_sym_9930 l' * Real.exp (K.aux_sym_7415 (a.aux_sym_9930 l' * Real.log ((a.q : ℕ) : ℝ)) I)) := by
        linarith
  have h_step_46598 : ∀ v, K.val (aux_sym_529 v l) = K.val (z l) + ((aux_sym_4774 v : ℤ) : A.AuxStruct4) := by
    intro v
    simp only [aux_sym_529, aux_sym_4774, Pi.add_apply, Pi.single_eq_same]
    rw [AuxNs248.aux_lem_530, AuxNs248.aux_eq_lem_3154]
  have aux_sym_3375 : ∀ v, aux_sym_10349 (auxDef_1178 (a.mv (aux_sym_529 v)) a.F) (aux_sym_387 (auxDef_1630 K dep (aux_sym_529 v)) a.F) K.π ∧
      aux_sym_7624 (auxDef_1630 K dep (aux_sym_529 v)) (K.aux_sym_6674 (AuxStruct196 dep))
        (auxDef_653 (fun _ : Unit => ((b₀, false) : AuxStruct196 dep)) (fun _ => (b₀, true))
          (fun _ => ((aux_sym_4774 v : ℤ) : A.AuxStruct4)) (auxDef_5215 K dep z)) := by
    intro v
    refine ⟨a.fld_1858 _ (aux_sym_6080 v), ?_⟩
    have hp := (hframe dep (aux_sym_529 v) 0).2.2.2.1
    rw [(hframe dep 0 0).1, zero_add] at hp
    rwa [AuxNs248.aux_eq_lem_13922 K h_step_26172 h_step_44284 z (aux_sym_529 v) _ (fun l' hl' => by
      simp [aux_sym_529, Pi.single_eq_of_ne hl']) (h_step_46598 v)]
  have aux_sym_5033 : aux_sym_437 (fun j : Fin n => G.wt dep s 0 (((b₀, false) : AuxStruct196 dep), j))
      (fun j : Fin n => G.wt dep s 0 (((b₀, true) : AuxStruct196 dep), j)) := by
    have ho : G.aux_sym_788.aux_decl_404 b₀ < n := by rw [h_step_42055]; exact hN.aux_sym_974
    have e₁ : (fun j : Fin n => G.wt dep s 0 (((b₀, false) : AuxStruct196 dep), j)) =
        aux_sym_6278 (G.aux_sym_788.aux_decl_404 b₀) (0 + 1) := by
      funext j
      simp [G.wt, aux_sym_6278, h_step_42055, aux_sym_8090]
    have e₀ : (fun j : Fin n => G.wt dep s 0 (((b₀, true) : AuxStruct196 dep), j)) =
        aux_sym_6278 (G.aux_sym_788.aux_decl_404 b₀) 0 := by
      funext j
      simp [G.wt, aux_sym_6278, h_step_42055]
    rw [e₁, e₀, AuxNs248.nnreal_lem_58 ho, AuxNs248.nnreal_lem_58 ho]
    exact aux_lem_29020 _ 0
  obtain ⟨C, hCD, h_step_41400⟩ := aux_sym_2161 K hN a.F (K.aux_sym_6674 (AuxStruct196 dep)) (auxDef_5215 K dep z) (b₀, false)
    (b₀, true) (G.wt dep s 0) (V.x s 0) aux_sym_4774 (fun v => a.mv (aux_sym_529 v)) (fun v => auxDef_1630 K dep (aux_sym_529 v))
    hloc (by simp) aux_sym_5033 (fun v w h => by simpa [aux_sym_4774, Fin.ext_iff] using h)
    (fun v => by
      have := v.2
      simp only [aux_sym_4774]
      rw [abs_of_nonneg (by positivity)]
      omega)
    h_step_10209 h_step_14293 (fun P => (hframe dep z z).2.2.2.2.1 P) aux_sym_3375
  have h_step_2540 : aux_sym_2211 (0 : A.AuxStruct4) ≤ 3 * K.J := by
    have := (house (0 : A.AuxStruct4) 0).2.2.2.2.2.2.1 0 0 le_rfl (by simp)
    simp only [Int.cast_zero] at this
    linarith
  have h_step_4666 : ∀ v, (0 : A.AuxStruct4) ≠ ((aux_sym_4774 v : ℤ) : A.AuxStruct4) := fun v h => by
    have h' : ((aux_sym_4774 v : ℤ) : A.AuxStruct4) = 0 := h.symm
    exact aux_sym_6804 v (by exact_mod_cast h')
  have h_step_7959 : 0 ≤ Real.log ((a.q : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have h_step_25737 : aux_sym_2211 (K.val (z l)) ≤ 3 * K.J := by
    have hX : ∀ I, 0 ≤ a.aux_sym_9930 l * Real.log ((a.q : ℕ) : ℝ) + K.J / (K.Q : ℝ) ^ 12 - K.aux_sym_90 I :=
      fun I => by linarith [(hN.aux_le_lem_10540 I).2, hN.aux_sym_9445.2.2.2.2.2, div_pos h_step_15765 (hN.aux_lt_lem_883 12)]
    have hb := AuxNs248.le_of_exp_lem_20 house K hN (z l) _ hX (fun I => by
      have h₁ := hz l I
      simp only [Nat.cast_one, one_mul] at h₁
      rw [aux_sym_190.aux_sym_7415, if_pos h_step_27059] at h₁
      rwa [add_sub_assoc, Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos h_step_27044 _)])
    have h₁ := (a.aux_sym_4537 l).2
    have h₂ : K.J / K.Q ≤ K.J / 100 := div_le_div_of_nonneg_left h_step_15765.le (by norm_num) hN.aux_le_lem_3416
    have h₃ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J / K.Q :=
      div_le_div_of_nonneg_left h_step_15765.le h_step_18664
        (by simpa using hN.aux_le_lem_42 (i := 1) (j := 12) (by norm_num))
    have h₄ : (1 : ℝ) ≤ K.J / 100 := by
      rw [le_div_iff₀ (by norm_num)]
      have := hN.aux_sym_1946
      have := hN.aux_le_lem_2126 (i := 1) (j := 60) (by norm_num)
      nlinarith [hN.aux_le_lem_3416]
    linarith
  have h_step_12595 : aux_sym_4393 u ≤ 3 * K.J := by
    have h₁ := (house u (K.val (z l))).2.2.2.2.2.1 aux_sym_6589 hu
    have h₂ := (house (K.val (z l)) 0).2.1
    linarith
  have h_step_30368 := AuxNs248.aux_eq_lem_13922 K h_step_26172 h_step_44284 z z 0 (fun _ _ => rfl) (by rw [add_zero])
  have h_step_22487 := AuxNs248.aux_eq_lem_13922 K h_step_26172 h_step_44284 z (Function.update z l 0) (-K.val (z l))
    (fun l' hl' => Function.update_of_ne hl' _ _) (by
      rw [Function.update_self, AuxNs248.aux_sym_290, add_neg_cancel])
  have hlhs : aux_sym_2211 (-K.val (z l)) ≤ 3 * K.J := by
    rw [(house (K.val (z l)) 0).2.2.2.2.1]
    exact h_step_25737
  have h_step_14179 := h_step_41400 0 h_step_2540 h_step_4666
  rw [h_step_30368] at h_step_14179
  have h_step_14992 := h_step_41400 (-K.val (z l)) hlhs aux_sym_10268
  rw [h_step_22487] at h_step_14992
  have h_step_28198 : ∀ β, s β ≤ (0 : aux_sym_788 dep → ℝ≥0) β ∨
      Function.update z l 0 (G.aux_sym_788.aux_sym_73 β) = (0 : ι → K.C → ℤ) (G.aux_sym_788.aux_sym_73 β) := by
    intro β
    by_cases hβ : G.aux_sym_788.aux_sym_73 β = l
    · right
      rw [hβ]
      simp
    · left
      rw [hs β]
      simp [hβ]
  have h_step_12926 := aux_sym_3173 K hN a.F (Function.update z l 0) 0 s 0 _ _ _ _ _ h_step_28198 h_step_14992
  have rk := aux_sym_9045 K hN a.F (auxDef_5215 K dep z)
  have aux_sym_4806 := aux_sym_9045 K hN a.F (K.aux_sym_6674 (AuxStruct196 dep))
  have aux_sym_5170 := aux_sym_9045 K hN a.F (auxDef_5215 K dep 0)
  have h_step_38700 := (hframe dep (-z) z).2.2.2.1
  rw [add_neg_cancel, (hframe dep 0 0).1] at h_step_38700
  have h_step_14939 := rk.back (auxDef_1630 K dep z) (auxDef_1630 K dep (-z)) (K.aux_sym_6674 (AuxStruct196 dep)) (a.mv z) _ _ _ 98 _ hloc
    (a.fld_1858 z (h_step_9957 z hz)) ((hframe dep z z).2.2.1) h_step_38700 h_step_14179
  have h_step_35738 : (K.k : ℝ) * (2 * K.aux_sym_5656 60) ≤ K.k * K.aux_sym_5656 50 := by
    have h₁ := hN.aux_le_lem_760 (i := 50) (j := 60) (by norm_num)
    have h₂ := hN.aux_lt_lem_457 60
    exact mul_le_mul_of_nonneg_left (by linarith) h_step_53081.le
  have h_step_14054 : (K.k : ℝ) * (2 * K.aux_sym_5656 60) ≤ K.k * K.aux_sym_5656 52 := by
    have h₁ := hN.aux_le_lem_760 (i := 52) (j := 60) (by norm_num)
    have h₂ := hN.aux_lt_lem_457 60
    exact mul_le_mul_of_nonneg_left (by linarith) h_step_53081.le
  have h_step_33051 : 2 ≤ K.Q ^ 10 := by
    have := hN.aux_le_lem_7539 (i := 0) (j := 10) (by norm_num)
    simp at this
    omega
  have hHL := aux_sym_4060 a hN shape K.k s 0 ((a.mv z)⁻¹ • C.aux_sym_347 0) h_step_17142 hwk
    (aux_sym_4806.mono _ _ _ _ _ _ _ _ h_step_14939 h_step_35738 (by norm_num) h_step_33051)
  rw [(mk.mv (a.mv z)⁻¹ (C.aux_sym_347 0) h_step_14179.1.1).1] at hHL
  have hce := hN.aux_le_lem_3465
  obtain ⟨c, hc₁, hc₂, aux_sym_10160⟩ := aux_sym_8186.aux_sym_5632.level C a.q (-K.val (z l)) u G₀ (K.k * ⌈K.aux_sym_5656 4⌉₊)
    ((K.k : ℤ) * V.aux_sym_5807 s 0 b - ((K.k * ⌈K.aux_sym_5656 4⌉₊ : ℕ) : ℤ)) aux_sym_969 (neg_ne_zero.2 aux_sym_6589)
    (dvd_neg.2 hu) aux_sym_6804 aux_sym_10268 (Nat.mul_pos h_step_17142 hce.2.2.1)
  have h_step_49687 : ∑ v, A.D (a.mv (aux_sym_529 v) • V.x s 0) = K.k * A.D (V.x s 0) := hCD
  simp only [h_step_49687] at aux_sym_10160
  have h_step_24320 : (K.k : ℤ) * V.aux_sym_5807 s 0 b - (K.k : ℤ) * (⌈K.aux_sym_5656 4⌉₊ : ℤ) < c := by
    push_cast at hc₁
    linarith
  have h_step_22416 : c ≤ (K.k : ℤ) * V.aux_sym_5807 s 0 b := by
    push_cast at hc₂
    linarith
  have h_step_48793 : (K.k : ℝ) * (V.aux_sym_5807 s 0 b : ℝ) - (K.k : ℝ) * (⌈K.aux_sym_5656 4⌉₊ : ℝ) < c := by
    exact_mod_cast h_step_24320
  have h_step_44181 : (c : ℝ) ≤ (K.k : ℝ) * (V.aux_sym_5807 s 0 b : ℝ) := by exact_mod_cast h_step_22416
  have h_step_39178 : -(⌈K.aux_sym_5656 4⌉₊ : ℝ) ≤ (c : ℝ) / K.k - V.aux_sym_5807 s 0 b ∧
      (c : ℝ) / K.k - V.aux_sym_5807 s 0 b ≤ 0 := by
    have e : (c : ℝ) / K.k - V.aux_sym_5807 s 0 b = ((c : ℝ) - K.k * V.aux_sym_5807 s 0 b) / K.k := by
      field_simp
    rw [e]
    constructor
    · rw [le_div_iff₀ h_step_53081]
      linarith
    · rw [div_le_iff₀ h_step_53081]
      linarith
  have h_step_10702 : |(c : ℝ) / K.k - V.aux_sym_5807 s 0 b| ≤ 2 * K.aux_sym_5656 4 := by
    rw [abs_le]
    constructor <;> linarith [h_step_39178.1, h_step_39178.2, hce.2.1]
  have hw₁ := V.aux_sym_3054 s 0 b
  have hw₂ := V.aux_sym_3054 s 0 (b - g)
  have h_step_16943 : (((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) = (c : ℝ) - G₀ * K.k := by
    push_cast
    ring
  have h_step_54446 : |(((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k - V.aux_sym_5807 s 0 (b - g)| ≤
      5 * K.aux_sym_5656 4 := by
    have e : (((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k = (c : ℝ) / K.k - G₀ := by
      rw [h_step_16943]
      field_simp
    rw [e, abs_le]
    have hb : (b - g) * K.sig = b * K.sig - g * K.sig := by ring
    have h4 := hN.aux_le_lem_8983 (i := 4) (by norm_num)
    constructor <;> linarith [h_step_39178.1, h_step_39178.2, hw₁.1, hw₁.2, hw₂.1, hw₂.2, hce.2.1]
  have ts₁ := aux_sym_7680 a hN shape K.k 2 z s 0 (C.aux_sym_347 0) c (V.aux_sym_5807 s 0 b) (2 * K.aux_sym_5656 4) h_step_17142 h_step_33818
    (rk.mono _ _ _ _ _ _ _ _ h_step_14179 h_step_14054 (by norm_num) le_rfl) h_step_10702
  have ts₂ := aux_sym_7680 a hN shape K.k 2 0 s 0 (C.aux_sym_347 (-K.val (z l))) (c - (G₀ : ℤ) * (K.k : ℤ))
    (V.aux_sym_5807 s 0 (b - g)) (5 * K.aux_sym_5656 4) h_step_17142 h_step_33818
    (aux_sym_5170.mono _ _ _ _ _ _ _ _ h_step_12926 h_step_14054 (by norm_num) le_rfl) h_step_54446
  rw [h_step_16943] at ts₂
  have h_step_46447 : a.aux_sym_7570 0 := fun l' I => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have h_step_37957 := ((aux_sym_8871 a hN shape V).2 ⟨z, s, 0, b⟩ ⟨hz, h_step_33818⟩).1
  have h_step_21962 := ((aux_sym_8871 a hN shape V).2 ⟨0, s, 0, b - g⟩ ⟨h_step_46447, h_step_33818⟩).1
  have h_step_55544 : 3 + (2 + 2) ≤ K.Q ^ 9 ∧ (2 + 2) + 3 ≤ K.Q ^ 9 := by
    have := hN.aux_le_lem_7539 (i := 0) (j := 9) (by norm_num)
    simp at this
    omega
  have dA := (aux_sym_9546 a hN shape).2 _ _ _ _ _ _ _ h_step_37957 ts₁ h_step_55544.1
  have h_step_10505 := (aux_sym_9546 a hN shape).2 _ _ _ _ _ _ _ ts₂ h_step_21962 h_step_55544.2
  have hmid := AuxNs248.aux_le_lem_10451 hN (by exact_mod_cast h_step_17142) (h_step_30686 _ _ huG).1
    (by push_cast; exact mul_le_mul_of_nonneg_left hce.1 h_step_53081.le) aux_sym_10160 hHL h_step_14152
    hN.nodes.2.2.2.2.2.1
  have h_step_32299 : (G₀ : ℝ) * aux_sym_4393 u ≤ K.Q * K.lam * (3 * K.J) :=
    mul_le_mul h_step_11323 h_step_12595 h_step_16254 (mul_nonneg h_step_18664.le hN.aux_sym_9855.le)
  have hd₁ := AuxStruct315.aux_le_lem_4192 (V.val ⟨z, s, 0, b⟩) ((C.aux_sym_347 0).step c)
  have hd₂ := AuxStruct315.aux_le_lem_4192 ((C.aux_sym_347 (-K.val (z l))).step ((c : ℝ) - G₀ * K.k))
    (V.val ⟨0, s, 0, b - g⟩)
  exact AuxNs248.aux_le_lem_7119 hN (aux_sym_8186.len.aux_sym_9805 _ _ _ _ _ huG) (aux_sym_8186.len.aux_sym_9805 _ _ _ _ _ huG)
    (h_step_1845 _ _) (h_step_1845 _ _) hmid h_step_32299 (AuxStruct315.aux_le_lem_9282 _ _) (AuxStruct315.aux_le_lem_9282 _ _) hd₁ hd₂
    dA h_step_10505

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
