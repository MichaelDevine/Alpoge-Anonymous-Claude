import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6
import Proofs.Measure.MeasureTendstoEventuallyLe10
import Proofs.Finset.SubgroupFinsetIff

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

namespace ExpLogNs31

theorem aux_eq_lem_9186 {σ : Type} [DecidableEq σ] (Z : σ → auxDef_263) (α γ : σ) : aux_sym_6009 Z α γ 1 0 = Z := by
  funext x ω
  by_cases hx : x = α
  · subst hx
    simp [aux_sym_6009]
  · simp [aux_sym_6009, Function.update_of_ne hx]

theorem aux_eq_lem_13904 {σ : Type} [DecidableEq σ] (Z : σ → auxDef_263) (α γ : σ) (β χ : ℤ) :
    aux_sym_6009 Z α γ β χ = fun x ω =>
      (fun (x : σ) (v : σ → ℤ) => if x = α then β * v α + χ * v γ else v x) x fun y => Z y ω := by
  funext x ω
  by_cases hx : x = α
  · subst hx
    simp [aux_sym_6009]
  · simp [aux_sym_6009, hx, Function.update_of_ne hx]

theorem aux_eq_lem_12999 {σ : Type} (g : aux_sym_4202) (Z : σ → auxDef_263) : auxDef_1178 g⁻¹ (auxDef_1178 g Z) = Z := by
  funext α
  exact aux_sym_4249.aux_sym_1256.AuxNs811.aux_eq_lem_7773 g (Z α)

theorem aux_eq_zero_lem_1817 {ι : Type} {dep : ι → ℕ} {l : ι} (hl : dep l = 1) :
    ∃ b₀ : aux_sym_788 dep, G.aux_sym_788.aux_sym_73 b₀ = l ∧ G.aux_sym_788.aux_decl_404 b₀ = 0 ∧ ∀ β : aux_sym_788 dep, G.aux_sym_788.aux_sym_73 β = l → β = b₀ := by
  refine ⟨⟨(l, 0), by show 0 < dep l; omega⟩, rfl, rfl, ?_⟩
  rintro ⟨⟨l', j⟩, hj⟩ hβ
  have hl' : l' = l := hβ
  subst hl'
  have hj' : j < dep l' := hj
  have hj0 : j = 0 := by omega
  subst hj0
  rfl

theorem aux_lem_26461 {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (F : AuxStruct196 dep → auxDef_263) (z : ι → ℤ) (l : ι)
    (b₀ : aux_sym_788 dep) (hb₀ : G.aux_sym_788.aux_sym_73 b₀ = l) (huniq : ∀ β : aux_sym_788 dep, G.aux_sym_788.aux_sym_73 β = l → β = b₀) :
    aux_sym_6009 (G.aux_sym_53 dep z F) (b₀, false) (b₀, true) 1 (-z l) = G.aux_sym_53 dep (Function.update z l 0) F := by
  funext x ω
  obtain ⟨β, e⟩ := x
  cases e with
  | true => simp [aux_sym_6009, G.aux_sym_53]
  | false =>
    by_cases hβ : β = b₀
    · subst hβ
      simp [aux_sym_6009, G.aux_sym_53, hb₀]
    · have hl : G.aux_sym_788.aux_sym_73 β ≠ l := fun h => hβ (huniq β h)
      simp [aux_sym_6009, G.aux_sym_53, hβ, hl]

end ExpLogNs31

theorem aux_lem_15271 : auxDef_11770 := by
  intro aux_sym_8572 aux_sym_9492 aux_sym_5956 aux_sym_2777 aux_sym_9045 aux_sym_3173 aux_sym_4060 aux_sym_7680 aux_sym_9546 aux_sym_8871
  intro A d n ι _ _ K dep τ a aux_sym_8325 shape V z l u g b s hz h_step_32633 h_step_8231 hu hg0 h_step_16691 hs
  have hN : K.AuxNs2514 := aux_sym_8325.num
  obtain ⟨b₀, h_step_26172, h_step_42055, h_step_44284⟩ := ExpLogNs31.aux_eq_zero_lem_1817 h_step_32633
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
  have h_step_33818 : nnrealDef_157 s (0 : aux_sym_788 dep → ℝ≥0) := ⟨hwk, b₀, Or.inl (by rw [aux_sym_8090 b₀, if_pos rfl]; norm_num)⟩
  have mk := aux_sym_2777 K hN
  have rk := aux_sym_9045 K hN (AuxStruct196 dep)
  have aux_sym_1168 := aux_sym_9492 K dep τ hN shape
  have aux_sym_8265 := aux_sym_5956 K dep τ hN shape
  obtain ⟨-, -, aux_sym_4245, -, aux_sym_8997, -⟩ := aux_sym_8572.var
  obtain ⟨e1, e2, -⟩ := aux_sym_8572.steps
  have aux_sym_7625 := aux_sym_8572.exact.aux_sym_7625
  obtain ⟨h_step_10209, hrp, hD, -, -⟩ := V.rep s 0 hwk
  have aux_sym_5033 : aux_sym_437 (fun j : Fin n => G.wt dep s 0 ((b₀, false), j))
      (fun j : Fin n => G.wt dep s 0 ((b₀, true), j)) := by
    have e₁ : (fun j : Fin n => G.wt dep s 0 ((b₀, false), j)) = aux_sym_6278 (G.aux_sym_788.aux_decl_404 b₀) (0 + 1) := by
      funext j
      simp [G.wt, aux_sym_6278, h_step_42055, aux_sym_8090]
    have e₀ : (fun j : Fin n => G.wt dep s 0 ((b₀, true), j)) = aux_sym_6278 (G.aux_sym_788.aux_decl_404 b₀) 0 := by
      funext j
      simp [G.wt, aux_sym_6278, h_step_42055]
    rw [e₁, e₀]
    exact aux_sym_1168.aux_sym_10025 b₀ 0
  have hsum : ∑ x, (G.wt (n := n) dep s 0 x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
    have h₁ := (aux_sym_8265.nnreal_fld_5 1 s 0 hwk).2
    have h₂ := hN.aux_le_lem_2126 (i := 1) (j := 28) (by norm_num)
    have h₃ := hN.aux_lt_lem_1298
    rw [pow_one] at h₂
    linarith
  have h_step_25907 : K.NnrealCardSumStruct2 (auxDef_1178 (a.mv z) a.F) a.aux_sym_10777 (b₀, false) (b₀, true) (G.wt dep s 0) (a.mv z • V.x s 0) :=
    { aux_sym_662 := aux_sym_4245 a.F a.aux_sym_10777 0 a.aux_sym_662 (a.mv z)
      aux_sym_7269 := fun δ => (a.size δ).2
      card := aux_sym_1168.card.2.2
      ne := by simp
      aux_sym_10411 := a.aux_sym_10411 b₀
      aux_sym_5339 := (mk.mv (a.mv z) (V.x s 0) (V.fin s 0)).2.2.2.1 h_step_10209
      aux_sym_5381 := rk.mv a.F _ _ _ _ _ (a.mv z) a.aux_sym_662.1 hrp
      aux_sym_3428 := aux_sym_5033
      sum := hsum }
  obtain ⟨h, hrep, hcon⟩ := aux_sym_8325.con _ _ _ _ _ _ h_step_25907
  have hq : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have h_step_24589 : ((z l : ℤ) : ℝ) ≤ Real.exp (3 * K.J) := by
    have h₁ := hz l
    have h₂ : ((a.q : ℕ) : ℝ) ^ a.aux_sym_9930 l = Real.exp (a.aux_sym_9930 l * Real.log (a.q : ℕ)) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    have h₃ : a.aux_sym_9930 l * Real.log (a.q : ℕ) ≤ 2 * K.J := (a.aux_sym_4537 l).2
    have h₄ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J := div_le_self hN.aux_lt_lem_956.le (hN.aux_le_lem_73 12)
    calc ((z l : ℤ) : ℝ) ≤ |((z l : ℤ) : ℝ)| := le_abs_self _
      _ ≤ ((a.q : ℕ) : ℝ) ^ a.aux_sym_9930 l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := h₁
      _ = Real.exp (a.aux_sym_9930 l * Real.log (a.q : ℕ) + K.J / (K.Q : ℝ) ^ 12) := by rw [h₂, Real.exp_add]
      _ ≤ Real.exp (3 * K.J) := Real.exp_le_exp.2 (by linarith)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = z l := ⟨(z l).toNat, Int.toNat_of_nonneg h_step_8231.le⟩
  have h_step_37036 : 0 < s₀ := by omega
  have h_step_18272 : u ∣ s₀ := by
    rw [← hs₀] at hu
    exact Int.natCast_dvd_natCast.mp hu
  have h_step_13576 : (s₀ : ℝ) = ((z l : ℤ) : ℝ) := by
    rw [← hs₀]
    simp
  have h_step_1361 : (s₀ : ℝ) ≤ Real.exp (3 * K.J) := h_step_13576 ▸ h_step_24589
  have h_step_42242 : 0 ≤ Real.log u := Real.log_natCast_nonneg u
  have h_step_12595 : Real.log u ≤ 3 * K.J := by
    rcases Nat.eq_zero_or_pos u with hu0 | hu0
    · rw [hu0, Nat.cast_zero, Real.log_zero]
      linarith [hN.aux_lt_lem_956]
    · have hle : (u : ℝ) ≤ s₀ := by exact_mod_cast Nat.le_of_dvd h_step_37036 h_step_18272
      rw [Real.log_le_iff_le_exp (by exact_mod_cast hu0)]
      linarith
  have aux_sym_969 : 2 ≤ K.k := hN.nodes.1
  have h_step_17142 : 0 < K.k := by omega
  have h_step_53081 : (0 : ℝ) < K.k := by exact_mod_cast h_step_17142
  obtain ⟨hC₁, hC₂, h_step_9145, -⟩ := hN.aux_le_lem_3465
  have h_step_1004 : 0 ≤ g * K.sig := mul_nonneg hg0 hN.aux_lem_27493.le
  have h_step_48359 : 1 ≤ K.aux_sym_5656 4 := hN.aux_le_lem_8983 (by norm_num)
  have h_step_14054 : (K.k : ℝ) * (2 * K.aux_sym_5656 60) ≤ K.k * K.aux_sym_5656 52 := by
    have h₁ := hN.aux_le_lem_760 (i := 59) (j := 60) (by norm_num)
    have h₂ := hN.aux_le_lem_9100 (i := 52) (j := 59) (by norm_num)
    have h₃ := hN.aux_lt_lem_457 60
    exact mul_le_mul_of_nonneg_left (by linarith) h_step_53081.le
  have h_step_35738 : (K.k : ℝ) * (2 * K.aux_sym_5656 60) ≤ K.k * K.aux_sym_5656 50 := by
    have h₁ := hN.aux_le_lem_9100 (i := 50) (j := 52) (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_left h₁ h_step_53081.le
    linarith
  have h_step_33051 : 2 ≤ K.Q ^ 10 := by
    have := hN.aux_le_lem_7539 (i := 0) (j := 10) (by norm_num)
    simp at this
    omega
  have h_step_55544 : 3 + (2 + 2) ≤ K.Q ^ 9 ∧ (2 + 2) + 3 ≤ K.Q ^ 9 := by
    have := hN.aux_le_lem_7539 (i := 0) (j := 9) (by norm_num)
    simp at this
    omega
  obtain ⟨c, hc₁, hc₂, aux_sym_10160⟩ := hcon s₀ u ⌈g * K.sig⌉₊ (K.k * ⌈K.aux_sym_5656 4⌉₊)
    ((K.k : ℤ) * V.aux_sym_5807 s 0 b - ((K.k * ⌈K.aux_sym_5656 4⌉₊ : ℕ) : ℤ)) h_step_37036 h_step_18272 (Nat.mul_pos h_step_17142 h_step_9145)
  have h_step_24320 : (K.k : ℤ) * V.aux_sym_5807 s 0 b - (K.k : ℤ) * (⌈K.aux_sym_5656 4⌉₊ : ℤ) < c := by
    push_cast at hc₁
    linarith
  have h_step_22416 : c ≤ (K.k : ℤ) * V.aux_sym_5807 s 0 b := by
    push_cast at hc₂
    linarith
  have h_step_48793 : (K.k : ℝ) * (V.aux_sym_5807 s 0 b : ℝ) - (K.k : ℝ) * (⌈K.aux_sym_5656 4⌉₊ : ℝ) < c := by exact_mod_cast h_step_24320
  have h_step_44181 : (c : ℝ) ≤ (K.k : ℝ) * (V.aux_sym_5807 s 0 b : ℝ) := by exact_mod_cast h_step_22416
  have h_step_39178 : -(⌈K.aux_sym_5656 4⌉₊ : ℝ) ≤ (c : ℝ) / K.k - V.aux_sym_5807 s 0 b ∧ (c : ℝ) / K.k - V.aux_sym_5807 s 0 b ≤ 0 := by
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
    constructor <;> linarith [h_step_39178.1, h_step_39178.2]
  have hw₁ := V.aux_sym_3054 s 0 b
  have hw₂ := V.aux_sym_3054 s 0 (b - g)
  have hG₁ : g * K.sig ≤ (⌈g * K.sig⌉₊ : ℝ) := Nat.le_ceil _
  have hG₂ : (⌈g * K.sig⌉₊ : ℝ) < g * K.sig + 1 := Nat.ceil_lt_add_one h_step_1004
  have h_step_16943 : (((c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) = (c : ℝ) - (⌈g * K.sig⌉₊ : ℝ) * (K.k : ℝ) := by
    push_cast
    ring
  have h_step_54446 : |(((c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k - V.aux_sym_5807 s 0 (b - g)| ≤ 5 * K.aux_sym_5656 4 := by
    have e : (((c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k = (c : ℝ) / K.k - ⌈g * K.sig⌉₊ := by
      rw [h_step_16943]
      field_simp
    rw [e, abs_le]
    have hb : (b - g) * K.sig = b * K.sig - g * K.sig := by ring
    constructor <;> linarith [h_step_39178.1, h_step_39178.2, hw₁.1, hw₁.2, hw₂.1, hw₂.2]
  have h_step_2294 := hrep 0 (by rw [Nat.cast_zero]; exact (Real.exp_pos _).le)
  rw [Nat.cast_zero, neg_zero, ExpLogNs31.aux_eq_lem_9186] at h_step_2294
  have h_step_14179 : K.aux_sym_8586 (G.aux_sym_53 dep z a.F) ((K.k : ℝ≥0) • G.wt dep s 0) (h 0) (K.k * K.aux_sym_5656 52) 90 2 :=
    rk.mono _ _ _ _ _ _ _ _ _ (rk.off _ _ _ _ _ 97 _ (a.fld_1858 z hz) h_step_2294) h_step_14054 (by norm_num) le_rfl
  have h_step_14939 := rk.mv _ _ _ _ _ _ (a.mv z)⁻¹ h_step_25907.aux_sym_662.1 h_step_2294
  rw [ExpLogNs31.aux_eq_lem_12999] at h_step_14939
  have hHL := aux_sym_4060 a hN shape K.k s 0 ((a.mv z)⁻¹ • h 0) h_step_17142 hwk
    (rk.mono _ _ _ _ _ _ _ _ _ h_step_14939 h_step_35738 (by norm_num) h_step_33051)
  rw [(mk.mv (a.mv z)⁻¹ (h 0) h_step_2294.1.1).1] at hHL
  rw [(mk.mv (a.mv z) (V.x s 0) (V.fin s 0)).1] at aux_sym_10160
  have h_step_28845 : aux_sym_10349 (aux_sym_6009 (auxDef_1178 (a.mv z) a.F) (b₀, false) (b₀, true) 1 (-(s₀ : ℤ)))
      (aux_sym_6009 (G.aux_sym_53 dep z a.F) (b₀, false) (b₀, true) 1 (-(s₀ : ℤ))) K.π := by
    rw [ExpLogNs31.aux_eq_lem_13904, ExpLogNs31.aux_eq_lem_13904]
    exact aux_sym_8997 _ _ _ (a.fld_1858 z hz)
      (fun x v => if x = (b₀, false) then 1 * v (b₀, false) + -(s₀ : ℤ) * v (b₀, true) else v x)
  have h_step_14992 := rk.off _ _ _ _ _ 97 _ h_step_28845 (hrep s₀ h_step_1361)
  rw [hs₀, ExpLogNs31.aux_lem_26461 a.F z l b₀ h_step_26172 h_step_44284] at h_step_14992
  have h_step_28198 : ∀ β, s β ≤ (0 : aux_sym_788 dep → ℝ≥0) β ∨ Function.update z l 0 (G.aux_sym_788.aux_sym_73 β) = 0 := by
    intro β
    by_cases hβ : G.aux_sym_788.aux_sym_73 β = l
    · right
      rw [hβ]
      simp
    · left
      rw [hs β, if_neg hβ]
      simp
  have h_step_12926 : K.aux_sym_8586 (G.aux_sym_53 dep (0 : ι → ℤ) a.F) ((K.k : ℝ≥0) • G.wt dep s 0) (h s₀) (K.k * (2 * K.aux_sym_5656 60)) 97 2 := by
    rw [aux_sym_3173 K a.F (0 : ι → ℤ) s 0 _ _ _ _ _ (fun _ => Or.inr rfl)]
    rwa [aux_sym_3173 K a.F (Function.update z l 0) s 0 _ _ _ _ _ h_step_28198] at h_step_14992
  have ts₁ := aux_sym_7680 a hN shape K.k 2 z s 0 (h 0) c (V.aux_sym_5807 s 0 b) (2 * K.aux_sym_5656 4) h_step_17142 h_step_33818 h_step_14179 h_step_10702
  have ts₂ := aux_sym_7680 a hN shape K.k 2 0 s 0 (h s₀) (c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ)) (V.aux_sym_5807 s 0 (b - g))
    (5 * K.aux_sym_5656 4) h_step_17142 h_step_33818 (rk.mono _ _ _ _ _ _ _ _ _ h_step_12926 h_step_14054 (by norm_num) le_rfl) h_step_54446
  rw [h_step_16943] at ts₂
  have h_step_46447 : a.aux_sym_7570 0 := fun l' => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have h_step_37957 := ((aux_sym_8871 a hN shape V).2 ⟨z, s, 0, b⟩ ⟨hz, h_step_33818⟩).1
  have h_step_21962 := ((aux_sym_8871 a hN shape V).2 ⟨0, s, 0, b - g⟩ ⟨h_step_46447, h_step_33818⟩).1
  have dA := (aux_sym_9546 a hN shape).2 _ _ (a.aux_sym_4865 z s 0 (V.aux_sym_5807 s 0 b)) _ _ _ _ h_step_37957 ts₁ h_step_55544.1
  have h_step_10505 := (aux_sym_9546 a hN shape).2 _ _ (a.aux_sym_4865 0 s 0 (V.aux_sym_5807 s 0 (b - g))) _ _ _ _ ts₂ h_step_21962 h_step_55544.2
  have aux_sym_7333 := (e1 A u (⌈g * K.sig⌉₊ : ℝ) ((h 0).step c)
    ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (Nat.cast_nonneg _)).1
  have hmid : AuxNs1675.logSumDef_29 A u (⌈g * K.sig⌉₊ : ℝ) ((h 0).step c)
      ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) ≤ 5 * K.aux_sym_5656 5 * K.J := by
    have aux_sym_8200 : K.aux_sym_5656 4 * K.aux_sym_5656 5 = K.aux_sym_5656 9 * K.lam := by
      rw [aux_sym_190.AuxNs2514.aux_eq_lem_7133]
    have h_step_4333 : K.J ≤ K.k * K.aux_sym_5656 9 * K.lam * K.J := by
      have h₁ : (1 : ℝ) ≤ K.k := by exact_mod_cast h_step_17142
      have h₂ : (1 : ℝ) ≤ K.k * K.aux_sym_5656 9 * K.lam :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁ (hN.aux_le_lem_8983 (by norm_num)))
          hN.aux_le_lem_6335
      exact le_mul_of_one_le_left hN.aux_lt_lem_956.le h₂
    have h_step_14821 : (K.k : ℝ) * (K.aux_sym_5656 60 * K.lam * K.J) ≤ K.k * (K.aux_sym_5656 9 * K.lam * K.J) := by
      have h₁ := hN.aux_le_lem_9100 (i := 9) (j := 60) (by norm_num)
      have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hN.aux_sym_9855.le) hN.aux_lt_lem_956.le
      exact mul_le_mul_of_nonneg_left h₂ h_step_53081.le
    have h_step_41247 := mul_le_mul_of_nonneg_left hD h_step_53081.le
    have hL := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₁ h_step_53081.le) aux_sym_7333
    push_cast at aux_sym_10160
    have key : (K.k : ℝ) * K.aux_sym_5656 4 * AuxNs1675.logSumDef_29 A u (⌈g * K.sig⌉₊ : ℝ) ((h 0).step c)
        ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) ≤ (K.k : ℝ) * K.aux_sym_5656 4 * (5 * K.aux_sym_5656 5 * K.J) := by
      have e : (K.k : ℝ) * K.aux_sym_5656 4 * (5 * K.aux_sym_5656 5 * K.J) = 5 * (K.k * K.aux_sym_5656 9 * K.lam * K.J) := by
        rw [show (K.k : ℝ) * K.aux_sym_5656 4 * (5 * K.aux_sym_5656 5 * K.J) = 5 * (K.k * (K.aux_sym_5656 4 * K.aux_sym_5656 5) * K.J) by ring, aux_sym_8200]
        ring
      rw [e]
      linarith
    exact le_of_mul_le_mul_left key (mul_pos h_step_53081 (hN.aux_lt_lem_457 4))
  have hmono := (aux_sym_7625 A d a.q _ _ ts₁.1 ts₂.1).1 u (g * K.sig) _ h_step_1004 hG₁
  have h_step_7331 : K.sig ≤ K.lam := by linarith [hN.aux_le_lem_9301.2, hN.aux_sym_9855]
  have h_step_55423 : g * K.sig ≤ K.Q * K.lam := mul_le_mul h_step_16691 h_step_7331 hN.aux_lem_27493.le hN.aux_lt_lem_1298.le
  have hw : (1 : ℝ) / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.aux_le_lem_17 (x := 1) zero_le_one (i := 4) (j := 32) (by norm_num)
    linarith
  have hw' : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.aux_le_lem_17 (x := 1) zero_le_one (i := 4) (j := 60) (by norm_num)
    linarith
  have h_step_17229 := hN.aux_sym_9855.ne'
  have hq4 := (hN.aux_lt_lem_883 4).ne'
  have hq3 := (hN.aux_lt_lem_883 3).ne'
  have hr₁ : 2 * (2 * K.aux_sym_5656 4) / K.lam = 4 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [aux_sym_190.AuxNs2514.aux_eq_lem_12762]
    field_simp
    ring
  have hr₂ : 2 * (5 * K.aux_sym_5656 4) / K.lam = 10 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [aux_sym_190.AuxNs2514.aux_eq_lem_12762]
    field_simp
    ring
  have hd : AuxStruct315.aux_decl_247 (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + AuxStruct315.aux_decl_247 ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [hr₁] at dA
    rw [hr₂] at h_step_10505
    refine (add_le_add dA h_step_10505).trans ?_
    have hw0 : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 4 := by positivity
    linarith
  have hd₁ : AuxStruct315.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) ≤ AuxStruct315.aux_decl_247 (V.val ⟨z, s, 0, b⟩) ((h 0).step c) := by
    rw [AuxStruct315.aux_eq_lem_3486]
    linarith [AuxStruct315.aux_le_lem_9282 ((h 0).step c) (V.val ⟨z, s, 0, b⟩)]
  have hd₂ : AuxStruct315.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) ≤ AuxStruct315.aux_decl_247 ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) := by
    rw [AuxStruct315.aux_eq_lem_3486]
    linarith [AuxStruct315.aux_le_lem_9282 (V.val ⟨0, s, 0, b - g⟩) ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k))]
  have hrel : AuxStruct315.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + AuxStruct315.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by
    linarith
  have h_step_28110 : 0 ≤ AuxStruct315.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + AuxStruct315.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) :=
    add_nonneg (AuxStruct315.aux_le_lem_9282 _ _) (AuxStruct315.aux_le_lem_9282 _ _)
  have h_step_13132 : Real.log u * (g * K.sig) * (AuxStruct315.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + AuxStruct315.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) ≤
      90 * K.aux_sym_5656 3 * K.J := by
    have h₁ : Real.log u * (g * K.sig) ≤ 3 * K.J * (K.Q * K.lam) :=
      mul_le_mul h_step_12595 h_step_55423 h_step_1004 (by linarith [hN.aux_lt_lem_956])
    have h₂ := mul_le_mul h₁ hrel h_step_28110
      (by have := hN.aux_lt_lem_956; have := hN.aux_lt_lem_1298; have := hN.aux_sym_9855; positivity)
    have e : 3 * K.J * (K.Q * K.lam) * (30 * (1 / (K.Q : ℝ) ^ 4)) = 90 * K.aux_sym_5656 3 * K.J := by
      rw [aux_sym_190.AuxNs2514.aux_eq_lem_12762]
      field_simp
      ring
    linarith
  have hfin : 90 * K.aux_sym_5656 3 * K.J + 5 * K.aux_sym_5656 5 * K.J ≤ 3 * K.aux_sym_5656 2 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (hN.aux_le_lem_760 (i := 2) (j := 3) (by norm_num)) hN.aux_lt_lem_956.le
    have h₂ := mul_le_mul_of_nonneg_right (hN.aux_le_lem_760 (i := 2) (j := 5) (by norm_num)) hN.aux_lt_lem_956.le
    have h₃ := mul_pos (hN.aux_lt_lem_457 2) hN.aux_lt_lem_956
    linarith
  calc AuxNs1675.logSumDef_29 A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩)
      ≤ AuxNs1675.logSumDef_29 A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + AuxNs1675.logSumDef_29 A u (g * K.sig) ((h 0).step c) (V.val ⟨0, s, 0, b - g⟩) :=
        e2 A u (g * K.sig) _ _ _ h_step_1004
    _ ≤ AuxNs1675.logSumDef_29 A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) ((h 0).step c) +
        (AuxNs1675.logSumDef_29 A u (g * K.sig) ((h 0).step c) ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) + AuxNs1675.logSumDef_29 A u (g * K.sig) ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) :=
        add_le_add le_rfl (e2 A u (g * K.sig) _ _ _ h_step_1004)
    _ ≤ Real.log u * (g * K.sig) * AuxStruct315.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) +
        (5 * K.aux_sym_5656 5 * K.J + Real.log u * (g * K.sig) * AuxStruct315.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) :=
        add_le_add (e1 A u (g * K.sig) _ _ h_step_1004).2
          (add_le_add (hmono.trans hmid) (e1 A u (g * K.sig) _ _ h_step_1004).2)
    _ = Real.log u * (g * K.sig) * (AuxStruct315.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + AuxStruct315.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) +
        5 * K.aux_sym_5656 5 * K.J := by ring
    _ ≤ 90 * K.aux_sym_5656 3 * K.J + 5 * K.aux_sym_5656 5 * K.J := by linarith
    _ ≤ 3 * K.aux_sym_5656 2 * K.J := hfin

end aux_sym_5167.E.AuxStruct286
