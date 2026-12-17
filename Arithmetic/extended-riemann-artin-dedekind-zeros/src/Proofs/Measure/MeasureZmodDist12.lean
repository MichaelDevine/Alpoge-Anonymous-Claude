module
public import Proofs.Measure.MeasurePrimeExpDefs
public import Proofs.Measure.MeasureZmodDistLe27
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Metric.DistNnrealFinset19
public import Proofs.Metric.DistNnrealFinset16
public import Proofs.ZMod.ZmodPrimeNnreal30
public import Proofs.Measure.MeasurePrimeFilterLe12
public import Proofs.Measure.MeasureZmodNnrealLe7

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs6707

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

private theorem aux_lem_26801 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {A : aux_sym_1797 → ∀ α, Γ α} {X : aux_sym_1797 → ∀ α, Δ α} (h : AuxNs2909 (aux_sym_352 A X)) :
    (∀ α, AuxNs2909 fun o => (A o α, X o α)) ∧ AuxNs2970 fun α o => (A o α, X o α) := by
  have hu : AuxNs2909 (fun o (α : σ) => (A o α, X o α)) :=
    AuxNs2909.comp h (f := fun p α => (p.1 α, p.2 α))
      (aux_lem_18682
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
  exact aux_iff_lem_1763.1 hu

theorem zmod_dist_le_lem_10 (hS : expNnrealDef_4) (c₂ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (sc₂ : AuxStruct286) (Q₂ : σ → ℕ) [∀ α, NeZero (Q₂ α)] (J₂ : ∀ α, w.AuxNs3805 sc₂ (Q₂ α) (st α)),
      sc₂.ω = sc.ω → sc₂.n = sc.n → sc₂.lo = sc.lo → sc₂.Y = sc.Y → sc.T ≤ sc₂.T → sc.e ≤ sc₂.e →
      sc₂.G = sc.G → sc₂.τ = sc.τ → ∀ c' : ℕ, c₀ ≤ c' → AuxNs1240 c' sc₂ g →
      (∀ α, (Q α : ℝ) * sc.T ^ c ≤ Q₂ α) → (∀ α, Real.log (Q₂ α) ≤ 2 * sc.T) →
      auxDef_2464 e Q₂ (H * (g.β * sc.T) ^ c) 1 →
    ∀ (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N) (D : aux_sym_1797 → Box Q₂), AuxNs2909 (fun o => (B' o, Z o, D o)) →
      dist ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y (fun o => zmodDef_292 (B' o) (Z o)) ⊞₂
          aux_sym_9505 w.A.toAuxStruct53 D)
        ((zmodDef_145 e (fun α => (J₂ α).toAuxStruct96.toAuxStruct302) u).Y
            (fun o => zmodDef_292 (D o + fun α => ((B' o α).val : ZMod (Q₂ α))) (Z o)) ⊞₂
          aux_sym_9505 w.A.toAuxStruct53 D) ≤ (sc.T ^ c₂)⁻¹ := by
  classical
  refine ⟨8 * c₂ + 40, ?_⟩
  intro c hc w sc g hR h_step_20148 Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_step_10179 J u hu sc₂ Q₂ _ J₂ hω hn hlo hY hT he
    hG₂ hτ c' hc' hR₂ hQ₂ h_step_44939 aux_sym_3898 B' Z D hU
  have h_step_49552 : 100 ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  set t : ℝ := (sc.T ^ c)⁻¹ with ht
  have aux_sym_9449 : 0 ≤ t := by positivity
  have h_step_39800 : 1 ≤ sc.T ^ c := one_le_pow₀ aux_sym_9572
  have aux_sym_799 : t ≤ 1 := inv_le_one_of_one_le₀ h_step_39800
  obtain ⟨hB', h_step_3931, h_step_54775⟩ := (aux_sym_3104 (E := B') (E' := fun o => (Z o, D o))).1 hU
  obtain ⟨aux_sym_5944, hD, h_step_12816⟩ := (aux_sym_3104 (E := Z) (E' := D)).1 h_step_3931
  have hind : Indep (aux_sym_352 B' Z) D := (Indep.aux_lem_58 h_step_54775 h_step_12816).1
  have h_step_10233 : AuxNs2909 (aux_sym_352 B' Z) := aux_sym_3104.2 ⟨hB', aux_sym_5944,
    h_step_54775.mono (fun _ _ h => h) (fun o o' h => congrArg Prod.fst h)⟩
  set X₁ : aux_sym_1797 → Box Q := fun o => e.aux_sym_4519 u (zmodDef_292 (B' o) (Z o)) with hX₁
  set D' : aux_sym_1797 → Box Q₂ := fun o => e.aux_sym_4519 u (D o) with hD'
  set X₂ : aux_sym_1797 → Box Q₂ := fun o => e.aux_sym_4519 u (zmodDef_292 (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o))
    with hX₂
  have h_step_30149 : AuxNs2909 X₁ := AuxNs2909.comp (AuxNs2909.comp h_step_10233 aux_lem_29417) (e.aux_lem_9120 u)
  have h_step_51518 : AuxNs2909 D' := AuxNs2909.comp hD (e.aux_lem_9120 u)
  have h_step_52116 : auxDef_10189 X₁ (aux_sym_352 B' Z) := fun o o' h => by
    have h1 : B' o = B' o' := congrArg Prod.fst h
    have h2 : Z o = Z o' := congrArg Prod.snd h
    show e.aux_sym_4519 u (zmodDef_292 (B' o) (Z o)) = e.aux_sym_4519 u (zmodDef_292 (B' o') (Z o'))
    rw [h1, h2]
  have h_step_47880 : auxDef_10189 D' D := fun o o' h => by
    show e.aux_sym_4519 u (D o) = e.aux_sym_4519 u (D o')
    rw [h]
  have h_step_10328 : auxDef_10189 D D' := fun o o' h => (e.aux_sym_4519 u).injective h
  have h_step_12657 : Indep X₁ D' := hind.mono h_step_52116 h_step_47880
  have hDX : AuxNs2909 (aux_sym_352 D' X₁) := aux_sym_3104.2 ⟨h_step_51518, h_step_30149, h_step_12657.symm⟩
  obtain ⟨hcu, hci⟩ := aux_lem_26801 hDX
  have h_step_55688 := (aux_iff_lem_1763 (E := fun α o => D' o α)).1 h_step_51518
  have h_step_70 := (aux_iff_lem_1763 (E := fun α o => X₁ o α)).1 h_step_30149
  have h_step_15352 : AuxNs2909 (aux_sym_352 D (aux_sym_352 B' Z)) := aux_sym_3104.2 ⟨hD, h_step_10233, hind.symm⟩
  have h_step_21804 : AuxNs2909 (aux_sym_352 (fun o => D o + fun β => ((B' o β).val : ZMod (Q₂ β))) Z) := by
    obtain ⟨h_step_54856, -, hi⟩ := aux_sym_3104.1
      (AuxNs2909.aux_lem_5600 h_step_15352 (fun p : Box Q × Box N => fun β => ((p.1 β).val : ZMod (Q₂ β))))
    exact aux_sym_3104.2 ⟨h_step_54856, aux_sym_5944, hi.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.snd h)⟩
  have h_step_48574 : AuxNs2909 X₂ := AuxNs2909.comp (AuxNs2909.comp h_step_21804 aux_lem_29417) (e.aux_lem_9120 u)
  have h_step_47639 := (aux_iff_lem_1763 (E := fun α o => X₂ o α)).1 h_step_48574
  have hT₂ : sc.T ≤ sc₂.T := hT
  have h_step_30143 : 100 ≤ min (2 * sc.T) sc₂.T := le_min (by linarith) (by linarith)
  have h_step_9529 : min (2 * sc.T) sc₂.T ≤ sc₂.T := min_le_right _ _
  let sc₃ : AuxStruct286 :=
    { ω := sc₂.ω, n := sc₂.n, T := min (2 * sc.T) sc₂.T, e := sc₂.e, τ := sc₂.τ, G := sc₂.G, lo := sc₂.lo,
      Y := sc₂.Y, aux_sym_7862 := sc₂.aux_sym_7862, aux_sym_1418 := sc₂.aux_sym_1418,
      log_fld_46 := le_min (by rw [hn, hY]; linarith [sc.log_fld_46]) sc₂.log_fld_46,
      aux_sym_5686 := h_step_30143, aux_sym_10381 := h_step_9529.trans sc₂.aux_sym_10381, aux_sym_1729 := sc₂.aux_sym_1729,
      aux_sym_2272 := sc₂.aux_sym_2272.trans (one_div_le_one_div_of_le (by linarith) h_step_9529),
      aux_sym_3445 := sc₂.aux_sym_3445,
      fld_2523 := sc₂.fld_2523.trans (pow_le_pow_left₀ (div_nonneg sc₂.aux_sym_1729.le (by linarith))
        (div_le_div_of_nonneg_left sc₂.aux_sym_1729.le (by linarith) h_step_9529) 4),
      fld_1990 := sc₂.fld_1990 }
  let h_step_46410 : ∀ α, w.AuxNs3805 sc₃ (Q₂ α) (st α) := fun α =>
    { toAuxStruct96 := (J₂ α).toAuxStruct96, aux_sym_3831 := (J₂ α).aux_sym_3831, le_one := (J₂ α).le_one, supp := (J₂ α).supp,
      hat := (J₂ α).hat, log_fld_15 := le_min (h_step_44939 α) (J₂ α).log_fld_15 }
  have h_step_20523 : sc₃.τ = sc.τ := hτ
  have h_step_13443 : sc.τ ≤ t := by
    have h1 : sc.e ≤ t := hR.1.1
    have he1 : sc.e ≤ 1 := sc.aux_sym_2272.trans (by rw [div_le_one aux_sym_4786]; linarith)
    have h2 : sc.e / sc.T ≤ sc.e := div_le_self sc.aux_sym_1729.le aux_sym_9572
    have h3 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (div_nonneg sc.aux_sym_1729.le aux_sym_4786.le) (h2.trans he1) (by norm_num)
    linarith [sc.fld_2523]
  have hres : ∀ α, ∃ J' : w.AuxNs3805 sc₃ (Q α) (st α), J'.Y = (J α).Y := fun α =>
    aux_sym_9833.AuxNs1686.AuxNs3805.aux_decl_337 w (J α) hω hn hlo hY (le_min (by linarith) hT₂) he (le_of_eq hG₂.symm) (le_of_eq hτ)
      (by show 10 * sc₂.Y ^ sc₂.n ≤ sc₂.τ * Q α; rw [hY, hn, hτ]; exact (J α).hat)
  choose aux_sym_1169 h_step_3441 using hres
  set W : ∀ α, aux_sym_1797 → ZMod (Q₂ α) := fun α => aux_sym_76 (fun o => D' o α) (aux_sym_1850 fun o => X₁ o α) with hW
  have h_step_29740 : ∀ α, AuxNs2909 (W α) := fun α => by
    have hi : Indep (fun o => D' o α) (aux_sym_1850 fun o => X₁ o α) :=
      ((aux_sym_3104 (E := fun o => D' o α) (E' := fun o => X₁ o α)).1 (hcu α)).2.2.mono
        (fun o o' h => h) (fun o o' h => by simp only [aux_sym_1850, h])
    exact aux_sym_4249.aux_sym_1256.AuxNs423.of_zmod_lem_130 (h_step_55688.1 α) hi
  have hA : ∀ α, dist ((h_step_46410 α).Y (W α) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (fun o => D' o α))
      ((aux_sym_1169 α).Y (fun o => X₁ o α) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (fun o => D' o α)) ≤
      50 * sc₃.e + 4 * aux_sym_2300 (t + sc₃.τ) sc₃.T := fun α => by
    have hXD : Indep (fun o => X₁ o α) (fun o => D' o α) :=
      ((aux_sym_3104 (E := fun o => D' o α) (E' := fun o => X₁ o α)).1 (hcu α)).2.2.symm
    have hDiv : Indep (fun o => D' o α) (aux_sym_1850 fun o => X₁ o α) :=
      hXD.symm.mono (fun o o' h => h) (fun o o' h => by simp only [aux_sym_1850, h])
    have h_step_17208 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have h_step_11263 : (0 : ℝ) < Q₂ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₂ α))
    have hcard : (Fintype.card (ZMod (Q₂ α)) : ℝ) ≤ Real.exp sc₃.T := by
      rw [ZMod.card]
      calc (Q₂ α : ℝ) = Real.exp (Real.log (Q₂ α)) := (Real.exp_log h_step_11263).symm
        _ ≤ Real.exp sc₃.T := Real.exp_le_exp.2 ((h_step_46410 α).log_fld_15)
    have h_step_13602 : t + sc₃.τ ≤ 1 / 2 := by
      have : t ≤ 1 / 100 := by
        rw [ht]; exact (inv_anti₀ (by norm_num) (le_trans h_step_49552 (le_self_pow₀ aux_sym_9572 (by omega)))).trans
          (by norm_num)
      rw [h_step_20523]; linarith
    refine aux_sym_10207.aux_sym_7357.MeasureZmodNs52.dist_le_of_zmod_exp_lem w (h_step_46410 α) (aux_sym_1169 α) (c := fun o => D' o α)
      (h_step_55688.1 α).1 hcard (h_step_70.1 α) hXD (fun d => ((d.val : ℕ) : ℤ)) (h_step_29740 α) h_step_13602 ?_
    have h_step_3873 := aux_le_lem_4354 (X := fun o => D' o α) (V := aux_sym_1850 fun o => X₁ o α) (h_step_55688.1 α) hDiv (m := Q α)
      (fun o => by
        have h1 : ((X₁ o α).val : ℝ) < Q α := by exact_mod_cast ZMod.val_lt (X₁ o α)
        simp only [aux_sym_1850]
        rw [abs_of_nonneg (by positivity)]
        push_cast
        exact h1.le)
    have hle : (Q α : ℝ) / Q₂ α ≤ t := by
      rw [div_le_iff₀ h_step_11263, ht, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact hQ₂ α
    exact h_step_3873.trans hle
  have h_step_10953 : 1 ≤ g.β := h_step_39800.trans hR.2.2.2.1
  have hN' : ∀ α, (N α : ℝ) ≤ t * Q α := fun α => by
    rw [ht, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact h_step_10179.fld_374 α
  have hQ' : ∀ α, (Q α : ℝ) ≤ t * Q₂ α := fun α => by
    rw [ht, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact hQ₂ α
  have h_step_24109 : ∀ π, |(u : ℝ)| * Q (e.lo π) ≤ t * Q (e.up π) := fun π => by
    have h1 := h_step_10179.fld_2502 π
    have h_step_45884 : sc.T ^ c ≤ (g.β * sc.T) ^ c :=
      pow_le_pow_left₀ aux_sym_4786.le (le_mul_of_one_le_left aux_sym_4786.le h_step_10953) c
    have hQl : (0 : ℝ) ≤ Q (e.lo π) := Nat.cast_nonneg _
    rw [ht, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h_step_8519 : 0 ≤ H := by linarith [h_step_10179.aux_sym_6723]
    calc |(u : ℝ)| * Q (e.lo π) * sc.T ^ c ≤ H * Q (e.lo π) * (g.β * sc.T) ^ c :=
          mul_le_mul (mul_le_mul_of_nonneg_right hu hQl) h_step_45884 (by positivity) (mul_nonneg h_step_8519 hQl)
      _ = H * (g.β * sc.T) ^ c * 1 * Q (e.lo π) := by ring
      _ ≤ Q (e.up π) := h1
  have h_step_24153 : 4 * t ≤ 1 / 4 := by
    have : t ≤ 1 / 100 := by
      rw [ht]; exact (inv_anti₀ (by norm_num) (le_trans h_step_49552 (le_self_pow₀ aux_sym_9572 (by omega)))).trans
        (by norm_num)
    linarith
  have hB : ∀ α, dist ((h_step_46410 α).Y (W α)) ((h_step_46410 α).Y (fun o => X₂ o α)) ≤
      20 * sc₃.e + 20 * aux_sym_2300 (2 * (4 * t) + 2 * sc₃.τ) sc₃.T := fun α =>
    aux_sym_9833.AuxNs1686.AuxNs3805.dist_le_of_nnreal_lem_80 w (h_step_46410 α) (h_step_46410 α) (h_step_29740 α) (h_step_47639.1 α) h_step_24153
      (aux_sym_10207.AuxNs3517.zmod_le_lem_19 e u aux_sym_9449 hN' hQ' h_step_24109 hU α)
  have hF : aux_sym_9505 w.A.toAuxStruct53 D = aux_sym_4518 Finset.univ fun α => aux_sym_9505 w.A.toAuxStruct53 fun o => D' o α := by
    rw [aux_sym_9833.AuxNs4172.aux_eq_lem_2849 h_step_10328 h_step_47880]
    exact (finset_eq_lem_162 w.A h_step_55688.2 fun α => (h_step_55688.1 α).1).symm
  set x : σ → w.A.M.F := fun α => (J α).Y fun o => X₁ o α with hx
  set y : σ → w.A.M.F := fun α => (J₂ α).Y (W α) with hy
  set z : σ → w.A.M.F := fun α => (J₂ α).Y fun o => X₂ o α with hz
  set f : σ → w.A.M.F := fun α => aux_sym_9505 w.A.toAuxStruct53 fun o => D' o α with hf
  have hgoal : dist ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y (fun o => zmodDef_292 (B' o) (Z o)) ⊞₂
        aux_sym_9505 w.A.toAuxStruct53 D)
      ((zmodDef_145 e (fun α => (J₂ α).toAuxStruct96.toAuxStruct302) u).Y
          (fun o => zmodDef_292 (D o + fun α => ((B' o α).val : ZMod (Q₂ α))) (Z o)) ⊞₂
        aux_sym_9505 w.A.toAuxStruct53 D) =
      dist (aux_sym_4518 Finset.univ x ⊞₂ aux_sym_4518 Finset.univ f) (aux_sym_4518 Finset.univ z ⊞₂ aux_sym_4518 Finset.univ f) := by
    rw [hF]; rfl
  rw [hgoal]
  set h_step_54834 : ∀ α, aux_sym_1797 → ZMod (Q₂ α) × ZMod (Q α) := fun α o => (D' o α, X₁ o α) with h_step_6856
  have hmem : ∀ α, x α ∈ auxDef_11741 w.A (h_step_54834 α) ∧ y α ∈ auxDef_11741 w.A (h_step_54834 α) ∧
      f α ∈ auxDef_11741 w.A (h_step_54834 α) := by
    intro α
    refine ⟨⟨((J α).fix _ (h_step_70.1 α)).mono fun o o' h => congrArg Prod.snd h, (J α).mean _ (h_step_70.1 α)⟩,
      ⟨((J₂ α).fix _ (h_step_29740 α)).mono fun o o' h => ?_, (J₂ α).mean _ (h_step_29740 α)⟩,
      ⟨(aux_sym_9660 (h_step_55688.1 α).1).mono fun o o' h => congrArg Prod.fst h, ?_⟩⟩
    · have h1 : D' o α = D' o' α := congrArg Prod.fst h
      have h2 : X₁ o α = X₁ o' α := congrArg Prod.snd h
      simp only [hW, aux_sym_76, aux_sym_1850, h1, h2]
    · simpa using AuxStruct302.eq_zero_of_nnreal_lem_8 (w := w) (1 : ℝ≥0) _ (h_step_55688.1 α)
  have hxf : ∀ α, x α ⊞₂ f α ∈ auxDef_11741 w.A (h_step_54834 α) := fun α =>
    ⟨aux_sym_4249.aux_sym_1256.AuxNs1721.aux_sym_459 (hmem α).1.1 (hmem α).2.2.1, by
      rw [aux_sym_6440.aux_eq_lem_2289, (hmem α).1.2, (hmem α).2.2.2, add_zero]⟩
  have hyf : ∀ α, y α ⊞₂ f α ∈ auxDef_11741 w.A (h_step_54834 α) := fun α =>
    ⟨aux_sym_4249.aux_sym_1256.AuxNs1721.aux_sym_459 (hmem α).2.1.1 (hmem α).2.2.1, by
      rw [aux_sym_6440.aux_eq_lem_2289, (hmem α).2.1.2, (hmem α).2.2.2, add_zero]⟩
  have hxy := (dist_finset_eq_lem_6 w.A hci hxf hyf).1
  rw [← (dist_finset_eq_lem_6 w.A hci (fun α => (hmem α).1) (fun α => (hmem α).2.2)).2,
    ← (dist_finset_eq_lem_6 w.A hci (fun α => (hmem α).2.1) (fun α => (hmem α).2.2)).2] at hxy
  set M : ℝ := (Fintype.card σ : ℝ) with hM
  set b₁ : ℝ := 50 * sc₃.e + 4 * aux_sym_2300 (t + sc₃.τ) sc₃.T with hb₁
  set b₂ : ℝ := 20 * sc₃.e + 20 * aux_sym_2300 (2 * (4 * t) + 2 * sc₃.τ) sc₃.T with hb₂
  have h_step_16301 : 0 ≤ b₁ := by
    have := sc₂.aux_sym_1729
    have : 0 ≤ aux_sym_2300 (t + sc₃.τ) sc₃.T := Real.sqrt_nonneg _
    show 0 ≤ 50 * sc₂.e + 4 * aux_sym_2300 (t + sc₃.τ) sc₃.T
    positivity
  have aux_sym_1538 : dist (aux_sym_4518 Finset.univ x ⊞₂ aux_sym_4518 Finset.univ f) (aux_sym_4518 Finset.univ y ⊞₂ aux_sym_4518 Finset.univ f) ≤
      √M * b₁ := by
    have hsq : dist (aux_sym_4518 Finset.univ x ⊞₂ aux_sym_4518 Finset.univ f) (aux_sym_4518 Finset.univ y ⊞₂ aux_sym_4518 Finset.univ f) ^ 2 ≤
        (√M * b₁) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hxy]
      calc ∑ α, dist (x α ⊞₂ f α) (y α ⊞₂ f α) ^ 2 ≤ ∑ _α : σ, b₁ ^ 2 :=
            Finset.sum_le_sum fun α _ => by
              refine pow_le_pow_left₀ dist_nonneg ?_ 2
              have h := hA α
              rw [h_step_3441 α] at h
              rw [dist_comm]
              exact h
        _ = M * b₁ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h
  have aux_sym_5488 : dist (aux_sym_4518 Finset.univ y ⊞₂ aux_sym_4518 Finset.univ f) (aux_sym_4518 Finset.univ z ⊞₂ aux_sym_4518 Finset.univ f) ≤
      M * b₂ := by
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (dist_sum_le_of_finset_lem_2 _ _ _).trans ?_
    calc ∑ α, dist (y α) (z α) ≤ ∑ _α : σ, b₂ := Finset.sum_le_sum fun α _ => hB α
      _ = M * b₂ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_26114 : M ≤ sc.T := by
    have h1 := h_step_10179.card_le
    have h2 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    rw [Real.rpow_one] at h2
    exact h1.trans h2
  have he₂ : sc₂.e ≤ (sc.T ^ c')⁻¹ :=
    hR₂.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_left₀ aux_sym_4786.le hT₂ c'))
  have hnum := aux_sym_10207.AuxNs3517.aux_le_lem_4520 (T := sc.T) (T₃ := sc₃.T) (M := M) (e₂ := sc₂.e) (τ := sc.τ) c c₂ c' hc hc' h_step_49552
    (by show (0 : ℝ) ≤ min (2 * sc.T) sc₂.T; linarith) (min_le_left _ _) h_step_26114
    sc₂.aux_sym_1729.le he₂ sc.aux_sym_3445.le h_step_13443
  have hb : √M * b₁ + M * b₂ = √M * (50 * sc₂.e + 4 * aux_sym_2300 ((sc.T ^ c)⁻¹ + sc.τ) sc₃.T) +
      M * (20 * sc₂.e + 20 * aux_sym_2300 (2 * (4 * (sc.T ^ c)⁻¹) + 2 * sc.τ) sc₃.T) := by
    rw [hb₁, hb₂, h_step_20523]
  calc dist (aux_sym_4518 Finset.univ x ⊞₂ aux_sym_4518 Finset.univ f) (aux_sym_4518 Finset.univ z ⊞₂ aux_sym_4518 Finset.univ f)
      ≤ dist (aux_sym_4518 Finset.univ x ⊞₂ aux_sym_4518 Finset.univ f) (aux_sym_4518 Finset.univ y ⊞₂ aux_sym_4518 Finset.univ f) +
        dist (aux_sym_4518 Finset.univ y ⊞₂ aux_sym_4518 Finset.univ f) (aux_sym_4518 Finset.univ z ⊞₂ aux_sym_4518 Finset.univ f) :=
        dist_triangle _ _ _
    _ ≤ √M * b₁ + M * b₂ := add_le_add aux_sym_1538 aux_sym_5488
    _ ≤ (sc.T ^ c₂)⁻¹ := by rw [hb]; exact hnum

end aux_sym_10207.AuxNs124.AuxNs6707
