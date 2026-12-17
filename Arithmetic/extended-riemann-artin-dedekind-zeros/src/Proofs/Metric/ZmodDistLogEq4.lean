module

public import Proofs.Metric.RingHomZmodDist
public import Proofs.Measure.MeasureZmodNnreal19
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Metric.ZmodDistSqrtLe3

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.ZmodDistNs7

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.aux_sym_5838.RingHomZmodNs
open aux_sym_10207.AuxNs3105

private theorem eq_of_nnreal_lem_124 {w : aux_sym_9833.AuxNs1686} {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) {z : Fin k → AuxStruct302 w Γ} {z' : Fin k → AuxStruct302 w Γ'}
    {X : aux_sym_1797 → Γ} {X' : aux_sym_1797 → Γ'} (h : ∀ v, (z v).Y X = (z' v).Y X') :
    (aux_sym_5632 hν pt t R z).Y X = (aux_sym_5632 hν pt t R z').Y X' := by
  show nnrealDef_80 hν pt t R z X = nnrealDef_80 hν pt t R z' X'
  unfold nnrealDef_80 nnrealDef_29
  simp only [h]

private def aux_decl_990 (q : ℕ) : ZMod q ≃ (Unit → ZMod q) where
  toFun x _ := x
  invFun f := f ()
  left_inv _ := rfl
  right_inv f := funext fun u => by cases u; rfl

private theorem of_nnreal_lem_222 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q : ℕ} [NeZero q] {s : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc q s)
    {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (hR : (t : ℝ) * sc.G + 2 ≤ R) : AuxNs5581 J.toAuxStruct96.toAuxStruct302 (R / t) sc.e := by
  have h := aux_sym_10207.aux_sym_5838.DistNnrealNs2.card_of_nnreal_lem_5 (σ := Unit) (Q := fun _ => q) (fun _ => J)
    (aux_decl_990 q) (aux_sym_1256.aux_lem_18682 (aux_decl_990 q)) ht (R := R) (by simpa using hR)
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  refine ⟨u, hu, ?_⟩
  have hY : (aux_sym_254 (aux_decl_990 q) (aux_sym_1256.aux_lem_18682 (aux_decl_990 q)) (AuxStruct302.aux_decl_151 fun _ : Unit => J.toAuxStruct96.toAuxStruct302)).Y X =
      J.toAuxStruct96.toAuxStruct302.Y X := by
    show aux_sym_4518 Finset.univ _ = _
    simp [aux_sym_4518, Finset.univ_unique, aux_sym_4274]
    rfl
  simpa [hY] using hd

private theorem nonempty_of_nnreal_lem_4 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q q' : ℕ} [NeZero q] [NeZero q'] (h : q = q')
    {s : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc q s) : Nonempty (w.AuxNs3805 sc q' s) := by
  subst h
  exact ⟨J⟩

private theorem aux_eq_lem_7825 {σ Pl h_step_43816 : Type} (e : aux_sym_6449 Pl h_step_43816 σ) (Q : σ → ℕ) (a : ℕ) (i : h_step_43816) :
    e.aux_sym_4055 a Q (e (Sum.inr i)) = Q (e (Sum.inr i)) := by
  simp [aux_sym_6449.aux_sym_4055]


private theorem dist_le_lem_191 {w : aux_sym_9833.AuxNs1686} (x x' y : w.A.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by
  simpa using dist_lem_19 x y x' y

private def auxDef_9347 {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_43816]
    (e : aux_sym_6449 Pl h_step_43816 σ) {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} (Q : σ → ℕ) [∀ α, NeZero (Q α)]
    {st : σ → ℕ → ℝ → ℝ≥0} (h_step_20908 : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (v : ℤ) : ∀ β, AuxStruct302 w (aux_sym_788 e Q β)
  | .inl π => aux_sym_254 (e₂.aux_sym_4519 v) (e₂.aux_lem_9120 v) (AuxStruct302.aux_decl_151 fun α => (h_step_20908 (inj e π α)).toAuxStruct96.toAuxStruct302)
  | .inr i => (h_step_20908 (e (Sum.inr i))).toAuxStruct96.toAuxStruct302

private theorem of_nnreal_lem_404 {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_step_43816] [DecidableEq h_step_43816] (e : aux_sym_6449 Pl h_step_43816 σ) {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} (Q : σ → ℕ)
    [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (h_step_20908 : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (v : ℤ) (X : aux_sym_1797 → Box Q)
    (hX : AuxNs2909 X) :
    (aux_sym_254 (e.aux_sym_4519 v) (e.aux_lem_9120 v) (AuxStruct302.aux_decl_151 fun α => (h_step_20908 α).toAuxStruct96.toAuxStruct302)).Y X =
      (AuxStruct302.aux_decl_151 (auxDef_9347 e Q h_step_20908 v)).Y fun o => aux_sym_175 e Q (X o) := by
  show (AuxStruct302.aux_decl_151 fun α => (h_step_20908 α).toAuxStruct96.toAuxStruct302).Y (fun o => e.aux_sym_4519 v (X o)) = _
  rw [eq_of_zmod_lem_254 e _ _ (aux_lem_24513 (e.aux_lem_9120 v) X hX)]
  show aux_sym_4518 Finset.univ _ = aux_sym_4518 Finset.univ _
  congr 1
  funext β
  cases β with
  | inl π =>
    show (AuxStruct302.aux_decl_151 fun α => (h_step_20908 (inj e π α)).toAuxStruct96.toAuxStruct302).Y _ =
      (AuxStruct302.aux_decl_151 fun α => (h_step_20908 (inj e π α)).toAuxStruct96.toAuxStruct302).Y _
    congr 1
    funext o
    exact aux_eq_lem_10787 e Q v (X o) π
  | inr i =>
    show (h_step_20908 (e (Sum.inr i))).toAuxStruct96.toAuxStruct302.Y _ = (h_step_20908 (e (Sum.inr i))).toAuxStruct96.toAuxStruct302.Y _
    congr 1
    funext o
    exact aux_eq_lem_1173 e Q v (X o) i

theorem log_sqrt_ne_zero_lem : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_43816] (e : aux_sym_6449 Pl h_step_43816 σ)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a Q α)] (ha : e.AuxNs1035 a Q), a ≤ 2 →
    aux_sym_7357.auxDef_12108 sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) → ∀ {Hn : ℝ},
    (∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn) → ∀ wi : ℤ, 0 ≤ wi → (wi : ℝ) ≤ Hn →
    (∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) → Real.log Hn ≤ sc.T ^ (1 / 100 : ℝ) →
    (∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) → ∀ t : ℝ≥0, 1 ≤ t →
    ((t : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → ∀ R : ℕ, (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ R →
    ∀ {st st' : σ → ℕ → ℝ → ℝ≥0}, (∀ i, st' (e (Sum.inr i)) = st (e (Sum.inr i))) →
    ∀ (h_step_20908 : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (J' : ∀ α, w.AuxNs3805 sc (e.aux_sym_4055 a Q α) (st' α))
      (h_step_42737 : ∀ π, w.AuxNs3805 sc (Q (e.lo π)) (st' (e.lo π))) (δ₀ : ℝ),
    (∀ π, zmodDistNnrealDef_9 w sc ν a wi t (st (e.up π)) (st (e.lo π)) (st' (e.up π)) (st' (e.lo π)) δ₀) →
    sc.e ≤ (sc.T ^ c)⁻¹ →
      aux_sym_7087 (aux_sym_254 (e.ex a wi) (e.aux_lem_5235 ha wi)
          (aux_sym_5632 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
            aux_sym_254 (e.aux_sym_4519 (ν v)) (e.aux_lem_9120 (ν v)) (AuxStruct302.aux_decl_151 fun α => (h_step_20908 α).toAuxStruct96.toAuxStruct302)))
        (aux_sym_7421 e ha (fun α => (J' α).toAuxStruct96.toAuxStruct302) (fun π => (h_step_42737 π).toAuxStruct96.toAuxStruct302))
        (Real.sqrt (Fintype.card Pl) * (δ₀ + o₁ sc + 30 / t) + Fintype.card σ * (aux_sym_7357.aux_decl_302 sc 1 + 30 / t)) := by
  obtain ⟨ch, hch⟩ := aux_sym_10207.aux_sym_5838.aux_sym_6449.zmod_dist_ne_zero_lem_6 (σ := aux_sym_476)
  refine ⟨max ch 1, ?_⟩
  intro w sc σ Pl h_step_43816 _ _ _ _ _ e Q _ a _ ha aux_sym_2090 hT hσ k ν hν hk h_step_33949 Hn h_step_11153 wi hw0 hwH aux_sym_2202 h_step_38948 hQ t ht hΛ R hR
    st st' hst h_step_20908 J' h_step_42737 δ₀ h_step_50477 he
  classical
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have h_step_14050 : sc.e ≤ (sc.T ^ 1)⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (le_max_right _ _)))
  have h_step_56041 := aux_le_lem_1735 hT h_step_14050
  rcases isEmpty_or_nonempty Pl with hPl | hPl
  · exact sqrt_card_of_nnreal_lem_2 e ha hT hν hk wi aux_sym_2202 t ht R hR hst h_step_20908 J' h_step_42737 δ₀ h_step_56041
  have aux_sym_7719 : sc.e ≤ (sc.T ^ ch)⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (le_max_left _ _)))
  have aux_sym_799 : (1 : ℝ) ≤ t := ht
  have aux_sym_9449 : (0 : ℝ) < t := by linarith
  have htp : 0 < t := by exact_mod_cast aux_sym_9449
  have h_step_13020 : sc.T ≤ sc.G := sc.aux_sym_10381
  have h_step_46660 : ((t : ℝ) * sc.G * sc.T) ^ ch ≤ sc.ω.Λ := by
    refine le_trans (pow_le_pow_right₀ ?_ (le_max_left ch 1)) hΛ
    have h1 : (1 : ℝ) ≤ (t : ℝ) * sc.G := by nlinarith
    nlinarith
  have h_step_1284 : 0 ≤ sc.e := sc.aux_sym_1729.le
  have h_step_12348 : Fintype.card σ = 2 * Fintype.card Pl + Fintype.card h_step_43816 := by
    rw [← Fintype.card_congr e]
    simp [Fintype.card_sum, Fintype.card_prod]
    ring
  have h_step_5765 : Fintype.card (Pl ⊕ h_step_43816) = Fintype.card Pl + Fintype.card h_step_43816 := Fintype.card_sum
  have hP1 : 1 ≤ Fintype.card Pl := Fintype.card_pos
  set P := Fintype.card Pl with h_step_45036
  set I := Fintype.card h_step_43816 with h_step_23368
  set n := P + I with h_step_53776
  have hn : 0 < n := by omega
  set R' := R / n with h_step_37750
  have hnR : n * R' ≤ R := Nat.mul_div_le R n
  have hxpos : (0 : ℝ) ≤ (t : ℝ) * (2 * sc.G + 1) + 4 := by nlinarith
  have h_step_46926 : (t : ℝ) * (2 * sc.G + 1) + 3 < R' := by
    have h1 : R < R / n * n + n := Nat.lt_div_mul_add hn
    have h_step_48525 : (R : ℝ) < ((R' : ℝ) + 1) * n := by
      have : (R : ℝ) < ((R / n * n + n : ℕ) : ℝ) := by exact_mod_cast h1
      simpa [h_step_37750, add_mul] using this
    have h2 : (n : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ R := by
      have h_step_11397 : (n : ℝ) ≤ Fintype.card σ := by
        rw [h_step_12348]; push_cast; simp only [h_step_53776]; push_cast; linarith [(Nat.cast_nonneg P : (0:ℝ) ≤ P)]
      exact le_trans (mul_le_mul_of_nonneg_right h_step_11397 hxpos) hR
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    nlinarith
  intro X' hX'
  set h_step_11141 : aux_sym_1797 → Box Q := fun o => e.ex a wi (X' o) with h_step_33116
  have hXe : AuxNs2909 h_step_11141 := aux_lem_24513 (e.aux_lem_5235 ha wi) X' hX'
  set Z : aux_sym_1797 → ∀ β, aux_sym_788 e Q β := fun o => aux_sym_175 e Q (h_step_11141 o) with h_step_28647
  have aux_sym_5944 : AuxNs2909 Z := aux_lem_24513 (aux_sym_1256.aux_lem_18682 (zmodDef_12 e Q)) h_step_11141 hXe
  set W : aux_sym_1797 → ∀ β, zmodDef_230 e a Q β := fun o => zmodDef_241 e a Q (X' o) with h_step_33335
  have hW : AuxNs2909 W := aux_lem_24513 (aux_sym_1256.aux_lem_18682 (zmodDef_122 e a Q)) X' hX'
  have h_step_29740 := aux_iff_lem_1763.mp (show AuxNs2909 fun ω β => (fun β ω => W ω β) β ω from hW)
  have h_step_18853 := aux_iff_lem_1763.mp (show AuxNs2909 fun ω β => (fun β ω => Z ω β) β ω from aux_sym_5944)
  have h_step_32494 : auxDef_4804 ν ((a : ℤ) * wi + 1, (a : ℤ)) := by
    refine ⟨?_, fun v => ?_⟩
    · exact Int.isCoprime_iff_gcd_eq_one.mp ⟨1, -wi, by ring⟩
    · intro h
      apply aux_sym_2202 v
      simp only at h
      linarith
  have aux_sym_6142 : 0 < k := by omega
  have aux_sym_514 : (Fintype.card aux_sym_476 : ℝ) = 2 := by simp [aux_sym_476]
  have h_step_2299 : ∀ v β, AuxNs5581 (auxDef_9347 e Q h_step_20908 (ν v) β) (R' / t) (2 * sc.e) := by
    intro v β
    cases β with
    | inl π =>
      have h := aux_sym_10207.aux_sym_5838.DistNnrealNs2.card_of_nnreal_lem_5 (σ := aux_sym_476) (Q := aux_sym_4014 e Q π) (fun α => h_step_20908 (inj e π α))
        (e₂.aux_sym_4519 (ν v)) (e₂.aux_lem_9120 (ν v)) htp (R := R') (by rw [aux_sym_514]; nlinarith)
      rw [aux_sym_514] at h
      exact h
    | inr i =>
      intro X hX
      obtain ⟨u, hu, hd⟩ := of_nnreal_lem_222 (h_step_20908 (e (Sum.inr i))) htp (R := R') (by nlinarith) X hX
      exact ⟨u, hu, hd.trans (by linarith)⟩
  have hpi := card_of_nnreal_lem_3 hν h_step_32494 aux_sym_6142 htp (R := R) (R' := R') (by rw [h_step_5765]; exact hnR)
    (fun v => auxDef_9347 e Q h_step_20908 (ν v)) h_step_2299 Z aux_sym_5944
  set x : ∀ β, w.A.M.F := fun β =>
    (aux_sym_5632 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => auxDef_9347 e Q h_step_20908 (ν v) β).Y fun o => Z o β with h_step_5469
  set h_step_55517 : ∀ α, AuxStruct302 w (ZMod (e.aux_sym_4055 a Q α)) := fun α => (J' α).toAuxStruct96.toAuxStruct302 with h_step_49962
  set h_step_50453 : ∀ π, AuxStruct302 w (ZMod (Q (e.lo π))) := fun π => (h_step_42737 π).toAuxStruct96.toAuxStruct302 with h_step_33946
  set x' : ∀ β, w.A.M.F := fun β => (zmodDef_96 e ha h_step_55517 h_step_50453 β).Y fun o => W o β with h_step_35762
  have hZW : ∀ β, ∀ o o', W o β = W o' β → Z o β = Z o' β := by
    intro β o o' h
    cases β with
    | inl π =>
      show aux_sym_175 e Q (e.ex a wi (X' o)) (.inl π) = aux_sym_175 e Q (e.ex a wi (X' o')) (.inl π)
      rw [aux_eq_lem_12604, aux_eq_lem_12604]
      exact congrArg _ h
    | inr i =>
      show aux_sym_175 e Q (e.ex a wi (X' o)) (.inr i) = aux_sym_175 e Q (e.ex a wi (X' o')) (.inr i)
      rw [zmod_lem_104, zmod_lem_104]
      exact congrArg _ (congrArg ZMod.val h)
  have hx : ∀ β, aux_sym_34 (fun o => W o β) (x β) ∧ (x β).aux_sym_181 = 0 := fun β =>
    ⟨((aux_sym_5632 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => auxDef_9347 e Q h_step_20908 (ν v) β).fix _ (h_step_18853.1 β)).mono
      (hZW β), (aux_sym_5632 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => auxDef_9347 e Q h_step_20908 (ν v) β).mean _ (h_step_18853.1 β)⟩
  have hx' : ∀ β, aux_sym_34 (fun o => W o β) (x' β) ∧ (x' β).aux_sym_181 = 0 := fun β =>
    ⟨(zmodDef_96 e ha h_step_55517 h_step_50453 β).fix _ (h_step_29740.1 β), (zmodDef_96 e ha h_step_55517 h_step_50453 β).mean _ (h_step_29740.1 β)⟩
  have h_step_42392 := dist_finset_eq_lem_2 w.A h_step_29740.2 hx hx'
  set h_step_41750 : ℝ := δ₀ + o₁ sc + 30 / t + (28 * sc.e + 4 / t) with h_step_53407
  set C : ℝ := 22 * sc.e + 22 / t with h_step_29206
  set R'' : ℕ := max R' ⌈(t : ℝ) * (2 * sc.G + 1) + 4⌉₊ with h_step_39108
  have hR'' : (t : ℝ) * (2 * sc.G + 1) + 4 ≤ R'' :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have h_step_46747 : ∀ π, dist (x (.inl π)) (x' (.inl π)) ≤ h_step_41750 := by
    intro π
    have hq : e.aux_sym_4055 a Q (e.up π) = e₂.aux_sym_4055 a (aux_sym_4014 e Q π) (e₂.up ()) := aux_lem_30062 e Q a π (.inl ((), 0))
    obtain ⟨aux_sym_2169⟩ := nonempty_of_nnreal_lem_4 hq (J' (e.up π))
    have hH := hch e₂ (Q := aux_sym_4014 e Q π) (aux_lem_10690 e ha π) aux_sym_2090 hν hk h_step_33949 h_step_11153 wi hw0 hwH aux_sym_2202 h_step_38948 (hQ π) t ht h_step_46660
      R'' hR'' (fun α => h_step_20908 (inj e π α)) aux_sym_2169 (h_step_42737 π) δ₀ (h_step_50477 π) aux_sym_7719
    have h_step_7758 : AuxNs2909 fun o => W o (.inl π) := h_step_29740.1 (.inl π)
    have h_step_39121 : AuxNs2909 fun o => Z o (.inl π) := h_step_18853.1 (.inl π)
    have d1 := of_nnreal_lem_19 hν h_step_32494 aux_sym_6142 htp (le_max_left R' ⌈(t : ℝ) * (2 * sc.G + 1) + 4⌉₊)
      (fun v => auxDef_9347 e Q h_step_20908 (ν v) (.inl π)) (fun v => h_step_2299 v (.inl π)) _ h_step_39121
    have d2 := hH _ h_step_7758
    have hex : (fun o => e₂.ex a wi (W o (.inl π) : Box (e₂.aux_sym_4055 a (aux_sym_4014 e Q π)))) = fun o => Z o (.inl π) := by
      funext o
      exact (aux_eq_lem_12604 e Q a wi (X' o) π).symm
    have h_step_47428 : AuxNs2909 fun o => (W o (.inl π) : Box (e₂.aux_sym_4055 a (aux_sym_4014 e Q π))) (.inl ((), 0)) :=
      (aux_iff_lem_1763.mp (show AuxNs2909 fun ω α => (fun α ω => (W ω (.inl π) : Box (e₂.aux_sym_4055 a (aux_sym_4014 e Q π))) α) α ω
        from h_step_7758)).1 _
    have d3 := zmod_dist_le_of_nnreal_lem_14 hq rfl (J' (e.up π)) aux_sym_2169 h_step_47428
    have h_step_27276 : dist ((add (aux_sym_254 (e₂.zmodDef_4 a) (e₂.aux_lem_19488 (aux_lem_10690 e ha π)) aux_sym_2169.toAuxStruct96.toAuxStruct302)
        (aux_sym_254 (e₂.zmodDef_274 a) (e₂.aux_lem_32640 (aux_lem_10690 e ha π)) (h_step_42737 π).toAuxStruct96.toAuxStruct302)).Y
          fun o => W o (.inl π)) (x' (.inl π)) ≤ 20 * sc.e := by
      refine (dist_le_lem_191 _ _ _).trans ?_
      rw [dist_comm]
      exact d3
    have h_step_21240 : dist ((aux_sym_5632 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R'' fun v => auxDef_9347 e Q h_step_20908 (ν v) (.inl π)).Y
        fun o => Z o (.inl π)) ((add (aux_sym_254 (e₂.zmodDef_4 a) (e₂.aux_lem_19488 (aux_lem_10690 e ha π)) aux_sym_2169.toAuxStruct96.toAuxStruct302)
        (aux_sym_254 (e₂.zmodDef_274 a) (e₂.aux_lem_32640 (aux_lem_10690 e ha π)) (h_step_42737 π).toAuxStruct96.toAuxStruct302)).Y
          fun o => W o (.inl π)) ≤ δ₀ + o₁ sc + 30 / t := by
      rw [← hex]
      exact d2
    calc dist (x (.inl π)) (x' (.inl π)) ≤ _ := dist_triangle4 _ _ _ _
      _ ≤ (4 * (2 * sc.e) + 4 / t) + (δ₀ + o₁ sc + 30 / t) + 20 * sc.e := add_le_add (add_le_add d1 h_step_21240) h_step_27276
      _ = h_step_41750 := by rw [h_step_53407]; ring
  have h_step_47806 : ∀ i, dist (x (.inr i)) (x' (.inr i)) ≤ C := by
    intro i
    have h_step_12450 : AuxNs2909 fun o => Z o (.inr i) := h_step_18853.1 (.inr i)
    have h_step_34015 : AuxNs2909 fun o => W o (.inr i) := h_step_29740.1 (.inr i)
    have d1 := of_nnreal_lem_450 hν h_step_32494 aux_sym_6142 htp ((h_step_20908 (e (Sum.inr i))).toAuxStruct96.toAuxStruct302)
      (of_nnreal_lem_222 (h_step_20908 (e (Sum.inr i))) htp (R := R') (by nlinarith)) _ h_step_12450
    have h_step_46256 : (fun o => Z o (.inr i)) = fun o =>
        (((W o (.inr i) : ZMod (e.aux_sym_4055 a Q (e (Sum.inr i))))).val : ZMod (Q (e (Sum.inr i)))) := by
      funext o
      exact zmod_lem_104 e Q a wi (X' o) i
    have d2 := zmod_dist_le_of_nnreal_lem_14 (aux_eq_lem_7825 e Q a i).symm (hst i) (h_step_20908 (e (Sum.inr i))) (J' (e (Sum.inr i))) h_step_34015
    rw [← h_step_46256] at d2
    calc dist (x (.inr i)) (x' (.inr i)) ≤ _ := dist_triangle _ _ _
      _ ≤ (2 * sc.e + 22 / t) + 20 * sc.e := add_le_add d1 d2
      _ = C := by rw [h_step_29206]; ring
  have hsum : ∑ β, dist (x β) (x' β) ^ 2 ≤ P * h_step_41750 ^ 2 + I * C ^ 2 := by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ π, dist (x (.inl π)) (x' (.inl π)) ^ 2 ≤ ∑ h_step_23829 : Pl, h_step_41750 ^ 2 :=
      Finset.sum_le_sum fun π _ => pow_le_pow_left₀ dist_nonneg (h_step_46747 π) 2
    have h2 : ∑ i, dist (x (.inr i)) (x' (.inr i)) ^ 2 ≤ ∑ _i : h_step_43816, C ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (h_step_47806 i) 2
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1 h2
    linarith
  obtain ⟨h_step_47251⟩ := hPl
  have h_step_37854 : 0 ≤ h_step_41750 := dist_nonneg.trans (h_step_46747 h_step_47251)
  have aux_sym_9176 : 0 ≤ C := by rw [h_step_29206]; positivity
  have h_step_1782 : dist (aux_sym_4518 Finset.univ x) (aux_sym_4518 Finset.univ x') ≤ Real.sqrt P * h_step_41750 + Real.sqrt I * C := by
    rw [← Real.sqrt_sq dist_nonneg, h_step_42392.1]
    exact (Real.sqrt_le_sqrt hsum).trans (sqrt_le_lem_36 (by positivity) (by positivity) h_step_37854 aux_sym_9176)
  have hnum := sqrt_le_lem_102 P I hP1 h_step_1284 aux_sym_9449 h_step_56041
  have hL : (aux_sym_5632 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
        aux_sym_254 (e.aux_sym_4519 (ν v)) (e.aux_lem_9120 (ν v)) (AuxStruct302.aux_decl_151 fun α => (h_step_20908 α).toAuxStruct96.toAuxStruct302)).Y h_step_11141 =
      (aux_sym_5632 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => AuxStruct302.aux_decl_151 (auxDef_9347 e Q h_step_20908 (ν v))).Y Z :=
    eq_of_nnreal_lem_124 hν _ t R fun v => of_nnreal_lem_404 e Q h_step_20908 (ν v) h_step_11141 hXe
  have h_step_50592 := eq_of_zmod_lem_112 e ha h_step_55517 h_step_50453 X' hX'
  have hmid : dist ((AuxStruct302.aux_decl_151 fun β => aux_sym_5632 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => auxDef_9347 e Q h_step_20908 (ν v) β).Y Z)
      ((AuxStruct302.aux_decl_151 (zmodDef_96 e ha h_step_55517 h_step_50453)).Y W) ≤ Real.sqrt P * h_step_41750 + Real.sqrt I * C := h_step_1782
  have hcast : (Fintype.card σ : ℝ) = 2 * P + I := by rw [h_step_12348]; push_cast; ring
  have h_step_38914 : (Fintype.card (Pl ⊕ h_step_43816) : ℝ) = P + I := by rw [h_step_5765, h_step_53776]; push_cast; ring
  have h_step_44270 : dist ((aux_sym_5632 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => AuxStruct302.aux_decl_151 (auxDef_9347 e Q h_step_20908 (ν v))).Y Z)
      ((AuxStruct302.aux_decl_151 fun β => aux_sym_5632 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => auxDef_9347 e Q h_step_20908 (ν v) β).Y Z) ≤
      (4 * sc.e + 22 / t) * (P + I) := by
    have h := hpi
    rw [h_step_38914] at h
    have : (2 * (2 * sc.e) + 22 / (t : ℝ)) * (P + I) = (4 * sc.e + 22 / t) * (P + I) := by ring
    rw [← this]
    exact h
  show dist ((aux_sym_5632 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
        aux_sym_254 (e.aux_sym_4519 (ν v)) (e.aux_lem_9120 (ν v)) (AuxStruct302.aux_decl_151 fun α => (h_step_20908 α).toAuxStruct96.toAuxStruct302)).Y h_step_11141)
      ((aux_sym_7421 e ha h_step_55517 h_step_50453).Y X') ≤ _
  rw [hL, h_step_50592, hcast]
  have hsplit : Real.sqrt P * h_step_41750 = Real.sqrt P * (δ₀ + o₁ sc + 30 / t) + Real.sqrt P * (28 * sc.e + 4 / t) := by
    rw [h_step_53407]; ring
  have h_step_35581 := dist_triangle ((aux_sym_5632 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => AuxStruct302.aux_decl_151 (auxDef_9347 e Q h_step_20908 (ν v))).Y Z)
    ((AuxStruct302.aux_decl_151 fun β => aux_sym_5632 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => auxDef_9347 e Q h_step_20908 (ν v) β).Y Z)
    ((AuxStruct302.aux_decl_151 (zmodDef_96 e ha h_step_55517 h_step_50453)).Y W)
  rw [h_step_29206] at hmid
  linarith

end aux_sym_10207.aux_sym_5838.ZmodDistNs7
