module

public import Proofs.Measure.MeasureZmodFilter11
public import Proofs.Measure.MeasureMatrixDet15
public import Proofs.Measure.MeasureMatrixFilter23
public import Proofs.Measure.MeasureFilterLog6
public import Proofs.Measure.MeasureMatrixZmodEq16
public import Proofs.Measure.MeasureZmodFilterLt
public import Proofs.Measure.MeasureFilterNnrealLe9

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 Classical

variable {w : aux_sym_9833.AuxNs1686}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

def zmodDef_273 (P : ℕ) (pt : ℤ × ℤ) : OnePoint (ZMod P) :=
  if ((pt.2 : ℤ) : ZMod P) = 0 then OnePoint.infty
  else OnePoint.some (((pt.1 : ℤ) : ZMod P) * (((pt.2 : ℤ) : ZMod P))⁻¹)

def zmodNnrealDef_27 {k : ℕ} (P : Nat.Primes) (n : ℕ) (ν : Fin k → ℤ) (nd : Fin k → AuxNs269) (t : ℝ≥0) (c ρ₀ : Fin k → ℝ≥0)
    (g : Fin k → Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (E : aux_sym_1797 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :
    OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F := fun u =>
  if h : ∃ i, AuxNs269.aux_sym_205 (P : ℕ) (some (ν i)) = u then
    (t * c h.choose) • aux_sym_8110 P n (nnrealDef_5 (ρ₀ h.choose) (g h.choose)) E (nd h.choose)
  else 0

theorem nnreal_finset_of_log_lem {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (hk : 3 ≤ k) (h_step_33949 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {pt : ℤ × ℤ} (aux_sym_2202 : auxDef_4804 ν pt)
    (aux_sym_2965 : (∀ i, (|ν i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|pt.1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|pt.2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (t : ℝ≥0) (htT : sc.T ≤ t) (h_step_25335 : (t : ℝ) ≤ sc.G) (R : ℕ) (h_step_50127 : (R : ℝ) ≤ sc.G ^ 4)
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) (nd : Fin k → AuxNs269)
    (hnd : ∀ i (u : ℤ), nd i = some u → |u| ≤ 2) (c ρ₀ : Fin k → ℝ≥0)
    (hc : ∀ i, (c i : ℝ) + r + ρ₀ i ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Fin k → Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ i α, AuxNs5949 sc.n (g i α)) (hg : ∀ i α m μ, g i α m μ ≤ 1)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q : Fin k → Φ × Fin (r + 1) → ℕ} [∀ i α, NeZero (Q i α)]
    (aux_sym_5417 : ∀ i α, Real.log (Q i α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {Q' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q' α)] (J : ∀ i α, w.AuxNs3805 sc (Q i α) (g i α))
    (hQ : ∀ i α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q i α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α) {o : ℝ}
    (ho : ∀ i, AuxNs5581 (AuxStruct302.smul (c i) (aux_sym_201 Q' (nd i) (ρ₀ i) (zmodNnrealDef_29 (ρ₀ i) (J i)))) (R / t) o) :
    aux_sym_142.auxDef_258 sc (sc.τ / sc.T)
      (aux_sym_5632 hν pt t R fun i => AuxStruct302.smul (c i) (aux_sym_201 Q' (nd i) (ρ₀ i) (zmodNnrealDef_29 (ρ₀ i) (J i))))
      (fun P E => ((k : ℝ≥0) * t)⁻¹ •
        aux_sym_312 (P : ℕ) (Finset.univ.image fun i => AuxNs269.aux_sym_205 (P : ℕ) (some (ν i))) (zmodNnrealDef_27 P sc.n ν nd t c ρ₀ g E)
          (zmodDef_273 (P : ℕ) pt))
      (aux_sym_7357.aux_decl_302 sc 6 + 10 * o) := by
  intro X hX
  obtain ⟨h_step_53896, h_step_6004, -, -, -, -⟩ := AuxNs4733.aux_le_lem_1936 aux_sym_9897
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_step_6475 : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := ho ⟨0, by omega⟩ X hX
    exact dist_nonneg.trans hu
  have aux_sym_10106 : 0 ≤ aux_sym_7357.aux_decl_302 sc 6 := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_27280 : ∀ i, AuxNs207.AuxNs243 (AuxStruct302.smul (c i) (aux_sym_201 Q' (nd i) (ρ₀ i) (zmodNnrealDef_29 (ρ₀ i) (J i))))
      (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T) := fun i =>
    AuxNs4733.of_log_nnreal_lem_15 aux_sym_9897 (nd i) (hnd i) (c i) (ρ₀ i) (hc i) (J i) (hQ i) hQ' (aux_sym_5417 i) hnm
  have h_step_23599 := AuxNs4733.zmod_dist_le_lem_30 aux_sym_9897 hν hk h_step_33949 aux_sym_2202 aux_sym_2965 t htT h_step_25335 R h_step_50127 hΛ _ ho h_step_27280 X hX
  have hρ : ∀ i, (r : ℝ) + ρ₀ i ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro i
    have h1 := hc i
    have h2 := (c i).2
    linarith
  have h_step_45126 := fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) =>
    of_log_nnreal_lem_16 aux_sym_9897 (nd i) (hnd i) (ρ₀ i) (hρ i) (J i) (hst i) (hg i) (hQ i) hQ' (aux_sym_5417 i) hnm X hX
  have aux_sym_3246 := AuxNs26.mem_of_finset_lem_74 sc.ω Finset.univ (fun _ => aux_sym_7357.aux_decl_302 sc 5) _ h_step_45126
  refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω aux_sym_3246 h_step_23599) ?_ ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (k : ℝ) * aux_sym_7357.aux_decl_302 sc 5 ≤ sc.T ^ (1 / 1000 : ℝ) * aux_sym_7357.aux_decl_302 sc 5 :=
      mul_le_mul_of_nonneg_right h_step_33949 (Real.rpow_nonneg aux_sym_4786.le _)
    linarith
  · rintro P - ⟨h4, hinj, h_step_30410⟩ E hE h_step_24901
    have h_step_8918 : ∀ i, dist (w.A.auxDef_6224 P ((aux_sym_201 Q' (nd i) (ρ₀ i) (zmodNnrealDef_29 (ρ₀ i) (J i))).Y X))
        ((w.core P).aux_decl_62 (aux_sym_8110 P sc.n (nnrealDef_5 (ρ₀ i) (g i)) E (nd i))) ≤ aux_sym_7357.aux_decl_302 sc 5 :=
      fun i => h4 i (Finset.mem_univ i) E hE h_step_24901
    set y : Fin k → (w.core P).W'.M.F := fun i => c i • aux_sym_8110 P sc.n (nnrealDef_5 (ρ₀ i) (g i)) E (nd i) with hy
    have aux_sym_5944 : ∀ v, zmodNnrealDef_27 P sc.n ν nd t c ρ₀ g E (AuxNs269.aux_sym_205 (P : ℕ) (some (ν v))) = t • y v := by
      intro v
      have hex : ∃ i, AuxNs269.aux_sym_205 (P : ℕ) (some (ν i)) = AuxNs269.aux_sym_205 (P : ℕ) (some (ν v)) := ⟨v, rfl⟩
      have hch : hex.choose = v := hinj hex.choose_spec
      rw [zmodNnrealDef_27, dif_pos hex, hch, hy, mul_smul]
    have hd : ∀ v, dist (w.A.auxDef_6224 P ((AuxStruct302.smul (c v) (aux_sym_201 Q' (nd v) (ρ₀ v) (zmodNnrealDef_29 (ρ₀ v) (J v)))).Y X))
        ((w.core P).aux_decl_62 (y v)) ≤ sc.T ^ (1 / 1000 : ℝ) * aux_sym_7357.aux_decl_302 sc 5 := by
      intro v
      have h_step_8070 : (c v : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
        have h1 := hc v
        have h2 := (ρ₀ v).2
        have h3 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        linarith
      show dist (w.A.auxDef_6224 P (c v • (aux_sym_201 Q' (nd v) (ρ₀ v) (zmodNnrealDef_29 (ρ₀ v) (J v))).Y X))
        ((w.core P).aux_decl_62 (c v • aux_sym_8110 P sc.n (nnrealDef_5 (ρ₀ v) (g v)) E (nd v))) ≤ _
      rw [aux_sym_4249.aux_sym_279.eq_of_nnreal_lem_449, (w.core P).eq_of_nnreal_lem_250, aux_sym_10020.dist_eq_of_nnreal_lem]
      exact mul_le_mul h_step_8070 (h_step_8918 v) dist_nonneg (Real.rpow_nonneg aux_sym_4786.le _)
    have hsum : ∑ v, dist (w.A.auxDef_6224 P ((AuxStruct302.smul (c v) (aux_sym_201 Q' (nd v) (ρ₀ v) (zmodNnrealDef_29 (ρ₀ v) (J v)))).Y X))
        ((w.core P).aux_decl_62 (y v)) ≤ k * (sc.T ^ (1 / 1000 : ℝ) * aux_sym_7357.aux_decl_302 sc 5) := by
      calc _ ≤ ∑ _v : Fin k, sc.T ^ (1 / 1000 : ℝ) * aux_sym_7357.aux_decl_302 sc 5 := Finset.sum_le_sum fun v _ => hd v
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have aux_sym_2075 : 2 * (∑ v, dist (w.A.auxDef_6224 P ((AuxStruct302.smul (c v) (aux_sym_201 Q' (nd v) (ρ₀ v) (zmodNnrealDef_29 (ρ₀ v) (J v)))).Y X))
        ((w.core P).aux_decl_62 (y v))) / k ≤ 2 * (sc.T ^ (1 / 1000 : ℝ) * aux_sym_7357.aux_decl_302 sc 5) := by
      rw [div_le_iff₀ aux_sym_6142]
      linarith
    have h_step_32704 : 20 / (t : ℝ) ≤ 20 / sc.T := div_le_div_of_nonneg_left (by norm_num) aux_sym_4786 htT
    have h_step_41701 : 20 / sc.T = 20 * (1 / sc.T) := by ring
    have h_step_42554 : 10 / sc.T = 10 * (1 / sc.T) := by ring
    refine le_trans (h_step_30410 y _ aux_sym_5944) ?_
    beta_reduce
    linarith

theorem of_zmod_dist_lem_9 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (hk : 3 ≤ k) (h_step_33949 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {pt : ℤ × ℤ} (aux_sym_2202 : auxDef_4804 ν pt)
    (aux_sym_2965 : (∀ i, (|ν i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|pt.1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|pt.2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (t : ℝ≥0) (htT : sc.T ≤ t) (h_step_25335 : (t : ℝ) ≤ sc.G) (R : ℕ) (h_step_50127 : (R : ℝ) ≤ sc.G ^ 4)
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) (nd : Fin k → AuxNs269)
    (hnd : ∀ i (u : ℤ), nd i = some u → |u| ≤ 2) (c ρ₀ : Fin k → ℝ≥0)
    (hc : ∀ i, (c i : ℝ) + r + ρ₀ i ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Fin k → Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ i α, AuxNs5949 sc.n (g i α)) (hg : ∀ i α m μ, g i α m μ ≤ 1)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q : Fin k → Φ × Fin (r + 1) → ℕ} [∀ i α, NeZero (Q i α)]
    (aux_sym_5417 : ∀ i α, Real.log (Q i α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J : ∀ i α, w.AuxNs3805 sc (Q i α) (g i α)) (q₀ : ℕ) [NeZero q₀]
    (hQ : ∀ i α, 3 ^ r * (r + 1) * (q₀ : ℝ) * sc.T ^ 10 ≤ Q i α) (hq₀ : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q₀)
    {o : ℝ} (h_step_6791 : o ≤ 1 / 100) (ho : ∀ i, AuxNs5581 (AuxStruct302.smul (c i) (aux_sym_201 (fun _ => q₀) (nd i) (ρ₀ i) (zmodNnrealDef_29 (ρ₀ i) (J i)))) (R / t) o)
    (c' : ℝ≥0) (hc' : (c' : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {a' : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst' : ∀ α, AuxNs5949 sc.n (a' α)) (ha' : ∀ α m μ, a' α m μ ≤ 1) (J' : ∀ α, w.AuxNs3805 sc q₀ (a' α)) (δ₀ : ℝ)
    (h_step_23817 : sc.ω.AuxNs6603 (1 / 8) fun P => ∀ E : aux_sym_1797 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 E →
      dist (((((k : ℝ≥0) * t)⁻¹ •
        aux_sym_312 (P : ℕ) (Finset.univ.image fun i => AuxNs269.aux_sym_205 (P : ℕ) (some (ν i))) (zmodNnrealDef_27 P sc.n ν nd t c ρ₀ g E)
          (zmodDef_273 (P : ℕ) pt)) : (w.core P).W'.M.F)) (c' • aux_sym_8110 P sc.n (fun φ l => a' (φ, l)) E (some 0)) ≤ δ₀) :
    aux_sym_7087 (aux_sym_5632 hν pt t R fun i => AuxStruct302.smul (c i) (aux_sym_201 (fun _ => q₀) (nd i) (ρ₀ i) (zmodNnrealDef_29 (ρ₀ i) (J i))))
      (AuxStruct302.smul c' (AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302)) (δ₀ + aux_sym_7357.aux_decl_302 sc 7 + 50 * o) := by
  intro X hX
  obtain ⟨-, -, h_step_40069, h_step_16774, h_step_6786, h_step_26524⟩ := AuxNs4733.aux_le_lem_1936 aux_sym_9897
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_6142 : 0 < k := by omega
  have h_step_6475 : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := ho ⟨0, aux_sym_6142⟩ X hX
    exact dist_nonneg.trans hu
  have h7 : 0 ≤ aux_sym_7357.aux_decl_302 sc 7 := Real.rpow_nonneg aux_sym_4786.le _
  have aux_sym_10106 : 0 ≤ aux_sym_7357.aux_decl_302 sc 6 := Real.rpow_nonneg aux_sym_4786.le _
  have hlq : ∀ _ : Φ × Fin (r + 1), Real.log q₀ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro α
    have aux_sym_1386 : (1 : ℝ) ≤ q₀ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₀)
    have a1 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have a2 : (1 : ℝ) ≤ r + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have a3 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith [sc.aux_sym_5686])
    have hfac : (1 : ℝ) ≤ 3 ^ r * (r + 1) * sc.T ^ 10 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a2) a3
    have hle : (q₀ : ℝ) ≤ Q ⟨0, aux_sym_6142⟩ α := by
      have h1 := hQ ⟨0, aux_sym_6142⟩ α
      nlinarith [mul_le_mul_of_nonneg_left hfac (by linarith : (0 : ℝ) ≤ q₀)]
    exact (Real.log_le_log (by linarith) hle).trans (aux_sym_5417 ⟨0, aux_sym_6142⟩ α)
  have hS := nnreal_finset_of_log_lem (Q' := fun _ => q₀) aux_sym_9897 hν hk h_step_33949 aux_sym_2202 aux_sym_2965 t htT h_step_25335 R h_step_50127 hΛ nd hnd c ρ₀ hc hst hg
    hnm aux_sym_5417 J (fun i α _ => hQ i α) (fun _ => hq₀) ho
  obtain ⟨hTS, hTR⟩ := AuxNs4733.of_log_nnreal_lem_2 aux_sym_9897 q₀ c' hc' hst' ha' J' hnm hq₀ hlq
  have h_step_27280 := fun i => AuxNs4733.of_log_nnreal_lem_15 (Q' := fun _ => q₀) aux_sym_9897 (nd i) (hnd i) (c i) (ρ₀ i) (hc i) (J i)
    (fun α _ => hQ i α) (fun _ => hq₀) (aux_sym_5417 i) hnm
  have aux_sym_8794 := AuxNs4733.of_nnreal_lem_438 aux_sym_9897 hν hk h_step_33949 aux_sym_2202 aux_sym_2965 t htT h_step_25335 R h_step_50127 _ ho h_step_27280
  have hτ : 0 < sc.τ / sc.T := div_pos sc.aux_sym_3445 aux_sym_4786
  have h_step_52148 : sc.τ / sc.T ≤ sc.τ := div_le_self sc.aux_sym_3445.le (by linarith [sc.aux_sym_5686])
  have hq : ∀ _ : Φ × Fin (r + 1), 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * q₀ := by
    intro _
    rw [div_mul_eq_mul_div, le_div_iff₀ aux_sym_4786]
    linarith
  have hε : aux_sym_7357.aux_decl_302 sc 6 + 10 * o + aux_sym_7357.aux_decl_302 sc 6 ≤ 1 / 2 := by linarith
  have hN := AuxNs4733.of_zmod_dist_lem_11 aux_sym_9897 hΛ hτ h_step_52148 hnm hq hlq aux_sym_8794 hTR hε hS hTS h_step_23817
  refine (hN X hX).trans ?_
  have h_step_41701 : 20 / sc.T = 20 * (1 / sc.T) := by ring
  linarith

end aux_sym_10207.aux_sym_86
