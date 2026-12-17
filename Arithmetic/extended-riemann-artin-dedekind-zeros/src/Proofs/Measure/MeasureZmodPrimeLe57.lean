module
public import Proofs.Measure.MeasurableMeasureIntegrable147
public import Proofs.Metric.ZmodPrimeDistLe12
public import Proofs.Measure.MeasureZmodPrime102
public import Proofs.Measure.MeasurableMeasureIntegral104
public import Proofs.Metric.ZmodPrimeDistEqZero
public import Proofs.Measure.MeasureFilterDistLe15
public import Proofs.Measure.MeasureZmodPrimeEq51

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3369

open aux_sym_9833 aux_sym_9833.Cone aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_10207.AuxNs124 aux_sym_10207.aux_sym_5838 aux_sym_9833.ZmodPrimeNs6

variable {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ]

open Classical in
theorem card_le_of_finset_lem_66 (w : aux_sym_9833.AuxNs1686) (e : aux_sym_6449 Pl h_step_43816 σ) (st : σ → ℕ → ℝ → ℝ≥0) (n : ℕ)
    (hst : ∀ α, AuxNs5949 n (st α)) (h_step_46747 : nnrealDef_121 e st) (hle : ∀ α j μ, st α j μ ≤ 1)
    {lo hi Lp : ℝ} (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hlo : 1 ≤ lo) (hlh : lo ≤ hi)
    (hhi : hi ≤ 19 / 10 * lo) (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ ∧ μ < Lp)
    (P : Nat.Primes) [Fact (P : ℕ).Prime] (h_step_7542 : 7 ≤ (P : ℕ)) (hLp : Lp ≤ P)
    (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (hE : AuxNs2909 fun o α => E α o)
    {k : ℕ} (ν : Fin k → ℤ) (hinj : Function.Injective fun v => ((ν v : ℤ) : ZMod (P : ℕ)))
    (σ' : ℝ≥0) (h_step_41347 : (σ' : ℝ) ≤ lo)
    (aux_sym_9032 : Fin k → (w.A.res P).M.F) {t δ₁ aux_sym_2934 : ℝ} (ht : 0 ≤ t)
    (hxr : ∀ v, ∃ aux_sym_538 : (w.core P).W'.M.F, AuxNs3134 aux_sym_538 ∧
      dist (aux_sym_9032 v) ((w.core P).aux_decl_62 (aux_sym_4518 Finset.univ (Sum.elim
        (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ aux_sym_538)) ≤ t)
    (hnx : ∀ v, aux_sym_2804 (aux_sym_9032 v) ≤ aux_sym_2934) (s : ℤ) (yr : (w.A.res P).M.F)
    (hyr : dist yr ((w.core P).aux_decl_62 (aux_sym_4518 Finset.univ (Sum.elim
        (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          (((s : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤ t)
    (aux_sym_3459 : Fin k → (w.A.res P).M.F) (hzr : ∀ v, dist (aux_sym_3459 v) (σ' • aux_sym_9032 v) ≤ δ₁)
    (hp : 16 * (n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ))
    (hsize : 8 * √(n : ℝ) * (k * (σ' * (aux_sym_2934 + t))) ≤ (P : ℕ)) :
    ∀ z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F, (∀ v, z (auxDef_5004 P ν v) = aux_sym_3459 v) →
      k * σ' * nnrealSumDef_5 n st - nnrealSumDef_3 e n st - 2 * Fintype.card Pl -
          (k * (δ₁ + σ' * t) * aux_sym_2804 yr + t * (k * (σ' * (aux_sym_2934 + t)))) ≤
        aux_sym_6129 (aux_sym_10283 (P : ℕ) (Finset.univ.image (auxDef_5004 P ν)) z ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) yr := by
  intro z hz
  choose aux_sym_538 h_step_8547 hd using hxr
  set aux_sym_9070 : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F := fun x => aux_sym_4518 Finset.univ (Sum.elim
    (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) x)
    (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) with hBt
  set C : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with hC
  let zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F := fun x =>
    if h : ∃ v, (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = x then σ' • (aux_sym_9070 x ⊞₂ aux_sym_538 h.choose) else 0
  have aux_sym_1439 : ∀ v, zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) =
      σ' • (aux_sym_9070 (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ aux_sym_538 v) := by
    intro v
    have h : ∃ v', (((ν v' : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) =
        (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) := ⟨v, rfl⟩
    have aux_sym_6589 : h.choose = v := hinj (OnePoint.coe_injective h.choose_spec)
    simp only [zc, dif_pos h, aux_sym_6589]
  have h_step_4069 : ∀ α, AuxNs2909 (E α) := fun α =>
    hE.comp (aux_lem_30302 (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) α) fun x => ⟨fun _ => x, rfl⟩)
  have aux_sym_8036 : ∀ π, e.up π ≠ e.lo π := by
    intro π h
    have := e.injective h
    simp at this
  have h_step_19262 : ∀ π, AuxNs2909 (aux_sym_352 (E (e.up π)) (E (e.lo π))) := by
    intro π
    refine hE.comp (aux_lem_30302 ((Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) (e.up π)).prod
      (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) (e.lo π))) fun x => ?_)
    refine ⟨fun α => if α = e.up π then x.1 else x.2, ?_⟩
    simp [(aux_sym_8036 π).symm]
  have h_step_21401 : ∀ v, zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = aux_sym_4518 Finset.univ (Sum.elim
        (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) n (σ' • st (e.up π)) (σ' • st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) n (σ' • st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ σ' • aux_sym_538 v := by
    intro v
    rw [aux_sym_1439 v, aux_sym_10020.aux_sym_7451, hBt, aux_sym_4249.aux_sym_1256.aux_sym_670]
    congr 2
    funext j
    rcases j with π | i
    · exact (aux_sym_9833.Cone.AuxStruct209.eq_of_zmod_nnreal_lem_53 (w.sys P h_step_7542) (hst _) (hst _) σ' (h_step_19262 π) _).symm
    · exact (aux_lem_17964 (w.sys P h_step_7542) (hst _) σ' (h_step_4069 _)).symm
  have hIP : ∀ v, AuxNs3134 (σ' • aux_sym_538 v) := by
    intro v
    obtain ⟨I, hI⟩ := h_step_8547 v
    exact ⟨I, AuxNs5947.of_nnreal_lem_478 hI σ'⟩
  have aux_sym_10268 : ∀ v, aux_sym_2804 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ≤ σ' * (aux_sym_2934 + t) := by
    intro v
    rw [aux_sym_1439 v, aux_sym_10020.aux_eq_lem_14871]
    have h1 := AuxNs423.dist_le_lem_234 ((w.core P).aux_decl_62
      (aux_sym_9070 (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ aux_sym_538 v)) (aux_sym_9032 v)
    rw [((w.core P).aux_eq_lem_14581 (aux_sym_9070 (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ aux_sym_538 v)
      (aux_sym_9070 (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ aux_sym_538 v)).2, dist_comm] at h1
    have h2 : aux_sym_2804 (aux_sym_9070 (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ aux_sym_538 v) ≤ aux_sym_2934 + t := by
      have := hd v
      linarith [hnx v]
    exact mul_le_mul_of_nonneg_left h2 σ'.2
  have hsum : ∑ x ∈ C, aux_sym_2804 (zc x) ≤ k * (σ' * (aux_sym_2934 + t)) := by
    rw [hC, Finset.sum_image (fun a _ b _ h => hinj (OnePoint.coe_injective h))]
    calc ∑ v, aux_sym_2804 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        ≤ ∑ _v : Fin k, (σ' : ℝ) * (aux_sym_2934 + t) := Finset.sum_le_sum fun v _ => aux_sym_10268 v
      _ = k * (σ' * (aux_sym_2934 + t)) := by simp
  have h_step_7629 : 8 * √(n : ℝ) * aux_sym_2804 (aux_sym_312 (P : ℕ) C zc (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ≤ (P : ℕ) := by
    refine le_trans ?_ hsize
    exact mul_le_mul_of_nonneg_left ((sum_le_of_zmod_prime_lem_2 C zc _).trans hsum) (by positivity)
  have key := zmod_finset_le_of_prime_lem w e st n hst h_step_46747 hle hsupp hlo hlh hhi hs1 P h_step_7542 hLp E hE ν hinj σ' h_step_41347 zc
    (fun v => ⟨σ' • aux_sym_538 v, hIP v, h_step_21401 v⟩) s hp h_step_7629
  set δ : ℝ := max (δ₁ + σ' * t) 0 with h_step_52427
  have aux_sym_6035 : 0 ≤ δ := le_max_right _ _
  have h_step_43703 : ∀ v, dist (z (auxDef_5004 P ν v)) ((w.core P).aux_decl_62 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ≤ δ := by
    intro v
    rw [hz v, aux_sym_1439 v, Core.eq_of_nnreal_lem_250]
    refine le_trans ?_ (le_max_left _ _)
    calc dist (aux_sym_3459 v) (σ' • (w.core P).aux_decl_62 (aux_sym_9070 (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ aux_sym_538 v))
        ≤ dist (aux_sym_3459 v) (σ' • aux_sym_9032 v) + dist (σ' • aux_sym_9032 v)
            (σ' • (w.core P).aux_decl_62 (aux_sym_9070 (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ aux_sym_538 v)) :=
          dist_triangle _ _ _
      _ ≤ δ₁ + σ' * t := by
          rw [aux_sym_10020.dist_eq_of_nnreal_lem]
          exact add_le_add (hzr v) (mul_le_mul_of_nonneg_left (hd v) σ'.2)
  have h_step_7688 := zmod_finset_le_of_prime_lem_3 w P ν s zc _ key z aux_sym_6035 h_step_43703 yr hyr
  have h_step_21612 : (k : ℝ) * δ * aux_sym_2804 yr ≤ k * (δ₁ + σ' * t) * aux_sym_2804 yr := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · have h0 : 0 ≤ δ₁ := dist_nonneg.trans (hzr ⟨0, hk⟩)
      rw [h_step_52427, max_eq_left (by positivity)]
  have ht' : t * ∑ x ∈ C, aux_sym_2804 (zc x) ≤ t * (k * (σ' * (aux_sym_2934 + t))) := mul_le_mul_of_nonneg_left hsum ht
  linarith

end aux_sym_10207.AuxNs3369
