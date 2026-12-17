module
public import Proofs.Integration.IntegralGaloisNumberField4
public import Proofs.Galois.GaloisNumberFieldMatrix46
import Proofs.Galois.GaloisNumberFieldAlgHomEq26
import Proofs.Measure.MeasureIntegralGalois17
import Proofs.Measure.MeasureGaloisNumberFieldLe405
import Proofs.ZMod.ZmodPrimeExp5
import Proofs.Metric.ZmodPrimeDistNe4
import Proofs.Measure.MeasureIntegrableGalois3
import Proofs.Metric.ZmodPrimeDistEqZero2
import Proofs.Measure.MeasureZmodNnrealEq11
import Proofs.Galois.GaloisNumberFieldMatrixLe25

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs615
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : AuxNs1686 L} {ω : AuxNs26} {n : ℕ} {T aux_sym_1872 h_step_47293 τ h_step_25573 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {aux_sym_5829 : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → 𝓞 L}
  {cN : Fin k → ℤ} {D : aux_sym_10033.AuxStruct29 w.W.M k}

open Classical in
theorem card_option_le_of_zmod_lem_3 (hI : AlgHomZmodDistStruct w ω n T aux_sym_1872 h_step_47293 τ h_step_25573 ε e₁ R B j aux_sym_5829 b k V cN D) (h3 : 3 * τ ≤ h_step_25573)
    {P : Nat.Primes} (h_step_32314 : P ∈ ω.S) (h_step_41180 : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n))
    (h_step_29080 : w.algHomZmodDef_5 P n τ h_step_41180 V) (hinj : Function.Injective fun v => (cN v : ZMod (P : ℕ)))
    (h_step_32744 : ∀ v, dist (w.aux_sym_27 P (D.z v)) (w.aux_sym_345.aux_decl_413 P n b
      (zmodDef_11 h_step_41180 (none, aux_sym_5829) (some (.inr j), aux_sym_5829) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (u : 𝓞 L) (hu : ∀ v, w.aux_sym_3555 P 1 (aux_sym_5829 • u - ((cN v : ℤ) : 𝓞 L)) ≠ 0)
    {t : ℝ} (aux_sym_799 : 1 ≤ t) (ht : t ≤ aux_sym_1872) {Θ : Type} [Fintype Θ] (Z : aux_sym_1797 → Θ) (aux_sym_5944 : AuxNs2909 Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : aux_sym_297 (fun o => κ (Z o) ≠ V none o + u * V (some (.inr j)) o) ≤ h_step_25573 / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (h_step_14430 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, auxDef_10189 (V (some γ)) Z)
    (E₁ : w.AuxNs4061 (k + 1)) (h_step_45448 : ∀ v : Fin k, E₁.aux_sym_9587 v.castSucc = auxDef_653 ((cN v : ℤ) : 𝓞 L))
    (h_step_47022 : E₁.aux_sym_9587 (Fin.last k) = auxDef_653 (aux_sym_5829 • u)) (h_step_54455 : ∀ v : Fin k, E₁.z v.castSucc = D.z v)
    (hy : dist (w.aux_sym_27 P (E₁.z (Fin.last k))) (t.toNNReal • aux_sym_9505 (w.A.res P) Z) ≤ 3)
    (aux_sym_8976 : ∀ hP : P ∈ w.aux_sym_5458, ∀ nd : Fin (k + 1) → OnePoint (aux_sym_7243 P), Function.Injective nd →
      (∀ v, matrixRingHomDef_4 (w.ι P hP) (E₁.aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0) → ∀ (z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.aux_sym_27 P (E₁.z v)) → ∀ (s : OnePoint (aux_sym_7243 P)) (p : L × L), p ≠ 0 →
        aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ aux_sym_2804 ((E₁.h w.W.mass).aux_sym_347 p) ^ 2 + 1) :
    2 * k * integralAlgHomNnrealDef n b j aux_sym_5829 A₀ t - aux_sym_6032 aux_sym_1872 T h_step_25573 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      aux_sym_2804 ((E₁.h w.W.mass).aux_sym_347 (0, 1)) ^ 2 - aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 : 7 ≤ (P : ℕ) := ω.aux_sym_9979 P h_step_32314
  have hP : P ∈ w.aux_sym_5458 := hI.hω (Finset.mem_coe.2 h_step_32314)
  have hk := hI.hk
  have hT := hI.hT
  have aux_sym_6142 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_31128 := hI.hτ
  have aux_sym_8195 := hI.aux_sym_8195
  have h_step_19939 : 0 ≤ aux_sym_1872 := by linarith only [hI.aux_sym_4053]
  have aux_sym_4786 : 0 ≤ T := by linarith only [hT]
  have h_step_29086 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    have : 0 < Fintype.card (Option (σ₀ ⊕ σ₁)) := Fintype.card_pos
    exact_mod_cast this
  have h_step_49033 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    have h1 : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
      rw [← Nat.card_eq_fintype_card]
      exact IsGalois.card_aut_eq_finrank ℚ L
    rw [h1, Module.finrank_eq_card_basis w.b]
  have h_step_51065 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    rw [Fintype.card_prod]
    push_cast
    rw [h_step_49033, mul_comm]
    exact hI.hcard
  have h_step_2530 : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) :=
    fun α m μ h => ⟨(hI.hsupp α m μ h).1, lt_of_lt_of_le (hI.hsupp α m μ h).2 (hI.aux_sym_9839 P h_step_32314)⟩
  have he₀ : 0 ≤ e₁ := le_trans dist_nonneg (h_step_32744 ⟨0, by omega⟩)
  obtain ⟨κ', hκ'⟩ : ∃ κ' : σ₀ ⊕ σ₁ → Θ → 𝓞 L, ∀ γ ∈ A₀, ∀ o, V (some γ) o = κ' γ (Z o) :=
    ⟨fun γ θ => if h : ∃ o, Z o = θ then V (some γ) h.choose else 0, fun γ hγ o => by
      have h : ∃ o', Z o' = Z o := ⟨o, rfl⟩
      simp only [dif_pos h]
      exact hA γ hγ _ _ h.choose_spec.symm⟩
  obtain ⟨s, hs, E', h_step_21106, -, -, h_step_18080, h_step_49374, h_step_53461, h_step_37854⟩ :=
    alg_hom_zmod_le_of_nnreal_lem_5 w hP h7 n j aux_sym_5829 b hI.heq hI.hb V h_step_41180 h_step_29080 u Z κ (τ' := h_step_25573 / 3) hκ A₀ κ' hκ'
  obtain ⟨aux_sym_1581, h_step_29068, h_step_51270⟩ : ∃ aux_sym_1581 : ℤ, ((aux_sym_1581 : ℤ) : ZMod ((P : ℕ) ^ 1)) = w.aux_sym_3555 P 1 (aux_sym_5829 • u) ∧
      aux_sym_297 (fun o => zmodOptionDef_4 E' ((none : Option (σ₀ ⊕ σ₁)), aux_sym_5829) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), aux_sym_5829)
        (some aux_sym_1581) o ≠ w.aux_sym_3555 P n (aux_sym_5829 • κ (Z o))) ≤ 2 * τ + h_step_25573 / 3 := by
    rcases Nat.eq_zero_or_pos n with aux_sym_1930 | hn1
    · subst aux_sym_1930
      refine ⟨((w.aux_sym_3555 P 1 (aux_sym_5829 • u)).val : ℤ), ?_, ?_⟩
      · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      · have hsub : Subsingleton (ZMod ((P : ℕ) ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero _)
        have hz : ∀ o, ¬ (zmodOptionDef_4 E' ((none : Option (σ₀ ⊕ σ₁)), aux_sym_5829) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), aux_sym_5829)
            (some (((w.aux_sym_3555 P 1 (aux_sym_5829 • u)).val : ℕ) : ℤ)) o ≠ w.aux_sym_3555 P 0 (aux_sym_5829 • κ (Z o))) :=
          fun o h => h (Subsingleton.elim _ _)
        have h0 : aux_sym_297 (fun o => zmodOptionDef_4 E' ((none : Option (σ₀ ⊕ σ₁)), aux_sym_5829)
            ((some (.inr j) : Option (σ₀ ⊕ σ₁)), aux_sym_5829) (some (((w.aux_sym_3555 P 1 (aux_sym_5829 • u)).val : ℕ) : ℤ)) o ≠
              w.aux_sym_3555 P 0 (aux_sym_5829 • κ (Z o))) = 0 := by
          unfold aux_sym_297
          simp only [hz, Set.setOf_false, MeasureTheory.measureReal_empty]
        rw [h0]
        linarith only [h_step_31128, aux_sym_8195]
    · refine ⟨s, ?_, h_step_49374⟩
      rw [← w.zmod_eq_lem_179 hP (j := 1) (n := n) hn1 (aux_sym_5829 • u), ← hs, map_intCast]
  have aux_sym_4750 : ∀ v, ((aux_sym_1581 : ℤ) : ZMod (P : ℕ)) ≠ ((cN v : ℤ) : ZMod (P : ℕ)) := by
    intro v h
    apply hu v
    rw [map_sub, ← h_step_29068, w.zmod_eq_lem_22 hP 1 (cN v), ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, pow_one]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (aux_sym_1581 - cN v) (P : ℕ)).1 (by push_cast; rw [h, sub_self])
  set aux_sym_10849 : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with h_step_3918
  have h_step_21209 : Function.Injective fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a a' h => hinj (OnePoint.coe_injective h)
  have hNcard : aux_sym_10849.card = k := by
    rw [h_step_3918, Finset.card_image_of_injective _ h_step_21209]
    simp
  have h_step_45899 : (OnePoint.infty : OnePoint (ZMod (P : ℕ))) ∉ aux_sym_10849 := by simp [h_step_3918]
  have h_step_405 : zmodOptionDef_3 (P : ℕ) (some aux_sym_1581) = ((aux_sym_1581 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) := rfl
  have h_step_16138 : ∀ v, ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ≠ zmodOptionDef_3 (P : ℕ) (some aux_sym_1581) := by
    intro v h
    rw [h_step_405] at h
    exact aux_sym_4750 v (OnePoint.coe_injective h).symm
  have h_step_15667 : zmodOptionDef_3 (P : ℕ) (some aux_sym_1581) ∉ aux_sym_10849 := by
    rw [h_step_3918, Finset.mem_image]
    rintro ⟨v, -, h⟩
    exact h_step_16138 v h
  have h_step_2835 : ((none : Option (σ₀ ⊕ σ₁)), aux_sym_5829) ∉ algHomFinsetOptionDef_2 A₀ aux_sym_5829 := by simp [algHomFinsetOptionDef_2]
  have h_step_28200 : ((some (.inr j) : Option (σ₀ ⊕ σ₁)), aux_sym_5829) ∉ algHomFinsetOptionDef_2 A₀ aux_sym_5829 := by simp [algHomFinsetOptionDef_2, h_step_14430]
  have h_step_28246 : 2 * τ + h_step_25573 / 3 ≤ h_step_25573 := by linarith only [h3]
  have h_step_51673 : ∀ α ∈ algHomFinsetOptionDef_2 A₀ aux_sym_5829, aux_sym_297 (fun o => E' α o ≠ (fun (α : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) θ =>
      α.1.elim (w.aux_sym_3555 P n (α.2 • κ θ)) fun γ => w.aux_sym_3555 P n (α.2 • κ' γ θ)) α (Z o)) ≤ h_step_25573 := by
    rintro ⟨h_step_17806, h_step_17987⟩ hα
    simp only [algHomFinsetOptionDef_2, Finset.mem_union, Finset.mem_product, Finset.mem_image, Finset.mem_univ, and_true,
      Finset.mem_filter, true_and, Prod.mk.injEq] at hα
    rcases hα with ⟨γ, hγ, rfl⟩ | ⟨τ'', h_step_45830, rfl, rfl⟩
    · exact (h_step_37854 γ hγ h_step_17987).trans aux_sym_8195
    · exact (h_step_53461 τ'' h_step_45830).trans h_step_28246
  obtain ⟨hcong, hnorm, -, -⟩ := of_zmod_log_lem_17 (w.sys P h7) b aux_sym_10849 (i := ((none : Option (σ₀ ⊕ σ₁)), aux_sym_5829))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), aux_sym_5829)) w.aux_sym_545 (by linarith only [hT]) (hI.hn P h_step_32314)
    (by simp) h_step_51065 hI.hb hI.aux_sym_6184 h_step_2530 hI.hint h_step_45899 (by rw [hNcard]; exact hk)
    (by rw [hNcard]; exact hI.aux_sym_3898) (by linarith only [hI.aux_sym_4053]) E' h_step_21106
  set x := zmodNnrealDef_33 (w.sys P h7) n b E' ((none : Option (σ₀ ⊕ σ₁)), aux_sym_5829)
    ((some (.inr j) : Option (σ₀ ⊕ σ₁)), aux_sym_5829) with h_step_5469
  have h_step_30533 := of_zmod_exp_lem (w.sys P h7) b aux_sym_10849 (i := ((none : Option (σ₀ ⊕ σ₁)), aux_sym_5829))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), aux_sym_5829)) w.aux_sym_545 (by linarith only [hT]) (hI.hn P h_step_32314) (by simp) h_step_51065
    hI.hb hI.aux_sym_6184 h_step_2530 hI.hint h_step_45899 (by rw [hNcard]; exact hk) (by rw [hNcard]; exact hI.aux_sym_3898)
    (le_trans h_step_31128 aux_sym_8195) hI.aux_sym_959 E' h_step_21106 (some aux_sym_1581) h_step_15667 Z aux_sym_5944 hΘ (algHomFinsetOptionDef_2 A₀ aux_sym_5829) h_step_2835 h_step_28200
    (fun θ => w.aux_sym_3555 P n (aux_sym_5829 • κ θ)) (fun α θ => α.1.elim (w.aux_sym_3555 P n (α.2 • κ θ)) fun γ => w.aux_sym_3555 P n (α.2 • κ' γ θ))
    (h_step_51270.trans h_step_28246) h_step_51673 t.toNNReal (by rw [Real.coe_toNNReal _ (by linarith only [aux_sym_799])]; exact ht)
  have aux_sym_9138 := h_step_30533 OnePoint.infty
  rw [hNcard, eq_of_alg_hom_prime_lem w.aux_sym_545 b j aux_sym_5829 hI.hb h_step_2530 hI.heq (fun m μ => (hI.hint m μ).1) A₀
    (by linarith only [aux_sym_799] : (0 : ℝ) ≤ t)] at aux_sym_9138
  have hx0 : aux_sym_2804 (x 0) ≤ aux_sym_1872 * T := by
    have hF : (fun o α => zmodDef_11 E' ((none : Option (σ₀ ⊕ σ₁)), aux_sym_5829)
        ((some (.inr j) : Option (σ₀ ⊕ σ₁)), aux_sym_5829) (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) α o) =
        fun o α => E' α o := by
      funext o α
      simp [zmodDef_11]
    have h1 := Cone.log_card_le_of_nnreal_lem_3 (w.sys P h7) hI.hb (ϱ := aux_sym_1872.toNNReal) (F := fun o α => E' α o)
      (fun α μ _ => (Real.le_toNNReal_iff_coe_le h_step_19939).2 (hI.aux_sym_6184 α 0 μ)) h_step_21106
    have h_step_54125 : x 0 = Cone.aux_decl_413 (w.sys P h7) n b fun o α => E' α o := by
      rw [h_step_5469, zmodNnrealDef_33, hF]
    rw [h_step_54125]
    refine h1.trans ?_
    rw [Real.coe_toNNReal _ h_step_19939]
    refine mul_le_mul_of_nonneg_left ?_ h_step_19939
    have h_step_660 : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    calc √((Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) * n * Real.log ((P : ℕ) : ℝ)) ≤ √(T * T) := by
          apply Real.sqrt_le_sqrt
          rw [mul_assoc]
          exact mul_le_mul h_step_51065 (hI.hn P h_step_32314) h_step_660 aux_sym_4786
      _ = T := Real.sqrt_mul_self aux_sym_4786
  have hxs : ∀ s, aux_sym_2804 (x s) ≤ aux_sym_1872 * T := by
    intro s
    have e : aux_sym_2804 (x s) = aux_sym_2804 (x 0) :=
      (pow_left_inj₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero).1 (by rw [hnorm s, hnorm 0])
    rw [e]
    exact hx0
  have h_step_26578 : ∀ u, aux_sym_2804 (auxDef_1360 x u) ≤ aux_sym_1872 * T := by
    intro u
    induction u using OnePoint.rec with
    | infty => simp only [auxDef_1360, OnePoint.elim_infty]; rw [aux_sym_2804, dist_self]; positivity
    | coe a => exact hxs _
  let ρ : OnePoint (ZMod (P : ℕ)) ↪ OnePoint (aux_sym_7243 P) := aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)
  let nd : Fin k → OnePoint (aux_sym_7243 P) := fun v => ρ ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
  let h_step_55917 : Fin (k + 1) → OnePoint (aux_sym_7243 P) := fun v => Fin.lastCases (ρ (zmodOptionDef_3 (P : ℕ) (some aux_sym_1581))) nd v
  have hnd : Function.Injective nd := ρ.injective.comp h_step_21209
  have h_step_12245 : ∀ v, nd v ≠ ρ (zmodOptionDef_3 (P : ℕ) (some aux_sym_1581)) := fun v h => h_step_16138 v (ρ.injective h)
  have h_step_7361 : Function.Injective h_step_55917 := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' => simp only [h_step_55917, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h.symm (h_step_12245 u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last => simp only [h_step_55917, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h (h_step_12245 u)
      | cast u' => simp only [h_step_55917, Fin.lastCases_castSucc] at h; rw [hnd h]
  have hN : Finset.univ.image nd = aux_sym_10849.map ρ := by
    rw [h_step_3918, Finset.map_eq_image, Finset.image_image]
    rfl
  have h_step_55487 : Finset.univ.image h_step_55917 = (insert (zmodOptionDef_3 (P : ℕ) (some aux_sym_1581)) aux_sym_10849).map ρ := by
    rw [Finset.map_insert, ← hN]
    ext r
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ', h_step_55917,
      Fin.lastCases_castSucc, Fin.lastCases_last]
    tauto
  have h_step_49161 : ∀ c : ℤ, matrixRingHomDef_4 (w.ι P hP) (auxDef_653 ((c : ℤ) : 𝓞 L))
      (aux_sym_10033.aux_sym_283 (ρ ((c : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) = 0 := by
    intro c
    simp [ρ, aux_sym_4249.aux_sym_1256.aux_sym_138, matrixRingHomDef_4, aux_sym_10033.aux_sym_283, auxDef_653]
  have hPK : ((P : ℕ) : aux_sym_7243 P) = 0 := by
    rw [← map_natCast (algebraMap (ZMod (P : ℕ)) (aux_sym_7243 P)), ZMod.natCast_self, map_zero]
  have hι : w.ι P hP (aux_sym_5829 • u) = ((aux_sym_1581 : ℤ) : aux_sym_7243 P) := by
    rw [w.fld_2554 P hP, ← w.aux_lem_6856 hP 1 (aux_sym_5829 • u), ← h_step_29068, ← Int.cast_natCast, ZMod.val_intCast, Int.emod_def]
    push_cast
    simp [hPK]
  have h_step_22203 : matrixRingHomDef_4 (w.ι P hP) (auxDef_653 (aux_sym_5829 • u)) (aux_sym_10033.aux_sym_283 (ρ (zmodOptionDef_3 (P : ℕ) (some aux_sym_1581)))) = 0 := by
    simp [ρ, aux_sym_4249.aux_sym_1256.aux_sym_138, matrixRingHomDef_4, aux_sym_10033.aux_sym_283, auxDef_653, zmodOptionDef_3, hι]
  set aux_sym_9728 := GaloisNumberFieldNs28.matrixFinsetSumDef_3 w cN D hI.hg hI.hfin (by omega) with h_step_45981
  have h_step_5066 : ∀ v, matrixRingHomDef_4 (w.ι P hP) (aux_sym_9728.aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0 := fun v => h_step_49161 (cN v)
  have h_step_19238 : ∀ v, matrixRingHomDef_4 (w.ι P hP) (E₁.aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (h_step_55917 v)) = 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => rw [h_step_47022]; simp only [h_step_55917, Fin.lastCases_last]; exact h_step_22203
    | cast v => rw [h_step_45448 v]; simp only [h_step_55917, Fin.lastCases_castSucc]; exact h_step_49161 (cN v)
  let aux_sym_6809 : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F := Function.extend nd (fun v => w.aux_sym_27 P (D.z v)) 0
  have h_step_11302 : ∀ v, aux_sym_6809 (nd v) = w.aux_sym_27 P (aux_sym_9728.z v) := fun v => hnd.extend_apply _ _ _
  let h_step_6189 : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F := Function.extend h_step_55917 (fun v => w.aux_sym_27 P (E₁.z v)) 0
  have h_step_18620 : ∀ v, h_step_6189 (h_step_55917 v) = w.aux_sym_27 P (E₁.z v) := fun v => h_step_7361.extend_apply _ _ _
  have h_step_37402 : aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 ≤ aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) aux_sym_6809 (ρ OnePoint.infty)) ^ 2 :=
    (finset_ne_zero_lem_10 w ω hI.hω aux_sym_9728).1 P hP nd hnd h_step_5066 aux_sym_6809 h_step_11302 (ρ OnePoint.infty) (0, 1) (by simp)
  have h_step_10793 := aux_sym_8976 hP h_step_55917 h_step_7361 h_step_19238 h_step_6189 h_step_18620 (ρ OnePoint.infty) (0, 1) (by simp)
  set F₁ := t.toNNReal • aux_sym_9505 (w.core P).W' Z with h_step_32376
  let aux_sym_7538 : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F := fun r => (w.core P).aux_decl_62 (auxDef_1360 x (Function.invFun ρ r))
  let h_step_36661 : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F := fun r =>
    (w.core P).aux_decl_62 (Function.update (auxDef_1360 x) (zmodOptionDef_3 (P : ℕ) (some aux_sym_1581)) F₁ (Function.invFun ρ r))
  have h_step_9301 : ∀ v, aux_sym_7538 (nd v) = (w.core P).aux_decl_62 (x (cN v)) := by
    intro v
    simp only [aux_sym_7538, nd]
    rw [Function.leftInverse_invFun ρ.injective]
    show (w.core P).aux_decl_62 (x (((cN v : ZMod (P : ℕ)).val : ℕ) : ℤ)) = _
    rw [hcong _ (cN v) ((ZMod.intCast_eq_intCast_iff _ _ _).1 (by simp))]
  have h_step_55146 : ∀ v, dist (w.aux_sym_27 P (D.z v)) (aux_sym_7538 (nd v)) ≤ e₁ := by
    intro v
    have e : (w.core P).aux_decl_62 (x (cN v)) = w.aux_sym_345.aux_decl_413 P n b (zmodDef_11 E' ((none : Option (σ₀ ⊕ σ₁)), aux_sym_5829)
        ((some (.inr j) : Option (σ₀ ⊕ σ₁)), aux_sym_5829) (cN v : ZMod ((P : ℕ) ^ n))) := by
      rw [aux_sym_9833.AuxNs1686.eq_of_zmod_nnreal_lem_21 w.aux_sym_345 P h7]
      rfl
    rw [h_step_9301, e, h_step_18080]
    exact h_step_32744 v
  have h_step_56057 : ∀ v, h_step_36661 (h_step_55917 v.castSucc) = aux_sym_7538 (nd v) := by
    intro v
    simp only [h_step_36661, aux_sym_7538, h_step_55917, Fin.lastCases_castSucc, nd]
    rw [Function.leftInverse_invFun ρ.injective, Function.update_of_ne (h_step_16138 v)]
  have hF₁ : (w.core P).aux_decl_62 F₁ = t.toNNReal • aux_sym_9505 (w.A.res P) Z := by
    rw [h_step_32376, Core.eq_of_nnreal_lem_250, Core.aux_eq_lem_12468 _ aux_sym_5944.1]
  have h_step_33835 : dist (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) aux_sym_6809 (ρ OnePoint.infty))
      (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) aux_sym_7538 (ρ OnePoint.infty)) ≤ k * e₁ := by
    refine (dist_sum_le_lem_6 _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => hnd h]
    calc ∑ v, dist (aux_sym_6809 (nd v)) (aux_sym_7538 (nd v)) ≤ ∑ _v : Fin k, e₁ :=
          Finset.sum_le_sum fun v _ => by rw [h_step_11302]; exact h_step_55146 v
      _ = k * e₁ := by simp
  have h_step_8017 : dist (aux_sym_10283 (P : ℕ) (Finset.univ.image h_step_55917) h_step_6189 (ρ OnePoint.infty))
      (aux_sym_10283 (P : ℕ) (Finset.univ.image h_step_55917) h_step_36661 (ρ OnePoint.infty)) ≤ k * e₁ + 3 := by
    refine (dist_sum_le_lem_6 _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => h_step_7361 h, Fin.sum_univ_castSucc]
    refine add_le_add ?_ ?_
    · calc ∑ v : Fin k, dist (h_step_6189 (h_step_55917 v.castSucc)) (h_step_36661 (h_step_55917 v.castSucc)) ≤ ∑ _v : Fin k, e₁ :=
            Finset.sum_le_sum fun v _ => by rw [h_step_18620, h_step_56057, h_step_54455]; exact h_step_55146 v
        _ = k * e₁ := by simp
    · rw [h_step_18620]
      simp only [h_step_36661, h_step_55917, Fin.lastCases_last]
      rw [Function.leftInverse_invFun ρ.injective, Function.update_self, hF₁]
      exact hy
  have h_step_55090 : aux_sym_2804 (aux_sym_312 (P : ℕ) aux_sym_10849 (auxDef_1360 x) OnePoint.infty) =
      aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) aux_sym_7538 (ρ OnePoint.infty)) := by
    rw [hN]
    have hhom : aux_sym_10283 (P : ℕ) (aux_sym_10849.map ρ) aux_sym_7538 (ρ OnePoint.infty) = (w.core P).aux_decl_62
        (aux_sym_10283 (P : ℕ) (aux_sym_10849.map ρ) (fun r => auxDef_1360 x (Function.invFun ρ r)) (ρ OnePoint.infty)) :=
      aux_eq_lem_12801 (P : ℕ) (aux_sym_10849.map ρ) _ (ρ OnePoint.infty) (w.core P).φ ((w.core P).aux_sym_6360 Unit)
    rw [hhom, ((w.core P).aux_eq_lem_14581 _ 0).2]
    rfl
  have h_step_28492 : aux_sym_2804 (aux_sym_312 (P : ℕ) (insert (zmodOptionDef_3 (P : ℕ) (some aux_sym_1581)) aux_sym_10849)
      (Function.update (auxDef_1360 x) (zmodOptionDef_3 (P : ℕ) (some aux_sym_1581)) F₁) OnePoint.infty) =
      aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image h_step_55917) h_step_36661 (ρ OnePoint.infty)) := by
    rw [h_step_55487]
    have hhom : aux_sym_10283 (P : ℕ) ((insert (zmodOptionDef_3 (P : ℕ) (some aux_sym_1581)) aux_sym_10849).map ρ) h_step_36661 (ρ OnePoint.infty) =
        (w.core P).aux_decl_62 (aux_sym_10283 (P : ℕ) ((insert (zmodOptionDef_3 (P : ℕ) (some aux_sym_1581)) aux_sym_10849).map ρ)
          (fun r => Function.update (auxDef_1360 x) (zmodOptionDef_3 (P : ℕ) (some aux_sym_1581)) F₁ (Function.invFun ρ r))
          (ρ OnePoint.infty)) :=
      aux_eq_lem_12801 (P : ℕ) _ _ (ρ OnePoint.infty) (w.core P).φ ((w.core P).aux_sym_6360 Unit)
    rw [hhom, ((w.core P).aux_eq_lem_14581 _ 0).2]
    rfl
  have h_step_29535 : aux_sym_4249.aux_sym_1256.H Z ≤ 2 * T := by
    refine (log_card_le_lem_38 aux_sym_5944.1).trans ?_
    rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith only [hT]
    · exact (Real.log_le_log (by exact_mod_cast h0) hΘ).trans (by rw [Real.log_exp])
  have h_step_53037 : √(2 * T) ≤ T := by
    rw [Real.sqrt_le_left (by linarith only [hT])]; nlinarith only [hT]
  have h_step_46243 : aux_sym_2804 F₁ ≤ t * T := by
    rw [h_step_32376, aux_eq_lem_14871, Real.coe_toNNReal _ (by linarith only [aux_sym_799])]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith only [aux_sym_799])
    calc aux_sym_2804 (aux_sym_9505 (w.core P).W' Z) = √(aux_sym_2804 (aux_sym_9505 (w.core P).W' Z) ^ 2) := (Real.sqrt_sq (aux_sym_6881 _)).symm
      _ = √(aux_sym_4249.aux_sym_1256.H Z) := by rw [aux_eq_lem_12804 aux_sym_5944.1]
      _ ≤ √(2 * T) := Real.sqrt_le_sqrt h_step_29535
      _ ≤ T := h_step_53037
  have h_step_37166 : aux_sym_2804 (aux_sym_312 (P : ℕ) aux_sym_10849 (auxDef_1360 x) OnePoint.infty) ≤ k * (aux_sym_1872 * T) := by
    refine (ZmodPrimeNs6.sum_le_of_zmod_prime_lem_2 _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun u _ => h_step_26578 u).trans ?_
    rw [hNcard, nsmul_eq_mul]
  have h_step_36224 : aux_sym_2804 (aux_sym_312 (P : ℕ) (insert (zmodOptionDef_3 (P : ℕ) (some aux_sym_1581)) aux_sym_10849)
      (Function.update (auxDef_1360 x) (zmodOptionDef_3 (P : ℕ) (some aux_sym_1581)) F₁) OnePoint.infty) ≤ k * (aux_sym_1872 * T) + t * T := by
    refine (ZmodPrimeNs6.sum_le_of_zmod_prime_lem_2 _ _ _).trans ?_
    rw [Finset.sum_insert h_step_15667, Function.update_self, add_comm]
    refine add_le_add ?_ h_step_46243
    refine (Finset.sum_le_card_nsmul aux_sym_10849 _ (aux_sym_1872 * T) fun u hu => ?_).trans ?_
    · rw [Function.update_of_ne (by rintro rfl; exact h_step_15667 hu)]; exact h_step_26578 u
    · rw [hNcard, nsmul_eq_mul]
  rw [h_step_55090, h_step_28492] at aux_sym_9138
  rw [h_step_55090] at h_step_37166
  rw [h_step_28492] at h_step_36224
  set A := aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image h_step_55917) h_step_6189 (ρ OnePoint.infty)) with hA
  set A' := aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image h_step_55917) h_step_36661 (ρ OnePoint.infty)) with hA'
  set B₀ := aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) aux_sym_6809 (ρ OnePoint.infty)) with hB₀
  set B' := aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) aux_sym_7538 (ρ OnePoint.infty)) with hB'
  have h_step_41257 : A' - (k * e₁ + 3) ≤ A := by
    have := dist_triangle (aux_sym_10283 (P : ℕ) (Finset.univ.image h_step_55917) h_step_36661 (ρ OnePoint.infty))
      (aux_sym_10283 (P : ℕ) (Finset.univ.image h_step_55917) h_step_6189 (ρ OnePoint.infty)) 0
    rw [dist_comm] at h_step_8017
    simp only [hA, hA', aux_sym_2804] at this ⊢
    linarith
  have h_step_45557 : B₀ ≤ B' + k * e₁ := by
    have := dist_triangle (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) aux_sym_6809 (ρ OnePoint.infty))
      (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) aux_sym_7538 (ρ OnePoint.infty)) 0
    simp only [hB₀, hB', aux_sym_2804] at this ⊢
    linarith
  have hK : (1 : ℝ) ≤ k := by linarith only [aux_sym_6142]
  have hQ : 0 ≤ aux_sym_1872 * T := by positivity
  have h_step_5088 : (k : ℝ) * (aux_sym_1872 * T) + t * T ≤ 2 * k * (aux_sym_1872 * T) := by
    have : t * T ≤ aux_sym_1872 * T := mul_le_mul_of_nonneg_right ht aux_sym_4786
    nlinarith only [this, hK, hQ]
  have hδ : (k : ℝ) * e₁ + 3 ≤ k * (e₁ + 3) := by nlinarith only [hK]
  have h_step_23160 := ZmodPrimeNs6.aux_le_lem_2433 (aux_sym_6881 _) (aux_sym_6881 _) (by positivity) h_step_41257 h_step_36224
  have h_step_22657 := ZmodPrimeNs6.aux_lem_33514 (aux_sym_6881 _) h_step_45557 h_step_37166 (by positivity)
  have h1 : 2 * ((k : ℝ) * (aux_sym_1872 * T) + t * T) * (k * e₁ + 3) ≤ 4 * k ^ 2 * (e₁ + 3) * (aux_sym_1872 * T) := by
    have := mul_le_mul h_step_5088 hδ (by positivity) (by positivity)
    nlinarith only [this]
  have h2' : ((k : ℝ) * e₁) ^ 2 ≤ k ^ 2 * (e₁ + 3) * (aux_sym_1872 * T) := by
    have h_step_34827 : aux_sym_1872 ≤ aux_sym_1872 * T := by nlinarith only [hT, hI.aux_sym_4053]
    have : e₁ * e₁ ≤ (e₁ + 3) * (aux_sym_1872 * T) := mul_le_mul (by linarith) (hI.he₁.trans h_step_34827) he₀ (by linarith)
    have aux_sym_969 : (0 : ℝ) ≤ k ^ 2 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left this aux_sym_969]
  have h_step_54981 : 2 * ((k : ℝ) * (aux_sym_1872 * T)) * (k * e₁) ≤ 2 * k ^ 2 * (e₁ + 3) * (aux_sym_1872 * T) := by
    have : (k : ℝ) ^ 2 * e₁ * (aux_sym_1872 * T) ≤ k ^ 2 * (e₁ + 3) * (aux_sym_1872 * T) := by
      have := mul_le_mul_of_nonneg_left (by linarith : e₁ ≤ e₁ + 3) (by positivity : (0 : ℝ) ≤ k ^ 2 * (aux_sym_1872 * T))
      linarith only [this]
    linarith only [this]
  have h_step_40574 : 0 ≤ 10 * aux_sym_1872 ^ 2 * T := by positivity
  have h_step_21577 : 0 ≤ (k : ℝ) ^ 2 * (e₁ + 3) * (aux_sym_1872 * T) := by positivity
  unfold aux_sym_6032
  linarith only [h_step_10793, h_step_37402, h_step_23160, h_step_22657, aux_sym_9138, h1, h2', h_step_54981, h_step_40574, h_step_21577]

end aux_sym_9833.Field.AuxNs305.AuxNs615
