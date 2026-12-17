module
public import Proofs.Integration.IntegralGaloisNumberField4
public import Proofs.Galois.GaloisNumberFieldMatrix46
public import Proofs.Galois.GaloisNumberFieldMatrix35
public import Proofs.Measure.MeasureIntegralGalois22
import Proofs.ZMod.ZmodPrimeExp5
import Proofs.Metric.ZmodPrimeDistNe4
import Proofs.Measure.MeasureIntegrableGalois3
import Proofs.Metric.ZmodPrimeDistEqZero2
import Proofs.Measure.MeasureZmodNnrealEq11
import Proofs.Galois.GaloisNumberFieldMatrixLe21
import Proofs.Measure.MeasureZmodDistLe79

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs4686
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : AuxNs1686 L} {ω : AuxNs26} {n : ℕ} {T aux_sym_1872 h_step_47293 τ h_step_25573 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {aux_sym_5829 : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → 𝓞 L}
  {cN : Fin k → ℤ} {D : aux_sym_10033.AuxStruct29 w.W.M k}

open Classical in
theorem alg_hom_card_le_of_zmod_lem_4 (hI : AlgHomZmodDistStruct w ω n T aux_sym_1872 h_step_47293 τ h_step_25573 ε e₁ R B j aux_sym_5829 b k V cN D) (h3 : 3 * τ ≤ h_step_25573)
    {P : Nat.Primes} (h_step_32314 : P ∈ ω.S) (h_step_41180 : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n))
    (h_step_29080 : w.algHomZmodDef_5 P n τ h_step_41180 V) (hinj : Function.Injective fun v => (cN v : ZMod (P : ℕ)))
    (h_step_32744 : ∀ v, dist (w.aux_sym_27 P (D.z v)) (w.aux_sym_345.aux_decl_413 P n b
      (zmodDef_11 h_step_41180 (none, aux_sym_5829) (some (.inr j), aux_sym_5829) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {t : ℝ} (aux_sym_799 : 1 ≤ t) (ht : t ≤ aux_sym_1872) {Θ : Type} [Fintype Θ] (Z : aux_sym_1797 → Θ) (aux_sym_5944 : AuxNs2909 Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : aux_sym_297 (fun o => κ (Z o) ≠ V (some (.inr j)) o) ≤ h_step_25573 / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (h_step_14430 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, auxDef_10189 (V (some γ)) Z)
    (E₁ : w.AuxNs4061 (k + 1)) (h_step_45448 : ∀ v : Fin k, E₁.aux_sym_9587 v.castSucc = auxDef_653 ((cN v : ℤ) : 𝓞 L))
    (h_step_47022 : E₁.aux_sym_9587 (Fin.last k) = matrixDef_60) (h_step_54455 : ∀ v : Fin k, E₁.z v.castSucc = D.z v)
    (hy : dist (w.aux_sym_27 P (E₁.z (Fin.last k))) (t.toNNReal • aux_sym_9505 (w.A.res P) Z) ≤ 3)
    (aux_sym_8976 : ∀ hP : P ∈ w.aux_sym_5458, ∀ nd : Fin (k + 1) → OnePoint (aux_sym_7243 P), Function.Injective nd →
      (∀ v, matrixRingHomDef_4 (w.ι P hP) (E₁.aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0) → ∀ (z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.aux_sym_27 P (E₁.z v)) → ∀ (s : OnePoint (aux_sym_7243 P)) (p : L × L), p ≠ 0 →
        aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ aux_sym_2804 ((E₁.h w.W.mass).aux_sym_347 p) ^ 2 + 1) :
    2 * k * integralAlgHomNnrealDef n b j aux_sym_5829 A₀ t - aux_sym_6032 aux_sym_1872 T h_step_25573 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      aux_sym_2804 ((E₁.h w.W.mass).aux_sym_347 (0, 1)) ^ 2 - aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 := by
  have hk := hI.hk
  have hT := hI.hT
  have h_step_7867 : P ∈ w.aux_sym_5458 := hI.hω (Finset.mem_coe.2 h_step_32314)
  have h_step_7542 : 7 ≤ (P : ℕ) := ω.aux_sym_9979 P h_step_32314
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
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
  have he₀ : 0 ≤ e₁ := le_trans dist_nonneg (h_step_32744 ⟨0, by omega⟩)
  have h_step_31128 := hI.hτ
  have h_step_35801 : 0 ≤ h_step_25573 := h_step_31128.trans hI.aux_sym_8195
  have h_step_20523 : τ ≤ h_step_25573 / 3 := by linarith only [h3]
  set N' : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with h_step_38925
  have h_step_21209 : Function.Injective fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a a' h => hinj (OnePoint.coe_injective h)
  have h_step_49264 : N'.card = k := by
    rw [h_step_38925, Finset.card_image_of_injective _ h_step_21209]
    simp
  have h_step_45899 : (OnePoint.infty : OnePoint (ZMod (P : ℕ))) ∉ N' := by simp [h_step_38925]
  have h_step_2530 : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) :=
    fun α m μ h => ⟨(hI.hsupp α m μ h).1, lt_of_lt_of_le (hI.hsupp α m μ h).2 (hI.aux_sym_9839 P h_step_32314)⟩
  have h_step_50981 : AuxNs2909 fun o (α : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => h_step_41180 α o := by convert h_step_29080.1
  obtain ⟨hcong, hnorm, -, -⟩ := of_zmod_log_lem_17 (w.sys P h_step_7542) b N' (i := ((none : Option (σ₀ ⊕ σ₁)), aux_sym_5829))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), aux_sym_5829)) w.aux_sym_545 (by linarith only [hT]) (hI.hn P h_step_32314)
    (by simp) h_step_51065 hI.hb hI.aux_sym_6184 h_step_2530 hI.hint h_step_45899 (by rw [h_step_49264]; exact hk)
    (by rw [h_step_49264]; exact hI.aux_sym_3898) (by linarith only [hI.aux_sym_4053]) h_step_41180 h_step_50981
  set x := zmodNnrealDef_33 (w.sys P h_step_7542) n b h_step_41180 ((none : Option (σ₀ ⊕ σ₁)), aux_sym_5829)
    ((some (.inr j) : Option (σ₀ ⊕ σ₁)), aux_sym_5829) with h_step_5469
  let f : σ₀ ⊕ σ₁ → Θ → 𝓞 L := fun γ θ => if h : ∃ o, Z o = θ then V (some γ) h.choose else 0
  have hf : ∀ γ ∈ A₀, ∀ o, V (some γ) o = f γ (Z o) := by
    intro γ hγ o
    have h : ∃ o', Z o' = Z o := ⟨o, rfl⟩
    simp only [f]
    rw [dif_pos h]
    exact hA γ hγ o h.choose h.choose_spec.symm
  let h_step_53486 : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → Θ → ZMod ((P : ℕ) ^ n) := fun α θ =>
    if α.1 = some (.inr j) then w.aux_sym_3555 P n (α.2 • κ θ) else α.1.elim 0 fun γ => w.aux_sym_3555 P n (α.2 • f γ θ)
  let aux_sym_6518 : Θ → ZMod ((P : ℕ) ^ n) := fun θ => w.aux_sym_3555 P n (aux_sym_5829 • κ θ)
  have h_step_31034 : ∀ τ'', aux_sym_297 (fun o => h_step_41180 (some (.inr j), τ'') o ≠ w.aux_sym_3555 P n (τ'' • κ (Z o))) ≤ h_step_25573 := by
    intro τ''
    refine (aux_sym_2705.aux_le_lem_6576 (B := fun o => h_step_41180 (some (.inr j), τ'') o ≠ w.aux_sym_3555 P n (τ'' • V (some (.inr j)) o))
      (C := fun o => κ (Z o) ≠ V (some (.inr j)) o) ?_ (h_step_29080.2 _ _) hκ).trans (by linarith only [h_step_20523, h_step_35801])
    intro o h
    by_contra hc
    push_neg at hc
    exact h (by rw [hc.1, hc.2])
  have hL : aux_sym_297 (fun o => zmodOptionDef_4 h_step_41180 ((none : Option (σ₀ ⊕ σ₁)), aux_sym_5829) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), aux_sym_5829)
      none o ≠ aux_sym_6518 (Z o)) ≤ h_step_25573 := h_step_31034 aux_sym_5829
  have h_step_2835 := aux_sym_2705.option_of_alg_hom_finset_lem A₀ j aux_sym_5829
  have h_step_28200 := aux_sym_2705.option_of_alg_hom_finset_lem_2 h_step_14430 aux_sym_5829
  have h_step_51673 : ∀ α ∈ algHomFinsetOptionDef A₀ j aux_sym_5829, aux_sym_297 (fun o => h_step_41180 α o ≠ h_step_53486 α (Z o)) ≤ h_step_25573 := by
    rintro ⟨a, τ''⟩ hα
    rcases aux_sym_2705.aux_sym_603 hα with ⟨γ, hγ, ha⟩ | ⟨ha, hl⟩
    · simp only at ha
      subst ha
      have aux_sym_8036 : (some γ : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := fun he => h_step_14430 (Option.some_injective _ he ▸ hγ)
      have h_step_19575 : ∀ o, h_step_53486 (some γ, τ'') (Z o) = w.aux_sym_3555 P n (τ'' • V (some γ) o) := fun o => by
        simp only [h_step_53486, if_neg aux_sym_8036, Option.elim_some]
        rw [hf γ hγ o]
      refine le_trans (aux_sym_9833.aux_le_lem_6681 fun o h => ?_) ((h_step_29080.2 (some γ) τ'').trans (by linarith only [h_step_20523, h_step_35801]))
      rwa [h_step_19575 o] at h
    · simp only at ha
      subst ha
      set τ₂ := τ''
      have h_step_19575 : ∀ o, h_step_53486 (some (.inr j), τ₂) (Z o) = w.aux_sym_3555 P n (τ₂ • κ (Z o)) := fun o => by
        simp only [h_step_53486, if_pos rfl]
      refine le_trans (aux_sym_9833.aux_le_lem_6681 fun o h => ?_) (h_step_31034 τ₂)
      rwa [h_step_19575 o] at h
  have aux_sym_9449 : (0 : ℝ) ≤ t := by linarith only [aux_sym_799]
  have h_step_30533 := of_zmod_exp_lem (w.sys P h_step_7542) b N' (i := ((none : Option (σ₀ ⊕ σ₁)), aux_sym_5829))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), aux_sym_5829)) w.aux_sym_545 (by linarith only [hT]) (hI.hn P h_step_32314) (by simp) h_step_51065
    hI.hb hI.aux_sym_6184 h_step_2530 hI.hint h_step_45899 (by rw [h_step_49264]; exact hk) (by rw [h_step_49264]; exact hI.aux_sym_3898) h_step_35801 hI.aux_sym_959
    h_step_41180 h_step_50981 none (by simpa [zmodOptionDef_3] using h_step_45899) Z aux_sym_5944 hΘ (algHomFinsetOptionDef A₀ j aux_sym_5829) h_step_2835 h_step_28200 aux_sym_6518 h_step_53486 hL h_step_51673 t.toNNReal
    (by rw [Real.coe_toNNReal _ aux_sym_9449]; exact ht)
  have wi' := h_step_30533 OnePoint.infty
  have hgm := eq_of_alg_hom_prime_lem_3 w.aux_sym_545 (p := (P : ℕ)) (n := n) b j aux_sym_5829 hI.hb h_step_2530 (fun m μ => (hI.hint m μ).1) A₀ h_step_14430
    aux_sym_9449
  have hgp : zmodOptionDef_3 (P : ℕ) none = OnePoint.infty := rfl
  have h_step_15236 : primeNnrealFinsetDef_4 (P : ℕ) n b ((none : Option (σ₀ ⊕ σ₁)), aux_sym_5829) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), aux_sym_5829)
      (algHomFinsetOptionDef A₀ j aux_sym_5829) t.toNNReal = integralAlgHomNnrealDef n b j aux_sym_5829 A₀ t := by
    exact hgm
  rw [h_step_15236, h_step_49264, hgp] at wi'
  have h_step_3227 : ∀ v, (w.core P).aux_decl_62 (x (cN v)) = w.aux_sym_345.aux_decl_413 P n b (zmodDef_11 h_step_41180 ((none : Option (σ₀ ⊕ σ₁)), aux_sym_5829)
      ((some (.inr j) : Option (σ₀ ⊕ σ₁)), aux_sym_5829) (cN v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    rw [aux_sym_9833.AuxNs1686.eq_of_zmod_nnreal_lem_21 w.aux_sym_345 P h_step_7542]
    rfl
  have h_step_43477 : ∀ v, x (((cN v : ZMod P)).val : ℤ) = x (cN v) := fun v =>
    hcong _ _ ((ZMod.intCast_eq_intCast_iff _ _ _).mp (by simp))
  have h_step_19939 : 0 ≤ aux_sym_1872 := by linarith only [hI.aux_sym_4053]
  have aux_sym_4786 : 0 ≤ T := by linarith only [hT]
  have hx0 : aux_sym_2804 (x 0) ≤ aux_sym_1872 * T := by
    have hF : (fun o α => zmodDef_11 h_step_41180 ((none : Option (σ₀ ⊕ σ₁)), aux_sym_5829)
        ((some (.inr j) : Option (σ₀ ⊕ σ₁)), aux_sym_5829) (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) α o) =
        fun o α => h_step_41180 α o := by
      funext o α
      simp [zmodDef_11]
    have h1 := Cone.log_card_le_of_nnreal_lem_3 (w.sys P h_step_7542) hI.hb (ϱ := aux_sym_1872.toNNReal) (F := fun o α => h_step_41180 α o)
      (fun α μ _ => (Real.le_toNNReal_iff_coe_le h_step_19939).2 (hI.aux_sym_6184 α 0 μ)) (by convert h_step_29080.1)
    have h_step_54125 : x 0 = Cone.aux_decl_413 (w.sys P h_step_7542) n b fun o α => h_step_41180 α o := by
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
  have h_step_35359 : aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ) (K := aux_sym_7243 P) (OnePoint.infty : OnePoint (ZMod P)) = OnePoint.infty := by
    simp [aux_sym_4249.aux_sym_1256.aux_sym_138]
  have h_step_29464 : ∀ v, aux_sym_9833.ZmodPrimeNs6.auxDef_5004 P cN v =
      aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ) ((cN v : ZMod P) : OnePoint (ZMod P)) := fun v =>
    (aux_sym_9833.ZmodPrimeNs6.zmod_eq_of_prime_lem P (cN v)).symm
  have h_step_50732 : Function.Injective (aux_sym_9833.ZmodPrimeNs6.auxDef_5004 P cN) := fun a a' h => by
    rw [h_step_29464, h_step_29464] at h
    exact h_step_21209 ((aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)).injective h)
  have h_step_35370 : ∀ v, Function.invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ) (K := aux_sym_7243 P)) (aux_sym_9833.ZmodPrimeNs6.auxDef_5004 P cN v) =
      ((cN v : ZMod P) : OnePoint (ZMod P)) := fun v => by
    rw [h_step_29464]; exact Function.leftInverse_invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)).injective _
  have h_step_14210 : Function.invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ) (K := aux_sym_7243 P)) OnePoint.infty = OnePoint.infty := by
    rw [← h_step_35359]; exact Function.leftInverse_invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)).injective _
  have h_step_1996 : N'.map (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)) = Finset.univ.image (aux_sym_9833.ZmodPrimeNs6.auxDef_5004 P cN) := by
    rw [h_step_38925, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (h_step_29464 v).symm
  have h_step_8987 : (insert OnePoint.infty N').map (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)) =
      Finset.univ.image (aux_sym_9833.ZmodPrimeNs6.aux_sym_9928 P cN) := by
    rw [Finset.map_insert, h_step_1996]
    ext s
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ',
      aux_sym_9833.ZmodPrimeNs6.aux_sym_9928, Fin.lastCases_castSucc, Fin.lastCases_last, h_step_35359]
    tauto
  set z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F :=
    Function.extend (aux_sym_9833.ZmodPrimeNs6.auxDef_5004 P cN) (fun v => w.aux_sym_27 P (D.z v)) 0 with h_step_4499
  have hz : ∀ v, z (aux_sym_9833.ZmodPrimeNs6.auxDef_5004 P cN v) = w.aux_sym_27 P (D.z v) := fun v => h_step_50732.extend_apply _ _ v
  set aux_sym_8230 := Function.update z OnePoint.infty (w.aux_sym_27 P (E₁.z (Fin.last k))) with h_step_23876
  have h_step_55417 : ∀ v, aux_sym_9833.ZmodPrimeNs6.auxDef_5004 P cN v ≠ OnePoint.infty := fun v => OnePoint.coe_ne_infty _
  have hzI : ∀ v, aux_sym_8230 (aux_sym_9833.ZmodPrimeNs6.aux_sym_9928 P cN v) = w.aux_sym_27 P (E₁.z v) := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [h_step_23876, aux_sym_9833.ZmodPrimeNs6.aux_sym_9928]
    | cast u => simp [h_step_23876, aux_sym_9833.ZmodPrimeNs6.aux_sym_9928, Function.update_of_ne (h_step_55417 u), hz, h_step_54455]
  set F₁ := t.toNNReal • aux_sym_9505 (w.core P).W' Z with h_step_32376
  set aux_sym_7538 : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F := fun s =>
    (w.core P).aux_decl_62 (auxDef_1360 x (Function.invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)) s)) with hfw
  set h_step_24678 : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F := fun s =>
    (w.core P).aux_decl_62 (Function.update (auxDef_1360 x) OnePoint.infty F₁ (Function.invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)) s))
    with h_step_36259
  have h_step_21724 : ∀ v, aux_sym_7538 (aux_sym_9833.ZmodPrimeNs6.auxDef_5004 P cN v) = w.aux_sym_345.aux_decl_413 P n b (zmodDef_11 h_step_41180
      ((none : Option (σ₀ ⊕ σ₁)), aux_sym_5829) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), aux_sym_5829) (cN v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    simp only [hfw, h_step_35370]
    rw [← h_step_3227, ← h_step_43477]
    rfl
  have h_step_52005 : ∀ v, h_step_24678 (aux_sym_9833.ZmodPrimeNs6.aux_sym_9928 P cN v.castSucc) = aux_sym_7538 (aux_sym_9833.ZmodPrimeNs6.auxDef_5004 P cN v) := by
    intro v
    simp only [h_step_36259, hfw, aux_sym_9833.ZmodPrimeNs6.aux_sym_9928, Fin.lastCases_castSucc, h_step_35370]
    rw [Function.update_of_ne (OnePoint.coe_ne_infty _)]
  have h_step_19683 : Loc Z := aux_sym_5944.1
  have h_step_37620 : Function.Injective (aux_sym_9833.ZmodPrimeNs6.aux_sym_9928 P cN) := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' => simp [aux_sym_9833.ZmodPrimeNs6.aux_sym_9928] at h; exact absurd h.symm (h_step_55417 u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last => simp [aux_sym_9833.ZmodPrimeNs6.aux_sym_9928] at h; exact absurd h (h_step_55417 u)
      | cast u' => simp only [aux_sym_9833.ZmodPrimeNs6.aux_sym_9928, Fin.lastCases_castSucc] at h; rw [h_step_50732 h]
  have h_step_33835 : dist (aux_sym_10283 (P : ℕ) (Finset.univ.image (aux_sym_9833.ZmodPrimeNs6.auxDef_5004 P cN)) z OnePoint.infty)
      (aux_sym_10283 (P : ℕ) (Finset.univ.image (aux_sym_9833.ZmodPrimeNs6.auxDef_5004 P cN)) aux_sym_7538 OnePoint.infty) ≤ k * e₁ := by
    refine (dist_sum_le_lem_6 _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => h_step_50732 h]
    calc ∑ v, dist (z (aux_sym_9833.ZmodPrimeNs6.auxDef_5004 P cN v)) (aux_sym_7538 (aux_sym_9833.ZmodPrimeNs6.auxDef_5004 P cN v)) ≤ ∑ _v : Fin k, e₁ :=
          Finset.sum_le_sum fun v _ => by rw [hz, h_step_21724]; exact h_step_32744 v
      _ = k * e₁ := by simp
  have hF₁ : (w.core P).aux_decl_62 F₁ = t.toNNReal • aux_sym_9505 (w.A.res P) Z := by
    rw [h_step_32376, Core.eq_of_nnreal_lem_250, Core.aux_eq_lem_12468 _ h_step_19683]
  have h_step_8017 : dist (aux_sym_10283 (P : ℕ) (Finset.univ.image (aux_sym_9833.ZmodPrimeNs6.aux_sym_9928 P cN)) aux_sym_8230 OnePoint.infty)
      (aux_sym_10283 (P : ℕ) (Finset.univ.image (aux_sym_9833.ZmodPrimeNs6.aux_sym_9928 P cN)) h_step_24678 OnePoint.infty) ≤ k * e₁ + 3 := by
    refine (dist_sum_le_lem_6 _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => h_step_37620 h, Fin.sum_univ_castSucc]
    refine add_le_add ?_ ?_
    · calc ∑ v : Fin k, dist (aux_sym_8230 (aux_sym_9833.ZmodPrimeNs6.aux_sym_9928 P cN v.castSucc))
            (h_step_24678 (aux_sym_9833.ZmodPrimeNs6.aux_sym_9928 P cN v.castSucc)) ≤ ∑ _v : Fin k, e₁ :=
            Finset.sum_le_sum fun v _ => by rw [hzI, h_step_52005, h_step_54455, h_step_21724]; exact h_step_32744 v
        _ = k * e₁ := by simp
    · rw [hzI]
      simp only [h_step_36259, aux_sym_9833.ZmodPrimeNs6.aux_sym_9928, Fin.lastCases_last, h_step_14210, Function.update_self]
      rw [hF₁]; exact hy
  have h_step_26578 : ∀ u, aux_sym_2804 (auxDef_1360 x u) ≤ aux_sym_1872 * T := by
    intro u
    induction u using OnePoint.rec with
    | infty => simp only [auxDef_1360, OnePoint.elim_infty]; rw [aux_sym_2804, dist_self]; positivity
    | coe a => exact hxs _
  have h_step_29535 : aux_sym_4249.aux_sym_1256.H Z ≤ 2 * T := by
    refine (log_card_le_lem_38 h_step_19683).trans ?_
    rcases eq_or_ne (Fintype.card Θ : ℝ) 0 with h0 | h0
    · rw [h0, Real.log_zero]; linarith only [hT]
    · exact (Real.log_le_log (lt_of_le_of_ne (Nat.cast_nonneg _) h0.symm) hΘ).trans (by rw [Real.log_exp])
  have h_step_46243 : aux_sym_2804 F₁ ≤ t * √(2 * T) := by
    rw [h_step_32376, aux_eq_lem_14871, Real.coe_toNNReal _ aux_sym_9449]
    refine mul_le_mul_of_nonneg_left ?_ aux_sym_9449
    calc aux_sym_2804 (aux_sym_9505 (w.core P).W' Z) = √(aux_sym_2804 (aux_sym_9505 (w.core P).W' Z) ^ 2) := (Real.sqrt_sq (aux_sym_6881 _)).symm
      _ = √(aux_sym_4249.aux_sym_1256.H Z) := by rw [aux_eq_lem_12804 h_step_19683]
      _ ≤ √(2 * T) := Real.sqrt_le_sqrt h_step_29535
  have h_step_37166 : aux_sym_2804 (aux_sym_312 (P : ℕ) N' (auxDef_1360 x) OnePoint.infty) ≤ k * (aux_sym_1872 * T) := by
    refine (aux_sym_9833.ZmodPrimeNs6.sum_le_of_zmod_prime_lem_2 _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun u _ => h_step_26578 u).trans ?_
    rw [h_step_49264, nsmul_eq_mul]
  have h_step_36224 : aux_sym_2804 (aux_sym_312 (P : ℕ) (insert OnePoint.infty N') (Function.update (auxDef_1360 x) OnePoint.infty F₁)
      OnePoint.infty) ≤ k * (aux_sym_1872 * T) + t * √(2 * T) := by
    refine (aux_sym_9833.ZmodPrimeNs6.sum_le_of_zmod_prime_lem_2 _ _ _).trans ?_
    rw [Finset.sum_insert h_step_45899, Function.update_self, add_comm]
    refine add_le_add ?_ h_step_46243
    refine (Finset.sum_le_card_nsmul N' _ (aux_sym_1872 * T) fun u hu => ?_).trans ?_
    · rw [Function.update_of_ne (by rintro rfl; exact h_step_45899 hu)]; exact h_step_26578 u
    · rw [h_step_49264, nsmul_eq_mul]
  have h_step_55090 : aux_sym_2804 (aux_sym_312 (P : ℕ) N' (auxDef_1360 x) OnePoint.infty) =
      aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image (aux_sym_9833.ZmodPrimeNs6.auxDef_5004 P cN)) aux_sym_7538 OnePoint.infty) := by
    rw [aux_sym_2705.eq_of_zmod_prime_lem_20 w P, h_step_1996, h_step_35359]
  have h_step_28492 : aux_sym_2804 (aux_sym_312 (P : ℕ) (insert OnePoint.infty N') (Function.update (auxDef_1360 x) OnePoint.infty F₁)
      OnePoint.infty) = aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image (aux_sym_9833.ZmodPrimeNs6.aux_sym_9928 P cN)) h_step_24678 OnePoint.infty) := by
    rw [aux_sym_2705.eq_of_zmod_prime_lem_20 w P, h_step_8987, h_step_35359]
  rw [h_step_55090, h_step_28492] at wi'
  rw [h_step_55090] at h_step_37166
  rw [h_step_28492] at h_step_36224
  set E := aux_sym_2705.matrixFinsetSumDef_3 w cN D hI.hg hI.hfin (by omega) with h_step_41183
  have aux_sym_10077 : ∀ v, matrixRingHomDef_4 (w.ι P h_step_7867) (E.aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (aux_sym_9833.ZmodPrimeNs6.auxDef_5004 P cN v)) = 0 := by
    intro v
    simp [h_step_41183, aux_sym_2705.matrixFinsetSumDef_3, aux_sym_9833.ZmodPrimeNs6.auxDef_5004, matrixRingHomDef_4, aux_sym_10033.aux_sym_283, auxDef_653]
  have h_step_7979 : ∀ v, matrixRingHomDef_4 (w.ι P h_step_7867) (E₁.aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (aux_sym_9833.ZmodPrimeNs6.aux_sym_9928 P cN v)) = 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => rw [h_step_47022]; simp [aux_sym_9833.ZmodPrimeNs6.aux_sym_9928, matrixRingHomDef_4, aux_sym_10033.aux_sym_283, matrixDef_60]
    | cast u => rw [h_step_45448]; simp [aux_sym_9833.ZmodPrimeNs6.aux_sym_9928, aux_sym_9833.ZmodPrimeNs6.auxDef_5004, matrixRingHomDef_4, aux_sym_10033.aux_sym_283, auxDef_653]
  have h_step_37402 : aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 ≤
      aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image (aux_sym_9833.ZmodPrimeNs6.auxDef_5004 P cN)) z OnePoint.infty) ^ 2 :=
    (finset_ne_zero_lem_10 w ω hI.hω E).1 P h_step_7867 (aux_sym_9833.ZmodPrimeNs6.auxDef_5004 P cN) h_step_50732 aux_sym_10077 z hz OnePoint.infty (0, 1)
      (by simp)
  have h_step_10793 := aux_sym_8976 h_step_7867 (aux_sym_9833.ZmodPrimeNs6.aux_sym_9928 P cN) h_step_37620 h_step_7979 aux_sym_8230 hzI OnePoint.infty (0, 1) (by simp)
  set aux_sym_4 := aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image (aux_sym_9833.ZmodPrimeNs6.aux_sym_9928 P cN)) aux_sym_8230 OnePoint.infty)
  set h_step_1248 := aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image (aux_sym_9833.ZmodPrimeNs6.aux_sym_9928 P cN)) h_step_24678 OnePoint.infty)
  set aux_sym_6050 := aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image (aux_sym_9833.ZmodPrimeNs6.auxDef_5004 P cN)) z OnePoint.infty)
  set h_step_21784 := aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image (aux_sym_9833.ZmodPrimeNs6.auxDef_5004 P cN)) aux_sym_7538 OnePoint.infty)
  have h_step_41257 : h_step_1248 - (k * e₁ + 3) ≤ aux_sym_4 := by
    have := dist_triangle (aux_sym_10283 (P : ℕ) (Finset.univ.image (aux_sym_9833.ZmodPrimeNs6.aux_sym_9928 P cN)) h_step_24678 OnePoint.infty)
      (aux_sym_10283 (P : ℕ) (Finset.univ.image (aux_sym_9833.ZmodPrimeNs6.aux_sym_9928 P cN)) aux_sym_8230 OnePoint.infty) 0
    rw [dist_comm] at h_step_8017
    simp only [aux_sym_4, h_step_1248, aux_sym_2804] at this ⊢
    linarith
  have h_step_45557 : aux_sym_6050 ≤ h_step_21784 + k * e₁ := by
    have := dist_triangle (aux_sym_10283 (P : ℕ) (Finset.univ.image (aux_sym_9833.ZmodPrimeNs6.auxDef_5004 P cN)) z OnePoint.infty)
      (aux_sym_10283 (P : ℕ) (Finset.univ.image (aux_sym_9833.ZmodPrimeNs6.auxDef_5004 P cN)) aux_sym_7538 OnePoint.infty) 0
    simp only [aux_sym_6050, h_step_21784, aux_sym_2804] at this ⊢
    linarith
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hQ : 0 ≤ aux_sym_1872 * T := by positivity
  have h_step_53037 : √(2 * T) ≤ T := by
    rw [Real.sqrt_le_left aux_sym_4786]; nlinarith only [hT]
  have h_step_5088 : (k : ℝ) * (aux_sym_1872 * T) + t * √(2 * T) ≤ 2 * k * (aux_sym_1872 * T) := by
    have : t * √(2 * T) ≤ aux_sym_1872 * T := mul_le_mul ht h_step_53037 (Real.sqrt_nonneg _) h_step_19939
    nlinarith only [this, hK, hQ]
  have hδ : (k : ℝ) * e₁ + 3 ≤ k * (e₁ + 3) := by nlinarith only [hK]
  have h_step_23160 := aux_sym_9833.ZmodPrimeNs6.aux_le_lem_2433 (aux_sym_6881 _) (aux_sym_6881 _) (by positivity) h_step_41257 h_step_36224
  have h_step_22657 := aux_sym_9833.ZmodPrimeNs6.aux_lem_33514 (aux_sym_6881 _) h_step_45557 h_step_37166 (by positivity)
  have h1 : 2 * ((k : ℝ) * (aux_sym_1872 * T) + t * √(2 * T)) * (k * e₁ + 3) ≤ 4 * k ^ 2 * (e₁ + 3) * (aux_sym_1872 * T) := by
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
  linarith only [h_step_10793, h_step_37402, h_step_23160, h_step_22657, wi', h1, h2', h_step_54981, h_step_40574, h_step_21577]

end aux_sym_9833.Field.AuxNs305.AuxNs4686
