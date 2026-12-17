import Proofs.WittVector.WittIntermediateFieldNumberField4
import Proofs.WittVector.WittIntermediateFieldNumberField3
import Proofs.WittVector.WittMvpolySubmodule24
import Proofs.NumberField.NumberFieldMvpolyPolyLt
import Proofs.NumberField.NumberFieldPlaceFinrankLe34
import Proofs.NumberField.NumberFieldPlaceMvpolyLe22
import Proofs.MvPolynomial.MvpolySubmodulePrimeMem4
import Proofs.WittVector.WittMvpolySubmoduleMem10
import Proofs.MvPolynomial.MvpolyPolyFinsetEq2
import Proofs.Prime.PrimeMod4

noncomputable section
namespace aux_sym_5167.aux_sym_311.AuxNs239
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_4157 aux_sym_5167.aux_sym_10678.AuxNs243 Height
open V V.aux_sym_309
open V.aux_sym_309.AuxNs6365 V.aux_sym_309.AuxNs5739
open V.aux_sym_7037 V.aux_sym_7037.AuxNs207
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)
open Fintype (card)


def wittMvpolyAlgHomDef_5 {p : ℕ} [Fact p.Prime] {n m : ℕ} {γ σ ν ζ φ : Type}
    (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ) (c : γ → WittVector p (aux_sym_7932 p)) (A : Fin m → AuxStruct4 (aux_sym_7932 p) fun _ : σ => n)
    (R : Fin m → φ → AuxStruct4 (aux_sym_7932 p) fun _ : ζ => n) (h : MvPolynomial σ (aux_sym_7932 p)) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (aux_sym_7932 p) S] (x : aux_sym_3628 p (σ ⊕ ν) S)
    (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → aux_sym_3628 p ζ S),
    let c' := fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g)
    (aux_sym_636 c' x 𝒜.D).coeff 0 ≠ 0 → mvpolyPolyEvalDef_14 c' x Θ 𝒜.W = 0 →
    (∀ f i, aux_sym_636 c' x 𝒜.D * Z f i = mvpolyPolyEvalDef_14 c' x Θ (𝒜.z f i)) →
    (∀ f, aux_sym_636 c' x 𝒜.D * β f = mvpolyPolyEvalDef_14 c' x Θ (𝒜.β f)) →
    ∃ q : Fin m → S, (∀ i f, q i = aux_sym_530 (β f) (R i f) (Z f)) ∧
      ev (aux_sym_7932 p) _ (fun l => x (.inl l)) (aux_sym_2528 p (fun _ : σ => n) _ h) =
        ∑ i, ev (aux_sym_7932 p) _ (fun l => x (.inl l)) (A i) * q i

section Input

open Classical in
theorem witt_mvpoly_ne_zero_of_poly_lem_2 (aux_sym_6476 : AuxNs210) {γ σ ν ζ φ : Type}
    [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ) (n k e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ aux_sym_309.aux_sym_311 (σ ⊕ ν) φ) ℤ)
    (num : auxDef_230 ζ φ → MvPolynomial (Option γ ⊕ aux_sym_309.aux_sym_311 (σ ⊕ ν) φ) ℤ) (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1) (hP : AuxNs5676 𝒜 (n * k) e den cof num) (h_step_25116 : ℕ)
    (h_step_35305 : ∀ (R : Type) [CommRing R] (c : Option γ → R), (specialize c cof).totalDegree ≤ h_step_25116) :
    ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (aux_sym_7932 p))
      (c : γ → WittVector p (aux_sym_7932 p)),
      (∀ g, c' (some g) = c' none * c g) → ∀ (m : ℕ) (A : Fin m → AuxStruct4 (aux_sym_7932 p) fun _ : σ => n)
      (R : Fin m → φ → AuxStruct4 (aux_sym_7932 p) fun _ : ζ => n) (h : MvPolynomial σ (aux_sym_7932 p)), h ≠ 0 →
      h.totalDegree ≤ e →
      (∀ i, A i ∈ submoduleDef_45 p _ _ 1 k ∧ ∀ f, R i f ∈ submoduleDef_45 p _ _ 1 k) → wittMvpolyAlgHomDef_5 𝒜 c A R h →
      ∀ (τ : aux_sym_309.aux_sym_311 (σ ⊕ ν) φ ⊕ auxDef_230 ζ φ → ℝ) (s s' : ℝ), 0 ≤ s →
      (∀ f, τ (.inl (aux_sym_309.aux_sym_311.aux_decl_360 f true)) ≤ s ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧
        ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
      ∀ k'' ≥ n * k + 2 + h_step_25116, AuxNs409 p _ n (specialize c' den) (fun l => specialize c' (num l))
        aux_sym_309.aux_sym_311.aux_sym_167 (.inr (.inr 0)) τ (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k'' := by
  intro p _ c' c hc m A R h h0 he h_step_10155 aux_sym_1515 τ s s' hs hτ k'' hk''
  obtain ⟨-, -, -, aux_sym_3375, h_step_45022⟩ := aux_sym_6476 p (aux_sym_1256.aux_sym_7932 p) n
  choose R' hR' using fun i f => h_step_45022 k (R i f) hn ((h_step_10155 i).2 f)
  choose A' hA' using fun i => h_step_45022 k (A i) hn (h_step_10155 i).1
  have hk : ((n * k + 2 + h_step_25116 : ℕ) : ℝ) ≤ k'' := by exact_mod_cast hk''
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have aux_sym_6804 : (0 : ℝ) ≤ h_step_25116 := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_step_2555 : ∀ i f b, pull p _ n (aux_sym_7033 (ι := σ ⊕ ν) b f) (R' i f) ∈
      submoduleDef_45 p (fun _ => n) (aux_sym_1256.aux_sym_7932 p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (aux_sym_3375 _ (aux_injective_lem_285 b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact AuxNs2845.aux_mem_lem_382 (hR' i f).1)
  have h_step_39682 : ∀ i j b, sumDef_153 p (aux_sym_1256.aux_sym_7932 p) n (ι := σ ⊕ ν) j b (R' i) ∈
      submoduleDef_45 p (fun _ => n) (aux_sym_1256.aux_sym_7932 p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => aux_sym_3570 (aux_mem_lem_1088 hn _) (h_step_2555 i f b)
  have h_step_8181 : ∀ i f, pull p _ n (aux_sym_7033 (ι := σ ⊕ ν) true f) (R' i f) ∈
      submoduleDef_45 p (fun _ => n) (aux_sym_1256.aux_sym_7932 p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (aux_sym_3375 _ (aux_injective_lem_285 true f)).1 τ _ _ (aux_mem_lem_2085 (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  have key : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (aux_sym_1256.aux_sym_7932 p) S]
      (x : aux_sym_3628 p (aux_sym_311 (σ ⊕ ν) φ ⊕ auxDef_230 ζ φ) S),
      (wittMvpolyRingHomDef p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0 →
      (∀ l, wittMvpolyRingHomDef p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
        wittMvpolyRingHomDef p _ (x ∘ Sum.inl) (specialize c' (num l))) →
      (∀ i, ev (aux_sym_1256.aux_sym_7932 p) _ x (optionDef_148 p _ n (R' i) -
        auxDef_7583 p _ n (.inl (.inr (.inr 0))) * optionDef_149 p _ n (R' i)) = 0) ∧
      ev (aux_sym_1256.aux_sym_7932 p) _ x (aux_sym_5221 p _ n (β := auxDef_230 ζ φ) (specialize c' den) *
          aux_sym_2528 p _ _ (rename (fun s => Sum.inl (aux_sym_311.aux_sym_167 s)) (aux_sym_45 e h)) -
        ∑ i, pull p _ n Sum.inl (auxDef_1304 p _ n c' cof (A' i)) * optionDef_148 p _ n (R' i)) = 0 := by
    intro S _ _ _ x h0 hrel
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (aux_sym_1256.aux_sym_7932 p) S).injective p
    simp only [witt_alg_hom_of_mvpoly_lem_5] at h0 hrel
    set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) S) (c' g) with h_step_13127
    set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) S) (c g) with hcc
    have hden : IsUnit (aux_sym_636 cS (x ∘ Sum.inl) den) := WittVector.isUnit_of_coeff_zero_ne_zero _ h0
    obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
    obtain ⟨h_step_2604, h_step_7920⟩ := hN.exists_left_inv
    have h_step_53345 : h_step_2604 * x (.inl (.inl none)) = 1 := h_step_7920
    set t : σ ⊕ ν → WittVector p S := fun l => h_step_2604 * x (.inl (.inl (some l))) with h_step_26333
    have h_step_35289 : ∀ g, cS (some g) = cS none * cc g := fun g => by simp only [cS, cc, hc g, map_mul]
    have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
      simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * h_step_53345
    have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
    set Θ : WittVector p S := -aux_sym_636 cc t (𝒜.W.coeff 0) with h_step_22945
    have hΘ : mvpolyPolyEvalDef_14 cc t Θ 𝒜.W = 0 := by
      rw [mvpolyPolyEvalDef_14, 𝒜.monic.eq_X_add_C hW]
      simp [h_step_22945]
    obtain ⟨hunit, aux_sym_8526, h_step_17762⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ h_step_35289 ht hΘ
    obtain ⟨-, -, hD, hB, h_step_13830, -, -⟩ := hunit.1 hden
    obtain ⟨hz, aux_sym_4735⟩ := (h_step_17762 hden (x ∘ Sum.inr)).1 hrel
    simp only [Function.comp_apply] at hz aux_sym_4735 aux_sym_8526 h_step_13830
    obtain ⟨h_step_20719, h_step_12262⟩ := hD.exists_left_inv
    obtain ⟨q, hqv, h_step_19629⟩ := aux_sym_1515 S t Θ (fun f => h_step_20719 * mvpolyPolyEvalDef_14 cc t Θ (𝒜.β f))
      (fun f j => h_step_20719 * mvpolyPolyEvalDef_14 cc t Θ (𝒜.z f j)) (coeff_ne_zero_of_witt_lem hD) hΘ
      (fun f j => aux_eq_lem_7217 h_step_12262 _) (fun f => aux_eq_lem_7217 h_step_12262 _)
    have hQ : ∀ i f, q i = wittRingHomDef_4 p n S (h_step_20719 * mvpolyPolyEvalDef_14 cc t Θ (𝒜.β f)) *
        ev (aux_sym_1256.aux_sym_7932 p) _ (fun j => h_step_20719 * mvpolyPolyEvalDef_14 cc t Θ (𝒜.z f j)) (R i f) := fun i f => hqv i f
    have h_step_22276 : ∀ f b j, x (.inr (some (f, b, j))) =
        x (.inl (aux_sym_311.aux_decl_360 f b)) * (h_step_20719 * mvpolyPolyEvalDef_14 cc t Θ (𝒜.z f j)) := fun f b j => by
      linear_combination h_step_20719 * hz f b j - x (.inr (some (f, b, j))) * h_step_12262
    have h_step_37551 : ∀ i f b, ev (aux_sym_1256.aux_sym_7932 p) _ x (pull p _ n (aux_sym_7033 b f) (R' i f)) =
        wittRingHomDef_4 p n S (x (.inl (aux_sym_311.aux_decl_360 f b))) ^ (n * k) *
          ev (aux_sym_1256.aux_sym_7932 p) _ (fun j => h_step_20719 * mvpolyPolyEvalDef_14 cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
      rw [(aux_sym_3375 _ (aux_injective_lem_285 b f)).2.2.1 S x]
      exact (hR' i f).2.2 S (x ∘ aux_sym_7033 b f) _ (coeff_ne_zero_of_witt_lem (h_step_13830 f b)) (fun j => h_step_22276 f b j)
    have hd : wittRingHomDef_4 p n S h_step_20719 * wittRingHomDef_4 p n S (aux_sym_636 cc t 𝒜.D) = 1 := by
      rw [← map_mul, h_step_12262, map_one]
    have aux_sym_5369 : ∀ i f b, ev (aux_sym_1256.aux_sym_7932 p) _ x (pull p _ n (aux_sym_7033 b f) (R' i f)) *
        wittRingHomDef_4 p n S (mvpolyPolyEvalDef_14 cc t Θ (𝒜.β f)) = wittRingHomDef_4 p n S (x (.inl (aux_sym_311.aux_decl_360 f b))) ^ (n * k) *
          wittRingHomDef_4 p n S (aux_sym_636 cc t 𝒜.D) * q i := fun i f b => by
      rw [h_step_37551, hQ i f, map_mul]
      linear_combination -(wittRingHomDef_4 p n S (x (.inl (aux_sym_311.aux_decl_360 f b))) ^ (n * k) *
        wittRingHomDef_4 p n S (mvpolyPolyEvalDef_14 cc t Θ (𝒜.β f)) *
        ev (aux_sym_1256.aux_sym_7932 p) _ (fun j => h_step_20719 * mvpolyPolyEvalDef_14 cc t Θ (𝒜.z f j)) (R i f)) * hd
    have hL : ∀ i (j : Fin 4) b, (∑ f, wittRingHomDef_4 p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (aux_sym_1256.aux_sym_7932 p) _ x (pull p _ n (aux_sym_7033 b f) (R' i f))) *
          ∏ f, wittRingHomDef_4 p n S (mvpolyPolyEvalDef_14 cc t Θ (𝒜.β f)) =
        wittRingHomDef_4 p n S (auxDef_8776 (n * k) (x ∘ Sum.inl) (aux_sym_636 cc t 𝒜.D) (fun f => mvpolyPolyEvalDef_14 cc t Θ (𝒜.β f)) j b) *
          q i := fun i j b => by
      simp only [auxDef_8776, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul, Function.comp_apply]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
      linear_combination (wittRingHomDef_4 p n S (x (.inl (.inr (.inl (f, j))))) *
        ∏ f' ∈ Finset.univ.erase f, wittRingHomDef_4 p n S (mvpolyPolyEvalDef_14 cc t Θ (𝒜.β f'))) * aux_sym_5369 i f b
    have aux_sym_8200 : ∏ f, wittRingHomDef_4 p n S (mvpolyPolyEvalDef_14 cc t Θ (𝒜.β f)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (wittRingHomDef_4 p n S)).ne_zero
    have h_step_8508 := congrArg (wittRingHomDef_4 p n S) aux_sym_4735
    have h_step_16967 := congrArg (wittRingHomDef_4 p n S) aux_sym_8526
    simp only [map_mul, map_add, map_pow, map_prod] at h_step_8508 h_step_16967
    have h_step_28025 : ∀ i (j : Fin 4) b, ev (aux_sym_1256.aux_sym_7932 p) _ x (sumDef_153 p _ n (ι := σ ⊕ ν) j b (R' i)) =
        ∑ f, wittRingHomDef_4 p n S (x (.inl (.inr (.inl (f, j))))) *
          ev (aux_sym_1256.aux_sym_7932 p) _ x (pull p _ n (aux_sym_7033 b f) (R' i f)) := fun i j b => by
      simp only [sumDef_153, map_sum, map_mul, aux_eq_lem_2330 hn]
    refine ⟨fun i => ?_, ?_⟩
    · rw [map_sub, map_mul, optionDef_148, optionDef_149, map_mul, map_add, map_mul, h_step_28025, h_step_28025, aux_eq_lem_2330 hn,
        aux_eq_lem_2330 hn, aux_eq_lem_2330 hn]
      refine (mul_left_inj' aux_sym_8200).1 ?_
      rw [zero_mul]
      linear_combination wittRingHomDef_4 p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
        wittRingHomDef_4 p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
        wittRingHomDef_4 p n S (x (.inl (.inr (.inr 0)))) * wittRingHomDef_4 p n S (x (.inr none)) * hL i 2 true +
        q i * h_step_8508
    ·
      have h_step_40096 : ev (aux_sym_1256.aux_sym_7932 p) _ x (aux_sym_5221 p _ n (β := auxDef_230 ζ φ) (specialize c' den)) =
          wittRingHomDef_4 p n S (aux_sym_636 cS (x ∘ Sum.inl) den) := by
        rw [aux_sym_5221, map_pow, coeff_of_witt_mvpoly_lem_2 hn Sum.inl, witt_alg_hom_of_mvpoly_lem_5]
        rfl
      have h_step_29025 := of_mvpoly_lem_300 (K := aux_sym_1256.aux_sym_7932 p) hn (fun l => t (.inl l)) h
      have h_step_15420 : ev (aux_sym_1256.aux_sym_7932 p) (fun _ : aux_sym_311 (σ ⊕ ν) φ ⊕ auxDef_230 ζ φ => n) x
          (aux_sym_2528 p _ _ (rename (fun s => Sum.inl (aux_sym_311.aux_sym_167 s)) (aux_sym_45 e h))) =
          wittRingHomDef_4 p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (A i) *
            q i := by
        rw [of_mvpoly_lem_300 hn, aeval_rename, aeval_eq_lem_106 he _ (fun l => wittRingHomDef_4 p n S (t (.inl l))) (fun l => by
          change wittRingHomDef_4 p n S (x (.inl (.inl (some (.inl l))))) =
            wittRingHomDef_4 p n S (x (.inl (.inl none))) * wittRingHomDef_4 p n S (t (.inl l))
          rw [ht', map_mul])]
        rw [← h_step_29025, h_step_19629]
        rfl
      have hAv : ∀ i, ev (aux_sym_1256.aux_sym_7932 p) _ x (pull p _ n Sum.inl (auxDef_1304 p _ n c' cof (A' i))) =
          wittRingHomDef_4 p n S (aux_sym_636 cS (x ∘ Sum.inl) cof) * (wittRingHomDef_4 p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (A i)) := fun i => by
        rw [(aux_sym_3375 _ Sum.inl_injective).2.2.1, auxDef_1304, map_mul, map_pow,
          coeff_of_witt_mvpoly_lem_2 hn (fun a => a), (aux_sym_3375 _ aux_injective_lem_175).2.2.1, witt_alg_hom_of_mvpoly_lem_5,
          (hA' i).2.2 S ((x ∘ Sum.inl) ∘ aux_sym_311.aux_sym_167) (fun l => t (.inl l)) (coeff_ne_zero_of_witt_lem hN)
            (fun l => ht' (.inl l))]
        rfl
      rw [map_sub, map_mul, h_step_40096, h_step_15420, map_sum]
      simp only [map_mul, hAv, optionDef_148, aux_eq_lem_2330 hn, h_step_28025]
      refine (mul_left_inj' aux_sym_8200).1 ?_
      rw [zero_mul]
      have hs : (∑ i, wittRingHomDef_4 p n S (aux_sym_636 cS (x ∘ Sum.inl) cof) * (wittRingHomDef_4 p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (A i)) * (wittRingHomDef_4 p n S (x (.inl (.inr (.inr 1)))) *
            ∑ f, wittRingHomDef_4 p n S (x (.inl (.inr (.inl (f, 2))))) *
              ev (aux_sym_1256.aux_sym_7932 p) _ x (pull p _ n (aux_sym_7033 true f) (R' i f)))) *
            ∏ f, wittRingHomDef_4 p n S (mvpolyPolyEvalDef_14 cc t Θ (𝒜.β f)) =
          wittRingHomDef_4 p n S (aux_sym_636 cS (x ∘ Sum.inl) cof) * wittRingHomDef_4 p n S (x (.inl (.inl none))) ^ (n * k) *
            wittRingHomDef_4 p n S (x (.inl (.inr (.inr 1)))) * wittRingHomDef_4 p n S (auxDef_8776 (n * k) (x ∘ Sum.inl)
              (aux_sym_636 cc t 𝒜.D) (fun f => mvpolyPolyEvalDef_14 cc t Θ (𝒜.β f)) 2 true) *
            ∑ i, ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (A i) * q i := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        linear_combination (wittRingHomDef_4 p n S (aux_sym_636 cS (x ∘ Sum.inl) cof) * wittRingHomDef_4 p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (A i) * wittRingHomDef_4 p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
      linear_combination (∑ i, ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (A i) *
        q i) * h_step_16967 - hs
  refine ⟨m, fun i => optionDef_148 p _ n (R' i), fun i => optionDef_149 p _ n (R' i),
    fun i => auxDef_1304 p _ n c' cof (A' i), aux_sym_45 e h, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    ne_zero_of_mvpoly_lem_31 he h0, aux_sym_301 he,
    of_witt_mvpoly_lem_8 fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine aux_sym_3449 (aux_sym_3570 (aux_mem_lem_555 hn τ _) (Submodule.sum_mem _ fun f _ =>
      aux_sym_3570 (aux_sym_3449 (aux_mem_lem_555 hn τ _) (hτ f).2.1) (h_step_8181 i f))) (le_of_eq ?_)
    ring
  · exact aux_sym_3449 (aux_sym_3570 (aux_mem_lem_1088 hn _) (h_step_39682 i 2 true)) (by linarith)
  · exact add_mem (aux_sym_3449 (h_step_39682 i 3 false) (by linarith))
      (aux_sym_3449 (aux_sym_3570 (aux_mem_lem_1088 hn _) (h_step_39682 i 2 true)) (by linarith))
  · refine aux_sym_3449 (aux_sym_3570 (coeff_mem_of_witt_mvpoly_lem_5 hn _)
      ((aux_sym_3375 _ aux_injective_lem_175).1 1 _ _ (by rw [Pi.one_comp]; exact AuxNs2845.aux_mem_lem_382 (hA' i).1))) ?_
    have := h_step_35305 (WittVector p (aux_sym_1256.aux_sym_7932 p)) c'
    have : ((specialize c' cof).totalDegree : ℝ) ≤ h_step_25116 := by exact_mod_cast this
    linarith
  · exact of_witt_mvpoly_lem_8 fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end Input

section AuxNs1028
variable {F : Type} [Field F] [NumberField F] {G : ℕ → ℕ}

private theorem aux_le_lem_3297 (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem aux_le_lem_674 (x : F) (m : ℕ) : ht (x ^ m) ≤ m * ht x := by
  induction m with
  | zero => simp [aux_sym_7452]
  | succ m ih =>
    rw [pow_succ]
    have := aux_sym_8418 (x ^ m) x
    push_cast
    linarith

private theorem sum_le_of_finset_lem_83 {ι : Type} (s : Finset ι) (y : ι → F) :
    ht (∑ i ∈ s, y i) ≤ ∑ i ∈ s, (Real.log 2 + ht (y i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_2091]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := aux_le_lem_992 (y a) (∑ i ∈ s, y i)
    linarith

private theorem le_of_mvpoly_lem_12 (hQ : numberFieldSumDef_3 G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : aux_sym_388 g P) (c : γ → F) (x : ι → F) :
    ht (aux_sym_636 c x P) ≤ G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) := by
  have h1 : aux_sym_388 g (1 : MvPolynomial (γ ⊕ ι) ℤ) := ⟨by simp, by simp [Nat.one_le_two_pow]⟩
  have h := hQ g F (γ ⊕ ι) (Sum.elim c x) (aux_sym_636 c x P) ⟨P, 1, hP, h1, by simp, by
    rw [map_one, one_mul]; rfl⟩
  simpa [Fintype.sum_sum_type] using h

private theorem le_of_mvpoly_poly_lem_12 (hQ : numberFieldSumDef_3 G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : AuxNs4315 g P) (c : γ → F) (x : ι → F)
    (ϑ : F) : ht (mvpolyPolyEvalDef_14 c x ϑ P) ≤
      (g + 1) * (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
  unfold mvpolyPolyEvalDef_14
  rw [Polynomial.eval₂_eq_sum_range]
  refine (sum_le_of_finset_lem_83 _ _).trans ?_
  have aux_sym_4395 := aux_le_lem_3297 ϑ
  have hS : 0 ≤ ∑ j, ht (c j) + ∑ l, ht (x l) :=
    add_nonneg (Finset.sum_nonneg fun j _ => aux_le_lem_3297 _) (Finset.sum_nonneg fun l _ => aux_le_lem_3297 _)
  have aux_sym_5417 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hX : 0 ≤ Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ := by positivity
  calc ∑ i ∈ Finset.range (P.natDegree + 1), (Real.log 2 + ht (aux_sym_636 c x (P.coeff i) * ϑ ^ i))
      ≤ ∑ _i ∈ Finset.range (P.natDegree + 1),
          (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 := aux_sym_8418 (aux_sym_636 c x (P.coeff i)) (ϑ ^ i)
        have h2 := le_of_mvpoly_lem_12 hQ (hP.2 i) c x
        have h3 := aux_le_lem_674 ϑ i
        have hi' : (i : ℝ) ≤ g := by
          have := Finset.mem_range.1 hi
          have := hP.1
          exact_mod_cast (by omega : i ≤ g)
        have h4 : (i : ℝ) * ht ϑ ≤ g * ht ϑ := mul_le_mul_of_nonneg_right hi' aux_sym_4395
        linarith
    _ = (P.natDegree + 1 : ℕ) * (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hX
        have := hP.1
        push_cast
        exact_mod_cast (by omega : P.natDegree + 1 ≤ g + 1)

end AuxNs1028

def auxDef_12796 (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  (g + 1) * (1 + G g * (1 + g + g * g) + g * g) + G g * (1 + g + g * g)

theorem le_of_number_field_mvpoly_lem_3 {F : Type} [Field F] [NumberField F] {G : ℕ → ℕ} (hQ : numberFieldSumDef_3 G)
    {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ} {D : MvPolynomial (γ ⊕ ι) ℤ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hD : aux_sym_388 g D) (hP : AuxNs4315 g P)
    (hγ : card γ ≤ g) (hι : card ι ≤ g) (c : γ → F) (x : ι → F) (ϑ : F) (J : ℝ) (aux_sym_5952 : 1 ≤ J)
    (hc : ∀ j, ht (c j) ≤ J) (hx : ∀ l, ht (x l) ≤ g * J) (aux_sym_4395 : ht ϑ ≤ g * J) :
    ht (mvpolyPolyEvalDef_14 c x ϑ P / aux_sym_636 c x D) ≤ auxDef_12796 G g * J := by
  have h_step_35628 : 0 ≤ J := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hγ' : (card γ : ℝ) ≤ g := by exact_mod_cast hγ
  have hι' : (card ι : ℝ) ≤ g := by exact_mod_cast hι
  have hSc : ∑ j, ht (c j) ≤ g * J := by
    calc ∑ j, ht (c j) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * J := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * J := mul_le_mul_of_nonneg_right hγ' h_step_35628
  have h_step_15048 : ∑ l, ht (x l) ≤ g * (g * J) := by
    calc ∑ l, ht (x l) ≤ ∑ _l : ι, (g : ℝ) * J := Finset.sum_le_sum fun l _ => hx l
      _ = card ι * (g * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * (g * J) := mul_le_mul_of_nonneg_right hι' (by positivity)
  have hA : 1 + (∑ j, ht (c j) + ∑ l, ht (x l)) ≤ (1 + g + g * g) * J := by nlinarith
  have h_step_41509 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have h_step_5078 := mul_le_mul_of_nonneg_left hA h_step_41509
  have hD' := le_of_mvpoly_lem_12 hQ hD c x
  have hR := le_of_mvpoly_poly_lem_12 hQ hP c x ϑ
  have aux_sym_5417 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h_step_6640 : (g : ℝ) * ht ϑ ≤ g * (g * J) := mul_le_mul_of_nonneg_left aux_sym_4395 hg0
  have aux_sym_7472 : Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ ≤
      (1 + G g * (1 + g + g * g) + g * g) * J := by nlinarith
  have hR' : ht (mvpolyPolyEvalDef_14 c x ϑ P) ≤ (g + 1) * ((1 + G g * (1 + g + g * g) + g * g) * J) :=
    hR.trans (mul_le_mul_of_nonneg_left aux_sym_7472 (by positivity))
  calc ht (mvpolyPolyEvalDef_14 c x ϑ P / aux_sym_636 c x D) ≤ ht (mvpolyPolyEvalDef_14 c x ϑ P) + ht (aux_sym_636 c x D) :=
        aux_le_lem_9477 _ _
    _ ≤ (g + 1) * ((1 + G g * (1 + g + g * g) + g * g) * J) + G g * ((1 + g + g * g) * J) :=
        add_le_add hR' (hD'.trans h_step_5078)
    _ = auxDef_12796 G g * J := by unfold auxDef_12796; push_cast; ring

end aux_sym_5167.aux_sym_311.AuxNs239
