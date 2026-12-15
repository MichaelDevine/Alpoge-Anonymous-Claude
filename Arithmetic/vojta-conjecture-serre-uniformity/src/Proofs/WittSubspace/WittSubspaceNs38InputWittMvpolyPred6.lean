import Proofs.WittSubspace.WittSubspaceNs38MvpolyPolyIdeal
import Proofs.WittSubspace.WittSubspaceNs64MvpolyPoly66
import Proofs.ArtinGalois.ArtinGaloisHomogenizeNsHomogenizeWittCoeff4Copy2
import Proofs.AbelianHeights.WittSubspaceNs60HeightFinrankLt70
import Proofs.WittSubspace.WittSubspaceNs60WittSubspaceLePart2
import Proofs.WittSubspace.WittSubspaceNs60LawsPolynomialRingsLe
import Proofs.MatrixLinear.PolynomialRingsNs70WittSubspaceMem
import Proofs.ArtinGalois.WittSubspaceNs60WittSubspaceMem
import Proofs.PolynomialRings.WittSubspaceNs60PolynomialRingsEq
import Proofs.CoreArithmetic.VCoreArithmeticEqPart4

noncomputable section
namespace Arithmetic2.WittSubspaceNs64.WittSubspaceNs38
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module AbcStatement Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Height
open V V.WittSubspaceNs60
open V.WittSubspaceNs60.ArtinGaloisHomogenizeNs V.WittSubspaceNs60.WittSubspaceWeightNs6
open V.EffectiveForm V.EffectiveForm.PolynomialRingsNs52
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)
open Fintype (card)


def IsWittMvpolyPropPred6 {p : ℕ} [Fact p.Prime] {n m : ℕ} {γ σ ν ζ φ : Type}
    (𝒜 : CombinatoricsGraphNs30 γ (σ ⊕ ν) ζ φ) (c : γ → WittVector p (AlgClosureLoc6 p)) (A : Fin m → CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : σ => n)
    (R : Fin m → φ → CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : ζ => n) (h : MvPolynomial σ (AlgClosureLoc6 p)) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
    (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → ArtinGaloisNs1088 p ζ S),
    let c' := fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g)
    (abelianHeightsDef_36 c' x 𝒜.D).coeff 0 ≠ 0 → mvpolyPolyDef_1352 c' x Θ 𝒜.W = 0 →
    (∀ f i, abelianHeightsDef_36 c' x 𝒜.D * Z f i = mvpolyPolyDef_1352 c' x Θ (𝒜.z f i)) →
    (∀ f, abelianHeightsDef_36 c' x 𝒜.D * β f = mvpolyPolyDef_1352 c' x Θ (𝒜.β f)) →
    ∃ q : Fin m → S, (∀ i f, q i = mvpolyPolyDef_66 (β f) (R i f) (Z f)) ∧
      ev (AlgClosureLoc6 p) _ (fun l => x (.inl l)) (IsPolynomialRingsExistsPred102 p (fun _ : σ => n) _ h) =
        ∑ i, ev (AlgClosureLoc6 p) _ (fun l => x (.inl l)) (A i) * q i

section Input

open Classical in
theorem witt_subspace_prop_of_mvpoly_poly_lem_280 (core_arithmetic_eq_lem_14920 : PolynomialRingsNs54) {γ σ ν ζ φ : Type}
    [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : CombinatoricsGraphNs30 γ (σ ⊕ ν) ζ φ) (n k e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ WittSubspaceNs60.WittSubspaceNs64 (σ ⊕ ν) φ) ℤ)
    (num : WittSubspaceStruct6 ζ φ → MvPolynomial (Option γ ⊕ WittSubspaceNs60.WittSubspaceNs64 (σ ⊕ ν) φ) ℤ) (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1) (hP : CoreArithmeticNs3336 𝒜 (n * k) e den cof num) (h_step_hyp_28406 : ℕ)
    (h_step_hyp_40012 : ∀ (R : Type) [CommRing R] (c : Option γ → R), (specialize c cof).totalDegree ≤ h_step_hyp_28406) :
    ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (AlgClosureLoc6 p))
      (c : γ → WittVector p (AlgClosureLoc6 p)),
      (∀ g, c' (some g) = c' none * c g) → ∀ (m : ℕ) (A : Fin m → CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : σ => n)
      (R : Fin m → φ → CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : ζ => n) (h : MvPolynomial σ (AlgClosureLoc6 p)), h ≠ 0 →
      h.totalDegree ≤ e →
      (∀ i, A i ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ ∀ f, R i f ∈ IsSubmoduleAbsLePred p _ _ 1 k) → IsWittMvpolyPropPred6 𝒜 c A R h →
      ∀ (τ : WittSubspaceNs60.WittSubspaceNs64 (σ ⊕ ν) φ ⊕ WittSubspaceStruct6 ζ φ → ℝ) (s s' : ℝ), 0 ≤ s →
      (∀ f, τ (.inl (WittSubspaceNs60.WittSubspaceNs64.mvpolyPolyDerivDef_4 f true)) ≤ s ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧
        ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
      ∀ k'' ≥ n * k + 2 + h_step_hyp_28406, AbelianHeightsStateNs p _ n (specialize c' den) (fun l => specialize c' (num l))
        WittSubspaceNs60.WittSubspaceNs64.wittSubspaceDef_16 (.inr (.inr 0)) τ (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k'' := by
  intro p _ c' c hc m A R h h0 he h_step_hyp_11562 zmodDef_48 τ s s' hs hτ k'' hk''
  obtain ⟨-, -, -, analyticMatrixDef, h_step_hyp_50840⟩ := core_arithmetic_eq_lem_14920 p (MatrixLinearNs370.AlgClosureLoc6 p) n
  choose R' hR' using fun i f => h_step_hyp_50840 k (R i f) hn ((h_step_hyp_11562 i).2 f)
  choose A' hA' using fun i => h_step_hyp_50840 k (A i) hn (h_step_hyp_11562 i).1
  have hk : ((n * k + 2 + h_step_hyp_28406 : ℕ) : ℝ) ≤ k'' := by exact_mod_cast hk''
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have val_fld_4070 : (0 : ℝ) ≤ h_step_hyp_28406 := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_step_hyp_2952 : ∀ i f b, pull p _ n (injAbsDef_10 (ι := σ ⊕ ν) b f) (R' i f) ∈
      IsSubmoduleAbsLePred p (fun _ => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (analyticMatrixDef _ (inj_abs_lt_lem_18 b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact PolynomialRingsNs940.matrix_linear_mem_lem_370 (hR' i f).1)
  have h_step_hyp_44948 : ∀ i j b, mvpolyPolySumDef_68 p (MatrixLinearNs370.AlgClosureLoc6 p) n (ι := σ ⊕ ν) j b (R' i) ∈
      IsSubmoduleAbsLePred p (fun _ => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => witt_subspace_mem_lem_190 (artin_galois_le_lem_1382 hn _) (h_step_hyp_2952 i f b)
  have h_step_hyp_9314 : ∀ i f, pull p _ n (injAbsDef_10 (ι := σ ⊕ ν) true f) (R' i f) ∈
      IsSubmoduleAbsLePred p (fun _ => n) (MatrixLinearNs370.AlgClosureLoc6 p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (analyticMatrixDef _ (inj_abs_lt_lem_18 true f)).1 τ _ _ (artin_galois_mem_lem_1048 (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  have key : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S]
      (x : ArtinGaloisNs1088 p (WittSubspaceNs64 (σ ⊕ ν) φ ⊕ WittSubspaceStruct6 ζ φ) S),
      (wittMvpolyPolyDef_6 p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0 →
      (∀ l, wittMvpolyPolyDef_6 p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
        wittMvpolyPolyDef_6 p _ (x ∘ Sum.inl) (specialize c' (num l))) →
      (∀ i, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (artinGaloisDef_1602 p _ n (R' i) -
        wittMvpolyPolyDef_44 p _ n (.inl (.inr (.inr 0))) * wittMvpolyPolyDef_82 p _ n (R' i)) = 0) ∧
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (coeffDef_64 p _ n (β := WittSubspaceStruct6 ζ φ) (specialize c' den) *
          IsPolynomialRingsExistsPred102 p _ _ (rename (fun s => Sum.inl (WittSubspaceNs64.wittSubspaceDef_16 s)) (mvpolyPolyDef_10 e h)) -
        ∑ i, pull p _ n Sum.inl (wittMvpolyDef_4 p _ n c' cof (A' i)) * artinGaloisDef_1602 p _ n (R' i)) = 0 := by
    intro S _ _ _ x h0 hrel
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S).injective p
    simp only [witt_eq_of_mvpoly_lem_66] at h0 hrel
    set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S) (c' g) with h_mem_hyp_1054
    set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S) (c g) with hcc
    have hden : IsUnit (abelianHeightsDef_36 cS (x ∘ Sum.inl) den) := WittVector.isUnit_of_coeff_zero_ne_zero _ h0
    obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
    obtain ⟨h_step_hyp_3002, h_step_hyp_8998⟩ := hN.exists_left_inv
    have h_step_hyp_60280 : h_step_hyp_3002 * x (.inl (.inl none)) = 1 := h_step_hyp_8998
    set t : σ ⊕ ν → WittVector p S := fun l => h_step_hyp_3002 * x (.inl (.inl (some l))) with h_step_hyp_29808
    have h_step_hyp_39990 : ∀ g, cS (some g) = cS none * cc g := fun g => by simp only [cS, cc, hc g, map_mul]
    have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
      simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * h_step_hyp_60280
    have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
    set Θ : WittVector p S := -abelianHeightsDef_36 cc t (𝒜.W.coeff 0) with h_step_hyp_25954
    have hΘ : mvpolyPolyDef_1352 cc t Θ 𝒜.W = 0 := by
      rw [mvpolyPolyDef_1352, 𝒜.monic.eq_X_add_C hW]
      simp [h_step_hyp_25954]
    obtain ⟨hunit, coreArithmeticDef_2274, h_step_hyp_20072⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ h_step_hyp_39990 ht hΘ
    obtain ⟨-, -, hD, hB, h_eq_hyp_2426, -, -⟩ := hunit.1 hden
    obtain ⟨hz, val_fld_2826⟩ := (h_step_hyp_20072 hden (x ∘ Sum.inr)).1 hrel
    simp only [Function.comp_apply] at hz val_fld_2826 coreArithmeticDef_2274 h_eq_hyp_2426
    obtain ⟨h_witt_hyp_4, h_mem_hyp_990⟩ := hD.exists_left_inv
    obtain ⟨q, hqv, h_le_hyp_5456⟩ := zmodDef_48 S t Θ (fun f => h_witt_hyp_4 * mvpolyPolyDef_1352 cc t Θ (𝒜.β f))
      (fun f j => h_witt_hyp_4 * mvpolyPolyDef_1352 cc t Θ (𝒜.z f j)) (coeff_ne_zero_of_witt_prime_lem hD) hΘ
      (fun f j => witt_coeff_ne_zero_lem h_mem_hyp_990 _) (fun f => witt_coeff_ne_zero_lem h_mem_hyp_990 _)
    have hQ : ∀ i f, q i = wittCoeffDef_4 p n S (h_witt_hyp_4 * mvpolyPolyDef_1352 cc t Θ (𝒜.β f)) *
        ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun j => h_witt_hyp_4 * mvpolyPolyDef_1352 cc t Θ (𝒜.z f j)) (R i f) := fun i f => hqv i f
    have h_step_hyp_25176 : ∀ f b j, x (.inr (some (f, b, j))) =
        x (.inl (WittSubspaceNs64.mvpolyPolyDerivDef_4 f b)) * (h_witt_hyp_4 * mvpolyPolyDef_1352 cc t Θ (𝒜.z f j)) := fun f b j => by
      linear_combination h_witt_hyp_4 * hz f b j - x (.inr (some (f, b, j))) * h_mem_hyp_990
    have h_supp_mem_hyp_58 : ∀ i f b, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (pull p _ n (injAbsDef_10 b f) (R' i f)) =
        wittCoeffDef_4 p n S (x (.inl (WittSubspaceNs64.mvpolyPolyDerivDef_4 f b))) ^ (n * k) *
          ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun j => h_witt_hyp_4 * mvpolyPolyDef_1352 cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
      rw [(analyticMatrixDef _ (inj_abs_lt_lem_18 b f)).2.2.1 S x]
      exact (hR' i f).2.2 S (x ∘ injAbsDef_10 b f) _ (coeff_ne_zero_of_witt_prime_lem (h_eq_hyp_2426 f b)) (fun j => h_step_hyp_25176 f b j)
    have hd : wittCoeffDef_4 p n S h_witt_hyp_4 * wittCoeffDef_4 p n S (abelianHeightsDef_36 cc t 𝒜.D) = 1 := by
      rw [← map_mul, h_mem_hyp_990, map_one]
    have PolynomialRingsNs1186 : ∀ i f b, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (pull p _ n (injAbsDef_10 b f) (R' i f)) *
        wittCoeffDef_4 p n S (mvpolyPolyDef_1352 cc t Θ (𝒜.β f)) = wittCoeffDef_4 p n S (x (.inl (WittSubspaceNs64.mvpolyPolyDerivDef_4 f b))) ^ (n * k) *
          wittCoeffDef_4 p n S (abelianHeightsDef_36 cc t 𝒜.D) * q i := fun i f b => by
      rw [h_supp_mem_hyp_58, hQ i f, map_mul]
      linear_combination -(wittCoeffDef_4 p n S (x (.inl (WittSubspaceNs64.mvpolyPolyDerivDef_4 f b))) ^ (n * k) *
        wittCoeffDef_4 p n S (mvpolyPolyDef_1352 cc t Θ (𝒜.β f)) *
        ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun j => h_witt_hyp_4 * mvpolyPolyDef_1352 cc t Θ (𝒜.z f j)) (R i f)) * hd
    have hL : ∀ i (j : Fin 4) b, (∑ f, wittCoeffDef_4 p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (pull p _ n (injAbsDef_10 b f) (R' i f))) *
          ∏ f, wittCoeffDef_4 p n S (mvpolyPolyDef_1352 cc t Θ (𝒜.β f)) =
        wittCoeffDef_4 p n S (wittSubspaceDef_682 (n * k) (x ∘ Sum.inl) (abelianHeightsDef_36 cc t 𝒜.D) (fun f => mvpolyPolyDef_1352 cc t Θ (𝒜.β f)) j b) *
          q i := fun i j b => by
      simp only [wittSubspaceDef_682, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul, Function.comp_apply]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
      linear_combination (wittCoeffDef_4 p n S (x (.inl (.inr (.inl (f, j))))) *
        ∏ f' ∈ Finset.univ.erase f, wittCoeffDef_4 p n S (mvpolyPolyDef_1352 cc t Θ (𝒜.β f'))) * PolynomialRingsNs1186 i f b
    have mvpoly_poly_tot_deg_le_lem_206 : ∏ f, wittCoeffDef_4 p n S (mvpolyPolyDef_1352 cc t Θ (𝒜.β f)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (wittCoeffDef_4 p n S)).ne_zero
    have h_step_hyp_9682 := congrArg (wittCoeffDef_4 p n S) val_fld_2826
    have h_eq_hyp_2952 := congrArg (wittCoeffDef_4 p n S) coreArithmeticDef_2274
    simp only [map_mul, map_add, map_pow, map_prod] at h_step_hyp_9682 h_eq_hyp_2952
    have h_step_hyp_31774 : ∀ i (j : Fin 4) b, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (mvpolyPolySumDef_68 p _ n (ι := σ ⊕ ν) j b (R' i)) =
        ∑ f, wittCoeffDef_4 p n S (x (.inl (.inr (.inl (f, j))))) *
          ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (pull p _ n (injAbsDef_10 b f) (R' i f)) := fun i j b => by
      simp only [mvpolyPolySumDef_68, map_sum, map_mul, artin_galois_eq_lem_1330 hn]
    refine ⟨fun i => ?_, ?_⟩
    · rw [map_sub, map_mul, artinGaloisDef_1602, wittMvpolyPolyDef_82, map_mul, map_add, map_mul, h_step_hyp_31774, h_step_hyp_31774, artin_galois_eq_lem_1330 hn,
        artin_galois_eq_lem_1330 hn, artin_galois_eq_lem_1330 hn]
      refine (mul_left_inj' mvpoly_poly_tot_deg_le_lem_206).1 ?_
      rw [zero_mul]
      linear_combination wittCoeffDef_4 p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
        wittCoeffDef_4 p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
        wittCoeffDef_4 p n S (x (.inl (.inr (.inr 0)))) * wittCoeffDef_4 p n S (x (.inr none)) * hL i 2 true +
        q i * h_step_hyp_9682
    ·
      have h_step_hyp_45426 : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (coeffDef_64 p _ n (β := WittSubspaceStruct6 ζ φ) (specialize c' den)) =
          wittCoeffDef_4 p n S (abelianHeightsDef_36 cS (x ∘ Sum.inl) den) := by
        rw [coeffDef_64, map_pow, coeff_eq_of_witt_mvpoly_lem_10 hn Sum.inl, witt_eq_of_mvpoly_lem_66]
        rfl
      have h_tendsto_hyp_68 := coeff_eq_of_mvpoly_poly_lem_286 (K := MatrixLinearNs370.AlgClosureLoc6 p) hn (fun l => t (.inl l)) h
      have h_step_hyp_17478 : ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : WittSubspaceNs64 (σ ⊕ ν) φ ⊕ WittSubspaceStruct6 ζ φ => n) x
          (IsPolynomialRingsExistsPred102 p _ _ (rename (fun s => Sum.inl (WittSubspaceNs64.wittSubspaceDef_16 s)) (mvpolyPolyDef_10 e h))) =
          wittCoeffDef_4 p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => t (.inl l)) (A i) *
            q i := by
        rw [coeff_eq_of_mvpoly_poly_lem_286 hn, aeval_rename, artin_galois_eq_of_mvpoly_poly_lem_270 he _ (fun l => wittCoeffDef_4 p n S (t (.inl l))) (fun l => by
          change wittCoeffDef_4 p n S (x (.inl (.inl (some (.inl l))))) =
            wittCoeffDef_4 p n S (x (.inl (.inl none))) * wittCoeffDef_4 p n S (t (.inl l))
          rw [ht', map_mul])]
        rw [← h_tendsto_hyp_68, h_le_hyp_5456]
        rfl
      have hAv : ∀ i, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (pull p _ n Sum.inl (wittMvpolyDef_4 p _ n c' cof (A' i))) =
          wittCoeffDef_4 p n S (abelianHeightsDef_36 cS (x ∘ Sum.inl) cof) * (wittCoeffDef_4 p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => t (.inl l)) (A i)) := fun i => by
        rw [(analyticMatrixDef _ Sum.inl_injective).2.2.1, wittMvpolyDef_4, map_mul, map_pow,
          coeff_eq_of_witt_mvpoly_lem_10 hn (fun a => a), (analyticMatrixDef _ inj_abs_lt_lem_10).2.2.1, witt_eq_of_mvpoly_lem_66,
          (hA' i).2.2 S ((x ∘ Sum.inl) ∘ WittSubspaceNs64.wittSubspaceDef_16) (fun l => t (.inl l)) (coeff_ne_zero_of_witt_prime_lem hN)
            (fun l => ht' (.inl l))]
        rfl
      rw [map_sub, map_mul, h_step_hyp_45426, h_step_hyp_17478, map_sum]
      simp only [map_mul, hAv, artinGaloisDef_1602, artin_galois_eq_lem_1330 hn, h_step_hyp_31774]
      refine (mul_left_inj' mvpoly_poly_tot_deg_le_lem_206).1 ?_
      rw [zero_mul]
      have hs : (∑ i, wittCoeffDef_4 p n S (abelianHeightsDef_36 cS (x ∘ Sum.inl) cof) * (wittCoeffDef_4 p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => t (.inl l)) (A i)) * (wittCoeffDef_4 p n S (x (.inl (.inr (.inr 1)))) *
            ∑ f, wittCoeffDef_4 p n S (x (.inl (.inr (.inl (f, 2))))) *
              ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (pull p _ n (injAbsDef_10 true f) (R' i f)))) *
            ∏ f, wittCoeffDef_4 p n S (mvpolyPolyDef_1352 cc t Θ (𝒜.β f)) =
          wittCoeffDef_4 p n S (abelianHeightsDef_36 cS (x ∘ Sum.inl) cof) * wittCoeffDef_4 p n S (x (.inl (.inl none))) ^ (n * k) *
            wittCoeffDef_4 p n S (x (.inl (.inr (.inr 1)))) * wittCoeffDef_4 p n S (wittSubspaceDef_682 (n * k) (x ∘ Sum.inl)
              (abelianHeightsDef_36 cc t 𝒜.D) (fun f => mvpolyPolyDef_1352 cc t Θ (𝒜.β f)) 2 true) *
            ∑ i, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => t (.inl l)) (A i) * q i := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        linear_combination (wittCoeffDef_4 p n S (abelianHeightsDef_36 cS (x ∘ Sum.inl) cof) * wittCoeffDef_4 p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => t (.inl l)) (A i) * wittCoeffDef_4 p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
      linear_combination (∑ i, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => t (.inl l)) (A i) *
        q i) * h_eq_hyp_2952 - hs
  refine ⟨m, fun i => artinGaloisDef_1602 p _ n (R' i), fun i => wittMvpolyPolyDef_82 p _ n (R' i),
    fun i => wittMvpolyDef_4 p _ n c' cof (A' i), mvpolyPolyDef_10 e h, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    artin_galois_ne_zero_of_mvpoly_poly_lem_42 he h0, polynomial_rings_le_of_poly_lem he,
    artin_galois_prop_of_witt_mvpoly_lem_6 fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (artin_galois_mem_lem_290 hn τ _) (Submodule.sum_mem _ fun f _ =>
      witt_subspace_mem_lem_190 (witt_subspace_mem_lem_182 (artin_galois_mem_lem_290 hn τ _) (hτ f).2.1) (h_step_hyp_9314 i f))) (le_of_eq ?_)
    ring
  · exact witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (artin_galois_le_lem_1382 hn _) (h_step_hyp_44948 i 2 true)) (by linarith)
  · exact add_mem (witt_subspace_mem_lem_182 (h_step_hyp_44948 i 3 false) (by linarith))
      (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (artin_galois_le_lem_1382 hn _) (h_step_hyp_44948 i 2 true)) (by linarith))
  · refine witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (coeff_mem_of_witt_mvpoly_lem_10 hn _)
      ((analyticMatrixDef _ inj_abs_lt_lem_10).1 1 _ _ (by rw [Pi.one_comp]; exact PolynomialRingsNs940.matrix_linear_mem_lem_370 (hA' i).1))) ?_
    have := h_step_hyp_40012 (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) c'
    have : ((specialize c' cof).totalDegree : ℝ) ≤ h_step_hyp_28406 := by exact_mod_cast this
    linarith
  · exact artin_galois_prop_of_witt_mvpoly_lem_6 fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end Input

section Heights
variable {F : Type} [Field F] [NumberField F] {G : ℕ → ℕ}

private theorem log_height_le_lem_44 (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem abs_le_lem_162 (x : F) (m : ℕ) : ht (x ^ m) ≤ m * ht x := by
  induction m with
  | zero => simp [log_height_log_eq_zero_lem_2]
  | succ m ih =>
    rw [pow_succ]
    have := log_height_le_lem_132 (x ^ m) x
    push_cast
    linarith

private theorem log_sum_le_lem_126 {ι : Type} (s : Finset ι) (y : ι → F) :
    ht (∑ i ∈ s, y i) ≤ ∑ i ∈ s, (Real.log 2 + ht (y i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpoly_poly_sum_ne_zero_lem_2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := log_le_lem_156 (y a) (∑ i ∈ s, y i)
    linarith

private theorem sum_le_of_mvpoly_poly_lem_6 (hQ : IsSumLePred28 G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded2 g P) (c : γ → F) (x : ι → F) :
    ht (abelianHeightsDef_36 c x P) ≤ G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) := by
  have h1 : Bounded2 g (1 : MvPolynomial (γ ⊕ ι) ℤ) := ⟨by simp, by simp [Nat.one_le_two_pow]⟩
  have h := hQ g F (γ ⊕ ι) (Sum.elim c x) (abelianHeightsDef_36 c x P) ⟨P, 1, hP, h1, by simp, by
    rw [map_one, one_mul]; rfl⟩
  simpa [Fintype.sum_sum_type] using h

private theorem log_sum_le_of_mvpoly_poly_lem (hQ : IsSumLePred28 G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : PolynomialRingsNs1488 g P) (c : γ → F) (x : ι → F)
    (ϑ : F) : ht (mvpolyPolyDef_1352 c x ϑ P) ≤
      (g + 1) * (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
  unfold mvpolyPolyDef_1352
  rw [Polynomial.eval₂_eq_sum_range]
  refine (log_sum_le_lem_126 _ _).trans ?_
  have val_fld_2606 := log_height_le_lem_44 ϑ
  have hS : 0 ≤ ∑ j, ht (c j) + ∑ l, ht (x l) :=
    add_nonneg (Finset.sum_nonneg fun j _ => log_height_le_lem_44 _) (Finset.sum_nonneg fun l _ => log_height_le_lem_44 _)
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hX : 0 ≤ Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ := by positivity
  calc ∑ i ∈ Finset.range (P.natDegree + 1), (Real.log 2 + ht (abelianHeightsDef_36 c x (P.coeff i) * ϑ ^ i))
      ≤ ∑ _i ∈ Finset.range (P.natDegree + 1),
          (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 := log_height_le_lem_132 (abelianHeightsDef_36 c x (P.coeff i)) (ϑ ^ i)
        have h2 := sum_le_of_mvpoly_poly_lem_6 hQ (hP.2 i) c x
        have h3 := abs_le_lem_162 ϑ i
        have hi' : (i : ℝ) ≤ g := by
          have := Finset.mem_range.1 hi
          have := hP.1
          exact_mod_cast (by omega : i ≤ g)
        have h4 : (i : ℝ) * ht ϑ ≤ g * ht ϑ := mul_le_mul_of_nonneg_right hi' val_fld_2606
        linarith
    _ = (P.natDegree + 1 : ℕ) * (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hX
        have := hP.1
        push_cast
        exact_mod_cast (by omega : P.natDegree + 1 ≤ g + 1)

end Heights

def IsMvpolyPolyLePred80 (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  (g + 1) * (1 + G g * (1 + g + g * g) + g * g) + G g * (1 + g + g * g)

theorem witt_subspace_le_of_mvpoly_poly_lem_14 {F : Type} [Field F] [NumberField F] {G : ℕ → ℕ} (hQ : IsSumLePred28 G)
    {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ} {D : MvPolynomial (γ ⊕ ι) ℤ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hD : Bounded2 g D) (hP : PolynomialRingsNs1488 g P)
    (hγ : card γ ≤ g) (hι : card ι ≤ g) (c : γ → F) (x : ι → F) (ϑ : F) (J : ℝ) (matrix_eq_zero_lem_168 : 1 ≤ J)
    (hc : ∀ j, ht (c j) ≤ J) (hx : ∀ l, ht (x l) ≤ g * J) (val_fld_2606 : ht ϑ ≤ g * J) :
    ht (mvpolyPolyDef_1352 c x ϑ P / abelianHeightsDef_36 c x D) ≤ IsMvpolyPolyLePred80 G g * J := by
  have h_lt_hyp_1466 : 0 ≤ J := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hγ' : (card γ : ℝ) ≤ g := by exact_mod_cast hγ
  have hι' : (card ι : ℝ) ≤ g := by exact_mod_cast hι
  have hSc : ∑ j, ht (c j) ≤ g * J := by
    calc ∑ j, ht (c j) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * J := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * J := mul_le_mul_of_nonneg_right hγ' h_lt_hyp_1466
  have h_sum_hyp_82 : ∑ l, ht (x l) ≤ g * (g * J) := by
    calc ∑ l, ht (x l) ≤ ∑ _l : ι, (g : ℝ) * J := Finset.sum_le_sum fun l _ => hx l
      _ = card ι * (g * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * (g * J) := mul_le_mul_of_nonneg_right hι' (by positivity)
  have hA : 1 + (∑ j, ht (c j) + ∑ l, ht (x l)) ≤ (1 + g + g * g) * J := by nlinarith
  have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have h_mem_hyp_440 := mul_le_mul_of_nonneg_left hA h_ne_zero_hyp_1506
  have hD' := sum_le_of_mvpoly_poly_lem_6 hQ hD c x
  have hR := log_sum_le_of_mvpoly_poly_lem hQ hP c x ϑ
  have diff_on_diff_exists_lem_8 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h_le_hyp_1770 : (g : ℝ) * ht ϑ ≤ g * (g * J) := mul_le_mul_of_nonneg_left val_fld_2606 hg0
  have core_arithmetic_prop_lem_2620 : Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ ≤
      (1 + G g * (1 + g + g * g) + g * g) * J := by nlinarith
  have hR' : ht (mvpolyPolyDef_1352 c x ϑ P) ≤ (g + 1) * ((1 + G g * (1 + g + g * g) + g * g) * J) :=
    hR.trans (mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 (by positivity))
  calc ht (mvpolyPolyDef_1352 c x ϑ P / abelianHeightsDef_36 c x D) ≤ ht (mvpolyPolyDef_1352 c x ϑ P) + ht (abelianHeightsDef_36 c x D) :=
        log_height_le_lem_150 _ _
    _ ≤ (g + 1) * ((1 + G g * (1 + g + g * g) + g * g) * J) + G g * ((1 + g + g * g) * J) :=
        add_le_add hR' (hD'.trans h_mem_hyp_440)
    _ = IsMvpolyPolyLePred80 G g * J := by unfold IsMvpolyPolyLePred80; push_cast; ring

end Arithmetic2.WittSubspaceNs64.WittSubspaceNs38
