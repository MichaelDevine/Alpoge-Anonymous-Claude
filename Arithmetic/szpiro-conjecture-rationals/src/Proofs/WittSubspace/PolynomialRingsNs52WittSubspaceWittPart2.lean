module
public import Proofs.WittSubspace.PolynomialRingsNs52PolynomialRingsNs1084
public import Proofs.ArtinGalois.ArtinGaloisHomogenizeNsHomogenizeWittCoeff4

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.V Arithmetic2.V.WittSubspaceNs60
open Arithmetic2.V.WittSubspaceNs60.ArtinGaloisHomogenizeNs
open MatrixLinearNs370 (AlgClosureLoc6)

variable {p : ℕ} [Fact p.Prime]

open Classical in
private theorem witt_subspace_prop_of_witt_mvpoly_lem_50 {γ σ ν ζ φ : Type} [Finite σ] [Finite ν] [Finite ζ] [Fintype φ]
    {𝒜 : CombinatoricsGraphNs30 γ (σ ⊕ ν) ζ φ} {n k e : ℕ} {den cof : MvPolynomial (Option γ ⊕ WittSubspaceNs64 (σ ⊕ ν) φ) ℤ}
    {num : WittSubspaceStruct6 ζ φ → MvPolynomial (Option γ ⊕ WittSubspaceNs64 (σ ⊕ ν) φ) ℤ} (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1)
    (hP : CoreArithmeticNs3336 𝒜 (n * k) e den cof num) {c' : Option γ → WittVector p (AlgClosureLoc6 p)}
    {c : γ → WittVector p (AlgClosureLoc6 p)} (hc : ∀ g, c' (some g) = c' none * c g) {m : ℕ}
    {Q A : Fin m → MatrixLinearNs166 (AlgClosureLoc6 p) n σ} {R : Fin m → φ → MatrixLinearNs166 (AlgClosureLoc6 p) n ζ}
    {h : MvPolynomial σ (AlgClosureLoc6 p)} (he : h.totalDegree ≤ e) (h_step_hyp_40868 : IsPolynomialRingsExistsPred102 p _ _ h = ∑ i, A i * Q i)
    (formHeight : ∀ i f, 𝒜.PolynomialRingsNs232 p n c f (Q i) (R i f)) (analyticMatrixDef : InjStruct36 p (AlgClosureLoc6 p) n)
    {R' : Fin m → φ → MatrixLinearNs166 (AlgClosureLoc6 p) n (Option ζ)} {A' : Fin m → MatrixLinearNs166 (AlgClosureLoc6 p) n (Option σ)}
    (hR' : ∀ i f, ∀ (S : Type) [Field S] [Algebra (AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (Option ζ) S) (y : ArtinGaloisNs1088 p ζ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (AlgClosureLoc6 p) _ x (R' i f) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (AlgClosureLoc6 p) _ y (R i f))
    (hA' : ∀ i, ∀ (S : Type) [Field S] [Algebra (AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (Option σ) S) (y : ArtinGaloisNs1088 p σ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (AlgClosureLoc6 p) _ x (A' i) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (AlgClosureLoc6 p) _ y (A i))
    (S : Type) [Field S] [IsAlgClosed S] [Algebra (AlgClosureLoc6 p) S]
    (x : ArtinGaloisNs1088 p (WittSubspaceNs64 (σ ⊕ ν) φ ⊕ WittSubspaceStruct6 ζ φ) S)
    (h0 : (wittMvpolyPolyDef_6 p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0)
    (hrel : ∀ l, wittMvpolyPolyDef_6 p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
      wittMvpolyPolyDef_6 p _ (x ∘ Sum.inl) (specialize c' (num l))) :
    (∀ i, ev (AlgClosureLoc6 p) _ x (artinGaloisDef_1602 p _ n (R' i) -
      wittMvpolyPolyDef_44 p _ n (.inl (.inr (.inr 0))) * wittMvpolyPolyDef_82 p _ n (R' i)) = 0) ∧
    ev (AlgClosureLoc6 p) _ x (coeffDef_64 p _ n (β := WittSubspaceStruct6 ζ φ) (specialize c' den) *
        IsPolynomialRingsExistsPred102 p _ _ (rename (fun s => Sum.inl (WittSubspaceNs64.wittSubspaceDef_16 s)) (mvpolyPolyDef_10 e h)) -
      ∑ i, pull p _ n Sum.inl (wittMvpolyDef_4 p _ n c' cof (A' i)) * artinGaloisDef_1602 p _ n (R' i)) =
        0 := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ν
  have := Fintype.ofFinite ζ
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (AlgClosureLoc6 p) S).injective p
  simp only [witt_eq_of_mvpoly_lem_66] at h0 hrel
  set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c' g)
    with h_mem_hyp_1054
  set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g) with hcc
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
  have hQ : ∀ i f, ev (AlgClosureLoc6 p) _ (fun l => t (.inl l)) (Q i) =
      wittCoeffDef_4 p n S (h_witt_hyp_4 * mvpolyPolyDef_1352 cc t Θ (𝒜.β f)) *
        ev (AlgClosureLoc6 p) _ (fun j => h_witt_hyp_4 * mvpolyPolyDef_1352 cc t Θ (𝒜.z f j)) (R i f) := fun i f =>
    formHeight i f S t Θ _ _ (coeff_ne_zero_of_witt_prime_lem hD) hΘ
      (fun j => witt_coeff_ne_zero_lem h_mem_hyp_990 _) (witt_coeff_ne_zero_lem h_mem_hyp_990 _)
  have h_step_hyp_25176 : ∀ f b j, x (.inr (some (f, b, j))) =
      x (.inl (WittSubspaceNs64.mvpolyPolyDerivDef_4 f b)) * (h_witt_hyp_4 * mvpolyPolyDef_1352 cc t Θ (𝒜.z f j)) := fun f b j => by
    linear_combination h_witt_hyp_4 * hz f b j - x (.inr (some (f, b, j))) * h_mem_hyp_990
  have h_supp_mem_hyp_58 : ∀ i f b, ev (AlgClosureLoc6 p) _ x (pull p _ n (injAbsDef_10 b f) (R' i f)) =
      wittCoeffDef_4 p n S (x (.inl (WittSubspaceNs64.mvpolyPolyDerivDef_4 f b))) ^ (n * k) *
        ev (AlgClosureLoc6 p) _ (fun j => h_witt_hyp_4 * mvpolyPolyDef_1352 cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
    rw [(analyticMatrixDef _ (inj_abs_lt_lem_18 b f)).2.2.1 S x]
    exact hR' i f S (x ∘ injAbsDef_10 b f) _ (coeff_ne_zero_of_witt_prime_lem (h_eq_hyp_2426 f b)) (fun j => h_step_hyp_25176 f b j)
  have hd : wittCoeffDef_4 p n S h_witt_hyp_4 * wittCoeffDef_4 p n S (abelianHeightsDef_36 cc t 𝒜.D) = 1 := by
    rw [← map_mul, h_mem_hyp_990, map_one]
  have PolynomialRingsNs1186 : ∀ i f b, ev (AlgClosureLoc6 p) _ x (pull p _ n (injAbsDef_10 b f) (R' i f)) *
      wittCoeffDef_4 p n S (mvpolyPolyDef_1352 cc t Θ (𝒜.β f)) =
        wittCoeffDef_4 p n S (x (.inl (WittSubspaceNs64.mvpolyPolyDerivDef_4 f b))) ^ (n * k) *
          wittCoeffDef_4 p n S (abelianHeightsDef_36 cc t 𝒜.D) * ev (AlgClosureLoc6 p) _ (fun l => t (.inl l)) (Q i) :=
      fun i f b => by
    rw [h_supp_mem_hyp_58, hQ i f, map_mul]
    linear_combination -(wittCoeffDef_4 p n S (x (.inl (WittSubspaceNs64.mvpolyPolyDerivDef_4 f b))) ^ (n * k) *
      wittCoeffDef_4 p n S (mvpolyPolyDef_1352 cc t Θ (𝒜.β f)) *
      ev (AlgClosureLoc6 p) _ (fun j => h_witt_hyp_4 * mvpolyPolyDef_1352 cc t Θ (𝒜.z f j)) (R i f)) * hd
  have hL : ∀ i (j : Fin 4) b, (∑ f, wittCoeffDef_4 p n S (x (.inl (.inr (.inl (f, j))))) *
      ev (AlgClosureLoc6 p) _ x (pull p _ n (injAbsDef_10 b f) (R' i f))) *
        ∏ f, wittCoeffDef_4 p n S (mvpolyPolyDef_1352 cc t Θ (𝒜.β f)) =
      wittCoeffDef_4 p n S (wittSubspaceDef_682 (n * k) (x ∘ Sum.inl) (abelianHeightsDef_36 cc t 𝒜.D)
          (fun f => mvpolyPolyDef_1352 cc t Θ (𝒜.β f)) j b) *
        ev (AlgClosureLoc6 p) _ (fun l => t (.inl l)) (Q i) := fun i j b => by
    simp only [wittSubspaceDef_682, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul,
      Function.comp_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
    linear_combination (wittCoeffDef_4 p n S (x (.inl (.inr (.inl (f, j))))) *
      ∏ f' ∈ Finset.univ.erase f, wittCoeffDef_4 p n S (mvpolyPolyDef_1352 cc t Θ (𝒜.β f'))) * PolynomialRingsNs1186 i f b
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ f, wittCoeffDef_4 p n S (mvpolyPolyDef_1352 cc t Θ (𝒜.β f)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (wittCoeffDef_4 p n S)).ne_zero
  have h_step_hyp_9682 := congrArg (wittCoeffDef_4 p n S) val_fld_2826
  have h_eq_hyp_2952 := congrArg (wittCoeffDef_4 p n S) coreArithmeticDef_2274
  simp only [map_mul, map_add, map_pow, map_prod] at h_step_hyp_9682 h_eq_hyp_2952
  have h_step_hyp_31774 : ∀ i (j : Fin 4) b, ev (AlgClosureLoc6 p) _ x (mvpolyPolySumDef_68 p _ n (ι := σ ⊕ ν) j b (R' i)) =
      ∑ f, wittCoeffDef_4 p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (AlgClosureLoc6 p) _ x (pull p _ n (injAbsDef_10 b f) (R' i f)) := fun i j b => by
    simp only [mvpolyPolySumDef_68, map_sum, map_mul, artin_galois_eq_lem_1330 hn]
  refine ⟨fun i => ?_, ?_⟩
  · rw [map_sub, map_mul, artinGaloisDef_1602, wittMvpolyPolyDef_82, map_mul, map_add, map_mul, h_step_hyp_31774, h_step_hyp_31774,
      artin_galois_eq_lem_1330 hn, artin_galois_eq_lem_1330 hn, artin_galois_eq_lem_1330 hn]
    refine (mul_left_inj' mvpoly_poly_tot_deg_le_lem_206).1 ?_
    rw [zero_mul]
    linear_combination wittCoeffDef_4 p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
      wittCoeffDef_4 p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
      wittCoeffDef_4 p n S (x (.inl (.inr (.inr 0)))) * wittCoeffDef_4 p n S (x (.inr none)) * hL i 2 true +
      ev (AlgClosureLoc6 p) _ (fun l => t (.inl l)) (Q i) * h_step_hyp_9682
  ·
    have h_step_hyp_45426 : ev (AlgClosureLoc6 p) _ x (coeffDef_64 p _ n (β := WittSubspaceStruct6 ζ φ) (specialize c' den)) =
        wittCoeffDef_4 p n S (abelianHeightsDef_36 cS (x ∘ Sum.inl) den) := by
      rw [coeffDef_64, map_pow, coeff_eq_of_witt_mvpoly_lem_10 hn Sum.inl, witt_eq_of_mvpoly_lem_66]
      rfl
    have h_tendsto_hyp_68 := coeff_eq_of_mvpoly_poly_lem_286 (K := AlgClosureLoc6 p) hn (fun l => t (.inl l)) h
    have h_step_hyp_17478 : ev (AlgClosureLoc6 p) (fun _ : WittSubspaceNs64 (σ ⊕ ν) φ ⊕ WittSubspaceStruct6 ζ φ => n) x
        (IsPolynomialRingsExistsPred102 p _ _ (rename (fun s => Sum.inl (WittSubspaceNs64.wittSubspaceDef_16 s)) (mvpolyPolyDef_10 e h))) =
        wittCoeffDef_4 p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (AlgClosureLoc6 p) _ (fun l => t (.inl l)) (A i) *
          ev (AlgClosureLoc6 p) _ (fun l => t (.inl l)) (Q i) := by
      rw [coeff_eq_of_mvpoly_poly_lem_286 hn, aeval_rename,
        artin_galois_eq_of_mvpoly_poly_lem_270 he _ (fun l => wittCoeffDef_4 p n S (t (.inl l))) (fun l => by
        change wittCoeffDef_4 p n S (x (.inl (.inl (some (.inl l))))) =
          wittCoeffDef_4 p n S (x (.inl (.inl none))) * wittCoeffDef_4 p n S (t (.inl l))
        rw [ht', map_mul])]
      rw [← h_tendsto_hyp_68, h_step_hyp_40868, map_sum]
      simp only [map_mul]
      rfl
    have hAv : ∀ i, ev (AlgClosureLoc6 p) _ x (pull p _ n Sum.inl (wittMvpolyDef_4 p _ n c' cof (A' i))) =
        wittCoeffDef_4 p n S (abelianHeightsDef_36 cS (x ∘ Sum.inl) cof) *
          (wittCoeffDef_4 p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (AlgClosureLoc6 p) _ (fun l => t (.inl l)) (A i)) := fun i => by
      rw [(analyticMatrixDef _ Sum.inl_injective).2.2.1, wittMvpolyDef_4, map_mul, map_pow,
        coeff_eq_of_witt_mvpoly_lem_10 hn (fun a => a), (analyticMatrixDef _ inj_abs_lt_lem_10).2.2.1,
        witt_eq_of_mvpoly_lem_66,
        hA' i S ((x ∘ Sum.inl) ∘ WittSubspaceNs64.wittSubspaceDef_16) (fun l => t (.inl l)) (coeff_ne_zero_of_witt_prime_lem hN)
          (fun l => ht' (.inl l))]
      rfl
    rw [map_sub, map_mul, h_step_hyp_45426, h_step_hyp_17478, map_sum]
    simp only [map_mul, hAv, artinGaloisDef_1602, artin_galois_eq_lem_1330 hn, h_step_hyp_31774]
    refine (mul_left_inj' mvpoly_poly_tot_deg_le_lem_206).1 ?_
    rw [zero_mul]
    have hs : (∑ i, wittCoeffDef_4 p n S (abelianHeightsDef_36 cS (x ∘ Sum.inl) cof) *
          (wittCoeffDef_4 p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (AlgClosureLoc6 p) _ (fun l => t (.inl l)) (A i)) * (wittCoeffDef_4 p n S (x (.inl (.inr (.inr 1)))) *
          ∑ f, wittCoeffDef_4 p n S (x (.inl (.inr (.inl (f, 2))))) *
            ev (AlgClosureLoc6 p) _ x (pull p _ n (injAbsDef_10 true f) (R' i f)))) *
          ∏ f, wittCoeffDef_4 p n S (mvpolyPolyDef_1352 cc t Θ (𝒜.β f)) =
        wittCoeffDef_4 p n S (abelianHeightsDef_36 cS (x ∘ Sum.inl) cof) * wittCoeffDef_4 p n S (x (.inl (.inl none))) ^ (n * k) *
          wittCoeffDef_4 p n S (x (.inl (.inr (.inr 1)))) * wittCoeffDef_4 p n S (wittSubspaceDef_682 (n * k) (x ∘ Sum.inl)
            (abelianHeightsDef_36 cc t 𝒜.D) (fun f => mvpolyPolyDef_1352 cc t Θ (𝒜.β f)) 2 true) *
          ∑ i, ev (AlgClosureLoc6 p) _ (fun l => t (.inl l)) (A i) *
            ev (AlgClosureLoc6 p) _ (fun l => t (.inl l)) (Q i) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (wittCoeffDef_4 p n S (abelianHeightsDef_36 cS (x ∘ Sum.inl) cof) *
        wittCoeffDef_4 p n S (x (.inl (.inl none))) ^ (n * k) * ev (AlgClosureLoc6 p) _ (fun l => t (.inl l)) (A i) *
        wittCoeffDef_4 p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
    linear_combination (∑ i, ev (AlgClosureLoc6 p) _ (fun l => t (.inl l)) (A i) *
      ev (AlgClosureLoc6 p) _ (fun l => t (.inl l)) (Q i)) * h_eq_hyp_2952 - hs

private theorem witt_subspace_le_lem_1248 {G G' : ℕ → ℕ} (hG : Lift G G') {n k g : ℕ} (hn : n ≤ g)
    (hk : k ≤ g) : n * k + 2 + g ≤ G' g := by
  have coreArithmeticDef_2274 : id ≤ G := fun b => calc
    b ≤ 2 ^ b := Nat.lt_two_pow_self.le
    _ ≤ (b + 2) ^ (b + 2) := (Nat.pow_le_pow_left (by omega) b).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G b := hG.1.2 b
  calc n * k + 2 + g ≤ (g + 2) ^ 2 := by nlinarith [Nat.mul_le_mul hn hk]
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G g := hG.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le coreArithmeticDef_2274 98 (G g)
    _ ≤ G' g := by rw [← Function.iterate_succ_apply]; exact hG.2 g

open Classical in
theorem witt_subspace_eq_lem_3364 : IsWittSubspaceEqPred610 := by
  intro core_arithmetic_eq_lem_14920 G G' hG bound γ σ ν ζ φ _ _ _ _ 𝒜 n k e g den cof num hn hW hP hg _ _ h_eq_hyp_4600 _
    p _ c' c hc m Q A R h h0 he h_step_hyp_40868 h_step_hyp_11562 τ s s' hs hτ k'' hk''
  have h_step_hyp_40012 := (bound (Option γ) (WittSubspaceNs64 (σ ⊕ ν) φ) cof g h_eq_hyp_4600).1
  have hk : ((n * k + 2 + g : ℕ) : ℝ) ≤ k'' := by
    exact_mod_cast (witt_subspace_le_lem_1248 hG (by omega) (by omega)).trans hk''
  obtain ⟨-, -, -, analyticMatrixDef, h_step_hyp_50840⟩ := core_arithmetic_eq_lem_14920 p (AlgClosureLoc6 p) n
  choose R' hR' using fun i f => h_step_hyp_50840 k (R i f) hn ((h_step_hyp_11562 i).2 f).1
  choose A' hA' using fun i => h_step_hyp_50840 k (A i) hn (h_step_hyp_11562 i).1
  have key := witt_subspace_prop_of_witt_mvpoly_lem_50 hn hW hP hc he h_step_hyp_40868 (fun i f => ((h_step_hyp_11562 i).2 f).2) analyticMatrixDef
    (fun i f => (hR' i f).2.2) (fun i => (hA' i).2.2)
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have val_fld_4070 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_step_hyp_2952 : ∀ i f b, pull p _ n (injAbsDef_10 (ι := σ ⊕ ν) b f) (R' i f) ∈
      IsSubmoduleAbsLePred p (fun _ => n) (AlgClosureLoc6 p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (analyticMatrixDef _ (inj_abs_lt_lem_18 b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact PolynomialRingsNs940.matrix_linear_mem_lem_370 (hR' i f).1)
  have h_step_hyp_44948 : ∀ i j b, mvpolyPolySumDef_68 p (AlgClosureLoc6 p) n (ι := σ ⊕ ν) j b (R' i) ∈
      IsSubmoduleAbsLePred p (fun _ => n) (AlgClosureLoc6 p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => witt_subspace_mem_lem_190 (artin_galois_le_lem_1382 hn _) (h_step_hyp_2952 i f b)
  have h_step_hyp_9314 : ∀ i f, pull p _ n (injAbsDef_10 (ι := σ ⊕ ν) true f) (R' i f) ∈
      IsSubmoduleAbsLePred p (fun _ => n) (AlgClosureLoc6 p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (analyticMatrixDef _ (inj_abs_lt_lem_18 true f)).1 τ _ _ (artin_galois_mem_lem_1048 (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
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
      ((analyticMatrixDef _ inj_abs_lt_lem_10).1 1 _ _ (by
        rw [Pi.one_comp]; exact PolynomialRingsNs940.matrix_linear_mem_lem_370 (hA' i).1))) ?_
    have : ((specialize c' cof).totalDegree : ℝ) ≤ g := by
      exact_mod_cast h_step_hyp_40012 (WittVector p (AlgClosureLoc6 p)) c'
    linarith
  · exact artin_galois_prop_of_witt_mvpoly_lem_6 fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
