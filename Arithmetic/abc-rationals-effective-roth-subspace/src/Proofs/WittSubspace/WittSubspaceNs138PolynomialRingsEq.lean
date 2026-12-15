import Proofs.WittSubspace.WittSubspaceNs138RationalMvpolyPoly66
import Proofs.WittSubspace.WittSubspaceNs60HomogenizePrimeCoeffLt

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial WittSubspaceNs526 Arithmetic2.V.EffectiveForm
open MatrixLinearNs370 (AlgClosureLoc6)

variable {p : ℕ} [Fact p.Prime]

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_466 {γ α R : Type} [CommRing R] (c : γ → R) (i : γ ⊕ α) (e : ℕ)
    (f : MvPolynomial (γ ⊕ α) ℤ) :
    WittSubspaceNs612.WittSubspaceNs60.specialize c (X i ^ e * f) = Sum.elim
        (fun j => C (c j)) X i ^ e * WittSubspaceNs612.WittSubspaceNs60.specialize c f := by
  simp [WittSubspaceNs612.WittSubspaceNs60.specialize]

private lemma deg_tot_deg_le_lem {γ α R : Type} [CommRing R] (c : γ → R)
    (s : γ ⊕ α →₀ ℕ) (k : ℤ) : (WittSubspaceNs612.WittSubspaceNs60.specialize c (monomial s k)).totalDegree ≤
        s.degree := by
  induction s using Finsupp.induction with
  | zero =>
    rw [monomial_zero', WittSubspaceNs612.WittSubspaceNs60.specialize, aeval_C, MvPolynomial.algebraMap_apply,
        totalDegree_C]
    exact Nat.zero_le _
  | single_add i e s _ _ ih =>
    rw [monomial_single_add, polynomial_rings_eq_of_mvpoly_poly_lem_466, map_add, Finsupp.degree_single]
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ih)
    rcases i with j | l
    · rw [Sum.elim_inl, ← map_pow, totalDegree_C]
      exact Nat.zero_le _
    · rw [Sum.elim_inr, X_pow_eq_monomial]
      exact (totalDegree_monomial_le _ _).trans (by simp)

private lemma tot_deg_le_of_mvpoly_poly_lem_66 {γ α R : Type} [CommRing R] (c : γ → R)
    (f : MvPolynomial (γ ⊕ α) ℤ) : (WittSubspaceNs612.WittSubspaceNs60.specialize c f).totalDegree ≤ f.totalDegree := by
  classical
  rw [f.as_sum, WittSubspaceNs612.WittSubspaceNs60.specialize, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  refine (deg_tot_deg_le_lem c s _).trans (le_totalDegree ?_)
  rwa [← f.as_sum]

private lemma witt_subspace_le_lem_1256 {a : ℕ} {G G' : ℕ → ℕ} (hG : CoreArithmeticNs24 a G G') {n k g : ℕ} (hn : n ≤ g)
    (hk : k ≤ g) : n * k + 2 + g ≤ G' g := by
  have h_le_hyp_5482 : ∀ b, (b + 2) ^ 2 ≤ G b := fun b => calc
    (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num : 2 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))
    _ = coreArithmeticDef_1626 a b := rfl
    _ ≤ G b := hG.1.2 b
  have coreArithmeticDef_2274 : id ≤ G := fun b => calc
    b ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ G b := h_le_hyp_5482 b
  calc n * k + 2 + g ≤ (g + 2) ^ 2 := by nlinarith [Nat.mul_le_mul hn hk]
    _ ≤ G g := h_le_hyp_5482 g
    _ ≤ G^[8] (G g) := Function.id_le_iterate_of_id_le coreArithmeticDef_2274 8 (G g)
    _ ≤ G' g := by rw [← Function.iterate_succ_apply]; exact hG.2 g

open Classical in
private theorem witt_subspace_prop_of_witt_mvpoly_lem_50 {γ σ ν ζ φ : Type} [Finite σ] [Finite ν] [Finite ζ] [Fintype φ]
    {𝒜 : WittSubspaceNs526 γ (σ ⊕ ν) ζ φ} {n k e : ℕ} {den cof : MvPolynomial (Option γ ⊕
        WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 (σ ⊕ ν) φ) ℤ}
    {num : WittSubspaceNs612.WittSubspaceNs60.WittSubspaceStruct232 ζ φ → MvPolynomial (Option γ ⊕ WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 (σ ⊕ ν)
        φ) ℤ} (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1)
    (hP : WittSubspaceNs612.WittSubspaceNs60.CoreArithmeticNs3336 𝒜 (n * k) e den cof num) {c' : Option γ → WittVector p (AlgClosureLoc6 p)}
    {c : γ → WittVector p (AlgClosureLoc6 p)} (hc : ∀ g, c' (some g) = c' none * c g) {m : ℕ}
    {A : Fin m → CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : σ => n} {R : Fin m → φ → CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : ζ => n}
    {h : MvPolynomial σ (AlgClosureLoc6 p)} (he : h.totalDegree ≤ e)
    (zmodDef_48 : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
      (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → ArtinGaloisNs1088 p ζ S),
      let c' := fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g)
      (mvpolyPolyDef_56 c' x 𝒜.D).coeff 0 ≠ 0 → mvpolyPolyDef_1012 c' x Θ 𝒜.W = 0 →
      (∀ f i, mvpolyPolyDef_56 c' x 𝒜.D * Z f i = mvpolyPolyDef_1012 c' x Θ (𝒜.z f i)) →
      (∀ f, mvpolyPolyDef_56 c' x 𝒜.D * β f = mvpolyPolyDef_1012 c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = mvpolyPolyDef_66 (β f) (R i f) (Z f)) ∧
        ev (AlgClosureLoc6 p) _ (fun l => x (.inl l)) (IsPolynomialRingsExistsPred102 p (fun _ : σ => n) _ h) =
          ∑ i, ev (AlgClosureLoc6 p) _ (fun l => x (.inl l)) (A i) * q i)
    (analyticMatrixDef : WittSubspaceNs940.InjStruct38 p (AlgClosureLoc6 p) n)
    {R' : Fin m → φ → WittSubspaceNs940.WittMvpolyPolyStruct12 (AlgClosureLoc6 p) n (Option ζ)} {A' : Fin m →
        WittSubspaceNs940.WittMvpolyPolyStruct12 (AlgClosureLoc6 p) n (Option σ)}
    (hR' : ∀ i f, ∀ (S : Type) [Field S] [Algebra (AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (Option ζ) S) (y : ArtinGaloisNs1088 p ζ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (AlgClosureLoc6 p) _ x (R' i f) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (AlgClosureLoc6 p) _ y (R i f))
    (hA' : ∀ i, ∀ (S : Type) [Field S] [Algebra (AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (Option σ) S) (y : ArtinGaloisNs1088 p σ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (AlgClosureLoc6 p) _ x (A' i) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (AlgClosureLoc6 p) _ y (A i))
    (S : Type) [Field S] [IsAlgClosed S] [Algebra (AlgClosureLoc6 p) S]
    (x : ArtinGaloisNs1088 p (WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 (σ ⊕ ν) φ ⊕ WittSubspaceNs612.WittSubspaceNs60.WittSubspaceStruct232 ζ φ) S)
    (h0 : (WittSubspaceNs940.wittMvpolyPolyDef_6 p _ (x ∘ Sum.inl) (WittSubspaceNs612.WittSubspaceNs60.specialize c' den)).coeff 0 ≠ 0)
    (hrel : ∀ l, WittSubspaceNs940.wittMvpolyPolyDef_6 p _ (x ∘ Sum.inl) (WittSubspaceNs612.WittSubspaceNs60.specialize c' den) * x (.inr
        l) =
      WittSubspaceNs940.wittMvpolyPolyDef_6 p _ (x ∘ Sum.inl) (WittSubspaceNs612.WittSubspaceNs60.specialize c' (num l))) :
    (∀ i, ev (AlgClosureLoc6 p) _ x (WittSubspaceNs612.WittSubspaceNs60.artinGaloisDef_1602 p _ n (R' i) -
      WittSubspaceNs612.WittSubspaceNs60.wittMvpolyPolyDef_44 p _ n (.inl (.inr (.inr 0))) * WittSubspaceNs612.WittSubspaceNs60.wittMvpolyPolyDef_82 p _ n (R'
          i)) = 0) ∧
    ev (AlgClosureLoc6 p) _ x (WittSubspaceNs940.coeffDef_18 p _ n (β := WittSubspaceNs612.WittSubspaceNs60.WittSubspaceStruct232 ζ φ)
        (WittSubspaceNs612.WittSubspaceNs60.specialize c' den) *
        IsPolynomialRingsExistsPred102 p _ _ (rename
                (fun s => Sum.inl (WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120.wittSubspaceDef_16 s))
                    (WittSubspaceNs612.WittSubspaceNs60.mvpolyPolyDef_10 e h)) -
      ∑ i, WittSubspaceNs940.matrixLinearDef_40 p _ n Sum.inl (WittSubspaceNs612.WittSubspaceNs60.wittMvpolyDef_4 p _ n c' cof (A' i)) *
          WittSubspaceNs612.WittSubspaceNs60.artinGaloisDef_1602 p _ n (R' i)) =
        0 := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ν
  have := Fintype.ofFinite ζ
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (AlgClosureLoc6 p) S).injective p
  simp only [WittSubspaceNs612.WittSubspaceNs60.witt_eq_of_mvpoly_lem_66] at h0 hrel
  set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c' g)
    with h_mem_hyp_1054
  set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g) with hcc
  have hden : IsUnit (mvpolyPolyDef_56 cS (x ∘ Sum.inl) den) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ h0
  obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
  obtain ⟨h_step_hyp_3002, h_step_hyp_8998⟩ := hN.exists_left_inv
  have h_step_hyp_60280 : h_step_hyp_3002 * x (.inl (.inl none)) = 1 := h_step_hyp_8998
  set t : σ ⊕ ν → WittVector p S := fun l => h_step_hyp_3002 * x (.inl (.inl (some l))) with h_step_hyp_29808
  have h_step_hyp_39990 : ∀ g, cS (some g) = cS none * cc g := fun g => by simp only [cS, cc, hc g, map_mul]
  have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
    simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * h_step_hyp_60280
  have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
  set Θ : WittVector p S := -mvpolyPolyDef_56 cc t (𝒜.W.coeff 0) with h_step_hyp_25954
  have hΘ : mvpolyPolyDef_1012 cc t Θ 𝒜.W = 0 := by
    rw [mvpolyPolyDef_1012, 𝒜.monic.eq_X_add_C hW]
    simp [h_step_hyp_25954]
  obtain ⟨hunit, coreArithmeticDef_2274, h_step_hyp_20072⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ h_step_hyp_39990 ht hΘ
  obtain ⟨-, -, hD, hB, h_eq_hyp_2426, -, -⟩ := hunit.1 hden
  obtain ⟨hz, val_fld_2826⟩ := (h_step_hyp_20072 hden (x ∘ Sum.inr)).1 hrel
  simp only [Function.comp_apply] at hz val_fld_2826 coreArithmeticDef_2274 h_eq_hyp_2426
  obtain ⟨h_witt_hyp_4, h_mem_hyp_990⟩ := hD.exists_left_inv
  obtain ⟨q, hq, h_step_hyp_41844⟩ := zmodDef_48 S t Θ (fun f => h_witt_hyp_4 * mvpolyPolyDef_1012 cc t Θ (𝒜.β f))
    (fun f j => h_witt_hyp_4 * mvpolyPolyDef_1012 cc t Θ (𝒜.z f j))
        (WittSubspaceNs612.WittSubspaceNs60.coeff_ne_zero_of_witt_prime_lem hD) hΘ
    (fun f j => WittSubspaceNs612.WittSubspaceNs60.witt_coeff_ne_zero_lem h_mem_hyp_990 _)
        (fun f => WittSubspaceNs612.WittSubspaceNs60.witt_coeff_ne_zero_lem h_mem_hyp_990 _)
  have hQ : ∀ i f, q i = WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (h_witt_hyp_4 * mvpolyPolyDef_1012 cc t Θ (𝒜.β f)) *
      ev (AlgClosureLoc6 p) _ (fun j => h_witt_hyp_4 * mvpolyPolyDef_1012 cc t Θ (𝒜.z f j)) (R i f) := fun i f => by
    rw [hq i f, mvpolyPolyDef_66, WittSubspaceNs612.WittSubspaceNs60.coeff_eq_of_witt_lem_56]
  have h_step_hyp_25176 : ∀ f b j, x (.inr (some (f, b, j))) =
      x (.inl (WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120.mvpolyPolyDerivDef_4 f b)) * (h_witt_hyp_4 * mvpolyPolyDef_1012 cc t Θ (𝒜.z f
          j)) := fun f b j => by
    linear_combination h_witt_hyp_4 * hz f b j - x (.inr (some (f, b, j))) * h_mem_hyp_990
  have h_supp_mem_hyp_58 : ∀ i f b, ev (AlgClosureLoc6 p) _ x (WittSubspaceNs940.matrixLinearDef_40 p _ n (WittSubspaceNs612.WittSubspaceNs60.injAbsDef_10 b f) (R' i
      f)) =
      WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (x (.inl (WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120.mvpolyPolyDerivDef_4 f b))) ^ (n * k) *
        ev (AlgClosureLoc6 p) _ (fun j => h_witt_hyp_4 * mvpolyPolyDef_1012 cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
    rw [(analyticMatrixDef _ (WittSubspaceNs612.WittSubspaceNs60.inj_abs_lt_lem_18 b f)).2.2.1 S x]
    exact hR' i f S (x ∘ WittSubspaceNs612.WittSubspaceNs60.injAbsDef_10 b f) _ (WittSubspaceNs612.WittSubspaceNs60.coeff_ne_zero_of_witt_prime_lem (h_eq_hyp_2426 f
        b)) (fun j => h_step_hyp_25176 f b j)
  have hd : WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S h_witt_hyp_4 * WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (mvpolyPolyDef_56 cc t 𝒜.D)
      = 1 := by
    rw [← map_mul, h_mem_hyp_990, map_one]
  have PolynomialRingsNs1186 : ∀ i f b, ev (AlgClosureLoc6 p) _ x (WittSubspaceNs940.matrixLinearDef_40 p _ n (WittSubspaceNs612.WittSubspaceNs60.injAbsDef_10 b f) (R' i
      f)) *
      WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (mvpolyPolyDef_1012 cc t Θ (𝒜.β f)) =
        WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (x (.inl (WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120.mvpolyPolyDerivDef_4 f b))) ^ (n * k) *
          WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (mvpolyPolyDef_56 cc t 𝒜.D) * q i :=
      fun i f b => by
    rw [h_supp_mem_hyp_58, hQ i f, map_mul]
    linear_combination -(WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (x (.inl (WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120.mvpolyPolyDerivDef_4 f
        b))) ^ (n * k) *
      WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (mvpolyPolyDef_1012 cc t Θ (𝒜.β f)) *
      ev (AlgClosureLoc6 p) _ (fun j => h_witt_hyp_4 * mvpolyPolyDef_1012 cc t Θ (𝒜.z f j)) (R i f)) * hd
  have hL : ∀ i (j : Fin 4) b, (∑ f, WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (x (.inl (.inr (.inl (f, j))))) *
      ev (AlgClosureLoc6 p) _ x (WittSubspaceNs940.matrixLinearDef_40 p _ n (WittSubspaceNs612.WittSubspaceNs60.injAbsDef_10 b f) (R' i f))) *
        ∏ f, WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (mvpolyPolyDef_1012 cc t Θ (𝒜.β f)) =
      WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (WittSubspaceNs612.WittSubspaceNs60.wittSubspaceDef_682 (n * k) (x ∘ Sum.inl) (mvpolyPolyDef_56
          cc t 𝒜.D)
          (fun f => mvpolyPolyDef_1012 cc t Θ (𝒜.β f)) j b) * q i := fun i j b => by
    simp only [WittSubspaceNs612.WittSubspaceNs60.wittSubspaceDef_682, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul,
      Function.comp_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
    linear_combination (WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (x (.inl (.inr (.inl (f, j))))) *
      ∏ f' ∈ Finset.univ.erase f, WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (mvpolyPolyDef_1012 cc t Θ (𝒜.β f')))
          * PolynomialRingsNs1186 i f b
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ f, WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (mvpolyPolyDef_1012 cc t Θ (𝒜.β f)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S)).ne_zero
  have h_step_hyp_9682 := congrArg (WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S) val_fld_2826
  have h_eq_hyp_2952 := congrArg (WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S) coreArithmeticDef_2274
  simp only [map_mul, map_add, map_pow, map_prod] at h_step_hyp_9682 h_eq_hyp_2952
  have h_step_hyp_31774 : ∀ i (j : Fin 4) b, ev (AlgClosureLoc6 p) _ x (WittSubspaceNs612.WittSubspaceNs60.mvpolyPolySumDef_68 p _ n (ι := σ ⊕ ν) j b (R'
      i)) =
      ∑ f, WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (AlgClosureLoc6 p) _ x (WittSubspaceNs940.matrixLinearDef_40 p _ n (WittSubspaceNs612.WittSubspaceNs60.injAbsDef_10 b f) (R' i f)) :=
            fun i j b => by
    simp only [WittSubspaceNs612.WittSubspaceNs60.mvpolyPolySumDef_68, map_sum, map_mul, WittSubspaceNs612.WittSubspaceNs60.artin_galois_eq_lem_1330 hn]
  refine ⟨fun i => ?_, ?_⟩
  · rw [map_sub, map_mul, WittSubspaceNs612.WittSubspaceNs60.artinGaloisDef_1602, WittSubspaceNs612.WittSubspaceNs60.wittMvpolyPolyDef_82, map_mul, map_add,
      map_mul, h_step_hyp_31774, h_step_hyp_31774,
      WittSubspaceNs612.WittSubspaceNs60.artin_galois_eq_lem_1330 hn, WittSubspaceNs612.WittSubspaceNs60.artin_galois_eq_lem_1330 hn, WittSubspaceNs612.WittSubspaceNs60.artin_galois_eq_lem_1330 hn]
    refine (mul_left_inj' mvpoly_poly_tot_deg_le_lem_206).1 ?_
    rw [zero_mul]
    linear_combination WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
      WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
      WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (x (.inl (.inr (.inr 0)))) * WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (x (.inr
          none)) * hL i 2 true +
      q i * h_step_hyp_9682
  ·
    have h_step_hyp_45426 : ev (AlgClosureLoc6 p) _ x (WittSubspaceNs940.coeffDef_18 p _ n (β := WittSubspaceNs612.WittSubspaceNs60.WittSubspaceStruct232 ζ
        φ) (WittSubspaceNs612.WittSubspaceNs60.specialize c' den)) =
        WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (mvpolyPolyDef_56 cS (x ∘ Sum.inl) den) := by
      rw [WittSubspaceNs940.coeffDef_18, map_pow, WittSubspaceNs612.WittSubspaceNs60.coeff_eq_of_witt_mvpoly_lem_10 hn Sum.inl,
          WittSubspaceNs612.WittSubspaceNs60.witt_eq_of_mvpoly_lem_66]
      rfl
    have h_tendsto_hyp_68 := WittSubspaceNs612.WittSubspaceNs60.coeff_eq_of_mvpoly_poly_lem_286 (K := AlgClosureLoc6 p) hn (fun l => t (.inl l)) h
    have h_step_hyp_17478 : ev (AlgClosureLoc6 p)
        (fun _ : WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 (σ ⊕ ν) φ ⊕ WittSubspaceNs612.WittSubspaceNs60.WittSubspaceStruct232 ζ φ => n) x
        (IsPolynomialRingsExistsPred102 p _ _ (rename
            (fun s => Sum.inl (WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120.wittSubspaceDef_16 s))
                (WittSubspaceNs612.WittSubspaceNs60.mvpolyPolyDef_10 e h))) =
        WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (AlgClosureLoc6 p) _
            (fun l => t (.inl l)) (A i) *
          q i := by
      rw [WittSubspaceNs612.WittSubspaceNs60.coeff_eq_of_mvpoly_poly_lem_286 hn, aeval_rename,
        WittSubspaceNs612.WittSubspaceNs60.artin_galois_eq_of_mvpoly_poly_lem_270 he _
            (fun l => WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (t (.inl l))) (fun l => by
        change WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (x (.inl (.inl (some (.inl l))))) =
          WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (x (.inl (.inl none))) * WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (t (.inl
              l))
        rw [ht', map_mul])]
      rw [← h_tendsto_hyp_68, h_step_hyp_41844]
      rfl
    have hAv : ∀ i, ev (AlgClosureLoc6 p) _ x (WittSubspaceNs940.matrixLinearDef_40 p _ n Sum.inl (WittSubspaceNs612.WittSubspaceNs60.wittMvpolyDef_4
        p _ n c' cof (A' i))) =
        WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (mvpolyPolyDef_56 cS (x ∘ Sum.inl) cof) *
          (WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (AlgClosureLoc6 p) _ (fun l => t (.inl l)) (A i)) := fun i => by
      rw [(analyticMatrixDef _ Sum.inl_injective).2.2.1, WittSubspaceNs612.WittSubspaceNs60.wittMvpolyDef_4, map_mul, map_pow,
        WittSubspaceNs612.WittSubspaceNs60.coeff_eq_of_witt_mvpoly_lem_10 hn
            (fun a => a), (analyticMatrixDef _ WittSubspaceNs612.WittSubspaceNs60.inj_abs_lt_lem_10).2.2.1,
        WittSubspaceNs612.WittSubspaceNs60.witt_eq_of_mvpoly_lem_66,
        hA' i S ((x ∘ Sum.inl) ∘ WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120.wittSubspaceDef_16)
            (fun l => t (.inl l)) (WittSubspaceNs612.WittSubspaceNs60.coeff_ne_zero_of_witt_prime_lem hN)
          (fun l => ht' (.inl l))]
      rfl
    rw [map_sub, map_mul, h_step_hyp_45426, h_step_hyp_17478, map_sum]
    simp only [map_mul, hAv, WittSubspaceNs612.WittSubspaceNs60.artinGaloisDef_1602, WittSubspaceNs612.WittSubspaceNs60.artin_galois_eq_lem_1330 hn, h_step_hyp_31774]
    refine (mul_left_inj' mvpoly_poly_tot_deg_le_lem_206).1 ?_
    rw [zero_mul]
    have hs : (∑ i, WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (mvpolyPolyDef_56 cS (x ∘ Sum.inl) cof) *
          (WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (AlgClosureLoc6 p) _
              (fun l => t (.inl l)) (A i)) *
                  (WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (x (.inl (.inr (.inr 1)))) *
          ∑ f, WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (x (.inl (.inr (.inl (f, 2))))) *
            ev (AlgClosureLoc6 p) _ x (WittSubspaceNs940.matrixLinearDef_40 p _ n (WittSubspaceNs612.WittSubspaceNs60.injAbsDef_10 true f) (R' i f))))
                *
          ∏ f, WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (mvpolyPolyDef_1012 cc t Θ (𝒜.β f)) =
        WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (mvpolyPolyDef_56 cS (x ∘ Sum.inl) cof) * WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p
            n S (x (.inl (.inl none))) ^ (n * k) *
          WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (x (.inl (.inr (.inr 1)))) * WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S
              (WittSubspaceNs612.WittSubspaceNs60.wittSubspaceDef_682 (n * k) (x ∘ Sum.inl)
            (mvpolyPolyDef_56 cc t 𝒜.D) (fun f => mvpolyPolyDef_1012 cc t Θ (𝒜.β f)) 2 true) *
          ∑ i, ev (AlgClosureLoc6 p) _ (fun l => t (.inl l)) (A i) * q i := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (mvpolyPolyDef_56 cS (x ∘ Sum.inl) cof) *
        WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (x (.inl (.inl none))) ^ (n * k) * ev (AlgClosureLoc6 p) _
            (fun l => t (.inl l)) (A i) *
        WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_4 p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
    linear_combination (∑ i, ev (AlgClosureLoc6 p) _ (fun l => t (.inl l)) (A i) * q i) * h_eq_hyp_2952 - hs

theorem CombinatoricsGraphNs718.witt_subspace_eq_lem_934 : MatrixLinearNs1300 IsWittPrimeNatDegLePred := by
  intro a G G' hG γ σ ν ζ φ _ _ _ _ _ 𝒜 n k e g den cof num hn hW hP hg _ _ h_eq_hyp_4600 _
    p _ c' c hc h_step_hyp_46968 τ s s' hs hτ k'' hk''
  obtain ⟨m, A, R, h, h0, he, h_step_hyp_11562, zmodDef_48⟩ := h_step_hyp_46968
  have hk : ((n * k + 2 + g : ℕ) : ℝ) ≤ k'' := by
    exact_mod_cast (witt_subspace_le_lem_1256 hG (by omega) (by omega)).trans hk''
  have analyticMatrixDef : WittSubspaceNs940.InjStruct38 p (AlgClosureLoc6 p) n := WittSubspaceNs972.prime_prop_lem_34 p (AlgClosureLoc6 p) n
  have h_step_hyp_50840 : WittSubspaceNs940.IsMvpolyPolyExistsPred64 p (AlgClosureLoc6 p) n := WittSubspaceNs972.clear p (AlgClosureLoc6 p) n
  choose R' hR' using fun i f => h_step_hyp_50840 (ζ := ζ) k (R i f) hn ((h_step_hyp_11562 i).2 f)
  choose A' hA' using fun i => h_step_hyp_50840 (ζ := σ) k (A i) hn (h_step_hyp_11562 i).1
  have key := witt_subspace_prop_of_witt_mvpoly_lem_50 hn hW hP hc he zmodDef_48 analyticMatrixDef
    (fun i f => (hR' i f).2.2) (fun i => (hA' i).2.2)
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have val_fld_4070 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_step_hyp_2952 : ∀ i f b, WittSubspaceNs940.matrixLinearDef_40 p _ n (WittSubspaceNs612.WittSubspaceNs60.injAbsDef_10 (ι := σ ⊕ ν) b f) (R'
      i f) ∈
      IsSubmoduleAbsLePred p (fun _ => n) (AlgClosureLoc6 p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (analyticMatrixDef _ (WittSubspaceNs612.WittSubspaceNs60.inj_abs_lt_lem_18 b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact PolynomialRingsNs940.matrix_linear_mem_lem_370 (hR' i f).1)
  have h_step_hyp_44948 : ∀ i j b, WittSubspaceNs612.WittSubspaceNs60.mvpolyPolySumDef_68 p (AlgClosureLoc6 p) n (ι := σ ⊕ ν) j b (R' i) ∈
      IsSubmoduleAbsLePred p (fun _ => n) (AlgClosureLoc6 p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => witt_subspace_mem_lem_190 (WittSubspaceNs612.WittSubspaceNs60.artin_galois_le_lem_1382 hn _) (h_step_hyp_2952 i f b)
  have h_step_hyp_9314 : ∀ i f, WittSubspaceNs940.matrixLinearDef_40 p _ n (WittSubspaceNs612.WittSubspaceNs60.injAbsDef_10 (ι := σ ⊕ ν) true f) (R'
      i f) ∈
      IsSubmoduleAbsLePred p (fun _ => n) (AlgClosureLoc6 p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (analyticMatrixDef _ (WittSubspaceNs612.WittSubspaceNs60.inj_abs_lt_lem_18 true f)).1 τ _ _
        (WittSubspaceNs612.WittSubspaceNs60.artin_galois_mem_lem_1048 (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  refine ⟨m,
      fun i => WittSubspaceNs612.WittSubspaceNs60.artinGaloisDef_1602 p _ n (R' i), fun i =>
          WittSubspaceNs612.WittSubspaceNs60.wittMvpolyPolyDef_82 p _ n (R' i),
    fun i => WittSubspaceNs612.WittSubspaceNs60.wittMvpolyDef_4 p _ n c' cof (A' i), WittSubspaceNs612.WittSubspaceNs60.mvpolyPolyDef_10 e h,
        fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    WittSubspaceNs612.WittSubspaceNs60.artin_galois_ne_zero_of_mvpoly_poly_lem_42 he h0, WittSubspaceNs612.WittSubspaceNs60.polynomial_rings_le_of_poly_lem he,
    WittSubspaceNs612.WittSubspaceNs60.artin_galois_prop_of_witt_mvpoly_lem_6 fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine WittSubspaceNs612.WittSubspaceNs60.witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (WittSubspaceNs612.WittSubspaceNs60.artin_galois_mem_lem_290 hn τ _)
        (Submodule.sum_mem _ fun f _ =>
      witt_subspace_mem_lem_190 (WittSubspaceNs612.WittSubspaceNs60.witt_subspace_mem_lem_182 (WittSubspaceNs612.WittSubspaceNs60.artin_galois_mem_lem_290 hn τ _) (hτ f).2.1)
          (h_step_hyp_9314 i f))) (le_of_eq ?_)
    ring
  · exact WittSubspaceNs612.WittSubspaceNs60.witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (WittSubspaceNs612.WittSubspaceNs60.artin_galois_le_lem_1382 hn _) (h_step_hyp_44948 i 2
      true)) (by linarith)
  · exact add_mem (WittSubspaceNs612.WittSubspaceNs60.witt_subspace_mem_lem_182 (h_step_hyp_44948 i 3 false) (by linarith))
      (WittSubspaceNs612.WittSubspaceNs60.witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (WittSubspaceNs612.WittSubspaceNs60.artin_galois_le_lem_1382 hn _) (h_step_hyp_44948 i 2
          true)) (by linarith))
  · refine WittSubspaceNs612.WittSubspaceNs60.witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (WittSubspaceNs612.WittSubspaceNs60.coeff_mem_of_witt_mvpoly_lem_10 hn _)
      ((analyticMatrixDef _ WittSubspaceNs612.WittSubspaceNs60.inj_abs_lt_lem_10).1 1 _ _ (by
        rw [Pi.one_comp]; exact PolynomialRingsNs940.matrix_linear_mem_lem_370 (hA' i).1))) ?_
    have : ((WittSubspaceNs612.WittSubspaceNs60.specialize c' cof).totalDegree : ℝ) ≤ g := by
      exact_mod_cast (tot_deg_le_of_mvpoly_poly_lem_66 c' cof).trans h_eq_hyp_4600.1
    linarith
  · exact WittSubspaceNs612.WittSubspaceNs60.artin_galois_prop_of_witt_mvpoly_lem_6 fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
