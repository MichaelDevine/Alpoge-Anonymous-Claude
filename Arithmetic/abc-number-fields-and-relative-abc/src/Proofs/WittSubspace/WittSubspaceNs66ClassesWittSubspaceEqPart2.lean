import Proofs.WittSubspace.WittSubspaceNs66AtPrimeWittSubspaceAtPart2
import Proofs.WittSubspace.WittSubspaceNs48TowerPrime202

section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.PolynomialRingsNs52 Arithmetic2.V.WittSubspaceNs48
open Arithmetic2.V.WittSubspaceNs48.WittSubspaceMainNs2 Arithmetic2.V.WittSubspaceNs48.WittSubspaceTowerNs
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80 PolynomialRingsNs1582)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

section Classes
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : WittSubspaceAtPrimeNs Φ η ψ ζ)

private theorem witt_subspace_eq_lem_2594 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (v : Φ → R)
    (u : η → Rˣ)
    (μ : Φ × (η → ℤ)) :
    prodDef_142 (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) μ = φ (prodDef_142 v u μ) := by
  simp only [prodDef_142, map_mul]
  congr 1
  have h := Units.coe_map (φ : R →* R') (∏ j, u j ^ μ.2 j)
  rw [MonoidHom.coe_coe] at h
  rw [← h, map_prod]
  simp only [map_zpow]

private theorem witt_subspace_eq_lem_2890 {R : Type} [CommRing R] (v w : Φ → R) (u : η → Rˣ) (μ : Φ × (η → ℤ)) :
    prodDef_142 (v * w) u μ = prodDef_142 v u μ * prodDef_142 w 1 μ := by
  simp only [prodDef_142, Pi.mul_apply, Pi.one_apply, one_zpow, Finset.prod_const_one, Units.val_one,
      mul_one]
  ring

private theorem witt_subspace_eq_lem_872 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (b D : ℕ)
    (v : Φ → R)
    (u : η → Rˣ) (f : ψ × Φ) :
    𝒞.wittSubspaceDef_800 b D (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) f =
        φ (𝒞.wittSubspaceDef_800 b D v u f) := by
  simp only [WittSubspaceAtPrimeNs.wittSubspaceDef_800, WittSubspaceAtPrimeNs.wittSubspaceDef_534, witt_subspace_eq_lem_2594, map_mul, map_pow]

private theorem witt_subspace_eq_lem_3572 {R : Type} [CommRing R] (b D : ℕ) (v w : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ) :
    𝒞.wittSubspaceDef_800 b D (v * w) u f = 𝒞.wittSubspaceDef_800 b D v u f * 𝒞.wittSubspaceDef_800 b D w 1 f := by
  simp only [WittSubspaceAtPrimeNs.wittSubspaceDef_800, WittSubspaceAtPrimeNs.wittSubspaceDef_534, witt_subspace_eq_lem_2890, Pi.mul_apply]
  ring

private theorem witt_subspace_eq_lem_116 {R : Type} [CommRing R] (b D D' : ℕ) (v : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ) :
    𝒞.wittSubspaceDef_800 b (D + D') v u f = 𝒞.wittSubspaceDef_800 b D v u f * v f.2 ^ D' := by
  simp only [WittSubspaceAtPrimeNs.wittSubspaceDef_800, pow_add]
  ring

private theorem witt_subspace_eq_lem_3060 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (inv : Φ → Φ)
    (v : Φ → R)
    (u : η → Rˣ) (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    𝒞.wittPrimeDef_16 inv (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) f i =
      φ (𝒞.wittPrimeDef_16 inv v u f i) := by
  rcases i with i | (_ | g)
  · simp only [WittSubspaceAtPrimeNs.wittPrimeDef_16, Sum.elim_inl, WittSubspaceAtPrimeNs.wittSubspaceDef_20]
    cases 𝒞.z f.1 i with
    | none => simp
    | some μ => simp only [Option.elim, witt_subspace_eq_lem_2594]
  · simp [WittSubspaceAtPrimeNs.wittPrimeDef_16]
  · simp [WittSubspaceAtPrimeNs.wittPrimeDef_16]

private theorem witt_subspace_eq_lem_2664 {R : Type} [CommRing R] (inv : Φ → Φ) (v w : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ)
    (i : ζ ⊕ Option Φ) :
    𝒞.wittPrimeDef_16 inv (v * w) u f i = 𝒞.wittPrimeDef_16 inv v u f i * 𝒞.wittPrimeDef_16 inv w 1 f i := by
  rcases i with i | (_ | g)
  · simp only [WittSubspaceAtPrimeNs.wittPrimeDef_16, Sum.elim_inl, WittSubspaceAtPrimeNs.wittSubspaceDef_20]
    cases 𝒞.z f.1 i with
    | none => simp
    | some μ => simp only [Option.elim, witt_subspace_eq_lem_2890]
  · simp only [WittSubspaceAtPrimeNs.wittPrimeDef_16, Sum.elim_inr, Option.elim, Pi.mul_apply]
    ring
  · simp only [WittSubspaceAtPrimeNs.wittPrimeDef_16, Sum.elim_inr, Option.elim, Pi.mul_apply]
    ring

private theorem witt_subspace_prop_of_witt_prime_lem_20 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : WittJetPolynomials.FilteredRingGrading S} {m : ℕ}
    (inv : Φ → Φ) {w : Φ → WittVector p S} (hw : ∀ g, WittJetPolynomials.LinearRecurrenceNs54 Ψ 0 m (w g)) (f : ψ × Φ)
    (i : ζ ⊕ Option Φ) :
    WittJetPolynomials.LinearRecurrenceNs54 Ψ 0 m (𝒞.wittPrimeDef_16 inv w 1 f i) := by
  rcases i with i | (_ | g)
  · simp only [WittSubspaceAtPrimeNs.wittPrimeDef_16, Sum.elim_inl, WittSubspaceAtPrimeNs.wittSubspaceDef_20]
    cases 𝒞.z f.1 i with
    | none => exact fun j _ => by simp only [Option.elim, WittVector.zero_coeff]; exact zero_mem _
    | some μ =>
      simpa [prodDef_142] using hw μ.1
  · simpa [WittSubspaceAtPrimeNs.wittPrimeDef_16] using hw (inv f.2)
  · simpa [WittSubspaceAtPrimeNs.wittPrimeDef_16] using (hw g).mul (hw (inv f.2))

private theorem witt_subspace_prop_of_witt_prime_lem_26 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : WittJetPolynomials.FilteredRingGrading S} {m : ℕ}
    {w : Φ → WittVector p S} (hw : ∀ g, WittJetPolynomials.LinearRecurrenceNs54 Ψ 0 m (w g)) (b D : ℕ) (f : ψ × Φ) :
    WittJetPolynomials.LinearRecurrenceNs54 Ψ 0 m (𝒞.wittSubspaceDef_800 b D w 1 f) := by
  simp only [WittSubspaceAtPrimeNs.wittSubspaceDef_800, WittSubspaceAtPrimeNs.wittSubspaceDef_534, prodDef_142, Pi.one_apply, one_zpow, Finset.prod_const_one,
      Units.val_one,
    mul_one]
  exact (((hw _).pow b).mul ((hw _).pow D)).core_arithmetic_eq_lem_216 (by ring)
end Classes

private abbrev PrimePrimeStruct4 (p : ℕ) [Fact p.Prime] (Φ : Type) (s n : ℕ) : Type :=
  CoreArithmeticNs16 (CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n) fun _ : Fin s => n

private abbrev PrimePrimeStruct (p : ℕ) [Fact p.Prime] (Φ ι : Type) (s n : ℕ) : Type :=
  CoreArithmeticNs16 (CoreArithmeticNs16 (CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n) fun _ : ι => n) fun _ : Fin s => n

section Universal
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n : ℕ}

private def wittSubspaceDef_292 (ι : Type) (ρ : ArtinGaloisNs1088 p Φ (PrimePrimeStruct4 p Φ s n)) :
    ArtinGaloisNs1088 p Φ (PrimePrimeStruct p Φ ι s n) :=
  fun f => 1 + WittVector.map (MvPolynomial.map C) (ρ f)

variable (p Φ s n) in
private def IsCoeffLtPred (ι : Type) : ArtinGaloisNs1088 p ι (PrimePrimeStruct p Φ ι s n) :=
  ArtinGaloisNs1088.map C (threeSiteGhzOrWittVar p (fun _ : ι => n) (CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n))

private theorem witt_subspace_prop_of_coeff_lem_12 (hn : 0 < n) {N : ℝ} {ρ : ArtinGaloisNs1088 p Φ (PrimePrimeStruct4 p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (N * deg_ne_lem p 1 J)) (f : Φ) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_642 (K := AlgClosureLoc6 p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 0 (n - 1)
        (wittSubspaceDef_292 ι ρ f) :=
  WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem.add fun j hj => by
    rw [WittVector.map_coeff, zero_mul]
    exact mvpoly_poly_mem_of_coeff_lem (hρ f j (by omega))

private theorem witt_subspace_prop_lem_678 (hn : 0 < n) (N : ℝ) (i : ι) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_642 (K := AlgClosureLoc6 p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 1 (n - 1)
        (IsCoeffLtPred p Φ s n ι i) :=
  fun j hj => by
    rw [IsCoeffLtPred, ArtinGaloisNs1088.map, WittVector.map_coeff, WittSubspaceNs882.witt_coeff_eq_lem_34 (by omega : j < n),
        one_mul]
    exact witt_subspace_mem_lem_64 _

private theorem witt_subspace_prop_lem_1026 (hn : 0 < n) (N : ℝ)
    {z : ArtinGaloisNs1088 p ι (PrimePrimeStruct p Φ ι s n)}
    (hz : ∀ i, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_642 (K := AlgClosureLoc6 p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 1 (n - 1) (z i))
    {k : ℕ} {R : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : ι => n} (hR : R ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 k) :
    ev (AlgClosureLoc6 p) _ z R ∈
      (wittSubspaceDef_642 (K := AlgClosureLoc6 p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N).F
          ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  refine WittJetPolynomials.FilteredRingGrading.mvpoly_poly_supp_le_lem_80 _ mono_mem_lem_12 witt_subspace_mem_lem_334 (fun v => (p : ℤ) ^ v.1.2) _ _ R
      (fun v _ => ?_)
    fun a ha => ?_
  · have := hz v.1.1 v.1.2 (by have h := v.2; change _ < n at h; omega)
    rw [one_mul] at this
    exact this
  · have := (witt_subspace_iff_lem_6 p hn a k).1 (supp_iff_lem_50.1 hR a ha)
    change primeDef_202 p a ≤ _
    exact_mod_cast this

variable (p Φ n) in
private def wittSubspaceDef_866 : (CoreArithmeticNs16 (CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n) fun _ : Φ => n) →ₐ[AlgClosureLoc6 p] CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ :
    Φ => n :=
  aevalTower (AlgHom.id (AlgClosureLoc6 p) _) X

private theorem witt_subspace_eq_lem_1454 (a : CombinatoricsGraphNs4 fun _ : Φ => n) (r : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n) :
    wittSubspaceDef_866 p Φ n (monomial a r) = r * monomial a 1 := by
  change eval₂ (AlgHom.id (AlgClosureLoc6 p) (CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n)).toRingHom X (monomial a r) = _
  rw [eval₂_monomial, monomial_eq, C_1, one_mul]
  rfl

private theorem witt_subspace_mem_of_coeff_lem_26 (hn : 0 < n) {c : ℝ} {k : ℕ}
    (H : CoreArithmeticNs16 (CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n) fun _ : Φ => n)
    (hH : ∀ a, H.coeff a ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < primeDef_202 p a → H.coeff a = 0)) :
    wittSubspaceDef_866 p Φ n H ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (c + k) := by
  classical
  rw [H.as_sum, map_sum]
  refine sum_mem fun a ha => ?_
  have hk : deg_ne_lem p 1 a ≤ k := by
    rw [witt_subspace_iff_lem_6 p hn]
    by_contra h'
    exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
  have h1 : (monomial a 1 : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n) ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 k := by
    rw [supp_iff_lem_50]
    intro b hb
    simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hb
    rw [hb]
    exact hk
  rw [witt_subspace_eq_lem_1454]
  exact witt_subspace_mem_lem_190 (hH a).1 h1

variable (p s n) in
private def absDef_358 (ρ : ArtinGaloisNs1088 p Φ (PrimePrimeStruct4 p Φ s n)) (J : CombinatoricsGraphNs4 fun _ : Fin s => n)
    (P : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n) : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n :=
  wittSubspaceDef_866 p Φ n ((ev (AlgClosureLoc6 p) _ (IsCoeffLtPred p Φ s n Φ * wittSubspaceDef_292 Φ ρ) P).coeff J)

private theorem witt_subspace_mem_of_supp_lem (hn : 0 < n) {N : ℕ} {ρ : ArtinGaloisNs1088 p Φ (PrimePrimeStruct4 p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (N * deg_ne_lem p 1 J)) {t : ℕ}
    (J : CombinatoricsGraphNs4 fun _ : Fin s => n) (matrix_eq_zero_lem_168 : deg_ne_lem p 1 J ≤ t) {k : ℕ} {P : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n}
    (hP : P ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 k) : absDef_358 p s n ρ J P ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1
        (((N * t : ℕ) : ℝ) + k) := by
  have hW := witt_subspace_prop_lem_1026 hn (N : ℝ)
    (fun f => ((witt_subspace_prop_lem_678 (s := s) hn (N : ℝ) f).mul (witt_subspace_prop_of_coeff_lem_12 (ι := Φ) hn hρ f)).core_arithmetic_eq_lem_216
        (by ring)) hP
  refine witt_subspace_mem_of_coeff_lem_26 hn _ fun a => ⟨?_, (hW J a).2⟩
  exact supp_iff_lem_50.2 fun b hb => ((supp_iff_lem_50.1 (hW J a).1) b hb).trans (by
    push_cast
    exact mul_le_mul_of_nonneg_left matrix_eq_zero_lem_168 (Nat.cast_nonneg N))

variable (p s n) in
private def wittSubspaceDef_668 {η ψ ζ : Type} [Fintype η] (𝒞 : WittSubspaceAtPrimeNs Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ)
    (ρ : ArtinGaloisNs1088 p Φ (PrimePrimeStruct4 p Φ s n)) (f : ψ × Φ)
    (R : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : ζ ⊕ Option Φ => n) :
    PrimePrimeStruct p Φ (ζ ⊕ Option Φ) s n :=
  (𝒞.wittSubspaceDef_800 b E (wittSubspaceDef_292 (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) *
    ev (AlgClosureLoc6 p) _ (IsCoeffLtPred p Φ s n (ζ ⊕ Option Φ) * 𝒞.wittPrimeDef_16 inv
        (wittSubspaceDef_292 (ζ ⊕ Option Φ) ρ) 1 f) R

private theorem witt_subspace_mem_of_coeff_lem_4 (hn : 0 < n) {N : ℝ} {ρ : ArtinGaloisNs1088 p Φ (PrimePrimeStruct4 p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (N * deg_ne_lem p 1 J))
    {η ψ ζ : Type}
    [Fintype η] (𝒞 : WittSubspaceAtPrimeNs Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ) (f : ψ × Φ) {k : ℕ}
    {R : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : ζ ⊕ Option Φ => n} (hR : R ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 k) :
    wittSubspaceDef_668 p s n 𝒞 inv b E ρ f R ∈
      (wittSubspaceDef_642 (K := AlgClosureLoc6 p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p n N).F
          ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  set Ψ := wittSubspaceDef_642 (K := AlgClosureLoc6 p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p n N
  have hw : ∀ g, WittJetPolynomials.LinearRecurrenceNs54 Ψ 0 (n - 1) (wittSubspaceDef_292 (ζ ⊕ Option Φ) ρ g) := witt_subspace_prop_of_coeff_lem_12 hn hρ
  have h_step_hyp_40868 : (𝒞.wittSubspaceDef_800 b E (wittSubspaceDef_292 (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) ∈ Ψ.F 0 :=
    prime_abs_mem_lem_2 Ψ (by simpa using witt_subspace_prop_of_witt_prime_lem_26 𝒞 hw b E f 0 (Nat.zero_le _)) _
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := witt_subspace_prop_lem_1026 hn N (z := IsCoeffLtPred p Φ s n (ζ ⊕ Option Φ) *
    𝒞.wittPrimeDef_16 inv (wittSubspaceDef_292 (ζ ⊕ Option Φ) ρ) 1 f)
    (fun i => ((witt_subspace_prop_lem_678 hn N i).mul (witt_subspace_prop_of_witt_prime_lem_20 𝒞 inv hw f i)).core_arithmetic_eq_lem_216 (by ring)) hR
  unfold wittSubspaceDef_668
  simpa only [zero_add] using Ψ.mul h_step_hyp_40868 matrix_linear_eq_of_mvpoly_poly_lem_12
end Universal

section Trunc
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n t : ℕ} {S : Type} [CommRing S] [Algebra (AlgClosureLoc6 p) S]

variable (n) in
private def wittSubspaceDef_1014 (v : ArtinGaloisNs1088 p Φ S) (y : ArtinGaloisNs1088 p ι S) :
    (CoreArithmeticNs16 (CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n) fun _ : ι => n) →ₐ[AlgClosureLoc6 p] S :=
  aevalTower (ev (AlgClosureLoc6 p) _ v) fun x => (y x.1.1).coeff x.1.2

variable (s t) in
private def wittSubspaceDef_760 (v : ArtinGaloisNs1088 p Φ S) (y : ArtinGaloisNs1088 p ι S) :
    (PrimePrimeStruct p Φ ι s n) →ₐ[AlgClosureLoc6 p] WittSubspaceStruct114 p S s n t :=
  (Ideal.Quotient.mkₐ (AlgClosureLoc6 p) _).comp (mapAlgHom (wittSubspaceDef_1014 n v y))

private theorem mvpoly_poly_ideal_eq_lem_144 (v : ArtinGaloisNs1088 p Φ S) (y : ArtinGaloisNs1088 p ι S)
    (P : PrimePrimeStruct p Φ ι s n) :
    wittSubspaceDef_760 s t v y P = Ideal.Quotient.mk (IsIdealAbsLePred p S s n t)
      (MvPolynomial.map (wittSubspaceDef_1014 n v y : (CoreArithmeticNs16 (CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n) fun _ : ι => n) →+* S)
          P) := rfl

private theorem witt_mvpoly_poly_eq_lem_38 (v : ArtinGaloisNs1088 p Φ S) (y : ArtinGaloisNs1088 p ι S) (P : PrimePrimeStruct4 p Φ s n) :
    wittSubspaceDef_760 s t v y (MvPolynomial.map C P) =
      eval₂Hom (ev (AlgClosureLoc6 p) _ fun f => WittVector.map (algebraMap S (WittSubspaceStruct114 p S s n t))
          (v f)).toRingHom
        (fun x : ConvexMeasureNs106 (fun _ : Fin s => n) => (wittIdealDef p S s n t x.1.1).coeff x.1.2) P := by
  have h : (wittSubspaceDef_760 (ι := ι) s t v y).toRingHom.comp (MvPolynomial.map C) =
      eval₂Hom (ev (AlgClosureLoc6 p) _ fun f => WittVector.map (algebraMap S (WittSubspaceStruct114 p S s n t))
          (v f)).toRingHom
        (fun x : ConvexMeasureNs106 (fun _ : Fin s => n) => (wittIdealDef p S s n t x.1.1).coeff x.1.2) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
      rw [wittSubspaceDef_760, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, wittSubspaceDef_1014,
          aevalTower_C,
        Ideal.Quotient.mkₐ_eq_mk, ideal_coeff_le_lem]
      exact (witt_eq_lem_238 (IsScalarTower.toAlgHom (AlgClosureLoc6 p) S (WittSubspaceStruct114 p S s n t)) v r)
    · simp only [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
      rw [wittSubspaceDef_760, AlgHom.comp_apply, mapAlgHom_apply, map_X, Ideal.Quotient.mkₐ_eq_mk,
          wittIdealDef, ArtinGaloisNs1088.map,
        WittVector.map_coeff, WittSubspaceNs882.witt_coeff_le_lem_6]
  exact DFunLike.congr_fun h P

private theorem witt_eq_lem_204 (v : ArtinGaloisNs1088 p Φ S) (y : ArtinGaloisNs1088 p ι S)
    (ρ : ArtinGaloisNs1088 p Φ (PrimePrimeStruct4 p Φ s n)) (f : Φ) :
    WittVector.map (wittSubspaceDef_760 s t v y).toRingHom (wittSubspaceDef_292 ι ρ f) =
      wittSubspaceDef_896 ρ (fun g => wittMvpolyPolyDef_54 p S s n t (v g)) (wittIdealDef p S s n t) f := by
  rw [wittSubspaceDef_292, map_add, map_one, wittSubspaceDef_896]
  congr 1
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact witt_mvpoly_poly_eq_lem_38 v y _

private theorem witt_eq_lem_168 (v : ArtinGaloisNs1088 p Φ S) (y : ArtinGaloisNs1088 p ι S) (i : ι) :
    WittVector.truncate n (WittVector.map (wittSubspaceDef_760 s t v y).toRingHom
        (IsCoeffLtPred p Φ s n ι i)) =
      WittVector.truncate n (wittMvpolyPolyDef_54 p S s n t (y i)) := by
  refine WittSubspaceNs882.witt_coeff_iff_lem_8.2 fun j hj => ?_
  rw [WittVector.map_coeff, wittMvpolyPolyDef_54, WittVector.map_coeff, IsCoeffLtPred, ArtinGaloisNs1088.map,
      WittVector.map_coeff,
    WittSubspaceNs882.witt_coeff_eq_lem_34 (dep := fun _ : ι => n) hj, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    wittSubspaceDef_760, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, wittSubspaceDef_1014,
        aevalTower_X,
    Ideal.Quotient.mkₐ_eq_mk, ideal_coeff_le_lem]
  rfl

private theorem witt_subspace_eq_lem_1002 {ρ : ArtinGaloisNs1088 p Φ (PrimePrimeStruct4 p Φ s n)} (v : ArtinGaloisNs1088 p Φ S)
    {v' : ArtinGaloisNs1088 p Φ (WittSubspaceStruct114 p S s n t)}
    (hv' : ∀ g, PolynomialRingsNs1582 n (v' g) (wittMvpolyPolyDef_54 p S s n t (v g) *
      wittSubspaceDef_896 ρ (fun g => wittMvpolyPolyDef_54 p S s n t (v g)) (wittIdealDef p S s n t) g))
    (P : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n) :
    ev (AlgClosureLoc6 p) _ v' P = wittSubspaceDef_760 s t v v
        (ev (AlgClosureLoc6 p) _ (IsCoeffLtPred p Φ s n Φ * wittSubspaceDef_292 Φ ρ) P) := by
  rw [witt_eq_lem_238]
  refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun g => ?_) P
  rw [WittSubspaceNs882.witt_coeff_iff_lem_8.2 (hv' g)]
  simp only [ArtinGaloisNs1088.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
  rw [witt_eq_lem_168, witt_eq_lem_204]

private theorem witt_subspace_eq_lem_1072 (v : ArtinGaloisNs1088 p Φ S)
    (H : CoreArithmeticNs16 (CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n) fun _ : Φ => n) :
    wittSubspaceDef_1014 n v v H = ev (AlgClosureLoc6 p) _ v (wittSubspaceDef_866 p Φ n H) := by
  have h : wittSubspaceDef_1014 n v v = (ev (AlgClosureLoc6 p) _ v).comp (wittSubspaceDef_866 p Φ n) := by
    refine AlgHom.coe_ringHom_injective (MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_)
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, wittSubspaceDef_1014, wittSubspaceDef_866, aevalTower_C,
          AlgHom.id_apply]
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, wittSubspaceDef_1014, wittSubspaceDef_866, aevalTower_X, ideal_eq_lem_354]
  exact DFunLike.congr_fun h H

private theorem witt_subspace_eq_of_witt_lem_36 (hn : 0 < n) {η ψ ζ : Type} [Fintype η] (𝒞 : WittSubspaceAtPrimeNs Φ η ψ ζ)
    (inv : Φ → Φ)
    (b E : ℕ) {ρ : ArtinGaloisNs1088 p Φ (PrimePrimeStruct4 p Φ s n)} (v : ArtinGaloisNs1088 p Φ S)
    (u : η → (WittVector p S)ˣ) {v' : ArtinGaloisNs1088 p Φ (WittSubspaceStruct114 p S s n t)}
    (hv' : ∀ g, PolynomialRingsNs1582 n (v' g) (wittMvpolyPolyDef_54 p S s n t (v g) *
      wittSubspaceDef_896 ρ (fun g => wittMvpolyPolyDef_54 p S s n t (v g)) (wittIdealDef p S s n t) g))
    (f : ψ × Φ) (R : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : ζ ⊕ Option Φ => n) :
    mvpolyPolyDef_66 (𝒞.wittSubspaceDef_800 b E v'
        (fun j => Units.map (wittMvpolyPolyDef_54 p S s n t :
            WittVector p S →* WittVector p (WittSubspaceStruct114 p S s n t)) (u j)) f) R
        (𝒞.wittPrimeDef_16 inv v'
          (fun j => Units.map (wittMvpolyPolyDef_54 p S s n t :
              WittVector p S →* WittVector p (WittSubspaceStruct114 p S s n t)) (u j)) f) =
      algebraMap S (WittSubspaceStruct114 p S s n t) ((𝒞.wittSubspaceDef_800 b E v u f).coeff 0 ^ p ^ (n - 1)) *
        wittSubspaceDef_760 s t v (𝒞.wittPrimeDef_16 inv v u f) (wittSubspaceDef_668 p s n 𝒞 inv b E ρ f R) := by
  set Ψ := wittSubspaceDef_760 s t v (𝒞.wittPrimeDef_16 inv v u f) with hΨ
  set w := wittSubspaceDef_896 ρ (fun g => wittMvpolyPolyDef_54 p S s n t (v g)) (wittIdealDef p S s n t) with h_step_hyp_24272
  set u' := fun j =>
    Units.map (wittMvpolyPolyDef_54 p S s n t : WittVector p S →* WittVector p (WittSubspaceStruct114 p S s n t))
        (u j) with hu'
  have hw : (fun g => WittVector.map Ψ.toRingHom (wittSubspaceDef_292 (ζ ⊕ Option Φ) ρ g)) = w :=
    funext fun g => witt_eq_lem_204 v _ ρ g
  have h1 : (fun j => Units.map (WittVector.map (p := p) Ψ.toRingHom :
      WittVector p (PrimePrimeStruct p Φ (ζ ⊕ Option Φ) s n) →*
        WittVector p (WittSubspaceStruct114 p S s n t)) ((1 : η → _) j)) = 1 :=
    funext fun j => by simp
  have hg : (𝒞.wittSubspaceDef_800 b E v' u' f).coeff 0 =
      algebraMap S _ ((𝒞.wittSubspaceDef_800 b E v u f).coeff 0) *
        Ψ ((𝒞.wittSubspaceDef_800 b E (wittSubspaceDef_292 (ζ ⊕ Option Φ) ρ) 1 f).coeff 0) := by
    have e : (𝒞.wittSubspaceDef_800 b E v' u' f).coeff 0 =
        (𝒞.wittSubspaceDef_800 b E ((fun g => wittMvpolyPolyDef_54 p S s n t (v g)) * w) u' f).coeff 0 := by
      simp only [← WittVector.constantCoeff_apply]
      rw [← witt_subspace_eq_lem_872, ← witt_subspace_eq_lem_872]
      refine congrArg (fun x => 𝒞.wittSubspaceDef_800 b E x _ f) (funext fun g => ?_)
      simp only [WittVector.constantCoeff_apply]
      exact hv' g 0 hn
    rw [e, witt_subspace_eq_lem_3572, WittVector.mul_coeff_zero, hu', witt_subspace_eq_lem_872, wittMvpolyPolyDef_54, WittVector.map_coeff,
        ← hw, ← h1,
      witt_subspace_eq_lem_872, WittVector.map_coeff]
    rfl
  have he : ev (AlgClosureLoc6 p) _ (𝒞.wittPrimeDef_16 inv v' u' f) R =
      Ψ (ev (AlgClosureLoc6 p) _ (IsCoeffLtPred p Φ s n (ζ ⊕ Option Φ) * 𝒞.wittPrimeDef_16 inv
          (wittSubspaceDef_292 (ζ ⊕ Option Φ) ρ) 1 f) R) := by
    rw [witt_eq_lem_238]
    refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun i => ?_) R
    have e1 : WittVector.truncate n (𝒞.wittPrimeDef_16 inv v' u' f i) =
        WittVector.truncate n (𝒞.wittPrimeDef_16 inv
            ((fun g => wittMvpolyPolyDef_54 p S s n t (v g)) * w) u' f i) := by
      rw [← witt_subspace_eq_lem_3060, ← witt_subspace_eq_lem_3060]
      refine congrArg (fun x => 𝒞.wittPrimeDef_16 inv x _ f i) (funext fun g => ?_)
      exact WittSubspaceNs882.witt_coeff_iff_lem_8.2 (hv' g)
    rw [e1, witt_subspace_eq_lem_2664, map_mul, hu', witt_subspace_eq_lem_3060]
    simp only [ArtinGaloisNs1088.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [witt_eq_lem_168]
    congr 1
    all_goals first | rfl | rw [witt_subspace_eq_lem_3060] | rw [← hw, ← h1, witt_subspace_eq_lem_3060]
  rw [mvpolyPolyDef_66, hg, he, wittSubspaceDef_668, map_mul, map_pow, mul_pow, map_pow]
  ring
end Trunc

section Clear
variable {p : ℕ} [Fact p.Prime] {Φ : Type} {n : ℕ}

variable (p n) in
private def wittSubspaceDef_894 (ζ : Type) : CoreArithmeticNs16 (AlgClosureLoc6 p) (fun _ : Option Φ => n) →ₐ[AlgClosureLoc6 p] CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ :
    ζ ⊕ Option Φ => n :=
  ev (AlgClosureLoc6 p) _ fun o => threeSiteGhzOrWittVar p (fun _ : ζ ⊕ Option Φ => n) (AlgClosureLoc6 p) (Sum.inr o)

private theorem witt_subspace_eq_lem_2016 {ζ S : Type} [CommRing S] [Algebra (AlgClosureLoc6 p) S] (z : ArtinGaloisNs1088 p (ζ ⊕ Option Φ) S)
    (X : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Option Φ => n) :
    ev (AlgClosureLoc6 p) _ z (wittSubspaceDef_894 p n ζ X) = ev (AlgClosureLoc6 p) _ (fun o => z (Sum.inr o)) X := by
  have h : (ev (AlgClosureLoc6 p) _ z).comp (wittSubspaceDef_894 p n ζ) = ev (AlgClosureLoc6 p) _ (fun o => z (Sum.inr o)) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, wittSubspaceDef_894, ideal_eq_lem_354]
    rw [WittSubspaceNs882.witt_coeff_eq_lem_34 (dep := fun _ : ζ ⊕ Option Φ => n)
        (l := Sum.inr v.1.1) v.2, ideal_eq_lem_354]
    rfl
  exact DFunLike.congr_fun h X

private theorem witt_subspace_mem_lem_184 {ζ : Type} (hn : 0 < n) {X : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Option Φ => n} {c : ℝ}
    (hX : X ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 c) : wittSubspaceDef_894 p n ζ X ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 c := by
  have h : aeval (fun v : ConvexMeasureNs106 (fun _ : Option Φ => n) =>
      (threeSiteGhzOrWittVar p (fun _ : ζ ⊕ Option Φ => n) (AlgClosureLoc6 p) (Sum.inr v.1.1)).coeff v.1.2) X ∈
      (WittJetPolynomials.mvpolyPolyDef_300 (AlgClosureLoc6 p) fun v : ConvexMeasureNs106 (fun _ : ζ ⊕ Option Φ => n) => (p : ℤ) ^ v.1.2).F ⌊c *
          (p : ℝ) ^ (n - 1)⌋ := by
    refine WittJetPolynomials.FilteredRingGrading.mvpoly_poly_supp_le_lem_80 _ (WittJetPolynomials.mono_mem_lem_14 _)
      (fun a => by rw [MvPolynomial.algebraMap_eq]; exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ a)
      (fun v : ConvexMeasureNs106 (fun _ : Option Φ => n) => (p : ℤ) ^ v.1.2) _ _ X (fun v _ => ?_) fun a ha => ?_
    · rw [WittSubspaceNs882.witt_coeff_eq_lem_34 v.2]
      exact WittJetPolynomials.polynomial_rings_mem_lem_580 _ _
    · exact Int.le_floor.2 (by exact_mod_cast (witt_subspace_iff_lem_6 p hn a c).1 (supp_iff_lem_50.1 hX a ha))
  have e : wittSubspaceDef_894 p n ζ X = aeval (fun v : ConvexMeasureNs106 (fun _ : Option Φ => n) =>
      (threeSiteGhzOrWittVar p (fun _ : ζ ⊕ Option Φ => n) (AlgClosureLoc6 p) (Sum.inr v.1.1)).coeff v.1.2) X := rfl
  rw [e, supp_iff_lem_50]
  intro b hb
  rw [witt_subspace_iff_lem_6 p hn]
  exact (Int.cast_le.2 (h b hb)).trans (Int.floor_le _)

private theorem witt_subspace_mem_of_coeff_lem_16 [Finite Φ] (clear : IsWittPrimeCoeffExistsPred2) (hn : 0 < n) {η ψ ζ : Type}
    [Fintype η]
    (𝒞 : WittSubspaceAtPrimeNs Φ η ψ ζ) (inv : Φ → Φ) (f : ψ × Φ) (c k : ℕ)
    (H : CoreArithmeticNs16 (CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n) fun _ : ζ ⊕ Option Φ => n)
    (hH : ∀ a, H.coeff a ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < primeDef_202 p a → H.coeff a = 0)) :
    ∃ R' : CoreArithmeticNs16 (AlgClosureLoc6 p) (fun _ : ζ ⊕ Option Φ => n), R' ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (k + n * c : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra (AlgClosureLoc6 p) S] (v : ArtinGaloisNs1088 p Φ S) (u : η → (WittVector p S)ˣ),
        ev (AlgClosureLoc6 p) _ (𝒞.wittPrimeDef_16 inv v u f) R' = ((v (inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * c) *
          wittSubspaceDef_1014 n v (𝒞.wittPrimeDef_16 inv v u f) H := by
  classical
  have := Fintype.ofFinite Φ
  have hc := fun (h : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n) (hh : h ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 c) =>
      clear p (AlgClosureLoc6 p) Φ n c h hn hh
  choose CoreArithmeticNs286 h_deg_hyp_20 h_step_hyp_20574 using hc
  refine ⟨∑ a ∈ H.support, monomial a 1 * wittSubspaceDef_894 p n ζ (CoreArithmeticNs286 (H.coeff a) (hH a).1),
      sum_mem fun a ha => ?_, ?_⟩
  · have hk : deg_ne_lem p 1 a ≤ k := by
      rw [witt_subspace_iff_lem_6 p hn]
      by_contra h'
      exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
    have h1 : (monomial a 1 : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : ζ ⊕ Option Φ => n) ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 k := by
      rw [supp_iff_lem_50]
      intro b hb
      simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hb
      rw [hb]
      exact hk
    have h2 := witt_subspace_mem_lem_184 (ζ := ζ) hn (c := ((n * c : ℕ) : ℝ))
      (supp_iff_lem_50.2 fun b hb => le_of_eq (supp_iff_lem_32.1 (h_deg_hyp_20 (H.coeff a) (hH a).1) b hb))
    simpa using witt_subspace_mem_lem_190 h1 h2
  · intro S _ _ v u
    have hm : ∀ (a : CombinatoricsGraphNs4 fun _ : ζ ⊕ Option Φ => n) (r : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n),
        wittSubspaceDef_1014 n v (𝒞.wittPrimeDef_16 inv v u f) (monomial a r) =
          ev (AlgClosureLoc6 p) _ v r * ev (AlgClosureLoc6 p) _ (𝒞.wittPrimeDef_16 inv v u f) (monomial a 1) := fun a r => by
      change eval₂ (ev (AlgClosureLoc6 p) (fun _ : Φ => n) v).toRingHom
          (fun x : ConvexMeasureNs106 (fun _ : ζ ⊕ Option Φ => n) =>
        (𝒞.wittPrimeDef_16 inv v u f x.1.1).coeff x.1.2) (monomial a r) = _
      simp only [eval₂_monomial, ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [map_sum]
    conv_rhs => rw [H.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (fun o : Option Φ => 𝒞.wittPrimeDef_16 inv v u f (Sum.inr o)) = fun o =>
        o.elim 1 v * v (inv f.2) := rfl
    rw [map_mul, witt_subspace_eq_lem_2016, e, h_step_hyp_20574 _ _ S (v (inv f.2)) v, hm]
    ring
end Clear

private theorem sum_le_lem_1490 {a : ℕ} {G G' : ℕ → ℕ} (h : CoreArithmeticNs24 a G G') {g n t N : ℕ} (hN : N ≤ G g) :
    n * N * t ≤ G' (g + n + t) := by
  obtain ⟨⟨hmono, h_le_hyp_5482⟩, core_arithmetic_le_of_exp_norm_lem⟩ := h
  have hsq : ∀ y, y * y ≤ G y := fun y => by
    have h1 : y * y ≤ (a + y + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : (a + y + 2) ^ 2 ≤ (a + y + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num : 2 ≤ 10 ^ 2)
          (Nat.pow_le_pow_left (by omega) 2))
    exact h1.trans (h2.trans (h_le_hyp_5482 y))
  have coreArithmeticDef_2274 : id ≤ G := fun y => (Nat.le_mul_self y).trans (hsq y)
  have h1 : n * t ≤ G (g + n + t) :=
    (Nat.mul_le_mul (by omega : n ≤ g + n + t) (by omega : t ≤ g + n + t)).trans (hsq _)
  have h2 : N ≤ G (g + n + t) := hN.trans (hmono (by omega))
  have h4 : G (G (g + n + t)) ≤ G^[9] (g + n + t) := by
    rw [show G^[9] (g + n + t) = G^[7] (G^[2] (g + n + t)) by rw [← Function.iterate_add_apply]]
    exact Function.id_le_iterate_of_id_le coreArithmeticDef_2274 7 (G^[2] (g + n + t))
  calc n * N * t = (n * t) * N := by ring
    _ ≤ G (g + n + t) * G (g + n + t) := Nat.mul_le_mul h1 h2
    _ ≤ G (G (g + n + t)) := hsq _
    _ ≤ G^[9] (g + n + t) := h4
    _ ≤ G' (g + n + t) := core_arithmetic_le_of_exp_norm_lem _

section Shift
variable {p : ℕ} [Fact p.Prime] {s n t : ℕ} {S : Type} [CommRing S] [Algebra (AlgClosureLoc6 p) S]

private theorem abelian_heights_eventually_lem_14 (T : ArtinGaloisNs1088 p (Fin s) S) (N : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Fin s => n) :
    ev (AlgClosureLoc6 p) _ ((fun i => wittMvpolyPolyDef_54 p S s n t (T i)) + wittIdealDef p S s n t) N =
      Ideal.Quotient.mk _ (ev (AlgClosureLoc6 p) _ (ArtinGaloisNs1088.map C T + threeSiteGhzOrWittVar p _ S) N) := by
  have e : (fun i => wittMvpolyPolyDef_54 p S s n t (T i)) + wittIdealDef p S s n t =
      ArtinGaloisNs1088.map (Ideal.Quotient.mkₐ (AlgClosureLoc6 p) (IsIdealAbsLePred p S s n t) :
        (CoreArithmeticNs16 S fun _ : Fin s => n) →+* WittSubspaceStruct114 p S s n t) (ArtinGaloisNs1088.map C T + threeSiteGhzOrWittVar p _ S) := by
    rw [ArtinGaloisNs1088.witt_eq_lem_4]
    congr 1
  rw [e, ← witt_eq_lem_238, Ideal.Quotient.mkₐ_eq_mk]

private theorem coeff_eq_lem_982 (T : ArtinGaloisNs1088 p (Fin s) S) (N : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Fin s => n)
    (J : CombinatoricsGraphNs4 fun _ : Fin s => n) :
    (ev (AlgClosureLoc6 p) _ (ArtinGaloisNs1088.map C T + threeSiteGhzOrWittVar p _ S) N).coeff J = ev (AlgClosureLoc6 p) _ T (D p _ J N) := by
  classical
  rw [deriv_sum_eq_of_mvpoly_poly_lem_4 (ArtinGaloisNs1088.map C T) (threeSiteGhzOrWittVar p _ S) N (s := insert J (core_arithmetic_eq_of_prime_lem_4 p _ (AlgClosureLoc6 p) N).support)
    (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
  · rw [mvpoly_poly_eq_lem_1914, map_monomial, map_one, mvpoly_poly_eq_lem_2270, coeff_C_mul, coeff_monomial]
    simp
  · intro I _ hI
    rw [mvpoly_poly_eq_lem_1914, map_monomial, map_one, mvpoly_poly_eq_lem_2270, coeff_C_mul, coeff_monomial]
    simp [hI]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h
end Shift

theorem witt_subspace_eq_lem_3146 : IsWittSubspaceEqPred246 := by
  intro clear a G G' core_arithmetic_exists_lem_630 wittWittDef_4 γ Φ _ _ s 𝓜 I n t g hvalid hn
  obtain ⟨tensorLiouvilleDef_128, hcomp, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := hvalid
  obtain ⟨N, h_dvd_hyp_186, hN⟩ := wittWittDef_4 γ Φ Unit s 𝓜 I g tensorLiouvilleDef_128 hcomp supp_coeff_le_of_mvpoly_poly_lem_80
  refine ⟨n * N * t, sum_le_lem_1490 core_arithmetic_exists_lem_630 h_dvd_hyp_186, fun p _ c hc => ?_⟩
  obtain ⟨ρ, hρ, h_step_hyp_50860⟩ := hN p (AlgClosureLoc6 p) n (t + 1) c hn hc
  have h_le_hyp_10960 : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 ((N : ℝ) * deg_ne_lem p 1 J) :=
    fun f j hj J => (hρ f j hj).2 J
  have h_step_hyp_8996 : ∀ (S : Type) [CommRing S] [Algebra (AlgClosureLoc6 p) S] (T : ArtinGaloisNs1088 p (Fin s) S)
      (Θ : WittVector p S)
      (v : ArtinGaloisNs1088 p Φ S), ArtinGaloisNs1010 𝓜 p c T Θ v → ∃ (witt_fld : WittVector p (WittSubspaceStruct114 p S s n t))
        (v' : ArtinGaloisNs1088 p Φ (WittSubspaceStruct114 p S s n t)),
        ArtinGaloisNs1010 𝓜 p c ((fun i => wittMvpolyPolyDef_54 p S s n t (T i)) + wittIdealDef p S s n t) witt_fld v' ∧
        ∀ g, PolynomialRingsNs1582 n (v' g) (wittMvpolyPolyDef_54 p S s n t (v g) *
          wittSubspaceDef_896 ρ (fun g => wittMvpolyPolyDef_54 p S s n t (v g)) (wittIdealDef p S s n t) g) := by
    intro S _ _ T Θ v matrix_linear_exists_lem_288
    have hc' : ∀ g, wittMvpolyPolyDef_54 p S s n t (WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g)) =
        WittVector.map (algebraMap (AlgClosureLoc6 p) (WittSubspaceStruct114 p S s n t)) (c g) := fun g => by
      ext j
      simp only [wittMvpolyPolyDef_54, WittVector.map_coeff]
      exact (IsScalarTower.algebraMap_apply (AlgClosureLoc6 p) S (WittSubspaceStruct114 p S s n t) _).symm
    have h_eq_hyp_1756 := witt_subspace_eq_lem_3208 𝓜 (wittMvpolyPolyDef_54 p S s n t) matrix_linear_exists_lem_288
    simp only [hc'] at h_eq_hyp_1756
    have h_step_hyp_24152 : ∀ J' : CombinatoricsGraphNs4 fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ deg_ne_lem p 1 J' →
        ev (AlgClosureLoc6 p) _ (wittIdealDef p S s n t) (monomial J' 1) = 0 := fun J' hJ' => by
      rw [mvpoly_poly_ideal_eq_lem_140, map_monomial, map_one]
      exact Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
    exact h_step_hyp_50860 (WittSubspaceStruct114 p S s n t) (fun i => wittMvpolyPolyDef_54 p S s n t (T i))
      (wittIdealDef p S s n t) (wittMvpolyPolyDef_54 p S s n t Θ) (fun f => wittMvpolyPolyDef_54 p S s n t (v f)) h_eq_hyp_1756 h_step_hyp_24152
  refine ⟨fun J P => absDef_358 p s n ρ J P, fun J matrix_eq_zero_lem_168 => ⟨fun k P hP => ?_, ?_, ?_⟩⟩
  · have h := witt_subspace_mem_of_supp_lem hn h_le_hyp_10960 J matrix_eq_zero_lem_168 hP
    refine supp_iff_lem_50.2 fun b hb => ((supp_iff_lem_50.1 h) b hb).trans ?_
    have hle : N * t ≤ n * N * t := by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hn
    push_cast
    have hle' : ((N * t : ℕ) : ℝ) ≤ ((n * N * t : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hle'
    linarith
  · intro η ψ ζ _ _ 𝒞 b E k P hP f
    obtain ⟨R, hR, h_poly_hyp_88⟩ := hP f
    have hY := witt_subspace_mem_of_coeff_lem_4 (s := s) hn h_le_hyp_10960 𝒞 𝓜.inv b E f hR
    have hH : ∀ a, ((wittSubspaceDef_668 p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a ∈
        IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 ((N * t : ℕ) : ℝ) ∧ ((k : ℤ) * (p : ℤ) ^ (n - 1) < primeDef_202 p a →
          ((wittSubspaceDef_668 p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a = 0) :=
      fun a => ⟨supp_iff_lem_50.2 fun b hb => ((supp_iff_lem_50.1 (hY J a).1) b hb).trans (by
        push_cast
        exact mul_le_mul_of_nonneg_left matrix_eq_zero_lem_168 (Nat.cast_nonneg N)), (hY J a).2⟩
    obtain ⟨R', h_eq_hyp_4678, h_step_hyp_39530⟩ := witt_subspace_mem_of_coeff_lem_16 clear hn 𝒞 𝓜.inv f (N * t) k _ hH
    refine ⟨R', by rwa [← Nat.mul_assoc] at h_eq_hyp_4678, ?_⟩
    intro S _ _ T Θ v u matrix_linear_exists_lem_288
    obtain ⟨witt_fld, v', h_step_hyp_36812, hv'⟩ := h_step_hyp_8996 S T Θ v matrix_linear_exists_lem_288
    have sumDef_264 := h_poly_hyp_88 (WittSubspaceStruct114 p S s n t) _ witt_fld v'
      (fun j => Units.map (wittMvpolyPolyDef_54 p S s n t :
          WittVector p S →* WittVector p (WittSubspaceStruct114 p S s n t)) (u j)) h_step_hyp_36812
    rw [witt_subspace_eq_lem_1002 v hv', witt_subspace_eq_of_witt_lem_36 hn 𝒞 𝓜.inv b E v u hv' f R, mvpoly_poly_ideal_eq_lem_144,
      mvpoly_poly_ideal_eq_lem_144, ← ideal_coeff_le_lem, ← map_mul] at sumDef_264
    have hcoeff := coeff_eq_of_ideal_lem_2 sumDef_264 matrix_eq_zero_lem_168
    rw [coeff_map, coeff_C_mul, coeff_map, RingHom.coe_coe, RingHom.coe_coe,
        witt_subspace_eq_lem_1072] at hcoeff
    have hh := (tensorLiouvilleDef_128 (WittVector p S) _ T Θ v (witt_subspace_eq_of_mvpoly_poly_lem_422 _ hc) matrix_linear_exists_lem_288.1 matrix_linear_exists_lem_288.2.1 matrix_linear_exists_lem_288.2.2).2.1 f.2
    have hinv : (v f.2).coeff 0 * (v (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
    have deriv_coeff_nat_deg_le_lem_6 : (v f.2 ^ (n * N * t)).coeff 0 = (v f.2).coeff 0 ^ (n * N * t) := by
      simp only [← WittVector.constantCoeff_apply, map_pow]
    have hab : ((v f.2).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
        ((v (𝓜.inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
      rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow,
          hinv, one_pow]
    change ev (AlgClosureLoc6 p) _ v (wittSubspaceDef_866 p Φ n _) = _
    rw [hcoeff, mvpolyPolyDef_66, h_step_hyp_39530 S v u, witt_subspace_eq_lem_116, WittVector.mul_coeff_zero, deriv_coeff_nat_deg_le_lem_6]
    linear_combination (-((𝒞.wittSubspaceDef_800 b E v u f).coeff 0 ^ p ^ (n - 1) *
      wittSubspaceDef_1014 n v (𝒞.wittPrimeDef_16 𝓜.inv v u f)
          ((wittSubspaceDef_668 p s n 𝒞 𝓜.inv b E ρ f R).coeff J))) * hab
  · intro CoreArithmeticNs3504 P P' mvpoly_poly_tot_deg_le_lem_206 S _ _ T Θ v matrix_linear_exists_lem_288
    obtain ⟨witt_fld, v', h_step_hyp_36812, hv'⟩ := h_step_hyp_8996 S T Θ v matrix_linear_exists_lem_288
    have h := mvpoly_poly_tot_deg_le_lem_206 _ _ witt_fld v' h_step_hyp_36812
    rw [witt_subspace_eq_lem_1002 v hv', witt_subspace_eq_lem_1002 v hv', ← map_mul, abelian_heights_eventually_lem_14, mvpoly_poly_ideal_eq_lem_144] at h
    have hcoeff := coeff_eq_of_ideal_lem_2 h matrix_eq_zero_lem_168
    rw [coeff_eq_lem_982, coeff_map, coeff_mul, map_sum] at hcoeff
    rw [hcoeff]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, RingHom.coe_coe, witt_subspace_eq_lem_1072, witt_subspace_eq_lem_1072]
    rfl

end Arithmetic2.V.WittSubspaceNs66
