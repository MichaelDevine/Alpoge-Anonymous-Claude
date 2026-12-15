import Proofs.WittSubspace.FixedDegreeSystemSubmodulePrime6Part2
import Proofs.MatrixLinear.WittSubspaceNs130WittSubspaceLePart2
import Proofs.MatrixLinear.WittSubspaceNs130WittSubspaceMemPart2
import Proofs.WittSubspace.WittSubspaceNs130WittCoeffEqPart2
import Proofs.WittSubspace.FixedDegreeLawsWittSubspaceWittPart4
import Proofs.WittSubspace.FixedDegreeWittSubmoduleWittPart2
import Proofs.WittSubspace.FixedDegreeWittSubspaceLePart13

noncomputable section
namespace Arithmetic2.FixedDegree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42

namespace WittSubspaceUniversalNs4

variable {p : ℕ} {K : Type} [Field K]

theorem witt_subspace_eq_lem_746 [Fact p.Prime] {ι S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (dep : ι → ℕ) (f : S →ₐ[K] S') (z : ArtinGaloisNs1088 p ι S) (Q : CoreArithmeticNs16 K dep) :
    ev K dep (ArtinGaloisNs1088.map f.toRingHom z) Q = f (ev K dep z Q) := by
  unfold ev
  rw [← AlgHom.comp_apply, comp_aeval]
  simp [ArtinGaloisNs1088.map, WittVector.map_coeff]

theorem combinatorics_graph_eq_of_supp_zmod_lem_2 {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z z' : ArtinGaloisNs1088 p ι S)
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' := by
  unfold ev
  congr 1
  funext v
  exact h _ _ v.2

theorem witt_eq_of_mvpoly_lem_10 [Fact p.Prime] {α S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z z' : ArtinGaloisNs1088 p α S) (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (z' l))
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.truncate n (wittMvpolyPolyDef_6 p K z P) = WittVector.truncate n (wittMvpolyPolyDef_6 p K z' P) := by
  unfold wittMvpolyPolyDef_6
  rw [← RingHom.comp_apply, comp_eval₂Hom, ← RingHom.comp_apply, comp_eval₂Hom]
  congr 2
  funext l
  exact h l

theorem witt_eq_of_mvpoly_lem_50 [Fact p.Prime] {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S']
    (f : S →ₐ[K] S') (z : ArtinGaloisNs1088 p α S) (P : MvPolynomial α (WittVector p K)) :
    WittVector.map f.toRingHom (wittMvpolyPolyDef_6 p K z P) = wittMvpolyPolyDef_6 p K (ArtinGaloisNs1088.map f.toRingHom z) P := by
  unfold wittMvpolyPolyDef_6
  rw [← RingHom.comp_apply, comp_eval₂Hom]
  have hf : (WittVector.map (p := p) f.toRingHom).comp (WittVector.map (algebraMap K S)) =
      WittVector.map (algebraMap K S') :=
    RingHom.ext fun w => WittVector.ext fun j => by simp [WittVector.map_coeff]
  rw [hf]
  rfl

theorem ideal_eq_lem_354 {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : ArtinGaloisNs1088 p ι S) (v : ConvexMeasureNs106 dep) :
    ev K dep z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _

theorem witt_eq_lem_228 [Fact p.Prime] {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z : ArtinGaloisNs1088 p ι S) (l : ι) :
    WittVector.truncate n
        (ArtinGaloisNs1088.map (ev K (fun _ : ι => n) z).toRingHom (threeSiteGhzOrWittVar p (fun _ : ι => n) K) l) =
      WittVector.truncate n (z l) := by
  ext j
  simp only [WittVector.coeff_truncate, ArtinGaloisNs1088.map, WittVector.map_coeff, threeSiteGhzOrWittVar, WittVector.coeff_mk, j.2,
    dite_true]
  exact ideal_eq_lem_354 _ z _

section Universal
variable (p K) [Fact p.Prime] (n : ℕ) {α β : Type}
  (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

def coeffDef_72 : MatrixLinearNs166 K n α := (wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : α => n) K) den).coeff 0

abbrev WittSubspaceStruct98 : Type := Localization.Away (coeffDef_72 p K n den)

def wittDef_108 : ArtinGaloisNs1088 p α (WittSubspaceStruct98 p K n den) :=
  ArtinGaloisNs1088.map (IsScalarTower.toAlgHom K (MatrixLinearNs166 K n α) (WittSubspaceStruct98 p K n den)).toRingHom
    (threeSiteGhzOrWittVar p (fun _ : α => n) K)

theorem coeff_eq_lem_676 :
    (wittMvpolyPolyDef_6 p K (wittDef_108 p K n den) den).coeff 0 =
      algebraMap _ (WittSubspaceStruct98 p K n den) (coeffDef_72 p K n den) := by
  rw [wittDef_108, ← witt_eq_of_mvpoly_lem_50, WittVector.map_coeff]
  rfl

def wittDef_4 [CharP (WittSubspaceStruct98 p K n den) p] : (WittVector p (WittSubspaceStruct98 p K n den))ˣ :=
  WittVector.mkUnit (a := (IsLocalization.Away.algebraMap_isUnit (coeffDef_72 p K n den)).unit)
    (A := wittMvpolyPolyDef_6 p K (wittDef_108 p K n den) den) (by
      rw [coeff_eq_lem_676, IsUnit.unit_spec])

def wittSubspaceDef_876 [CharP (WittSubspaceStruct98 p K n den) p] : ArtinGaloisNs1088 p (α ⊕ β) (WittSubspaceStruct98 p K n den) :=
  Sum.elim (wittDef_108 p K n den) fun l =>
    ↑(wittDef_4 p K n den)⁻¹ * wittMvpolyPolyDef_6 p K (wittDef_108 p K n den) (num l)

theorem coeff_eq_lem_966 (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : ArtinGaloisNs1088 p α S) :
    ev K (fun _ : α => n) x (coeffDef_72 p K n den) = (wittMvpolyPolyDef_6 p K x den).coeff 0 := by
  have h := congrArg (fun w => TruncatedWittVector.coeff ⟨0, hn⟩ w)
    (witt_eq_of_mvpoly_lem_10 n _ x (witt_eq_lem_228 (K := K) n x) den)
  simp only [WittVector.coeff_truncate] at h
  rw [← h, ← witt_eq_of_mvpoly_lem_50, WittVector.map_coeff]
  rfl

def coeffDef_12 (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : ArtinGaloisNs1088 p α S)
    (h : IsUnit ((wittMvpolyPolyDef_6 p K x den).coeff 0)) : WittSubspaceStruct98 p K n den →ₐ[K] S :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (coeffDef_72 p K n den))
    (f := ev K (fun _ : α => n) x) (by
    rintro ⟨_, k, rfl⟩
    rw [map_pow, coeff_eq_lem_966 p K n den hn]
    exact h.pow k)

theorem witt_subspace_eq_of_coeff_lem_10 (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : ArtinGaloisNs1088 p α S)
    (h : IsUnit ((wittMvpolyPolyDef_6 p K x den).coeff 0)) (r : MatrixLinearNs166 K n α) :
    coeffDef_12 p K n den hn x h (algebraMap _ _ r) = ev K (fun _ : α => n) x r := by
  rw [coeffDef_12, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

theorem witt_subspace_eq_of_coeff_lem_8 [CharP (WittSubspaceStruct98 p K n den) p] (hn : 0 < n) {S : Type} [CommRing S]
    [Algebra K S]
    (x : ArtinGaloisNs1088 p (α ⊕ β) S) (h : IsUnit ((wittMvpolyPolyDef_6 p K (x ∘ .inl) den).coeff 0))
    (h_step_hyp_20072 : ∀ l, wittMvpolyPolyDef_6 p K (x ∘ .inl) den * x (.inr l) = wittMvpolyPolyDef_6 p K (x ∘ .inl) (num l))
    (A : MatrixLinearNs166 K n (α ⊕ β)) :
    ev K _ x A = coeffDef_12 p K n den hn (x ∘ .inl) h (ev K _ (wittSubspaceDef_876 p K n den num) A) := by
  set ψ := coeffDef_12 p K n den hn (x ∘ .inl) h
  have h_supp_mem_hyp_54 : ∀ a, WittVector.truncate n (ArtinGaloisNs1088.map ψ.toRingHom (wittDef_108 p K n den) a) =
      WittVector.truncate n (x (.inl a)) := by
    intro a
    have e : ArtinGaloisNs1088.map ψ.toRingHom (wittDef_108 p K n den) a =
        ArtinGaloisNs1088.map (ev K (fun _ : α => n) (x ∘ .inl)).toRingHom (threeSiteGhzOrWittVar p (fun _ : α => n) K) a := by
      refine WittVector.ext fun j => ?_
      simp only [ArtinGaloisNs1088.map, wittDef_108, WittVector.map_coeff]
      exact witt_subspace_eq_of_coeff_lem_10 p K n den hn _ h _
    rw [e, witt_eq_lem_228]
    rfl
  have hP : ∀ P, WittVector.truncate n
      (WittVector.map ψ.toRingHom (wittMvpolyPolyDef_6 p K (wittDef_108 p K n den) P)) =
      WittVector.truncate n (wittMvpolyPolyDef_6 p K (x ∘ .inl) P) := fun P => by
    rw [witt_eq_of_mvpoly_lem_50]
    exact witt_eq_of_mvpoly_lem_10 n _ _ h_supp_mem_hyp_54 P
  have key : ∀ l, WittVector.truncate n (ArtinGaloisNs1088.map ψ.toRingHom (wittSubspaceDef_876 p K n den num) l) =
      WittVector.truncate n (x l) := by
    rintro (a | l)
    · exact h_supp_mem_hyp_54 a
    · have hinv : WittVector.truncate n (WittVector.map ψ.toRingHom ↑(wittDef_4 p K n den)⁻¹) *
          WittVector.truncate n (wittMvpolyPolyDef_6 p K (x ∘ .inl) den) = 1 := by
        have hu1 : (↑(wittDef_4 p K n den) : WittVector p (WittSubspaceStruct98 p K n den)) =
            wittMvpolyPolyDef_6 p K (wittDef_108 p K n den) den := WittVector.coe_mkUnit _
        rw [← hP, ← hu1, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
      have e : ArtinGaloisNs1088.map ψ.toRingHom (wittSubspaceDef_876 p K n den num) (.inr l) =
          WittVector.map ψ.toRingHom ↑(wittDef_4 p K n den)⁻¹ *
            WittVector.map ψ.toRingHom (wittMvpolyPolyDef_6 p K (wittDef_108 p K n den) (num l)) := map_mul _ _ _
      rw [e, map_mul, hP, ← h_step_hyp_20072 l, map_mul, ← mul_assoc, hinv, one_mul]
  rw [← witt_subspace_eq_lem_746, combinatorics_graph_eq_of_supp_zmod_lem_2 n x (ArtinGaloisNs1088.map ψ.toRingHom (wittSubspaceDef_876 p K n den num))]
  intro l j hj
  have := congrArg (fun w => TruncatedWittVector.coeff ⟨j, hj⟩ w) (key l)
  simpa only [WittVector.coeff_truncate] using this.symm

end Universal

theorem polynomial_rings_eq_lem_6460 : PolynomialRingsNs1424 := by
  intro p _ K α β S _ _ _ _ n den num x A hn hinj h0 h_step_hyp_20072 hA
  have hu : IsUnit ((wittMvpolyPolyDef_6 p K (x ∘ .inl) den).coeff 0) := isUnit_iff_ne_zero.mpr h0
  have : Nontrivial (WittSubspaceStruct98 p K n den) :=
    (coeffDef_12 p K n den hn _ hu).toRingHom.domain_nontrivial
  have : CharP (WittSubspaceStruct98 p K n den) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  have witt_subspace_eq_zero_lem_174 : ev K _ (wittSubspaceDef_876 p K n den num) A = 0 := by
    obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj (Submonoid.powers (coeffDef_72 p K n den))
      (ev K _ (wittSubspaceDef_876 p K n den num) A)
    have h1 := congrArg (coeffDef_12 p K n den hn _ hu) hrm
    rw [map_mul, ← witt_subspace_eq_of_coeff_lem_8 p K n den num hn x hu h_step_hyp_20072 A, hA, zero_mul, witt_subspace_eq_of_coeff_lem_10] at h1
    have hr : r = 0 := hinj (by rw [← h1, map_zero])
    rw [hr, map_zero] at hrm
    exact (IsLocalization.map_units _ m).mul_left_eq_zero.mp hrm
  intro S' _ _ x' h_deriv_hyp_28 h_step_hyp_39478
  rw [witt_subspace_eq_of_coeff_lem_8 p K n den num hn x' (isUnit_iff_ne_zero.mpr h_deriv_hyp_28) h_step_hyp_39478 A, witt_subspace_eq_zero_lem_174, map_zero]

end WittSubspaceUniversalNs4

open WittSubspaceUniversalNs4 in
theorem witt_subspace_eq_lem_3546 : WittSubspaceUniversalNs4 := fun _ => polynomial_rings_eq_lem_6460

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

private theorem witt_subspace_eq_of_witt_mvpoly_lem_30 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β S : Type}
    [CommRing S] [Algebra K S] (hn : 0 < n) (den : MvPolynomial α (WittVector p K))
    (x : ArtinGaloisNs1088 p (α ⊕ β) S) :
    ev K (fun _ : α ⊕ β => n) x (coeffDef_64 p K n (β := β) den) =
      (wittMvpolyPolyDef_6 p K (x ∘ Sum.inl) den).coeff 0 ^ p ^ (n - 1) := by
  simp only [coeffDef_64, map_pow]
  congr 1
  have key : ∀ W : WittVector p (MatrixLinearNs166 K n (α ⊕ β)), ev K (fun _ : α ⊕ β => n) x (W.coeff 0) =
      WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom W) :=
    fun W => by simp [WittVector.map_coeff]
  rw [key]
  change WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom
      (eval₂ (WittVector.map (algebraMap K (MatrixLinearNs166 K n (α ⊕ β)))) (fun a => threeSiteGhzOrWittVar p _ K (Sum.inl a))
        den)) =
    WittVector.constantCoeff (eval₂ (WittVector.map (algebraMap K S)) (x ∘ Sum.inl) den)
  rw [eval₂_comp_left, eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext w
    simp [WittVector.map_coeff]
  · funext a
    simp only [ev, AlgHom.toRingHom_eq_coe, threeSiteGhzOrWittVar, Function.comp_apply,
      WittVector.constantCoeff_apply, WittVector.map_coeff, WittVector.coeff_mk, hn, ↓reduceDIte,
      RingHom.coe_coe]
    exact aeval_X _ _

theorem witt_subspace_eq_lem_3206 : WittSubspaceNs130 := by
  intro core_arithmetic_eq_lem_14920 abs_eq_lem_1488 generic N n k H len t c hn hc k' hk' p _ α β κ _ _ _ den num ρ u τ γ hden
    hnum hρ hτ h_step_hyp_31068 x hx h_step_hyp_14332
  by_cases h0 : coeffDef_64 p (AlgClosureLoc6 p) n (β := β) den = 0
  · have h := congrArg (ev (AlgClosureLoc6 p) (fun _ : α ⊕ β => n) fun l => x (.inl l)) h0
    rw [witt_subspace_eq_of_witt_mvpoly_lem_30 hn, map_zero] at h
    have hw : wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) ((fun l => x (.inl l)) ∘ Sum.inl) den =
        eval (fun l => x (.inl (.inl l))) den := by
      simp only [wittMvpolyPolyDef_6, coe_eval₂Hom, eval]
      congr 1
    rw [hw] at h
    exact pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.mp h
  obtain ⟨T, analyticMatrixDef, matrix_linear_le_lem_796, IsPolyCoeffNatDegLePred6, h_mem_hyp_1406⟩ :=
    (core_arithmetic_eq_lem_14920 p (AlgClosureLoc6 p) n).1 α β den num N 1 hn one_pos hden hnum h0
  let D : WittSubspaceNs130.Data2 p α β κ :=
    { n := n, N := N, k := k, H := H, len := len, t := t, c := c, k' := k', den := den,
      num := num, ρ := ρ, u := u, τ := τ, γ := γ, core_arithmetic_le_lem_538 := hn, mvpoly_poly_sum_mem_lem_30 := hc, prop_fld_1734 := hk',
      tot_deg_le_fld_6 := hden, num_le := hnum, tot_deg_le_fld := hρ, prop_fld_636 := hτ, prop_fld_728 := h0, T := T,
      matrix_le_lem_58 := analyticMatrixDef, T_one := by rw [matrix_linear_le_lem_796, mul_one],
      nat_deg_le_lem_14 := fun ω t₀ δ A ht₀ hω hA => by simpa only [mul_one] using IsPolyCoeffNatDegLePred6 ω t₀ δ A ht₀ hω hA,
      prop_fld_1994 := fun b A hb hA hV => by simpa [IsConvexMeasureLePred100, submoduleAbsDef_20] using h_mem_hyp_1406 b A hb hA hV,
      prime_prop_lem_34 := (core_arithmetic_eq_lem_14920 p (AlgClosureLoc6 p) n).2.2.2.1, abs_eq_lem_1488 := abs_eq_lem_1488, generic := generic }
  obtain ⟨𝒞, h𝒞⟩ := D.submodule_prop_lem_8 h_step_hyp_31068
  have h_step_hyp_3924 : ∀ a ≤ D.len, D.MatrixLinearNs1690 𝒞 a := by
    intro a
    induction a with
    | zero => exact fun _ => D.matrix_linear_le_of_submodule_lem_20 𝒞 h𝒞
    | succ a ih => exact fun ha => D.matrix_linear_prop_of_submodule_lem_78 𝒞 h𝒞 ha (ih (Nat.le_of_succ_le ha))
  exact D.coeff_eq_zero_of_submodule_lem 𝒞 h𝒞 (h_step_hyp_3924 _ le_rfl) x hx h_step_hyp_14332

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.V Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42
open Arithmetic2.V.WittSubspaceNs60 (specialize CoreArithmeticNs3336 WittSubspaceNs64 WittSubspaceStruct6)
open Arithmetic2.V.EffectiveForm (Bounded2)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)
open Fintype (card)
open Arithmetic2.AllDegreesForm

namespace WittSubspaceNs816

variable {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
  {n : ℕ}

private theorem witt_subspace_le_of_witt_lem_6 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (x : η → WittVector p S) (a b : ℝ) :
    CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n x a * CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n x b ≤ CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n x (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (hL p K n η S x).2.2.1 a b _ _ hy hz

private theorem witt_subspace_le_of_witt_submodule_lem_4 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (x : η → WittVector p S)
    (M : Submodule K S) {a : ℝ}
    (ha : 0 ≤ a) : M ≤ M * CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n x a := fun m hm => by
  simpa using Submodule.mul_mem_mul hm ((hL p K n η S x).1 ha (hL p K n η S x).2.1)

omit [CharP K p] in
private theorem witt_subspace_le_of_witt_lem_4 {κ : Type} (r : κ → WittVector p S) {k k' : ℕ} (h : k ≤ k') :
    submodulePrimeDef_6 p K n k r ≤ submodulePrimeDef_6 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ fun _ hQ =>
    supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans (by exact_mod_cast h))

private theorem witt_subspace_le_lem_6 {g k : ℕ} (hk : k ≤ g) :
    (g + 2) ^ 8 * k + (g + 2) ^ 8 * k + (g + 2) ^ 12 ≤ (g + 2) ^ 20 := by
  have h1 : (g + 2) ^ 8 * k ≤ (g + 2) ^ 12 :=
    calc (g + 2) ^ 8 * k ≤ (g + 2) ^ 8 * (g + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (g + 2) ^ 9 := (pow_succ _ _).symm
      _ ≤ (g + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : 3 * (g + 2) ^ 12 ≤ (g + 2) ^ 20 :=
    calc 3 * (g + 2) ^ 12 ≤ (g + 2) ^ 8 * (g + 2) ^ 12 :=
          Nat.mul_le_mul_right _
            (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ g + 2) 8))
      _ = (g + 2) ^ 20 := by rw [← pow_add]
  linarith

end WittSubspaceNs816

open WittSubspaceNs816 in
theorem witt_subspace_eq_lem_2800 : WittSubspaceNs816 := by
  intro hL val_fld_5316 γ ι ζ φ μ κ _ _ _ _ _ _ 𝒜 n k len g lin_indep_exists_lem den cof num ρ' hn hP hg hsize hb h_le_hyp_10960 p _
    c' c hc hchain τ s s' hτ k' hk' S _ _ x E hE hnum 𝒪 𝓡
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (AlgClosureLoc6 p) S).injective p
  obtain ⟨t, CombinatoricsGraphNs948, u, hX, h_le_hyp_2940, hu, ht, h_step_hyp_16738, hus, hDs, h_step_hyp_48522, -, h_val_hyp_2⟩ :=
    witt_subspace_prop_of_prime_lem_20 hL 𝒜 n k g den cof num hn hP hg hsize hb p c' c hc S (x ∘ .inl) E hE
  obtain ⟨𝒞, h0, core_arithmetic_exists_lem_630, hlast⟩ := hchain S t CombinatoricsGraphNs948 h_le_hyp_2940
  let y : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) → WittVector p S :=
    fun o => o.elim E (x ∘ .inl)
  let cS : γ → WittVector p S := fun a => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c a)
  let J := CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n y
  let h_eq_hyp_5668 := CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n (fun o : Option ι => o.elim CombinatoricsGraphNs948 t) k
  let h_eq_hyp_710 := submodulePrimeDef_6 p (AlgClosureLoc6 p) n k fun i => abelianHeightsDef_36 cS t (𝒜.ρ i)
  obtain ⟨hmono, -, -, -, -, -, -, hsub⟩ := hL p (AlgClosureLoc6 p) n _ S y
  have h_lt_hyp_224 : k ≤ g := by omega
  have h_le_hyp_4478 : (g + 2) ^ 20 ≤ k' := hk'
  have hsum := witt_subspace_le_lem_6 h_lt_hyp_224
  have hA : (g + 2) ^ 8 * k + (g + 2) ^ 8 * k ≤ k' :=
    (Nat.le_add_right _ _).trans (hsum.trans h_le_hyp_4478)
  have h_le_hyp_8430 : g ≤ k' := (Nat.le_add_right g 2).trans ((Nat.le_self_pow (by norm_num) _).trans h_le_hyp_4478)
  have hO : h_eq_hyp_5668 ≤ J (((g + 2) ^ 8 * k : ℕ) : ℝ) := by
    have := hsub (Option ι) (fun o => o.elim CombinatoricsGraphNs948 t) ((g + 2) ^ 8) k fun o => by
      cases o; exacts [h_step_hyp_16738, ht _]
    simpa using this
  have hρ : ∀ i, abelianHeightsDef_36 cS t (𝒜.ρ i) = wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) (x ∘ .inl) (specialize c' (ρ' i)) * u := by
    intro i
    rw [WittSubspaceNs60.ArtinGaloisHomogenizeNs.witt_eq_of_mvpoly_lem_66, h_le_hyp_10960 (WittVector p S)
      (fun a => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c' a)) (x ∘ .inl) cS t
      (fun a => by rw [hc a, map_mul]) hX i]
    linear_combination (-abelianHeightsDef_36 cS t (𝒜.ρ i)) * hu
  have hR : h_eq_hyp_710 ≤ 𝓡 * J (((g + 2) ^ 8 * k : ℕ) : ℝ) :=
    (congrArg (fun r => submodulePrimeDef_6 p (AlgClosureLoc6 p) n k r) (funext hρ)).le.trans
      ((witt_subspace_le_lem_36 hL _ _ u hus k).trans (mul_le_mul' (witt_subspace_le_of_witt_lem_4 _ (h_lt_hyp_224.trans h_le_hyp_8430)) le_rfl))
  have hc0 : (0 : ℝ) ≤ (((g + 2) ^ 8 * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have key : ∀ C : Submodule (AlgClosureLoc6 p) S, (C ⊔ h_eq_hyp_710) * h_eq_hyp_5668 ≤
      (C ⊔ 𝓡) * J ((((g + 2) ^ 8 * k : ℕ) : ℝ) + (((g + 2) ^ 8 * k : ℕ) : ℝ)) := fun C =>
    calc (C ⊔ h_eq_hyp_710) * h_eq_hyp_5668
        ≤ (C ⊔ 𝓡) * J (((g + 2) ^ 8 * k : ℕ) : ℝ) * J (((g + 2) ^ 8 * k : ℕ) : ℝ) :=
          mul_le_mul' (sup_le ((witt_subspace_le_of_witt_submodule_lem_4 hL _ C hc0).trans (mul_le_mul' le_sup_left le_rfl))
            (hR.trans (mul_le_mul' le_sup_right le_rfl))) hO
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul' le_rfl (witt_subspace_le_of_witt_lem_6 hL _ _ _)
  have h_le_hyp_6356 : ∀ C : Submodule (AlgClosureLoc6 p) S,
      (C ⊔ h_eq_hyp_710) * h_eq_hyp_5668 * J (((g + 2) ^ 12 : ℕ) : ℝ) ≤ (C ⊔ 𝓡) * 𝒪 := by
    intro C
    refine (mul_le_mul' (key C) le_rfl).trans ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ((witt_subspace_le_of_witt_lem_6 hL _ _ _).trans (hmono ?_))
    exact_mod_cast hsum.trans h_le_hyp_4478
  refine ⟨𝒞, h0, fun a ha => ⟨(core_arithmetic_exists_lem_630 a ha).1.trans (hO.trans (hmono ?_)), fun q hq => ?_⟩, ?_⟩
  · exact_mod_cast (Nat.le_add_right _ _).trans hA
  · obtain ⟨P, R, h_mem_hyp_1184, h_mem_hyp_1110, h_mem_hyp_4110, h_ideal_hyp_104, hPR⟩ := witt_subspace_prop_of_prime_lem_36 val_fld_5316 𝒜 n k g den cof num hn hP hg
      hb p c' c hc τ s s' hτ k' h_le_hyp_4478 S x E hE hnum t CombinatoricsGraphNs948 hX h_le_hyp_2940 hDs h_val_hyp_2 (lin_indep_exists_lem a) q
      ((𝒞 a ⊔ h_eq_hyp_710) * h_eq_hyp_5668) fun f => (core_arithmetic_exists_lem_630 a ha).2 f hq
    exact ⟨P, R, h_mem_hyp_1184, h_mem_hyp_1110, h_mem_hyp_4110, sup_le_sup_left (h_le_hyp_6356 _) _ h_ideal_hyp_104, h_le_hyp_6356 _ hPR⟩
  · refine ((key _).trans (mul_le_mul' le_rfl (hmono ?_))) hlast
    exact_mod_cast hA

end Arithmetic2.FixedDegree

end
