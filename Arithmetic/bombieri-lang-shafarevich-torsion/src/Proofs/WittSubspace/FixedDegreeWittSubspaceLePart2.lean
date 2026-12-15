import Proofs.WittSubspace.FixedDegreeSystemSubmodulePrime6
import Proofs.WittSubspace.FixedDegreeLawsWittSubspaceWittPart2
import Proofs.WittSubspace.FixedDegreeWittSubmoduleWitt
import Proofs.WittSubspace.FixedDegreeWittSubspaceLePart5
import Proofs.ArtinGalois.ArtinGaloisHomogenizeNsHomogenizeWittCoeff4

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

private theorem witt_subspace_le_of_witt_submodule_lem_4 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (x : η → WittVector p S) (M : Submodule K S) {a : ℝ}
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
