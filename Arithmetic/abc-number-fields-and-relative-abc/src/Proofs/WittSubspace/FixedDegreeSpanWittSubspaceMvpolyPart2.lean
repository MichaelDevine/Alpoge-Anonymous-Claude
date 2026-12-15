import Proofs.CoreArithmetic.CoreArithmeticNs2644TowerConstantsPart2
import Proofs.WittSubspace.FixedDegreeHypFinPlaceMatrixPart2

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial NumberField Module PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm WittSubspaceNs70
open Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612 Arithmetic2.RelativeForm
open Arithmetic2.One (lead MatrixStruct32 MatrixSumStruct2 wittSubspaceDef_38)
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open AbcStatement (ht)
open Fintype (card)

namespace WittSubspaceSpanNs

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {Q : MvPolynomial σ ℤ} (h : Bounded2 g Q) (hg : g ≤ g') :
    Bounded2 g' Q :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem witt_subspace_le_lem_436 {σ : Type} {r : ℕ} {𝓛 : PolynomialRingsNs116 σ r} {g g' : ℕ} (h : 𝓛.PolynomialRingsNs10 g) (hg : g ≤ g') :
    𝓛.PolynomialRingsNs10 g' :=
  ⟨h.1.trans hg, fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2.1 i) hg, fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2.2 i) hg⟩

theorem witt_subspace_prop_lem_18 {γ ι ζ φ μ κ : Type} {𝒜 : WittSubspaceSystemNs γ ι ζ φ μ κ} {g g' : ℕ} (h : 𝒜.PolynomialRingsNs10 g)
    (hg : g ≤ g') :
    𝒜.PolynomialRingsNs10 g' :=
  ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 h.1 hg, fun j f i => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2.1 j f i) hg, fun j f =>
      witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2.2.1 j f) hg,
    fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2.2.2 i) hg⟩

variable {s r : ℕ} {φ R : Type} [CommRing R] {P : WittSubspaceNs422 s r φ} {z : CoreArithmeticNs64 s r φ R}

theorem witt_subspace_eq_lem_2760 {W T θ g g' : ℕ} (h : P.CoreArithmeticNs2644 W T θ g) (hg : g ≤ g') : P.CoreArithmeticNs2644 W T θ g' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun j =>
      ⟨(h.2.2.2.2.1 j).1.trans hg, fun k => ((h.2.2.2.2.1 j).2 k).trans hg⟩,
    h.2.2.2.2.2⟩

theorem witt_subspace_eq_lem_12 {q q' : R → Prop} (hq : ∀ a, q a → q' a) (h : P.WittSubspaceNs36 z q) : P.WittSubspaceNs36 z q' :=
  ⟨fun l => hq _ (h.1 l), fun a => ⟨hq _ (h.2.1 a).1, hq _ (h.2.1 a).2⟩,
    fun j => ⟨hq _ (h.2.2 j).1, fun f i => hq _ ((h.2.2 j).2 f i)⟩⟩

omit [CommRing R] in
theorem witt_subspace_ne_zero_lem_160 {q q' : R → Prop} (hq : ∀ a, q a → q' a) (h : P.IsWittSubspaceEqPred6 z q) :
    P.IsWittSubspaceEqPred6 z q' :=
  ⟨fun l => ⟨hq _ (h.1 l).1, fun k => hq _ ((h.1 l).2 k)⟩, fun a =>
      ⟨hq _ (h.2.1 a).1, hq _ (h.2.1 a).2⟩,
    fun j f i => hq _ (h.2.2 j f i)⟩

theorem witt_subspace_ne_zero_lem_58 {F : Type} [Field F] {P : WittSubspaceNs422 s r φ} {z : CoreArithmeticNs64 s r φ F} {D W T e t : ℕ}
    (hz : P.MatrixLinearNs364 z D W T e t) (hu : P.WittSubspaceNs36 z (· ≠ 0)) (j : Option (Fin (s + 1))) (f : φ) :
        z.β j f ≠ 0 := by
  rcases j with _ | j
  · rw [(hz.2 f).2.1]; exact pow_ne_zero _ (hu.1 _)
  · intro h0
    have hj := ((hz.2 f).2.2 j).2.2.2
    rw [h0, zero_mul, zero_mul] at hj
    refine (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => hu.1 l))
      (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => (hu.2.2 j).2 f i))) hj.symm

theorem card_le_lem_692 {s r K : ℕ} (hK : s + r ≤ K) : card (ArtinGaloisNs64 s r) + 1 ≤ 5 * (K + 1) ^ 2 := by
  simp only [ArtinGaloisNs64, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
  nlinarith

theorem witt_subspace_prop_lem_712 {K s r l D W len h_step_hyp_19102 val_fld_1126 IsSumEqPred54 Y : ℕ} (hK : s + r ≤ K)
    (hY : Y = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1))
    (hlen : len ≤ 10 * (2 ^ l + 1) * ((s + r + 1) * (D + 2)) ^ 3)
    (h_le_hyp_12378 : h_step_hyp_19102 ≤ (val_fld_1126 + 1) * (s + r + 2) ^ 3)
    (h_step_hyp_24750 : val_fld_1126 ≤ (W + 2) ^ (4 * K)) (h_le_hyp_810 : IsSumEqPred54 + 1 ≤ 5 * (K + 1) ^ 2) :
    2 ^ l + 1 + len + h_step_hyp_19102 + r * (s + 1) + (s + 1 + 1) * (val_fld_1126 + 1) * (IsSumEqPred54 + 1) ≤ Y := by
  have c1 : len ≤ 10 * (2 ^ l + 1) * ((K + 1) * (D + 2)) ^ 3 := hlen.trans (by gcongr)
  have c2 : h_step_hyp_19102 ≤ ((W + 2) ^ (4 * K) + 1) * (K + 2) ^ 3 := h_le_hyp_12378.trans (by gcongr)
  have matrix_linear_eq_lem_12938 : r * (s + 1) ≤ K * (K + 1) := by gcongr <;> omega
  have combinatoricsGraphDef_634 : (s + 1 + 1) * (val_fld_1126 + 1) * (IsSumEqPred54 + 1) ≤
      (K + 2) * ((W + 2) ^ (4 * K) + 1) * (5 * (K + 1) ^ 2) := by
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) h_le_hyp_810
  have hX : 2 ^ l + 1 ≤ (2 ^ l + 1) * ((K + 1) * (D + 2)) ^ 3 :=
    Nat.le_mul_of_pos_right _ (pow_pos (by positivity) _)
  rw [hY]
  linarith

theorem tot_deg_le_of_mvpoly_poly_lem_340 {π ι R : Type} [CommRing R] (c : π → R) (P : MvPolynomial (π ⊕ ι) ℤ) :
    (subst c P).totalDegree ≤ P.totalDegree := by
  unfold subst
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [show (algebraMap ℤ (MvPolynomial ι R)) (P.coeff a) =
      C ((P.coeff a : R)) by simp, totalDegree_C, zero_add]
  unfold Finsupp.prod
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree ha)
  unfold Finsupp.sum
  refine Finset.sum_le_sum fun v _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  rcases v with v | v
  · simp [totalDegree_C]
  · have hX : (X v : MvPolynomial ι R).totalDegree ≤ 1 := by
      rcases subsingleton_or_nontrivial R with h | h
      · simp [Subsingleton.elim (X v : MvPolynomial ι R) 0]
      · simp [totalDegree_X]
    simpa using Nat.mul_le_mul_left (a (Sum.inr v)) hX

theorem witt_subspace_eq_of_mvpoly_poly_lem_2 {π ι R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (c : π → R)
    (P : MvPolynomial (π ⊕ ι) ℤ) : (subst c P).map f = subst (fun g => f (c g)) P := by
  unfold subst
  have : (MvPolynomial.map f).comp (aeval (R := ℤ)
      (Sum.elim (fun k => C (c k)) (X : ι → MvPolynomial ι R))).toRingHom
      = (aeval (R := ℤ) (Sum.elim (fun k => C (f (c k)))
          (X : ι → MvPolynomial ι R'))).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun v => ?_
    · simp
    · rcases v with v | v <;> simp
  exact congrArg (fun φ : MvPolynomial (π ⊕ ι) ℤ →+* MvPolynomial ι R' => φ P) this

theorem witt_subspace_eq_of_mvpoly_poly_lem_92 {σ ν R R' : Type} [Fintype ν] [DecidableEq ν] [CommRing R] [CommRing R']
    (f : R →+* R')
    (ρ : ν → MvPolynomial (σ ⊕ ν) R) : (matrixDetDerivDef ρ).map f = matrixDetDerivDef fun i => (ρ i).map f := by
  unfold matrixDetDerivDef
  rw [show (MvPolynomial.map f) _ = (MvPolynomial.map f : MvPolynomial (σ ⊕ ν) R →+* _) _ from rfl,
    RingHom.map_det]
  congr 1
  ext i j
  simp [pderiv_map]

section Span
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

theorem witt_subspace_prop_of_witt_lem_20 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {c c' : ℕ} {a : WittVector p S}
    (h : ArtinGaloisNs544 p K n w c a)
    (hc : c ≤ c') : ArtinGaloisNs544 p K n w c' a := fun j hj => by
  have hle : (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤
      (c' : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by
    gcongr
  exact (hL p K n η S w).1 hle (h j hj)

private theorem witt_eq_lem_242 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (c : ℕ) (m : ℤ) :
    ArtinGaloisNs544 p K n w c (m : WittVector p S) :=
  witt_subspace_prop_of_witt_lem_20 hL (c := 0) (by simpa using (hL p K n η S w).2.2.2.2.1 m) (Nat.zero_le c)

private theorem witt_prop_lem_32 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (a : WittVector p K) :
    ArtinGaloisNs544 p K n w ((0 : ℕ) : ℝ) (WittVector.map (algebraMap K S) a) := fun j _ => by
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one]
  refine Submodule.smul_mem _ _ ?_
  simpa using (hL p K n η S w).2.1

private theorem witt_subspace_prop_of_witt_lem_40 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {c c' : ℕ} {a b : WittVector p S}
    (ha : ArtinGaloisNs544 p K n w c a)
    (hb : ArtinGaloisNs544 p K n w c' b) : ArtinGaloisNs544 p K n w (c + c' : ℕ) (a * b) :=
  (hL p K n η S w).2.2.2.2.2.2.1 c c' a b ha hb

private theorem sum_mem_of_witt_lem_4 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {c : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → WittVector p S)
    (h : ∀ i ∈ s, ArtinGaloisNs544 p K n w c (f i)) : ArtinGaloisNs544 p K n w c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (ArtinGaloisNs544 p K n w c)
      (fun _ _ ha hb => ((hL p K n η S w).2.2.2.2.2.1 c _ _ ha hb).1)
    (by simpa using witt_eq_lem_242 hL (w := w) c 0) h

private theorem witt_subspace_prop_of_witt_lem_78 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {c : ℕ} {a : WittVector p S}
    (ha : ArtinGaloisNs544 p K n w c a) (m : ℕ) :
    ArtinGaloisNs544 p K n w (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using witt_eq_lem_242 hL (w := w) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact witt_subspace_prop_of_witt_lem_40 hL ih ha

private theorem sum_prod_mem_of_witt_lem_4 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {ι : Type} [DecidableEq ι] (s : Finset ι)
    (c : ι → ℕ)
    (f : ι → WittVector p S) (h : ∀ i ∈ s, ArtinGaloisNs544 p K n w (c i) (f i)) :
    ArtinGaloisNs544 p K n w (∑ i ∈ s, c i : ℕ) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using witt_eq_lem_242 hL (w := w) 0 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact witt_subspace_prop_of_witt_lem_40 hL (h i (Finset.mem_insert_self i s))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Span

theorem witt_tot_deg_eq_of_mvpoly_lem (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    {S : Type}
    [CommRing S] [Algebra K S] (n : ℕ) {γ ι : Type} (c : γ → WittVector p K)
        (x : ι → WittVector p S)
    (E : WittVector p S) (A : MvPolynomial (γ ⊕ ι) ℤ) :
    ArtinGaloisNs544 p K n (fun o : Option ι => o.elim E x) ((A.totalDegree + 1 : ℕ) : ℝ)
      (E * abelianHeightsDef_36 (fun g => WittVector.map (algebraMap K S) (c g)) x A) := by
  classical
  set w : Option ι → WittVector p S := fun o => o.elim E x
  have h_step_hyp_20834 : ∀ v : γ ⊕ ι, ArtinGaloisNs544 p K n w ((1 : ℕ) : ℝ)
      (Sum.elim (fun g => WittVector.map (algebraMap K S) (c g)) x v) := by
    rintro (g | l)
    · exact witt_subspace_prop_of_witt_lem_20 hL (witt_prop_lem_32 hL (c g)) zero_le_one
    · exact_mod_cast (hL p K n (Option ι) S w).2.2.2.1 (some l)
  have hA : ArtinGaloisNs544 p K n w (A.totalDegree : ℝ)
      (abelianHeightsDef_36 (fun g => WittVector.map (algebraMap K S) (c g)) x A) := by
    unfold abelianHeightsDef_36
    rw [coe_eval₂Hom, eval₂_eq]
    refine sum_mem_of_witt_lem_4 hL _ _ fun d hd => ?_
    refine witt_subspace_prop_of_witt_lem_20 hL (c := 0 + ∑ i ∈ d.support, d i * 1)
      (witt_subspace_prop_of_witt_lem_40 hL (witt_eq_lem_242 hL _ _)
          (sum_prod_mem_of_witt_lem_4 hL _ _ _ fun i _ => witt_subspace_prop_of_witt_lem_78 hL (h_step_hyp_20834 i) _)) ?_
    simpa [Finsupp.sum] using le_totalDegree hd
  rw [add_comm]
  exact witt_subspace_prop_of_witt_lem_40 hL (by exact_mod_cast (hL p K n (Option ι) S w).2.2.2.1 none) hA

theorem witt_subspace_prop_of_witt_mvpoly_lem_74 {p : ℕ} [Fact p.Prime] {m : ℕ} {K σ ν : Type} [Field K] [Fintype ν]
    [DecidableEq ν]
    {ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)} {θ k k' : ℕ} {Q : MatrixLinearNs166 K (m + 1) (σ ⊕ ν)}
    (h : IsWittMvpolyPropPred4 p m ρ θ k Q) (hk : k ≤ k') : IsWittMvpolyPropPred4 p m ρ θ k' Q := by
  obtain ⟨E, hE, hQ⟩ := h
  have hd : ∀ {ι : Type} (dep : ι → ℕ), IsSubmoduleAbsLePred p dep K 1 (k : ℝ) ≤ IsSubmoduleAbsLePred p dep K 1 (k' : ℝ) := fun dep =>
    restrictSupport_mono K (Set.ofPred_subset_ofPred.2 fun _ ha => le_trans ha (Nat.cast_le.2 hk))
  refine ⟨E, hE.trans hk, mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ (hd _))) (hd _) hQ⟩

end WittSubspaceSpanNs

open WittSubspaceSpanNs WittSubspaceSpanNs.CoreArithmeticNs2644 in
theorem witt_subspace_exists_lem_44 : WittSubspaceSpanNs := by
  intro val_fld_5846 h_step_hyp_30558 h_step_hyp_60506 h_step_hyp_36448 h_eq_hyp_544 h_eq_hyp_1904 h_step_hyp_15962 h_step_hyp_44430 F _ _ K k L s r 𝓛 c x V A J hk h_lt_hyp_880 hs hr hK
      h_step_hyp_17684 h_le_hyp_8720 matrix_eq_zero_lem_168 h_eq_hyp_7622
  by_contra hno
  obtain ⟨mvpolyPolyDef_1426, hyA⟩ : ∃ n, n = 2 * L + 40 * (K + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ n, n = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * mvpolyPolyDef_1426 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ n, n = l + 10 * K + 10 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ n, n = K * 2 ^ l * (l + 10 * K + 10) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ n, n = l + K * (10 * K + 15 + mvpolyPolyDef_1426) + 1 := ⟨_, rfl⟩
  obtain ⟨mvpolyPolyIdealDef_200, h_step_hyp_56252⟩ : ∃ n, n = K * (K * (10 * K + 15 + mvpolyPolyDef_1426) + mvpolyPolyDef_1426 + 5) + 3 := ⟨_, rfl⟩
  obtain ⟨hK1, artin_galois_eq_lem_3756, h_step_hyp_27566, h_eq_hyp_5894, hKW, hθ, h_mem_hyp_2734, hB, h_step_hyp_50414⟩ :=
      matrix_linear_le_lem_2140 hk h_lt_hyp_880 hs hr hK hyA hl hD hW hT h_step_hyp_56252
  obtain ⟨IsAbelianHeightsLePred110, h_step_hyp_13988⟩ : ∃ n, n = W + 2 ^ 2 ^ L := ⟨_, rfl⟩
  obtain ⟨MatrixLinearNs556, h_measurable_hyp_90⟩ : ∃ n, n = artinGaloisDef_40 (2 ^ l + 2) 2 (D + 1) := ⟨_, rfl⟩
  obtain ⟨G2, val_fld_4718⟩ : ∃ n, n = artinGaloisDef_40 0 2 IsAbelianHeightsLePred110 := ⟨_, rfl⟩
  have h_le_hyp_4750 : MatrixLinearNs556 ≤ (2 ^ l + 2 + (D + 1) + 2) ^ (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) :=
      h_measurable_hyp_90 ▸ (h_step_hyp_30558 _).2.1 _ _
  have h_le_hyp_1966 : G2 ≤ (0 + (W + 2 ^ 2 ^ L) + 2) ^ (0 + 11) ^ (2 * 9 ^ 2) :=
      val_fld_4718 ▸ h_step_hyp_13988 ▸ (h_step_hyp_30558 _).2.1 _ _
  obtain ⟨mvpolyPolyDef_502, h_le_hyp_11190⟩ : ∃ n, n = s + r + D + W + T + MatrixLinearNs556 + G2 + (W + 2) ^ (4 * K) + 2 ^ 2 ^ L :=
      ⟨_, rfl⟩
  obtain ⟨polynomialRingsDef_228, h_poly_hyp_80⟩ : ∃ n, n = (mvpolyPolyDef_502 + 2) ^ 20 + 10 * (K + 1) * (2 ^ 2 ^ L + 1) * W + 2 ^ l + 2 ^ l :=
      ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ n, n = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1) :=
          ⟨_, rfl⟩
  obtain ⟨diffOnDiffProdDef, constantH⟩ : ∃ n, n = (polynomialRingsDef_228 + 2) ^ 100 + Y := ⟨_, rfl⟩
  obtain ⟨hTop, h_step_hyp_10654⟩ := tower hk h_lt_hyp_880 hs hr hK hyA hl hD hW h_le_hyp_4750 h_le_hyp_1966 (hT ▸ h_le_hyp_11190) h_poly_hyp_80 hY constantH
  have hXC : mvpolyPolyDef_502 + 2 ≤ polynomialRingsDef_228 := by
    have := Nat.le_self_pow (by norm_num : (20 : ℕ) ≠ 0) (mvpolyPolyDef_502 + 2); rw [h_poly_hyp_80]; omega
  have hCF : polynomialRingsDef_228 + 2 ≤ diffOnDiffProdDef := by
    have := Nat.le_self_pow (by norm_num : (100 : ℕ) ≠ 0) (polynomialRingsDef_228 + 2); rw [constantH]; omega
  have h_le_hyp_12194 : diffOnDiffProdDef + 2 ≤ 2 ^ 2 ^ wittSubspaceDef_362 K k L s :=
    (Nat.le_self_pow (pow_ne_zero _ (by norm_num)) _).trans hTop
  have h_le_hyp_526 : G2 ≤ mvpolyPolyDef_502 := by rw [h_le_hyp_11190]; omega
  have h_le_hyp_13994 : 2 ^ 2 ^ L ≤ mvpolyPolyDef_502 := by rw [h_le_hyp_11190]; omega
  have h_step_hyp_20030 : ∀ y : F, 0 ≤ ht y := fun y =>
      div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_le_hyp_3772 : 0 ≤ height_2 c := add_nonneg zero_le_one (Finset.sum_nonneg fun g _ => h_step_hyp_20030 _)
  have hfe : 1 ≤ finrankLogDef_14 F := (val_fld_5846 F).1 ▸ ((val_fld_5846 F).2 1).1
  have h_le_hyp_3824 : finrankLogDef_14 F ≤ mvpolyPolyIdealDef_30 (2 ^ wittSubspaceDef_362 K k L s) F :=
    (val_fld_5846 F).1 ▸ ((val_fld_5846 F).2 1).2.2 _ Nat.one_le_two_pow
  have h_lt_hyp_1466 : 0 ≤ J := le_trans (by have := ((val_fld_5846 F).2 (2 ^ wittSubspaceDef_362 K k L s)).1; positivity) matrix_eq_zero_lem_168

  have h_lt_hyp_2276 : 0 < 2 ^ 2 ^ L := by positivity
  have h_lt_hyp_114 : 0 < 2 ^ l := by positivity
  have h_le_hyp_1644 : ((artinGaloisDef_40 0 2 IsAbelianHeightsLePred110 : ℕ) : ℝ) * (height_2 c + finrankLogDef_14 F) ≤ J := by
    refine le_trans ?_ matrix_eq_zero_lem_168
    rw [← val_fld_4718]
    have : (G2 : ℝ) ≤ ((2 ^ 2 ^ wittSubspaceDef_362 K k L s : ℕ) : ℝ) := by exact_mod_cast (by omega : G2 ≤ _)
    gcongr
  obtain ⟨e, he, h_step_hyp_3046⟩ := h_eq_hyp_544 (2 ^ l) D
  obtain ⟨φ, hφ, P, h_step_hyp_58890, h_step_hyp_52294, h_step_hyp_61968⟩ :=
      h_step_hyp_15962 F K k s r D W T (r * (l - mvpolyPolyDef_1426 - 4)) mvpolyPolyIdealDef_200 IsAbelianHeightsLePred110 𝓛 c x V A J hk hs hK h_step_hyp_27566
    h_eq_hyp_5894 hKW hθ h_mem_hyp_2734 (h_step_hyp_13988 ▸ Nat.le_add_right _ _)
            (witt_subspace_le_lem_436 h_step_hyp_17684 (h_step_hyp_13988 ▸ Nat.le_add_left _ _)) h_le_hyp_8720 h_le_hyp_1644 h_eq_hyp_7622 hno
  rw [← val_fld_4718] at h_step_hyp_52294
  obtain ⟨z₀, a₀, b₀, hzx, h_step_hyp_20162, h_ideal_le_hyp_8, h_step_hyp_50932, hrel, hinf, hfin, horder⟩ := h_step_hyp_61968 e
  replace he : e ≤ MatrixLinearNs556 := by rw [h_measurable_hyp_90]; exact he
  obtain ⟨ι, hι, 𝒜, h_card_le_hyp_66, h𝒜, h_closed_hyp_62, h_closed_hyp_28⟩ := h_eq_hyp_1904 s r D W T (r * (l - mvpolyPolyDef_1426 - 4)) e G2 mvpolyPolyDef_502 φ P 𝓛
    (witt_subspace_eq_lem_2760 h_step_hyp_52294 h_le_hyp_526) (witt_subspace_le_lem_436 h_step_hyp_17684 h_le_hyp_13994) (by rw [h_le_hyp_11190]; omega)
  obtain ⟨len, hlen, lin_indep_exists_lem, sumDef_588, h_step_hyp_46712⟩ := h_step_hyp_3046 s r W T (r * (l - mvpolyPolyDef_1426 - 4)) (2 ^ l) G2 polynomialRingsDef_228 φ P
    (witt_subspace_eq_lem_2760 h_step_hyp_52294 (by omega)) h_step_hyp_27566 hB (by
      beta_reduce; rw [← h_measurable_hyp_90]; have := Nat.le_self_pow (by norm_num : (20 : ℕ) ≠ 0) (mvpolyPolyDef_502 + 2); omega)

  have h_step_hyp_57226 : ∀ {R : Type} [CommRing R] (c' : 𝓛.γ → R) (i : Fin r),
      (subst c' (𝓛.ρ i)).totalDegree ≤ 2 ^ 2 ^ L :=
    fun c' i => (tot_deg_le_of_mvpoly_poly_lem_340 c' _).trans (h_step_hyp_17684.2.2 i).1
  have hCA : ∀ (p : ℕ) [Fact p.Prime], diffOnDiffProdDef < p → ∀ c', 𝒜.WittPrimeStruct2 p (2 ^ l + 1) diffOnDiffProdDef len lin_indep_exists_lem c' := by
    intro p _ hp c' S _ _ IsCoreArithmeticLtPred36 E
    dsimp only
    intro hE
    have h_lt_hyp_808 : polynomialRingsDef_228 < p := by omega
    obtain ⟨z, h_step_hyp_38556, h_step_hyp_19142, h_step_hyp_30652, h_step_hyp_32766, h_step_hyp_26708, h_step_hyp_61674⟩ :=
      h_closed_hyp_62 (WittVector p S) (fun g => WittVector.map (algebraMap (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) S)
          (c' g)) IsCoreArithmeticLtPred36 E hE
    obtain ⟨Q, hQa, h_eq_hyp_7032, h_step_hyp_19510⟩ := h_step_hyp_36448 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (Fin s) (Fin r)
        (fun i => subst c' (𝓛.ρ i)) K (2 ^ L)
      l mvpolyPolyDef_1426 (2 ^ l) (by simpa using hr) (by simpa using hK) (fun i => h_step_hyp_57226 c' i)
          (by omega) le_rfl artin_galois_eq_lem_3756 h_step_hyp_50414
    rw [Fintype.card_fin, ← hW] at hQa h_eq_hyp_7032
    rw [← hD] at hQa
    have h_step_hyp_26526 : T - 1 = l + K * (10 * K + 15 + mvpolyPolyDef_1426) := by omega
    have hq : ∀ a, (∃ A : MvPolynomial (𝓛.γ ⊕ ι) ℤ, A.totalDegree ≤ (mvpolyPolyDef_502 + 2) ^ 20 ∧
        a = E * abelianHeightsDef_36 (fun g => WittVector.map (algebraMap (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) S) (c' g)) IsCoreArithmeticLtPred36 A) →
        ArtinGaloisNs544 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (2 ^ l + 1) (fun o : Option ι => o.elim E IsCoreArithmeticLtPred36) (polynomialRingsDef_228 : ℝ) a := by
      rintro a ⟨A', hA', rfl⟩
      exact witt_subspace_prop_of_witt_lem_20 h_step_hyp_60506 (witt_tot_deg_eq_of_mvpoly_lem h_step_hyp_60506 p _ _ c' IsCoreArithmeticLtPred36 E A') (by omega)
    have h_sum_mem_hyp_144 : wittMvpolyPolyDef_6 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) z.x (matrixDetDerivDef fun i => subst c' (𝓛.ρ i)) =
        eval z.x (matrixDetDerivDef fun i => subst
            (fun g => WittVector.map (algebraMap (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) S) (c' g))
          (𝓛.ρ i)) := by
      simp only [wittMvpolyPolyDef_6, coe_eval₂Hom, eval₂_eq_eval_map, witt_subspace_eq_of_mvpoly_poly_lem_92, witt_subspace_eq_of_mvpoly_poly_lem_2]
    have hc := h_step_hyp_46712 p h_lt_hyp_808 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) S (Option ι) (fun i => subst c' (𝓛.ρ i)) Q z
      (fun o : Option ι => o.elim E IsCoreArithmeticLtPred36) (fun i => (h_step_hyp_57226 c' i).trans (by omega)) hQa
      (witt_subspace_prop_of_witt_mvpoly_lem_74 h_eq_hyp_7032 (by omega)) (by rw [h_step_hyp_26526]; exact h_step_hyp_19510) h_step_hyp_38556
      (witt_subspace_eq_lem_12 (fun a ⟨h1, a', h2, h3⟩ => ⟨hq a h1, a', h2, hq a' h3⟩) h_step_hyp_19142)
      (by obtain ⟨h1, a', h2, h3⟩ := h_step_hyp_30652; rw [h_sum_mem_hyp_144]; exact ⟨hq _ h1, a', h2, hq _ h3⟩)
      (witt_subspace_ne_zero_lem_160 hq h_step_hyp_32766) diffOnDiffProdDef (by omega)
    have e1 : primePrimeDef (fun i => (subst c' (𝓛.ρ i)).map
        (WittVector.map (algebraMap (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) S))) z =
        fun i => abelianHeightsDef_36 (fun g => WittVector.map (algebraMap (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) S) (c' g)) IsCoreArithmeticLtPred36
            (𝒜.ρ i) := by
      funext i; simp only [witt_subspace_eq_of_mvpoly_poly_lem_2]; exact h_step_hyp_61674 i
    have h_le_hyp_2972 := fun j f => (h_step_hyp_26708 j f).1
    have h_le_hyp_1730 : ∀ j f, P.wittSubspaceDef_20 z j f = fun i =>
        E * abelianHeightsDef_36 (fun g => WittVector.map (algebraMap (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) S) (c' g)) IsCoreArithmeticLtPred36
            (𝒜.z j f i) :=
      fun j f => funext (h_step_hyp_26708 j f).2
    rw [e1] at hc
    simp only [h_le_hyp_2972, h_le_hyp_1730] at hc
    simpa only [add_tsub_cancel_right] using hc

  rw [← val_fld_4718] at h_step_hyp_20162 h_step_hyp_50932
  obtain ⟨t, polynomial_rings_le_lem_1402, hD0, h_eq_hyp_298, h_eq_hyp_5982⟩ := h_closed_hyp_28 F c z₀ (fun a => ht a ≤ (G2 : ℝ) * J) h_step_hyp_20162 h_ideal_le_hyp_8
    (by rw [hzx]; simpa [MvPolynomial.coe_aeval_eq_eval] using h_le_hyp_8720.prop_fld_1786) h_step_hyp_50932
  have h_step_hyp_52202 : 2 ^ l + 1 + len + card ι + card (Fin r × Option (Fin s)) +
      card (Option (Fin (s + 1))) * (card φ + 1) * (card (ArtinGaloisNs64 s r) + 1) ≤ Y := by
    have := witt_subspace_prop_lem_712 hK hY hlen h_card_le_hyp_66 h_step_hyp_58890 (card_le_lem_692 (s := s) (r := r) hK)
    simpa only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin] using this
  have h_le_hyp_14450 : (G2 : ℝ) ≤ diffOnDiffProdDef := by exact_mod_cast (by omega : G2 ≤ diffOnDiffProdDef)
  refine h_step_hyp_44430 𝓛.γ ι (ArtinGaloisNs64 s r) φ (Option (Fin (s + 1))) (Fin r × Option (Fin s)) 𝒜
      (2 ^ l + 1) len Y diffOnDiffProdDef lin_indep_exists_lem
    (Nat.succ_pos _) h_step_hyp_52202 (by omega) (by have := h_step_hyp_17684.1; omega)
        (witt_subspace_prop_lem_18 h𝒜 (by omega)) hCA F J c t
    (fun _ => a₀) (fun _ => b₀) ?_ (fun i =>
        (polynomial_rings_le_lem_1402 i).trans (mul_le_mul_of_nonneg_right h_le_hyp_14450 h_lt_hyp_1466)) hD0 ?_
    (fun i => (h_eq_hyp_5982 i).trans (hrel i)) ?_ ?_ ?_
  · have h1 : ((diffOnDiffProdDef : ℝ) + 2) ^ ((Y + 2) ^ 10 ^ 20) ≤ ((2 ^ 2 ^ wittSubspaceDef_362 K k L s : ℕ) : ℝ) := by
      exact_mod_cast hTop
    have h2 := ((val_fld_5846 F).2 _).2.2 _ h_step_hyp_10654
    refine le_trans ?_ matrix_eq_zero_lem_168
    have h3 : 0 ≤ height_2 c + mvpolyPolyIdealDef_30 ((Y + 2) ^ 10 ^ 20) F :=
        add_nonneg h_le_hyp_3772 (by linarith [((val_fld_5846 F).2 ((Y + 2) ^ 10 ^ 20)).1])
    exact (mul_le_mul_of_nonneg_right h1 h3).trans (by gcongr)
  · intro j f h
    have := (h_eq_hyp_298 j f).1
    rw [h, zero_div] at this
    exact witt_subspace_ne_zero_lem_58 h_step_hyp_20162 h_ideal_le_hyp_8 j f this.symm
  · intro j w i; rw [(h_eq_hyp_298 j _).2 i]; exact hinf j w i
  · intro j w i; rw [(h_eq_hyp_298 j _).2 i]; exact hfin j w i
  · intro i _
    have h_eq_hyp_9734 : (fun f => abelianHeightsDef_36 c t (𝒜.β (lin_indep_exists_lem i) f) / abelianHeightsDef_36 c t 𝒜.D) = z₀.β (lin_indep_exists_lem i) :=
        funext fun f => (h_eq_hyp_298 _ f).1
    rw [h_eq_hyp_9734]
    exact horder (lin_indep_exists_lem i) fun j' h => sumDef_588 i j' h

end Arithmetic2.FixedDegree

end

namespace Arithmetic2.FixedDegree
open Arithmetic2.V.WittSubspaceNs66

private lemma core_arithmetic_le_lem_4340 (m : ℕ) : m < 2 ^ 2 ^ m :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)

private lemma core_arithmetic_le_lem_540 (g d b X : ℕ) (hg : g ≤ (d + b + 2) ^ X) (hb : d + 2 ≤ b)
    (hX : 1 ≤ X) : g + 2 ≤ (4 * b) ^ X := by
  have h1 : (d + b + 2) ^ X ≤ (2 * b) ^ X := Nat.pow_le_pow_left (by omega) X
  have h2 : 2 ≤ (2 * b) ^ X :=
    calc 2 ≤ (2 * b) ^ 1 := by rw [pow_one]; omega
      _ ≤ (2 * b) ^ X := Nat.pow_le_pow_right (by omega) hX
  have h3 : 2 ≤ 2 ^ X :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ X := Nat.pow_le_pow_right (by norm_num) hX
  have h4 : (4 * b) ^ X = 2 ^ X * (2 * b) ^ X := by rw [← mul_pow]; ring_nf
  rw [h4]
  nlinarith

private lemma core_arithmetic_le_lem_6780 (m d k : ℕ) (hm : 1 ≤ m) :
    (2 ^ m + 2) * ((d + 11) ^ k * (d + 3)) ≤ 2 ^ (m + (k + 2) * (d + 11)) := by
  have e1 : 2 ^ m + 2 ≤ 2 ^ (m + 1) := by
    have : 2 ≤ 2 ^ m :=
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    rw [pow_succ]; omega
  have e2 : (d + 11) ^ k ≤ 2 ^ (k * (d + 11)) :=
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans_eq (pow_mul' 2 k (d + 11)).symm
  have matrix_linear_eq_lem_9940 : d + 3 ≤ 2 ^ (d + 11) :=
    le_trans (by omega) (Nat.lt_two_pow_self (n := d + 11)).le
  calc (2 ^ m + 2) * ((d + 11) ^ k * (d + 3))
      ≤ 2 ^ (m + 1) * (2 ^ (k * (d + 11)) * 2 ^ (d + 11)) :=
        Nat.mul_le_mul e1 (Nat.mul_le_mul e2 matrix_linear_eq_lem_9940)
    _ = 2 ^ (m + 1 + k * (d + 11) + (d + 11)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
    _ ≤ 2 ^ (m + (k + 2) * (d + 11)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private lemma core_arithmetic_le_lem_1072 (hF : IsCoreArithmeticLePred296) (d L : ℕ) :
    coreArithmeticDef_2668 d L ≤ (d + 2 ^ 2 ^ (L + 8 * (d + 3)) + 2) ^ ((d + 11) ^ 1458) := by
  have h := (hF d).2.1 (9 ^ 3) (2 ^ 2 ^ (L + 8 * (d + 3)))
  rw [show 2 * 9 ^ 3 = 1458 by norm_num] at h
  exact h

theorem core_arithmetic_le_lem_4174 : IsCoreArithmeticEqPred776 := by
  intro hF d L
  have hB : d + 2 ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) :=
    le_trans (by omega) (core_arithmetic_le_lem_4340 (L + 8 * (d + 3))).le
  have hX : ∀ k, 1 ≤ (d + 11) ^ k := fun k => Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h1 := core_arithmetic_le_lem_540 _ _ _ _ (core_arithmetic_le_lem_1072 hF d L) hB (hX 1458)
  have h4 : 4 * 2 ^ 2 ^ (L + 8 * (d + 3)) = 2 ^ (2 ^ (L + 8 * (d + 3)) + 2) := by
    rw [pow_add]; ring
  have val_fld_2332 : L + 8 * (d + 3) + (1458 + 2) * (d + 11) = L + coreArithmeticDef_2110 d := by
    simp only [coreArithmeticDef_2110]; omega
  calc (coreArithmeticDef_2668 d L + 2) ^ (d + 3)
      ≤ ((4 * 2 ^ 2 ^ (L + 8 * (d + 3))) ^ ((d + 11) ^ 1458)) ^ (d + 3) :=
        Nat.pow_le_pow_left h1 _
    _ = 2 ^ ((2 ^ (L + 8 * (d + 3)) + 2) * ((d + 11) ^ 1458 * (d + 3))) := by
        rw [h4, ← pow_mul, ← pow_mul]
    _ ≤ 2 ^ 2 ^ (L + 8 * (d + 3) + (1458 + 2) * (d + 11)) :=
        Nat.pow_le_pow_right (by norm_num) (core_arithmetic_le_lem_6780 _ d 1458 (by omega))
    _ = 2 ^ 2 ^ (L + coreArithmeticDef_2110 d) := by rw [val_fld_2332]

end Arithmetic2.FixedDegree

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.AllDegreesForm.WittSubspaceNs612 Arithmetic2.RelativeForm
open AbcStatement (ht)

namespace AbelianHeightsNs58

private theorem log_height_le_lem_88 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem sum_le_lem_770 {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) :
    0 ≤ height_2 c := by
  unfold height_2
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => log_height_le_lem_88 (c j)]

private theorem abelian_heights_le_lem_526 (g d : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    h + ((g : ℝ) + 1) ^ d * (g * h) ≤ (((g + 1) ^ (d + 1) : ℕ) : ℝ) * h := by
  have h1 : (1 : ℝ) ≤ ((g : ℝ) + 1) ^ d :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  push_cast
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right h1 hh]

private theorem abelian_heights_le_lem_448 (h_step_hyp_24042 : IsCoreArithmeticLePred194) (d L : ℕ) : 2 ^ 2 ^ L ≤ coreArithmeticDef_2668 d L :=
  (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))).trans
    (h_step_hyp_24042 d _)

end AbelianHeightsNs58

open AbelianHeightsNs58 in
theorem abelian_heights_eq_lem_1792 : AbelianHeightsNs58 := by
  intro _ hnext h_step_hyp_8128 h_step_hyp_24042 h_step_hyp_29076 hmono k F _ _ _ _ _ d n L s x₀ 𝓛 c hd h0 h1 hs hsize h_step_hyp_42128 hL
      h_step_hyp_41356 h_finrank_le_hyp_52
  have hrel : IsMvpolyPolyExistsPred246 (coreArithmeticDef_2668 d L) (coreArithmeticDef_2668 d L * height_2 c)
      (coeffDef_90 k d x₀ ∘ 𝓛.e) :=
    h_step_hyp_8128 k F d n L x₀ 𝓛 c hd h0 h1 hsize h_step_hyp_42128 (by omega) hL h_step_hyp_41356 h_finrank_le_hyp_52
  obtain ⟨h_step_hyp_10992, c', hsz', hst', hs', h_eq_hyp_7622⟩ :=
    hnext k d _ 𝓛 c _ _ (hmono _ _ 𝓛 _ _ (abelian_heights_le_lem_448 h_step_hyp_24042 d L) hsize) h_step_hyp_42128 hrel
  refine ⟨h_step_hyp_10992, c', by omega, hmono _ _ h_step_hyp_10992 _ _ (h_step_hyp_29076 d L) hsz', hst', ?_⟩
  exact h_eq_hyp_7622.trans (abelian_heights_le_lem_526 _ d (sum_le_lem_770 c))

end Arithmetic2.FixedDegree

end
