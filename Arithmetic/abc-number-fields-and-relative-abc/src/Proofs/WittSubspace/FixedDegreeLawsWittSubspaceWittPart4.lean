import Proofs.WittSubspace.FixedDegreeLawsWittSubspaceWittPart3
import Proofs.WittSubspace.CombinatoricsGraphNs30WittSubmoduleLe70

noncomputable section
namespace Arithmetic2.FixedDegree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.V Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42
open Arithmetic2.V.WittSubspaceNs60 (specialize CoreArithmeticNs3336 WittSubspaceNs64 WittSubspaceStruct6)
open Arithmetic2.V.EffectiveForm (Bounded2)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)
open Fintype (card)
open Arithmetic2.AllDegreesForm

namespace WittSubspaceLawsNs4

section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

theorem witt_subspace_prop_of_witt_lem_82 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {c c' : ℝ} {a : WittVector p S}
    (h : CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x c a)
    (hc : c ≤ c') : CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)

theorem witt_subspace_prop_of_witt_lem_20 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {c c' : ℕ} {a : WittVector p S}
    (h : CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x c a)
    (hc : c ≤ c') : CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x c' a :=
  witt_subspace_prop_of_witt_lem_82 hL h (Nat.cast_le.2 hc)

omit [CharP K p] in
theorem witt_sum_mem_lem (c : ℝ) : CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _

omit [CharP K p] in
theorem witt_prop_lem_16 (w : WittVector p K) (c : ℕ) :
    CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x c (WittVector.map (algebraMap K S) w) := fun j _ => by
  rw [WittVector.map_coeff]
  refine CombinatoricsGraphNs30.submodule_le_lem_70 p K n x ?_ (CombinatoricsGraphNs30.supp_coeff_mem_lem_12 p K n x _)
  positivity

theorem witt_eq_lem_102 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (l : η) : CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x ((1 : ℕ) : ℝ) (x l) := by
  rw [Nat.cast_one]; exact (hL p K n η S x).2.2.2.1 l

theorem witt_eq_lem_242 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (c : ℕ) (m : ℤ) :
    CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x c (m : WittVector p S) :=
  witt_subspace_prop_of_witt_lem_82 hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)

theorem witt_subspace_prop_of_witt_lem_24 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {c : ℕ} {a b : WittVector p S}
    (ha : CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x c a)
    (hb : CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x c b) : CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1

theorem witt_subspace_prop_of_witt_lem_40 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {c c' : ℕ} {a b : WittVector p S}
    (ha : CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x c a)
    (hb : CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x c' b) : CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x ((c + c' : ℕ) : ℝ) (a * b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb

theorem witt_subspace_prop_of_witt_lem_78 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {c : ℕ} {a : WittVector p S}
    (ha : CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x c a) (m : ℕ) :
    CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x ((m * c : ℕ) : ℝ) (a ^ m) := by
  induction m with
  | zero => simpa using witt_eq_lem_242 hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact witt_subspace_prop_of_witt_lem_40 hL ih ha

theorem sum_mem_of_witt_lem_4 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {c : ℕ} {α : Type} (s : Finset α) (f : α → WittVector p S)
    (h : ∀ i ∈ s, CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x c (f i)) : CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_sum_mem_lem (x := x) (K := K) (n := n) (c : ℝ)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact witt_subspace_prop_of_witt_lem_24 hL (h i (Finset.mem_insert_self _ _))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sum_prod_mem_of_witt_lem_4 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {c : ℕ} {α : Type} (s : Finset α) (f : α → WittVector p S)
    (h : ∀ i ∈ s, CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x c (f i)) :
        CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x ((s.card * c : ℕ) : ℝ) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_eq_lem_242 hL (x := x) 0 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    refine witt_subspace_prop_of_witt_lem_20 hL (witt_subspace_prop_of_witt_lem_40 hL (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) (le_of_eq ?_)
    rw [Finset.card_insert_of_notMem hi]
    ring

theorem witt_prop_of_mvpoly_lem_2 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {α : Type} (v : α → WittVector p S) {T g : ℕ}
    (core_arithmetic_eq_lem_15176 : ∀ i, CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x T (v i)) (f : MvPolynomial α ℤ) (hf : f.totalDegree ≤ g) :
    CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x ((g * T : ℕ) : ℝ) (eval₂Hom (Int.castRingHom (WittVector p S)) v f) := by
  classical
  rw [coe_eval₂Hom, eval₂_eq]
  refine sum_mem_of_witt_lem_4 hL _ _ fun d hd => ?_
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ s : Finset α,
      CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x (((∑ i ∈ s, d i) * T : ℕ) : ℝ) (∏ i ∈ s, v i ^ d i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using witt_eq_lem_242 hL (x := x) 0 1
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact witt_subspace_prop_of_witt_lem_20 hL (witt_subspace_prop_of_witt_lem_40 hL (witt_subspace_prop_of_witt_lem_78 hL (core_arithmetic_eq_lem_15176 i) (d i)) ih) (le_of_eq (by ring))
  have IsPolyCoeffNatDegLePred6 : (∑ i ∈ d.support, d i) ≤ g := (le_totalDegree hd).trans hf
  refine witt_subspace_prop_of_witt_lem_20 hL (witt_subspace_prop_of_witt_lem_40 hL (witt_eq_lem_242 hL 0 (f.coeff d)) (mvpoly_poly_tot_deg_le_lem_206 d.support)) ?_
  rw [zero_add]
  exact Nat.mul_le_mul_right T IsPolyCoeffNatDegLePred6

theorem witt_tot_deg_eq_of_mvpoly_lem (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {α β : Type} (c : α → WittVector p S)
    (z : β → WittVector p S) {T g : ℕ}
    (hc : ∀ i, CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x T (c i)) (hz : ∀ i, CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x T (z i))
    (f : MvPolynomial (α ⊕ β) ℤ) (hf : f.totalDegree ≤ g) :
        CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x ((g * T : ℕ) : ℝ) (abelianHeightsDef_36 c z f) :=
  witt_prop_of_mvpoly_lem_2 hL (Sum.elim c z) (fun i => by
      cases i with | inl i => exact hc i | inr i => exact hz i) f hf

omit [Fact p.Prime] [CharP K p] in
theorem coeff_mem_of_witt_prime_lem_2 (hn : 0 < n) {c : ℕ} {a : WittVector p S} (h : CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x c a) :
    a.coeff 0 ∈ CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n x ((c : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  have h0 := h 0 hn
  rwa [zero_add, pow_one, mul_div_assoc] at h0

omit [CharP K p] in
theorem artin_galois_mem_of_mvpoly_poly_lem_90 {σ : Type} (f : σ → S) {q : ℝ} (hq : 0 ≤ q)
    (hf : ∀ v, f v ∈ CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n x q)
    (P : MvPolynomial σ K) {D : ℕ} (hP : P.totalDegree ≤ D) :
        aeval f P ∈ CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n x (D * q) := by
  refine CombinatoricsGraphNs30.witt_subspace_mem_of_mvpoly_poly_lem_66 p K n x f (fun _ => q) hf P fun d hd => ?_
  have h1 : ((d.sum fun _ e => e : ℕ) : ℝ) ≤ D := by exact_mod_cast (le_totalDegree hd).trans hP
  rw [Finsupp.weight_apply]
  calc (d.sum fun _ e => e • q) = ((d.sum fun _ e => e : ℕ) : ℝ) * q := by
        simp [Finsupp.sum, nsmul_eq_mul, Finset.sum_mul]
    _ ≤ D * q := by gcongr

end Laws

theorem coeff_eq_of_witt_mvpoly_lem_2 {p : ℕ} [Fact p.Prime] {α β R : Type} [CommRing R]
    (c : α → WittVector p R)
    (z : β → WittVector p R) (f : MvPolynomial (α ⊕ β) ℤ) :
    (abelianHeightsDef_36 c z f).coeff 0 = abelianHeightsDef_36 (fun i => (c i).coeff 0) (fun i => (z i).coeff 0) f := by
  have h : (WittVector.constantCoeff (p := p) (R := R)).comp (abelianHeightsDef_36 c z) =
      abelianHeightsDef_36 (fun i => (c i).coeff 0) (fun i => (z i).coeff 0) :=
    ringHom_ext (fun r => by simp [abelianHeightsDef_36]) fun i => by cases i <;> simp [abelianHeightsDef_36]
  exact DFunLike.congr_fun h f

theorem polynomial_rings_le_lem_1022 {g n : ℕ} (hn : n ≤ g) :
    1 + n * (1 + (g + (1 + g * g))) ≤ (g + 2) ^ 8 ∧ g * (1 + n * (1 + (g + (1 + g * g)))) ≤
        (g + 2) ^ 8 ∧
      n * (g * (1 + n * (1 + (g + (1 + g * g)))) + (g + 2) ^ 3 * (1 + (1 + g * g))) ≤ (g + 2) ^ 8 ∧
      (g + 2) ^ 3 * (1 + (1 + g * g)) ≤ (g + 2) ^ 8 := by
  set M := g + 2 with hM
  have hM2 : 2 ≤ M := by omega
  have hT : 1 + n * (1 + (g + (1 + g * g))) ≤ M ^ 3 := by
    have h1 : n * (1 + (g + (1 + g * g))) ≤ g * (1 + (g + (1 + g * g))) := Nat.mul_le_mul_right _ hn
    have h2 : M ^ 3 = g * (1 + (g + (1 + g * g))) + 1 + (5 * g * g + 10 * g + 7) := by rw [hM]; ring
    omega
  have hB : 1 + (1 + g * g) ≤ M ^ 2 := by
    have h2 : M ^ 2 = 1 + (1 + g * g) + (4 * g + 2) := by rw [hM]; ring
    omega
  have h_eq_hyp_538 : g * (1 + n * (1 + (g + (1 + g * g)))) ≤ M ^ 4 := by
    calc _ ≤ M * M ^ 3 := Nat.mul_le_mul (by omega) hT
      _ = M ^ 4 := by ring
  have hmono : ∀ a b, a ≤ b → M ^ a ≤ M ^ b := fun a b h => Nat.pow_le_pow_right (by omega) h
  have h5 : M ^ 3 * (1 + (1 + g * g)) ≤ M ^ 5 := by
    calc _ ≤ M ^ 3 * M ^ 2 := Nat.mul_le_mul_left _ hB
      _ = M ^ 5 := by ring
  refine ⟨hT.trans (hmono 3 8 (by norm_num)), h_eq_hyp_538.trans (hmono 4 8 (by norm_num)), ?_,
    h5.trans (hmono 5 8 (by norm_num))⟩
  calc _ ≤ M * (M ^ 5 + M ^ 5) := Nat.mul_le_mul (by omega)
        (Nat.add_le_add (h_eq_hyp_538.trans (hmono 4 5 (by norm_num))) h5)
    _ ≤ M * (M * M ^ 5) := Nat.mul_le_mul_left _
        (by rw [← two_mul]; exact Nat.mul_le_mul_right _ hM2)
    _ ≤ M ^ 8 := by rw [← mul_assoc, ← pow_two, ← pow_add]; exact hmono _ _ (by norm_num)

end WittSubspaceLawsNs4

variable {γ ι ζ φ μ κ : Type} [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]
  [Nonempty μ]

open WittSubspaceLawsNs4 in
theorem witt_subspace_prop_of_prime_lem_20 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (𝒜 : WittSubspaceSystemNs γ ι ζ φ μ κ) (n k g : ℕ) (den cof : μ → _)
    (num : μ → _) (hn : 0 < n) (hP : ∀ j, CoreArithmeticNs3336 (𝒜.SchemesCurvesNs32 j) (n * k) 0 (den j) (cof j) (num j))
    (hg : n + k + card φ + card μ ≤ g) (hsize : 𝒜.PolynomialRingsNs10 g)
    (hb : ∀ j, Bounded2 g (den j) ∧ Bounded2 g (cof j) ∧ ∀ l, Bounded2 g (num j l))
    (p : ℕ) [Fact p.Prime] (c' : Option γ → WittSubspaceNs46 p) (c : γ → WittSubspaceNs46 p)
    (hc : ∀ a, c' (some a) = c' none * c a)
    (S : Type) [Field S] [Algebra (AlgClosureLoc6 p) S] [CharP S p]
    (X : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) → WittVector p S)
    (E : WittVector p S) (hE : wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) X
        (specialize c' (∏ j, rename (mvpolyPolyDerivDef_2 j) (den j))) * E = 1) :
    let cS : γ → WittVector p S := fun a => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c a)
    let y : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) → WittVector p S := fun o => o.elim E X
    ∃ (t : ι → WittVector p S) (CombinatoricsGraphNs948 u : WittVector p S),
      (∀ l, X (.inl (some l)) = X (.inl none) * t l) ∧ abelianHeightsDef_36 cS t 𝒜.D * CombinatoricsGraphNs948 = 1 ∧
      u * (WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c' none) * X (.inl none)) ^ g = 1 ∧
      (∀ l, CombinatoricsGraphNs30.ArtinGaloisNs544 p (AlgClosureLoc6 p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (t l)) ∧
      CombinatoricsGraphNs30.ArtinGaloisNs544 p (AlgClosureLoc6 p) n y (((g + 2) ^ 8 : ℕ) : ℝ) CombinatoricsGraphNs948 ∧
          CombinatoricsGraphNs30.ArtinGaloisNs544 p (AlgClosureLoc6 p) n y (((g + 2) ^ 8 : ℕ) : ℝ) u ∧
      CombinatoricsGraphNs30.ArtinGaloisNs544 p (AlgClosureLoc6 p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (abelianHeightsDef_36 cS t 𝒜.D) ∧
      (∀ j f, CombinatoricsGraphNs30.ArtinGaloisNs544 p (AlgClosureLoc6 p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (abelianHeightsDef_36 cS t (𝒜.β j f))) ∧
      (∀ j f i, CombinatoricsGraphNs30.ArtinGaloisNs544 p (AlgClosureLoc6 p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (abelianHeightsDef_36 cS t (𝒜.z j f i))) ∧
      ∀ j f, ∃ v ∈ CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n y (((g + 2) ^ 8 : ℕ) : ℝ),
        v * (abelianHeightsDef_36 cS t (𝒜.β j f)).coeff 0 ^ p ^ (n - 1) = 1 := by
  intro cS y
  classical
  have hnle : n ≤ g := by omega
  have hμ : card μ ≤ g := by omega
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with h_step_hyp_38540
  have hq : 0 ≤ q := by positivity
  set B : ℕ := 1 + g * g with h_step_hyp_36818
  obtain ⟨h_step_hyp_9898, h_mem_hyp_3140⟩ : ∃ f : Option γ → WittVector p S, ∀ o, f o =
      WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c' o) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨h_witt_hyp, h_step_hyp_25760⟩ : ∃ f : μ → WittSubspaceNs64 ι φ → WittVector p S, ∀ j w, f j w =
      X (Sum.map id (fun w => (j, w)) w) :=
    ⟨_, fun _ _ => rfl⟩
  have hx0 : ∀ j, h_witt_hyp j (.inl none) = X (.inl none) := fun j => by rw [h_step_hyp_25760]; rfl
  have hxs : ∀ j l, h_witt_hyp j (.inl (some l)) = X (.inl (some l)) := fun j l => by rw [h_step_hyp_25760]; rfl
  have h_mem_hyp_1054 : ∀ a, h_step_hyp_9898 (some a) = h_step_hyp_9898 none * cS a := fun a => by rw [h_mem_hyp_3140, h_mem_hyp_3140, hc a, map_mul]
  have mvpoly_poly_tot_deg_le_lem_206 : (∏ j, abelianHeightsDef_36 h_step_hyp_9898 (h_witt_hyp j) (den j)) * E = 1 := by
    refine Eq.trans ?_ hE
    rw [Arithmetic2.V.WittSubspaceNs60.ArtinGaloisHomogenizeNs.witt_eq_of_mvpoly_lem_66, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [abelianHeightsDef_36, coe_eval₂Hom, eval₂_rename]
    congr 1
    funext a
    rcases a with a | a | a <;> simp [h_mem_hyp_3140, h_step_hyp_25760, mvpolyPolyDerivDef_2]
  obtain ⟨h_step_hyp_24916, h_step_hyp_17784⟩ : ∃ f : μ → WittVector p S,
      ∀ j, f j = E * ∏ j' ∈ Finset.univ.erase j, abelianHeightsDef_36 h_step_hyp_9898 (h_witt_hyp j') (den j') := ⟨_, fun _ => rfl⟩
  have h_coeff_hyp_8 : ∀ j, abelianHeightsDef_36 h_step_hyp_9898 (h_witt_hyp j) (den j) * h_step_hyp_24916 j = 1 := fun j => by
    rw [h_step_hyp_17784]
    refine Eq.trans ?_ mvpoly_poly_tot_deg_le_lem_206
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    ring
  have hdu : ∀ j, IsUnit (abelianHeightsDef_36 h_step_hyp_9898 (h_witt_hyp j) (den j)) := fun j => isUnit_of_dvd_one ⟨_, (h_coeff_hyp_8 j).symm⟩
  obtain ⟨ideal_zmod_eventually_lem⟩ := ‹Nonempty μ›
  obtain ⟨hcu, hxu⟩ := ((hP ideal_zmod_eventually_lem) (WittVector p S) h_step_hyp_9898 (h_witt_hyp ideal_zmod_eventually_lem)).1 (hdu ideal_zmod_eventually_lem)
  rw [hx0] at hxu
  obtain ⟨primeDef_258, hix⟩ := hxu.exists_right_inv
  obtain ⟨t, h_step_hyp_29808⟩ : ∃ f : ι → WittVector p S, ∀ l, f l = X (.inl (some l)) * primeDef_258 :=
      ⟨_, fun _ => rfl⟩
  have ht : ∀ l, X (.inl (some l)) = X (.inl none) * t l := fun l => by
    rw [h_step_hyp_29808, mul_left_comm, hix, mul_one]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ (R : Type) [CommRing R] (c : γ → R) (t : ι → R) j,
      mvpolyPolyDef_1352 c t 0 (𝒜.SchemesCurvesNs32 j).W = 0 := by
    intros; simp [WittSubspaceSystemNs.SchemesCurvesNs32, mvpolyPolyDef_1352]
  have h_step_hyp_55808 : ∀ j (R : Type) [CommRing R] (c' : Option γ → R) (c : γ → R) (x : WittSubspaceNs64 ι φ → R)
      (t : ι → R),
      (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
      IsUnit (abelianHeightsDef_36 c' x (den j)) → IsUnit (abelianHeightsDef_36 c t 𝒜.D) ∧ ∀ f,
          IsUnit (abelianHeightsDef_36 c t (𝒜.β j f)) := by
    intro j R _ c' c x t hc hx h
    have h1 := (((hP j) R c' x).2 c t 0 hc hx (witt_subspace_prop_of_mvpoly_poly_lem_138 R c t j)).1.1 h
    refine ⟨h1.2.2.1, fun f => ?_⟩
    simpa [WittSubspaceSystemNs.SchemesCurvesNs32, mvpolyPolyDef_1352] using h1.2.2.2.1 f
  have hxj : ∀ j l, h_witt_hyp j (.inl (some l)) = h_witt_hyp j (.inl none) * t l := fun j l => by
    rw [hxs, hx0]; exact ht l
  have h_step_hyp_36800 : IsUnit (abelianHeightsDef_36 cS t 𝒜.D) := (h_step_hyp_55808 ideal_zmod_eventually_lem _ h_step_hyp_9898 cS (h_witt_hyp ideal_zmod_eventually_lem) t h_mem_hyp_1054 (hxj ideal_zmod_eventually_lem) (hdu ideal_zmod_eventually_lem)).1
  obtain ⟨CombinatoricsGraphNs948, h_le_hyp_2940⟩ := h_step_hyp_36800.exists_right_inv
  have hc0 : (c' none).coeff 0 ≠ 0 := by
    intro h0
    apply (hcu.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero
    change (h_step_hyp_9898 none).coeff 0 = 0
    rw [h_mem_hyp_3140, WittVector.map_coeff, h0, map_zero]
  obtain ⟨matrix_linear_eq_of_matrix_lem_1332, hic⟩ := (WittVector.isUnit_of_coeff_zero_ne_zero _ hc0).exists_right_inv
  have h_witt_hyp_10 : h_step_hyp_9898 none * WittVector.map (algebraMap (AlgClosureLoc6 p) S) matrix_linear_eq_of_matrix_lem_1332 = 1 := by
    rw [h_mem_hyp_3140, ← map_mul, hic, map_one]
  have h_mem_hyp_1612 : ∀ v, CombinatoricsGraphNs30.ArtinGaloisNs544 p (AlgClosureLoc6 p) n y ((1 : ℕ) : ℝ) (X v) := fun v => witt_eq_lem_102 hL (some v)
  have h_log_sum_mem_hyp_16 : CombinatoricsGraphNs30.ArtinGaloisNs544 p (AlgClosureLoc6 p) n y ((1 : ℕ) : ℝ) E := witt_eq_lem_102 hL none
  have h_step_hyp_1158 : ∀ j, CombinatoricsGraphNs30.ArtinGaloisNs544 p (AlgClosureLoc6 p) n y (B : ℝ) (h_step_hyp_24916 j) := fun j => by
    rw [h_step_hyp_17784]
    have hf : ∀ j' ∈ Finset.univ.erase j,
        CombinatoricsGraphNs30.ArtinGaloisNs544 p (AlgClosureLoc6 p) n y ((g * 1 : ℕ) : ℝ) (abelianHeightsDef_36 h_step_hyp_9898 (h_witt_hyp j') (den j')) :=
      fun j' _ => witt_tot_deg_eq_of_mvpoly_lem hL h_step_hyp_9898 (h_witt_hyp j') (fun o => by rw [h_mem_hyp_3140]; exact witt_prop_lem_16 _ 1)
        (fun w => by rw [h_step_hyp_25760]; exact h_mem_hyp_1612 _) (den j') (hb j').1.1
    refine witt_subspace_prop_of_witt_lem_20 hL (witt_subspace_prop_of_witt_lem_40 hL h_log_sum_mem_hyp_16 (sum_prod_mem_of_witt_lem_4 hL _ _ hf)) ?_
    have hcard : (Finset.univ.erase j).card ≤ g :=
      Finset.card_erase_le.trans (by rw [Finset.card_univ]; exact hμ)
    rw [mul_one]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right g hcard) 1
  have key : ∀ j (P : MvPolynomial (γ ⊕ ι) ℤ), Bounded2 g P →
      (∀ (R : Type) [CommRing R] (c' : Option γ → R) (c : γ → R) (x : WittSubspaceNs64 ι φ → R) (t : ι → R),
        (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        IsUnit (abelianHeightsDef_36 c' x (den j)) → IsUnit (abelianHeightsDef_36 c t P)) →
      primeDef_258.coeff 0 ∈ CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n y (((g + B : ℕ) : ℝ) * q) ∧
      ∃ b ∈ CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n y ((((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) * q),
        (abelianHeightsDef_36 cS t P).coeff 0 * b = 1 := by
    intro j P hPb h_val_hyp_196
    obtain ⟨v, w, m, core_arithmetic_eq_lem_15176, hw, hm, hS⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_1016 (den j) P (hb j).1 hPb
      (fun R _ c' x h => (((hP j) R c' x).1 h).2) h_val_hyp_196 (fun o => (c' o).coeff 0)
          (fun a => (c a).coeff 0)
      (fun a => by rw [hc a]; exact WittVector.mul_coeff_zero _ _)
    obtain ⟨coreArithmeticDef_2134, hxb⟩ : ∃ f : WittSubspaceNs64 ι φ → S, ∀ w, f w = (h_witt_hyp j w).coeff 0 := ⟨_, fun _ => rfl⟩
    have hden : abelianHeightsDef_36 (fun o => algebraMap (AlgClosureLoc6 p) S ((c' o).coeff 0)) coreArithmeticDef_2134 (den j) *
        (h_step_hyp_24916 j).coeff 0 = 1 := by
      have h1 := congrArg (fun a : WittVector p S => a.coeff 0) (h_coeff_hyp_8 j)
      simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero, coeff_eq_of_witt_mvpoly_lem_2] at h1
      have h_le_hyp_10988 : (fun i => (h_step_hyp_9898 i).coeff 0) = fun o => algebraMap (AlgClosureLoc6 p) S ((c' o).coeff 0) :=
        funext fun o => by rw [h_mem_hyp_3140, WittVector.map_coeff]
      have h_step_hyp_18494 : (fun i => (h_witt_hyp j i).coeff 0) = coreArithmeticDef_2134 := funext fun w => (hxb w).symm
      rw [h_le_hyp_10988, h_step_hyp_18494] at h1
      exact h1
    obtain ⟨h0, h1⟩ := hS S coreArithmeticDef_2134 ((h_step_hyp_24916 j).coeff 0) hden
    have h_step_hyp_29684 : coreArithmeticDef_2134 (.inl none) * primeDef_258.coeff 0 = 1 := by
      have h2 := congrArg (fun a : WittVector p S => a.coeff 0) hix
      simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h2
      rw [hxb, hx0]
      exact h2
    have heq : primeDef_258.coeff 0 = aeval coreArithmeticDef_2134 v * (h_step_hyp_24916 j).coeff 0 :=
      mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h0) (h_step_hyp_29684.trans h0.symm)
    have h_mem_hyp_3362 : ∀ w, coreArithmeticDef_2134 w ∈ CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n y (((1 : ℕ) : ℝ) * q) := fun w => by
      rw [hxb, h_step_hyp_25760]; exact coeff_mem_of_witt_prime_lem_2 hn (h_mem_hyp_1612 _)
    have polynomial_rings_eq_lem_774 : 0 ≤ ((1 : ℕ) : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq
    have artin_galois_eq_lem_10008 : (h_step_hyp_24916 j).coeff 0 ∈ CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n y ((B : ℝ) * q) :=
        coeff_mem_of_witt_prime_lem_2 hn (h_step_hyp_1158 j)
    have h_mem_hyp_2832 := artin_galois_mem_of_mvpoly_poly_lem_90 coreArithmeticDef_2134 polynomial_rings_eq_lem_774 h_mem_hyp_3362 v core_arithmetic_eq_lem_15176
    constructor
    · rw [heq]
      refine CombinatoricsGraphNs30.submodule_le_lem_70 p (AlgClosureLoc6 p) n y (le_of_eq ?_)
          (CombinatoricsGraphNs30.witt_subspace_mem_lem_228 p (AlgClosureLoc6 p) n y h_mem_hyp_2832 artin_galois_eq_lem_10008)
      push_cast; ring
    · refine ⟨aeval coreArithmeticDef_2134 w * (h_step_hyp_24916 j).coeff 0 ^ m, ?_, ?_⟩
      · have h_step_hyp_60128 := artin_galois_mem_of_mvpoly_poly_lem_90 coreArithmeticDef_2134 polynomial_rings_eq_lem_774 h_mem_hyp_3362 w hw
        have hem := CombinatoricsGraphNs30.witt_subspace_eq_of_witt_abs_lem p (AlgClosureLoc6 p) n y artin_galois_eq_lem_10008 m
        refine CombinatoricsGraphNs30.submodule_le_lem_70 p (AlgClosureLoc6 p) n y ?_ (CombinatoricsGraphNs30.witt_subspace_mem_lem_228 p (AlgClosureLoc6 p) n y h_step_hyp_60128 hem)
        have hm' : (m : ℝ) ≤ ((g + 2 : ℕ) : ℝ) ^ 3 := by exact_mod_cast hm
        have h_step_hyp_25968 : 0 ≤ (B : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq
        have := mul_le_mul_of_nonneg_right hm' h_step_hyp_25968
        push_cast at this ⊢
        nlinarith
      · have matrix_linear_exists_lem_1318 : (fun l => (t l).coeff 0) = fun l =>
            coreArithmeticDef_2134 (.inl (some l)) * (aeval coreArithmeticDef_2134 v * (h_step_hyp_24916 j).coeff 0) := by
          funext l
          rw [h_step_hyp_29808, WittVector.mul_coeff_zero, heq, hxb, hxs]
        have h_step_hyp_44846 : (fun i => (cS i).coeff 0) = fun a => algebraMap (AlgClosureLoc6 p) S ((c a).coeff 0) :=
          funext fun a => WittVector.map_coeff _ _ _
        rw [coeff_eq_of_witt_mvpoly_lem_2, matrix_linear_exists_lem_1318, h_step_hyp_44846]
        exact h1
  obtain ⟨h_step_hyp_59312, -⟩ := key ideal_zmod_eventually_lem 𝒜.D hsize.1 fun R _ c' c x t hc hx h => (h_step_hyp_55808 ideal_zmod_eventually_lem R c' c x t hc hx h).1
  have h_step_hyp_11140 : CombinatoricsGraphNs30.ArtinGaloisNs544 p (AlgClosureLoc6 p) n y ((n * (1 + (g + B)) : ℕ) : ℝ) primeDef_258 :=
    witt_subspace_prop_of_witt_prime_lem_4 hL y (c := 1) (c₀ := g + B) (h_mem_hyp_1612 (.inl none))
        (by rw [mul_div_assoc]; exact h_step_hyp_59312) hix
  have htS : ∀ l, CombinatoricsGraphNs30.ArtinGaloisNs544 p (AlgClosureLoc6 p) n y ((1 + n * (1 + (g + B)) : ℕ) : ℝ) (t l) := fun l => by
    rw [h_step_hyp_29808]; exact witt_subspace_prop_of_witt_lem_40 hL (h_mem_hyp_1612 _) h_step_hyp_11140
  have h_step_hyp_30842 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, P.totalDegree ≤ g →
      CombinatoricsGraphNs30.ArtinGaloisNs544 p (AlgClosureLoc6 p) n y ((g * (1 + n * (1 + (g + B))) : ℕ) : ℝ) (abelianHeightsDef_36 cS t P) :=
          fun P hP =>
    witt_tot_deg_eq_of_mvpoly_lem hL cS t (fun a => witt_prop_lem_16 (c a) _) htS P hP
  obtain ⟨-, derivDef_20, h_step_hyp_39484, h_step_hyp_13812⟩ := key ideal_zmod_eventually_lem 𝒜.D hsize.1 fun R _ c' c x t hc hx h =>
      (h_step_hyp_55808 ideal_zmod_eventually_lem R c' c x t hc hx h).1
  have h_coeff_hyp_54 : CombinatoricsGraphNs948.coeff 0 = derivDef_20 := by
    have h2 := congrArg (fun a : WittVector p S => a.coeff 0) h_le_hyp_2940
    simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h2
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h_step_hyp_13812) (h2.trans h_step_hyp_13812.symm)
  have h_eq_hyp_5150 := witt_subspace_prop_of_witt_prime_lem_4 hL y (c := g * (1 + n * (1 + (g + B))))
      (c₀ := (g + 2) ^ 3 * (1 + B))
    (h_step_hyp_30842 𝒜.D hsize.1.1) (by rw [mul_div_assoc, h_coeff_hyp_54]; exact h_step_hyp_39484) h_le_hyp_2940
  have h_cont_hyp_52 := polynomial_rings_le_lem_1022 hnle
  have hpq : (p : ℝ) ^ (n - 1) * q = 1 := by
    rw [h_step_hyp_38540, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn,
      div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
  refine ⟨t, CombinatoricsGraphNs948, (WittVector.map (algebraMap (AlgClosureLoc6 p) S) matrix_linear_eq_of_matrix_lem_1332 * primeDef_258) ^ g, ht, h_le_hyp_2940, ?_, fun l => ?_,
      ?_, ?_, ?_,
    fun j f => ?_, fun j f i => ?_, fun j f => ?_⟩
  · have h3 : WittVector.map (algebraMap (AlgClosureLoc6 p) S) matrix_linear_eq_of_matrix_lem_1332 * primeDef_258 * (h_step_hyp_9898 none * X (.inl none)) = 1 := by
      rw [show WittVector.map (algebraMap (AlgClosureLoc6 p) S) matrix_linear_eq_of_matrix_lem_1332 * primeDef_258 * (h_step_hyp_9898 none * X (.inl none)) =
        (h_step_hyp_9898 none * WittVector.map (algebraMap (AlgClosureLoc6 p) S) matrix_linear_eq_of_matrix_lem_1332) * (X (.inl none) * primeDef_258) by
          ring, h_witt_hyp_10, hix, one_mul]
    rw [← mul_pow, ← h_mem_hyp_3140, h3, one_pow]
  · exact witt_subspace_prop_of_witt_lem_20 hL (htS l) h_cont_hyp_52.1
  · exact witt_subspace_prop_of_witt_lem_20 hL h_eq_hyp_5150 h_cont_hyp_52.2.2.1
  · refine witt_subspace_prop_of_witt_lem_20 hL (witt_subspace_prop_of_witt_lem_78 hL (witt_subspace_prop_of_witt_lem_40 hL (witt_prop_lem_16 matrix_linear_eq_of_matrix_lem_1332 0) h_step_hyp_11140) g) ?_
    rw [zero_add]
    exact (Nat.mul_le_mul_left g (Nat.le_add_left _ 1)).trans h_cont_hyp_52.2.1
  · exact witt_subspace_prop_of_witt_lem_20 hL (h_step_hyp_30842 𝒜.D hsize.1.1) h_cont_hyp_52.2.1
  · exact witt_subspace_prop_of_witt_lem_20 hL (h_step_hyp_30842 _ (hsize.2.2.1 j f).1) h_cont_hyp_52.2.1
  · exact witt_subspace_prop_of_witt_lem_20 hL (h_step_hyp_30842 _ (hsize.2.1 j f i).1) h_cont_hyp_52.2.1
  · obtain ⟨-, b, h_le_hyp_6578, hb1⟩ := key j (𝒜.β j f) (hsize.2.2.1 j f)
      fun R _ c' c x t hc hx h => (h_step_hyp_55808 j R c' c x t hc hx h).2 f
    refine ⟨b ^ p ^ (n - 1), ?_, by rw [← mul_pow, mul_comm, hb1, one_pow]⟩
    refine CombinatoricsGraphNs30.submodule_le_lem_70 p (AlgClosureLoc6 p) n y ?_ (CombinatoricsGraphNs30.witt_subspace_eq_of_witt_abs_lem p (AlgClosureLoc6 p) n y h_le_hyp_6578 (p ^ (n - 1)))
    calc (((p ^ (n - 1) : ℕ) : ℝ) * ((((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) * q))
        = (((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) * ((p : ℝ) ^ (n - 1) * q) := by push_cast; ring
      _ = (((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) := by rw [hpq, mul_one]
      _ ≤ (((g + 2) ^ 8 : ℕ) : ℝ) := Nat.cast_le.2 h_cont_hyp_52.2.2.2

end Arithmetic2.FixedDegree
