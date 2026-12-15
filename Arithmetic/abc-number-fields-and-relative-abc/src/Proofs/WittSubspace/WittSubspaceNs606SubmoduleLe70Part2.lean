import Proofs.WittSubspace.FixedDegreeDefsIndexPart2
import Proofs.WittSubspace.FixedDegreeDefsWittMvpoly2Part2

noncomputable section
namespace Arithmetic2.FixedDegree.WittSubspaceNs606
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544 IsWittPrimeMonoMemPred)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

theorem submodule_le_lem_70 (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) {k k' : ℝ} (h : k ≤ k') :
    wittSubmoduleWittDef_2 p K n w k ≤ wittSubmoduleWittDef_2 p K n w k' :=
  (hL p K n η S w).1 h

theorem witt_subspace_mem_lem_228 (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) {a b : ℝ} {y z : S}
    (hy : y ∈ wittSubmoduleWittDef_2 p K n w a) (hz : z ∈ wittSubmoduleWittDef_2 p K n w b) : y * z ∈ wittSubmoduleWittDef_2 p K n w (a + b) :=
  (hL p K n η S w).2.2.1 a b y z hy hz

theorem witt_subspace_eq_of_witt_abs_lem (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) {a : ℝ} {y : S}
    (hy : y ∈ wittSubmoduleWittDef_2 p K n w a) : ∀ k : ℕ, y ^ k ∈ wittSubmoduleWittDef_2 p K n w (k * a)
  | 0 => by simpa using (hL p K n η S w).2.1
  | k + 1 => by
    have e : ((k + 1 : ℕ) : ℝ) * a = k * a + a := by push_cast; ring
    rw [pow_succ, e]
    exact witt_subspace_mem_lem_228 hL w (witt_subspace_eq_of_witt_abs_lem hL w hy k) hy

theorem witt_subspace_le_of_witt_lem (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) {η' : Type}
    (y : η' → WittVector p S)
    {c : ℕ} (h : ∀ l, ArtinGaloisNs544 p K n w c (y l)) (k : ℝ) : wittSubmoduleWittDef_2 p K n y k ≤
        wittSubmoduleWittDef_2 p K n w (c * k) :=
  (hL p K n η S w).2.2.2.2.2.2.2 η' y c k h

theorem witt_subspace_prop_of_witt_lem_82 (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) {c c' : ℝ} (h : c ≤ c')
    {a : WittVector p S}
    (ha : ArtinGaloisNs544 p K n w c a) : ArtinGaloisNs544 p K n w c' a := fun j hj =>
  submodule_le_lem_70 hL w (by gcongr) (ha j hj)

theorem witt_prop_lem_40 (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) (c : ℕ) (z : ℤ) :
    ArtinGaloisNs544 p K n w c (z : WittVector p S) :=
  witt_subspace_prop_of_witt_lem_82 hL w (Nat.cast_nonneg c) ((hL p K n η S w).2.2.2.2.1 z)

theorem witt_sum_mem_lem (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) (c : ℕ) :
    ArtinGaloisNs544 p K n w c (0 : WittVector p S) := by
  simpa using witt_prop_lem_40 (K := K) hL w c 0

theorem witt_eq_lem_146 (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) (c : ℕ) :
    ArtinGaloisNs544 p K n w c (1 : WittVector p S) := by
  simpa using witt_prop_lem_40 (K := K) hL w c 1

theorem witt_eq_lem_244 (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) (l : η) : ArtinGaloisNs544 p K n w 1 (w l) :=
  (hL p K n η S w).2.2.2.1 l

theorem witt_subspace_prop_of_witt_lem_24 (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) {c : ℕ} {a b : WittVector p S}
    (ha : ArtinGaloisNs544 p K n w c a) (hb : ArtinGaloisNs544 p K n w c b) : ArtinGaloisNs544 p K n w c (a + b) :=
  ((hL p K n η S w).2.2.2.2.2.1 c a b ha hb).1

theorem witt_subspace_prop_of_witt_lem_18 (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : ArtinGaloisNs544 p K n w c a) : ArtinGaloisNs544 p K n w c (-a) :=
  ((hL p K n η S w).2.2.2.2.2.1 c a a ha ha).2

theorem witt_subspace_prop_of_witt_lem_94 (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) {c : ℕ} {a b : WittVector p S}
    (ha : ArtinGaloisNs544 p K n w c a) (hb : ArtinGaloisNs544 p K n w c b) : ArtinGaloisNs544 p K n w c (a - b) := by
  rw [sub_eq_add_neg]
  exact witt_subspace_prop_of_witt_lem_24 hL w ha (witt_subspace_prop_of_witt_lem_18 hL w hb)

theorem witt_subspace_prop_of_witt_lem_40 (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) {c c' : ℕ} {a b : WittVector p S}
    (ha : ArtinGaloisNs544 p K n w c a) (hb : ArtinGaloisNs544 p K n w c' b) : ArtinGaloisNs544 p K n w (c + c' : ℕ) (a * b) :=
  (hL p K n η S w).2.2.2.2.2.2.1 c c' a b ha hb

theorem sum_mem_of_witt_lem_4 (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, ArtinGaloisNs544 p K n w c (f i)) :
        ArtinGaloisNs544 p K n w c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_sum_mem_lem hL w c
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact witt_subspace_prop_of_witt_lem_24 hL w (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem sum_prod_mem_of_witt_lem_4 (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ι → ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, ArtinGaloisNs544 p K n w (c i) (f i)) :
    ArtinGaloisNs544 p K n w (∑ i ∈ s, c i : ℕ) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_eq_lem_146 hL w 0
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact witt_subspace_prop_of_witt_lem_40 hL w (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem card_prod_mem_of_witt_lem (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, ArtinGaloisNs544 p K n w c (f i)) :
    ArtinGaloisNs544 p K n w (s.card * c : ℕ) (∏ i ∈ s, f i) := by
  have e : s.card * c = ∑ _i ∈ s, c := by rw [Finset.sum_const, smul_eq_mul]
  rw [e]
  exact sum_prod_mem_of_witt_lem_4 hL w s h

theorem witt_subspace_prop_of_witt_lem_78 (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : ArtinGaloisNs544 p K n w c a) : ∀ k : ℕ, ArtinGaloisNs544 p K n w (k * c : ℕ) (a ^ k)
  | 0 => by simpa using witt_eq_lem_146 hL w 0
  | k + 1 => by
    have e : (k + 1) * c = k * c + c := by ring
    rw [pow_succ, e]
    exact witt_subspace_prop_of_witt_lem_40 hL w (witt_subspace_prop_of_witt_lem_78 hL w ha k) ha

theorem det_card_prop_of_witt_matrix_lem_2 (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) {ι : Type} [Fintype ι]
    [DecidableEq ι] {c : ℕ}
    (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, ArtinGaloisNs544 p K n w c (M i j)) :
    ArtinGaloisNs544 p K n w (Fintype.card ι * c : ℕ) M.det := by
  rw [Matrix.det_apply]
  refine sum_mem_of_witt_lem_4 hL w _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have h1 := witt_subspace_prop_of_witt_lem_40 hL w (witt_prop_lem_40 (K := K) hL w 0 (Equiv.Perm.sign σ : ℤ))
    (card_prod_mem_of_witt_lem hL w Finset.univ fun i _ => h (σ i) i)
  simpa [Finset.card_univ] using h1

theorem card_prop_of_witt_matrix_lem (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) {ι : Type} [Fintype ι]
    [DecidableEq ι] {c : ℕ}
    (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, ArtinGaloisNs544 p K n w c (M i j)) (i j : ι) :
    ArtinGaloisNs544 p K n w (Fintype.card ι * c : ℕ) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine det_card_prop_of_witt_matrix_lem_2 hL w _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact witt_eq_lem_146 hL w c
    · exact witt_sum_mem_lem hL w c
  · exact h a b

omit [CharP K p] in
theorem witt_teichmuller_coeff_prop_lem_8 {w : η → WittVector p S} {c : ℝ} {a : WittVector p S}
    (ha : ArtinGaloisNs544 p K n w c a) : ArtinGaloisNs544 p K n w c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]
    exact ha 0 hj
  · rw [WittVector.teichmuller_coeff_pos p _ j hj0]
    exact Submodule.zero_mem _

theorem coeff_mem_of_witt_lem_50 (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) (hn : 0 < n) (l : η) :
    (w l).coeff 0 ∈ wittSubmoduleWittDef_2 p K n w 1 := by
  refine submodule_le_lem_70 hL w ?_ (witt_eq_lem_244 hL w l 0 hn)
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [one_mul, zero_add, pow_one, div_le_one (by positivity)]
  exact le_self_pow₀ hp (by omega)

theorem coeff_mem_of_witt_lem (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) (hn : 0 < n) (l : η)
    (k : ℕ) :
    (w l).coeff 0 ^ k ∈ wittSubmoduleWittDef_2 p K n w k := by
  simpa using witt_subspace_eq_of_witt_abs_lem hL w (coeff_mem_of_witt_lem_50 hL w hn l) k

theorem witt_coeff_eq_lem_66 {a a' : WittVector p S} (h : a * a' = 1) :
    a.coeff 0 * a'.coeff 0 = 1 := by
  rw [← WittVector.mul_coeff_zero, h, WittVector.one_coeff_zero]

theorem witt_subspace_prop_of_witt_lem_46 (hL : IsWittPrimeMonoMemPred) {m : ℕ} (w : η → WittVector p S) {c c' : ℕ}
    {a b : WittVector p S}
    (ha : IsWittExistsPred p m K w c a) (hb : IsWittExistsPred p m K w c' b) :
        IsWittExistsPred p m K w (c + c') (a * b) := by
  obtain ⟨ha, a', prop_fld_1970, ha'⟩ := ha
  obtain ⟨hb, b', h_ne_zero_hyp_1932, hb'⟩ := hb
  exact ⟨witt_subspace_prop_of_witt_lem_40 hL w ha hb, a' * b', by rw [mul_mul_mul_comm, prop_fld_1970, h_ne_zero_hyp_1932, one_mul],
      witt_subspace_prop_of_witt_lem_40 hL w ha' hb'⟩

theorem witt_subspace_prop_of_witt_lem_68 (hL : IsWittPrimeMonoMemPred) {m : ℕ} (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : IsWittExistsPred p m K w c a) (k : ℕ) : IsWittExistsPred p m K w (k * c) (a ^ k) := by
  obtain ⟨ha, a', prop_fld_1970, ha'⟩ := ha
  exact ⟨witt_subspace_prop_of_witt_lem_78 hL w ha k, a' ^ k, by rw [← mul_pow, prop_fld_1970, one_pow], witt_subspace_prop_of_witt_lem_78 hL w ha' k⟩

theorem witt_subspace_prop_of_witt_lem_12 (hL : IsWittPrimeMonoMemPred) {m : ℕ} (w : η → WittVector p S) {c c' : ℕ} (h : c ≤ c')
    {a : WittVector p S} (ha : IsWittExistsPred p m K w c a) : IsWittExistsPred p m K w c' a := by
  obtain ⟨ha, a', prop_fld_1970, ha'⟩ := ha
  exact ⟨witt_subspace_prop_of_witt_lem_82 hL w (by exact_mod_cast h) ha, a', prop_fld_1970,
      witt_subspace_prop_of_witt_lem_82 hL w (by exact_mod_cast h) ha'⟩

omit [CharP K p] in
theorem coeff_prop_of_witt_lem_2 {m : ℕ} {w : η → WittVector p S} {c : ℕ}
    {a : WittVector p S}
    (ha : IsWittExistsPred p m K w c a) : IsUnit (a.coeff 0) := by
  obtain ⟨-, a', prop_fld_1970, -⟩ := ha
  have h := witt_coeff_eq_lem_66 prop_fld_1970
  exact ⟨⟨_, _, h, by rw [mul_comm]; exact h⟩, rfl⟩

theorem witt_subspace_prop_of_witt_matrix_lem_2 (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) {ι κ μ : Type} [Fintype κ]
    {c c' : ℕ}
    (A : Matrix ι κ (WittVector p S)) (B : Matrix κ μ (WittVector p S))
    (hA : ∀ i k, ArtinGaloisNs544 p K n w c (A i k))
    (hB : ∀ k j, ArtinGaloisNs544 p K n w c' (B k j)) (i : ι) (j : μ) :
        ArtinGaloisNs544 p K n w (c + c' : ℕ) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  exact sum_mem_of_witt_lem_4 hL w _ fun k _ => witt_subspace_prop_of_witt_lem_40 hL w (hA i k) (hB k j)

theorem witt_matrix_card_eq_lem (hL : IsWittPrimeMonoMemPred) {m : ℕ} (w : η → WittVector p S) {ι : Type}
    [Fintype ι]
    [DecidableEq ι] {c c₀ : ℕ} (M : Matrix ι ι (WittVector p S))
    (h : ∀ i j, ArtinGaloisNs544 p K (m + 1) w c (M i j))
    (hd : IsWittExistsPred p m K w c₀ M.det) : ∃ N : Matrix ι ι (WittVector p S), M * N = 1 ∧ N * M = 1 ∧
      ∀ i j, ArtinGaloisNs544 p K (m + 1) w (c₀ + Fintype.card ι * c : ℕ) (N i j) := by
  obtain ⟨-, d', h_diff_on_diff_hyp_6, hd'⟩ := hd
  refine ⟨d' • M.adjugate, ?_, ?_, fun i j => ?_⟩
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm, h_diff_on_diff_hyp_6, one_smul]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm, h_diff_on_diff_hyp_6, one_smul]
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact witt_subspace_prop_of_witt_lem_40 hL w hd' (card_prop_of_witt_matrix_lem hL w M h i j)

end Arithmetic2.FixedDegree.WittSubspaceNs606

end

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544 IsWittPrimeMonoMemPred)
open Arithmetic2.FixedDegree.WittSubspaceNs606

namespace WittSubspaceNs110

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

theorem card_prod_prop_of_witt_lem {ι : Type} [Fintype ι] (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i, IsWittExistsPred p m K w c (f i)) :
    IsWittExistsPred p m K w (Fintype.card ι * c) (∏ i, f i) := by
  choose hf f' hff' hf' using h
  have e : (Finset.univ : Finset ι).card = Fintype.card ι := Finset.card_univ
  refine ⟨?_, ∏ i, f' i, ?_, ?_⟩
  · rw [← e]
    exact card_prod_mem_of_witt_lem hL w Finset.univ fun i _ => hf i
  · rw [← Finset.prod_mul_distrib]
    simp [hff']
  · rw [← e]
    exact card_prod_mem_of_witt_lem hL w Finset.univ fun i _ => hf' i

theorem witt_matrix_eq_lem_4 {N : ℕ} (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) {c : ℕ}
    (a : Matrix (Fin N) (Fin N) (WittVector p S)) (ht : a.BlockTriangular id)
    (h : ∀ i k, ArtinGaloisNs544 p K (m + 1) w c (a i k)) (hd : ∀ i, IsWittExistsPred p m K w c (a i i)) :
    ∃ M : Matrix (Fin N) (Fin N) (WittVector p S), a * M = 1 ∧ M.BlockTriangular id ∧
      ∀ i k, ArtinGaloisNs544 p K (m + 1) w (N * c + N * c : ℕ) (M i k) := by
  have diff_det_eq_of_matrix_lem_6 : IsWittExistsPred p m K w (N * c) a.det := by
    rw [Matrix.det_of_isUpperTriangular (M := a) ht]
    have hp := card_prod_prop_of_witt_lem hL w hd
    rwa [Fintype.card_fin] at hp
  obtain ⟨M, haM, -, hM⟩ := witt_matrix_card_eq_lem hL w a h diff_det_eq_of_matrix_lem_6
  have : Invertible a := invertibleOfRightInverse a M haM
  refine ⟨M, haM, ?_, fun i k => ?_⟩
  · rw [← Matrix.inv_eq_right_inv haM]
    exact Matrix.blockTriangular_inv_of_blockTriangular ht
  · have hk := hM i k
    rwa [Fintype.card_fin] at hk

theorem core_arithmetic_le_lem_66 {s r g θ' k : ℕ} (hg : s + r ≤ g) (hk : θ' + 1 ≤ k) :
    ((s + r) * (g + g * g) + (s + r) * (g + g * g)) * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
  have h1 : s + r ≤ g + k + 2 := by omega
  have h2 : g + g * g ≤ (g + k + 2) * (g + k + 2) := by nlinarith
  have h3 : θ' + 1 ≤ g + k + 2 := by omega
  have h4 : 2 ≤ g + k + 2 := by omega
  calc ((s + r) * (g + g * g) + (s + r) * (g + g * g)) * (θ' + 1) =
        2 * (s + r) * (g + g * g) * (θ' + 1) := by ring
    _ ≤ (g + k + 2) * (g + k + 2) * ((g + k + 2) * (g + k + 2)) * (g + k + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h4 h1) h2) h3
    _ = (g + k + 2) ^ 5 := by ring

end WittSubspaceNs110

open WittSubspaceNs110 in
theorem witt_subspace_eq_lem_3270 : WittSubspaceNs110 := by
  intro hL lin linear_recurrence_eq_zero_of_submodule_matrix_lem_4 p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f hC hΓ hk _ hB
      I hI IsPolyCoeffNatDegLePred6
  obtain ⟨-, -, -, -, hσ, -⟩ := hC.matrix_linear_le_lem_2140
  obtain ⟨-, huv, hU⟩ := hC.units
  obtain ⟨-, -, hE⟩ := hC.elements
  obtain ⟨-, h_eq_hyp_5914⟩ := hC.convex_measure_eq_zero_lem_160
  obtain ⟨-, -, h_step_hyp_20038⟩ := h_eq_hyp_5914 f
  obtain ⟨-, witt_subspace_eq_zero_lem_174, hfr, -⟩ := h_step_hyp_20038 j
  obtain ⟨⟨-, u', huu', -⟩, ⟨core_arithmetic_eq_lem_15176, v', hvv', hv'⟩⟩ := huv (P.shape f).real
  have h_step_hyp_380 : IsWittExistsPred p m K w g v' := ⟨hv', _, by rw [mul_comm]; exact hvv', core_arithmetic_eq_lem_15176⟩
  have hu : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 :=
    Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ huu')
  obtain ⟨a, ha⟩ : ∃ a : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S),
      ∀ i k, a i k = z.b j f (i, k) * v' ^ P.σ j k := ⟨fun i k => _, fun _ _ => rfl⟩
  have hb : ∀ q, ArtinGaloisNs544 p K (m + 1) w g (z.b j f q) := fun q => hE (some j) f (Sum.inr (some q))
  have h_mem_hyp_2074 : ∀ i k, ArtinGaloisNs544 p K (m + 1) w (g + g * g : ℕ) (a i k) := fun i k => by
    rw [ha]
    exact witt_subspace_prop_of_witt_lem_82 hL w (by exact_mod_cast Nat.add_le_add_left
                                                           (Nat.mul_le_mul_right g ((hσ j).2 k)) g)
      (witt_subspace_prop_of_witt_lem_40 hL w (hb (i, k)) (witt_subspace_prop_of_witt_lem_78 hL w hv' (P.σ j k)))
  have hdiag : ∀ i, IsWittExistsPred p m K w (g + g * g) (a i i) := fun i => by
    rw [ha]
    exact witt_subspace_prop_of_witt_lem_12 hL w (Nat.add_le_add_left (Nat.mul_le_mul_right g ((hσ j).2 i)) g)
      (witt_subspace_prop_of_witt_lem_46 hL w ((hU j).2 f i) (witt_subspace_prop_of_witt_lem_68 hL w h_step_hyp_380 (P.σ j i)))
  have h_eq_hyp_6180 : a.BlockTriangular id := fun i k hki => by
    rw [ha, witt_subspace_eq_zero_lem_174 (i, k) hki, zero_mul]
  obtain ⟨M, haM, h_step_hyp_15548, hM⟩ := witt_matrix_eq_lem_4 hL w a h_eq_hyp_6180 h_mem_hyp_2074 hdiag
  have h_step_hyp_21166 : ∀ n : ℕ, z.v (P.shape f).real ^ n * v' ^ n = 1 := fun n => by
    rw [← mul_pow, hvv', one_pow]
  have hcol : P.matrixDef_68 z j = P.artin_galois_eq_lem_7100 z j f * a := by
    refine Matrix.ext fun l k => ?_
    simp only [WittSubspaceNs422.matrixDef_68, WittSubspaceNs422.artin_galois_eq_lem_7100, Matrix.mul_apply, ha]
    calc z.x l * P.matrixDef_10 z j l k = z.x l * Ring.inverse (z.u (P.shape f).real) * v' ^ P.σ j k *
          (z.u (P.shape f).real * z.v (P.shape f).real ^ P.σ j k * P.matrixDef_10 z j l k) := by
          linear_combination (-(z.x l * P.matrixDef_10 z j l k *
              (z.v (P.shape f).real ^ P.σ j k * v' ^ P.σ j k))) * hu -
            z.x l * P.matrixDef_10 z j l k * h_step_hyp_21166 (P.σ j k)
      _ = _ := by
          rw [hfr l k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          linear_combination (z.x l * v' ^ P.σ j k * z.b j f (i, k) * z.y j f (some l, i)) * hu
  have h_step_hyp_260 : P.artin_galois_eq_lem_7100 z j f = P.matrixDef_68 z j * M := by
    rw [hcol, Matrix.mul_assoc, haM, Matrix.mul_one]
  have hA : (Finset.univ.filter fun i : Fin (s + r) => (i : ℕ) < j)ᶜ =
      Finset.univ.filter fun i : Fin (s + r) => (j : ℕ) ≤ i := by
    ext i
    simp [not_lt]
  have key := linear_recurrence_eq_zero_of_submodule_matrix_lem_4 hL lin p m Γ (θ' + 1) ((s + r) * (g + g * g) + (s + r) * (g + g * g))
    ((s + r - j) * T * p ^ m - P.y j * p ^ m) K S _ _ η Q z.x (P.matrixDef_68 z j) M
    (Finset.univ.filter fun i : Fin (s + r) => (i : ℕ) < j) w 𝔅 hΓ hM
    (fun i k hi hk => h_step_hyp_15548 (show k < i by simp at hi hk; exact Fin.lt_def.2 (by omega)))
    (fun I hI hd => hB I hI (by rw [hA] at hd; exact Nat.lt_sub_iff_add_lt.1 hd))
    I hI (by rw [hA]; exact Nat.lt_sub_iff_add_lt.2 IsPolyCoeffNatDegLePred6)
  rw [h_step_hyp_260]
  have hsize := hC.size
  have hpos : 0 < (g + 1) ^ 3 := by positivity
  refine mul_le_mul' le_rfl (submodule_le_lem_70 hL w ?_) key
  exact_mod_cast core_arithmetic_le_lem_66 (s := s) (r := r) (by omega) (by omega)

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)

namespace MatrixLinearNs532

theorem sum_eq_lem_1752 {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : CombinatoricsGraphNs4 dep) :
    ∑ l, absDef_436 p b l = Finsupp.weight (fun v : ConvexMeasureNs106 dep => p ^ v.1.2) b := by
  simp only [absDef_436, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem matrix_linear_le_lem_290 {p m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 1 ≤ Γ) (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => p ^ v.1.2) I ≤ index p m Γ I := by
  simp only [index, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
  have core_arithmetic_eq_lem_15176 : v.1.2 < m + 1 := v.2
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem sum_prod_mem_of_mvpoly_poly_lem_2 {K S σ : Type} [Field K] [CommRing S] [Algebra K S] (J : ℝ → Submodule K S)
    (h1 : (1 : S) ∈ J 0) (hmul : ∀ a b (y z : S), y ∈ J a → z ∈ J b → y * z ∈ J (a + b))
    (f : σ → S) (r : σ → ℝ) (hf : ∀ v, f v ∈ J (r v)) (b : σ →₀ ℕ) :
    b.prod (fun v e => f v ^ e) ∈ J (∑ v ∈ b.support, (b v : ℝ) * r v) := by
  classical
  have deriv_coeff_nat_deg_le_lem_6 : ∀ v (e : ℕ), f v ^ e ∈ J (e * r v) := by
    intro v e
    induction e with
    | zero => simpa using h1
    | succ n ih =>
      rw [pow_succ]
      convert hmul _ _ _ _ ih (hf v) using 2
      push_cast
      ring
  unfold Finsupp.prod
  generalize b.support = s
  induction s using Finset.induction_on with
  | empty => simpa using h1
  | insert v s core_arithmetic_eq_lem_15176 ih =>
    rw [Finset.prod_insert core_arithmetic_eq_lem_15176, Finset.sum_insert core_arithmetic_eq_lem_15176]
    exact hmul _ _ _ _ (deriv_coeff_nat_deg_le_lem_6 v (b v)) ih

end MatrixLinearNs532

open MatrixLinearNs532 in
theorem matrix_linear_eq_lem_1298 : MatrixLinearNs532 := by
  intro val_fld_5846 h_ne_zero_hyp_538 p hp m Γ θ c d K S ι κ η _ _ _ _ _ _ Q x ν a A w 𝔅 hΓ ha hA hB I hI hd
  obtain ⟨M, hM, hM'⟩ := h_ne_zero_hyp_538 p m Γ K κ κ (by omega)
  obtain ⟨hmono, h1, hmul, -, -, -, -, -⟩ := val_fld_5846 p K (m + 1) η S w
  rw [(hM' S a I).1 ι x ν Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  set f : ConvexMeasureNs106 (fun _ : κ × κ => m + 1) → S :=
    fun v => (a v.1.1.1 v.1.1.2).coeff v.1.2 with hf
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ P, ev K (fun _ : κ × κ => m + 1) (fun q => a q.1 q.2) P = aeval f P := fun _ => rfl
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12, (M I' I).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [aeval_monomial]
  by_cases h_step_hyp_23802 : ∃ v ∈ b.support, v.1.1.1 ∉ A ∧ v.1.1.2 ∈ A
  · obtain ⟨v, core_arithmetic_eq_lem_15176, hi, hk⟩ := h_step_hyp_23802
    have hz : b.prod (fun v e => f v ^ e) = 0 := by
      refine Finset.prod_eq_zero core_arithmetic_eq_lem_15176 ?_
      simp [f, hA _ _ hi hk, Finsupp.mem_support_iff.mp core_arithmetic_eq_lem_15176]
    simp [hz]
  push Not at h_step_hyp_23802
  obtain ⟨artin_galois_le_lem_3434, hcol, hidx⟩ := hM I' I b hb
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have witt_subspace_eq_zero_lem_174 : ∀ i k, i ∉ A → k ∈ A → absDef_436 p b (i, k) = 0 := by
    intro i k hi hk
    simp only [absDef_436, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    refine Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => ?_
    split_ifs with h
    · exact absurd (h ▸ hk) (h_step_hyp_23802 v core_arithmetic_eq_lem_15176 (h ▸ hi))
    · simp
  have h_step_hyp_44912 : Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : κ × κ => m + 1) => p ^ v.1.2) b
      = Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => p ^ v.1.2) I := by
    rw [← sum_eq_lem_1752, ← sum_eq_lem_1752, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => hcol k
  have h_step_hyp_44304 := matrix_linear_le_lem_290 (p := p) (m := m) (Γ := Γ) (by omega) I
  refine Submodule.mul_mem_mul (hB I' (by omega) ?_) ?_
  · calc ∑ i ∈ Aᶜ, absDef_436 p I' i = ∑ i ∈ Aᶜ, ∑ k ∈ Aᶜ, absDef_436 p b (i, k) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← artin_galois_le_lem_3434 i, ← Finset.sum_add_sum_compl A,
            Finset.sum_eq_zero fun k hk => witt_subspace_eq_zero_lem_174 i k (Finset.mem_compl.mp hi) hk, zero_add]
      _ ≤ ∑ i, ∑ k ∈ Aᶜ, absDef_436 p b (i, k) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = ∑ k ∈ Aᶜ, absDef_436 p I k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => hcol k
      _ < d := hd
  · rw [← Algebra.smul_def]
    refine Submodule.smul_mem _ _ ?_
    have mvpoly_poly_tot_deg_le_lem_206 := sum_prod_mem_of_mvpoly_poly_lem_2 (wittSubmoduleWittDef_2 p K (m + 1) w) h1 hmul f
      (fun v => (c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1)) (fun v => ha _ _ _ v.2) b
    refine hmono ?_ mvpoly_poly_tot_deg_le_lem_206
    have hsum : ∑ v ∈ b.support, (b v : ℝ) * ((c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1))
        = c * (Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : κ × κ => m + 1) => p ^ v.1.2) b : ℕ) /
            p ^ m := by
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
      push_cast
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [pow_succ, pow_succ]
      field_simp
    have hle : (Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : κ × κ => m + 1) => p ^ v.1.2) b : ℝ) ≤
        θ * p ^ m := by
      exact_mod_cast (by omega : Finsupp.weight
                           (fun v : ConvexMeasureNs106 (fun _ : κ × κ => m + 1) => p ^ v.1.2) b ≤ θ * p ^ m)
    rw [hsum, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
    push_cast
    linarith

end Arithmetic2.FixedDegree

end
