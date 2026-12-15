import Proofs.WittSubspace.FixedDegreeDefsIndex

noncomputable section
namespace Arithmetic2.FixedDegree.WittSubspaceNs606
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544 IsWittPrimeMonoMemPred)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]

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

theorem witt_subspace_le_of_witt_lem (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) {η' : Type} (y : η' → WittVector p S)
    {c : ℕ} (h : ∀ l, ArtinGaloisNs544 p K n w c (y l)) (k : ℝ) : wittSubmoduleWittDef_2 p K n y k ≤ wittSubmoduleWittDef_2 p K n w (c * k) :=
  (hL p K n η S w).2.2.2.2.2.2.2 η' y c k h

theorem witt_subspace_prop_of_witt_lem_82 (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) {c c' : ℝ} (h : c ≤ c') {a : WittVector p S}
    (ha : ArtinGaloisNs544 p K n w c a) : ArtinGaloisNs544 p K n w c' a := fun j hj =>
  submodule_le_lem_70 hL w (by gcongr) (ha j hj)

theorem witt_prop_lem_40 (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) (c : ℕ) (z : ℤ) :
    ArtinGaloisNs544 p K n w c (z : WittVector p S) :=
  witt_subspace_prop_of_witt_lem_82 hL w (Nat.cast_nonneg c) ((hL p K n η S w).2.2.2.2.1 z)

theorem witt_sum_mem_lem (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) (c : ℕ) : ArtinGaloisNs544 p K n w c (0 : WittVector p S) := by
  simpa using witt_prop_lem_40 (K := K) hL w c 0

theorem witt_eq_lem_146 (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) (c : ℕ) : ArtinGaloisNs544 p K n w c (1 : WittVector p S) := by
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
    {f : ι → WittVector p S} (h : ∀ i ∈ s, ArtinGaloisNs544 p K n w c (f i)) : ArtinGaloisNs544 p K n w c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_sum_mem_lem hL w c
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact witt_subspace_prop_of_witt_lem_24 hL w (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem sum_prod_mem_of_witt_lem_4 (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ι → ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, ArtinGaloisNs544 p K n w (c i) (f i)) :
    ArtinGaloisNs544 p K n w (∑ i ∈ s, c i : ℕ) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_eq_lem_146 hL w 0
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact witt_subspace_prop_of_witt_lem_40 hL w (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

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

theorem det_card_prop_of_witt_matrix_lem_2 (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℕ}
    (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, ArtinGaloisNs544 p K n w c (M i j)) :
    ArtinGaloisNs544 p K n w (Fintype.card ι * c : ℕ) M.det := by
  rw [Matrix.det_apply]
  refine sum_mem_of_witt_lem_4 hL w _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have h1 := witt_subspace_prop_of_witt_lem_40 hL w (witt_prop_lem_40 (K := K) hL w 0 (Equiv.Perm.sign σ : ℤ))
    (card_prod_mem_of_witt_lem hL w Finset.univ fun i _ => h (σ i) i)
  simpa [Finset.card_univ] using h1

theorem card_prop_of_witt_matrix_lem (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℕ}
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

theorem coeff_mem_of_witt_lem (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) (hn : 0 < n) (l : η) (k : ℕ) :
    (w l).coeff 0 ^ k ∈ wittSubmoduleWittDef_2 p K n w k := by
  simpa using witt_subspace_eq_of_witt_abs_lem hL w (coeff_mem_of_witt_lem_50 hL w hn l) k

theorem witt_coeff_eq_lem_66 {a a' : WittVector p S} (h : a * a' = 1) : a.coeff 0 * a'.coeff 0 = 1 := by
  rw [← WittVector.mul_coeff_zero, h, WittVector.one_coeff_zero]

theorem witt_subspace_prop_of_witt_lem_46 (hL : IsWittPrimeMonoMemPred) {m : ℕ} (w : η → WittVector p S) {c c' : ℕ} {a b : WittVector p S}
    (ha : IsWittExistsPred p m K w c a) (hb : IsWittExistsPred p m K w c' b) : IsWittExistsPred p m K w (c + c') (a * b) := by
  obtain ⟨ha, a', prop_fld_1970, ha'⟩ := ha
  obtain ⟨hb, b', h_ne_zero_hyp_1932, hb'⟩ := hb
  exact ⟨witt_subspace_prop_of_witt_lem_40 hL w ha hb, a' * b', by rw [mul_mul_mul_comm, prop_fld_1970, h_ne_zero_hyp_1932, one_mul], witt_subspace_prop_of_witt_lem_40 hL w ha' hb'⟩

theorem witt_subspace_prop_of_witt_lem_68 (hL : IsWittPrimeMonoMemPred) {m : ℕ} (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : IsWittExistsPred p m K w c a) (k : ℕ) : IsWittExistsPred p m K w (k * c) (a ^ k) := by
  obtain ⟨ha, a', prop_fld_1970, ha'⟩ := ha
  exact ⟨witt_subspace_prop_of_witt_lem_78 hL w ha k, a' ^ k, by rw [← mul_pow, prop_fld_1970, one_pow], witt_subspace_prop_of_witt_lem_78 hL w ha' k⟩

theorem witt_subspace_prop_of_witt_lem_12 (hL : IsWittPrimeMonoMemPred) {m : ℕ} (w : η → WittVector p S) {c c' : ℕ} (h : c ≤ c')
    {a : WittVector p S} (ha : IsWittExistsPred p m K w c a) : IsWittExistsPred p m K w c' a := by
  obtain ⟨ha, a', prop_fld_1970, ha'⟩ := ha
  exact ⟨witt_subspace_prop_of_witt_lem_82 hL w (by exact_mod_cast h) ha, a', prop_fld_1970, witt_subspace_prop_of_witt_lem_82 hL w (by exact_mod_cast h) ha'⟩

omit [CharP K p] in
theorem coeff_prop_of_witt_lem_2 {m : ℕ} {w : η → WittVector p S} {c : ℕ} {a : WittVector p S}
    (ha : IsWittExistsPred p m K w c a) : IsUnit (a.coeff 0) := by
  obtain ⟨-, a', prop_fld_1970, -⟩ := ha
  have h := witt_coeff_eq_lem_66 prop_fld_1970
  exact ⟨⟨_, _, h, by rw [mul_comm]; exact h⟩, rfl⟩

theorem witt_subspace_prop_of_witt_matrix_lem_2 (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) {ι κ μ : Type} [Fintype κ] {c c' : ℕ}
    (A : Matrix ι κ (WittVector p S)) (B : Matrix κ μ (WittVector p S)) (hA : ∀ i k, ArtinGaloisNs544 p K n w c (A i k))
    (hB : ∀ k j, ArtinGaloisNs544 p K n w c' (B k j)) (i : ι) (j : μ) : ArtinGaloisNs544 p K n w (c + c' : ℕ) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  exact sum_mem_of_witt_lem_4 hL w _ fun k _ => witt_subspace_prop_of_witt_lem_40 hL w (hA i k) (hB k j)

theorem witt_matrix_card_eq_lem (hL : IsWittPrimeMonoMemPred) {m : ℕ} (w : η → WittVector p S) {ι : Type} [Fintype ι]
    [DecidableEq ι] {c c₀ : ℕ} (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, ArtinGaloisNs544 p K (m + 1) w c (M i j))
    (hd : IsWittExistsPred p m K w c₀ M.det) : ∃ N : Matrix ι ι (WittVector p S), M * N = 1 ∧ N * M = 1 ∧
      ∀ i j, ArtinGaloisNs544 p K (m + 1) w (c₀ + Fintype.card ι * c : ℕ) (N i j) := by
  obtain ⟨-, d', h_diff_on_diff_hyp_6, hd'⟩ := hd
  refine ⟨d' • M.adjugate, ?_, ?_, fun i j => ?_⟩
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm, h_diff_on_diff_hyp_6, one_smul]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm, h_diff_on_diff_hyp_6, one_smul]
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact witt_subspace_prop_of_witt_lem_40 hL w hd' (card_prop_of_witt_matrix_lem hL w M h i j)

end Arithmetic2.FixedDegree.WittSubspaceNs606
