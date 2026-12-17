import Proofs.WittVector.WittMvpolyMatrix22

noncomputable section
namespace aux_sym_5167.AuxNs1036.AuxNs3646
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362 wittPrimeDef_11)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]

theorem aux_lem_8859 (hL : wittPrimeDef_11) (w : η → WittVector p S) {k k' : ℝ} (h : k ≤ k') :
    submoduleDef_114 p K n w k ≤ submoduleDef_114 p K n w k' :=
  (hL p K n η S w).1 h

theorem aux_mem_lem_1003 (hL : wittPrimeDef_11) (w : η → WittVector p S) {a b : ℝ} {y z : S}
    (hy : y ∈ submoduleDef_114 p K n w a) (hz : z ∈ submoduleDef_114 p K n w b) : y * z ∈ submoduleDef_114 p K n w (a + b) :=
  (hL p K n η S w).2.2.1 a b y z hy hz

theorem aux_lem_4412 (hL : wittPrimeDef_11) (w : η → WittVector p S) {a : ℝ} {y : S}
    (hy : y ∈ submoduleDef_114 p K n w a) : ∀ k : ℕ, y ^ k ∈ submoduleDef_114 p K n w (k * a)
  | 0 => by simpa using (hL p K n η S w).2.1
  | k + 1 => by
    have e : ((k + 1 : ℕ) : ℝ) * a = k * a + a := by push_cast; ring
    rw [pow_succ, e]
    exact aux_mem_lem_1003 hL w (aux_lem_4412 hL w hy k) hy

theorem le_of_witt_lem_2 (hL : wittPrimeDef_11) (w : η → WittVector p S) {η' : Type} (y : η' → WittVector p S)
    {c : ℕ} (h : ∀ l, AuxNs1362 p K n w c (y l)) (k : ℝ) : submoduleDef_114 p K n y k ≤ submoduleDef_114 p K n w (c * k) :=
  (hL p K n η S w).2.2.2.2.2.2.2 η' y c k h

theorem of_witt_lem_48 (hL : wittPrimeDef_11) (w : η → WittVector p S) {c c' : ℝ} (h : c ≤ c') {a : WittVector p S}
    (ha : AuxNs1362 p K n w c a) : AuxNs1362 p K n w c' a := fun j hj =>
  aux_lem_8859 hL w (by gcongr) (ha j hj)

theorem witt_lem_47 (hL : wittPrimeDef_11) (w : η → WittVector p S) (c : ℕ) (z : ℤ) :
    AuxNs1362 p K n w c (z : WittVector p S) :=
  of_witt_lem_48 hL w (Nat.cast_nonneg c) ((hL p K n η S w).2.2.2.2.1 z)

theorem aux_lem_13488 (hL : wittPrimeDef_11) (w : η → WittVector p S) (c : ℕ) : AuxNs1362 p K n w c (0 : WittVector p S) := by
  simpa using witt_lem_47 (K := K) hL w c 0

theorem witt_lem_35 (hL : wittPrimeDef_11) (w : η → WittVector p S) (c : ℕ) : AuxNs1362 p K n w c (1 : WittVector p S) := by
  simpa using witt_lem_47 (K := K) hL w c 1

theorem aux_lem_32704 (hL : wittPrimeDef_11) (w : η → WittVector p S) (l : η) : AuxNs1362 p K n w 1 (w l) :=
  (hL p K n η S w).2.2.2.1 l

theorem of_witt_lem_13 (hL : wittPrimeDef_11) (w : η → WittVector p S) {c : ℕ} {a b : WittVector p S}
    (ha : AuxNs1362 p K n w c a) (hb : AuxNs1362 p K n w c b) : AuxNs1362 p K n w c (a + b) :=
  ((hL p K n η S w).2.2.2.2.2.1 c a b ha hb).1

theorem of_witt_lem_8 (hL : wittPrimeDef_11) (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : AuxNs1362 p K n w c a) : AuxNs1362 p K n w c (-a) :=
  ((hL p K n η S w).2.2.2.2.2.1 c a a ha ha).2

theorem of_witt_lem_53 (hL : wittPrimeDef_11) (w : η → WittVector p S) {c : ℕ} {a b : WittVector p S}
    (ha : AuxNs1362 p K n w c a) (hb : AuxNs1362 p K n w c b) : AuxNs1362 p K n w c (a - b) := by
  rw [sub_eq_add_neg]
  exact of_witt_lem_13 hL w ha (of_witt_lem_8 hL w hb)

theorem of_witt_lem_25 (hL : wittPrimeDef_11) (w : η → WittVector p S) {c c' : ℕ} {a b : WittVector p S}
    (ha : AuxNs1362 p K n w c a) (hb : AuxNs1362 p K n w c' b) : AuxNs1362 p K n w (c + c' : ℕ) (a * b) :=
  (hL p K n η S w).2.2.2.2.2.2.1 c c' a b ha hb

theorem sum_mem_of_finset_lem_37 (hL : wittPrimeDef_11) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, AuxNs1362 p K n w c (f i)) : AuxNs1362 p K n w c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_13488 hL w c
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact of_witt_lem_13 hL w (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem prod_mem_of_witt_finset_lem (hL : wittPrimeDef_11) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ι → ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, AuxNs1362 p K n w (c i) (f i)) :
    AuxNs1362 p K n w (∑ i ∈ s, c i : ℕ) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_lem_35 hL w 0
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact of_witt_lem_25 hL w (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem card_prod_mem_of_witt_lem (hL : wittPrimeDef_11) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, AuxNs1362 p K n w c (f i)) :
    AuxNs1362 p K n w (s.card * c : ℕ) (∏ i ∈ s, f i) := by
  have e : s.card * c = ∑ _i ∈ s, c := by rw [Finset.sum_const, smul_eq_mul]
  rw [e]
  exact prod_mem_of_witt_finset_lem hL w s h

theorem of_witt_lem_43 (hL : wittPrimeDef_11) (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : AuxNs1362 p K n w c a) : ∀ k : ℕ, AuxNs1362 p K n w (k * c : ℕ) (a ^ k)
  | 0 => by simpa using witt_lem_35 hL w 0
  | k + 1 => by
    have e : (k + 1) * c = k * c + c := by ring
    rw [pow_succ, e]
    exact of_witt_lem_25 hL w (of_witt_lem_43 hL w ha k) ha

theorem det_card_of_witt_lem_2 (hL : wittPrimeDef_11) (w : η → WittVector p S) {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℕ}
    (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, AuxNs1362 p K n w c (M i j)) :
    AuxNs1362 p K n w (Fintype.card ι * c : ℕ) M.det := by
  rw [Matrix.det_apply]
  refine sum_mem_of_finset_lem_37 hL w _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have h1 := of_witt_lem_25 hL w (witt_lem_47 (K := K) hL w 0 (Equiv.Perm.sign σ : ℤ))
    (card_prod_mem_of_witt_lem hL w Finset.univ fun i _ => h (σ i) i)
  simpa [Finset.card_univ] using h1

theorem matrix_card_of_witt_lem (hL : wittPrimeDef_11) (w : η → WittVector p S) {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℕ}
    (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, AuxNs1362 p K n w c (M i j)) (i j : ι) :
    AuxNs1362 p K n w (Fintype.card ι * c : ℕ) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine det_card_of_witt_lem_2 hL w _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact witt_lem_35 hL w c
    · exact aux_lem_13488 hL w c
  · exact h a b

omit [CharP K p] in
theorem witt_coeff_lem_16 {w : η → WittVector p S} {c : ℝ} {a : WittVector p S}
    (ha : AuxNs1362 p K n w c a) : AuxNs1362 p K n w c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]
    exact ha 0 hj
  · rw [WittVector.teichmuller_coeff_pos p _ j hj0]
    exact Submodule.zero_mem _

theorem coeff_mem_of_witt_lem_22 (hL : wittPrimeDef_11) (w : η → WittVector p S) (hn : 0 < n) (l : η) :
    (w l).coeff 0 ∈ submoduleDef_114 p K n w 1 := by
  refine aux_lem_8859 hL w ?_ (aux_lem_32704 hL w l 0 hn)
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [one_mul, zero_add, pow_one, div_le_one (by positivity)]
  exact le_self_pow₀ hp (by omega)

theorem coeff_mem_of_witt_lem (hL : wittPrimeDef_11) (w : η → WittVector p S) (hn : 0 < n) (l : η) (k : ℕ) :
    (w l).coeff 0 ^ k ∈ submoduleDef_114 p K n w k := by
  simpa using aux_lem_4412 hL w (coeff_mem_of_witt_lem_22 hL w hn l) k

theorem coeff_eq_of_witt_lem_24 {a a' : WittVector p S} (h : a * a' = 1) : a.coeff 0 * a'.coeff 0 = 1 := by
  rw [← WittVector.mul_coeff_zero, h, WittVector.one_coeff_zero]

theorem of_witt_lem_28 (hL : wittPrimeDef_11) {m : ℕ} (w : η → WittVector p S) {c c' : ℕ} {a b : WittVector p S}
    (ha : wittDef_17 p m K w c a) (hb : wittDef_17 p m K w c' b) : wittDef_17 p m K w (c + c') (a * b) := by
  obtain ⟨ha, a', aux_sym_9233, ha'⟩ := ha
  obtain ⟨hb, b', h_step_51704, hb'⟩ := hb
  exact ⟨of_witt_lem_25 hL w ha hb, a' * b', by rw [mul_mul_mul_comm, aux_sym_9233, h_step_51704, one_mul], of_witt_lem_25 hL w ha' hb'⟩

theorem of_witt_lem_37 (hL : wittPrimeDef_11) {m : ℕ} (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : wittDef_17 p m K w c a) (k : ℕ) : wittDef_17 p m K w (k * c) (a ^ k) := by
  obtain ⟨ha, a', aux_sym_9233, ha'⟩ := ha
  exact ⟨of_witt_lem_43 hL w ha k, a' ^ k, by rw [← mul_pow, aux_sym_9233, one_pow], of_witt_lem_43 hL w ha' k⟩

theorem of_witt_lem_6 (hL : wittPrimeDef_11) {m : ℕ} (w : η → WittVector p S) {c c' : ℕ} (h : c ≤ c')
    {a : WittVector p S} (ha : wittDef_17 p m K w c a) : wittDef_17 p m K w c' a := by
  obtain ⟨ha, a', aux_sym_9233, ha'⟩ := ha
  exact ⟨of_witt_lem_48 hL w (by exact_mod_cast h) ha, a', aux_sym_9233, of_witt_lem_48 hL w (by exact_mod_cast h) ha'⟩

omit [CharP K p] in
theorem coeff_of_witt_lem_5 {m : ℕ} {w : η → WittVector p S} {c : ℕ} {a : WittVector p S}
    (ha : wittDef_17 p m K w c a) : IsUnit (a.coeff 0) := by
  obtain ⟨-, a', aux_sym_9233, -⟩ := ha
  have h := coeff_eq_of_witt_lem_24 aux_sym_9233
  exact ⟨⟨_, _, h, by rw [mul_comm]; exact h⟩, rfl⟩

theorem of_witt_matrix_lem_2 (hL : wittPrimeDef_11) (w : η → WittVector p S) {ι κ μ : Type} [Fintype κ] {c c' : ℕ}
    (A : Matrix ι κ (WittVector p S)) (B : Matrix κ μ (WittVector p S)) (hA : ∀ i k, AuxNs1362 p K n w c (A i k))
    (hB : ∀ k j, AuxNs1362 p K n w c' (B k j)) (i : ι) (j : μ) : AuxNs1362 p K n w (c + c' : ℕ) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  exact sum_mem_of_finset_lem_37 hL w _ fun k _ => of_witt_lem_25 hL w (hA i k) (hB k j)

theorem witt_matrix_eq_of_det_lem (hL : wittPrimeDef_11) {m : ℕ} (w : η → WittVector p S) {ι : Type} [Fintype ι]
    [DecidableEq ι] {c c₀ : ℕ} (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, AuxNs1362 p K (m + 1) w c (M i j))
    (hd : wittDef_17 p m K w c₀ M.det) : ∃ N : Matrix ι ι (WittVector p S), M * N = 1 ∧ N * M = 1 ∧
      ∀ i j, AuxNs1362 p K (m + 1) w (c₀ + Fintype.card ι * c : ℕ) (N i j) := by
  obtain ⟨-, d', h_step_12493, hd'⟩ := hd
  refine ⟨d' • M.adjugate, ?_, ?_, fun i j => ?_⟩
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm, h_step_12493, one_smul]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm, h_step_12493, one_smul]
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact of_witt_lem_25 hL w hd' (matrix_card_of_witt_lem hL w M h i j)

end aux_sym_5167.AuxNs1036.AuxNs3646
