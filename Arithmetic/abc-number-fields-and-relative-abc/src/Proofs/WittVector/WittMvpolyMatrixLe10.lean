import Proofs.WittVector.WittNumberFieldPlace27
import Proofs.WittVector.WittMvpolyMatrix79

noncomputable section
namespace aux_sym_5167.AuxNs1036.AuxNs3646
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362 wittPrimeDef_11)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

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

theorem le_of_witt_lem_2 (hL : wittPrimeDef_11) (w : η → WittVector p S) {η' : Type}
    (y : η' → WittVector p S)
    {c : ℕ} (h : ∀ l, AuxNs1362 p K n w c (y l)) (k : ℝ) : submoduleDef_114 p K n y k ≤
        submoduleDef_114 p K n w (c * k) :=
  (hL p K n η S w).2.2.2.2.2.2.2 η' y c k h

theorem of_witt_lem_48 (hL : wittPrimeDef_11) (w : η → WittVector p S) {c c' : ℝ} (h : c ≤ c')
    {a : WittVector p S}
    (ha : AuxNs1362 p K n w c a) : AuxNs1362 p K n w c' a := fun j hj =>
  aux_lem_8859 hL w (by gcongr) (ha j hj)

theorem witt_lem_47 (hL : wittPrimeDef_11) (w : η → WittVector p S) (c : ℕ) (z : ℤ) :
    AuxNs1362 p K n w c (z : WittVector p S) :=
  of_witt_lem_48 hL w (Nat.cast_nonneg c) ((hL p K n η S w).2.2.2.2.1 z)

theorem aux_lem_13488 (hL : wittPrimeDef_11) (w : η → WittVector p S) (c : ℕ) :
    AuxNs1362 p K n w c (0 : WittVector p S) := by
  simpa using witt_lem_47 (K := K) hL w c 0

theorem witt_lem_35 (hL : wittPrimeDef_11) (w : η → WittVector p S) (c : ℕ) :
    AuxNs1362 p K n w c (1 : WittVector p S) := by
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
    {f : ι → WittVector p S} (h : ∀ i ∈ s, AuxNs1362 p K n w c (f i)) :
        AuxNs1362 p K n w c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_13488 hL w c
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact of_witt_lem_13 hL w (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem prod_mem_of_witt_finset_lem (hL : wittPrimeDef_11) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ι → ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, AuxNs1362 p K n w (c i) (f i)) :
    AuxNs1362 p K n w (∑ i ∈ s, c i : ℕ) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_lem_35 hL w 0
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact of_witt_lem_25 hL w (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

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

theorem det_card_of_witt_lem_2 (hL : wittPrimeDef_11) (w : η → WittVector p S) {ι : Type} [Fintype ι]
    [DecidableEq ι] {c : ℕ}
    (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, AuxNs1362 p K n w c (M i j)) :
    AuxNs1362 p K n w (Fintype.card ι * c : ℕ) M.det := by
  rw [Matrix.det_apply]
  refine sum_mem_of_finset_lem_37 hL w _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have h1 := of_witt_lem_25 hL w (witt_lem_47 (K := K) hL w 0 (Equiv.Perm.sign σ : ℤ))
    (card_prod_mem_of_witt_lem hL w Finset.univ fun i _ => h (σ i) i)
  simpa [Finset.card_univ] using h1

theorem matrix_card_of_witt_lem (hL : wittPrimeDef_11) (w : η → WittVector p S) {ι : Type} [Fintype ι]
    [DecidableEq ι] {c : ℕ}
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

theorem coeff_mem_of_witt_lem (hL : wittPrimeDef_11) (w : η → WittVector p S) (hn : 0 < n) (l : η)
    (k : ℕ) :
    (w l).coeff 0 ^ k ∈ submoduleDef_114 p K n w k := by
  simpa using aux_lem_4412 hL w (coeff_mem_of_witt_lem_22 hL w hn l) k

theorem coeff_eq_of_witt_lem_24 {a a' : WittVector p S} (h : a * a' = 1) :
    a.coeff 0 * a'.coeff 0 = 1 := by
  rw [← WittVector.mul_coeff_zero, h, WittVector.one_coeff_zero]

theorem of_witt_lem_28 (hL : wittPrimeDef_11) {m : ℕ} (w : η → WittVector p S) {c c' : ℕ}
    {a b : WittVector p S}
    (ha : wittDef_17 p m K w c a) (hb : wittDef_17 p m K w c' b) :
        wittDef_17 p m K w (c + c') (a * b) := by
  obtain ⟨ha, a', aux_sym_9233, ha'⟩ := ha
  obtain ⟨hb, b', h_step_51704, hb'⟩ := hb
  exact ⟨of_witt_lem_25 hL w ha hb, a' * b', by rw [mul_mul_mul_comm, aux_sym_9233, h_step_51704, one_mul],
      of_witt_lem_25 hL w ha' hb'⟩

theorem of_witt_lem_37 (hL : wittPrimeDef_11) {m : ℕ} (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : wittDef_17 p m K w c a) (k : ℕ) : wittDef_17 p m K w (k * c) (a ^ k) := by
  obtain ⟨ha, a', aux_sym_9233, ha'⟩ := ha
  exact ⟨of_witt_lem_43 hL w ha k, a' ^ k, by rw [← mul_pow, aux_sym_9233, one_pow], of_witt_lem_43 hL w ha' k⟩

theorem of_witt_lem_6 (hL : wittPrimeDef_11) {m : ℕ} (w : η → WittVector p S) {c c' : ℕ} (h : c ≤ c')
    {a : WittVector p S} (ha : wittDef_17 p m K w c a) : wittDef_17 p m K w c' a := by
  obtain ⟨ha, a', aux_sym_9233, ha'⟩ := ha
  exact ⟨of_witt_lem_48 hL w (by exact_mod_cast h) ha, a', aux_sym_9233,
      of_witt_lem_48 hL w (by exact_mod_cast h) ha'⟩

omit [CharP K p] in
theorem coeff_of_witt_lem_5 {m : ℕ} {w : η → WittVector p S} {c : ℕ}
    {a : WittVector p S}
    (ha : wittDef_17 p m K w c a) : IsUnit (a.coeff 0) := by
  obtain ⟨-, a', aux_sym_9233, -⟩ := ha
  have h := coeff_eq_of_witt_lem_24 aux_sym_9233
  exact ⟨⟨_, _, h, by rw [mul_comm]; exact h⟩, rfl⟩

theorem of_witt_matrix_lem_2 (hL : wittPrimeDef_11) (w : η → WittVector p S) {ι κ μ : Type} [Fintype κ]
    {c c' : ℕ}
    (A : Matrix ι κ (WittVector p S)) (B : Matrix κ μ (WittVector p S))
    (hA : ∀ i k, AuxNs1362 p K n w c (A i k))
    (hB : ∀ k j, AuxNs1362 p K n w c' (B k j)) (i : ι) (j : μ) :
        AuxNs1362 p K n w (c + c' : ℕ) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  exact sum_mem_of_finset_lem_37 hL w _ fun k _ => of_witt_lem_25 hL w (hA i k) (hB k j)

theorem witt_matrix_eq_of_det_lem (hL : wittPrimeDef_11) {m : ℕ} (w : η → WittVector p S) {ι : Type}
    [Fintype ι]
    [DecidableEq ι] {c c₀ : ℕ} (M : Matrix ι ι (WittVector p S))
    (h : ∀ i j, AuxNs1362 p K (m + 1) w c (M i j))
    (hd : wittDef_17 p m K w c₀ M.det) : ∃ N : Matrix ι ι (WittVector p S), M * N = 1 ∧ N * M = 1 ∧
      ∀ i j, AuxNs1362 p K (m + 1) w (c₀ + Fintype.card ι * c : ℕ) (N i j) := by
  obtain ⟨-, d', h_step_12493, hd'⟩ := hd
  refine ⟨d' • M.adjugate, ?_, ?_, fun i j => ?_⟩
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm, h_step_12493, one_smul]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm, h_step_12493, one_smul]
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact of_witt_lem_25 hL w hd' (matrix_card_of_witt_lem hL w M h i j)

end aux_sym_5167.AuxNs1036.AuxNs3646

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362 wittPrimeDef_11)
open aux_sym_5167.AuxNs1036.AuxNs3646

namespace AuxNs650

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

theorem card_prod_of_witt_lem {ι : Type} [Fintype ι] (hL : wittPrimeDef_11) (w : η → WittVector p S) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i, wittDef_17 p m K w c (f i)) :
    wittDef_17 p m K w (Fintype.card ι * c) (∏ i, f i) := by
  choose hf f' hff' hf' using h
  have e : (Finset.univ : Finset ι).card = Fintype.card ι := Finset.card_univ
  refine ⟨?_, ∏ i, f' i, ?_, ?_⟩
  · rw [← e]
    exact card_prod_mem_of_witt_lem hL w Finset.univ fun i _ => hf i
  · rw [← Finset.prod_mul_distrib]
    simp [hff']
  · rw [← e]
    exact card_prod_mem_of_witt_lem hL w Finset.univ fun i _ => hf' i

theorem witt_matrix_eq_lem_2 {N : ℕ} (hL : wittPrimeDef_11) (w : η → WittVector p S) {c : ℕ}
    (a : Matrix (Fin N) (Fin N) (WittVector p S)) (ht : a.BlockTriangular id)
    (h : ∀ i k, AuxNs1362 p K (m + 1) w c (a i k)) (hd : ∀ i, wittDef_17 p m K w c (a i i)) :
    ∃ M : Matrix (Fin N) (Fin N) (WittVector p S), a * M = 1 ∧ M.BlockTriangular id ∧
      ∀ i k, AuxNs1362 p K (m + 1) w (N * c + N * c : ℕ) (M i k) := by
  have aux_sym_6395 : wittDef_17 p m K w (N * c) a.det := by
    rw [Matrix.det_of_isUpperTriangular (M := a) ht]
    have hp := card_prod_of_witt_lem hL w hd
    rwa [Fintype.card_fin] at hp
  obtain ⟨M, haM, -, hM⟩ := witt_matrix_eq_of_det_lem hL w a h aux_sym_6395
  have : Invertible a := invertibleOfRightInverse a M haM
  refine ⟨M, haM, ?_, fun i k => ?_⟩
  · rw [← Matrix.inv_eq_right_inv haM]
    exact Matrix.blockTriangular_inv_of_blockTriangular ht
  · have hk := hM i k
    rwa [Fintype.card_fin] at hk

theorem aux_le_lem_68 {s r g θ' k : ℕ} (hg : s + r ≤ g) (hk : θ' + 1 ≤ k) :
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

end AuxNs650

open AuxNs650 in
theorem aux_lem_30368 : AuxNs650 := by
  intro hL lin aux_sym_3081 p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f hC hΓ hk _ hB
      I hI aux_sym_8921
  obtain ⟨-, -, -, -, hσ, -⟩ := hC.aux_sym_9480
  obtain ⟨-, huv, hU⟩ := hC.units
  obtain ⟨-, -, hE⟩ := hC.elements
  obtain ⟨-, h_step_34073⟩ := hC.aux_sym_1605
  obtain ⟨-, -, h_step_17731⟩ := h_step_34073 f
  obtain ⟨-, aux_sym_6647, hfr, -⟩ := h_step_17731 j
  obtain ⟨⟨-, u', huu', -⟩, ⟨aux_sym_6589, v', hvv', hv'⟩⟩ := huv (P.shape f).real
  have h_step_293 : wittDef_17 p m K w g v' := ⟨hv', _, by rw [mul_comm]; exact hvv', aux_sym_6589⟩
  have hu : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 :=
    Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ huu')
  obtain ⟨a, ha⟩ : ∃ a : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S),
      ∀ i k, a i k = z.b j f (i, k) * v' ^ P.σ j k := ⟨fun i k => _, fun _ _ => rfl⟩
  have hb : ∀ q, AuxNs1362 p K (m + 1) w g (z.b j f q) := fun q => hE (some j) f (Sum.inr (some q))
  have h_step_26873 : ∀ i k, AuxNs1362 p K (m + 1) w (g + g * g : ℕ) (a i k) := fun i k => by
    rw [ha]
    exact of_witt_lem_48 hL w (by exact_mod_cast Nat.add_le_add_left
                                        (Nat.mul_le_mul_right g ((hσ j).2 k)) g)
      (of_witt_lem_25 hL w (hb (i, k)) (of_witt_lem_43 hL w hv' (P.σ j k)))
  have hdiag : ∀ i, wittDef_17 p m K w (g + g * g) (a i i) := fun i => by
    rw [ha]
    exact of_witt_lem_6 hL w (Nat.add_le_add_left (Nat.mul_le_mul_right g ((hσ j).2 i)) g)
      (of_witt_lem_28 hL w ((hU j).2 f i) (of_witt_lem_37 hL w h_step_293 (P.σ j i)))
  have h_step_35581 : a.BlockTriangular id := fun i k hki => by
    rw [ha, aux_sym_6647 (i, k) hki, zero_mul]
  obtain ⟨M, haM, h_step_13727, hM⟩ := witt_matrix_eq_lem_2 hL w a h_step_35581 h_step_26873 hdiag
  have h_step_18722 : ∀ n : ℕ, z.v (P.shape f).real ^ n * v' ^ n = 1 := fun n => by
    rw [← mul_pow, hvv', one_pow]
  have hcol : P.aux_sym_900 z j = P.aux_sym_7565 z j f * a := by
    refine Matrix.ext fun l k => ?_
    simp only [aux_sym_3711.aux_sym_900, aux_sym_3711.aux_sym_7565, Matrix.mul_apply, ha]
    calc z.x l * P.aux_sym_288 z j l k = z.x l * Ring.inverse (z.u (P.shape f).real) * v' ^ P.σ j k *
          (z.u (P.shape f).real * z.v (P.shape f).real ^ P.σ j k * P.aux_sym_288 z j l k) := by
          linear_combination (-(z.x l * P.aux_sym_288 z j l k *
              (z.v (P.shape f).real ^ P.σ j k * v' ^ P.σ j k))) * hu -
            z.x l * P.aux_sym_288 z j l k * h_step_18722 (P.σ j k)
      _ = _ := by
          rw [hfr l k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          linear_combination (z.x l * v' ^ P.σ j k * z.b j f (i, k) * z.y j f (some l, i)) * hu
  have h_step_206 : P.aux_sym_7565 z j f = P.aux_sym_900 z j * M := by
    rw [hcol, Matrix.mul_assoc, haM, Matrix.mul_one]
  have hA : (Finset.univ.filter fun i : Fin (s + r) => (i : ℕ) < j)ᶜ =
      Finset.univ.filter fun i : Fin (s + r) => (j : ℕ) ≤ i := by
    ext i
    simp [not_lt]
  have key := aux_sym_3081 hL lin p m Γ (θ' + 1) ((s + r) * (g + g * g) + (s + r) * (g + g * g))
    ((s + r - j) * T * p ^ m - P.y j * p ^ m) K S _ _ η Q z.x (P.aux_sym_900 z j) M
    (Finset.univ.filter fun i : Fin (s + r) => (i : ℕ) < j) w 𝔅 hΓ hM
    (fun i k hi hk => h_step_13727 (show k < i by simp at hi hk; exact Fin.lt_def.2 (by omega)))
    (fun I hI hd => hB I hI (by rw [hA] at hd; exact Nat.lt_sub_iff_add_lt.1 hd))
    I hI (by rw [hA]; exact Nat.lt_sub_iff_add_lt.2 aux_sym_8921)
  rw [h_step_206]
  have hsize := hC.size
  have hpos : 0 < (g + 1) ^ 3 := by positivity
  refine mul_le_mul' le_rfl (aux_lem_8859 hL w ?_) key
  exact_mod_cast aux_le_lem_68 (s := s) (r := r) (by omega) (by omega)

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

namespace AuxNs1417

theorem sum_eq_lem_609 {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : aux_sym_87 dep) :
    ∑ l, aux_sym_8248 p b l = Finsupp.weight (fun v : aux_sym_384 dep => p ^ v.1.2) b := by
  simp only [aux_sym_8248, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem finsupp_le_lem_5 {p m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 1 ≤ Γ) (I : aux_sym_87 fun _ : κ => m + 1) :
    Finsupp.weight (fun v : aux_sym_384 (fun _ : κ => m + 1) => p ^ v.1.2) I ≤ index p m Γ I := by
  simp only [index, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
  have aux_sym_6589 : v.1.2 < m + 1 := v.2
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem sum_prod_mem_lem {K S σ : Type} [Field K] [CommRing S] [Algebra K S] (J : ℝ → Submodule K S)
    (h1 : (1 : S) ∈ J 0) (hmul : ∀ a b (y z : S), y ∈ J a → z ∈ J b → y * z ∈ J (a + b))
    (f : σ → S) (r : σ → ℝ) (hf : ∀ v, f v ∈ J (r v)) (b : σ →₀ ℕ) :
    b.prod (fun v e => f v ^ e) ∈ J (∑ v ∈ b.support, (b v : ℝ) * r v) := by
  classical
  have aux_sym_5406 : ∀ v (e : ℕ), f v ^ e ∈ J (e * r v) := by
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
  | insert v s aux_sym_6589 ih =>
    rw [Finset.prod_insert aux_sym_6589, Finset.sum_insert aux_sym_6589]
    exact hmul _ _ _ _ (aux_sym_5406 v (b v)) ih

end AuxNs1417

open AuxNs1417 in
theorem aux_decl_500 : AuxNs1417 := by
  intro aux_sym_9614 h_step_15425 p hp m Γ θ c d K S ι κ η _ _ _ _ _ _ Q x ν a A w 𝔅 hΓ ha hA hB I hI hd
  obtain ⟨M, hM, hM'⟩ := h_step_15425 p m Γ K κ κ (by omega)
  obtain ⟨hmono, h1, hmul, -, -, -, -, -⟩ := aux_sym_9614 p K (m + 1) η S w
  rw [(hM' S a I).1 ι x ν Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  set f : aux_sym_384 (fun _ : κ × κ => m + 1) → S :=
    fun v => (a v.1.1.1 v.1.1.2).coeff v.1.2 with hf
  have aux_sym_398 : ∀ P, ev K (fun _ : κ × κ => m + 1) (fun q => a q.1 q.2) P = aeval f P := fun _ => rfl
  rw [aux_sym_398, (M I' I).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [aeval_monomial]
  by_cases h_step_21078 : ∃ v ∈ b.support, v.1.1.1 ∉ A ∧ v.1.1.2 ∈ A
  · obtain ⟨v, aux_sym_6589, hi, hk⟩ := h_step_21078
    have hz : b.prod (fun v e => f v ^ e) = 0 := by
      refine Finset.prod_eq_zero aux_sym_6589 ?_
      simp [f, hA _ _ hi hk, Finsupp.mem_support_iff.mp aux_sym_6589]
    simp [hz]
  push Not at h_step_21078
  obtain ⟨aux_sym_10077, hcol, hidx⟩ := hM I' I b hb
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have aux_sym_6647 : ∀ i k, i ∉ A → k ∈ A → aux_sym_8248 p b (i, k) = 0 := by
    intro i k hi hk
    simp only [aux_sym_8248, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    refine Finset.sum_eq_zero fun v aux_sym_6589 => ?_
    split_ifs with h
    · exact absurd (h ▸ hk) (h_step_21078 v aux_sym_6589 (h ▸ hi))
    · simp
  have h_step_39649 : Finsupp.weight (fun v : aux_sym_384 (fun _ : κ × κ => m + 1) => p ^ v.1.2) b
      = Finsupp.weight (fun v : aux_sym_384 (fun _ : κ => m + 1) => p ^ v.1.2) I := by
    rw [← sum_eq_lem_609, ← sum_eq_lem_609, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => hcol k
  have h_step_39144 := finsupp_le_lem_5 (p := p) (m := m) (Γ := Γ) (by omega) I
  refine Submodule.mul_mem_mul (hB I' (by omega) ?_) ?_
  · calc ∑ i ∈ Aᶜ, aux_sym_8248 p I' i = ∑ i ∈ Aᶜ, ∑ k ∈ Aᶜ, aux_sym_8248 p b (i, k) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← aux_sym_10077 i, ← Finset.sum_add_sum_compl A,
            Finset.sum_eq_zero fun k hk => aux_sym_6647 i k (Finset.mem_compl.mp hi) hk, zero_add]
      _ ≤ ∑ i, ∑ k ∈ Aᶜ, aux_sym_8248 p b (i, k) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = ∑ k ∈ Aᶜ, aux_sym_8248 p I k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => hcol k
      _ < d := hd
  · rw [← Algebra.smul_def]
    refine Submodule.smul_mem _ _ ?_
    have aux_sym_8200 := sum_prod_mem_lem (submoduleDef_114 p K (m + 1) w) h1 hmul f
      (fun v => (c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1)) (fun v => ha _ _ _ v.2) b
    refine hmono ?_ aux_sym_8200
    have hsum : ∑ v ∈ b.support, (b v : ℝ) * ((c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1))
        = c * (Finsupp.weight (fun v : aux_sym_384 (fun _ : κ × κ => m + 1) => p ^ v.1.2) b : ℕ) /
            p ^ m := by
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
      push_cast
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [pow_succ, pow_succ]
      field_simp
    have hle : (Finsupp.weight (fun v : aux_sym_384 (fun _ : κ × κ => m + 1) => p ^ v.1.2) b : ℝ) ≤
        θ * p ^ m := by
      exact_mod_cast (by omega : Finsupp.weight
                           (fun v : aux_sym_384 (fun _ : κ × κ => m + 1) => p ^ v.1.2) b ≤ θ * p ^ m)
    rw [hsum, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
    push_cast
    linarith

end aux_sym_5167.AuxNs1036

end
