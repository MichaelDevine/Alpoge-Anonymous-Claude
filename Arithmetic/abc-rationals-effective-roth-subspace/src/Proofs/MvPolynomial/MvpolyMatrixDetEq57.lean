import Proofs.NumberField.NumberFieldPlaceMvpoly121

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs4048
open aux_sym_5167 MvPolynomial aux_sym_5167.V aux_sym_9190.AuxNs896 aux_sym_5167.V.aux_sym_7037

namespace AuxNs3470

section Algebra
variable {γ ι S : Type} [CommRing S]

lemma eval_eq_of_mvpoly_lem_25 (c : γ → S) (x : ι → S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aux_sym_416 c x P = eval x (AuxNs3157.AuxNs47.subst c P) := by
  simp only [AuxNs3157.AuxNs47.subst]
  induction P using MvPolynomial.induction_on with
  | C a => simp [aux_sym_416]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    rw [map_mul, hp, map_mul, map_mul]
    cases n <;> simp [aux_sym_416]

lemma mvpoly_eval_eq_lem_32 (c : γ → S) (x : ι → S) (l : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aux_sym_416 c x (pderiv (Sum.inr l) P) = eval x (pderiv l (AuxNs3157.AuxNs47.subst c
        P)) := by
  simp only [AuxNs3157.AuxNs47.subst]
  induction P using MvPolynomial.induction_on with
  | C a => simp [aux_sym_416]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    have e1 := eval_eq_of_mvpoly_lem_25 c x p
    simp only [AuxNs3157.AuxNs47.subst] at e1
    rw [pderiv_mul, map_mul, pderiv_mul, map_add, map_add, map_mul, map_mul, map_mul, hp, e1]
    cases n with
    | inl k => simp [aux_sym_416]
    | inr j =>
      by_cases h : j = l
      · subst h; simp [aux_sym_416]
      · simp [aux_sym_416, h]

lemma aux_le_lem_8643 {ι : Type} [Fintype ι] {D : ℕ} (P : MvPolynomial ι ℤ)
    (h : P.totalDegree ≤ D) :
    P.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ m ∈ P.support, ∀ v, m v < D + 1 := by
    intro m hm v
    have h1 := le_totalDegree hm
    have h2 : m v ≤ m.sum fun _ e => e := by
      show m v ≤ ∑ v ∈ m.support, m v
      by_cases aux_sym_6589 : v ∈ m.support
      · exact Finset.single_le_sum (f := fun v => m v) (fun _ _ => Nat.zero_le _) aux_sym_6589
      · simp [Finsupp.notMem_support_iff.mp aux_sym_6589]
    omega
  calc P.support.card = Fintype.card P.support := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (ι → Fin (D + 1)) := Fintype.card_le_of_injective
        (fun m v => ⟨(m : ι →₀ ℕ) v, key m m.2 v⟩) (by
          intro m m' h
          apply Subtype.ext
          ext v
          simpa using congrArg Fin.val (congrFun h v))
    _ = (D + 1) ^ Fintype.card ι := by simp

lemma card_coeff_le_of_finset_lem_2 {α τ : Type} (t : Finset α) (e : α → τ →₀ ℕ) :
    ∑ a ∈ (∑ j ∈ t, monomial (e j) (1 : ℤ)).support,
        ((∑ j ∈ t, monomial (e j) (1 : ℤ)).coeff a).natAbs
      ≤ t.card := by
  classical
  have hc : ∀ a, (∑ j ∈ t, monomial (e j) (1 : ℤ)).coeff a = ((t.filter (e · = a)).card : ℤ) := by
    intro a
    simp [coeff_monomial, Finset.sum_boole]
  have hsub : (∑ j ∈ t, monomial (e j) (1 : ℤ)).support ⊆ t.image e := by
    intro a ha
    rw [mem_support_iff, hc] at ha
    have aux_sym_8036 : (t.filter (e · = a)).Nonempty := Finset.card_ne_zero.mp (by exact_mod_cast ha)
    obtain ⟨j, hj⟩ := aux_sym_8036
    rw [Finset.mem_filter] at hj
    exact Finset.mem_image.mpr ⟨j, hj.1, hj.2⟩
  calc _ ≤ ∑ a ∈ t.image e, ((∑ j ∈ t, monomial (e j) (1 : ℤ)).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset hsub
    _ = ∑ a ∈ t.image e, (t.filter (e · = a)).card := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hc]; simp
    _ = t.card := (Finset.card_eq_sum_card_image e t).symm

end Algebra

section Locus
variable {s r : ℕ} (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ)

abbrev auxDef_256 := Σ i : Fin r, (ρ i).support

def aux_sym_7162 (i : Fin r) : MvPolynomial (auxDef_256 ρ ⊕ Fin s ⊕ Fin r) ℤ :=
  ∑ m ∈ (ρ i).support.attach, X (Sum.inl ⟨i, m⟩) * rename Sum.inr
      (monomial (m : Fin s ⊕ Fin r →₀ ℕ) 1)

def aux_decl_325 (k : auxDef_256 ρ) : ℚ := (ρ k.1).coeff k.2

def aux_sym_2671 : AuxNs455 (Fin s) r where
  γ := auxDef_256 ρ
  c := aux_decl_325 ρ
  s := s
  e := Function.Embedding.refl _
  R _ := 0
  ρ := aux_sym_7162 ρ

lemma aux_eq_lem_14365 (i : Fin r) :
    AuxNs3157.AuxNs47.subst (aux_decl_325 ρ) (aux_sym_7162 ρ i) = map (Int.castRingHom ℚ) (ρ i) := by
  conv_rhs => rw [as_sum (ρ i), map_sum, ← Finset.sum_attach (ρ i).support]
  rw [aux_sym_7162, AuxNs3157.AuxNs47.subst, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, aeval_X, aeval_rename, Sum.elim_comp_inr, Sum.elim_inl, aeval_monomial, map_monomial,
    monomial_eq (s := (m : Fin s ⊕ Fin r →₀ ℕ))]
  simp [aux_decl_325, Finsupp.prod]

lemma aeval_eq_lem_135 (x : Fin s ⊕ Fin r → ℚ) (i : Fin r) :
    aux_sym_416 (aux_sym_2671 ρ).c x ((aux_sym_2671 ρ).ρ i) = aeval x (ρ i) := by
  show aux_sym_416 (aux_decl_325 ρ) x (aux_sym_7162 ρ i) = _
  rw [eval_eq_of_mvpoly_lem_25, aux_eq_lem_14365, eval_map, aeval_def, algebraMap_int_eq]

lemma mvpoly_aeval_eq_lem_88 (x : Fin s ⊕ Fin r → ℚ) (i : Fin r) (l : Fin s ⊕ Fin r) :
    aux_sym_416 (aux_sym_2671 ρ).c x (pderiv (Sum.inr l) ((aux_sym_2671 ρ).ρ i)) = aeval x (pderiv l (ρ i)) :=
        by
  show aux_sym_416 (aux_decl_325 ρ) x (pderiv (Sum.inr l) (aux_sym_7162 ρ i)) = _
  rw [mvpoly_eval_eq_lem_32, aux_eq_lem_14365, pderiv_map, eval_map, aeval_def, algebraMap_int_eq]

lemma aeval_lem_74 (x : Fin s ⊕ Fin r → ℚ) :
    aeval x (aux_sym_343
        fun i => AuxNs3157.AuxNs47.subst (aux_sym_2671 ρ).c ((aux_sym_2671 ρ).ρ i)) =
            aeval x (aux_sym_343 ρ) := by
  show aeval x (aux_sym_343 fun i => AuxNs3157.AuxNs47.subst (aux_decl_325 ρ) (aux_sym_7162 ρ i)) = _
  simp_rw [aux_eq_lem_14365]
  have h : aux_sym_343 (fun i => map (Int.castRingHom ℚ) (ρ i)) =
      map (Int.castRingHom ℚ) (aux_sym_343 ρ) := by
    unfold aux_sym_343
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [pderiv_map]
  rw [h, ← algebraMap_int_eq, aeval_map_algebraMap]

lemma aux_lem_17448 (k : auxDef_256 ρ) (m : Fin s ⊕ Fin r →₀ ℕ) :
    (X (Sum.inl k) * rename Sum.inr (monomial m 1) : MvPolynomial (auxDef_256 ρ ⊕ Fin s ⊕ Fin r) ℤ) =
      monomial (Finsupp.single (Sum.inl k) 1 + m.mapDomain Sum.inr) 1 := by
  rw [rename_monomial, X, monomial_mul_monomial, one_mul]

lemma of_mvpoly_lem_147 (i : Fin r) {D : ℕ} (hD : (ρ i).totalDegree ≤ D) :
    (aux_sym_7162 ρ i).totalDegree ≤ D + 1 ∧
      ∑ a ∈ (aux_sym_7162 ρ i).support, ((aux_sym_7162 ρ i).coeff a).natAbs ≤ (ρ i).support.card := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ?_) 1
    rw [totalDegree_monomial _ one_ne_zero]
    exact (le_totalDegree m.2).trans hD
  · have h : aux_sym_7162 ρ i = ∑ m ∈ (ρ i).support.attach,
        monomial (Finsupp.single (Sum.inl ⟨i, m⟩) 1 + (m : Fin s ⊕ Fin r →₀ ℕ).mapDomain Sum.inr)
            (1 : ℤ) :=
      Finset.sum_congr rfl fun m _ => aux_lem_17448 ρ _ _
    rw [h]
    exact (card_coeff_le_of_finset_lem_2 _ _).trans (Finset.card_attach).le

end Locus

section Growth

lemma aux_le_lem_8039 (n : ℕ) : n ≤ 2 ^ 2 ^ n :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le)

lemma aux_lem_28060 {p q : ℕ} (h : p ≤ q) : 2 ^ 2 ^ p ≤ 2 ^ 2 ^ q :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

lemma aux_eq_lem_9961 (p : ℕ) : 2 ^ 2 ^ (p + 1) = 2 ^ 2 ^ p * 2 ^ 2 ^ p := by
  rw [pow_succ, pow_mul, sq]

lemma aux_lem_29836 {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x + y ≤
    2 ^ 2 ^ (p + 1) := by
  rw [aux_eq_lem_9961]
  have : 2 ≤ 2 ^ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ p := Nat.pow_le_pow_right two_pos Nat.one_le_two_pow
  nlinarith

lemma aux_lem_718 {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x * y ≤
    2 ^ 2 ^ (p + 1) := by
  rw [aux_eq_lem_9961]
  exact Nat.mul_le_mul hx hy

lemma aux_le_lem_607 {x e p q : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (he : e ≤ 2 ^ q) : x ^ e ≤ 2 ^ 2 ^ (p + q) := by
  calc x ^ e ≤ (2 ^ 2 ^ p) ^ e := Nat.pow_le_pow_left hx e
    _ ≤ (2 ^ 2 ^ p) ^ 2 ^ q := Nat.pow_le_pow_right (by positivity) he
    _ = 2 ^ 2 ^ (p + q) := by rw [← pow_mul, ← pow_add]

lemma aux_sym_10469 (L K l : ℕ) :
    2 ^ (l + 1) + (K * (2 ^ 2 ^ L + 1) ^ K + (2 ^ 2 ^ L + 1)) + 2 ≤ 2 ^ 2 ^ (L + K + l + 5) := by
  have one : ∀ p, 1 ≤ 2 ^ 2 ^ p := fun p => Nat.one_le_two_pow
  have hD : 2 ^ 2 ^ L + 1 ≤ 2 ^ 2 ^ (L + 1) := aux_lem_29836 le_rfl (one L)
  have h_step_41128 : (2 ^ 2 ^ L + 1) ^ K ≤ 2 ^ 2 ^ (L + 1 + K) := aux_le_lem_607 hD (Nat.lt_two_pow_self).le
  have hK : K ≤ 2 ^ 2 ^ (L + 1 + K) := (aux_le_lem_8039 K).trans (aux_lem_28060 (by omega))
  have h1 : K * (2 ^ 2 ^ L + 1) ^ K ≤ 2 ^ 2 ^ (L + 1 + K + 1) := aux_lem_718 hK h_step_41128
  have h2 : 2 ^ 2 ^ L + 1 ≤ 2 ^ 2 ^ (L + 1 + K + 1) := hD.trans (aux_lem_28060 (by omega))
  have hg := (aux_lem_29836 h1 h2).trans (aux_lem_28060 (p := L + 1 + K + 1 + 1) (q := L + K + l + 3)
      (by omega))
  have ha : 2 ^ (l + 1) ≤ 2 ^ 2 ^ (L + K + l + 3) :=
    (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le).trans (aux_lem_28060 (by omega))
  have h_step_30175 := aux_lem_29836 ha hg
  have htwo : 2 ≤ 2 ^ 2 ^ (L + K + l + 3 + 1) := (aux_le_lem_8039 2).trans (aux_lem_28060 (by omega))
  exact aux_lem_29836 h_step_30175 htwo

lemma aux_sym_3857 (h_step_19720 : auxDef_8382) (l g Z : ℕ) (aux_sym_5944 : 2 ^ (l + 1) + g + 2 ≤ 2 ^ 2 ^ Z) :
    (aux_sym_6031 (2 ^ (l + 1)))^[9 ^ 8] g ≤ 2 ^ 2 ^ (Z + (l + 5) * (2 * 9 ^ 8)) := by
  refine ((h_step_19720 _).2.1 _ g).trans (aux_le_lem_607 aux_sym_5944 ?_)
  rw [pow_mul (2 : ℕ) (l + 5)]
  refine Nat.pow_le_pow_left ?_ _
  have : 1 ≤ 2 ^ (l + 1) := Nat.one_le_two_pow
  have h : 2 ^ (l + 5) = 16 * 2 ^ (l + 1) := by
    rw [show l + 5 = (l + 1) + 4 by omega, pow_add]; ring
  omega

lemma aux_lem_33159 (K k L : ℕ) (hk : 0 < k) :
    let l := 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1)
    L + K + l + 5 + (l + 5) * (2 * 9 ^ 8) + 2 ≤ auxDef_4408 K k L := by
  intro l
  set P := k * (K + 1) ^ 3 * (L + 1) with hP
  have hP1 : 1 ≤ P := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hLP : L ≤ P := by
    have : 1 ≤ k * (K + 1) ^ 3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have hKP : K ≤ P := by
    have h1 : K + 1 ≤ (K + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h2 : (K + 1) ^ 3 ≤ P := by
      rw [hP]
      exact (Nat.le_mul_of_pos_left _ hk).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos L))
    omega
  have hy : 2 * L + 4 * K + 40 + K + 1 ≤ 41 * ((K + 1) * (L + 1)) := by nlinarith
  have hl : l ≤ 4100 * P := by
    calc l ≤ 100 * k * (K + 1) ^ 2 * (41 * ((K + 1) * (L + 1))) := Nat.mul_le_mul_left _ hy
      _ = 4100 * P := by rw [hP]; ring
  have hN : auxDef_4408 K k L = 10 ^ 12 * P := by rw [auxDef_4408, hP]; ring
  rw [hN]
  norm_num
  omega

lemma aux_le_lem_8524 (m E s K g D B : ℕ) (hE : 1 ≤ E) (h_step_5022 : g ≤ E) (hD : D ≤ g) (hs : s ≤ K)
    (hB : (K + 3) * E ^ 2 ≤ B) : (m * (E + 1) ^ s + 2) ^ E * (2 + g * D) ≤ (m + 2) ^ B := by
  have hu : 2 ≤ m + 2 := by omega
  have h1 : 1 ≤ (E + 1) ^ s := Nat.one_le_pow _ _ (by omega)
  have aux_sym_2947 : E + 1 ≤ (m + 2) ^ E :=
    Nat.succ_le_of_lt ((Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hu E))
  have hbase : m * (E + 1) ^ s + 2 ≤ (m + 2) ^ (1 + E * s) := by
    calc m * (E + 1) ^ s + 2 ≤ (m + 2) * (E + 1) ^ s := by nlinarith
      _ ≤ (m + 2) * ((m + 2) ^ E) ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left aux_sym_2947 s)
      _ = (m + 2) ^ (1 + E * s) := by rw [← pow_mul, pow_add, pow_one]
  have h_step_234 : 2 + g * D ≤ (m + 2) ^ (E * E + 1) := by
    have : g * D ≤ E * E := Nat.mul_le_mul h_step_5022 (hD.trans h_step_5022)
    have h2 : E * E + 1 < 2 ^ (E * E + 1) := Nat.lt_two_pow_self
    have h3 : 2 ^ (E * E + 1) ≤ (m + 2) ^ (E * E + 1) := Nat.pow_le_pow_left hu _
    omega
  have aux_sym_4200 : (1 + E * s) * E + (E * E + 1) ≤ B := by
    have : E ≤ E * E := Nat.le_mul_self E
    have : E * s * E ≤ K * (E * E) := by nlinarith
    nlinarith
  calc (m * (E + 1) ^ s + 2) ^ E * (2 + g * D)
      ≤ ((m + 2) ^ (1 + E * s)) ^ E * (m + 2) ^ (E * E + 1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hbase E) h_step_234
    _ = (m + 2) ^ ((1 + E * s) * E + (E * E + 1)) := by rw [← pow_mul, ← pow_add]
    _ ≤ (m + 2) ^ B := Nat.pow_le_pow_right (by omega) aux_sym_4200

lemma aux_le_lem_4481 (K k L : ℕ) (h_step_22207 : k ≤ 2 ^ L) :
    (K + 1) * (2 * (100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1)) + 2 ^ L + 10 * K + 20) ≤
      2 ^ (2 * L + 4 * K + 40) := by
  have h2 : 2 ^ (2 * L + 4 * K + 40) = 2 ^ 40 *
      (2 ^ L * 2 ^ L * (2 ^ K * 2 ^ K * (2 ^ K * 2 ^ K))) := by ring
  set A := 2 ^ L with hA
  set B := 2 ^ K with hB
  have hA1 : L + 1 ≤ A := Nat.lt_two_pow_self
  have hB1 : K + 1 ≤ B := Nat.lt_two_pow_self
  rw [h2]
  have hy : 2 * L + 4 * K + 40 + K + 1 ≤ 41 * (A * B) := by nlinarith
  have aux_sym_969 : (K + 1) ^ 2 ≤ B * B := by nlinarith
  have step : 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1) ≤
      100 * A * (B * B) * (41 * (A * B)) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h_step_22207) aux_sym_969) hy
  have h_step_41736 : A + 10 * K + 20 ≤ 31 * (A * B) := by nlinarith
  calc (K + 1) * (2 * (100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1)) + A + 10 * K + 20)
      ≤ B * (2 * (100 * A * (B * B) * (41 * (A * B))) + 31 * (A * B)) := by
        apply Nat.mul_le_mul hB1; omega
    _ ≤ 2 ^ 40 * (A * A * (B * B * (B * B))) := by
        have : 1 ≤ A := by omega
        have : 1 ≤ B := by omega
        have : A * B ≤ A * A * (B * B * B) := by
          have : 1 ≤ A * (B * B) := Nat.one_le_iff_ne_zero.mpr (by positivity)
          nlinarith
        nlinarith

end Growth

section AuxNs5739
variable {s r : ℕ} (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ)

lemma mvpoly_le_of_ring_hom_lem_4 {σ : Type} (f : ℤ →+* ℚ) (P : MvPolynomial σ ℤ) :
    (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset f P)

lemma aux_le_lem_4174 (n : ℤ) {B : ℕ} (hB : 1 ≤ B) (hn : n.natAbs ≤ B) : aux_sym_4157.ht (n : ℚ) ≤
    Real.log B := by
  rw [aux_sym_4157.ht, Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max,
    Rat.num_intCast, Rat.den_intCast]
  have h0 : (0 : ℝ) < (max n.natAbs 1 : ℕ) := by exact_mod_cast lt_max_of_lt_right one_pos
  exact Real.log_le_log h0 (by exact_mod_cast max_le hn hB)

lemma card_le_of_mvpoly_lem_15 {D K : ℕ} (hD : ∀ i, (ρ i).totalDegree ≤ D) (hK : s + r ≤ K) :
    Fintype.card (auxDef_256 ρ) ≤ K * (D + 1) ^ K := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe]
  calc ∑ i, (ρ i).support.card ≤ ∑ _i : Fin r, (D + 1) ^ K := Finset.sum_le_sum fun i _ =>
        (aux_le_lem_8643 _ (hD i)).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
          (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hK))
    _ = r * (D + 1) ^ K := by simp
    _ ≤ K * (D + 1) ^ K := Nat.mul_le_mul_right _ (by omega)

lemma aux_sym_33 {X D : ℕ} (hX : 2 ≤ X) (hρ : ∀ i, aux_sym_8528.aux_sym_270 X D (ρ i)) :
    (aux_sym_2671 ρ).aux_decl_136 ≤ 1 + Fintype.card (auxDef_256 ρ) * (D * Real.log X) := by
  show 1 + ∑ k : auxDef_256 ρ, aux_sym_4157.ht (aux_decl_325 ρ k) ≤ _
  have h : ∀ k : auxDef_256 ρ, aux_sym_4157.ht (aux_decl_325 ρ k) ≤ D * Real.log X := by
    intro k
    have hn : ((ρ k.1).coeff k.2).natAbs ≤ X ^ D :=
      (Finset.single_le_sum (f := fun a => ((ρ k.1).coeff a).natAbs)
          (fun _ _ => Nat.zero_le _) k.2.2).trans
        (hρ k.1).2
    have h1 := aux_le_lem_4174 ((ρ k.1).coeff k.2) (Nat.one_le_pow _ _ (by omega)) hn
    rwa [Nat.cast_pow, Real.log_pow] at h1
  have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h k
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  linarith

lemma of_mvpoly_lem_73 {D K : ℕ} (hr : 0 < r) (hD : ∀ i, (ρ i).totalDegree ≤ D) (hK : s + r ≤ K) :
    (aux_sym_2671 ρ).AuxNs32 (K * (D + 1) ^ K + (D + 1)) := by
  refine ⟨(card_le_of_mvpoly_lem_15 ρ hD hK).trans (Nat.le_add_right _ _), fun _ => ?_, fun i => ?_⟩
  · show aux_sym_388 _ (0 : MvPolynomial (auxDef_256 ρ ⊕ Fin s) ℤ)
    exact ⟨by simp, by simp⟩
  · show aux_sym_388 _ (aux_sym_7162 ρ i)
    obtain ⟨h1, h2⟩ := of_mvpoly_lem_147 ρ i (hD i)
    refine ⟨h1.trans (Nat.le_add_left _ _), h2.trans ?_⟩
    have hc : (ρ i).support.card ≤ (D + 1) ^ K := (aux_le_lem_8643 _ (hD i)).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _)
          (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hK))
    have hK1 : (D + 1) ^ K ≤ K * (D + 1) ^ K := Nat.le_mul_of_pos_left _ (by omega)
    exact hc.trans (hK1.trans ((Nat.le_add_right _ _).trans (Nat.lt_two_pow_self).le))

lemma of_matrix_aeval_lem (x : Fin s ⊕ Fin r → ℚ) (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ) (hx : ∀ l, x l ≠ 0)
    (aux_sym_6647 : ∀ i, aeval x (ρ i) = 0) (h_step_4656 : aeval x (aux_sym_343 ρ) ≠ 0) (htan : AuxNs410 ρ x V) :
    (aux_sym_2671 ρ).aux_sym_6738 x V V where
  ne_zero := hx
  zero i := by rw [aeval_eq_lem_135]; exact aux_sym_6647 i
  aeval_fld_4 := by rw [aeval_lem_74]; exact h_step_4656
  etale := ⟨fun i hi => (hi (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)).elim,
    fun v aux_sym_6589 _ => funext fun l => aux_sym_6589 l (Finset.mem_map.mpr ⟨l, Finset.mem_univ _, rfl⟩)⟩
  dual := htan.1
  tangent a := by
    unfold AuxNs455.auxDef_10386
    intro i
    simp only [mvpoly_aeval_eq_lem_88]
    exact htan.2 a i
  aux_sym_1516 a j := htan.1 a j
  aux_sym_8078 a := by
    refine ⟨?_, fun i hi => (hi (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)).elim⟩
    unfold AuxNs455.auxDef_10386
    intro i
    simp only [mvpoly_aeval_eq_lem_88]
    exact htan.2 a i

lemma of_matrix_lem_272 (x : Fin s ⊕ Fin r → ℚ) (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ)
    (htan : AuxNs410 ρ x V)
    (g : ℕ) : (aux_sym_2671 ρ).matrixCardDef_9 x V g 0 := by
  refine ⟨Empty, inferInstance, Empty.elim, 0, 0, by simp, fun k => k.elim, Nat.zero_le _, fun b =>
      b.elim0, ?_⟩
  refine ⟨fun b => b.elim0, fun z => ⟨z, 0, fun i => ?_⟩, 1, 1, one_pos, one_pos, by simp, fun _ =>
      ⟨Sum.inl, ?_,
    fun b => b.elim0⟩⟩
  · have hd := htan.1
    simp only [Matrix.vecMul, dotProduct, Pi.add_apply, Matrix.zero_vecMul, Pi.zero_apply, add_zero]
    show z i = ∑ a : Fin s, z a * V a (Sum.inl i)
    simp [hd]
  · have h : V.submatrix id Sum.inl = 1 := by
      ext a b
      simp [htan.1, Matrix.one_apply]
    show (V.submatrix id Sum.inl).det ≠ 0
    rw [h, Matrix.det_one]
    exact one_ne_zero

end AuxNs5739

end AuxNs3470

open AuxNs3470 in
theorem aux_lem_1873 : AuxNs3470 := by
  intro h_step_19720 hint hgate K k L m hk h_step_22207 s r X ρ x V J hs hr hK hX hρ h_step_4656 hx htan aux_sym_5952 hsum h_step_9445
  have hD : ∀ i, (ρ i).totalDegree ≤ 2 ^ 2 ^ L := fun i => (hρ i).1.1
  obtain ⟨l, hl⟩ : ∃ l, l = 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = K * (2 ^ 2 ^ L + 1) ^ K + (2 ^ 2 ^ L + 1) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ, G = (aux_sym_6031 (2 ^ (l + 1)))^[9 ^ 8] := ⟨_, rfl⟩
  have hgate' : mvpolyCardSumDef (2 ^ (l + 1)) G := hG ▸ hgate _
  obtain ⟨W, hW⟩ : ∃ W, W = L + K + l + 5 + (l + 5) * (2 * 9 ^ 8) := ⟨_, rfl⟩
  have h_step_5022 : g ≤ G g := by
    have aux_sym_8526 : id ≤ aux_sym_6031 (2 ^ (l + 1)) := fun b => by
      show b ≤ aux_sym_6031 _ b
      unfold aux_sym_6031
      exact le_trans ((Nat.le_add_left b (2 ^ (l + 1))).trans (Nat.le_add_right _ 2))
          (Nat.le_self_pow (by positivity) _)
    rw [hG]
    exact Function.id_le_iterate_of_id_le aux_sym_8526 _ g
  have h_step_29637 : G g ≤ 2 ^ 2 ^ W := by
    rw [hG, hW]
    exact aux_sym_3857 h_step_19720 l g _ (hg ▸ aux_sym_10469 L K l)
  have h_step_31419 : W + 2 ≤ auxDef_4408 K k L := by
    subst hl hW
    exact aux_lem_33159 K k L hk
  have hKW : K + 3 ≤ W + 1 := by rw [hW]; omega
  clear hG hgate hW
  obtain ⟨E, hE⟩ : ∃ E, E = G g := ⟨_, rfl⟩
  rw [← hE] at h_step_5022 h_step_29637
  have h_step_5815 : 2 ^ 2 ^ L ≤ g := by rw [hg]; exact (Nat.le_succ _).trans (Nat.le_add_left _ _)
  have aux_sym_4735 : 1 ≤ E := Nat.one_le_two_pow.trans (h_step_5815.trans h_step_5022)
  have hB : (K + 3) * E ^ 2 ≤ 2 ^ 2 ^ auxDef_4408 K k L := by
    have aux_sym_2947 : E ^ 2 ≤ 2 ^ 2 ^ (W + 1) := by
      rw [sq]
      exact aux_lem_718 h_step_29637 h_step_29637
    have h_step_2971 : K + 3 ≤ 2 ^ 2 ^ (W + 1) := (aux_le_lem_8039 _).trans (aux_lem_28060 hKW)
    exact (aux_lem_718 h_step_2971 aux_sym_2947).trans (aux_lem_28060 (by omega))
  have aux_sym_1276 := aux_le_lem_8524 m E s K g (2 ^ 2 ^ L) _ aux_sym_4735 h_step_5022 h_step_5815 (by omega) hB
  have h_step_11388 : 1 ≤ 2 * Real.log X := by
    have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
    have := Real.log_two_gt_d9
    linarith
  have h_step_46413 : 0 ≤ Real.log X := by linarith
  have aux_sym_4786 : (0 : ℝ) ≤ ((m + 2) ^ 2 ^ 2 ^ auxDef_4408 K k L : ℕ) * Real.log X :=
    mul_nonneg (Nat.cast_nonneg _) h_step_46413
  have h_step_35628 : 0 ≤ J := aux_sym_4786.trans aux_sym_5952
  have h_step_13691 : (aux_sym_2671 ρ).aux_decl_136 + 0 ≤ ((2 + g * 2 ^ 2 ^ L : ℕ) : ℝ) * Real.log X := by
    have hh := aux_sym_33 ρ hX fun i => hρ i |>.1
    have hcard : (Fintype.card (auxDef_256 ρ) : ℝ) ≤ g := by
      exact_mod_cast (card_le_of_mvpoly_lem_15 ρ hD hK).trans (by rw [hg]; exact Nat.le_add_right _ _)
    have hDX : (0 : ℝ) ≤ ((2 ^ 2 ^ L : ℕ) : ℝ) * Real.log X := mul_nonneg (Nat.cast_nonneg _) h_step_46413
    have := mul_le_mul_of_nonneg_right hcard hDX
    push_cast at hh this ⊢
    nlinarith
  have h_step_21458 : ((((m * (E + 1) ^ s : ℕ) : ℝ) + 2) ^ E * ((aux_sym_2671 ρ).aux_decl_136 + 0)) ≤ J := by
    calc ((((m * (E + 1) ^ s : ℕ) : ℝ) + 2) ^ E * ((aux_sym_2671 ρ).aux_decl_136 + 0))
        ≤ ((((m * (E + 1) ^ s : ℕ) : ℝ) + 2) ^ E *
            (((2 + g * 2 ^ 2 ^ L : ℕ) : ℝ) * Real.log X)) := by
          gcongr
      _ = (((m * (E + 1) ^ s + 2) ^ E * (2 + g * 2 ^ 2 ^ L) : ℕ) : ℝ) * Real.log X := by
        push_cast; ring
      _ ≤ (((m + 2) ^ 2 ^ 2 ^ auxDef_4408 K k L : ℕ) : ℝ) * Real.log X :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr aux_sym_1276) h_step_46413
      _ ≤ J := aux_sym_5952
  have hrel : mvpolyDef_267 E (J / (((m * (E + 1) ^ s : ℕ) : ℝ) + 1)) fun i => x (.inl i) := by
    have h := hgate'  (Fin s) r (aux_sym_2671 ρ) K k (2 ^ L) l (2 * L + 4 * K + 40) g
        (m * (E + 1) ^ s) x V V
      J 0 hr hs hk (by rw [Fintype.card_fin]; exact hK)
      (fun i => by
        show (AuxNs3157.AuxNs47.subst (AuxNs3470.aux_decl_325 ρ) (aux_sym_7162 ρ i)).totalDegree ≤ _
        rw [aux_eq_lem_14365]
        exact (mvpoly_le_of_ring_hom_lem_4 _ _).trans (hD i))
      (by rw [hl]; exact aux_le_lem_4481 K k L h_step_22207) hl.symm.le le_rfl (hg ▸ of_mvpoly_lem_73 ρ hr hD hK)
      (of_matrix_aeval_lem ρ x V hx (fun i => (hρ i).2) h_step_4656 htan) (of_matrix_lem_272 ρ x V htan g)
      (by rw [← hE]; exact h_step_21458) hsum h_step_9445
    rw [← hE] at h
    exact h
  obtain ⟨H, h_step_8519, ⟨aux_sym_8921, h_step_36023⟩, aux_sym_398⟩ := hint s E m J (fun i => x (.inl i)) h_step_35628 hrel
  have hκ : E ≤ 2 ^ 2 ^ auxDef_4408 K k L := by
    have : E ≤ (K + 3) * E ^ 2 := by nlinarith
    omega
  exact ⟨H, h_step_8519, ⟨aux_sym_8921.trans hκ, h_step_36023⟩, aux_sym_398⟩

end aux_sym_4781.aux_sym_9190.AuxNs4048
