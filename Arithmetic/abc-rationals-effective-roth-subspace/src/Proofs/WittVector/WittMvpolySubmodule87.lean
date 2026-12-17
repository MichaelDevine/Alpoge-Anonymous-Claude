import Proofs.WittVector.WittMvpolyMatrix64
import Proofs.WittVector.WittMvpolyFinrankLt
import Proofs.WittVector.WittMvpolyLinearMapEq
import Proofs.WittVector.WittMvpolyAlgHom5
import Foundations.WittVector.WittMvpolyPoly2

noncomputable section
namespace aux_sym_4781.AuxNs4098.AuxNs2724
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167

section AuxNs1889
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem witt_ring_hom_lem_16 {ι : Type} {dep : ι → ℕ} (Φ : aux_sym_6310.aux_sym_6440 (AuxStruct4 K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) (m : ℕ)
    (c : WittVector p K) : aux_sym_6310.aux_sym_3264 Φ 0 m (WittVector.map (C : K →+* AuxStruct4 K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem finset_lem_4 (m : ℕ) (l : ι) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
        (aux_sym_3790 p (fun _ : ι => m + 1) K l) :=
  (mem_of_finset_lem_39 (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).aux_lem_439 (by simp)

private theorem mem_of_finset_lem_59 {m : ℕ} {P : AuxStruct4 K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x)
    (hx : (x : ℝ) * p / (p : ℝ) ^ (m + 1) ≤ γ) :
    P ∈ submoduleDef_45 p (fun _ : ι => m + 1) K 1 γ := by
  have h := AuxNs2270.aux_mem_lem_2684 (p := p) (fun _ => le_rfl) hP
  simp only [AuxNs2270.finset_eq_lem_42] at h
  exact aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h a ha).trans hx

private theorem finset_mem_lem_19 {m l : ℕ} {P : AuxStruct4 K fun _ : ι => m + 1}
    (hP : P ∈ submoduleDef_45 p (fun _ : ι => m + 1) K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :
    P ∈ (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F (1 * (p : ℤ) ^ l) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.2 fun a ha => ?_
  rw [aux_sym_6310.finsupp_eq_lem_164, one_mul]
  have h1 := finsupp_eq_of_finset_lem_6 (p := p) (dep := fun _ : ι => m + 1) (n := m + 1)
      (fun _ => le_rfl) Finset.univ a
  simp only [AuxNs2270.finset_eq_lem_42] at h1
  have h2 : aux_sym_377 p 1 a ≤ (p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1) := aux_sym_6919.1 hP a ha
  have h4 : (Finsupp.weight (aux_sym_6278 p (m + 1) Finset.univ) a : ℝ) * p ≤ (p : ℝ) ^ l * p := by
    rw [h1, ← pow_succ]
    calc aux_sym_377 p 1 a * (p : ℝ) ^ (m + 1) ≤ (p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1) * (p :
          ℝ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (p : ℝ) ^ (l + 1) := div_mul_cancel₀ _ (by positivity)
  have h3 : (Finsupp.weight (aux_sym_6278 p (m + 1) Finset.univ) a : ℝ) ≤ (p : ℝ) ^ l :=
      le_of_mul_le_mul_right h4 hp
  exact_mod_cast h3

private theorem mem_of_finset_lem_105 {ι' : Type} [Fintype ι'] [DecidableEq ι'] {m : ℕ}
    (z : aux_sym_3628 p ι (AuxStruct4 K fun _ : ι' => m + 1)) (c : ℕ)
    (hz : ∀ l, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι' => m + 1) K (m + 1) Finset.univ) (c : ℤ) m (z l))
    {Q : AuxStruct4 K fun _ : ι => m + 1} {γ : ℝ} (hQ : Q ∈ submoduleDef_45 p (fun _ : ι => m + 1) K 1 γ) :
    ev K (fun _ : ι => m + 1) z Q ∈ submoduleDef_45 p (fun _ : ι' => m + 1) K 1 (c * γ) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hmem : ev K (fun _ : ι => m + 1) z Q ∈
      (auxDef_1737 p (fun _ : ι' => m + 1) K (m + 1) Finset.univ).F ((c : ℤ) * ⌊γ * (p : ℝ) ^ m⌋) := by
    show aeval (fun v : aux_sym_384 (fun _ : ι => m + 1) => (z v.1.1).coeff v.1.2) Q ∈ _
    refine aux_sym_6310.aux_sym_6440.aeval_of_mvpoly_alg_hom_lem _ AuxNs2270.aux_mono_lem_158 (fun c' => AuxNs2270.alg_hom_mem_lem_33 c')
      (fun v : aux_sym_384 (fun _ : ι => m + 1) => (c : ℤ) * (aux_sym_6278 p (m + 1) Finset.univ v : ℤ)) _ _ Q
      (fun v _ => ?_) (fun a ha => ?_)
    · have h := hz v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      have hw : (aux_sym_6278 p (m + 1) Finset.univ v : ℤ) = (p : ℤ) ^ v.1.2 := by simp [aux_sym_6278]
      rw [hw]
      exact h
    · have h1 := finsupp_eq_of_finset_lem_6 (p := p) (dep := fun _ : ι => m + 1) (n := m + 1)
          (fun _ => le_rfl) Finset.univ a
      simp only [AuxNs2270.finset_eq_lem_42] at h1
      have h2 : aux_sym_377 p 1 a ≤ γ := aux_sym_6919.1 hQ a ha
      have h3 : (Finsupp.weight (aux_sym_6278 p (m + 1) Finset.univ) a : ℝ) ≤ γ * (p : ℝ) ^ m := by
        have h4 : (Finsupp.weight (aux_sym_6278 p (m + 1) Finset.univ) a : ℝ) * p ≤ γ * (p : ℝ) ^ m * p := by
          rw [h1, mul_assoc, ← pow_succ]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
        exact le_of_mul_le_mul_right h4 hp
      have h5 : (Finsupp.weight (aux_sym_6278 p (m + 1) Finset.univ) a : ℤ) ≤ ⌊γ * (p : ℝ) ^ m⌋ :=
        Int.le_floor.2 (by exact_mod_cast h3)
      have aux_sym_10106 : Finsupp.weight (fun v : aux_sym_384 (fun _ : ι => m + 1) =>
          (c : ℤ) * (aux_sym_6278 p (m + 1) Finset.univ v : ℤ)) a =
          (c : ℤ) * (Finsupp.weight (aux_sym_6278 p (m + 1) Finset.univ) a : ℤ) := by
        simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Nat.cast_sum, mul_left_comm]
      rw [aux_sym_10106]
      exact mul_le_mul_of_nonneg_left h5 (by positivity)
  refine mem_of_finset_lem_59 hmem ?_
  have hf := Int.floor_le (γ * (p : ℝ) ^ m)
  push_cast
  calc (c : ℝ) * ⌊γ * (p : ℝ) ^ m⌋ * p / (p : ℝ) ^ (m + 1) ≤
        c * (γ * (p : ℝ) ^ m) * p / (p : ℝ) ^ (m + 1) := by
        gcongr
    _ = c * γ := by field_simp; ring

private theorem aux_mem_lem_241 {κ : Type} {dep : κ → ℕ} (b : aux_sym_87 dep) (x : K) :
    monomial b x ∈ submoduleDef_45 p dep K 1 (aux_sym_377 p 1 b) :=
  aux_sym_6919.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

omit [Fintype ι] [DecidableEq ι] in
private theorem sum_prod_mem_of_finset_lem_17 {m : ℕ} {κ : Type} (s : Finset κ) (f : κ → AuxStruct4 K fun _ : ι => m + 1)
    (e : κ → ℕ)
    (g : κ → ℝ) (hf : ∀ k ∈ s, f k ^ e k ∈ submoduleDef_45 p (fun _ : ι => m + 1) K 1 (g k)) :
    ∏ k ∈ s, f k ^ e k ∈ submoduleDef_45 p (fun _ : ι => m + 1) K 1 (∑ k ∈ s, g k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    refine aux_sym_6919.2 fun a ha => ?_
    have ha' : a ∈ (monomial (0 : aux_sym_87 fun _ : ι => m + 1) (1 : K)).support := ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
    exact le_of_eq (map_zero _)
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    exact aux_sym_3570 (hf k (Finset.mem_insert_self k s))
        (ih fun l hl => hf l (Finset.mem_insert_of_mem hl))
end AuxNs1889

section AuxStruct121
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

private def aux_sym_1010 (m : ℕ) (l : ι) : aux_sym_384 fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem coeff_mem_lem_4 (m : ℕ) (l : ι) (e : ℕ) :
    (aux_sym_3790 p (fun _ : ι => m + 1) K l).coeff 0 ^ e ∈
      submoduleDef_45 p (fun _ : ι => m + 1) K 1 ((e : ℝ) * p / (p : ℝ) ^ (m + 1)) := by
  rw [show (aux_sym_3790 p (fun _ : ι => m + 1) K l).coeff 0 =
      X (aux_sym_1010 m l) by simp [aux_sym_3790, aux_sym_1010], X_pow_eq_monomial]
  refine aux_sym_6919.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), aux_sym_377, Finsupp.weight_single, nsmul_eq_mul]
  exact le_of_eq
      (by simp only [aux_sym_3308, aux_sym_1010, Pi.one_apply, one_mul, zero_add, pow_one, mul_div_assoc])

private theorem finset_lem_48 (r m : ℕ) (l : ι) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (m : ℤ) m
      (wittFinsetCoeffDef_6 p r m (aux_sym_3790 p (fun _ : ι => m + 1) K l)) := by
  have hU := finset_lem_4 (p := p) (K := K) m l
  have ht : aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
      (WittVector.teichmuller p ((aux_sym_3790 p (fun _ : ι => m + 1) K l).coeff 0)) :=
    aux_sym_6310.aux_sym_3264.aux_sym_8355 (by simpa using hU 0 (Nat.zero_le m))
  have hs : aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
      (aux_sym_3790 p (fun _ : ι => m + 1) K l - WittVector.teichmuller p
          ((aux_sym_3790 p (fun _ : ι => m + 1) K l).coeff 0)) := by
    rw [sub_eq_add_neg]
    exact hU.add ht.aux_sym_191
  refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hC : aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 0 m
      ((r.choose i : ℕ) : WittVector p (AuxStruct4 K fun _ : ι => m + 1)) := by
    rw [← map_natCast (WittVector.map (C : K →+* AuxStruct4 K fun _ : ι => m + 1))]
    exact witt_ring_hom_lem_16 _ (fun c => aux_sym_6310.aux_mem_lem_2219 _ c) m _
  exact ((hC.mul (ht.pow (m - i))).mul (hs.pow i)).aux_lem_439 (by rw [Nat.cast_sub hi']; ring)

private theorem coeff_of_witt_lem_14 [CharP K p] (hS : wittPrimeCoeffDef_14) {m r : ℕ} (h_step_37784 : m ≤ r) (l : ι)
    (W : WittVector p (AuxStruct4 K fun _ : ι => m + 1)) {j : ℕ} (hj : j ≤ m) :
    (aux_sym_3790 p (fun _ : ι => m + 1) K l ^ r * W).coeff j =
      (aux_sym_3790 p (fun _ : ι => m + 1) K l).coeff 0 ^ ((r - m) * p ^ j) *
        (wittFinsetCoeffDef_6 p r m (aux_sym_3790 p (fun _ : ι => m + 1) K l) * W).coeff j := by
  have h := hS p (AuxStruct4 K fun _ : ι => m + 1) r m h_step_37784 (aux_sym_3790 p (fun _ : ι => m + 1) K l)
  have ht := aux_sym_6310.witt_coeff_iff_lem_4.2 h
  have ht' : WittVector.truncate (m + 1) (aux_sym_3790 p (fun _ : ι => m + 1) K l ^ r * W) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          ((aux_sym_3790 p (fun _ : ι => m + 1) K l).coeff 0 ^ (r - m)) *
        (wittFinsetCoeffDef_6 p r m (aux_sym_3790 p (fun _ : ι => m + 1) K l) * W)) := by
    rw [map_pow (WittVector.teichmuller p), ← mul_assoc, map_mul, map_mul, ht]
  rw [aux_sym_6310.witt_coeff_iff_lem_4.1 ht' j hj, aux_sym_6310.witt_coeff_eq_lem_31, ← pow_mul]

private theorem coeff_prod_lem_2 [CharP K p] (hS : wittPrimeCoeffDef_14) {N m r : ℕ} (h_step_37784 : m ≤ r)
    (u : Fin N → ι)
    (W : aux_sym_3628 p (Fin N) (AuxStruct4 K fun _ : ι => m + 1)) (a : aux_sym_87 fun _ : Fin N => m + 1) :
    ev K (fun _ : Fin N => m + 1) (fun k => aux_sym_3790 p (fun _ : ι => m + 1) K (u k) ^ r * W k)
        (monomial a 1) =
      (∏ k, (aux_sym_3790 p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * aux_sym_8248 p a k)) *
        ev K (fun _ : Fin N => m + 1)
          (fun k => wittFinsetCoeffDef_6 p r m (aux_sym_3790 p (fun _ : ι => m + 1) K (u k)) * W k)
              (monomial a 1) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [← C_apply, C_1, map_one, map_one, mul_one]
    refine (Finset.prod_eq_one fun k _ => ?_).symm
    rw [show aux_sym_8248 p (0 : aux_sym_87 fun _ : Fin N => m + 1) k = 0 from map_zero _, mul_zero, pow_zero]
  | add a b ha hb =>
    have hm : (monomial (a + b) (1 : K) : AuxStruct4 K fun _ : Fin N => m + 1) =
        monomial a 1 * monomial b 1 := by
      rw [monomial_mul, one_mul]
    have h_step_50472 : ∀ k, aux_sym_8248 p (a + b) k = aux_sym_8248 p a k + aux_sym_8248 p b k := fun k => map_add _ _ _
    have aux_sym_8200 : ∏ k, (aux_sym_3790 p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * aux_sym_8248 p (a + b) k) =
        (∏ k, (aux_sym_3790 p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * aux_sym_8248 p a k)) *
          ∏ k, (aux_sym_3790 p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * aux_sym_8248 p b k) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ => by rw [h_step_50472 k, mul_add, pow_add]
    rw [hm, map_mul, map_mul, ha, hb, aux_sym_8200]
    ring
  | single v e =>
    have h_step_50472 : ∀ k, aux_sym_8248 p (Finsupp.single v e) k = if v.1.1 = k then e * p ^ v.1.2 else 0 :=
        fun k => by
      rw [aux_sym_8248, Finsupp.weight_single, smul_eq_mul, mul_ite, mul_zero]
    rw [← X_pow_eq_monomial, map_pow, map_pow, aux_lem_23598, aux_lem_23598]
    try beta_reduce
    rw [coeff_of_witt_lem_14 p hS h_step_37784 (u v.1.1) (W v.1.1) (Nat.le_of_lt_succ v.2),
      Finset.prod_eq_single v.1.1 (fun k _ hk => by
          rw [h_step_50472, if_neg (Ne.symm hk), mul_zero, pow_zero])
        (fun h => absurd (Finset.mem_univ _) h), h_step_50472, if_pos rfl, mul_pow, ← pow_mul,
      mul_assoc, mul_comm (p ^ v.1.2) e]

private theorem aux_le_lem_4191 {N m c : ℕ} {Q : AuxStruct4 K fun _ : Fin N => m + 1} (k : Fin N)
    (hQ : Q ∈ submoduleDef_52 p (fun _ : Fin N => m + 1) K (aux_sym_5845 {k}) c) {a : aux_sym_87 fun _ : Fin N => m + 1}
    (ha : a ∈ Q.support) :
    p ^ m * c ≤ aux_sym_8248 p a k := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h := aux_iff_lem_1923.1 hQ a ha
  rw [sum_eq_lem_677, Finset.sum_eq_single k (fun l _ hl => by simp [aux_sym_5845, hl])
    (fun h => absurd (Finset.mem_univ k) h)] at h
  simp only [aux_sym_5845, Finset.mem_singleton_self, ↓reduceIte, one_mul] at h
  have h2 : (c : ℝ) * (p : ℝ) ^ (m + 1) ≤ aux_sym_8248 p a k * p := (le_div_iff₀ (by positivity)).1 h
  have h3 : (c : ℝ) * (p : ℝ) ^ m ≤ aux_sym_8248 p a k :=
    le_of_mul_le_mul_right (by rw [mul_assoc, ← pow_succ]; exact h2) hp
  have h4 : ((p ^ m * c : ℕ) : ℝ) ≤ aux_sym_8248 p a k := by push_cast; linarith
  exact_mod_cast h4
end AuxStruct121

theorem aux_lem_30117 : auxDef_935 := by
  unfold auxDef_935 auxDef_2951
  intro hS p _ K _ _ ι _ _ N m r c u W Q γ h_step_37784 hW h_step_50742 aux_sym_9943
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h_step_36023 : ∀ k, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ)
      ((m + 1 : ℕ) : ℤ) m
      (wittFinsetCoeffDef_6 p r m (aux_sym_3790 p (fun _ : ι => m + 1) K (u k)) * W k) := fun k =>
    ((finset_lem_48 p r m (u k)).mul (fun l hl =>
        finset_mem_lem_19 (hW k l (Nat.lt_succ_of_le hl)))).aux_lem_439
      (by push_cast; ring)
  refine ⟨∑ a ∈ Q.support, Q.coeff a • ((∏ k, (aux_sym_3790 p (fun _ : ι => m + 1) K (u k)).coeff 0 ^
      ((r - m) * (aux_sym_8248 p a k - p ^ m * c))) * ev K (fun _ : Fin N => m + 1)
        (fun k => wittFinsetCoeffDef_6 p r m (aux_sym_3790 p (fun _ : ι => m + 1) K (u k)) * W k)
            (monomial a 1)), ?_, ?_⟩
  · refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_
    have aux_sym_8921 : aux_sym_377 p 1 a ≤ γ := aux_sym_6919.1 h_step_50742 a ha
    have aux_sym_6653 : 0 ≤ aux_sym_377 p 1 a := aux_le_lem_931 (fun _ => zero_le_one) a
    have hmem := aux_sym_3570
      (sum_prod_mem_of_finset_lem_17 Finset.univ (fun k => (aux_sym_3790 p (fun _ : ι => m + 1) K (u k)).coeff 0)
        (fun k => (r - m) * (aux_sym_8248 p a k - p ^ m * c))
        (fun k => (((r - m) * (aux_sym_8248 p a k - p ^ m * c) : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1))
        (fun k _ => coeff_mem_lem_4 p m (u k) _))
      (mem_of_finset_lem_105 _ (m + 1) h_step_36023 (aux_mem_lem_241 (p := p) a (1 : K)))
    have hsum : ∑ k, (((r - m) * (aux_sym_8248 p a k - p ^ m * c) : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1) ≤
        ((r - m : ℕ) : ℝ) * aux_sym_377 p 1 a := by
      rw [sum_eq_lem_677]
      simp only [Pi.one_apply, one_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 : (((r - m) * (aux_sym_8248 p a k - p ^ m * c) : ℕ) : ℝ) ≤ ((r - m : ℕ) : ℝ) * aux_sym_8248 p a k := by
        exact_mod_cast Nat.mul_le_mul_left (r - m) (Nat.sub_le _ _)
      calc (((r - m) * (aux_sym_8248 p a k - p ^ m * c) : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)
          ≤ ((r - m : ℕ) : ℝ) * aux_sym_8248 p a k * p / (p : ℝ) ^ (m + 1) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hp.le) (by positivity)
        _ = ((r - m : ℕ) : ℝ) * ((aux_sym_8248 p a k : ℝ) * p / (p : ℝ) ^ (m + 1)) := by ring
    have hr : ((r - m : ℕ) : ℝ) = r - m := Nat.cast_sub h_step_37784
    have h5 : ((r : ℝ) + 1) * aux_sym_377 p 1 a ≤ ((r : ℝ) + 1) * γ :=
        mul_le_mul_of_nonneg_left aux_sym_8921 (by positivity)
    refine aux_sym_6919.2 fun b hb => (aux_sym_6919.1 hmem b hb).trans ?_
    rw [hr] at hsum
    have hm1 : ((m + 1 : ℕ) : ℝ) = m + 1 := by push_cast; ring
    rw [hm1]
    nlinarith [hsum, h5, aux_sym_6653]
  · have hmono : ∀ a : aux_sym_87 fun _ : Fin N => m + 1,
        (monomial a (Q.coeff a) : AuxStruct4 K fun _ : Fin N => m + 1) =
        Q.coeff a • monomial a 1 := fun a => by rw [smul_monomial, smul_eq_mul, mul_one]
    conv_lhs => rw [Q.as_sum, map_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hmono, map_smul, mul_smul_comm, coeff_prod_lem_2 p hS h_step_37784 u W a, ← mul_assoc,
        ← Finset.prod_mul_distrib]
    congr 2
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [show aux_sym_2528 p (fun _ : ι => m + 1) K (X (u k)) =
        (aux_sym_3790 p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ p ^ m from by
      rw [aux_sym_2528, aeval_X, Nat.add_sub_cancel], ← pow_mul, ← pow_add]
    congr 1
    have hle := Nat.mul_le_mul_left (r - m) (aux_le_lem_4191 p k (aux_sym_9943 k) ha)
    rw [mul_tsub, show p ^ m * ((r - m) * c) = (r - m) * (p ^ m * c) by ring, Nat.add_sub_of_le hle]

end aux_sym_4781.AuxNs4098.AuxNs2724
