import Proofs.WittVector.WittMvpolyRingHom38

noncomputable section

namespace aux_sym_4781.AuxNs6637
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section auxDef_8996
variable (S : Type) [CommRing S]

private def auxDef_8996 : aux_sym_6310.aux_sym_6440 S where
  F x := if 0 ≤ x then ⊤ else ⊥
  one := by simp
  mul {x y a b} ha hb := by
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · simp [add_nonneg hx hy]
      · simp only [hy, ite_false, AddSubgroup.mem_bot] at hb
        rw [hb, mul_zero]
        exact zero_mem _
    · simp only [hx, ite_false, AddSubgroup.mem_bot] at ha
      rw [ha, zero_mul]
      exact zero_mem _

variable {S}

private theorem aux_sym_6596 {x : ℤ} {a : S} : a ∈ (auxDef_8996 S).F x ↔ 0 ≤ x ∨ a = 0 := by
  change a ∈ (if 0 ≤ x then ⊤ else ⊥ : AddSubgroup S) ↔ _
  split_ifs with h <;> simp [h]

private theorem aux_mono_lem_47 : Monotone (auxDef_8996 S).F := fun _ _ h _ ha =>
  aux_sym_6596.2 ((aux_sym_6596.1 ha).imp_left h.trans')

private theorem of_witt_lem_30 {p m : ℕ} (a : WittVector p S) : aux_sym_6310.aux_sym_3264 (auxDef_8996 S) 0 m a :=
  fun _ _ => aux_sym_6596.2 (Or.inl (by simp))

end auxDef_8996

section aux_sym_10970
variable {p : ℕ} [Fact p.Prime] {σ R : Type} [CommRing R] {F : aux_sym_6310.aux_sym_6440 R} {m : ℕ}

private theorem prod_of_witt_lem_2 (z : σ → WittVector p R) (γ : σ → ℤ)
    (hz : ∀ v, aux_sym_6310.aux_sym_3264 F (γ v) m (z v)) (d : σ →₀ ℕ) :
    aux_sym_6310.aux_sym_3264 F (Finsupp.weight γ d) m (d.prod fun v e => z v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simpa using (aux_sym_6310.aux_sym_3264.aux_sym_62 : aux_sym_6310.aux_sym_3264 F 0 m (1 : WittVector p R))
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _), map_add,
      Finsupp.weight_single, nsmul_eq_mul]
    exact ((hz v).pow k).mul ih

private theorem of_witt_lem_19 {z z' : WittVector p R} {γ δ : ℤ} (hz : aux_sym_6310.aux_sym_3264 F γ m z)
    (hz' : aux_sym_6310.aux_sym_3264 F γ m z') (hd : aux_sym_6310.aux_sym_3264 F (δ + γ) m (z - z')) (k : ℕ) :
    aux_sym_6310.aux_sym_3264 F (δ + k * γ) m (z ^ k - z' ^ k) := by
  rcases k with _ | k
  · simpa using (aux_sym_6310.aux_sym_3264.aux_sym_256 : aux_sym_6310.aux_sym_3264 F δ m (0 : WittVector p R))
  rw [← geom_sum₂_mul]
  refine ((aux_sym_6310.aux_sym_3264.aux_sym_39 (γ := k * γ) fun i hi => ?_).mul hd).aux_lem_439 (by push_cast; ring)
  have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine ((hz.pow i).mul (hz'.pow (k + 1 - 1 - i))).aux_lem_439 ?_
  rw [Nat.add_sub_cancel, Nat.cast_sub hi]
  ring

private theorem finsupp_prod_of_witt_lem (z z' : σ → WittVector p R) (γ : σ → ℤ) (δ : ℤ)
    (hz : ∀ v, aux_sym_6310.aux_sym_3264 F (γ v) m (z v)) (hz' : ∀ v, aux_sym_6310.aux_sym_3264 F (γ v) m (z' v))
    (hd : ∀ v, aux_sym_6310.aux_sym_3264 F (δ + γ v) m (z v - z' v)) (d : σ →₀ ℕ) :
    aux_sym_6310.aux_sym_3264 F (δ + Finsupp.weight γ d) m
      ((d.prod fun v e => z v ^ e) - d.prod fun v e => z' v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simpa using (aux_sym_6310.aux_sym_3264.aux_sym_256 : aux_sym_6310.aux_sym_3264 F δ m (0 : WittVector p R))
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _),
      Finsupp.prod_single_index (h := fun v e => z' v ^ e) (pow_zero _), map_add,
      Finsupp.weight_single, nsmul_eq_mul,
      show ∀ a a' c c' : WittVector p R, a * c - a' * c' = a * (c - c') + (a - a') * c' from
        fun _ _ _ _ => by ring]
    exact ((((hz v).pow k).mul ih).aux_lem_439 (by ring)).add
      (((of_witt_lem_19 (hz v) (hz' v) (hd v) k).mul (prod_of_witt_lem_2 z' γ hz' b)).aux_lem_439 (by ring))

end aux_sym_10970

section weights

private theorem finsupp_eq_of_prime_lem {p : ℕ} [Fact p.Prime] {κ : Type} {m : ℕ}
    (J : aux_sym_87 fun _ : κ => m + 1) :
    aux_sym_377 p 1 J * (p : ℝ) ^ m = Finsupp.weight (aux_sym_8158 p) J := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine mul_left_cancel₀ hp ?_
  rw [← aux_eq_lem_10467 (m + 1) J]
  ring

private theorem finsupp_sum_lem_10 {ν κ : Type} [Fintype ν] [Fintype κ] (a b : ℤ) (d : ν ⊕ κ →₀ ℕ) :
    Finsupp.weight (Sum.elim (fun _ : ν => a) fun _ : κ => b) d =
      a * ∑ l, (d (.inl l) : ℤ) + b * ∑ k, (d (.inr k) : ℤ) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, nsmul_eq_mul, mul_comm]

private theorem sum_le_lem_9 {ι : Type} [Fintype ι] {f : ι → ℕ} {i : ι} (h : f i ≠ 0) :
    1 ≤ ∑ i, (f i : ℤ) := by
  have := Finset.single_le_sum (fun j _ => Int.natCast_nonneg (f j)) (Finset.mem_univ i)
  omega

end weights

section points
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

variable (p) in
private abbrev auxDef_12672 {ι : Type} {dep : ι → ℕ} (Φ : aux_sym_6310.aux_sym_6440 S) (k : ℤ) :
    aux_sym_6310.aux_sym_6440 (AuxStruct4 S dep) :=
  auxDef_10656 Φ (k • Finsupp.weight (aux_sym_8158 p))

private theorem witt_ring_hom_lem_16 {σ : Type} {Φ : aux_sym_6310.aux_sym_6440 S} (w : (σ →₀ ℕ) →+ ℤ) {γ : ℤ} {m : ℕ}
    {a : WittVector p S} (ha : aux_sym_6310.aux_sym_3264 Φ γ m a) :
    aux_sym_6310.aux_sym_3264 (auxDef_10656 Φ w) γ m (WittVector.map (C : S →+* MvPolynomial σ S) a) := fun j hj => by
  rw [WittVector.map_coeff]
  exact aux_mem_lem_2498 w (ha j hj)

private theorem aux_lem_10328 {ι : Type} {dep : ι → ℕ} (Φ : aux_sym_6310.aux_sym_6440 S) (k : ℤ) (m : ℕ) (l : ι) :
    aux_sym_6310.aux_sym_3264 (auxDef_12672 p Φ k) (-k) m (aux_sym_3790 p dep S l) :=
  aux_lem_25494 _ l m fun v _ => aux_mem_lem_874 v (by simp [Finsupp.weight_single, aux_sym_8158])

end points

section iteration
variable {p : ℕ} [Fact p.Prime] {S ν κ : Type} [CommRing S] [Fintype ν] [Finite κ] {m : ℕ}
  {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)}

private theorem eval_lem_31 {Φ : aux_sym_6310.aux_sym_6440 S} (hΦ : Monotone Φ.F) {c : ℕ}
    (hN : ∀ i a, aux_sym_6310.aux_sym_3264 Φ c m ((N i).coeff a))
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η : aux_sym_3628 p ν (AuxStruct4 S fun _ : κ => m + 1)}
    (hc : ∀ i, aux_sym_6310.aux_sym_3264 (auxDef_12672 p Φ (2 * c)) (-c) m (η i))
    (h1 : ∀ i, aux_sym_6310.aux_sym_3264 (auxDef_12672 p (auxDef_8996 S) 1) (-1) m (η i)) (i : ν) :
    aux_sym_6310.aux_sym_3264 (auxDef_12672 p Φ (2 * c)) (-c) m
        (eval₂ (WittVector.map C) (Sum.elim η (aux_sym_3790 p _ S)) (N i)) ∧
      aux_sym_6310.aux_sym_3264 (auxDef_12672 p (auxDef_8996 S) 1) (-1) m
        (eval₂ (WittVector.map C) (Sum.elim η (aux_sym_3790 p _ S)) (N i)) := by
  have := Fintype.ofFinite κ
  have key (d : ν ⊕ κ →₀ ℕ) (hd : d ∈ (N i).support) :
      2 ≤ ∑ l, (d (.inl l) : ℤ) + 2 * ∑ k, (d (.inr k) : ℤ) ∧
        1 ≤ ∑ l, (d (.inl l) : ℤ) + ∑ k, (d (.inr k) : ℤ) := by
    have hA : 0 ≤ ∑ l, (d (.inl l) : ℤ) := by positivity
    have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := by positivity
    rcases hsupp i d hd with ⟨k, hk⟩ | h
    · constructor <;> linarith [sum_le_lem_9 (f := fun k => d (.inr k)) hk]
    · have h2 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
      constructor <;> linarith
  rw [eval₂_eq]
  constructor <;> refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun d hd => ?_
  · have hz (v : ν ⊕ κ) : aux_sym_6310.aux_sym_3264 (auxDef_12672 p Φ (2 * c))
        (Sum.elim (fun _ : ν => -(c : ℤ)) (fun _ : κ => -(2 * c : ℤ)) v) m
        (Sum.elim η (aux_sym_3790 p _ S) v) := by
      rcases v with l | l
      · exact hc l
      · exact aux_lem_10328 Φ _ m l
    refine ((witt_ring_hom_lem_16 _ (hN i d)).mul (prod_of_witt_lem_2 _ _ hz d)).mono (aux_mono_lem_61 hΦ _) ?_
    rw [finsupp_sum_lem_10]
    nlinarith [mul_le_mul_of_nonneg_left (key d hd).1 (Int.natCast_nonneg c)]
  · have hz (v : ν ⊕ κ) : aux_sym_6310.aux_sym_3264 (auxDef_12672 p (auxDef_8996 S) 1)
        (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim η (aux_sym_3790 p _ S) v) := by
      rcases v with l | l
      · exact h1 l
      · exact aux_lem_10328 (auxDef_8996 S) 1 m l
    refine ((witt_ring_hom_lem_16 _ (of_witt_lem_30 ((N i).coeff d))).mul (prod_of_witt_lem_2 _ _ hz d)).mono
      (aux_mono_lem_61 aux_mono_lem_47 _) ?_
    rw [finsupp_sum_lem_10]
    linarith [(key d hd).2]

private theorem eval_lem_32
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η η' : aux_sym_3628 p ν (AuxStruct4 S fun _ : κ => m + 1)} {r : ℤ}
    (hη : ∀ i, aux_sym_6310.aux_sym_3264 (auxDef_12672 p (auxDef_8996 S) 1) (-1) m (η i))
    (aux_sym_600 : ∀ i, aux_sym_6310.aux_sym_3264 (auxDef_12672 p (auxDef_8996 S) 1) (-1) m (η' i))
    (hd : ∀ i, aux_sym_6310.aux_sym_3264 (auxDef_12672 p (auxDef_8996 S) 1) (-r - 1) m (η i - η' i)) (i : ν) :
    aux_sym_6310.aux_sym_3264 (auxDef_12672 p (auxDef_8996 S) 1) (-r - 2) m
      (eval₂ (WittVector.map C) (Sum.elim η (aux_sym_3790 p _ S)) (N i) -
        eval₂ (WittVector.map C) (Sum.elim η' (aux_sym_3790 p _ S)) (N i)) := by
  have := Fintype.ofFinite κ
  rw [eval₂_eq, eval₂_eq, ← Finset.sum_sub_distrib]
  refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun d hd' => ?_
  rw [← mul_sub]
  by_cases hA : ∀ l, d (.inl l) = 0
  · have he : (∏ v ∈ d.support, Sum.elim η (aux_sym_3790 p _ S) v ^ d v) =
        ∏ v ∈ d.support, Sum.elim η' (aux_sym_3790 p _ S) v ^ d v := by
      refine Finset.prod_congr rfl fun v aux_sym_6589 => ?_
      rcases v with l | l
      · exact absurd (hA l) (Finsupp.mem_support_iff.mp aux_sym_6589)
      · rfl
    rw [he, sub_self, mul_zero]
    exact aux_sym_6310.aux_sym_3264.aux_sym_256
  push Not at hA
  obtain ⟨l, hl⟩ := hA
  have hz (ζ : aux_sym_3628 p ν (AuxStruct4 S fun _ : κ => m + 1))
      (hζ : ∀ i, aux_sym_6310.aux_sym_3264 (auxDef_12672 p (auxDef_8996 S) 1) (-1) m (ζ i)) (v : ν ⊕ κ) :
      aux_sym_6310.aux_sym_3264 (auxDef_12672 p (auxDef_8996 S) 1) (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m
        (Sum.elim ζ (aux_sym_3790 p _ S) v) := by
    rcases v with l | l
    · exact hζ l
    · exact aux_lem_10328 (auxDef_8996 S) 1 m l
  have h_step_37899 (v : ν ⊕ κ) : aux_sym_6310.aux_sym_3264 (auxDef_12672 p (auxDef_8996 S) 1)
      (-r + Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m
      (Sum.elim η (aux_sym_3790 p _ S) v - Sum.elim η' (aux_sym_3790 p _ S) v) := by
    rcases v with l | l
    · exact (hd l).aux_lem_439 (by simp only [Sum.elim_inl]; ring)
    · simp only [Sum.elim_inr, sub_self]
      exact aux_sym_6310.aux_sym_3264.aux_sym_256
  refine ((witt_ring_hom_lem_16 _ (of_witt_lem_30 ((N i).coeff d))).mul (finsupp_prod_of_witt_lem _ _
      _ _ (hz η hη) (hz η' aux_sym_600) h_step_37899 d)).mono (aux_mono_lem_61 aux_mono_lem_47 _) ?_
  have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := by positivity
  have h1 := sum_le_lem_9 (f := fun l => d (.inl l)) hl
  rw [finsupp_sum_lem_10]
  rcases hsupp i d hd' with ⟨k, hk⟩ | h
  · linarith [sum_le_lem_9 (f := fun k => d (.inr k)) hk]
  · have h2 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
    linarith

end iteration

theorem aux_lem_13026 : wittMvpolyPrimeDef_15 := by
  intro p _ S ν κ _ _ _ _ Φ m c t N hΦ hN hsupp
  obtain ⟨η, h_step_25833, hη⟩ : ∃ η : ℕ → aux_sym_3628 p ν (AuxStruct4 S fun _ : κ => m + 1), η 0 = 0 ∧
      ∀ r i, η (r + 1) i = eval₂ (WittVector.map C) (Sum.elim (η r) (aux_sym_3790 p _ S)) (N i) :=
    ⟨fun r => (fun η i => eval₂ (WittVector.map C) (Sum.elim η (aux_sym_3790 p _ S)) (N i))^[r] 0, rfl,
      fun r i => congrFun (Function.iterate_succ_apply' _ _ _) i⟩
  have good (r : ℕ) (i : ν) :
      aux_sym_6310.aux_sym_3264 (auxDef_12672 p Φ (2 * c)) (-c) m (η r i) ∧
        aux_sym_6310.aux_sym_3264 (auxDef_12672 p (auxDef_8996 S) 1) (-1) m (η r i) := by
    induction r generalizing i with
    | zero => simpa [h_step_25833] using ⟨aux_sym_6310.aux_sym_3264.aux_sym_256, aux_sym_6310.aux_sym_3264.aux_sym_256⟩
    | succ r ih =>
      rw [hη]
      exact eval_lem_31 hΦ hN hsupp (fun i => (ih i).1) (fun i => (ih i).2) i
  have diff (r : ℕ) (i : ν) :
      aux_sym_6310.aux_sym_3264 (auxDef_12672 p (auxDef_8996 S) 1) (-r - 1) m (η (r + 1) i - η r i) := by
    induction r generalizing i with
    | zero => simpa [h_step_25833] using (good 1 i).2
    | succ r ih =>
      rw [hη (r + 1) i, hη r i]
      exact (eval_lem_32 hsupp (fun i => (good (r + 1) i).2) (fun i => (good r i).2) ih i).aux_lem_439
        (by push_cast; ring)
  have aux_sym_6094 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  refine ⟨η (t * p ^ m), fun i j hj => ⟨?_, fun J => ?_, ?_⟩⟩
  · rw [submoduleDef_52, mem_restrictSupport_iff]
    intro J aux_sym_5952
    rcases aux_sym_6596.1 (aux_sym_665.1 ((good _ i).2 j hj) J) with h0 | h0
    · rw [Set.mem_ofPred_eq, div_le_iff₀ aux_sym_6094, finsupp_eq_of_prime_lem]
      have h1 : (p : ℤ) ^ j ≤ Finsupp.weight (aux_sym_8158 p) J := by simpa using h0
      exact_mod_cast h1
    · exact absurd h0 (mem_support_iff.mp aux_sym_5952)
  · refine hΦ ?_ (aux_sym_665.1 ((good _ i).1 j hj) J)
    rw [AddMonoidHom.smul_apply, smul_eq_mul, finsupp_sum_eq_lem_17]
    have h0 : (0 : ℤ) ≤ c * p ^ j := by positivity
    linarith
  · have e : eval₂ (WittVector.map C) (Sum.elim (η (t * p ^ m)) (aux_sym_3790 p _ S)) (N i) =
        η (t * p ^ m + 1) i := by
      rw [hη]
    rw [e, ← neg_sub, submoduleDef_52, mem_restrictSupport_iff]
    intro J aux_sym_5952
    rcases aux_sym_6596.1 (aux_sym_665.1 ((diff (t * p ^ m) i).aux_sym_191 j hj) J) with h0 | h0
    · rw [Set.mem_ofPred_eq, ← mul_le_mul_iff_of_pos_right aux_sym_6094, finsupp_eq_of_prime_lem]
      have h1 : (1 : ℤ) ≤ (p : ℤ) ^ j :=
        one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
      have h2 : ((t * p ^ m : ℕ) : ℤ) + 1 ≤ (((t * p ^ m : ℕ) : ℤ) + 1) * (p : ℤ) ^ j :=
        le_mul_of_one_le_right (by positivity) h1
      have h3 : ((t * p ^ m : ℕ) : ℤ) ≤ Finsupp.weight (aux_sym_8158 p) J := by
        simp only [one_smul] at h0
        linarith
      push_cast at h3
      exact_mod_cast h3
    · exact absurd h0 (mem_support_iff.mp aux_sym_5952)

end aux_sym_4781.AuxNs6637
