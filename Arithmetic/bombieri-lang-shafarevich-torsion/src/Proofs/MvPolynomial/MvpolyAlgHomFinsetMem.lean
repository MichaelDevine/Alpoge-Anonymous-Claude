import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation8
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq6

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.E

namespace AuxNs939

open MvPolynomial aux_sym_8266.G

section Deriv

variable {n : ℕ}

theorem finsupp_mem_of_mvpoly_lem_6 {j : Fin n} {g : MvPolynomial (Fin n) ℤ} {d : Fin n →₀ ℕ}
    (hd : d ∈ (pderiv j g).support) : d + Finsupp.single j 1 ∈ g.support := by
  rw [mem_support_iff, coeff_pderiv] at hd
  rw [mem_support_iff]
  intro h
  apply hd
  rw [h, zero_mul]

theorem mvpoly_subset_lem_3 (j : Fin n) (g : MvPolynomial (Fin n) ℤ) :
    (pderiv j g).vars ⊆ g.vars := by
  intro i hi
  rw [mem_vars_iff_mem_support] at hi ⊢
  obtain ⟨d, hd, aux_sym_8526⟩ := hi
  refine ⟨d + Finsupp.single j 1, finsupp_mem_of_mvpoly_lem_6 hd, ?_⟩
  rw [Finsupp.mem_support_iff] at aux_sym_8526 ⊢
  rw [Finsupp.add_apply]
  omega

theorem sum_eq_lem_190 (d : Fin n →₀ ℕ) (j : Fin n) (k : ℕ) :
    ((d + Finsupp.single j k).sum fun _ e => e) = (d.sum fun _ e => e) + k := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem aux_sym_6705 (j : Fin n) (g : MvPolynomial (Fin n) ℤ) :
    (pderiv j g).totalDegree ≤ g.totalDegree - 1 := by
  refine Finset.sup_le fun d hd => ?_
  have h := le_totalDegree (finsupp_mem_of_mvpoly_lem_6 hd)
  rw [sum_eq_lem_190] at h
  omega

theorem mvpoly_eq_lem_59 {j : Fin n} {g : MvPolynomial (Fin n) ℤ} (hg : mvpolyCoeffFinsuppDef_12 j g)
    (h1 : 1 ≤ g.totalDegree) :
    mvpolyCoeffFinsuppDef_12 j (pderiv j g) ∧ (pderiv j g).totalDegree = g.totalDegree - 1 := by
  obtain ⟨aux_sym_6589, hc⟩ := hg
  have hc' : (pderiv j g).coeff (Finsupp.single j (g.totalDegree - 1)) ≠ 0 := by
    rw [coeff_pderiv, ← Finsupp.single_add, Nat.sub_add_cancel h1]
    refine mul_ne_zero hc ?_
    rw [Finsupp.single_eq_same]
    omega
  have aux_sym_8921 : (pderiv j g).totalDegree = g.totalDegree - 1 := by
    refine le_antisymm (aux_sym_6705 j g) ?_
    have h := le_totalDegree (mem_support_iff.mpr hc')
    rwa [Finsupp.sum_single_index rfl] at h
  refine ⟨⟨(mvpoly_subset_lem_3 j g).trans aux_sym_6589, ?_⟩, aux_sym_8921⟩
  rw [aux_sym_8921]
  exact hc'

theorem mvpoly_le_lem_242 {j : Fin n} {g : MvPolynomial (Fin n) ℤ} (hg : mvpolyCoeffFinsuppDef_12 j g) :
    ∀ k, k ≤ g.totalDegree →
      mvpolyCoeffFinsuppDef_12 j ((⇑(pderiv j))^[k] g) ∧ ((⇑(pderiv j))^[k] g).totalDegree = g.totalDegree - k
  | 0, _ => ⟨hg, rfl⟩
  | k + 1, hk => by
    obtain ⟨h1, h2⟩ := mvpoly_le_lem_242 hg k (by omega)
    rw [Function.iterate_succ_apply']
    obtain ⟨h3, h4⟩ := mvpoly_eq_lem_59 h1 (by omega)
    exact ⟨h3, by omega⟩

theorem mvpoly_le_lem_252 (j : Fin n) (g : MvPolynomial (Fin n) ℤ) : ∀ k,
    aux_sym_1060 ((⇑(pderiv j))^[k] g) ≤ g.totalDegree ^ k * aux_sym_1060 g ∧
      ((⇑(pderiv j))^[k] g).totalDegree ≤ g.totalDegree
  | 0 => by simp
  | k + 1 => by
    obtain ⟨h1, h2⟩ := mvpoly_le_lem_252 j g k
    rw [Function.iterate_succ_apply']
    obtain ⟨h3, h4⟩ := aux_lem_11785 (Fin n) j ((⇑(pderiv j))^[k] g)
    refine ⟨h3.trans ?_, h4.trans h2⟩
    calc ((⇑(pderiv j))^[k] g).totalDegree * aux_sym_1060 ((⇑(pderiv j))^[k] g)
        ≤ g.totalDegree * (g.totalDegree ^ k * aux_sym_1060 g) := Nat.mul_le_mul h2 h1
      _ = g.totalDegree ^ (k + 1) * aux_sym_1060 g := by ring

end Deriv

theorem aux_le_lem_115 (T : ℕ) (h : 2 ≤ T) : T + 1 + 1 ≤ 2 ^ T := by
  obtain ⟨s, rfl⟩ : ∃ s, T = s + 1 := ⟨T - 1, by omega⟩
  have := @Nat.lt_two_pow_self s
  rw [pow_succ]
  omega

theorem aux_lem_12693 (δ : ℕ) (hδ : 1024 ≤ δ) : 1024 ≤ δ ^ 20000 :=
  hδ.trans (Nat.le_self_pow (by norm_num) δ)

theorem aux_le_lem_3075 (δ : ℕ) (hδ : 1024 ≤ δ) :
    (δ ^ 20000) ^ (δ ^ 20000) * (2 ^ (δ ^ 20000) * (δ ^ 20000 + 1 + 1) ^ (δ ^ 20000)) ≤
      2 ^ (δ ^ 50000) := by
  have hT := aux_lem_12693 δ hδ
  have h2 := aux_le_lem_115 (δ ^ 20000) (by omega)
  have h_step_26298 : δ ^ 20000 * δ ^ 20000 = δ ^ 40000 := by rw [← pow_add]
  have h1 : δ ^ 20000 ≤ δ ^ 40000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 3 * δ ^ 40000 ≤ δ ^ 50000 :=
    calc 3 * δ ^ 40000 ≤ δ * δ ^ 40000 := Nat.mul_le_mul_right _ (by omega)
      _ = δ ^ (40000 + 1) := (pow_succ' δ 40000).symm
      _ ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc (δ ^ 20000) ^ (δ ^ 20000) * (2 ^ (δ ^ 20000) * (δ ^ 20000 + 1 + 1) ^ (δ ^ 20000))
      ≤ (2 ^ (δ ^ 20000)) ^ (δ ^ 20000) * (2 ^ (δ ^ 20000) * (2 ^ (δ ^ 20000)) ^ (δ ^ 20000)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
          (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h2 _))
    _ = 2 ^ (δ ^ 20000 * δ ^ 20000 + (δ ^ 20000 + δ ^ 20000 * δ ^ 20000)) := by
        rw [pow_add, pow_add, pow_mul]
    _ ≤ 2 ^ (δ ^ 50000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem aux_le_lem_1598 (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 20000 + 1 + 1) ^ δ ≤ 2 ^ (δ ^ 50000) := by
  have hT := aux_lem_12693 δ hδ
  have h2 := aux_le_lem_115 (δ ^ 20000) (by omega)
  have e1 : δ ^ 20000 * δ = δ ^ (20000 + 1) := (pow_succ δ 20000).symm
  have h4 : δ ≤ δ ^ (20000 + 1) := Nat.le_self_pow (by norm_num) δ
  have h5 : 2 * δ ^ (20000 + 1) ≤ δ ^ 50000 :=
    calc 2 * δ ^ (20000 + 1) ≤ δ * δ ^ (20000 + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = δ ^ (20000 + 1 + 1) := (pow_succ' δ _).symm
      _ ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc 2 ^ δ * (δ ^ 20000 + 1 + 1) ^ δ ≤ 2 ^ δ * (2 ^ (δ ^ 20000)) ^ δ :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h2 _)
    _ = 2 ^ (δ + δ ^ 20000 * δ) := by rw [pow_add, pow_mul]
    _ ≤ 2 ^ (δ ^ 50000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem aux_le_lem_1458 (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 20000 + 1 + 1) ≤ 2 ^ (δ ^ 50000) := by
  have hT := aux_lem_12693 δ hδ
  have h2 := aux_le_lem_115 (δ ^ 20000) (by omega)
  have h5 : δ * δ ^ 20000 ≤ δ ^ 50000 :=
    calc δ * δ ^ 20000 = δ ^ (20000 + 1) := (pow_succ' δ _).symm
      _ ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have aux_sym_10106 : 2 * δ ^ 20000 ≤ δ * δ ^ 20000 := Nat.mul_le_mul_right _ (by omega)
  have h7 : δ ≤ δ ^ 20000 := Nat.le_self_pow (by norm_num) δ
  calc 2 ^ δ * (δ ^ 20000 + 1 + 1) ≤ 2 ^ δ * 2 ^ (δ ^ 20000) := Nat.mul_le_mul le_rfl h2
    _ = 2 ^ (δ + δ ^ 20000) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (δ ^ 50000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem aeval_eq_of_mvpoly_lem_228 {F : Type} [Field F] (h1b : mvpolyDef_115) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ)
    (hb : ∀ i, c i ≤ b) (ξ : Fin 10 → F) (P : MvPolynomial (Fin 10) ℤ) :
    aeval (fun i => aeval ξ (auxDef_696 j c i)) (bind₁ (aux_sym_4519 j c) P) = aeval ξ P := by
  rw [aeval_bind₁]
  have hf : (fun i => aeval (fun i => aeval ξ (auxDef_696 j c i)) (aux_sym_4519 j c i)) = ξ := by
    funext i
    have e := (h1b 10 j c b hb (X i)).2.2.2.2.2.1
    rw [bind₁_X_right] at e
    exact (aeval_bind₁ ξ (auxDef_696 j c) (aux_sym_4519 j c i)).symm.trans (by rw [e, aeval_X])
  rw [hf]

theorem of_mvpoly_lem_25 {σ : Type} (f : σ → MvPolynomial (Fin 10) ℤ) (φ : MvPolynomial σ ℤ)
    (hφ : φ.IsHomogeneous 1) (hf : ∀ i, (f i).IsHomogeneous 1) : (bind₁ f φ).IsHomogeneous 1 := by
  have h := hφ.eval₂ (algebraMap ℤ (MvPolynomial (Fin 10) ℤ)) f
    (fun r => by rw [algebraMap_eq]; exact isHomogeneous_C _ r) hf
  rw [one_mul] at h
  exact h

theorem aux_lem_13722 (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (aux_sym_4519 j c i).IsHomogeneous 1 := by
  unfold aux_sym_4519
  split_ifs
  · have h := (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j)
    rw [zero_add] at h
    exact (isHomogeneous_X ℤ i).add h
  · exact isHomogeneous_X ℤ i

theorem aux_lem_3058 (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    (auxDef_696 j c i).IsHomogeneous 1 := by
  unfold auxDef_696
  split_ifs
  · have h := (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j)
    rw [zero_add] at h
    exact (isHomogeneous_X ℤ i).sub h
  · exact isHomogeneous_X ℤ i

theorem aux_eq_lem_2334 (i : Fin 10) : aux_sym_1060 (X i : MvPolynomial (Fin 10) ℤ) = 1 := by
  rw [X, AuxNs4928.aux_eq_lem_10134]
  rfl

theorem aux_lem_872 {F : Type} [Field F] [CharZero F] (δ : ℕ) (ξ : Fin 10 → F) :
    AuxNs4317 0 δ ξ := by
  intro G hG aux_sym_6589 _
  have hd : G.totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs => ?_)
    have hs0 : s = 0 := by
      ext i
      by_contra h
      have hi : i ∈ G.vars := (mem_vars_iff_mem_support i).2 ⟨s, hs, Finsupp.mem_support_iff.mpr h⟩
      have := aux_sym_6589 hi
      simp [aux_sym_5967] at this
    rw [hs0]
    simp
  have hG' := totalDegree_eq_zero_iff_eq_C.mp hd
  have hc : G.coeff 0 ≠ 0 := fun h => hG (by rw [hG', h, map_zero])
  rw [hG', aeval_C]
  simpa using hc

theorem aux_sym_302 (h_step_55372 : mvpolyDef_53) (h1b : mvpolyDef_115) {F : Type} [Field F] [CharZero F] (x : Fin 10 → F)
    (z δ : ℕ) (hz : z + 1 ≤ 10) (hδ : 1024 ≤ δ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ)
    (hS : auxDef_13735 x (z + 1) δ ξ lam mu m) (hm : ∀ j : Fin 10, z + 1 ≤ j.val → aux_sym_1060 (m j) ≤ 2 ^ δ)
    (hl : ∀ i, aux_sym_1060 (lam i) ≤ 2 ^ δ ∧ aux_sym_1060 (mu i) ≤ 2 ^ δ) (hng : ¬ AuxNs4317 (z + 1) δ ξ) :
    ∃ (aux_sym_444 : Fin 10 → F) (h_step_53604 mu' m' : Fin 10 → MvPolynomial (Fin 10) ℤ),
      auxDef_13735 x z (δ ^ 50000) aux_sym_444 h_step_53604 mu' m' ∧
        (∀ j : Fin 10, z ≤ j.val → aux_sym_1060 (m' j) ≤ 2 ^ (δ ^ 50000)) ∧
        ∀ i, aux_sym_1060 (h_step_53604 i) ≤ 2 ^ (δ ^ 50000) ∧ aux_sym_1060 (mu' i) ≤ 2 ^ (δ ^ 50000) := by
  classical
  obtain ⟨-, ⟨hlh, h_step_20972, hlm, hml⟩, hx, h_step_35581, h_step_17180⟩ := hS
  unfold AuxNs4317 at hng
  push_neg at hng
  obtain ⟨G, h_step_41509, h_step_22868, ⟨h_step_43943, h_step_49339⟩, hGξ⟩ := hng
  have hT : aux_sym_318 δ = δ ^ 20000 := by unfold aux_sym_318; rfl
  rw [hT] at h_step_43943 h_step_49339
  have h_step_9663 := aux_lem_12693 δ hδ
  obtain ⟨aux_sym_3336, hj0⟩ : ∃ aux_sym_3336 : Fin 10, aux_sym_3336.val = z := ⟨⟨z, by omega⟩, rfl⟩
  have h_step_4260 : G.vars ⊆ aux_sym_277 aux_sym_3336 := by
    intro i hi
    have h := h_step_22868 hi
    simp only [aux_sym_5967, aux_sym_277, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    rw [Fin.le_def]
    omega
  obtain ⟨c, hcb, -, -, hlead⟩ := h_step_55372 10 aux_sym_3336 G h_step_41509 h_step_4260 ℚ 1 0 (Or.inl one_ne_zero)
  have h_step_44413 : ∀ i, c i ≤ δ ^ 20000 + 1 := fun i => (hcb i).trans (by omega)
  have E := h1b 10 aux_sym_3336 c (δ ^ 20000 + 1) h_step_44413
  obtain ⟨aux_sym_444, h_step_26704⟩ : ∃ aux_sym_444 : Fin 10 → F, aux_sym_444 = fun i => aeval ξ (auxDef_696 aux_sym_3336 c i) := ⟨_, rfl⟩
  have aux_sym_1515 : ∀ P, aeval aux_sym_444 (bind₁ (aux_sym_4519 aux_sym_3336 c) P) = aeval ξ P := by
    intro P
    rw [h_step_26704]
    exact aeval_eq_of_mvpoly_lem_228 h1b aux_sym_3336 c _ h_step_44413 ξ P
  set H := bind₁ (aux_sym_4519 aux_sym_3336 c) G with h_step_41540
  have h_step_22732 : H.totalDegree = G.totalDegree := (E G).1
  have h_step_38948 : aux_sym_1060 H ≤ 2 ^ (δ ^ 20000) * (δ ^ 20000 + 1 + 1) ^ (δ ^ 20000) :=
    (E G).2.2.1.trans (Nat.mul_le_mul h_step_49339 (Nat.pow_le_pow_right (by omega) h_step_43943))
  have h_step_8519 : aeval aux_sym_444 H = 0 := by rw [aux_sym_1515]; exact hGξ
  have h_step_49761 : aeval aux_sym_444 ((⇑(pderiv aux_sym_3336))^[H.totalDegree] H) ≠ 0 := by
    obtain ⟨⟨-, hc⟩, hd⟩ := mvpoly_le_lem_242 hlead H.totalDegree le_rfl
    rw [Nat.sub_self] at hd
    rw [hd, Finsupp.single_zero] at hc
    rw [totalDegree_eq_zero_iff_eq_C.mp hd, aeval_C]
    simpa using hc
  have hex : ∃ k, aeval aux_sym_444 ((⇑(pderiv aux_sym_3336))^[k] H) ≠ 0 := ⟨_, h_step_49761⟩
  have h_step_9893 := Nat.find_spec hex
  have h_step_42049 : Nat.find hex ≤ H.totalDegree := Nat.find_min' hex h_step_49761
  have h_step_51451 : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at h_step_9893
    exact h_step_9893 h_step_8519
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
  have aux_sym_10693 : ¬ (aeval aux_sym_444 ((⇑(pderiv aux_sym_3336))^[k] H) ≠ 0) := Nat.find_min hex (by omega)
  push_neg at aux_sym_10693
  rw [hk, Function.iterate_succ_apply'] at h_step_9893
  obtain ⟨h_step_48636, hdk⟩ := mvpoly_le_lem_242 hlead k (by omega)
  have h_step_16437 : aux_sym_1060 ((⇑(pderiv aux_sym_3336))^[k] H) ≤ 2 ^ (δ ^ 50000) := by
    refine ((mvpoly_le_lem_252 aux_sym_3336 H k).1.trans ?_).trans (aux_le_lem_3075 δ hδ)
    refine Nat.mul_le_mul ?_ h_step_38948
    exact (Nat.pow_le_pow_left (by omega) k).trans (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨m', hm'⟩ : ∃ m' : Fin 10 → MvPolynomial (Fin 10) ℤ,
      m' = fun j => if j = aux_sym_3336 then (⇑(pderiv aux_sym_3336))^[k] H else bind₁ (aux_sym_4519 aux_sym_3336 c) (m j) :=
    ⟨_, rfl⟩
  have h_step_12747 : m' aux_sym_3336 = (⇑(pderiv aux_sym_3336))^[k] H := by rw [hm']; simp
  have h_step_18440 : ∀ j, j ≠ aux_sym_3336 → m' j = bind₁ (aux_sym_4519 aux_sym_3336 c) (m j) := by
    intro j hj
    rw [hm']
    simp [hj]
  have hlt : ∀ j : Fin 10, z ≤ j.val → j ≠ aux_sym_3336 → aux_sym_3336 < j ∧ z + 1 ≤ j.val := by
    intro j hj aux_sym_8036
    have : j.val ≠ z := fun h => aux_sym_8036 (Fin.ext (h.trans hj0.symm))
    exact ⟨by rw [Fin.lt_def]; omega, by omega⟩
  have h_step_36597 : δ ≤ δ ^ 50000 := Nat.le_self_pow (by norm_num) δ
  have h_step_24761 : δ ^ 20000 ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hsq : 2 ^ (δ ^ 50000) ≤ 2 ^ ((δ ^ 50000) ^ 2) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by norm_num) _)
  have hmn : ∀ j : Fin 10, z ≤ j.val → aux_sym_1060 (m' j) ≤ 2 ^ (δ ^ 50000) := by
    intro j hj
    by_cases aux_sym_8036 : j = aux_sym_3336
    · rw [aux_sym_8036, h_step_12747]
      exact h_step_16437
    · rw [h_step_18440 j aux_sym_8036]
      obtain ⟨-, hdj, -⟩ := h_step_35581 j (hlt j hj aux_sym_8036).2
      refine ((E (m j)).2.2.1.trans ?_).trans (aux_le_lem_1598 δ hδ)
      exact Nat.mul_le_mul (hm j (hlt j hj aux_sym_8036).2) (Nat.pow_le_pow_right (by omega) hdj)
  have hln : ∀ i, aux_sym_1060 (bind₁ (aux_sym_4519 aux_sym_3336 c) (lam i)) ≤ 2 ^ (δ ^ 50000) ∧
      aux_sym_1060 (bind₁ mu (auxDef_696 aux_sym_3336 c i)) ≤ 2 ^ (δ ^ 50000) := by
    intro i
    constructor
    · refine ((E (lam i)).2.2.1.trans ?_).trans (aux_le_lem_1458 δ hδ)
      refine Nat.mul_le_mul (hl i).1 ?_
      exact (Nat.pow_le_pow_right (by omega) (hlh i).1.totalDegree_le).trans (pow_one _).le
    · have e1 : (auxDef_696 aux_sym_3336 c i).totalDegree = 1 := by
        have h := (E (X i)).2.1
        rwa [bind₁_X_right, totalDegree_X] at h
      have e2 : aux_sym_1060 (auxDef_696 aux_sym_3336 c i) ≤ δ ^ 20000 + 1 + 1 := by
        have h := (E (X i)).2.2.2.1
        rwa [bind₁_X_right, totalDegree_X, aux_eq_lem_2334, one_mul, pow_one] at h
      have hsub := (aux_lem_28126 (Fin 10) (Fin 10) (auxDef_696 aux_sym_3336 c i) mu).1 (2 ^ δ)
        Nat.one_le_two_pow (fun k => (hl k).2)
      rw [e1, pow_one] at hsub
      refine (hsub.trans ?_).trans (aux_le_lem_1458 δ hδ)
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul le_rfl e2
  refine ⟨aux_sym_444, fun i => bind₁ (aux_sym_4519 aux_sym_3336 c) (lam i), fun i => bind₁ mu (auxDef_696 aux_sym_3336 c i), m', ?_,
    hmn, hln⟩
  unfold auxDef_13735 mvpolyDef_206 AuxNs2322
  refine ⟨by omega, ⟨fun i => ⟨of_mvpoly_lem_25 _ _ (hlh i).1 (aux_lem_13722 aux_sym_3336 c), (hln i).1.trans hsq⟩,
    fun i => ⟨of_mvpoly_lem_25 _ _ (aux_lem_3058 aux_sym_3336 c i) (fun k => (h_step_20972 k).1), (hln i).2.trans hsq⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    rw [bind₁_bind₁]
    have e : (fun k' => bind₁ (fun k => bind₁ (aux_sym_4519 aux_sym_3336 c) (lam k)) (mu k')) = aux_sym_4519 aux_sym_3336 c := by
      funext k'
      rw [← bind₁_bind₁, hlm k', bind₁_X_right]
    rw [e]
    have e2 := (E (X i)).2.2.2.2.1
    rwa [bind₁_X_right] at e2
  · intro i
    rw [bind₁_bind₁]
    have e : (fun k' => bind₁ (fun k => bind₁ mu (auxDef_696 aux_sym_3336 c k)) (aux_sym_4519 aux_sym_3336 c k')) = mu := by
      funext k'
      have e2 := (E (X k')).2.2.2.2.2.1
      rw [bind₁_X_right] at e2
      rw [← bind₁_bind₁, e2, bind₁_X_right]
    rw [e, hml i]
  · intro i
    rw [aux_sym_1515]
    exact hx i
  · intro j hj
    refine ⟨?_, ?_, (hmn j hj).trans hsq⟩
    · by_cases aux_sym_8036 : j = aux_sym_3336
      · rw [aux_sym_8036, h_step_12747]
        exact ⟨h_step_48636, by omega⟩
      · rw [h_step_18440 j aux_sym_8036]
        obtain ⟨⟨hL, hpos⟩, -, -⟩ := h_step_35581 j (hlt j hj aux_sym_8036).2
        exact ⟨((E (m j)).2.2.2.2.2.2 j (hlt j hj aux_sym_8036).1).1 hL, by rw [(E (m j)).1]; exact hpos⟩
    · by_cases aux_sym_8036 : j = aux_sym_3336
      · rw [aux_sym_8036, h_step_12747, hdk]
        omega
      · rw [h_step_18440 j aux_sym_8036, (E (m j)).1]
        exact (h_step_35581 j (hlt j hj aux_sym_8036).2).2.1.trans h_step_36597
  · intro j hj
    by_cases aux_sym_8036 : j = aux_sym_3336
    · rw [aux_sym_8036, h_step_12747]
      exact ⟨aux_sym_10693, h_step_9893⟩
    · rw [h_step_18440 j aux_sym_8036, ((E (m j)).2.2.2.2.2.2 j (hlt j hj aux_sym_8036).1).2, aux_sym_1515, aux_sym_1515]
      exact h_step_17180 j (hlt j hj aux_sym_8036).2

theorem aux_sym_188 (h_step_55372 : mvpolyDef_53) (h1b : mvpolyDef_115) {F : Type} [Field F] [CharZero F] (x : Fin 10 → F)
    (K : ℕ) (hK : 1024 ≤ K) :
    ∀ z : ℕ, z ≤ 10 → ∀ δ : ℕ, K ≤ δ → δ ≤ K ^ (50000 ^ (10 - z)) →
      ∀ (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
        auxDef_13735 x z δ ξ lam mu m → (∀ j : Fin 10, z ≤ j.val → aux_sym_1060 (m j) ≤ 2 ^ δ) →
        (∀ i, aux_sym_1060 (lam i) ≤ 2 ^ δ ∧ aux_sym_1060 (mu i) ≤ 2 ^ δ) →
        ∃ z δ : ℕ, K ≤ δ ∧ δ ≤ K ^ (50000 ^ 10) ∧
          ∃ (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
            auxDef_13735 x z δ ξ lam mu m ∧ AuxNs4317 z δ ξ ∧
              (∀ j : Fin 10, z ≤ j.val → aux_sym_1060 (m j) ≤ 2 ^ δ) ∧
              ∀ i, aux_sym_1060 (lam i) ≤ 2 ^ δ ∧ aux_sym_1060 (mu i) ≤ 2 ^ δ := by
  intro z
  induction z with
  | zero =>
    intro _ δ h_step_42362 hδ ξ lam mu m hS hm hl
    rw [Nat.sub_zero] at hδ
    exact ⟨0, δ, h_step_42362, hδ, ξ, lam, mu, m, hS, aux_lem_872 δ ξ, hm, hl⟩
  | succ z ih =>
    intro hz δ h_step_42362 hδ ξ lam mu m hS hm hl
    by_cases hg : AuxNs4317 (z + 1) δ ξ
    · exact ⟨z + 1, δ, h_step_42362, hδ.trans (Nat.pow_le_pow_right (by omega)
        (Nat.pow_le_pow_right (by norm_num) (by omega))), ξ, lam, mu, m, hS, hg, hm, hl⟩
    · obtain ⟨aux_sym_444, h_step_53604, mu', m', hS', hm', hl'⟩ :=
        aux_sym_302 h_step_55372 h1b x z δ hz (hK.trans h_step_42362) ξ lam mu m hS hm hl hg
      refine ih (by omega) (δ ^ 50000) (h_step_42362.trans (Nat.le_self_pow (by norm_num) δ)) ?_
        aux_sym_444 h_step_53604 mu' m' hS' hm' hl'
      have e : 10 - z = 10 - (z + 1) + 1 := by omega
      calc δ ^ 50000 ≤ (K ^ (50000 ^ (10 - (z + 1)))) ^ 50000 := Nat.pow_le_pow_left hδ _
        _ = K ^ (50000 ^ (10 - z)) := by
          rw [e, pow_succ (50000 : ℕ) (10 - (z + 1)), pow_mul]

end AuxNs939

open MvPolynomial aux_sym_8266.G

theorem aux_lem_18274 (h_step_55372 : mvpolyDef_53) (h1b : mvpolyDef_115) : AuxNs119 := by
  intro F _ _ x K hK
  have hsq : 1 ≤ 2 ^ (K ^ 2) := Nat.one_le_two_pow
  have hK1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  refine AuxNs939.aux_sym_188 h_step_55372 h1b x K hK 10 le_rfl K le_rfl ?_ x (fun i => X i) (fun i => X i)
    (fun _ => 0) ?_ ?_ ?_
  · rw [Nat.sub_self, pow_zero, pow_one]
  · unfold auxDef_13735 mvpolyDef_206 AuxNs2322
    refine ⟨le_rfl, ⟨fun i => ⟨isHomogeneous_X ℤ i, ?_⟩, fun i => ⟨isHomogeneous_X ℤ i, ?_⟩,
      fun i => bind₁_X_right _ _, fun i => bind₁_X_right _ _⟩, fun i => aeval_X _ _,
      fun j hj => absurd hj (by have := j.isLt; omega),
      fun j hj => absurd hj (by have := j.isLt; omega)⟩
    · rw [AuxNs939.aux_eq_lem_2334]; exact hsq
    · rw [AuxNs939.aux_eq_lem_2334]; exact hsq
  · intro j hj
    exact absurd hj (by have := j.isLt; omega)
  · intro i
    rw [AuxNs939.aux_eq_lem_2334]
    exact ⟨hK1, hK1⟩

end aux_sym_8266.E
