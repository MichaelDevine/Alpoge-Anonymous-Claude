import Proofs.NumberField.NumberFieldPlaceValuation20
import Proofs.NumberField.NumberFieldPolyFinrank30

noncomputable section

namespace aux_sym_5167.AuxNs2095

open NumberField IsDedekindDomain Height Module aux_sym_5167.aux_sym_6426 aux_sym_5167.aux_sym_6426.Field aux_sym_5167.AuxNs899 aux_sym_5167.AuxNs1900

namespace AuxNs6478

variable {k : Type} [Field k]

theorem aux_eq_lem_1378 [CharZero k] [IsAlgClosed k] {n : ℕ} (hn : 0 < n) {a : k} (ha : a ≠ 0) :
    {z : k | z ^ n = a}.ncard = n := by
  classical
  have h_step_10179 : {z : k | z ^ n = a} = ↑(Polynomial.nthRoots n a).toFinset := by
    ext z; simp [Polynomial.mem_nthRoots hn]
  rw [h_step_10179, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup]
  · rw [Polynomial.nthRoots, IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_X_pow_sub_C]
  · exact Polynomial.nodup_roots (Polynomial.separable_X_pow_sub_C a (by exact_mod_cast hn.ne') ha)

theorem aux_eq_lem_6925 {R : Type} (y : Fin 4 → R) (j : Fin 3) :
    (y ∘ aux_sym_71 j) ∘ aux_sym_71 j = y := by
  funext i; simp [aux_sym_71]

def aux_sym_5978 (p : Fin 3 × k × k) : Set (Fin 4 → k) := {x | auxDef_2049 p.2.1 p.2.2 (x ∘ aux_sym_71 p.1)}

def auxDef_6551 (p : Fin 3 × k × k × k) : Set (Fin 4 → k) :=
  {x | auxDef_7056 p.2.1 p.2.2.1 p.2.2.2 (x ∘ aux_sym_71 p.1)}

theorem aux_eq_lem_3461 (N : ℕ) : aux_sym_51 k N =
    aux_sym_5978 '' (Set.univ ×ˢ ({z : k | z ^ N = -1} ×ˢ {z : k | z ^ N = -1})) := by
  ext C
  simp only [aux_sym_51, aux_sym_5978, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro ⟨j, ζ, η, hζ, hη, rfl⟩; exact ⟨j, ζ, η, ⟨hζ, hη⟩, rfl⟩
  · rintro ⟨j, ζ, η, ⟨hζ, hη⟩, rfl⟩; exact ⟨j, ζ, η, hζ, hη, rfl⟩

theorem aux_eq_lem_7794 : auxDef_556 k =
    auxDef_6551 '' (Set.univ ×ˢ ({z : k | z ^ 2 = -2} ×ˢ ({z : k | z ^ 8 = 4} ×ˢ
      {z : k | z ^ 8 = 4}))) := by
  ext C
  simp only [auxDef_556, auxDef_6551, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_univ,
    true_and, Prod.exists]
  constructor
  · rintro ⟨j, δ, β, γ, hδ, hβ, hγ, rfl⟩; exact ⟨j, δ, β, γ, ⟨hδ, hβ, hγ⟩, rfl⟩
  · rintro ⟨j, δ, β, γ, ⟨hδ, hβ, hγ⟩, rfl⟩; exact ⟨j, δ, β, γ, hδ, hβ, hγ, rfl⟩

theorem aux_eq_lem_14863 {N : ℕ} (hN : 0 < N) :
    Set.InjOn (aux_sym_5978 (k := k)) (Set.univ ×ˢ ({z : k | z ^ N = -1} ×ˢ {z : k | z ^ N = -1})) := by
  rintro ⟨j, ζ, η⟩ ⟨-, hζ, hη⟩ ⟨j', ζ', η'⟩ ⟨-, hζ', aux_sym_600⟩ h
  simp only [Set.mem_ofPred_eq] at hζ hη hζ' aux_sym_600
  have aux_sym_4691 : ζ ≠ 0 := by rintro rfl; simp [zero_pow hN.ne'] at hζ
  have aux_sym_9163 : (![ζ, 1, 0, 0] ∘ aux_sym_71 j) ∈ aux_sym_5978 (j', ζ', η') := by
    rw [← h]; show auxDef_2049 ζ η ((![ζ, 1, 0, 0] ∘ aux_sym_71 j) ∘ aux_sym_71 j)
    rw [aux_eq_lem_6925]; simp [auxDef_2049]
  have h_step_6001 : (![0, 0, η, 1] ∘ aux_sym_71 j) ∈ aux_sym_5978 (j', ζ', η') := by
    rw [← h]; show auxDef_2049 ζ η ((![0, 0, η, 1] ∘ aux_sym_71 j) ∘ aux_sym_71 j)
    rw [aux_eq_lem_6925]; simp [auxDef_2049]
  have hj : j = j' := by
    have hA := aux_sym_9163.1
    fin_cases j <;> fin_cases j' <;> simp [aux_sym_71, Equiv.swap_apply_def] at hA ⊢ <;> exact aux_sym_4691 hA
  subst hj
  have hA := aux_sym_9163.1
  have hB := h_step_6001.2
  simp only [aux_eq_lem_6925] at hA hB
  simp at hA hB
  simp [hA, hB]

theorem aux_eq_lem_8031 [CharZero k] {δ β γ : k} (hδ : δ ^ 2 = -2) (hβ : β ^ 8 = 4) (hγ : γ ^ 8 = 4)
    {y : Fin 4 → k} (hy : auxDef_7056 δ β γ y) (h0 : y 0 = 0) :
    y 2 ^ 8 = y 3 ^ 8 ∧ y 1 ^ 8 = -2 * y 3 ^ 8 := by
  obtain ⟨e1, e2⟩ := hy
  simp only [smul_eq_mul, h0] at e1 e2
  have h2 : δ * y 2 ^ 2 = -(β ^ 2 * y 3 ^ 2) := by linear_combination e2
  have h1 : γ ^ 2 * y 1 ^ 2 = -(δ * β * (y 2 * y 3)) := by linear_combination -e1
  have h_step_45324 : δ ^ 4 = 4 := by linear_combination (δ ^ 2 - 2) * hδ
  have f1 : γ ^ 8 * y 1 ^ 8 = δ ^ 4 * β ^ 4 * y 2 ^ 4 * y 3 ^ 4 := by
    have := congrArg (· ^ 4) h1; linear_combination this
  have f2 : δ ^ 2 * y 2 ^ 4 = β ^ 4 * y 3 ^ 4 := by
    have := congrArg (· ^ 2) h2; linear_combination this
  have aux_sym_2616 : δ ^ 4 * y 2 ^ 8 = β ^ 8 * y 3 ^ 8 := by
    have := congrArg (· ^ 4) h2; linear_combination this
  have g1 : 4 * y 1 ^ 8 = 4 * (β ^ 4 * y 2 ^ 4 * y 3 ^ 4) := by
    linear_combination f1 - y 1 ^ 8 * hγ + β ^ 4 * y 2 ^ 4 * y 3 ^ 4 * h_step_45324
  have g2 : β ^ 4 * y 2 ^ 4 = -2 * y 3 ^ 4 := by
    linear_combination (-1 / 2 : k) * (β ^ 4 * f2 - β ^ 4 * y 2 ^ 4 * hδ + y 3 ^ 4 * hβ)
  constructor
  · linear_combination (1 / 4 : k) * (aux_sym_2616 - y 2 ^ 8 * h_step_45324 + y 3 ^ 8 * hβ)
  · linear_combination (1 / 4 : k) * g1 + y 3 ^ 4 * g2

theorem aux_eq_lem_15943 [CharZero k] [IsAlgClosed k] :
    Set.InjOn (auxDef_6551 (k := k)) (Set.univ ×ˢ ({z : k | z ^ 2 = -2} ×ˢ ({z : k | z ^ 8 = 4} ×ˢ
      {z : k | z ^ 8 = 4}))) := by
  rintro ⟨j, δ, β, γ⟩ ⟨-, hδ, hβ, hγ⟩ ⟨j', δ', β', γ'⟩ ⟨-, aux_sym_5513, hβ', hγ'⟩ h
  simp only [Set.mem_ofPred_eq] at hδ hβ hγ aux_sym_5513 hβ' hγ'
  have aux_sym_6035 : δ ≠ 0 := by rintro rfl; norm_num at hδ
  have h_step_45916 : β ≠ 0 := by rintro rfl; norm_num at hβ
  have h_step_29846 : γ ≠ 0 := by rintro rfl; norm_num at hγ
  have h_step_31815 : δ' ≠ 0 := by rintro rfl; norm_num at aux_sym_5513
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-β ^ 2 / δ) two_pos
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-(δ * β * r) / γ ^ 2) two_pos
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (γ ^ 2 / δ) two_pos
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (δ * γ * t / β ^ 2) two_pos
  have a2 : δ * r ^ 2 + β ^ 2 = 0 := by rw [hr]; field_simp; ring
  have a1 : -(γ ^ 2 * s ^ 2) = δ * β * r := by rw [hs]; field_simp
  have aux_sym_8407 : δ * t ^ 2 - γ ^ 2 = 0 := by rw [ht]; field_simp; ring
  have aux_sym_6691 : β ^ 2 * u ^ 2 = δ * γ * t := by rw [hu]; field_simp
  have h_step_40392 : auxDef_7056 δ β γ ![0, s, r, 1] := by
    constructor
    · simp; linear_combination a1
    · simp; linear_combination a2
  have h_step_36970 : auxDef_7056 δ β γ ![t, 1, 0, u] := by
    constructor
    · simp; linear_combination aux_sym_8407
    · simp; linear_combination aux_sym_6691
  have h_step_7191 : r ^ 8 = 1 := by
    have := (aux_eq_lem_8031 hδ hβ hγ h_step_40392 rfl).1; simpa using this
  have h_step_41461 : s ^ 8 = -2 := by
    have := (aux_eq_lem_8031 hδ hβ hγ h_step_40392 rfl).2; simpa using this
  have mem : ∀ y : Fin 4 → k, auxDef_7056 δ β γ y → y ∘ aux_sym_71 j ∈ auxDef_6551 (j', δ', β', γ') := by
    intro y hy
    rw [← h]; show auxDef_7056 δ β γ ((y ∘ aux_sym_71 j) ∘ aux_sym_71 j)
    rwa [aux_eq_lem_6925]
  have hj : j = j' := by
    have hA := aux_eq_lem_8031 aux_sym_5513 hβ' hγ' (mem _ h_step_40392) (by fin_cases j <;> rfl)
    fin_cases j <;> fin_cases j' <;> simp [aux_sym_71, Equiv.swap_apply_def, h_step_7191, h_step_41461] at hA ⊢ <;>
      norm_num at hA
  subst hj
  have aux_sym_9163 := mem _ h_step_40392
  have h_step_6001 := mem _ h_step_36970
  simp only [auxDef_6551, Set.mem_ofPred_eq, aux_eq_lem_6925] at aux_sym_9163 h_step_6001
  obtain ⟨h_step_17768, a2'⟩ := aux_sym_9163
  obtain ⟨h_step_50005, h_step_27774⟩ := h_step_6001
  simp at h_step_17768 a2' h_step_50005 h_step_27774
  have hr0 : r ≠ 0 := by rintro rfl; apply h_step_45916; simpa using a2
  have aux_sym_9449 : t ≠ 0 := by rintro rfl; apply h_step_29846; simpa using aux_sym_8407
  have aux_sym_1749 : β ^ 2 * δ' = β' ^ 2 * δ := by linear_combination δ' * a2 - δ * a2'
  have gg : γ ^ 2 * δ' = γ' ^ 2 * δ := by linear_combination -δ' * aux_sym_8407 + δ * h_step_50005
  have h_step_12493 : (δ' - δ) * (δ' + δ) = 0 := by linear_combination aux_sym_5513 - hδ
  rcases mul_eq_zero.1 h_step_12493 with hd | hd
  · have hd : δ' = δ := by linear_combination hd
    subst hd
    have aux_sym_6002 : β' ^ 2 = β ^ 2 := mul_right_cancel₀ h_step_31815 (by linear_combination -aux_sym_1749)
    have h_step_17185 : γ' ^ 2 = γ ^ 2 := mul_right_cancel₀ h_step_31815 (by linear_combination -gg)
    have e1 : δ' * r * (β - β') = 0 := by linear_combination -a1 + h_step_17768 + s ^ 2 * h_step_17185
    have e2 : δ' * t * (γ - γ') = 0 := by linear_combination -aux_sym_6691 + h_step_27774 - u ^ 2 * aux_sym_6002
    simp only [mul_eq_zero, h_step_31815, hr0, aux_sym_9449, false_or, sub_eq_zero] at e1 e2
    rw [e1, e2]
  · have hd : δ' = -δ := by linear_combination hd
    subst hd
    have aux_sym_6002 : β' ^ 2 = -β ^ 2 := mul_right_cancel₀ aux_sym_6035 (by linear_combination -aux_sym_1749)
    have h_step_17185 : γ' ^ 2 = -γ ^ 2 := mul_right_cancel₀ aux_sym_6035 (by linear_combination -gg)
    have e1 : δ * r * (β - β') = 0 := by linear_combination -a1 - h_step_17768 - s ^ 2 * h_step_17185
    simp only [mul_eq_zero, aux_sym_6035, hr0, false_or, sub_eq_zero] at e1
    subst e1
    exact absurd (by linear_combination (1 / 2 : k) * aux_sym_6002 : β ^ 2 = 0) (pow_ne_zero 2 h_step_45916)

theorem aux_lem_29222 [CharZero k] : Disjoint (aux_sym_51 k 8) (auxDef_556 k) := by
  rw [Set.disjoint_left]
  rintro C ⟨j, ζ, η, hζ, hη, rfl⟩ ⟨j', δ, β, γ, hδ, hβ, hγ, hC⟩
  have aux_sym_4691 : ζ ≠ 0 := by rintro rfl; norm_num at hζ
  have aux_sym_6035 : δ ≠ 0 := by rintro rfl; norm_num at hδ
  have h_step_29846 : γ ≠ 0 := by rintro rfl; norm_num at hγ
  have aux_sym_9163 : (![ζ, 1, 0, 0] ∘ aux_sym_71 j) ∈ {x : Fin 4 → k | auxDef_7056 δ β γ (x ∘ aux_sym_71 j')} := by
    rw [← hC]; show auxDef_2049 ζ η ((![ζ, 1, 0, 0] ∘ aux_sym_71 j) ∘ aux_sym_71 j)
    rw [aux_eq_lem_6925]; simp [auxDef_2049]
  obtain ⟨e1, e2⟩ := aux_sym_9163
  fin_cases j <;> fin_cases j' <;> simp [aux_sym_71, Equiv.swap_apply_def] at e1 e2 <;>
    simp_all

end AuxNs6478

open AuxNs6478 in
theorem AuxNs6478 : AuxNs4497 := by
  intro k _ _ _
  refine ⟨fun N hN => ?_, ?_, aux_lem_29222⟩
  · rw [aux_eq_lem_3461, (aux_eq_lem_14863 hN).ncard_image, Set.ncard_prod, Set.ncard_prod,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
      aux_eq_lem_1378 hN (neg_ne_zero.2 one_ne_zero)]
    ring
  · rw [aux_eq_lem_7794, aux_eq_lem_15943.ncard_image, Set.ncard_prod, Set.ncard_prod,
      Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
      aux_eq_lem_1378 two_pos (by norm_num), aux_eq_lem_1378 (by norm_num) (by norm_num)]
    norm_num

end aux_sym_5167.AuxNs2095
