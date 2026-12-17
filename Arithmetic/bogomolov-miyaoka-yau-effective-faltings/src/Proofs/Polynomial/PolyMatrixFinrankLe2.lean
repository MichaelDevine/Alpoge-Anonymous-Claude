import Proofs.IntermediateField.IntermediateFieldDerivationTrace
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291

open scoped Classical
open Polynomial

section AuxStruct209

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

private theorem le_of_local_ring_lem (hM : auxDef_6758) (hR : auxDef_6227) (P : aux_sym_9762 k F) {a : F}
    (ha : a ∈ P.R) (ha0 : a ≠ 0) (hm : (⟨a, ha⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R) :
    1 ≤ P.aux_sym_61 a := by
  by_contra h
  have h0 : 0 ≤ P.aux_sym_61 a := by
    unfold aux_sym_9762.aux_sym_61
    simp only [ha, ↓reduceIte]
    exact Int.natCast_nonneg _
  have hinv : P.aux_sym_61 a⁻¹ = 0 := by rw [P.aux_eq_lem_15486 hM ha0]; omega
  have hmem : a⁻¹ ∈ P.R := (hR k F P _).2 (Or.inr (by rw [hinv]))
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hm
  exact hm (IsUnit.of_mul_eq_one (⟨a⁻¹, hmem⟩ : P.R) (Subtype.ext (by simp [ha0])))

private theorem local_ring_mem_lem_4 (hM : auxDef_6758) (hR : auxDef_6227) (P : aux_sym_9762 k F) {a : F}
    (ha : a ∈ P.R) (ha0 : a ≠ 0) :
    (⟨a, ha⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ P.localRingDef_6 a := by
  have aux_sym_8036 : {n : ℕ | ∃ h : a ∈ P.R, (⟨a, h⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ n}.Nonempty :=
    ⟨0, ha, by simp⟩
  have hbdd : BddAbove {n : ℕ | ∃ h : a ∈ P.R, (⟨a, h⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ n} := by
    by_contra hb
    have hb' := hb
    rw [not_bddAbove_iff] at hb'
    obtain ⟨n, ⟨h', hn⟩, hn1⟩ := hb' 0
    have hm : (⟨a, ha⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R :=
      Ideal.pow_le_self (by omega) hn
    have h1 := le_of_local_ring_lem hM hR P ha ha0 hm
    have h2 : P.localRingDef_6 a = 0 := Nat.sSup_of_not_bddAbove hb
    unfold aux_sym_9762.aux_sym_61 at h1
    simp only [ha, ↓reduceIte, h2] at h1
    omega
  obtain ⟨_, h⟩ := Nat.sSup_mem aux_sym_8036 hbdd
  exact h

private theorem aux_sym_9762.aux_eq_lem_4278 (hM : auxDef_6758) (hA : auxDef_4433) (hR : auxDef_6227) (P : aux_sym_9762 k F) :
    ∃ π : F, P.aux_sym_61 π = 1 := by
  have hex : ∃ d : ℕ, ∃ a : F, a ≠ 0 ∧ P.aux_sym_61 a = d ∧ 1 ≤ d := by
    obtain ⟨x, hx⟩ : ∃ x : F, x ∉ P.R := by
      by_contra h
      push Not at h
      exact P.ne_top (eq_top_iff.2 fun x _ => h x)
    have hx0 : x ≠ 0 := fun h => hx (h ▸ P.R.zero_mem)
    have hi : x⁻¹ ∈ P.R := (P.R.mem_or_inv_mem x).resolve_left hx
    have hm : (⟨x⁻¹, hi⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨b, hb⟩ := hu.exists_right_inv
      have hb' : x⁻¹ * (b : F) = 1 := congrArg Subtype.val hb
      rw [inv_mul_eq_one₀ hx0] at hb'
      exact hx (hb' ▸ b.2)
    have h1 := le_of_local_ring_lem hM hR P hi (inv_ne_zero hx0) hm
    exact ⟨(P.aux_sym_61 x⁻¹).toNat, x⁻¹, inv_ne_zero hx0, by omega, by omega⟩
  by_contra hno
  push Not at hno
  obtain ⟨a, ha0, aux_sym_5150, aux_sym_1538⟩ := Nat.find_spec hex
  have aux_sym_5488 : 2 ≤ Nat.find hex := by
    rcases Nat.lt_or_ge (Nat.find hex) 2 with h | h
    · exact absurd (by rw [aux_sym_5150]; omega) (hno a)
    · exact h
  have aux_sym_2099 : ∀ x : P.R, x ∈ IsLocalRing.maximalIdeal P.R → P.aux_decl_218 (Nat.find hex) (x : F) := by
    intro x hx
    by_cases hx0 : (x : F) = 0
    · exact Or.inl hx0
    have h1 := le_of_local_ring_lem hM hR P x.2 hx0 hx
    have := Nat.find_min' hex ⟨(x : F), hx0, (Int.toNat_of_nonneg (by omega)).symm,
      by omega⟩
    exact Or.inr (by omega)
  have h_step_19706 : a ∈ P.R := (hR k F P a).2 (Or.inr (by omega))
  have aux_sym_2090 : (⟨a, h_step_19706⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ 2 := by
    have h := local_ring_mem_lem_4 hM hR P h_step_19706 ha0
    have hn : P.localRingDef_6 a = Nat.find hex := by
      have : P.aux_sym_61 a = P.localRingDef_6 a := by unfold aux_sym_9762.aux_sym_61; simp only [h_step_19706, ↓reduceIte]
      omega
    rw [hn] at h
    exact Ideal.pow_le_pow_right aux_sym_5488 h
  rw [pow_two] at aux_sym_2090
  have key : ∀ y : P.R, y ∈ IsLocalRing.maximalIdeal P.R * IsLocalRing.maximalIdeal P.R →
      P.aux_decl_218 (2 * Nat.find hex) (y : F) := by
    intro y hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro x hx y hy
      have := P.aux_sym_1014 hM (aux_sym_2099 x hx) (aux_sym_2099 y hy)
      rw [two_mul]
      exact this
    · intro x y hx hy
      exact hA k F P _ _ _ hx hy
  rcases key _ aux_sym_2090 with h | h
  · exact ha0 h
  · simp only at h
    omega

private theorem aux_lem_4072 (hM : auxDef_6758) (hA : auxDef_4433) (P : aux_sym_9762 k F) {r : ℤ} {a b : F}
    (ha0 : a ≠ 0) (ha : P.aux_sym_61 a = r) (hb : P.aux_decl_218 (r + 1) b) : ¬P.aux_decl_218 (r + 1) (a + b) := by
  intro h
  have h' : P.aux_decl_218 (r + 1) (a + b - b) := P.aux_sym_3675 hM hA h hb
  rw [add_sub_cancel_right] at h'
  rcases h' with h' | h'
  · exact ha0 h'
  · omega

end AuxStruct209

private theorem prod_eq_of_matrix_lem_3 {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (key : ι → ℕ ×ₗ ℕ) (h_step_2030 : Function.Injective key)
    (h : ∀ i j, key j < key i → M i j = 0) : M.charpoly = ∏ i, (X - C (M i i)) := by
  let _ : LinearOrder ι := LinearOrder.lift' key h_step_2030
  convert Matrix.charpoly_of_isUpperTriangular M (fun i j hij => h i j hij)

section Ext

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] [FiniteDimensional F E] [AuxNs699 k F] [AuxNs699 k E]

variable (F) in
private abbrev AuxNs4151 (S : Finset (aux_sym_9762 k E)) : Type := Σ Q : S, Fin (Q.1.aux_sym_5212 F)

private theorem alg_hom_lem_15 (h_step_16706 : algHomDef_252) {P : aux_sym_9762 k F} {Q : aux_sym_9762 k E} (hQ : Q.aux_sym_277 F = P)
    {n : ℤ} {d : F} (hd : P.aux_decl_218 n d) : Q.aux_decl_218 (Q.aux_sym_5212 F * n) (algebraMap F E d) := by
  rcases hd with hd | hd
  · exact Or.inl (by simp [hd])
  by_cases aux_sym_6653 : d = 0
  · exact Or.inl (by simp [aux_sym_6653])
  right
  rw [h_step_16706 k F E Q d aux_sym_6653, hQ]
  exact mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg _)

omit [AuxNs699 k F] in
private theorem ne_zero_of_finset_lem_25 (hM : auxDef_6758) (hA : auxDef_4433) (hR : auxDef_6227) (hW : finsetDef_17)
    (S : Finset (aux_sym_9762 k E)) :
    ∃ w : AuxNs4151 F S → E, ∀ i, w i ≠ 0 ∧ i.1.1.aux_sym_61 (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.aux_decl_218 (Q.aux_sym_5212 F) (w i) := by
  have h : ∀ i : AuxNs4151 F S, ∃ g : E, g ≠ 0 ∧ i.1.1.aux_sym_61 g = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.aux_decl_218 (Q.aux_sym_5212 F) g := by
    rintro ⟨⟨Q, h_step_22712⟩, j⟩
    obtain ⟨π, hπ⟩ := Q.aux_eq_lem_4278 hM hA hR
    have aux_sym_5293 : π ≠ 0 := by
      intro h
      rw [h, Q.aux_sym_210] at hπ
      omega
    obtain ⟨g, hg⟩ := hW k E S (fun Q' => if Q' = Q then π ^ (j : ℕ) else 0)
      (fun Q' => if Q' = Q then (j : ℤ) + 1 else (Q'.aux_sym_5212 F : ℤ))
    have h_step_16691 := hg Q h_step_22712
    simp only [↓reduceIte] at h_step_16691
    have h_step_26621 : Q.aux_sym_61 (π ^ (j : ℕ)) = (j : ℤ) := by rw [Q.aux_lem_108 hM aux_sym_5293, hπ, mul_one]
    have hsplit : g = π ^ (j : ℕ) + (g - π ^ (j : ℕ)) := by ring
    have hnot := aux_lem_4072 hM hA Q (pow_ne_zero _ aux_sym_5293) h_step_26621 h_step_16691
    rw [← hsplit] at hnot
    have aux_sym_1561 : Q.aux_decl_218 (j : ℤ) g := by
      rw [hsplit]
      exact hA k E Q _ _ _ (Or.inr h_step_26621.ge) (Q.aux_lem_27824 (by omega) h_step_16691)
    have hg0 : g ≠ 0 := fun h0 => hnot (Or.inl h0)
    refine ⟨g, hg0, ?_, ?_⟩
    · rcases aux_sym_1561 with h0 | h0
      · exact absurd h0 hg0
      · have : ¬((j : ℤ) + 1 ≤ Q.aux_sym_61 g) := fun h1 => hnot (Or.inr h1)
        simp only
        omega
    · intro Q' hQ' aux_sym_8036
      have := hg Q' hQ'
      simp only [aux_sym_8036, ↓reduceIte, sub_zero] at this
      exact this
  choose w hw using h
  exact ⟨w, hw⟩

variable {P : aux_sym_9762 k F} {S : Finset (aux_sym_9762 k E)} {w : AuxNs4151 F S → E}

omit [AuxNs699 k F] in
private theorem aux_lem_23311 (hw : ∀ i, w i ≠ 0 ∧ i.1.1.aux_sym_61 (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.aux_decl_218 (Q.aux_sym_5212 F) (w i)) (i : AuxNs4151 F S) (Q : aux_sym_9762 k E)
    (hQ : Q ∈ S) : Q.aux_decl_218 0 (w i) := by
  by_cases h : Q = i.1.1
  · subst h
    exact Or.inr (by rw [(hw i).2.1]; exact Int.natCast_nonneg _)
  · exact Q.aux_lem_27824 (Int.natCast_nonneg _) ((hw i).2.2 Q hQ h)

omit [AuxNs699 k F] in
private theorem eq_zero_of_alg_hom_sum_lem_4 (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173)
    (hw : ∀ i, w i ≠ 0 ∧ i.1.1.aux_sym_61 (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.aux_decl_218 (Q.aux_sym_5212 F) (w i))
    (c : AuxNs4151 F S → k) (Q : S) (m : ℕ) (hm : m ≤ Q.1.aux_sym_5212 F)
    (h : Q.1.aux_decl_218 m (∑ i, algebraMap k E (c i) * w i)) (j : Fin (Q.1.aux_sym_5212 F)) (hj : (j : ℕ) < m) :
    c ⟨Q, j⟩ = 0 := by
  by_contra hc
  have hex : ∃ n : ℕ, ∃ hn : n < Q.1.aux_sym_5212 F, c ⟨Q, ⟨n, hn⟩⟩ ≠ 0 ∧ n < m := ⟨j, j.2, hc, hj⟩
  obtain ⟨hnlt, aux_sym_7077, hnm⟩ := Nat.find_spec hex
  set n := Nat.find hex with h_step_51294
  set i0 : AuxNs4151 F S := ⟨Q, ⟨n, hnlt⟩⟩ with aux_sym_8999
  have h_step_12352 : Q.1.aux_decl_218 ((n : ℤ) + 1)
      (∑ i ∈ Finset.univ.erase i0, algebraMap k E (c i) * w i) := by
    apply Q.1.sum_mem_of_finset_lem_38 hA
    intro i hi
    have hii : i ≠ i0 := Finset.ne_of_mem_erase hi
    obtain ⟨Q', j'⟩ := i
    by_cases hQ : Q' = Q
    · subst hQ
      by_cases hc' : c ⟨Q', j'⟩ = 0
      · rw [hc', map_zero, zero_mul]
        exact Or.inl rfl
      · have hj' : n < (j' : ℕ) := by
          have aux_sym_8036 : (j' : ℕ) ≠ n := fun h => hii (by rw [aux_sym_8999, show j' = ⟨n, hnlt⟩ from Fin.ext h])
          by_contra hlt
          have := Nat.find_min' hex ⟨j'.2, hc', by omega⟩
          omega
        right
        rw [Q'.1.alg_hom_eq_lem_51 hM hC hc', (hw ⟨Q', j'⟩).2.1]
        simp only
        omega
    · have aux_sym_1561 := (hw ⟨Q', j'⟩).2.2 Q.1 Q.2 (fun h => hQ (Subtype.ext h.symm))
      have := Q.1.aux_sym_1014 hM (Q.1.aux_sym_1816 hC (c ⟨Q', j'⟩)) aux_sym_1561
      rw [zero_add] at this
      exact Q.1.aux_lem_27824 (by omega) this
  have hlead : Q.1.aux_sym_61 (algebraMap k E (c i0) * w i0) = (n : ℤ) := by
    rw [Q.1.alg_hom_eq_lem_51 hM hC aux_sym_7077, (hw i0).2.1]
  have h_step_25190 : Q.1.aux_decl_218 ((n : ℤ) + 1) (∑ i, algebraMap k E (c i) * w i) :=
    Q.1.aux_lem_27824 (by omega) h
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)] at h_step_25190
  exact aux_lem_4072 hM hA Q.1
    (mul_ne_zero ((_root_.map_ne_zero _).2 aux_sym_7077) (hw i0).1) hlead h_step_12352 h_step_25190

private theorem eq_zero_of_alg_hom_sum_lem_2 (h_step_16706 : algHomDef_252) (hV : algHomDef_121) (hM : auxDef_6758) (hA : auxDef_4433)
    (hC : algHomDef_173) (hS : ∀ Q, Q.aux_sym_277 F = P ↔ Q ∈ S)
    (hw : ∀ i, w i ≠ 0 ∧ i.1.1.aux_sym_61 (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.aux_decl_218 (Q.aux_sym_5212 F) (w i))
    (b : AuxNs4151 F S → F) (hb : ∀ i, P.aux_decl_218 0 (b i)) (Q : S) (m : ℕ) (hm : m ≤ Q.1.aux_sym_5212 F)
    (h : Q.1.aux_decl_218 m (∑ i, algebraMap F E (b i) * w i)) (j : Fin (Q.1.aux_sym_5212 F)) (hj : (j : ℕ) < m) :
    P.val (b ⟨Q, j⟩) = 0 := by
  refine eq_zero_of_alg_hom_sum_lem_4 hM hA hC hw (fun i => P.val (b i)) Q m hm ?_ j hj
  have hsplit : ∑ i, algebraMap k E (P.val (b i)) * w i = ∑ i, algebraMap F E (b i) * w i -
      ∑ i, algebraMap F E (b i - algebraMap k F (P.val (b i))) * w i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sub, ← IsScalarTower.algebraMap_apply]
    ring
  rw [hsplit]
  refine Q.1.aux_sym_3675 hM hA h (Q.1.aux_lem_27824 (by omega : (m : ℤ) ≤ Q.1.aux_sym_5212 F)
    (Q.1.sum_mem_of_finset_lem_38 hA _ _ _ fun i _ => ?_))
  have h1 := alg_hom_lem_15 h_step_16706 ((hS Q.1).2 Q.2) (P.aux_sym_1310 hV (hb i))
  have h2 := aux_lem_23311 hw i Q.1 Q.2
  have := Q.1.aux_sym_1014 hM h1 h2
  rwa [mul_one, add_zero] at this

private theorem of_alg_hom_sum_lem_3 (h_step_16706 : algHomDef_252) (hV : algHomDef_121) (hM : auxDef_6758) (hA : auxDef_4433)
    (hC : algHomDef_173) (hS : ∀ Q, Q.aux_sym_277 F = P ↔ Q ∈ S)
    (hw : ∀ i, w i ≠ 0 ∧ i.1.1.aux_sym_61 (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.aux_decl_218 (Q.aux_sym_5212 F) (w i))
    {z : F} (hz : P.aux_sym_61 z = 1) (a : AuxNs4151 F S → F)
    (ha : ∀ Q ∈ S, Q.aux_decl_218 0 (∑ i, algebraMap F E (a i) * w i)) (i : AuxNs4151 F S) :
    P.aux_decl_218 0 (a i) := by
  by_contra hneg
  let g : AuxNs4151 F S → ℤ := fun i => if a i = 0 then 0 else P.aux_sym_61 (a i)
  obtain ⟨i0, -, aux_sym_8999⟩ := Finset.exists_min_image Finset.univ g ⟨i, Finset.mem_univ i⟩
  have hai : a i ≠ 0 := fun h => hneg (Or.inl h)
  have hgi : g i < 0 := by
    simp only [g, hai, ↓reduceIte]
    exact lt_of_not_ge fun h => hneg (Or.inr h)
  have hr : g i0 < 0 := lt_of_le_of_lt (aux_sym_8999 i (Finset.mem_univ _)) hgi
  have ha0 : a i0 ≠ 0 := by
    intro h
    simp [g, h] at hr
  have h_step_52608 : g i0 = P.aux_sym_61 (a i0) := by simp only [g, ha0, ↓reduceIte]
  have h_step_18726 : z ≠ 0 := by
    intro h
    rw [h, P.aux_sym_210] at hz
    omega
  set N := (-(g i0)).toNat with h_step_11421
  have hN : (N : ℤ) = -(g i0) := Int.toNat_of_nonneg (by omega)
  let b : AuxNs4151 F S → F := fun i => z ^ N * a i
  have hb : ∀ i, P.aux_decl_218 0 (b i) := by
    intro i'
    by_cases h : a i' = 0
    · exact Or.inl (by simp [b, h])
    · right
      simp only [b]
      rw [hM k F P _ _ (pow_ne_zero _ h_step_18726) h, P.aux_lem_108 hM h_step_18726, hz]
      have := aux_sym_8999 i' (Finset.mem_univ _)
      simp only [g, h, ↓reduceIte] at this
      omega
  have hsum : ∀ Q ∈ S, Q.aux_decl_218 (Q.aux_sym_5212 F) (∑ i, algebraMap F E (b i) * w i) := by
    intro Q hQ
    have heq : ∑ i, algebraMap F E (b i) * w i =
        algebraMap F E (z ^ N) * ∑ i, algebraMap F E (a i) * w i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [b, map_mul]
      ring
    rw [heq]
    have h_step_46842 : P.aux_decl_218 (N : ℤ) (z ^ N) := Or.inr (by rw [P.aux_lem_108 hM h_step_18726, hz, mul_one])
    have h1 := alg_hom_lem_15 h_step_16706 ((hS Q).2 hQ) h_step_46842
    have := Q.aux_sym_1014 hM h1 (ha Q hQ)
    rw [add_zero] at this
    refine Q.aux_lem_27824 ?_ this
    have : (1 : ℤ) ≤ N := by omega
    nlinarith [Int.natCast_nonneg (Q.aux_sym_5212 F)]
  have aux_sym_1515 : P.val (b i0) = 0 :=
    eq_zero_of_alg_hom_sum_lem_2 h_step_16706 hV hM hA hC hS hw b hb i0.1 (i0.1.1.aux_sym_5212 F) le_rfl
      (hsum _ i0.1.2) i0.2 i0.2.2
  have h1 : P.aux_decl_218 1 (b i0) := by
    have := P.aux_sym_1310 hV (hb i0)
    rwa [aux_sym_1515, map_zero, sub_zero] at this
  rcases h1 with h | h
  · exact ha0 (by simpa [b, pow_ne_zero _ h_step_18726] using h)
  · simp only [b] at h
    rw [hM k F P _ _ (pow_ne_zero _ h_step_18726) ha0, P.aux_lem_108 hM h_step_18726, hz] at h
    omega

private theorem lin_indep_lem_39 (h_step_16706 : algHomDef_252) (hV : algHomDef_121) (hM : auxDef_6758)
    (hA : auxDef_4433) (hC : algHomDef_173) (hS : ∀ Q, Q.aux_sym_277 F = P ↔ Q ∈ S)
    (hw : ∀ i, w i ≠ 0 ∧ i.1.1.aux_sym_61 (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.aux_decl_218 (Q.aux_sym_5212 F) (w i))
    {z : F} (hz : P.aux_sym_61 z = 1) : LinearIndependent F w := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i0
  by_contra aux_sym_8036
  have h_step_18726 : z ≠ 0 := by
    intro h
    rw [h, P.aux_sym_210] at hz
    omega
  let a : AuxNs4151 F S → F := fun i => (g i0 * z)⁻¹ * g i
  have ha : ∀ Q ∈ S, Q.aux_decl_218 0 (∑ i, algebraMap F E (a i) * w i) := by
    intro Q _
    left
    have heq : ∑ i, algebraMap F E (a i) * w i =
        algebraMap F E ((g i0 * z)⁻¹) * ∑ i, g i • w i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [a, map_mul, Algebra.smul_def]
      ring
    rw [heq, hg, mul_zero]
  have h := of_alg_hom_sum_lem_3 h_step_16706 hV hM hA hC hS hw hz a ha i0
  have hai : a i0 = z⁻¹ := by
    simp only [a]
    field_simp
  rw [hai] at h
  rcases h with h | h
  · exact inv_ne_zero h_step_18726 h
  · rw [P.aux_eq_lem_15486 hM h_step_18726, hz] at h
    omega

private theorem poly_linear_map_mem_lem (h_step_16706 : algHomDef_252) (hV : algHomDef_121) (hM : auxDef_6758) (hA : auxDef_4433)
    (hC : algHomDef_173) (hR : auxDef_6227) (hS : ∀ Q, Q.aux_sym_277 F = P ↔ Q ∈ S)
    (hw : ∀ i, w i ≠ 0 ∧ i.1.1.aux_sym_61 (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.aux_decl_218 (Q.aux_sym_5212 F) (w i))
    {z : F} (hz : P.aux_sym_61 z = 1) (B : Module.Basis (AuxNs4151 F S) F E) (hB : ∀ i, B i = w i)
    (f : E) (hf : ∀ Q ∈ S, Q.aux_decl_218 0 f) :
    (∀ i, P.aux_decl_218 0 ((LinearMap.mulLeft F f).charpoly.coeff i)) ∧
      ∑ i ∈ Finset.range ((LinearMap.mulLeft F f).charpoly.natDegree + 1),
          C (P.val ((LinearMap.mulLeft F f).charpoly.coeff i)) * X ^ i =
        ∏ Q ∈ S, (X - C (Q.val f)) ^ Q.aux_sym_5212 F := by
  set A := LinearMap.toMatrix B B (LinearMap.mulLeft F f) with h_step_53407
  have hχ : A.charpoly = (LinearMap.mulLeft F f).charpoly := LinearMap.charpoly_toMatrix _ B
  have hcol : ∀ j, f * w j = ∑ i, algebraMap F E (A i j) * w i := by
    intro j
    calc f * w j = ∑ i, B.repr (f * w j) i • B i := (B.sum_repr _).symm
      _ = ∑ i, algebraMap F E (A i j) * w i := by
        simp [A, hB, Algebra.smul_def, Algebra.leftMulMatrix_eq_repr_mul]
  have hAint : ∀ i j, P.aux_decl_218 0 (A i j) := by
    intro i j
    refine of_alg_hom_sum_lem_3 h_step_16706 hV hM hA hC hS hw hz (fun i => A i j) (fun Q hQ => ?_) i
    rw [← hcol j]
    have := Q.aux_sym_1014 hM (hf Q hQ) (aux_lem_23311 hw j Q hQ)
    rwa [add_zero] at this
  let A' : Matrix (AuxNs4151 F S) (AuxNs4151 F S) P.R :=
    Matrix.of fun i j => ⟨A i j, (hR k F P _).2 (hAint i j)⟩
  have h_step_41257 : A'.map P.R.subtype = A := by
    ext i j
    rfl
  let φ : P.R →+* k :=
    { toFun := fun x => P.val (x : F)
      map_one' := by simpa using P.alg_hom_eq_lem_71 hM hA hC hV 1
      map_mul' := fun x y => by
        show P.val ((x : F) * y) = P.val x * P.val y
        exact P.aux_lem_585 hM hA hC hV ((hR k F P x).1 x.2) ((hR k F P y).1 y.2)
      map_zero' := by simpa using P.alg_hom_eq_lem_71 hM hA hC hV 0
      map_add' := fun x y => by
        show P.val ((x : F) + y) = P.val x + P.val y
        exact P.aux_lem_530 hM hA hC hV ((hR k F P x).1 x.2) ((hR k F P y).1 y.2) }
  have hcoeff : ∀ i, (LinearMap.mulLeft F f).charpoly.coeff i = ((A'.charpoly.coeff i : P.R) : F) := by
    intro i
    rw [← hχ, ← h_step_41257, Matrix.charpoly_map, Polynomial.coeff_map]
    rfl
  refine ⟨fun i => by rw [hcoeff]; exact (hR k F P _).1 (Subtype.mem _), ?_⟩
  have aux_sym_8921 : (LinearMap.mulLeft F f).charpoly.natDegree = Fintype.card (AuxNs4151 F S) := by
    rw [← hχ]
    exact Matrix.charpoly_natDegree_eq_dim A
  have h1 : ∑ i ∈ Finset.range ((LinearMap.mulLeft F f).charpoly.natDegree + 1),
      C (P.val ((LinearMap.mulLeft F f).charpoly.coeff i)) * X ^ i = (A'.map φ).charpoly := by
    rw [Matrix.charpoly_map]
    rw [Polynomial.as_sum_range_C_mul_X_pow' (A'.charpoly.map φ)
      (n := (LinearMap.mulLeft F f).charpoly.natDegree + 1) ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.coeff_map, hcoeff]
      rfl
    · calc (A'.charpoly.map φ).natDegree ≤ A'.charpoly.natDegree := natDegree_map_le
        _ = Fintype.card (AuxNs4151 F S) := Matrix.charpoly_natDegree_eq_dim A'
        _ < _ := by omega
  have hentry : ∀ r i, (A'.map φ) r i = P.val (A r i) := fun r i => rfl
  have hoff : ∀ r i : AuxNs4151 F S, r.1 ≠ i.1 → P.val (A r i) = 0 := by
    intro r i hri
    refine eq_zero_of_alg_hom_sum_lem_2 h_step_16706 hV hM hA hC hS hw (fun r => A r i) (fun r => hAint r i) r.1
      (r.1.1.aux_sym_5212 F) le_rfl ?_ r.2 r.2.2
    rw [← hcol i]
    have := r.1.1.aux_sym_1014 hM (hf r.1.1 r.1.2)
      ((hw i).2.2 r.1.1 r.1.2 (fun h => hri (Subtype.ext h)))
    rwa [zero_add] at this
  have h_step_8435 : ∀ (Q : S) (l j : Fin (Q.1.aux_sym_5212 F)), (j : ℕ) ≤ l →
      P.val (A ⟨Q, j⟩ ⟨Q, l⟩ - if j = l then algebraMap k F (Q.1.val f) else 0) = 0 := by
    intro Q l j hjl
    let c := Q.1.val f
    let i : AuxNs4151 F S := ⟨Q, l⟩
    let b : AuxNs4151 F S → F := fun r => A r i - if r = i then algebraMap k F c else 0
    have hb : ∀ r, P.aux_decl_218 0 (b r) := fun r => by
      refine P.aux_sym_3675 hM hA (hAint r i) ?_
      split_ifs
      · exact P.aux_sym_1816 hC c
      · exact Or.inl rfl
    have hsum : ∑ r, algebraMap F E (b r) * w r = (f - algebraMap k E c) * w i := by
      simp only [b, map_sub, sub_mul, Finset.sum_sub_distrib, ← hcol i, apply_ite (algebraMap F E),
        map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← IsScalarTower.algebraMap_apply]
    have aux_sym_1561 : Q.1.aux_decl_218 ((l : ℕ) + 1 : ℕ) (∑ r, algebraMap F E (b r) * w r) := by
      rw [hsum]
      have h1 := Q.1.aux_sym_1310 hV (hf Q.1 Q.2)
      have h2 : Q.1.aux_decl_218 ((l : ℕ) : ℤ) (w i) := Or.inr (hw i).2.1.ge
      have := Q.1.aux_sym_1014 hM h1 h2
      push_cast
      rwa [add_comm] at this
    have := eq_zero_of_alg_hom_sum_lem_2 h_step_16706 hV hM hA hC hS hw b hb Q ((l : ℕ) + 1) l.2 aux_sym_1561 j
      (by omega)
    simpa [b, i, Sigma.mk.injEq] using this
  have aux_sym_8976 : ∀ (Q : S) (l j : Fin (Q.1.aux_sym_5212 F)), (j : ℕ) < l → P.val (A ⟨Q, j⟩ ⟨Q, l⟩) = 0 := by
    intro Q l j hjl
    have := h_step_8435 Q l j hjl.le
    have aux_sym_8036 : j ≠ l := fun h => by rw [h] at hjl; exact lt_irrefl _ hjl
    simpa [aux_sym_8036] using this
  have hdiag : ∀ i : AuxNs4151 F S, P.val (A i i) = i.1.1.val f := by
    rintro ⟨Q, l⟩
    have h0 := h_step_8435 Q l l le_rfl
    simp only [↓reduceIte] at h0
    have hsub : A ⟨Q, l⟩ ⟨Q, l⟩ = (A ⟨Q, l⟩ ⟨Q, l⟩ - algebraMap k F (Q.1.val f)) +
        algebraMap k F (Q.1.val f) := by ring
    rw [hsub, P.aux_lem_530 hM hA hC hV (P.aux_sym_3675 hM hA (hAint _ _) (P.aux_sym_1816 hC _))
      (P.aux_sym_1816 hC _), h0, P.alg_hom_eq_lem_71 hM hA hC hV, zero_add]
  let key : AuxNs4151 F S → ℕ ×ₗ ℕ := fun i => toLex ((S.equivFin i.1 : ℕ), (i.2 : ℕ))
  have h_step_2030 : Function.Injective key := by
    rintro ⟨Q, j⟩ ⟨Q', j'⟩ h
    simp only [key, toLex_inj, Prod.mk.injEq] at h
    obtain rfl : Q = Q' := S.equivFin.injective (Fin.ext h.1)
    obtain rfl : j = j' := Fin.ext h.2
    rfl
  have h_step_35581 : ∀ i r, key r < key i → (A'.map φ).transpose i r = 0 := by
    rintro ⟨Q, l⟩ ⟨Q', j⟩ hlt
    rw [Matrix.transpose_apply, hentry]
    by_cases hQ : Q' = Q
    · subst hQ
      apply aux_sym_8976
      simpa only [key, Prod.Lex.toLex_lt_toLex, lt_self_iff_false, true_and, false_or] using hlt
    · exact hoff _ _ hQ
  rw [h1, ← Matrix.charpoly_transpose, prod_eq_of_matrix_lem_3 _ key h_step_2030 h_step_35581]
  simp only [Matrix.transpose_apply, hentry, hdiag]
  rw [Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact Finset.prod_coe_sort S (fun Q => (X - C (Q.val f)) ^ Q.aux_sym_5212 F)

end Ext

theorem aux_lem_21417 : auxDef_11320 := by
  intro hSR h_step_16706 _ _ hV hM hA hC hR hW k F E _ _ _ _ _ _ _ _ _ _ P f hf
  obtain ⟨S, hS, hsum⟩ := hSR k F E P
  obtain ⟨z, hz⟩ := P.aux_eq_lem_4278 hM hA hR
  obtain ⟨w, hw⟩ := ne_zero_of_finset_lem_25 (F := F) hM hA hR hW S
  have hli := lin_indep_lem_39 h_step_16706 hV hM hA hC hS hw hz
  have hcard : Fintype.card (AuxNs4151 F S) = Module.finrank F E := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort S (fun Q => Q.aux_sym_5212 F)]
    exact hsum
  exact ⟨S, hS, poly_linear_map_mem_lem h_step_16706 hV hM hA hC hR hS hw hz
    (basisOfLinearIndependentOfCardEqFinrank' w hli hcard) (fun i => by simp) f
    (fun Q hQ => hf Q ((hS Q).2 hQ))⟩

end aux_sym_5167.AuxNs6291
