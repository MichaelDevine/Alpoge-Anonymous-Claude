import Mathlib
import Proofs.MvPolynomial.MvpolyIdealAlgHom4
import Proofs.Topology.ComplexFilterDistLt

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.E.AuxNs3797

open aux_sym_1422

noncomputable section

theorem of_matrix_det_lem_64 {g : Matrix (Fin 2) (Fin 2) ℤ} {N : ℕ} (hg : aux_sym_1422.J.AuxNs369 g)
    (hd : g.det = (N : ℤ)) (h2 : 2 ≤ N) : aux_sym_1422.H.matrixDef_149 g := by
  rintro ⟨m, rfl⟩
  have hu : IsUnit m := hg m (fun a b => by
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs <;> simp)
  have aux_sym_6395 : (Matrix.scalar (Fin 2) m).det = m * m := by
    rw [Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two]
  rw [aux_sym_6395] at hd
  rcases Int.isUnit_iff.mp hu with rfl | rfl <;> omega

theorem mem_of_complex_lem_147 (aux_sym_5952 : aux_sym_1422.J.matrixDetComplexDef_32) {n : ℕ} (P : AuxStruct203 n) (i k i' k' : Fin n) (X : ℝ) {u : ℂ}
    (hu : u ∈ R) {N N' : ℕ} (hN : (N : ℝ) ≤ X) (hN' : (N' : ℝ) ≤ X)
    (hr : AuxNs297 N (aux_sym_3524 (P.β u)) i k) (hr' : AuxNs297 N' (aux_sym_3524 (P.β u)) i' k') :
    u ∈ aux_sym_1422.H.matrixDetComplexDef_30 P i k i' k' X := by
  have hc : ∀ m, P.β u m ∈ AuxNs14 := fun m => aux_sym_1422.P.AuxNs1651.mem_of_complex_lem_175 P (aux_subset_lem_185 hu) m
  obtain ⟨g, hg, hgd, hgm⟩ := aux_sym_5952 N _ _ (hc i) (hc k) hr.1
  obtain ⟨g', hg', h_step_16381, h_step_15236⟩ := aux_sym_5952 N' _ _ (hc i') (hc k') hr'.1
  refine ⟨hu, g, g', ?_, ?_, hgm, h_step_15236, fun h => of_matrix_det_lem_64 hg hgd (hr.2 h),
    fun h => of_matrix_det_lem_64 hg' h_step_16381 (hr'.2 h)⟩
  · rw [hgd]; push_cast; exact hN
  · rw [h_step_16381]; push_cast; exact hN'

theorem aux_eq_lem_16264 {n : ℕ} (C : AuxStruct209 n) (i k i' k' : Fin n) (X : ℝ) :
    complexDef_402 C i k i' k' X = complexDef_402 C i' k' i k X := by
  ext x
  constructor
  · rintro ⟨hx, N, N', h1, h2, h3, h4⟩
    exact ⟨hx, N', N, h2, h1, h4, h3⟩
  · rintro ⟨hx, N, N', h1, h2, h3, h4⟩
    exact ⟨hx, N', N, h2, h1, h4, h3⟩

theorem eq_of_finset_lem_379 {n : ℕ} (S : Finset (Fin n)) (i k i' k' : Fin n) :
    aux_sym_1422.H.AuxNs78 S i k i' k' = aux_sym_1422.H.AuxNs78 S i' k' i k := by
  unfold aux_sym_1422.H.AuxNs78
  congr 1
  ext a
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem aux_le_lem_10131 (h_step_25930 : aux_sym_1422.P.aux_sym_2651) (aux_sym_5952 : aux_sym_1422.J.matrixDetComplexDef_32) (h_step_17607 : aux_sym_1422.H.aux_sym_428) {n : ℕ} (C : AuxStruct209 n)
    (i k i' k' v1 v2 : Fin n)
    (h_step_23585 : ∀ P : AuxStruct203 n, Over P C → Indep P (aux_sym_1422.H.AuxNs78 C.S i k i' k'))
    (h_step_20312 : v1 ∈ C.S) (hv1 : v1 = i ∨ v1 = k) (h_step_33785 : v1 ≠ i') (h_step_28602 : v1 ≠ k')
    (h_step_23446 : v2 ∈ C.S) (aux_sym_3543 : v2 = i' ∨ v2 = k') (ε : ℝ) (hε : 0 < ε) :
    ∃ C0 : ℝ, ∀ X : ℝ, 1 ≤ X →
      (complexDef_402 C i k i' k' X).Finite ∧ ((complexDef_402 C i k i' k' X).ncard : ℝ) ≤ C0 * X ^ ε := by
  classical
  obtain ⟨B, h_step_19817, h_step_1525, aux_sym_1489, hV0, hcov⟩ := h_step_25930 n C ⟨v1, h_step_20312⟩
  have hH : ∀ β ∈ B, ∃ Cb : ℝ, ∀ X : ℝ, 1 ≤ X →
      (aux_sym_1422.H.matrixDetComplexDef_30 β i k i' k' X).Finite ∧
        ((aux_sym_1422.H.matrixDetComplexDef_30 β i k i' k' X).ncard : ℝ) ≤ Cb * X ^ ε := fun β hβ =>
    h_step_17607 n β C.S i k i' k' v1 v2 (fun k₀ hk₀ => ((h_step_1525 β hβ).2.1 k₀ hk₀).2)
      (h_step_23585 β (h_step_1525 β hβ)) h_step_20312 hv1 h_step_33785 h_step_28602 h_step_23446 aux_sym_3543 ε hε
  choose! Cb h_step_8670 using hH
  set s : Finset (AuxStruct203 n) := h_step_19817.toFinset with hs
  refine ⟨(aux_sym_1489.ncard : ℝ) + ∑ β ∈ s, max (Cb β) 0, fun X hX => ?_⟩
  set W : Set (Fin n → ℂ) :=
    aux_sym_1489 ∪ ⋃ β ∈ s, (fun u => aux_sym_3524 (β.β u)) '' aux_sym_1422.H.matrixDetComplexDef_30 β i k i' k' X with hW
  have hsub : complexDef_402 C i k i' k' X ⊆ W := by
    rintro x ⟨hxV, N, N', hN, hN', hr, hr'⟩
    rcases hcov hxV with hx0 | hx
    · exact Or.inl hx0
    · right
      simp only [Set.mem_iUnion] at hx
      obtain ⟨β, hβ, z, ⟨u, hu, rfl⟩, rfl⟩ := hx
      exact Set.mem_biUnion (h_step_19817.mem_toFinset.2 hβ) ⟨u, mem_of_complex_lem_147 aux_sym_5952 β i k i' k' X hu hN hN' hr hr', rfl⟩
  have h_step_17388 : ∀ β ∈ s, ((fun u => aux_sym_3524 (β.β u)) '' aux_sym_1422.H.matrixDetComplexDef_30 β i k i' k' X).Finite :=
    fun β hβ => ((h_step_8670 β (h_step_19817.mem_toFinset.1 hβ) X hX).1).image _
  have h_step_21607 : (⋃ β ∈ s, (fun u => aux_sym_3524 (β.β u)) '' aux_sym_1422.H.matrixDetComplexDef_30 β i k i' k' X).Finite :=
    Set.Finite.biUnion s.finite_toSet fun β hβ => h_step_17388 β hβ
  have h_step_47003 : W.Finite := hV0.union h_step_21607
  refine ⟨h_step_47003.subset hsub, ?_⟩
  have h1 : (complexDef_402 C i k i' k' X).ncard ≤ W.ncard := Set.ncard_le_ncard hsub h_step_47003
  have h2 : W.ncard ≤ aux_sym_1489.ncard +
      (⋃ β ∈ s, (fun u => aux_sym_3524 (β.β u)) '' aux_sym_1422.H.matrixDetComplexDef_30 β i k i' k' X).ncard :=
    Set.ncard_union_le _ _
  have h3 := Finset.set_ncard_biUnion_le s
    (fun β => (fun u => aux_sym_3524 (β.β u)) '' aux_sym_1422.H.matrixDetComplexDef_30 β i k i' k' X)
  have h4 : ∀ β ∈ s, (((fun u => aux_sym_3524 (β.β u)) '' aux_sym_1422.H.matrixDetComplexDef_30 β i k i' k' X).ncard : ℝ) ≤
      max (Cb β) 0 * X ^ ε := by
    intro β hβ
    have hb := h_step_8670 β (h_step_19817.mem_toFinset.1 hβ) X hX
    have hi : ((fun u => aux_sym_3524 (β.β u)) '' aux_sym_1422.H.matrixDetComplexDef_30 β i k i' k' X).ncard ≤
        (aux_sym_1422.H.matrixDetComplexDef_30 β i k i' k' X).ncard := Set.ncard_image_le hb.1
    have hXe : 0 ≤ X ^ ε := Real.rpow_nonneg (by linarith) ε
    calc (((fun u => aux_sym_3524 (β.β u)) '' aux_sym_1422.H.matrixDetComplexDef_30 β i k i' k' X).ncard : ℝ)
        ≤ (aux_sym_1422.H.matrixDetComplexDef_30 β i k i' k' X).ncard := by exact_mod_cast hi
      _ ≤ Cb β * X ^ ε := hb.2
      _ ≤ max (Cb β) 0 * X ^ ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hXe
  have hX1 : (1 : ℝ) ≤ X ^ ε := Real.one_le_rpow hX hε.le
  have h5 : ((complexDef_402 C i k i' k' X).ncard : ℝ) ≤ (aux_sym_1489.ncard : ℝ) +
      ∑ β ∈ s, (((fun u => aux_sym_3524 (β.β u)) '' aux_sym_1422.H.matrixDetComplexDef_30 β i k i' k' X).ncard : ℝ) := by
    have := h1.trans (h2.trans (Nat.add_le_add_left h3 _))
    exact_mod_cast this
  calc ((complexDef_402 C i k i' k' X).ncard : ℝ)
      ≤ (aux_sym_1489.ncard : ℝ) +
        ∑ β ∈ s, (((fun u => aux_sym_3524 (β.β u)) '' aux_sym_1422.H.matrixDetComplexDef_30 β i k i' k' X).ncard : ℝ) := h5
    _ ≤ (aux_sym_1489.ncard : ℝ) * X ^ ε + ∑ β ∈ s, max (Cb β) 0 * X ^ ε := by
        gcongr with β hβ
        · exact le_mul_of_one_le_right (Nat.cast_nonneg _) hX1
        · exact h4 β hβ
    _ = ((aux_sym_1489.ncard : ℝ) + ∑ β ∈ s, max (Cb β) 0) * X ^ ε := by
        rw [add_mul, Finset.sum_mul]

theorem of_complex_lem_424 (h_step_49493 : aux_sym_1422.J.complexDef_616) {n : ℕ} (C : AuxStruct209 n) (T : Fin n → Prop)
    (h_step_35176 : ∀ a, T a → a ∉ C.S → ¬ complexDef_637 (C.c a))
    (h_step_7053 : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ complexDef_349 N (C.c a) (C.c b))
    {x : Fin n → ℂ} (hx : x ∈ C.V) {a b : Fin n} (ha : T a) (hb : T b) (haS : a ∉ C.S)
    (h_step_23559 : b ∉ C.S) {M : ℕ} (hr : AuxNs297 M x a b) : False := by
  have hxa : x a = C.c a := C.const a haS x hx
  have hxb : x b = C.c b := C.const b h_step_23559 x hx
  have hm := hr.1
  rw [hxa, hxb] at hm
  by_cases hab : a = b
  · subst hab
    exact h_step_35176 a ha haS ((h_step_49493 _).2 ⟨M, hr.2 rfl, hm⟩)
  · exact h_step_7053 a b ha hb haS h_step_23559 hab M hm

theorem aux_sym_216 (h_step_21458 : aux_sym_1422.J.auxDef_9925) (h_step_49493 : aux_sym_1422.J.complexDef_616) {n : ℕ} (C : AuxStruct209 n) (T : Fin n → Prop)
    (h_step_35176 : ∀ a, T a → a ∉ C.S → ¬ complexDef_637 (C.c a))
    (h_step_7053 : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ complexDef_349 N (C.c a) (C.c b))
    (i k i' k' : Fin n) (hTi : T i) (h_step_35489 : T k) (h_step_35602 : T i') (h_step_50441 : T k')
    {x : Fin n → ℂ} (hx : x ∈ C.V) {N N' : ℕ} (hr : AuxNs297 N x i k) (hr' : AuxNs297 N' x i' k')
    (a v : Fin n) (ha : a = i ∨ a = k) (aux_sym_4153 : a ≠ i') (aux_sym_2090 : a ≠ k') (haS : a ∉ C.S)
    (h_step_36671 : v ∈ C.S) (aux_sym_6589 : v = i ∨ v = k) (hv' : v = i' ∨ v = k')
    (h_step_14939 : ∀ w ∈ C.S, (w = i' ∨ w = k') → (w = i ∨ w = k)) : False := by
  have h_step_31216 : T a := by rcases ha with rfl | rfl <;> assumption
  have hav : a ≠ v := fun h => haS (h ▸ h_step_36671)
  have hva : complexDef_349 N (x v) (x a) := by
    rcases ha with rfl | rfl <;> rcases aux_sym_6589 with rfl | rfl
    · exact absurd rfl hav
    · exact h_step_21458.1 _ _ _ hr.1
    · exact hr.1
    · exact absurd rfl hav
  obtain ⟨a', ha', h_step_30672, hrefl⟩ : ∃ a', (a' = i' ∨ a' = k') ∧ complexDef_349 N' (x v) (x a') ∧
      (v = a' → 2 ≤ N') := by
    rcases hv' with rfl | rfl
    · exact ⟨k', Or.inr rfl, hr'.1, hr'.2⟩
    · exact ⟨i', Or.inl rfl, h_step_21458.1 _ _ _ hr'.1, fun h => hr'.2 h.symm⟩
  have h_step_23562 : T a' := by rcases ha' with rfl | rfl <;> assumption
  have hxa : x a = C.c a := C.const a haS x hx
  by_cases h_step_51869 : v = a'
  · have aux_sym_7610 : complexDef_637 (x v) := (h_step_49493 _).2 ⟨N', hrefl h_step_51869, by rw [h_step_51869] at h_step_30672 ⊢; exact h_step_30672⟩
    have h_step_48711 : complexDef_637 (x a) := (h_step_21458.2.2 _ _ _ hva).1 aux_sym_7610
    rw [hxa] at h_step_48711
    exact h_step_35176 a h_step_31216 haS h_step_48711
  · have h_step_30843 : a' ∉ C.S := by
      intro h
      have h1 := h_step_14939 a' h ha'
      have : a' = a := by
        simp only [Fin.ext_iff] at *
        omega
      rw [this] at ha'
      rcases ha' with h | h
      · exact aux_sym_4153 h
      · exact aux_sym_2090 h
    have h_step_55599 : a ≠ a' := by
      intro h
      rw [← h] at ha'
      rcases ha' with h | h
      · exact aux_sym_4153 h
      · exact aux_sym_2090 h
    obtain ⟨K, hK⟩ := h_step_21458.2.1 _ _ _ _ _ (h_step_21458.1 _ _ _ hva) h_step_30672
    have h_step_18079 : x a' = C.c a' := C.const a' h_step_30843 x hx
    rw [hxa, h_step_18079] at hK
    exact h_step_7053 a a' h_step_31216 h_step_23562 haS h_step_30843 h_step_55599 K hK

theorem of_complex_lem_85 (h_step_21458 : aux_sym_1422.J.auxDef_9925) (h_step_49493 : aux_sym_1422.J.complexDef_616) {n : ℕ} (C : AuxStruct209 n) (T : Fin n → Prop)
    (h_step_35176 : ∀ a, T a → a ∉ C.S → ¬ complexDef_637 (C.c a))
    (h_step_7053 : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ complexDef_349 N (C.c a) (C.c b))
    (i k i' k' : Fin n) (hTi : T i) (h_step_35489 : T k) (h_step_35602 : T i') (h_step_50441 : T k')
    (aux_sym_8036 : s(i, k) ≠ s(i', k'))
    (h1 : ¬ ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i ∨ v1 = k) ∧ v1 ≠ i' ∧ v1 ≠ k' ∧
      v2 ∈ C.S ∧ (v2 = i' ∨ v2 = k'))
    (h2 : ¬ ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i' ∨ v1 = k') ∧ v1 ≠ i ∧ v1 ≠ k ∧
      v2 ∈ C.S ∧ (v2 = i ∨ v2 = k))
    {x : Fin n → ℂ} (hx : x ∈ C.V) {N N' : ℕ} (hr : AuxNs297 N x i k) (hr' : AuxNs297 N' x i' k') :
    False := by
  by_cases hA : ∃ v, v ∈ C.S ∧ (v = i ∨ v = k)
  swap
  · have hi : i ∉ C.S := fun h => hA ⟨i, h, Or.inl rfl⟩
    have hk : k ∉ C.S := fun h => hA ⟨k, h, Or.inr rfl⟩
    exact of_complex_lem_424 h_step_49493 C T h_step_35176 h_step_7053 hx hTi h_step_35489 hi hk hr
  by_cases hB : ∃ v, v ∈ C.S ∧ (v = i' ∨ v = k')
  swap
  · have hi : i' ∉ C.S := fun h => hB ⟨i', h, Or.inl rfl⟩
    have hk : k' ∉ C.S := fun h => hB ⟨k', h, Or.inr rfl⟩
    exact of_complex_lem_424 h_step_49493 C T h_step_35176 h_step_7053 hx h_step_35602 h_step_50441 hi hk hr'
  obtain ⟨v, h_step_36671, aux_sym_6589⟩ := hA
  obtain ⟨w, h_step_53232, hw⟩ := hB
  have h_step_17912 : ∀ u ∈ C.S, (u = i ∨ u = k) → (u = i' ∨ u = k') := by
    intro u hu hu'
    by_contra hc
    exact h1 ⟨u, w, hu, hu', fun e => hc (Or.inl e), fun e => hc (Or.inr e), h_step_53232, hw⟩
  have h_step_10368 : ∀ u ∈ C.S, (u = i' ∨ u = k') → (u = i ∨ u = k) := by
    intro u hu hu'
    by_contra hc
    exact h2 ⟨u, v, hu, hu', fun e => hc (Or.inl e), fun e => hc (Or.inr e), h_step_36671, aux_sym_6589⟩
  have four : ¬ ((i = i' ∨ i = k') ∧ (k = i' ∨ k = k') ∧ (i' = i ∨ i' = k) ∧
      (k' = i ∨ k' = k)) := by
    intro h
    apply aux_sym_8036
    rw [Sym2.eq_iff]
    simp only [Fin.ext_iff] at h ⊢
    omega
  by_cases c1 : i = i' ∨ i = k'
  · by_cases c2 : k = i' ∨ k = k'
    · by_cases aux_sym_10146 : i' = i ∨ i' = k
      · by_cases aux_sym_10046 : k' = i ∨ k' = k
        · exact four ⟨c1, c2, aux_sym_10146, aux_sym_10046⟩
        · replace aux_sym_10046 := not_or.1 aux_sym_10046
          have hS : k' ∉ C.S := fun h => by
            rcases h_step_10368 k' h (Or.inr rfl) with h' | h'
            · exact aux_sym_10046.1 h'
            · exact aux_sym_10046.2 h'
          exact aux_sym_216 h_step_21458 h_step_49493 C T h_step_35176 h_step_7053 i' k' i k h_step_35602 h_step_50441 hTi h_step_35489 hx hr' hr k' w
            (Or.inr rfl) aux_sym_10046.1 aux_sym_10046.2 hS h_step_53232 hw (h_step_10368 w h_step_53232 hw) h_step_17912
      · replace aux_sym_10146 := not_or.1 aux_sym_10146
        have hS : i' ∉ C.S := fun h => by
          rcases h_step_10368 i' h (Or.inl rfl) with h' | h'
          · exact aux_sym_10146.1 h'
          · exact aux_sym_10146.2 h'
        exact aux_sym_216 h_step_21458 h_step_49493 C T h_step_35176 h_step_7053 i' k' i k h_step_35602 h_step_50441 hTi h_step_35489 hx hr' hr i' w
          (Or.inl rfl) aux_sym_10146.1 aux_sym_10146.2 hS h_step_53232 hw (h_step_10368 w h_step_53232 hw) h_step_17912
    · replace c2 := not_or.1 c2
      have hS : k ∉ C.S := fun h => by
        rcases h_step_17912 k h (Or.inr rfl) with h' | h'
        · exact c2.1 h'
        · exact c2.2 h'
      exact aux_sym_216 h_step_21458 h_step_49493 C T h_step_35176 h_step_7053 i k i' k' hTi h_step_35489 h_step_35602 h_step_50441 hx hr hr' k v
        (Or.inr rfl) c2.1 c2.2 hS h_step_36671 aux_sym_6589 (h_step_17912 v h_step_36671 aux_sym_6589) h_step_10368
  · replace c1 := not_or.1 c1
    have hS : i ∉ C.S := fun h => by
      rcases h_step_17912 i h (Or.inl rfl) with h' | h'
      · exact c1.1 h'
      · exact c1.2 h'
    exact aux_sym_216 h_step_21458 h_step_49493 C T h_step_35176 h_step_7053 i k i' k' hTi h_step_35489 h_step_35602 h_step_50441 hx hr hr' i v
      (Or.inl rfl) c1.1 c1.2 hS h_step_36671 aux_sym_6589 (h_step_17912 v h_step_36671 aux_sym_6589) h_step_10368

end

end aux_sym_1422.E.AuxNs3797

namespace aux_sym_1422.E

open aux_sym_1422

theorem aux_lem_8316 : auxDef_8383 := by
  intro h_step_25930 h_step_44233 h_step_53814 h_step_28433 h_step_17607 n C i k i' k' aux_sym_8036 h_step_23585 h_step_35176 h_step_7053 ε hε
  classical
  let T : Fin n → Prop := fun a => a = i ∨ a = k ∨ a = i' ∨ a = k'
  have hT : ∀ a, T a → a ∈ ({i, k, i', k'} : Finset (Fin n)) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ha
  have h_step_49335 : ∀ a, T a → a ∉ C.S → ¬ complexDef_637 (C.c a) := fun a ha haS => h_step_35176 a (hT a ha) haS
  have h_step_26595 : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ,
      ¬ complexDef_349 N (C.c a) (C.c b) := fun a b ha hb haS h_step_23559 hab =>
    h_step_7053 a (hT a ha) b (hT b hb) haS h_step_23559 hab
  have hTi : T i := Or.inl rfl
  have h_step_35489 : T k := Or.inr (Or.inl rfl)
  have h_step_35602 : T i' := Or.inr (Or.inr (Or.inl rfl))
  have h_step_50441 : T k' := Or.inr (Or.inr (Or.inr rfl))
  by_cases h1 : ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i ∨ v1 = k) ∧ v1 ≠ i' ∧ v1 ≠ k' ∧
      v2 ∈ C.S ∧ (v2 = i' ∨ v2 = k')
  · obtain ⟨v1, v2, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩ := h1
    exact AuxNs3797.aux_le_lem_10131 h_step_25930 h_step_44233.2 h_step_17607 C i k i' k' v1 v2 h_step_23585 a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 ε hε
  by_cases h2 : ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i' ∨ v1 = k') ∧ v1 ≠ i ∧ v1 ≠ k ∧
      v2 ∈ C.S ∧ (v2 = i ∨ v2 = k)
  · obtain ⟨v1, v2, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩ := h2
    have h_step_29347 : ∀ P : AuxStruct203 n, Over P C → Indep P (aux_sym_1422.H.AuxNs78 C.S i' k' i k) := fun P hP => by
      rw [← AuxNs3797.eq_of_finset_lem_379]
      exact h_step_23585 P hP
    obtain ⟨C0, aux_sym_9176⟩ :=
      AuxNs3797.aux_le_lem_10131 h_step_25930 h_step_44233.2 h_step_17607 C i' k' i k v1 v2 h_step_29347 a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 ε hε
    refine ⟨C0, fun X hX => ?_⟩
    rw [AuxNs3797.aux_eq_lem_16264]
    exact aux_sym_9176 X hX
  have hempty : ∀ X : ℝ, complexDef_402 C i k i' k' X = ∅ := by
    intro X
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx, N, N', -, -, hr, hr'⟩
    exact AuxNs3797.of_complex_lem_85 h_step_53814 h_step_28433.2.1 C T h_step_49335 h_step_26595 i k i' k' hTi h_step_35489 h_step_35602 h_step_50441 aux_sym_8036 h1 h2
      hx hr hr'
  refine ⟨0, fun X _ => ?_⟩
  rw [hempty X]
  simp

end aux_sym_1422.E
