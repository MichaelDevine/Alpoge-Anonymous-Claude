import Proofs.Galois.GaloisIntermediateFieldDerivation3

namespace aux_sym_5167.AuxNs6291

open scoped Classical

set_option linter.unusedSectionVars false

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (P : aux_sym_9762 k F)

namespace aux_sym_9762

theorem aux_sym_10205 (n : ℤ) : P.aux_decl_218 n 0 := Or.inl rfl

theorem aux_lem_27824 {n m : ℤ} {a : F} (h : n ≤ m) (ha : P.aux_decl_218 m a) : P.aux_decl_218 n a :=
  ha.imp_right fun h' => le_trans h h'

theorem aux_iff_lem_967 {n : ℤ} {a : F} (ha : a ≠ 0) : P.aux_decl_218 n a ↔ n ≤ P.aux_sym_61 a :=
  ⟨fun h => h.resolve_left ha, Or.inr⟩

theorem aux_lem_603 (hM : auxDef_6758) : P.aux_sym_61 (1 : F) = 0 := by
  have h := hM k F P 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h
  omega

theorem aux_eq_lem_15486 (hM : auxDef_6758) {a : F} (ha : a ≠ 0) : P.aux_sym_61 a⁻¹ = -P.aux_sym_61 a := by
  have h := hM k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, P.aux_lem_603 hM] at h
  omega

theorem aux_eq_lem_10546 (hM : auxDef_6758) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    P.aux_sym_61 (a / b) = P.aux_sym_61 a - P.aux_sym_61 b := by
  rw [div_eq_mul_inv, hM k F P a b⁻¹ ha (inv_ne_zero hb), P.aux_eq_lem_15486 hM hb]
  ring

theorem aux_lem_108 (hM : auxDef_6758) {a : F} (ha : a ≠ 0) (n : ℕ) : P.aux_sym_61 (a ^ n) = n * P.aux_sym_61 a := by
  induction n with
  | zero => simp [P.aux_lem_603 hM]
  | succ n ih =>
    rw [pow_succ, hM k F P _ _ (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem aux_eq_lem_11419 (hM : auxDef_6758) {a : F} (ha : a ≠ 0) (n : ℤ) : P.aux_sym_61 (a ^ n) = n * P.aux_sym_61 a := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, P.aux_lem_108 hM ha]
  · rw [zpow_neg, zpow_natCast, P.aux_eq_lem_15486 hM (pow_ne_zero m ha), P.aux_lem_108 hM ha]
    ring

theorem aux_eq_zero_lem_41 (hM : auxDef_6758) : P.aux_sym_61 (-1 : F) = 0 := by
  have h := hM k F P (-1) (-1) (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero)
  rw [neg_one_mul, neg_neg, P.aux_lem_603 hM] at h
  omega

theorem aux_sym_285 (hM : auxDef_6758) (a : F) : P.aux_sym_61 (-a) = P.aux_sym_61 a := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [← neg_one_mul, hM k F P _ _ (neg_ne_zero.mpr one_ne_zero) ha, P.aux_eq_zero_lem_41 hM, zero_add]

theorem aux_sym_7075 (hM : auxDef_6758) {n : ℤ} {a : F} (ha : P.aux_decl_218 n a) : P.aux_decl_218 n (-a) := by
  rcases ha with h | h
  · exact Or.inl (by simp [h])
  · exact Or.inr (by rwa [P.aux_sym_285 hM])

theorem aux_sym_3675 (hM : auxDef_6758) (hA : auxDef_4433) {n : ℤ} {a b : F} (ha : P.aux_decl_218 n a) (hb : P.aux_decl_218 n b) :
    P.aux_decl_218 n (a - b) := by
  rw [sub_eq_add_neg]
  exact hA k F P n a _ ha (P.aux_sym_7075 hM hb)

theorem aux_sym_1014 (hM : auxDef_6758) {n m : ℤ} {a b : F} (ha : P.aux_decl_218 n a) (hb : P.aux_decl_218 m b) :
    P.aux_decl_218 (n + m) (a * b) := by
  rcases ha with h | h
  · exact Or.inl (by simp [h])
  rcases hb with h' | h'
  · exact Or.inl (by simp [h'])
  by_cases ha0 : a = 0
  · exact Or.inl (by simp [ha0])
  by_cases aux_sym_989 : b = 0
  · exact Or.inl (by simp [aux_sym_989])
  exact Or.inr (by rw [hM k F P a b ha0 aux_sym_989]; omega)

theorem alg_hom_eq_lem_51 (hM : auxDef_6758) (hC : algHomDef_173) {c : k} (hc : c ≠ 0) (a : F) :
    P.aux_sym_61 (algebraMap k F c * a) = P.aux_sym_61 a := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [hM k F P _ _ ((map_ne_zero _).mpr hc) ha, hC k F P c hc, zero_add]

theorem aux_sym_1816 (hC : algHomDef_173) (c : k) : P.aux_decl_218 0 (algebraMap k F c) := by
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  · exact Or.inr (by rw [hC k F P c hc])

theorem sum_mem_of_finset_lem_38 (hA : auxDef_4433) {ι : Type} (s : Finset ι) (n : ℤ) (f : ι → F)
    (h : ∀ i ∈ s, P.aux_decl_218 n (f i)) : P.aux_decl_218 n (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact hA k F P n _ _ (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem eq_zero_of_alg_hom_lem_28 (hC : algHomDef_173) {c : k} (h : P.aux_decl_218 1 (algebraMap k F c)) : c = 0 := by
  by_contra hc
  rcases h with h | h
  · exact hc ((map_eq_zero_iff _ (algebraMap k F).injective).mp h)
  · rw [hC k F P c hc] at h
    omega

theorem aux_eq_lem_12895 (hP : auxDef_7035) : P.aux_sym_61 P.aux_sym_350 = 1 := by
  have h : ∃ z : F, P.aux_sym_61 z = 1 := hP k F P
  unfold aux_sym_350
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem aux_ne_zero_lem_266 (hP : auxDef_7035) : P.aux_sym_350 ≠ 0 := by
  intro h
  have := P.aux_eq_lem_12895 hP
  rw [h] at this
  unfold aux_sym_61 at this
  simp only [ZeroMemClass.zero_mem, if_true] at this
  unfold localRingDef_6 at this
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R, (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} =
      Set.univ := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  rw [hs] at this
  simp at this

theorem aux_sym_1310 (hV : algHomDef_121) {a : F} (ha : P.aux_decl_218 0 a) :
    P.aux_decl_218 1 (a - algebraMap k F (P.val a)) := hV k F P a ha

theorem aux_lem_611 (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) (hV : algHomDef_121) {a : F} {c : k}
    (h : P.aux_decl_218 1 (a - algebraMap k F c)) : P.val a = c := by
  have ha : P.aux_decl_218 0 a := by
    have h2 : a = (a - algebraMap k F c) + algebraMap k F c := by ring
    rw [h2]
    exact hA k F P 0 _ _ (P.aux_lem_27824 (by norm_num) h) (P.aux_sym_1816 hC c)
  have h1 := P.aux_sym_1310 hV ha
  have h3 := P.aux_sym_3675 hM hA h h1
  have h4 : a - algebraMap k F c - (a - algebraMap k F (P.val a)) =
      algebraMap k F (P.val a - c) := by rw [map_sub]; ring
  rw [h4] at h3
  exact sub_eq_zero.mp (P.eq_zero_of_alg_hom_lem_28 hC h3)

theorem alg_hom_eq_lem_71 (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) (hV : algHomDef_121) (c : k) :
    P.val (algebraMap k F c) = c :=
  P.aux_lem_611 hM hA hC hV (Or.inl (sub_self _))

theorem aux_lem_530 (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) (hV : algHomDef_121) {a b : F}
    (ha : P.aux_decl_218 0 a) (hb : P.aux_decl_218 0 b) : P.val (a + b) = P.val a + P.val b := by
  apply P.aux_lem_611 hM hA hC hV
  have h : a + b - algebraMap k F (P.val a + P.val b) =
      (a - algebraMap k F (P.val a)) + (b - algebraMap k F (P.val b)) := by rw [map_add]; ring
  rw [h]
  exact hA k F P 1 _ _ (P.aux_sym_1310 hV ha) (P.aux_sym_1310 hV hb)

theorem aux_lem_585 (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) (hV : algHomDef_121) {a b : F}
    (ha : P.aux_decl_218 0 a) (hb : P.aux_decl_218 0 b) : P.val (a * b) = P.val a * P.val b := by
  apply P.aux_lem_611 hM hA hC hV
  have h : a * b - algebraMap k F (P.val a * P.val b) =
      (a - algebraMap k F (P.val a)) * b + algebraMap k F (P.val a) * (b - algebraMap k F (P.val b)) := by
    rw [map_mul]; ring
  rw [h]
  refine hA k F P 1 _ _ ?_ ?_
  · simpa using P.aux_sym_1014 hM (P.aux_sym_1310 hV ha) hb
  · simpa using P.aux_sym_1014 hM (P.aux_sym_1816 hC (P.val a)) (P.aux_sym_1310 hV hb)

end aux_sym_9762

theorem AuxNs84.aux_lem_25787 (D E : AuxNs84 k F) : (D + E).aux_sym_377 = D.aux_sym_377 + E.aux_sym_377 := by
  unfold AuxNs84.aux_sym_377
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem AuxNs84.aux_eq_lem_6122 (D : AuxNs84 k F) : (-D).aux_sym_377 = -D.aux_sym_377 := by
  unfold AuxNs84.aux_sym_377
  rw [Finsupp.sum_neg_index (fun _ => rfl)]
  simp [Finsupp.sum]

theorem AuxNs84.aux_lem_22815 (D E : AuxNs84 k F) : (D - E).aux_sym_377 = D.aux_sym_377 - E.aux_sym_377 := by
  rw [sub_eq_add_neg, AuxNs84.aux_lem_25787, AuxNs84.aux_eq_lem_6122, sub_eq_add_neg]

theorem AuxNs84.aux_lem_9692 (n : ℤ) (D : AuxNs84 k F) : (n • D).aux_sym_377 = n * D.aux_sym_377 := by
  unfold AuxNs84.aux_sym_377
  rw [Finsupp.sum_smul_index (fun _ => rfl)]
  simp [Finsupp.sum, Finset.mul_sum]

theorem aux_le_lem_9854 (hI : auxDef_4706) {D E : AuxNs84 k F} (h : D ≤ E) : aux_sym_2217 k D ≤ aux_sym_2217 k E := by
  intro f hf
  rw [hI k F] at hf ⊢
  intro P
  exact P.aux_lem_27824 (by have := h P; omega) (hf P)

theorem alg_hom_mem_lem_73 (hI : auxDef_4706) (hC : algHomDef_173) (c : k) : algebraMap k F c ∈ aux_sym_2217 k 0 := by
  rw [hI k F]
  intro P
  simpa using P.aux_sym_1816 hC c


theorem aux_sym_9762.aux_eq_lem_15170 {P Q : aux_sym_9762 k F} (h : P.R = Q.R) : P = Q := by
  obtain ⟨R, h1, h2⟩ := P
  obtain ⟨R', h_step_48525, h2'⟩ := Q
  simp only at h
  subst h
  rfl

theorem AuxNs84.aux_eq_lem_7444 (φ : aux_sym_9762 k F → ℤ) (h : (Function.support φ).Finite) (P : aux_sym_9762 k F) :
    AuxNs84.auxDef_165 φ P = φ P := by
  unfold AuxNs84.auxDef_165
  rw [dif_pos h]
  rfl

theorem aux_sym_171 (aux_sym_5944 : auxDef_9554) {f : F} (hf : f ≠ 0) (P : aux_sym_9762 k F) : aux_decl_448 k f P = P.aux_sym_61 f :=
  AuxNs84.aux_eq_lem_7444 _ (aux_sym_5944 k F f hf) P

end aux_sym_5167.AuxNs6291
