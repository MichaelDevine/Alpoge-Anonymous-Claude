module
public import Proofs.Matrix.MatrixDetSubmonoid
public import Proofs.Matrix.MatrixSubgroupSubmonoidIff

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix MatrixSubgroupNs3

variable {g : ℕ}

private def AuxNs331 (F : Finset (Fin g)) (p : Fin g) (a c : Fin g → ℤ) : Prop :=
  (∀ j ∉ F, a j = 0 ∧ c j = 0) ∧ AuxNs294 (Sum.elim a c) ∧ a p % 2 = 1 ∧
    (∀ i, i ≠ p → a i % 2 = 0) ∧ ∀ i, c i % 2 = 0

private lemma AuxNs331.aux_lem_300 {F : Finset (Fin g)} {p : Fin g} {a c a' c' : Fin g → ℤ}
    (h : AuxNs331 F p a c) {m : symplecticGroup (Fin g) ℤ} (hm : m ∈ subgroupDef_60 g)
    (aux_sym_1617 : AuxNs6428 F m) (aux_sym_6589 : m.1 *ᵥ Sum.elim a c = Sum.elim a' c') :
    AuxNs331 F p a' c' := by
  obtain ⟨hs, hprim, h1, h2, h3⟩ := h
  have hd : ∀ x, (2 : ℤ) ∣ Sum.elim a' c' x - Sum.elim a c x := fun x => by
    rw [← aux_sym_6589]; exact of_matrix_lem_134 (aux_lem_15854 hm) _ x
  refine ⟨fun j hj => ?_, by rw [← aux_sym_6589]; exact hprim.aux_lem_300 m, ?_, fun i hi => ?_, fun i => ?_⟩
  · have e := aux_sym_1617.eq_of_finset_lem_3 (Sum.elim a c) hj
    rw [aux_sym_6589] at e
    simp only [Sum.elim_inl, Sum.elim_inr] at e
    exact ⟨e.1.trans (hs j hj).1, e.2.trans (hs j hj).2⟩
  · have e := hd (Sum.inl p)
    simp only [Sum.elim_inl] at e
    omega
  · have e := hd (Sum.inl i)
    simp only [Sum.elim_inl] at e
    have := h2 i hi
    omega
  · have e := hd (Sum.inr i)
    simp only [Sum.elim_inr] at e
    have := h3 i
    omega

private def aux_sym_54 (F : Finset (Fin g)) (p : Fin g) (a c : Fin g → ℤ) : Prop :=
  ∃ h : symplecticGroup (Fin g) ℤ, h ∈ subgroupDef_60 g ∧ AuxNs6428 F h ∧
    h.1 *ᵥ Sum.elim a c = Sum.elim (Pi.single p 1) 0

private def aux_sym_3754 (p : Fin g) (f : Fin g → ℤ) : ℕ :=
  ∑ i ∈ Finset.univ.erase p, (f i).natAbs

private lemma aux_eq_lem_13694 {p : Fin g} {f f' : Fin g → ℤ} (h : ∀ i, i ≠ p → f' i = f i) :
    aux_sym_3754 p f' = aux_sym_3754 p f :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.ne_of_mem_erase hi)]

private lemma aux_lt_lem_959 {p i : Fin g} {f f' : Fin g → ℤ} (hip : i ≠ p)
    (h : ∀ x, x ≠ i → x ≠ p → f' x = f x) (hi : (f' i).natAbs < (f i).natAbs) :
    aux_sym_3754 p f' < aux_sym_3754 p f := by
  refine Finset.sum_lt_sum (fun x hx => ?_) ⟨i, Finset.mem_erase.2 ⟨hip, Finset.mem_univ _⟩, hi⟩
  by_cases hxi : x = i
  · subst hxi; exact hi.le
  · rw [h x hxi (Finset.ne_of_mem_erase hx)]

private lemma aux_lt_lem_1219 (x y : ℤ) (hy : y ≠ 0) (h : y.natAbs < x.natAbs) :
    ∃ k : ℤ, (x + 2 * k * y).natAbs < x.natAbs := by
  refine ⟨if (0 < x) = (0 < y) then -1 else 1, ?_⟩
  split_ifs with hs <;> simp at hs <;> omega

private lemma aux_sym_7831 (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) :
    ∀ n₁ n₂ n₃ n₄ : ℕ, ∀ a c : Fin g → ℤ, (a p).natAbs = n₁ → aux_sym_3754 p c = n₂ →
      (c p).natAbs = n₃ → aux_sym_3754 p a = n₄ → AuxNs331 F p a c → aux_sym_54 F p a c := by
  intro n₁
  induction n₁ using Nat.strong_induction_on with
  | _ n₁ ih₁ =>
  intro n₂
  induction n₂ using Nat.strong_induction_on with
  | _ n₂ ih₂ =>
  intro n₃
  induction n₃ using Nat.strong_induction_on with
  | _ n₃ h_step_44247 =>
  intro n₄
  induction n₄ using Nat.strong_induction_on with
  | _ n₄ h_step_48322 =>
  intro a c hn₁ hn₂ hn₃ hn₄ hA
  subst hn₁ hn₂ hn₃ hn₄
  obtain ⟨hs, hprim, hp1, hpa, hpc⟩ := hA
  have aux_sym_9985 : ∀ i, (a i ≠ 0 ∨ c i ≠ 0) → i ∈ F := fun i hi => by
    by_contra h
    rcases hi with hi | hi
    · exact hi (hs i h).1
    · exact hi (hs i h).2
  have step : ∀ (m : symplecticGroup (Fin g) ℤ) (a' c' : Fin g → ℤ), m ∈ subgroupDef_60 g →
      AuxNs6428 F m → m.1 *ᵥ Sum.elim a c = Sum.elim a' c' →
      (AuxNs331 F p a' c' → aux_sym_54 F p a' c') → aux_sym_54 F p a c := by
    intro m a' c' hm aux_sym_1617 h_step_27897 hr
    obtain ⟨h, hh, h_step_8524, h_step_29782⟩ := hr (AuxNs331.aux_lem_300 ⟨hs, hprim, hp1, hpa, hpc⟩ hm aux_sym_1617 h_step_27897)
    exact ⟨h * m, mul_mem hh hm, h_step_8524.mul aux_sym_1617, by
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, h_step_27897, h_step_29782]⟩
  have hap : a p ≠ 0 := by omega
  by_cases hcp : c p = 0
  swap
  · have aux_sym_8036 : (c p).natAbs ≠ (a p).natAbs := by have := hpc p; omega
    rcases lt_or_gt_of_ne aux_sym_8036 with hlt | hgt
    · obtain ⟨k, hk⟩ := aux_lt_lem_1219                       (a p) (c p) hcp hlt
      have hlt' : ((a + Pi.single p (2 * k * c p)     : Fin g → ℤ) p).natAbs < (a p).natAbs := by
        simpa using hk
      exact step _ _ _ (aux_mem_lem_1705 p k) (of_finset_lem_124         hp k) (aux_eq_lem_4786 p k a c)
        fun h' => ih₁ _ hlt' _ _ _ _ _ rfl rfl rfl    rfl h'
    · obtain ⟨k, hk⟩ := aux_lt_lem_1219                       (c p) (a p) hap hgt
      have hlt' : ((Pi.single p (2 * k * a p) + c     : Fin g → ℤ) p).natAbs < (c p).natAbs := by
        simpa [add_comm] using hk
      exact step _ _ _ (aux_mem_lem_1995 p k) (of_finset_lem_275         hp k)
        (aux_eq_lem_16098 p k a c)
        fun h' => h_step_44247 _ hlt' _ _ _ rfl (aux_eq_lem_13694   fun i hi => by simp [hi]) rfl rfl h'
  by_cases hC : ∃ i, i ≠ p ∧ c i ≠ 0
  · obtain ⟨i, hip, hci⟩ := hC
    have h_step_54402 := aux_sym_9985 i (Or.inr hci)
    have aux_sym_8036 : (c i).natAbs ≠ (a p).natAbs := by have := hpc i; omega
    rcases lt_or_gt_of_ne aux_sym_8036 with hlt | hgt
    · obtain ⟨k, hk⟩ := aux_lt_lem_1219 (a p) (c i) hci hlt
      have hlt' :
          ((a + Pi.single i (2 * k * c p) + Pi.single p (2 * k * c i) : Fin g → ℤ) p).natAbs <
            (a p).natAbs := by simpa [hcp, hip] using hk
      exact step _ _ _ (aux_mem_lem_1241 i p k) (of_finset_lem_353 h_step_54402 hp k) (aux_lem_13627 i p k a c)
        fun h' => ih₁ _ hlt' _ _ _ _ _ rfl rfl rfl rfl h'
    · obtain ⟨k, hk⟩ := aux_lt_lem_1219 (c i) (a p) hap hgt
      have hlt' : aux_sym_3754 p (c + Pi.single i (2 * k * a p) + Pi.single p (2 * k * a i)) <
          aux_sym_3754 p c := aux_lt_lem_959 hip (fun x hxi hxp => by simp [hxi, hxp])
            (by simpa [hip] using hk)
      exact step _ _ _ (aux_mem_lem_483 i p k) (of_finset_lem_169 h_step_54402 hp k)
        (aux_lem_7052 i p k a c)
        fun h' => ih₂ _ hlt' _ _ _ _ rfl rfl rfl rfl h'
  push Not at hC
  have hc0 : c = 0 := funext fun i => by
    by_cases hi : i = p
    · subst hi; exact hcp
    · exact hC i hi
  subst hc0
  by_cases hA' : ∃ i, i ≠ p ∧ a i ≠ 0
  · obtain ⟨i, hip, hai⟩ := hA'
    have h_step_54402 := aux_sym_9985 i (Or.inl hai)
    have aux_sym_8036 : (a i).natAbs ≠ (a p).natAbs := by have := hpa i hip; omega
    rcases lt_or_gt_of_ne aux_sym_8036 with hlt | hgt
    · obtain ⟨k, hk⟩ := aux_lt_lem_1219 (a p) (a i) hai hlt
      have hlt' : ((a + Pi.single p (2 * k * a i) : Fin g → ℤ) p).natAbs < (a p).natAbs := by
        simpa using hk
      exact step _ (a + Pi.single p (2 * k * a i)) 0 (aux_mem_lem_380 p i k (Ne.symm hip))
        (of_finset_lem_89 hp h_step_54402 k _) (by rw [aux_lem_27205]; simp)
        fun h' => ih₁ _ hlt' _ _ _ _ _ rfl rfl rfl rfl h'
    · obtain ⟨k, hk⟩ := aux_lt_lem_1219 (a i) (a p) hap hgt
      have hlt' : aux_sym_3754 p (a + Pi.single i (2 * k * a p)) < aux_sym_3754 p a :=
        aux_lt_lem_959 hip (fun x hxi _ => by simp [hxi]) (by simpa using hk)
      exact step _ (a + Pi.single i (2 * k * a p)) 0 (aux_mem_lem_380 i p k hip)
        (of_finset_lem_89 h_step_54402 hp k _) (by rw [aux_lem_27205]; simp)
        fun h' => h_step_48322 _ hlt' _ _ (by simp [Ne.symm hip]) rfl rfl rfl h'
  push Not at hA'
  obtain ⟨u, ha⟩ : ∃ u, a = Pi.single p u := ⟨a p, funext fun x => by
    by_cases hx : x = p
    · subst hx; simp
    · simp [hx, hA' x hx]⟩
  subst ha
  have hu : IsUnit u := hprim u (fun x => by
    cases x with
    | inl x => by_cases hx : x = p <;> simp [hx]
    | inr x => simp)
  rcases Int.isUnit_iff.1 hu with rfl | rfl
  · exact ⟨1, one_mem _, of_finset_lem_366 F, by rw [OneMemClass.coe_one, one_mulVec]⟩
  · refine ⟨auxDef_10334 p, aux_mem_lem_1977 p, of_finset_lem_214 hp, ?_⟩
    rw [aux_lem_20240]
    congr 1
    · funext x; simp [Pi.single_apply]; split_ifs <;> omega
    · simp

private lemma eq_of_finset_lem_189 (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) (a c : Fin g → ℤ)
    (hs : ∀ j ∉ F, a j = 0 ∧ c j = 0) (hcp : c p = 1) (aux_sym_2090 : ∀ i, a i % 2 = 0)
    (aux_sym_514 : ∀ i, i ≠ p → c i % 2 = 0) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ subgroupDef_60 g ∧ AuxNs6428 F h ∧
      h.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 ∧
      h.1 *ᵥ Sum.elim a c = Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) := by
  set e : Fin g → ℤ := Pi.single p 1 with he
  set S : Matrix (Fin g) (Fin g) ℤ := single p p (a ⬝ᵥ c) - (vecMulVec a e + vecMulVec e a)
    with h_step_38171
  have hS : Sᵀ = S := by
    rw [h_step_38171, transpose_sub, transpose_add, transpose_vecMulVec, transpose_vecMulVec,
      transpose_single, add_comm (vecMulVec e a)]
  set b : Fin g → ℤ := fun i => a i / 2 with h_step_48490
  have hab : a = 2 • b := funext fun i => by
    simp only [Pi.smul_apply, h_step_48490, nsmul_eq_mul, Nat.cast_ofNat]
    have := aux_sym_2090 i
    omega
  set S' : Matrix (Fin g) (Fin g) ℤ := single p p (b ⬝ᵥ c) - (vecMulVec b e + vecMulVec e b)
    with h_step_9936
  have hS' : S'ᵀ = S' := by
    rw [h_step_9936, transpose_sub, transpose_add, transpose_vecMulVec, transpose_vecMulVec,
      transpose_single, add_comm (vecMulVec e b)]
  have hS2 : S = 2 • S' := by
    rw [h_step_38171, h_step_9936, hab, smul_dotProduct]
    ext x y
    simp [vecMulVec_apply, single_apply]
    split_ifs <;> ring
  set d : Fin g → ℤ := c - e with h_step_14440
  have hd : d p = 0 := by simp [h_step_14440, he, hcp]
  have h_step_12493 : vecMulVec e d * vecMulVec e d = 0 := by
    ext x y
    simp only [mul_apply, vecMulVec_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single p (fun z _ hz => by simp [he, hz]) (by simp)]
    simp [hd]
  have hUV : (1 + vecMulVec e d) * (1 - vecMulVec e d) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, h_step_12493]; abel
  have hU : AuxNs5772 2 (1 + vecMulVec e d) := iff_of_matrix_lem_39.2 fun x y => by
    simp only [add_sub_cancel_left, vecMulVec_apply]
    apply Dvd.dvd.mul_left
    by_cases hy : y = p
    · subst hy; simp [hd]
    · have := aux_sym_514 y hy
      simp [h_step_14440, he, hy]
      omega
  have hSc : a + S *ᵥ c = 0 := by
    funext x
    simp [h_step_38171, sub_mulVec, add_mulVec, vecMulVec_mulVec, single_mulVec, he, hcp,
      Pi.single_apply, Function.update_apply]
  refine ⟨matrixDef _ _ hUV * matrixDef_106 S hS,
    mul_mem (mem_of_matrix_lem_33 _ _ _ hU) (mem_of_matrix_lem_45 _ S' _ hS' hS2), ?_, ?_, ?_⟩
  · intro j hj
    have h_step_3961 : p ≠ j := fun h => hj (h ▸ hp)
    have hdj : d j = 0 := by simp [h_step_14440, he, (hs j hj).2, Ne.symm h_step_3961]
    have h_step_18784 : S *ᵥ Pi.single j 1 = 0 := by
      funext x
      simp [h_step_38171, he, h_step_3961, Ne.symm h_step_3961, (hs j hj).1, Pi.single_apply, vecMulVec_apply]
    constructor
    · rw [MulMemClass.coe_mul, ← mulVec_mulVec, eq_of_matrix_lem_66, eq_of_matrix_lem_621]
      congr 1 <;> funext x <;>
        simp [he, hdj, Pi.single_apply, vecMulVec_apply, one_apply]
    · rw [MulMemClass.coe_mul, ← mulVec_mulVec, eq_of_matrix_lem_66, h_step_18784,
        eq_of_matrix_lem_621]
      congr 1 <;> funext x <;>
        simp [he, Ne.symm h_step_3961, Pi.single_apply, vecMulVec_apply, one_apply]
  · rw [MulMemClass.coe_mul, ← mulVec_mulVec, eq_of_matrix_lem_66, eq_of_matrix_lem_621]
    congr 1 <;> funext x <;>
      simp [he, hd, Pi.single_apply, vecMulVec_apply, one_apply]
  · rw [MulMemClass.coe_mul, ← mulVec_mulVec, eq_of_matrix_lem_66, hSc, eq_of_matrix_lem_621]
    congr 1 <;> funext x <;>
      simp [sub_mulVec, vecMulVec_mulVec, he, h_step_14440, hcp, Pi.single_apply]

private lemma AuxNs5772.eq_zero_of_matrix_lem_16 {ι : Type} [DecidableEq ι] {M : Matrix ι ι ℤ}
    (hM : AuxNs5772 2 M) (x y : ι) : (M x y - if x = y then 1 else 0) % 2 = 0 := by
  have := iff_of_matrix_lem_39.1 hM x y
  simp only [Matrix.sub_apply, one_apply] at this
  omega

private lemma eq_of_finset_lem_69 (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F)
    (γ : symplecticGroup (Fin g) ℤ) (hγ : AuxNs6428 F γ) (h_step_49831 : AuxNs5772 2 γ.1) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ subgroupDef_60 g ∧ AuxNs6428 F h ∧
      (h * γ).1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 ∧
      (h * γ).1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) =
        Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) := by
  set v := γ.1 *ᵥ Sum.elim (Pi.single p 1) 0 with aux_sym_6589
  have aux_sym_4750 : ∀ j ∉ F, (v ∘ Sum.inl) j = 0 ∧ (v ∘ Sum.inr) j = 0 := by
    intro j hj
    have hpj : p ≠ j := fun h => hj (h ▸ hp)
    simp only [Function.comp_apply, aux_sym_6589, aux_eq_lem_5842,
      aux_eq_lem_14228 γ j (hγ j hj).1, aux_eq_lem_892 γ j (hγ j hj).2]
    simp [J, one_apply, hpj]
  have hprim : AuxNs294 (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr)) := by
    rw [Sum.elim_comp_inl_inr, aux_sym_6589]
    refine AuxNs294.aux_lem_300 (fun d hd => isUnit_of_dvd_one ?_) γ
    simpa using hd (Sum.inl p)
  have hadm : AuxNs331 F p (v ∘ Sum.inl) (v ∘ Sum.inr) := by
    refine ⟨aux_sym_4750, hprim, ?_, fun i hi => ?_, fun i => ?_⟩
    · have h0 := h_step_49831.eq_zero_of_matrix_lem_16 (Sum.inl p) (Sum.inl p)
      simp only [↓reduceIte] at h0
      simp only [Function.comp_apply, aux_sym_6589, aux_eq_lem_5842]
      omega
    · have h0 := h_step_49831.eq_zero_of_matrix_lem_16 (Sum.inl i) (Sum.inl p)
      simp only [Sum.inl.injEq, hi, ↓reduceIte] at h0
      simp only [Function.comp_apply, aux_sym_6589, aux_eq_lem_5842]
      omega
    · have h0 := h_step_49831.eq_zero_of_matrix_lem_16 (Sum.inr i) (Sum.inl p)
      simp only [reduceCtorEq, ↓reduceIte] at h0
      simp only [Function.comp_apply, aux_sym_6589, aux_eq_lem_5842]
      omega
  obtain ⟨h₁, hh₁, hF₁, hv₁⟩ := aux_sym_7831 F p hp _ _ _ _ _ _ rfl rfl rfl rfl hadm
  rw [Sum.elim_comp_inl_inr] at hv₁
  set δ := h₁ * γ with hδ
  have hδ₁ : δ.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 := by
    rw [hδ, MulMemClass.coe_mul, ← mulVec_mulVec, ← aux_sym_6589, hv₁]
  have h_step_44505 : AuxNs6428 F δ := hF₁.mul hγ
  have hδ2 : AuxNs5772 2 δ.1 := by
    rw [hδ, MulMemClass.coe_mul]
    exact of_matrix_lem_165 (aux_lem_15854 hh₁) h_step_49831
  set w := δ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) with hw
  have h_step_12413 : ∀ j ∉ F, (w ∘ Sum.inl) j = 0 ∧ (w ∘ Sum.inr) j = 0 := by
    intro j hj
    have hpj : p ≠ j := fun h => hj (h ▸ hp)
    simp only [Function.comp_apply, hw, aux_eq_lem_2699,
      aux_eq_lem_14228 δ j (h_step_44505 j hj).1, aux_eq_lem_892 δ j (h_step_44505 j hj).2]
    simp [J, one_apply, hpj]
  have hwp : (w ∘ Sum.inr) p = 1 := by
    simp only [Function.comp_apply, hw, aux_eq_lem_2699, aux_eq_lem_14228 δ p hδ₁]
    simp [J]
  have hwa : ∀ i, (w ∘ Sum.inl) i % 2 = 0 := fun i => by
    have h0 := hδ2.eq_zero_of_matrix_lem_16 (Sum.inl i) (Sum.inr p)
    simp only [reduceCtorEq, ↓reduceIte] at h0
    simp only [Function.comp_apply, hw, aux_eq_lem_2699]
    omega
  have hwc : ∀ i, i ≠ p → (w ∘ Sum.inr) i % 2 = 0 := fun i hi => by
    have h0 := hδ2.eq_zero_of_matrix_lem_16 (Sum.inr i) (Sum.inr p)
    simp only [Sum.inr.injEq, hi, ↓reduceIte] at h0
    simp only [Function.comp_apply, hw, aux_eq_lem_2699]
    omega
  obtain ⟨h₂, hh₂, hF₂, he₂, hf₂⟩ := eq_of_finset_lem_189 F p hp _ _ h_step_12413 hwp hwa hwc
  rw [Sum.elim_comp_inl_inr] at hf₂
  refine ⟨h₂ * h₁, mul_mem hh₂ hh₁, hF₂.mul hF₁, ?_, ?_⟩
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, hδ₁, he₂]
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, ← hw, hf₂]

private lemma mem_of_finset_lem_17 (F : Finset (Fin g)) :
    ∀ γ : symplecticGroup (Fin g) ℤ, AuxNs6428 F γ → AuxNs5772 2 γ.1 →
      γ ∈ subgroupDef_60 g := by
  induction F using Finset.induction_on with
  | empty =>
    intro γ hγ _
    have h_step_33313 : γ = 1 := by
      apply Subtype.ext
      ext x y
      rw [OneMemClass.coe_one]
      cases y with
      | inl j =>
        have := congrFun (hγ j (Finset.notMem_empty j)).1 x
        rw [aux_eq_lem_5842, aux_eq_lem_2866] at this
        rw [this]; simp [one_apply, Pi.single_apply]
      | inr j =>
        have := congrFun (hγ j (Finset.notMem_empty j)).2 x
        rw [aux_eq_lem_2699, aux_lem_24397] at this
        rw [this]; simp [one_apply, Pi.single_apply]
    rw [h_step_33313]; exact one_mem _
  | insert p F hp ih =>
    intro γ hγ h_step_49831
    obtain ⟨h, hh, h_step_8524, h₁, h₂⟩ :=
      eq_of_finset_lem_69 _ p (Finset.mem_insert_self p F) γ hγ h_step_49831
    have hF : AuxNs6428 F (h * γ) := by
      intro j hj
      by_cases h_step_3961 : j = p
      · subst h_step_3961; exact ⟨h₁, h₂⟩
      · exact (h_step_8524.mul hγ) j (by simp [h_step_3961, hj])
    have hc : AuxNs5772 2 (h * γ).1 := by
      rw [MulMemClass.coe_mul]
      exact of_matrix_lem_165 (aux_lem_15854 hh) h_step_49831
    have hγ' : γ = h⁻¹ * (h * γ) := by group
    rw [hγ']
    exact mul_mem (inv_mem hh) (ih _ hF hc)

theorem aux_lem_7488 : matrixSubmonoidDef := by
  intro g γ hγ h2
  exact submonoid_mem_lem (γ := ⟨γ, hγ⟩)
    (mem_of_finset_lem_17 Finset.univ ⟨γ, hγ⟩
      (fun j hj => absurd (Finset.mem_univ j) hj) h2)

end aux_sym_5167.aux_sym_6953
