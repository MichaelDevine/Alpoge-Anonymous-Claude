module

public import Proofs.MvPolynomial.MvpolyIdealAlgHomMem

@[expose] public section

noncomputable section

namespace aux_sym_5167.V.aux_sym_956.AuxNs722

open MvPolynomial Encodable aux_sym_5167.V.aux_sym_7037

section h_step_20315

lemma aeval_eq_of_mvpoly_lem_22 {K : Type} [CommRing K] {s : Set ℕ} (ξ ζ : ℕ → K)
    (h : ∀ t ∈ s, ξ t = ζ t) (f : MvPolynomial ℕ ℤ) (hf : f ∈ supported ℤ s) :
    aeval ξ f = aeval ζ f := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    simp [h t ht]
  | algebraMap z => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy => simp [hx, hy]

def aux_sym_3083 (a n s b : ℕ) : Fin a ⊕ Fin n ⊕ Fin s → ℕ :=
  Sum.elim (fun i => (i : ℕ)) (Sum.elim (fun u => b + 2 * (u : ℕ)) fun v => b + 2 * (n + (v : ℕ)))

lemma aux_injective_lem_291 (a n s b : ℕ) (hb : a ≤ b) :
    Function.Injective (aux_sym_3083 a n s b) := by
  intro i j hij
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp only [aux_sym_3083, Sum.elim_inl, Sum.elim_inr] at hij
  · exact congrArg Sum.inl (Fin.ext hij)
  · have := i.2; omega
  · have := i.2; omega
  · have := j.2; omega
  · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by omega))
  · have := i.2; omega
  · have := j.2; omega
  · have := j.2; omega
  · exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by omega))

lemma mvpoly_matrix_eq_lem_4 {K : Type} [Field K] [CharZero K] {a n : ℕ} {y : Fin a → K}
    (C : AuxNs4495 y n) (r c : Fin C.s) :
    aeval (Sum.elim y C.x) (∑ l, pderiv (Sum.inr (Sum.inr l)) (C.ρ r) *
      (C.inv * (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (C.ρ i)).adjugate l c)) =
      if r = c then 1 else 0 := by
  set M := Matrix.of fun i j : Fin C.s => pderiv (Sum.inr (Sum.inr j)) (C.ρ i)
  set φ := (aeval (Sum.elim y C.x) : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ →ₐ[ℤ] K)
  have hunit : φ C.inv * (φ.mapMatrix M).det = 1 := by
    have := C.unit
    rw [map_mul, AlgHom.map_det] at this
    exact this
  have key : (φ.mapMatrix M) * (φ.mapMatrix M).adjugate = (φ.mapMatrix M).det • 1 :=
    Matrix.mul_adjugate _
  have h := congrFun (congrFun key r) c
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
  rw [map_sum]
  simp only [map_mul]
  have hadj : ∀ l, φ (M.adjugate l c) = (φ.mapMatrix M).adjugate l c := fun l => by
    have := congrFun (congrFun (RingHom.map_adjugate φ.toRingHom M) l) c
    simpa using this
  simp only [hadj]
  calc ∑ l, φ (pderiv (Sum.inr (Sum.inr l)) (C.ρ r)) * (φ C.inv * (φ.mapMatrix M).adjugate l c)
      = φ C.inv * ∑ l, (φ.mapMatrix M) r l * (φ.mapMatrix M).adjugate l c := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.of_apply]
        ring
    _ = if r = c then 1 else 0 := by
        rw [h, ← mul_assoc, hunit, one_mul]

def mvpolyDef_113 (hL : mvpolyCoeffMultisetDef) (f : MvPolynomial ℕ ℤ) : AuxNs44 := (aux_lem_172 hL f).choose

lemma eq_of_mvpoly_lem_85 (hL : mvpolyCoeffMultisetDef) (f : MvPolynomial ℕ ℤ) :
    mvpolyDef_34 (mvpolyDef_113 hL f) = f :=
  (aux_lem_172 hL f).choose_spec.1

def mvpolyMatrixListDef (hL : mvpolyCoeffMultisetDef) {K : Type} [Field K] [CharZero K] {a n : ℕ} {y : Fin a → K} (b : ℕ)
    (C : AuxNs4495 y n) (aux_sym_9805 : Fin (a + n + 1) → (Fin n ⊕ Fin C.s) × (Fin n ⊕ Fin C.s) ×
      (Fin n ⊕ Fin C.s)) : AuxNs4737 :=
  (List.ofFn (fun u : Fin n => b + 2 * (u : ℕ)),
    List.ofFn (fun v : Fin C.s => b + 2 * (n + (v : ℕ))),
    List.ofFn (fun r => mvpolyDef_113 hL (rename (aux_sym_3083 a n C.s b) (C.ρ r))),
    List.ofFn (fun c => List.ofFn fun l => mvpolyDef_113 hL (rename (aux_sym_3083 a n C.s b)
      (C.inv * (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (C.ρ i)).adjugate l c))),
    List.ofFn (fun t => (aux_sym_3083 a n C.s b (Sum.inr (aux_sym_9805 t).1),
      aux_sym_3083 a n C.s b (Sum.inr (aux_sym_9805 t).2.1), aux_sym_3083 a n C.s b (Sum.inr (aux_sym_9805 t).2.2))))

lemma list_lem_13 (hL : mvpolyCoeffMultisetDef) {K : Type} [Field K] [CharZero K] {a n : ℕ} {y : Fin a → K}
    (b : ℕ) (C : AuxNs4495 y n) (aux_sym_9805) :
    (mvpolyMatrixListDef hL b C aux_sym_9805).aux_sym_1281 =
      (List.finRange (n + C.s)).map (fun k : Fin (n + C.s) => b + 2 * (k : ℕ)) := by
  rw [← List.ofFn_eq_map, List.ofFn_add]
  simp [mvpolyMatrixListDef, AuxNs4737.aux_sym_1281]

lemma eq_of_mvpoly_list_lem_2 (hL : mvpolyCoeffMultisetDef) (f : MvPolynomial ℕ ℤ) (B : ℕ) (L : List ℕ)
    (hf : ∀ i ∈ f.vars, i < B ∨ i ∈ L) : (mvpolyDef_113 hL f).listDef_72 B L = true := by
  classical
  have hm := (aux_lem_172 hL f).choose_spec.2
  simp only [AuxNs44.listDef_72, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem]
  intro m h_step_37784 i hi
  refine hf i ((mem_vars_iff_mem_support i).2 ⟨_, hm m h_step_37784, ?_⟩)
  simpa [Multiset.toFinsupp_support] using hi

lemma aux_sym_1694 (a n s b : ℕ) (v : Fin a ⊕ Fin n ⊕ Fin s) :
    aux_sym_3083 a n s b v < a ∨ aux_sym_3083 a n s b v ∈
      (List.finRange (n + s)).map (fun k : Fin (n + s) => b + 2 * (k : ℕ)) := by
  rcases v with i | u | v
  · exact Or.inl i.2
  · exact Or.inr (List.mem_map.2 ⟨Fin.castAdd s u, List.mem_finRange _, by simp [aux_sym_3083]⟩)
  · exact Or.inr (List.mem_map.2 ⟨Fin.natAdd n v, List.mem_finRange _, by simp [aux_sym_3083]⟩)

lemma list_lt_of_mvpoly_lem (a n s b : ℕ) (f : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin s) ℤ) :
    ∀ i ∈ (rename (aux_sym_3083 a n s b) f).vars, i < a ∨ i ∈
      (List.finRange (n + s)).map (fun k : Fin (n + s) => b + 2 * (k : ℕ)) := by
  intro i hi
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ f hi)
  exact aux_sym_1694 a n s b v

lemma aux_eq_lem_4671 (hL : mvpolyCoeffMultisetDef) {K : Type} [Field K] [CharZero K] {a n : ℕ} {y : Fin a → K}
    (b : ℕ) (hb : a + n < b) (C : AuxNs4495 y n) (aux_sym_9805) :
    (mvpolyMatrixListDef hL b C aux_sym_9805).aux_sym_16 a (a + n) = true := by
  classical
  have hG := list_lem_13 hL b C aux_sym_9805
  have hnd : ((List.finRange (n + C.s)).map (fun k : Fin (n + C.s) => b + 2 * (k : ℕ))).Nodup :=
    (List.nodup_finRange _).map fun k l h => Fin.ext (by simp at h; omega)
  simp only [AuxNs4737.aux_sym_16, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, hG,
    decide_eq_true_eq, List.contains_iff_mem]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp [mvpolyMatrixListDef]; omega
  · simp [mvpolyMatrixListDef]
  · simp [mvpolyMatrixListDef]
  · simp [mvpolyMatrixListDef]
  · intro i hi
    refine ⟨?_, List.count_eq_one_of_mem hnd hi⟩
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hi
    omega
  · intro p hp
    obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hp
    rw [← hG]
    exact eq_of_mvpoly_list_lem_2 hL _ a _ fun i hi => by
      rw [hG]; exact list_lt_of_mvpoly_lem a n C.s b _ i hi
  · intro col hcol p hp
    obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hcol
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hp
    rw [← hG]
    exact eq_of_mvpoly_list_lem_2 hL _ a _ fun i hi => by
      rw [hG]; exact list_lt_of_mvpoly_lem a n C.s b _ i hi
  · intro t ht
    obtain ⟨t, rfl⟩ := List.mem_ofFn.1 ht
    have h : ∀ v : Fin n ⊕ Fin C.s, aux_sym_3083 a n C.s b (Sum.inr v) ∈
        (List.finRange (n + C.s)).map (fun k : Fin (n + C.s) => b + 2 * (k : ℕ)) := by
      intro v
      rcases aux_sym_1694 a n C.s b (Sum.inr v) with h | h
      · rcases v with u | v <;> simp [aux_sym_3083] at h <;> omega
      · exact h
    exact ⟨⟨h _, h _⟩, h _⟩

lemma aux_eq_lem_15427 (a n s b : ℕ) (v : Fin n ⊕ Fin s) :
    aux_sym_3083 a n s b (Sum.inr v) = b + 2 * (finSumFinEquiv v : ℕ) := by
  rcases v with u | v <;> simp [aux_sym_3083]

lemma aux_lt_lem_463 (a n s b : ℕ) (hb : a ≤ b) (v : Fin a ⊕ Fin n ⊕ Fin s) :
    aux_sym_3083 a n s b v < b + 2 * (n + s) := by
  rcases v with i | u | v
  · have := i.2; simp only [aux_sym_3083, Sum.elim_inl]; omega
  · have := u.2; simp only [aux_sym_3083, Sum.elim_inr, Sum.elim_inl]; omega
  · have := v.2; simp only [aux_sym_3083, Sum.elim_inr]; omega

lemma mem_of_mvpoly_lem_6 (a n s b : ℕ) (hb : a ≤ b)
    (f : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin s) ℤ) :
    rename (aux_sym_3083 a n s b) f ∈ supported ℤ (Set.Iio (b + 2 * (n + s))) := by
  rw [mem_supported]
  intro i hi
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ f hi)
  exact aux_lt_lem_463 a n s b hb v

lemma aeval_eq_zero_lem_18 (hL : mvpolyCoeffMultisetDef) {K : Type} [Field K] [CharZero K] (a n b : ℕ)
    (ζ : ℕ → K) (y : Fin a → K) (hy : ∀ i : Fin a, ζ i = y i) (C : AuxNs4495 y n) (hb : a + n < b)
    (hgen : ∀ i, ζ (aux_sym_3083 a n C.s b (Sum.inr i)) = C.x i)
    (hinv : ∀ i, ζ (aux_sym_3083 a n C.s b (Sum.inr i) + 1) = (C.x i)⁻¹)
    (aux_sym_9805 : Fin (a + n + 1) → (Fin n ⊕ Fin C.s) × (Fin n ⊕ Fin C.s) × (Fin n ⊕ Fin C.s))
    (h_step_35581 : ∀ t, C.x (aux_sym_9805 t).2.1 * ζ t = C.x (aux_sym_9805 t).1 - C.x (aux_sym_9805 t).2.2) :
    ∀ q ∈ (mvpolyMatrixListDef hL b C aux_sym_9805).listDef_88,
      mvpolyDef_34 q ∈ supported ℤ (Set.Iio (b + 2 * (n + C.s))) ∧ aeval ζ (mvpolyDef_34 q) = 0 := by
  classical
  have hab : a ≤ b := by omega
  have hι : ζ ∘ aux_sym_3083 a n C.s b = Sum.elim y C.x := by
    funext v
    rcases v with i | v
    · exact hy i
    · exact hgen v
  have h_step_55918 : ∀ f : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ,
      aeval ζ (rename (aux_sym_3083 a n C.s b) f) = aeval (Sum.elim y C.x) f := fun f => by
    rw [aeval_rename, hι]
  intro q hq
  simp only [AuxNs4737.listDef_88, List.mem_append, List.mem_map, List.mem_flatMap] at hq
  rcases hq with ((⟨i, hi, rfl⟩ | hq) | ⟨⟨r, aux_sym_4077⟩, hr, ⟨⟨c, ci⟩, hc, rfl⟩⟩) | ⟨⟨t, aux_sym_1530⟩, ht, rfl⟩
  · rw [list_lem_13] at hi
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hi
    set v := finSumFinEquiv.symm k
    have hk : (k : ℕ) = (finSumFinEquiv v : ℕ) := by simp [v]
    have h1 := hgen v
    have h2 := hinv v
    rw [aux_eq_lem_15427, ← hk] at h1 h2
    have hq : mvpolyDef_34 [(false, [b + 2 * (k : ℕ), b + 2 * (k : ℕ) + 1]), (true, [])] =
        X (b + 2 * (k : ℕ)) * X (b + 2 * (k : ℕ) + 1) - 1 := by
      simp [AuxNs44.val, sub_eq_add_neg]
    rw [hq]
    refine ⟨Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (X_mem_supported.2 ?_)
      (X_mem_supported.2 ?_)) (Subalgebra.one_mem _), ?_⟩
    · have := k.2; simp only [Set.mem_Iio]; omega
    · have := k.2; simp only [Set.mem_Iio]; omega
    · simp only [map_sub, map_mul, aeval_X, map_one, h1, h2]
      rw [mul_inv_cancel₀ (C.ne v), sub_self]
  · simp only [mvpolyMatrixListDef, List.mem_ofFn] at hq
    obtain ⟨r, rfl⟩ := hq
    rw [eq_of_mvpoly_lem_85]
    exact ⟨mem_of_mvpoly_lem_6 a n C.s b hab _, by rw [h_step_55918]; exact C.root r⟩
  · obtain ⟨-, hri, hrx⟩ := List.mem_zipIdx hr
    obtain ⟨-, hci, hcx⟩ := List.mem_zipIdx hc
    simp only [mvpolyMatrixListDef, List.length_ofFn, zero_add] at hri hci
    simp only [mvpolyMatrixListDef, Nat.sub_zero, List.getElem_ofFn] at hrx hcx
    set R : Fin C.s := ⟨aux_sym_4077, hri⟩
    set aux_sym_2428 : Fin C.s := ⟨ci, hci⟩
    set ι := aux_sym_3083 a n C.s b
    set M := Matrix.of fun i j : Fin C.s => pderiv (Sum.inr (Sum.inr j)) (C.ρ i)
    set S : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ :=
      ∑ l, pderiv (Sum.inr (Sum.inr l)) (C.ρ R) * (C.inv * M.adjugate l aux_sym_2428)
    have hδ : mvpolyDef_34 (if aux_sym_4077 = ci then [(false, [])] else []) = if R = aux_sym_2428 then 1 else 0 := by
      by_cases h : aux_sym_4077 = ci
      · have : R = aux_sym_2428 := Fin.ext h
        simp [h, this, AuxNs44.val]
      · have : R ≠ aux_sym_2428 := fun e => h (congrArg Fin.val e)
        simp [h, this, AuxNs44.val]
    have hq : mvpolyDef_34 ((AuxNs44.aux_decl_262 ((mvpolyMatrixListDef hL b C aux_sym_9805).2.1.map fun l => r.aux_decl_81 l) c).aux_sym_60
        (if aux_sym_4077 = ci then [(false, [])] else [])) = rename ι S - if R = aux_sym_2428 then 1 else 0 := by
      rw [aux_eq_lem_8878 hL, hδ, hrx, hcx]
      simp only [mvpolyMatrixListDef, List.map_ofFn]
      rw [list_sum_eq_lem_5 hL]
      simp only [S, map_sum, map_mul]
      refine congrArg (· - _) (Finset.sum_congr rfl fun l _ => ?_)
      simp only [Function.comp_apply, mvpoly_eq_lem_235 hL, eq_of_mvpoly_lem_85]
      rw [← pderiv_rename (aux_injective_lem_291 a n C.s b hab)]
      rfl
    rw [hq]
    refine ⟨Subalgebra.sub_mem _ (mem_of_mvpoly_lem_6 a n C.s b hab S) ?_, ?_⟩
    · split_ifs
      · exact Subalgebra.one_mem _
      · exact Subalgebra.zero_mem _
    · rw [map_sub, h_step_55918, mvpoly_matrix_eq_lem_4 C R aux_sym_2428]
      split_ifs <;> simp
  · obtain ⟨-, hti, hx⟩ := List.mem_zipIdx ht
    simp only [mvpolyMatrixListDef, List.length_ofFn, zero_add] at hti
    simp only [mvpolyMatrixListDef, Nat.sub_zero, List.getElem_ofFn] at hx
    rw [hx]
    dsimp only
    set T : Fin (a + n + 1) := ⟨aux_sym_1530, hti⟩
    set ι := aux_sym_3083 a n C.s b
    have hq : mvpolyDef_34 [(false, [ι (Sum.inr (aux_sym_9805 T).2.1), aux_sym_1530]), (true, [ι (Sum.inr (aux_sym_9805 T).1)]),
        (false, [ι (Sum.inr (aux_sym_9805 T).2.2)])] = X (ι (Sum.inr (aux_sym_9805 T).2.1)) * X aux_sym_1530 -
          X (ι (Sum.inr (aux_sym_9805 T).1)) + X (ι (Sum.inr (aux_sym_9805 T).2.2)) := by
      simp [AuxNs44.val]
      ring
    rw [hq]
    have hlt : ∀ v, ι v ∈ Set.Iio (b + 2 * (n + C.s)) := fun v => aux_lt_lem_463 a n C.s b hab v
    refine ⟨Subalgebra.add_mem _ (Subalgebra.sub_mem _ (Subalgebra.mul_mem _
      (X_mem_supported.2 (hlt _)) (X_mem_supported.2 ?_)) (X_mem_supported.2 (hlt _)))
      (X_mem_supported.2 (hlt _)), ?_⟩
    · simp only [Set.mem_Iio]; omega
    · have h := h_step_35581 T
      simp only [map_add, map_sub, map_mul, aeval_X, hgen, ι]
      have : ζ aux_sym_1530 = ζ (T : ℕ) := rfl
      rw [this, h]
      ring

lemma list_aeval_eq_zero_lem (hL : mvpolyCoeffMultisetDef) {K : Type} [Field K] [CharZero K] (a n b : ℕ)
    (ζ : ℕ → K) (y : Fin a → K) (hy : ∀ i : Fin a, ζ i = y i) (C : AuxNs4495 y n) (hb : a + n < b)
    (hgen : ∀ i, ζ (aux_sym_3083 a n C.s b (Sum.inr i)) = C.x i)
    (hinv : ∀ i, ζ (aux_sym_3083 a n C.s b (Sum.inr i) + 1) = (C.x i)⁻¹)
    (h_step_35581 : ∀ t : Fin (a + n + 1), ∃ i j k, C.x j * ζ t = C.x i - C.x k) :
    ∃ CC : AuxNs4737,
      CC.aux_sym_1281 = (List.finRange (n + C.s)).map (fun k : Fin (n + C.s) => b + 2 * (k : ℕ)) ∧
      CC.aux_sym_16 a (a + n) = true ∧ ∀ q ∈ CC.listDef_88,
        mvpolyDef_34 q ∈ supported ℤ (Set.Iio (b + 2 * (n + C.s))) ∧ aeval ζ (mvpolyDef_34 q) = 0 := by
  choose i j k h_step_25889 using h_step_35581
  refine ⟨mvpolyMatrixListDef hL b C fun t => (i t, j t, k t), list_lem_13 hL b C _,
    aux_eq_lem_4671 hL b hb C _, aeval_eq_zero_lem_18 hL a n b ζ y hy C hb hgen hinv _ h_step_25889⟩

end h_step_20315

end aux_sym_5167.V.aux_sym_956.AuxNs722
