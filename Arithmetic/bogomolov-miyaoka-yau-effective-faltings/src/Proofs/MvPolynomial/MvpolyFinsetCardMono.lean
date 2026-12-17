import Proofs.General.AuxLemmas744
import Proofs.MvPolynomial.MvpolyPolyMatrix83

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109

private theorem aux_mono_lem_73 : Monotone AuxNs3968.ex := fun a b h => by
  simp only [AuxNs3968.ex]
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem aux_le_lem_6661 (d y : ℕ) : y ≤ AuxNs3968.ex^[d] y := by
  induction d generalizing y with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    refine le_trans ?_ (ih _)
    simp only [AuxNs3968.ex]
    calc y ≤ y + 2 := by omega
      _ = (y + 2) ^ 1 := (pow_one _).symm
      _ ≤ (y + 2) ^ (y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem aux_le_lem_6444 {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : AuxNs3968.ex^[i] b ≤ AuxNs3968.ex^[j] b' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm i d, Function.iterate_add_apply]
  exact (aux_mono_lem_73.iterate i hb).trans (aux_le_lem_6661 d _)

private theorem aux_le_lem_3216 (g n : ℕ) (hg : 0 < g) :
    (n + 1) * AuxNs3968.aux_decl_751 g ≤ auxDef_1597 g n ∧ 2 * AuxNs3968.aux_decl_751 g ≤ auxDef_1597 g n := by
  have hH : AuxNs3968.aux_decl_751 g ≤ AuxNs3968.aux_decl_751 (g + n) := by
    simp only [AuxNs3968.aux_decl_751]
    exact aux_le_lem_6444 (aux_le_lem_6444 le_rfl (by omega)) (by omega)
  have hgn : g + n ≤ AuxNs3968.aux_decl_751 (g + n) := by
    simp only [AuxNs3968.aux_decl_751]
    exact aux_le_lem_6661 _ _
  have hex : AuxNs3968.ex (AuxNs3968.aux_decl_751 (g + n)) ≤ auxDef_1597 g n := by
    simpa [auxDef_1597] using aux_le_lem_6444 (i := 1) (j := 3) (by norm_num) (le_refl (AuxNs3968.aux_decl_751 (g + n)))
  have hsq : (AuxNs3968.aux_decl_751 (g + n) + 2) * (AuxNs3968.aux_decl_751 (g + n) + 2) ≤ AuxNs3968.ex (AuxNs3968.aux_decl_751 (g + n)) := by
    simp only [AuxNs3968.ex]
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  constructor
  · exact (Nat.mul_le_mul (by omega) (by omega)).trans (hsq.trans hex)
  · exact (Nat.mul_le_mul (by omega) (by omega)).trans (hsq.trans hex)

theorem aux_lem_12980 : auxDef_11496 := by
  intro aux_sym_5141 values g n N S co hg hS aux_sym_8282 hrange
  classical
  let B := AuxNs3968.aux_sym_8337 g
  let h_step_23921 : Fin B.card → ℕ × ℤ := fun k => (B.equivFin.symm k).1
  have h_step_38976 : Function.Injective h_step_23921 := fun k k' h => B.equivFin.symm.injective (Subtype.ext h)
  have h_step_4868 : Set.range h_step_23921 = B := by
    ext q
    constructor
    · rintro ⟨k, rfl⟩
      exact (B.equivFin.symm k).2
    · intro hq
      exact ⟨B.equivFin ⟨q, hq⟩, by simp [h_step_23921]⟩
  have aux_sym_7472 : ∀ q, q ∈ aux_sym_8337 g n → ∃ k, co k = q := fun q hq => by
    have : q ∈ Set.range co := by rw [hrange]; exact hq
    exact this
  have aux_sym_903 : ∀ k, co k ∈ aux_sym_8337 g n := fun k => by
    have : co k ∈ Set.range co := ⟨k, rfl⟩
    rw [hrange] at this
    exact this
  have hinl : ∀ k : Fin B.card, ∃ k', co k' = Sum.inl (h_step_23921 k) := fun k =>
    aux_sym_7472 _ (by simp only [aux_sym_8337, Finset.inl_mem_disjSum]; exact (B.equivFin.symm k).2)
  have hinr : ∀ (i : Fin n) (j : Fin (4 * g + 2)), (j : ℕ) ≠ 0 → ∃ k, co k = Sum.inr (i, (j : ℕ)) :=
    fun i j hj => aux_sym_7472 _ (by simp [aux_sym_8337]; omega)
  choose a ha using hinl
  let b : Fin n → Fin (4 * g + 2) → Option (Fin N) := fun i j =>
    if h : (j : ℕ) = 0 then none else some (Classical.choose (hinr i j h))
  have aux_sym_989 : ∀ i (j : Fin (4 * g + 2)), (j : ℕ) = 0 → b i j = none := fun i j h => by simp only [b, h, ↓reduceDIte]
  have hb1 : ∀ i (j : Fin (4 * g + 2)) (h : (j : ℕ) ≠ 0), ∃ k, b i j = some k ∧ co k = Sum.inr (i, (j : ℕ)) :=
    fun i j h => ⟨_, by simp only [b, h, ↓reduceDIte], Classical.choose_spec (hinr i j h)⟩
  obtain ⟨E₀, h_step_45251, h_step_35869⟩ := aux_sym_5141.point g B.card S h_step_23921 hg hS h_step_38976 h_step_4868
  obtain ⟨E₁, h_step_13201, h_step_20940⟩ := values g B.card S h_step_23921 hg hS h_step_38976 h_step_4868
  let σ : Fin n → Fin B.card ⊕ Fin (4 * g + 2) → MvPolynomial (Fin N) ℤ := fun i =>
    Sum.elim (fun k => X (a k)) fun j => (b i j).elim (C 1) X
  let G : Option (Fin n) × Fin (AuxNs3968.aux_decl_751 g) → MvPolynomial (Fin N) ℤ := fun t =>
    t.1.elim (rename a (E₀ t.2)) fun i => aeval (σ i) (E₁ t.2)

  have h_step_4260 : ∀ t, aux_sym_388 (2 * AuxNs3968.aux_decl_751 g) (G t) := by
    rintro ⟨_ | i, r⟩
    · obtain ⟨-, -, -, -, -, -, -, -, -, h_step_55918, -⟩ :=
        aux_lem_31905 (Fin B.card) (Fin N) (AuxNs3968.aux_decl_751 g) 0 (E₀ r) 0
      exact (aux_lem_31905 (Fin N) (Fin N) _ (2 * AuxNs3968.aux_decl_751 g) _ 0).1 (by omega) (h_step_55918 (h_step_45251 r) a)
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_step_47145, -⟩ :=
        aux_lem_31905 (Fin B.card ⊕ Fin (4 * g + 2)) (Fin N) (AuxNs3968.aux_decl_751 g) 1 (E₁ r) 0
      obtain ⟨-, -, hX, hC, -⟩ := aux_lem_31905 (Fin N) (Fin N) 1 1 0 0
      have hσ : ∀ v, aux_sym_388 1 (σ i v) := by
        rintro (k | j)
        · exact hX _
        · simp only [σ, Sum.elim_inr]
          cases b i j with
          | none => exact hC 1 (by norm_num)
          | some k => exact hX k
      have := h_step_47145 (h_step_13201 r) (σ i) hσ
      exact (aux_lem_31905 _ (Fin N) _ (2 * AuxNs3968.aux_decl_751 g) _ 0).1 (by omega) this
  have h_step_55823 : ∀ (L : Type) [Field L] [CharZero L] (x : Fin N → L) (t : Option (Fin n) × Fin (AuxNs3968.aux_decl_751 g)),
      aeval x (G t) = t.1.elim (aeval (x ∘ a) (E₀ t.2))
        fun i => aeval (Sum.elim (x ∘ a) fun j => (b i j).elim 1 x) (E₁ t.2) := by
    intro L _ _ x t
    rcases t with ⟨_ | i, r⟩
    · simp [G, aeval_rename]
    · simp only [G, Option.elim_some]
      rw [show aeval (σ i) (E₁ r) = bind₁ (σ i) (E₁ r) from rfl, aeval_bind₁]
      refine congrArg (fun f => aeval f (E₁ r)) (funext fun v => ?_)
      rcases v with k | j
      · simp [σ]
      · simp only [σ, Sum.elim_inr]
        cases b i j <;> simp
  have h_step_8983 : ∀ (L : Type) [Field L] (M : aux_sym_126 L g n) (x : Fin N → L), M.aux_sym_201 ∘ co = x →
      x ∘ a = M.toAuxStruct209.aux_sym_313 h_step_23921 := by
    intro L _ M x hx
    funext k
    rw [← hx]
    simp [aux_sym_126.aux_sym_201, AuxNs3968.AuxStruct209.aux_sym_313, ha]
  have h_step_16246 : ∀ (L : Type) [Field L] (M : aux_sym_126 L g n) (x : Fin N → L), M.aux_sym_201 ∘ co = x → M.AuxNs91 →
      ∀ i (j : Fin (4 * g + 2)), M.val i j = (b i j).elim 1 x := by
    intro L _ M x hx hM i j
    by_cases hj : (j : ℕ) = 0
    · rw [aux_sym_989 i j hj, hj]
      exact (hM.2 i).1
    · obtain ⟨k, hk, h_step_54076⟩ := hb1 i j hj
      rw [hk, ← hx]
      simp [aux_sym_126.aux_sym_201, h_step_54076]
  have key : ∀ (L : Type) [Field L] [CharZero L] (x : Fin N → L),
      (∀ t, aeval x (G t) = 0) ↔ ∃ M : aux_sym_126 L g n, M.AuxNs2025 S ∧ M.aux_sym_201 ∘ co = x := by
    intro L _ _ x
    simp only [h_step_55823]
    constructor
    · intro hx
      obtain ⟨C, hC, h_step_37224⟩ := (h_step_35869 L (x ∘ a)).1 fun r => hx (none, r)
      have hp : ∀ i, ∃ p, aux_decl_954 C p ∧ ∀ j : Fin (4 * g + 2), p j = (b i j).elim 1 x := fun i =>
        (h_step_20940 L C _ hC).1 fun r => by rw [h_step_37224]; exact hx (some i, r)
      choose p hp h_step_40064 using hp
      refine ⟨⟨C, p⟩, ⟨hC, hC.1, hp⟩, ?_⟩
      funext k
      have hk := aux_sym_903 k
      rcases h_step_54076 : co k with q | ⟨i, j⟩
      · rw [h_step_54076] at hk
        simp only [aux_sym_8337, Finset.inl_mem_disjSum] at hk
        have hq : h_step_23921 (B.equivFin ⟨q, hk⟩) = q := by simp [h_step_23921]
        have hak : a (B.equivFin ⟨q, hk⟩) = k := aux_sym_8282 (by rw [ha, hq, h_step_54076])
        have := congrFun h_step_37224 (B.equivFin ⟨q, hk⟩)
        simp only [Function.comp_apply, hak, AuxNs3968.AuxStruct209.aux_sym_313, hq] at this
        simp [aux_sym_126.aux_sym_201, h_step_54076, this]
      · rw [h_step_54076] at hk
        simp only [aux_sym_8337, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_Icc] at hk
        have hj : ((⟨j, by omega⟩ : Fin (4 * g + 2)) : ℕ) ≠ 0 := by simp; omega
        obtain ⟨k', hk', h_step_2421⟩ := hb1 i ⟨j, by omega⟩ hj
        have h_step_3248 : k' = k := aux_sym_8282 (by rw [h_step_2421, h_step_54076])
        have := h_step_40064 i ⟨j, by omega⟩
        rw [hk', h_step_3248] at this
        simp [aux_sym_126.aux_sym_201, h_step_54076, this]
    · rintro ⟨M, hM, h_step_388⟩ ⟨_ | i, r⟩
      · exact (h_step_35869 L (x ∘ a)).2 ⟨M.toAuxStruct209, hM.1, (h_step_8983 L M x h_step_388).symm⟩ r
      · simp only [Option.elim_some]
        rw [h_step_8983 L M x h_step_388]
        exact (h_step_20940 L M.toAuxStruct209 _ hM.1).2 ⟨M.val i, hM.2.2 i, h_step_16246 L M x h_step_388 hM.2 i⟩ r
  let e := Fintype.equivFin (Option (Fin n) × Fin (AuxNs3968.aux_decl_751 g))
  have hcard : Fintype.card (Option (Fin n) × Fin (AuxNs3968.aux_decl_751 g)) ≤ auxDef_1597 g n := by
    simpa [Fintype.card_prod, Fintype.card_option] using (aux_le_lem_3216 g n hg).1
  refine ⟨fun k => if h : (k : ℕ) < Fintype.card (Option (Fin n) × Fin (AuxNs3968.aux_decl_751 g))
    then G (e.symm ⟨k, h⟩) else 0, fun k => ?_, fun L _ _ x => ?_⟩
  · dsimp only
    split_ifs
    · exact (aux_lem_31905 (Fin N) (Fin N) _ _ _ 0).1 (aux_le_lem_3216 g n hg).2 (h_step_4260 _)
    · exact (aux_lem_31905 (Fin N) (Fin N) (auxDef_1597 g n) 0 0 0).2.1
  · rw [← key L x]
    constructor
    · intro hx t
      have := hx ⟨e t, (e t).2.trans_le hcard⟩
      dsimp only at this
      simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply] at this
      exact this
    · intro hx k
      dsimp only
      split_ifs
      · exact hx _
      · exact map_zero _

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
