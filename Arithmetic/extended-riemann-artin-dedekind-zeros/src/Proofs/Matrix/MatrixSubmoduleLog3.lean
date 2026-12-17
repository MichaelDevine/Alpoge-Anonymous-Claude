module

public import Proofs.Matrix.MatrixSum2
import Proofs.Matrix.MatrixLogFinsetEq2

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix

variable {A : aux_sym_279} (d : AuxNs273 A) {κ : Type} [Fintype κ] [DecidableEq κ]

namespace MatrixSubmoduleNs18

def matrixDef_276 (κ : Type) (a b : ℕ) : Matrix (Fin a × κ) (Fin (a + b) × κ) ℚ :=
  aux_sym_4249.aux_sym_10991 ℚ fun p : Fin a × κ => (Fin.castAdd b p.1, p.2)

def matrixDef_133 (κ : Type) (a b : ℕ) : Matrix (Fin b × κ) (Fin (a + b) × κ) ℚ :=
  aux_sym_4249.aux_sym_10991 ℚ fun p : Fin b × κ => (Fin.natAdd a p.1, p.2)

omit [Fintype κ] in
theorem aux_eq_lem_1481 {m : ℕ} (j : Fin m) : matrixDef_270 (κ := κ) j = aux_sym_4249.aux_sym_10991 ℚ fun k : κ => (j, k) := by
  ext k q
  simp only [matrixDef_270, aux_sym_4249.aux_sym_10991, Matrix.of_apply]
  by_cases h : q = (j, k) <;> simp [h]

theorem aux_iff_lem_1322 {m : ℕ} {G : A.M.Sub (Fin m × κ)} {j : ℕ} {x : Fin m × κ → A.M.W} :
    x ∈ (matrixDef_88 G j).1 ↔ x ∈ G.1 ∧ ∀ p : Fin m × κ, (p.1 : ℕ) < j → x p = 0 := by
  have key : ∀ p : Fin m × κ, aux_sym_4249.aux_sym_47 A.M.W (Matrix.of fun p q : Fin m × κ =>
      if p = q ∧ (p.1 : ℕ) < j then (1 : ℚ) else 0) x p = if (p.1 : ℕ) < j then x p else 0 := by
    intro p
    rw [aux_sym_4249.aux_sym_9294, Finset.sum_eq_single p]
    · by_cases hp : (p.1 : ℕ) < j <;> simp [hp]
    · intro q _ hq
      simp [Ne.symm hq]
    · simp
  unfold matrixDef_88
  rw [AuxStruct26.Sub.aux_eq_lem_33, Submodule.mem_inf, AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_bot, funext_iff]
  refine and_congr Iff.rfl (forall_congr' fun p => ?_)
  rw [key, Pi.zero_apply]
  by_cases hp : (p.1 : ℕ) < j <;> simp [hp]

theorem aux_lem_26960 {m : ℕ} {G : A.M.Sub (Fin m × κ)} (hG : A.AuxNs457 G) (j : ℕ) : A.AuxNs457 (matrixDef_88 G j) :=
  aux_sym_279.aux_lem_2807 hG (aux_sym_279.of_matrix_lem_107 _ aux_sym_279.aux_sym_9692)

theorem aux_eq_lem_12927 {m : ℕ} (G : A.M.Sub (Fin m × κ)) : matrixDef_88 G 0 = G := by
  refine AuxStruct26.Sub.ext fun x => ?_
  rw [aux_iff_lem_1322]
  exact ⟨fun h => h.1, fun h => ⟨h, fun _ hp => absurd hp (Nat.not_lt_zero _)⟩⟩

theorem aux_eq_lem_7379 {m : ℕ} (G : A.M.Sub (Fin m × κ)) : matrixDef_88 G m = ⊥ := by
  refine AuxStruct26.Sub.ext fun x => ?_
  rw [aux_iff_lem_1322, AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_bot]
  constructor
  · rintro ⟨-, h⟩
    funext p
    exact h p p.1.isLt
  · rintro rfl
    exact ⟨zero_mem _, fun _ _ => rfl⟩

theorem aux_eq_lem_8093 {m : ℕ} (G : A.M.Sub (Fin m × κ)) (j : Fin m) :
    matrixDef_88 G j ⊓ AuxStruct26.Sub.aux_sym_254 (matrixDef_270 (κ := κ) j) ⊥ = matrixDef_88 G ((j : ℕ) + 1) := by
  refine AuxStruct26.Sub.ext fun x => ?_
  rw [AuxStruct26.Sub.aux_eq_lem_33, Submodule.mem_inf, aux_iff_lem_1322, aux_iff_lem_1322, aux_eq_lem_1481,
    AuxStruct26.Sub.aux_iff_lem_777, AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_bot]
  constructor
  · rintro ⟨⟨hx, h0⟩, h1⟩
    refine ⟨hx, fun p hp => ?_⟩
    rcases Nat.lt_or_ge (p.1 : ℕ) j with h | h
    · exact h0 p h
    · have e : p = (j, p.2) := Prod.ext (Fin.ext (show (p.1 : ℕ) = j by omega)) rfl
      rw [e]
      exact congrFun h1 p.2
  · rintro ⟨hx, h0⟩
    exact ⟨⟨hx, fun p hp => h0 p (by omega)⟩,
      funext fun k => h0 (j, k) (show (j : ℕ) < j + 1 by omega)⟩

theorem aux_eq_lem_8859 {a b : ℕ} (G : A.M.Sub (Fin (a + b) × κ)) {j : ℕ} (hj : j ≤ a) :
    (matrixDef_88 G j).map (matrixDef_276 κ a b) = matrixDef_88 (G.map (matrixDef_276 κ a b)) j := by
  refine AuxStruct26.Sub.ext fun y => ?_
  rw [matrixDef_276, AuxStruct26.Sub.aux_iff_lem_1537, aux_iff_lem_1322, AuxStruct26.Sub.aux_iff_lem_1537]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [aux_iff_lem_1322] at hx
    exact ⟨⟨x, hx.1, rfl⟩, fun p hp => hx.2 (Fin.castAdd b p.1, p.2) hp⟩
  · rintro ⟨⟨x, hx, rfl⟩, h0⟩
    refine ⟨x, aux_iff_lem_1322.2 ⟨hx, fun p hp => ?_⟩, rfl⟩
    have hpa : (p.1 : ℕ) < a := lt_of_lt_of_le hp hj
    have e : (Fin.castAdd b (⟨p.1, hpa⟩ : Fin a), p.2) = p := Prod.ext (Fin.ext rfl) rfl
    rw [← e]
    exact h0 (⟨p.1, hpa⟩, p.2) hp

theorem aux_eq_lem_13240 {a b : ℕ} (G : A.M.Sub (Fin (a + b) × κ)) (i : ℕ) :
    (matrixDef_88 G (a + i)).map (matrixDef_133 κ a b) = matrixDef_88 ((matrixDef_88 G a).map (matrixDef_133 κ a b)) i := by
  refine AuxStruct26.Sub.ext fun y => ?_
  rw [matrixDef_133, AuxStruct26.Sub.aux_iff_lem_1537, aux_iff_lem_1322, AuxStruct26.Sub.aux_iff_lem_1537]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [aux_iff_lem_1322] at hx
    refine ⟨⟨x, aux_iff_lem_1322.2 ⟨hx.1, fun p hp => hx.2 p (by omega)⟩, rfl⟩, fun p hp => ?_⟩
    exact hx.2 (Fin.natAdd a p.1, p.2) (show a + (p.1 : ℕ) < a + i by omega)
  · rintro ⟨⟨x, hx, rfl⟩, h0⟩
    rw [aux_iff_lem_1322] at hx
    refine ⟨x, aux_iff_lem_1322.2 ⟨hx.1, fun p hp => ?_⟩, rfl⟩
    by_cases ha : (p.1 : ℕ) < a
    · exact hx.2 p ha
    · have hlt := p.1.isLt
      have hpb : (p.1 : ℕ) - a < b := by omega
      have e : (Fin.natAdd a (⟨(p.1 : ℕ) - a, hpb⟩ : Fin b), p.2) = p :=
        Prod.ext (Fin.ext (show a + ((p.1 : ℕ) - a) = p.1 by omega)) rfl
      rw [← e]
      exact h0 (⟨(p.1 : ℕ) - a, hpb⟩, p.2) (show (p.1 : ℕ) - a < i by omega)

theorem log_card_le_lem_124 {ι κ' : Type} [Fintype ι] [Fintype κ'] {S : A.M.Sub ι} (hS : A.AuxNs457 S)
    {f : κ' → ι} (hf : Function.Injective f) : d.matrixLogDef_4 S (aux_sym_4249.aux_sym_10991 ℚ f) ≤ Fintype.card ι * Real.log 2 := by
  classical
  let e : κ' ⊕ {i // i ∉ Set.range f} ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range f))
  have he : ∀ s k, e s = f k ↔ s = Sum.inl k := by
    intro s k
    rcases s with k' | ⟨c, hc⟩
    · have h : e (Sum.inl k') = f k' := rfl
      rw [h, hf.eq_iff]
      constructor
      · rintro rfl
        rfl
      · intro h'
        exact Sum.inl_injective h'
    · have h : e (Sum.inr ⟨c, hc⟩) = c := rfl
      rw [h]
      exact ⟨fun h' => (hc ⟨k, h'.symm⟩).elim, fun h' => nomatch h'⟩
  have h_step_47478 : (aux_sym_4249.aux_sym_10991 ℚ f).submatrix (Equiv.refl κ').symm e.symm.symm =
      aux_sym_9362 ℚ (aux_sym_2340 κ' {i // i ∉ Set.range f}) := by
    ext k s
    simp only [Matrix.submatrix_apply, Equiv.symm_symm, Equiv.refl_symm, Equiv.refl_apply, aux_sym_4249.aux_sym_10991,
      aux_sym_9362, Matrix.map_apply, aux_sym_2340]
    by_cases h : s = Sum.inl k
    · have h' : e s = f k := (he s k).2 h
      subst h
      simp [h']
    · have h' : ¬ e s = f k := fun h' => h ((he s k).1 h')
      simp [h, h']
  have h1 := d.eq_of_matrix_lem_158 e.symm (Equiv.refl κ') hS (aux_sym_4249.aux_sym_10991 ℚ f)
  rw [h_step_47478, d.eq_of_matrix_lem_790 (aux_sym_279.of_matrix_lem_316 (aux_sym_2775 ℚ e.symm) hS)] at h1
  rw [← h1]
  have h2 := AuxNs5324.log_card_le_lem_125 d (aux_sym_279.of_matrix_lem_316 (aux_sym_2775 ℚ e.symm) hS)
  rwa [Fintype.card_congr e] at h2

theorem aux_eq_lem_16462 {a b : ℕ} {G : A.M.Sub (Fin (a + b) × κ)} (hG : A.AuxNs457 G) :
    sumDef_147 d G = d.matrixLogDef_4 G (matrixDef_276 κ a b) + sumDef_147 d (G.map (matrixDef_276 κ a b)) +
      d.matrixLogDef_4 (matrixDef_88 G a) (matrixDef_133 κ a b) + sumDef_147 d ((matrixDef_88 G a).map (matrixDef_133 κ a b)) := by
  have hw := aux_lem_26960 hG
  have h1 : ∀ j : Fin a, d.matrixLogDef_4 (matrixDef_88 G (Fin.castAdd b j : ℕ)) (matrixDef_270 (κ := κ) (Fin.castAdd b j)) =
      d.matrixLogDef_4 (matrixDef_88 G j) (matrixDef_276 κ a b) - d.matrixLogDef_4 (matrixDef_88 G ((j : ℕ) + 1)) (matrixDef_276 κ a b) +
        d.matrixLogDef_4 (matrixDef_88 (G.map (matrixDef_276 κ a b)) j) (matrixDef_270 (κ := κ) j) := by
    intro j
    have hm : matrixDef_270 (κ := κ) (Fin.castAdd b j) = matrixDef_270 (κ := κ) j * matrixDef_276 κ a b := by
      rw [aux_eq_lem_1481, aux_eq_lem_1481, matrixDef_276, aux_sym_4249.aux_eq_lem_16193]
      rfl
    have hk := aux_eq_lem_8093 G (Fin.castAdd b j)
    simp only [Fin.val_castAdd] at hk ⊢
    have := d.eq_of_matrix_lem_872 (hw j) (matrixDef_270 (κ := κ) j) (matrixDef_276 κ a b)
    rw [← hm, hk, aux_eq_lem_8859 G j.isLt.le] at this
    linarith
  have h2 : ∀ i : Fin b, d.matrixLogDef_4 (matrixDef_88 G (Fin.natAdd a i : ℕ)) (matrixDef_270 (κ := κ) (Fin.natAdd a i)) =
      d.matrixLogDef_4 (matrixDef_88 G (a + i)) (matrixDef_133 κ a b) - d.matrixLogDef_4 (matrixDef_88 G (a + i + 1)) (matrixDef_133 κ a b) +
        d.matrixLogDef_4 (matrixDef_88 ((matrixDef_88 G a).map (matrixDef_133 κ a b)) i) (matrixDef_270 (κ := κ) i) := by
    intro i
    have hm : matrixDef_270 (κ := κ) (Fin.natAdd a i) = matrixDef_270 (κ := κ) i * matrixDef_133 κ a b := by
      rw [aux_eq_lem_1481, aux_eq_lem_1481, matrixDef_133, aux_sym_4249.aux_eq_lem_16193]
      rfl
    have hk := aux_eq_lem_8093 G (Fin.natAdd a i)
    simp only [Fin.val_natAdd] at hk ⊢
    have := d.eq_of_matrix_lem_872 (hw (a + i)) (matrixDef_270 (κ := κ) i) (matrixDef_133 κ a b)
    rw [← hm, hk, aux_eq_lem_13240 G (i : ℕ)] at this
    linarith
  have t1 : ∑ j : Fin a, (d.matrixLogDef_4 (matrixDef_88 G j) (matrixDef_276 κ a b) -
      d.matrixLogDef_4 (matrixDef_88 G ((j : ℕ) + 1)) (matrixDef_276 κ a b)) = d.matrixLogDef_4 G (matrixDef_276 κ a b) := by
    have hu : ∑ j : Fin a, (d.matrixLogDef_4 (matrixDef_88 G j) (matrixDef_276 κ a b) -
        d.matrixLogDef_4 (matrixDef_88 G ((j : ℕ) + 1)) (matrixDef_276 κ a b)) = ∑ j ∈ Finset.range a,
          (d.matrixLogDef_4 (matrixDef_88 G j) (matrixDef_276 κ a b) - d.matrixLogDef_4 (matrixDef_88 G (j + 1)) (matrixDef_276 κ a b)) :=
      Fin.sum_univ_eq_sum_range (fun j => d.matrixLogDef_4 (matrixDef_88 G j) (matrixDef_276 κ a b) -
        d.matrixLogDef_4 (matrixDef_88 G (j + 1)) (matrixDef_276 κ a b)) a
    have h0 : d.matrixLogDef_4 (matrixDef_88 G a) (matrixDef_276 κ a b) = 0 :=
      d.eq_zero_of_matrix_lem_27 (hw a) (by rw [aux_eq_lem_8859 G le_rfl, aux_eq_lem_7379])
    rw [hu, Finset.sum_range_sub', aux_eq_lem_12927, h0, sub_zero]
  have t2 : ∑ i : Fin b, (d.matrixLogDef_4 (matrixDef_88 G (a + i)) (matrixDef_133 κ a b) -
      d.matrixLogDef_4 (matrixDef_88 G (a + i + 1)) (matrixDef_133 κ a b)) = d.matrixLogDef_4 (matrixDef_88 G a) (matrixDef_133 κ a b) := by
    have hu : ∑ i : Fin b, (d.matrixLogDef_4 (matrixDef_88 G (a + i)) (matrixDef_133 κ a b) -
        d.matrixLogDef_4 (matrixDef_88 G (a + i + 1)) (matrixDef_133 κ a b)) = ∑ i ∈ Finset.range b,
          (d.matrixLogDef_4 (matrixDef_88 G (a + i)) (matrixDef_133 κ a b) - d.matrixLogDef_4 (matrixDef_88 G (a + i + 1)) (matrixDef_133 κ a b)) :=
      Fin.sum_univ_eq_sum_range (fun i => d.matrixLogDef_4 (matrixDef_88 G (a + i)) (matrixDef_133 κ a b) -
        d.matrixLogDef_4 (matrixDef_88 G (a + i + 1)) (matrixDef_133 κ a b)) b
    have hs : ∑ i ∈ Finset.range b, (d.matrixLogDef_4 (matrixDef_88 G (a + i)) (matrixDef_133 κ a b) -
        d.matrixLogDef_4 (matrixDef_88 G (a + i + 1)) (matrixDef_133 κ a b)) =
          d.matrixLogDef_4 (matrixDef_88 G a) (matrixDef_133 κ a b) - d.matrixLogDef_4 (matrixDef_88 G (a + b)) (matrixDef_133 κ a b) :=
      Finset.sum_range_sub' (fun i => d.matrixLogDef_4 (matrixDef_88 G (a + i)) (matrixDef_133 κ a b)) b
    have h0 : d.matrixLogDef_4 (matrixDef_88 G (a + b)) (matrixDef_133 κ a b) = 0 := by
      rw [aux_eq_lem_7379]
      exact d.eq_zero_of_matrix_lem_27 aux_sym_279.aux_sym_9692 (AuxStruct26.Sub.eq_of_matrix_lem_14 _)
    rw [hu, hs, h0, sub_zero]
  unfold sumDef_147
  rw [Fin.sum_univ_add]
  simp only [h1, h2, Finset.sum_add_distrib]
  linarith

theorem log_card_le_lem_83 : ∀ (m : ℕ) (G : A.M.Sub (Fin m × κ)), A.AuxNs457 G →
    sumDef_147 d G ≤ 2 * Real.log 2 * m * Fintype.card κ * (Nat.clog 2 m + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro G hG
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  rcases Nat.lt_or_ge m 2 with hm | hm
  · obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · simp [sumDef_147]
    · have h := log_card_le_lem_124 d (aux_lem_26960          hG ((0 : Fin 1) : ℕ)) (f := fun k : κ => ((0 : Fin 1), k))
        (fun k k' h => (Prod.ext_iff.1 h).2)
      have hc : (Fintype.card (Fin 1 × κ) : ℝ) = Fintype.card κ := by simp
      rw [hc, ← aux_eq_lem_1481] at h
      simp only [sumDef_147, Fin.sum_univ_one, Nat.cast_one, Nat.clog_one_right, Nat.cast_zero, zero_add,
        mul_one]
      nlinarith
  · obtain ⟨a, b, rfl, hba, ha, hb, aux_sym_446⟩ : ∃ a b, m = a + b ∧ b ≤ a ∧ a < m ∧ b < m ∧
        Nat.clog 2 m = Nat.clog 2 a + 1 :=
      ⟨(m + 1) / 2, m - (m + 1) / 2, by omega, by omega, by omega, by omega,
        by rw [Nat.clog_of_one_lt (by norm_num) (by omega)]; congr 2⟩
    have h_step_55273 : ∀ n : ℕ, (Fintype.card (Fin n × κ) : ℝ) = n * Fintype.card κ := fun n => by
      simp [Fintype.card_prod]
    have hP : d.matrixLogDef_4 G (matrixDef_276 κ a b) ≤ ((a + b : ℕ) : ℝ) * Fintype.card κ * Real.log 2 := by
      have := log_card_le_lem_124 d hG (f := fun p : Fin a × κ => (Fin.castAdd b p.1, p.2))
        (fun p q h => Prod.ext (Fin.ext (by simpa using congrArg Fin.val (Prod.ext_iff.1 h).1))
          (Prod.ext_iff.1 h).2)
      rwa [h_step_55273] at this
    have hQ : d.matrixLogDef_4 (matrixDef_88 G a) (matrixDef_133 κ a b) ≤ ((a + b : ℕ) : ℝ) * Fintype.card κ * Real.log 2 := by
      have := log_card_le_lem_124 d (aux_lem_26960 hG a) (f := fun p : Fin b × κ => (Fin.natAdd a p.1, p.2))
        (fun p q h => Prod.ext (Fin.ext (by simpa using congrArg Fin.val (Prod.ext_iff.1 h).1))
          (Prod.ext_iff.1 h).2)
      rwa [h_step_55273] at this
    have h1 := ih a ha (G.map (matrixDef_276 κ a b)) (aux_sym_279.of_matrix_lem_316 _ hG)
    have h2 := ih b hb ((matrixDef_88 G a).map (matrixDef_133 κ a b)) (aux_sym_279.of_matrix_lem_316 _ (aux_lem_26960 hG a))
    have h_step_24760 : (Nat.clog 2 b : ℝ) ≤ Nat.clog 2 a := by exact_mod_cast Nat.clog_mono_right _ hba
    have hmono : 2 * Real.log 2 * (b : ℝ) * Fintype.card κ * ((Nat.clog 2 b : ℝ) + 1) ≤
        2 * Real.log 2 * (b : ℝ) * Fintype.card κ * ((Nat.clog 2 a : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL.le) (Nat.cast_nonneg _)) hK)
    rw [aux_eq_lem_16462 d hG, aux_sym_446]
    push_cast at hP hQ ⊢
    linarith

end MatrixSubmoduleNs18

theorem sum_eq_lem_203 {m : ℕ} {G : A.M.Sub (Fin m × κ)} (hG : A.AuxNs457 G) :
    sumDef_147 d G = d.deg G - ∑ j : Fin m, d.deg ((matrixDef_88 G j).map (matrixDef_270 (κ := κ) j) : A.M.Sub κ) +
      ∑ j : Fin m, tor d (matrixDef_88 G j) (matrixDef_270 (κ := κ) j) := by
  have hk : ∀ j : Fin m, tor d (matrixDef_88 G j) (matrixDef_270 (κ := κ) j) =
      d.matrixLogDef_4 (matrixDef_88 G j) (matrixDef_270 (κ := κ) j) - d.deg (matrixDef_88 G j) +
        d.deg (matrixDef_88 G ((j : ℕ) + 1)) + d.deg ((matrixDef_88 G j).map (matrixDef_270 (κ := κ) j) : A.M.Sub κ) := by
    intro j
    unfold tor
    rw [MatrixSubmoduleNs18.aux_eq_lem_8093]
  have aux_sym_749 : ∑ j : Fin m, (d.deg (matrixDef_88 G j) - d.deg (matrixDef_88 G ((j : ℕ) + 1))) = d.deg G := by
    have hu : ∑ j : Fin m, (d.deg (matrixDef_88 G j) - d.deg (matrixDef_88 G ((j : ℕ) + 1))) =
        ∑ j ∈ Finset.range m, (d.deg (matrixDef_88 G j) - d.deg (matrixDef_88 G (j + 1))) :=
      Fin.sum_univ_eq_sum_range (fun j => d.deg (matrixDef_88 G j) - d.deg (matrixDef_88 G (j + 1))) m
    rw [hu, Finset.sum_range_sub', MatrixSubmoduleNs18.aux_eq_lem_12927, MatrixSubmoduleNs18.aux_eq_lem_7379, d.aux_lem_32774, sub_zero]
  simp only [hk, Finset.sum_add_distrib, Finset.sum_sub_distrib] at aux_sym_749 ⊢
  unfold sumDef_147
  linarith

theorem log_card_le_lem_76 : ∃ C : ℝ, ∀ (A : aux_sym_279) (d : AuxNs273 A) (κ : Type) [Fintype κ] [DecidableEq κ]
    (m : ℕ) (G : A.M.Sub (Fin m × κ)), A.AuxNs457 G →
      sumDef_147 d G ≤ C * m * Fintype.card κ * (Nat.clog 2 m + 1) :=
  ⟨2 * Real.log 2, fun _ d _ _ _ m G hG => MatrixSubmoduleNs18.log_card_le_lem_83 d m G hG⟩

end aux_sym_10207.aux_sym_4778
