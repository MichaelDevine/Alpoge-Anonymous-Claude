import Proofs.Metric.ZmodDistExpDefs2
import Proofs.General.TraceCardEq

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : AuxNs3387 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [DecidableEq ι] [Fintype ι] in
private theorem aux_le_lem_1164 {l : ι} (hτ : τ l ≤ 1) : auxDef_2913 K τ l ≤ K.Q ^ 13 + 1 := by
  have h : (τ l : ℝ) * (K.Q : ℝ) ^ 13 ≤ ((K.Q ^ 13 : ℕ) : ℝ) := by
    push_cast
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hτ)
  exact Nat.succ_le_succ (Nat.ceil_le.2 h)

omit [DecidableEq ι] in
theorem aux_le_lem_6698 (hs : NnrealCardStruct K dep τ) (l : ι) :
    1 ≤ auxDef_2913 K τ l ∧ auxDef_2913 K τ l ≤ K.Q ^ 13 + 1 ∧
      τ l * (K.Q : ℝ) ^ 13 + 1 ≤ auxDef_2913 K τ l ∧ auxDef_2913 K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2 := by
  have hx : 0 ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 := by positivity
  refine ⟨Nat.succ_pos _, aux_le_lem_1164 (hs.aux_sym_9139 l), ?_, ?_⟩ <;>
    simp only [auxDef_2913, Nat.cast_add, Nat.cast_one]
  · linarith [Nat.le_ceil ((τ l : ℝ) * (K.Q : ℝ) ^ 13)]
  · linarith [Nat.ceil_lt_add_one hx]

omit [DecidableEq ι] [Fintype ι] in
private theorem aux_eq_lem_8141 (β : aux_sym_788 dep) {i : ℕ} (hi : i ≤ K.Q ^ 13) :
    aux_decl_713 K dep β (i + 1) = .inl (β, ⟨i, Nat.lt_succ_of_le hi⟩) := by
  simp only [aux_decl_713, Sum.inl.injEq, Prod.mk.injEq, true_and]
  exact Fin.ext (Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi))

omit [DecidableEq ι] [Fintype ι] in
theorem aux_sym_10164 {β β' : aux_sym_788 dep} {i i' : ℕ} (hi : i ≤ K.Q ^ 13 + 1) (hi' : i' ≤ K.Q ^ 13 + 1)
    (he : aux_decl_713 K dep β i = aux_decl_713 K dep β' i') : β = β' ∧ i = i' := by
  rcases i with _ | i <;> rcases i' with _ | i'
  · simpa [aux_decl_713] using he
  · simp [aux_decl_713] at he
  · simp [aux_decl_713] at he
  · rw [aux_eq_lem_8141 β (by omega), aux_eq_lem_8141 β' (by omega)] at he
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at he
    exact ⟨he.1, by rw [he.2]⟩

omit [DecidableEq ι] [Fintype ι] in
theorem aux_ne_lem_94 (β β' : aux_sym_788 dep) (i : ℕ) : aux_decl_713 K dep β i ≠ .inr (β', true) := by
  cases i <;> simp [aux_decl_713]

omit [DecidableEq ι] [Fintype ι] in
theorem aux_eq_lem_12248 (x : auxDef_7075 K dep) : aux_decl_713 K dep x.1 ((x.2 : ℕ) + 1) = .inl x :=
  aux_eq_lem_8141 x.1 (Nat.le_of_lt_succ x.2.2)

omit [DecidableEq ι] [Fintype ι] in
theorem aux_eq_lem_3610 (β : aux_sym_788 dep) {i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
    auxDef_10393 K dep (aux_decl_713 K dep β i) = K.fld_228 + i * K.auxDef_12364 := by
  cases i with
  | zero => simp [aux_decl_713, auxDef_10393]
  | succ i =>
    rw [aux_eq_lem_8141 β (by omega)]
    rfl

omit [DecidableEq ι] in
theorem aux_eq_lem_15191 (hs : NnrealCardStruct K dep τ) (β : aux_sym_788 dep) {i : ℕ}
    (hi : i ≤ auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 β)) (j : Fin n) :
    nnrealDef_167 K dep τ (aux_decl_713 K dep β i, j) = nnrealDef_150 (G.aux_sym_788.aux_decl_404 β) i j := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [aux_eq_lem_8141 β (Nat.le_of_succ_le_succ (hi.trans (aux_le_lem_1164 (hs.aux_sym_9139 _))))]
    exact ite_eq_left hi

omit [DecidableEq ι] [Fintype ι] in
private theorem aux_eq_lem_14251 (hτ : ∀ l, τ l ≤ 1) (β : aux_sym_788 dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 β) = (i : ℕ) + 1 ∧
      auxDef_11022 K dep τ (β, false) = .inl (β, i) := by
  have h := aux_le_lem_1164 (K := K) (hτ (G.aux_sym_788.aux_sym_73 β))
  exact ⟨⟨_, Nat.lt_of_succ_le h⟩, rfl, aux_eq_lem_8141 β (Nat.le_of_succ_le_succ h)⟩

omit [DecidableEq ι] [Fintype ι] in
@[simp] private theorem aux_eq_lem_2791 (β : aux_sym_788 dep) :
    auxDef_11022 K dep τ (β, true) = .inr (β, true) := rfl

omit [DecidableEq ι] in
theorem aux_lem_12731 (hs : NnrealCardStruct K dep τ) (β : aux_sym_788 dep) (j : Fin n) :
    nnrealDef_115 K dep τ (auxDef_11022 K dep τ (β, false), j) =
      nnrealDef_150 (G.aux_sym_788.aux_decl_404 β) (auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 β)) j := by
  obtain ⟨i, hi, hf⟩ := aux_eq_lem_14251 (K := K) hs.aux_sym_9139 β
  rw [hf, hi]
  exact ite_eq_left hi.ge

omit [DecidableEq ι] [Fintype ι] in
private theorem nnreal_eq_lem_85 {o : ℕ} (ho : o < n) (i : ℕ) :
    (nnrealDef_150 (n := n) o i : Fin n → ℝ≥0) = nnrealDef_31 ⟨o, ho⟩ i := by
  funext j
  unfold nnrealDef_150 nnrealDef_31
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;>
    simp [h1, h2, Fin.ext_iff, Fin.lt_def]

omit [DecidableEq ι] in
theorem aux_lem_1594 (hs : NnrealCardStruct K dep τ) (β : aux_sym_788 dep) (i : ℕ) :
    aux_sym_437 (nnrealDef_150 (n := n) (G.aux_sym_788.aux_decl_404 β) (i + 1)) (nnrealDef_150 (G.aux_sym_788.aux_decl_404 β) i) := by
  have ho : G.aux_sym_788.aux_decl_404 β < n := lt_of_lt_of_le β.2 (hs.fld_103 (G.aux_sym_788.aux_sym_73 β)).2
  rw [nnreal_eq_lem_85 ho, nnreal_eq_lem_85 ho]
  exact aux_lem_29020 _ i

omit [DecidableEq ι] in
theorem aux_injective_lem_316 (hs : NnrealCardStruct K dep τ) : Function.Injective (auxDef_11022 K dep τ) := by
  have hr := fun l => aux_le_lem_1164 (K := K) (hs.aux_sym_9139 l)
  rintro ⟨β, _ | _⟩ ⟨β', _ | _⟩ h
  · rw [(aux_sym_10164 (hr _) (hr _) h).1]
  · exact (aux_ne_lem_94 β β' (auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 β)) h).elim
  · exact (aux_ne_lem_94 β' β (auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 β')) h.symm).elim
  · simp only [aux_eq_lem_2791, Sum.inr.injEq, Prod.mk.injEq, and_true] at h
    rw [h]

omit [DecidableEq ι] [Fintype ι] in
theorem eq_zero_of_nnreal_lem_18 (ω : ι → ℝ≥0) :
    (∀ α j, nnrealDef_173 K dep τ ω (auxDef_11022 K dep τ α, j) = nnrealDef_117 K dep τ ω (α, j)) ∧
      ∀ x, x.1 ∉ Set.range (auxDef_11022 K dep τ) → nnrealDef_173 K dep τ ω x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, _ | _⟩ j <;> rfl
  · rintro ⟨x | ⟨β, _ | _⟩, j⟩ hx
    · rfl
    · rfl
    · exact (hx ⟨(β, true), rfl⟩).elim

omit [DecidableEq ι] in
private theorem card_le_lem_72 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) :
    Fintype.card (auxDef_689 K dep) ≤ 2 * K.Q ^ 14 ∧
      Fintype.card (auxDef_7075 K dep) ≤ 2 * K.Q ^ 14 ∧ Fintype.card (AuxStruct196 dep) ≤ 2 * K.Q ^ 14 := by
  have h13 : K.Q ^ 13 + 3 ≤ 2 * K.Q ^ 13 := by
    have := h.aux_le_lem_8804 (i := 0) (j := 13) (by norm_num)
    rw [pow_zero] at this
    omega
  have key : Fintype.card (aux_sym_788 dep) * (K.Q ^ 13 + 3) ≤ 2 * K.Q ^ 14 :=
    calc Fintype.card (aux_sym_788 dep) * (K.Q ^ 13 + 3) ≤ K.Q * (2 * K.Q ^ 13) :=
          Nat.mul_le_mul hs.card_fld_6 h13
      _ = 2 * K.Q ^ 14 := by ring
  simp only [auxDef_689, auxDef_7075, AuxStruct196, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [key, Nat.zero_le (Fintype.card (aux_sym_788 dep))]

omit [DecidableEq ι] in
theorem card_le_lem_233 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) :
    Fintype.card (auxDef_689 K dep) ≤ K.Q ^ 15 ∧ Fintype.card (auxDef_7075 K dep) ≤ K.Q ^ 15 ∧
      Fintype.card (AuxStruct196 dep) ≤ K.Q ^ 15 := by
  obtain ⟨h1, h2, h3⟩ := card_le_lem_72 h hs
  have h_step_8262 : 2 * K.Q ^ 14 ≤ K.Q ^ 15 :=
    calc 2 * K.Q ^ 14 ≤ K.Q * K.Q ^ 14 := Nat.mul_le_mul_right _ (by linarith [h.fld_374])
      _ = K.Q ^ 15 := by ring
  exact ⟨h1.trans h_step_8262, h2.trans h_step_8262, h3.trans h_step_8262⟩

omit [DecidableEq ι] [Fintype ι] in
theorem aux_le_lem_213 (h : K.AuxNs6394) (x : auxDef_689 K dep) :
    auxDef_10393 K dep x ∈ K.level.sizes ∧ K.aux_sym_6269 ≤ auxDef_10393 K dep x := by
  obtain ⟨hX, -, -, hW, -⟩ := h.aux_sym_2227
  have aux_sym_5952 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg h.aux_lt_lem_956.le (h.aux_lt_lem_170 12).le
  have h_step_16836 : K.aux_sym_6269 ≤ K.fld_228 := by linarith
  rcases x with y | ⟨β, _ | _⟩
  · refine ⟨h.aux_sym_10105.2 _ (Nat.succ_le_of_lt y.2.2), ?_⟩
    have : 0 ≤ (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.auxDef_12364 :=
      mul_nonneg (Nat.cast_nonneg _) h.aux_lt_lem_59.le
    exact h_step_16836.trans (le_add_of_nonneg_right this)
  · refine ⟨?_, h_step_16836⟩
    simpa [auxDef_10393] using h.aux_sym_10105.2 0 (Nat.zero_le _)
  · exact ⟨h.aux_sym_10105.1, le_rfl⟩

private theorem aux_le_lem_4831 (o i : ℕ) (j : Fin n) :
    (nnrealDef_150 o i j : ℝ) ≤ (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold nnrealDef_150
  split_ifs <;> simp

private theorem sum_le_lem_142 (o i : ℕ) : ∑ j : Fin n, (nnrealDef_150 o i j : ℝ) ≤ i + n :=
  calc ∑ j : Fin n, (nnrealDef_150 o i j : ℝ)
      ≤ ∑ j : Fin n, ((if (j : ℕ) = o then (i : ℝ) else 0) + 1) :=
        Finset.sum_le_sum fun j _ => aux_le_lem_4831 o i j
    _ = (if o ∈ Finset.range n then (i : ℝ) else 0) + n := by
        rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun k => if k = o then (i : ℝ)
          else 0) n, Finset.sum_ite_eq']
        simp
    _ ≤ i + n := by split_ifs <;> simp

private theorem sum_le_lem_191 (h : K.AuxNs6394) {o i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
    ∑ j : Fin n, (nnrealDef_150 o i j : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  have h1 := sum_le_lem_142 (n := n) o i
  have h2 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
  have h3 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
    simpa using h.aux_le_lem_3917 (i := 1) (j := 13) (by norm_num)
  linarith [h.aux_le_lem_6011, h.aux_le_lem_4665 13]

private theorem card_sum_le_lem_28 {σ : Type} [Fintype σ] (f : σ × Fin n → ℝ≥0) (M : ℝ)
    (h : ∀ y, ∑ j, (f (y, j) : ℝ) ≤ M) : ∑ x, (f x : ℝ) ≤ Fintype.card σ * M := by
  rw [Fintype.sum_prod_type]
  simpa using Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h y

omit [DecidableEq ι] [Fintype ι] in
private theorem sum_le_lem_126 (h : K.AuxNs6394) (y : auxDef_7075 K dep) :
    ∑ j, (nnrealDef_134 K dep τ (y, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  by_cases hc : (y.2 : ℕ) + 1 ≤ auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 y.1)
  · simpa only [nnrealDef_134, hc, ↓reduceIte] using
      sum_le_lem_191 h (Nat.succ_le_of_lt y.2.2)
  · simp [nnrealDef_134, hc]

omit [DecidableEq ι] [Fintype ι] in
private theorem sum_le_lem_194 (h : K.AuxNs6394) (x : auxDef_689 K dep) :
    ∑ j, (nnrealDef_167 K dep τ (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  rcases x with y | ⟨β, _ | _⟩
  · exact sum_le_lem_126 h y
  · exact sum_le_lem_191 h (Nat.zero_le _)
  · simp [nnrealDef_167]

omit [DecidableEq ι] [Fintype ι] in
private theorem sum_le_of_nnreal_lem_20 (h : K.AuxNs6394) (hτ : ∀ l, τ l ≤ 1) (ω : ι → ℝ≥0)
    (x : AuxStruct196 dep) : ∑ j, (nnrealDef_117 K dep τ ω (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  rcases x with ⟨β, _ | _⟩
  · simp [nnrealDef_117]
  · by_cases hc : ω (G.aux_sym_788.aux_sym_73 β) = τ (G.aux_sym_788.aux_sym_73 β)
    · simpa only [nnrealDef_117, hc, ↓reduceIte] using
        sum_le_lem_191 h (aux_le_lem_1164 (hτ _))
    · simp [nnrealDef_117, hc]

private theorem aux_le_lem_85 (h : K.AuxNs6394) {c : ℕ} (hc : c ≤ 2 * K.Q ^ 14) :
    (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ (K.Q : ℝ) ^ 28 := by
  have hc' : (c : ℝ) ≤ 2 * (K.Q : ℝ) ^ 14 := by exact_mod_cast hc
  calc (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ 2 * (K.Q : ℝ) ^ 14 * (3 * (K.Q : ℝ) ^ 13) := by gcongr
    _ = 6 * (K.Q : ℝ) ^ 27 := by ring
    _ ≤ K.Q * (K.Q : ℝ) ^ 27 := by gcongr; linarith [h.aux_le_lem_8344]
    _ = (K.Q : ℝ) ^ 28 := by ring

omit [DecidableEq ι] in
theorem sum_le_lem_192 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) :
    ∑ x, (nnrealDef_134 K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
      ∑ x, (nnrealDef_167 K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
      ∀ ω, ∑ x, (nnrealDef_117 K dep τ ω x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
  obtain ⟨hI, hY, hN⟩ := card_le_lem_72 h hs
  exact ⟨(card_sum_le_lem_28 _ _ (sum_le_lem_126 h)).trans (aux_le_lem_85 h hY),
    (card_sum_le_lem_28 _ _ (sum_le_lem_194 h)).trans (aux_le_lem_85 h hI),
    fun ω => (card_sum_le_lem_28 _ _ (sum_le_of_nnreal_lem_20 h hs.aux_sym_9139 ω)).trans
      (aux_le_lem_85 h hN)⟩

private theorem aux_lem_3180 (y : ι → ℤ) (v : auxDef_689 K dep → ℤ) (β : aux_sym_788 dep) :
    auxDef_10358 K dep y v (.inr (β, false)) =
      v (.inr (β, false)) + y (G.aux_sym_788.aux_sym_73 β) * v (.inr (β, true)) := by
  simp [auxDef_10358, aux_sym_6676]

theorem aux_eq_lem_1911 (hs : NnrealCardStruct K dep τ) (z : ι → ℤ)
    (v : auxDef_689 K dep → ℤ) :
    auxDef_7645 K dep τ z v ∘ auxDef_11022 K dep τ = G.aux_sym_53 dep z (v ∘ auxDef_11022 K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · have hinj : ∀ b : aux_sym_788 dep, auxDef_11022 K dep τ (b, false) = auxDef_11022 K dep τ (β, false) ↔ b = β :=
      fun b => ⟨fun h => by simpa using aux_injective_lem_316 hs h, fun h => h ▸ rfl⟩
    simp [auxDef_7645, aux_sym_6676, hinj, G.aux_sym_53]
  · have aux_sym_8036 : ∀ b : aux_sym_788 dep, auxDef_11022 K dep τ (b, false) ≠ .inr (β, true) := fun b => by
      obtain ⟨i, -, hb⟩ := aux_eq_lem_14251 (K := K) hs.aux_sym_9139 b
      rw [hb]
      exact Sum.inl_ne_inr
    simp [auxDef_7645, aux_sym_6676, G.aux_sym_53, aux_sym_8036]

theorem aux_eq_lem_7422 (y : ι → ℤ) (v : auxDef_689 K dep → ℤ) (x : auxDef_7075 K dep) :
    auxDef_10358 K dep y v (.inl x) = v (.inl x) := by
  simp [auxDef_10358, aux_sym_6676]

theorem aux_lem_5528 (hs : NnrealCardStruct K dep τ) (u : ℤ) (y : ι → ℤ)
    (v : auxDef_689 K dep → ℤ) :
    aux_sym_1233 K dep τ u (auxDef_10358 K dep y v) ∘ auxDef_11022 K dep τ =
      G.aux_sym_53 dep (fun l => y l * u ^ auxDef_2913 K τ l) (aux_sym_1233 K dep τ u v ∘ auxDef_11022 K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · obtain ⟨i, hi, hb⟩ := aux_eq_lem_14251 (K := K) hs.aux_sym_9139 β
    simp only [Function.comp_apply, G.aux_sym_53, smul_eq_mul, hb, aux_eq_lem_2791, aux_sym_1233, hi, le_refl,
      ↓reduceIte, Finset.sum_range_succ', aux_decl_713, aux_eq_lem_7422, aux_lem_3180, Nat.sub_zero]
    ring
  · simp [aux_sym_1233, auxDef_10358, aux_sym_6676, G.aux_sym_53]

omit [DecidableEq ι] in
theorem aux_exists_lem_499 (hs : NnrealCardStruct K dep τ) (u : ℤ) (β : aux_sym_788 dep) :
    ∃ f : (auxDef_7075 K dep → ℤ) → ℤ, ∀ v, aux_sym_1233 K dep τ u v (auxDef_11022 K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 β) * v (.inr (β, false)) := by
  obtain ⟨i, hi, hb⟩ := aux_eq_lem_14251 (K := K) hs.aux_sym_9139 β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1),
    u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k), fun v => ?_⟩
  simp only [hb, aux_sym_1233, hi, le_refl, ↓reduceIte, Finset.sum_range_succ', aux_decl_713, Nat.sub_zero,
    Function.comp_apply]

end aux_sym_4781.AuxStruct286
