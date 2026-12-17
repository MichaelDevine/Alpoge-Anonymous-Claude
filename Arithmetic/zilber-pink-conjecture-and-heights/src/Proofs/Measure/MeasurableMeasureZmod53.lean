module
public import Proofs.Measure.MeasureZmodPrimeMem6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.Order
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_1256.AuxNs2796

variable {p : ℕ} [Fact p.Prime]

def nnrealDef_94 (p : ℕ) (a c : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : ℝ≥0 :=
  if j = 0 then max (aux_sym_9833.aux_sym_23 p (a 0) μ) (aux_sym_9833.aux_sym_23 p (c 0) μ) else aux_sym_9833.aux_sym_23 p (a (j - 1)) μ

def nnrealDef_170 (p : ℕ) (a c : ℕ → ℝ → ℝ≥0) (j j' : ℕ) (μ : ℝ) : ℝ≥0 :=
  NnrealFinsetNs3.nnrealDef_56 (nnrealDef_94 p a c (j + 1) μ) (nnrealDef_94 p a c j μ) (nnrealDef_94 p c a (j' + 1) μ) (nnrealDef_94 p c a j' μ)

variable {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

open Classical in
theorem aux_eq_lem_14884 (f : ℝ → ℝ≥0) (μ : ℝ) : aux_sym_9833.aux_sym_23 p f μ = if μ ∈ aux_decl_165 p then f μ else 0 := by
  simp [aux_sym_9833.aux_sym_23, Set.indicator_apply]

theorem aux_lem_30506 (ha : AuxNs5949 n a) (μ : ℝ) : Antitone fun m => a m μ :=
  antitone_nat_of_succ_le fun m => ha.2.2.1 m μ

theorem aux_lem_17224 (ha : AuxNs5949 n a) (μ : ℝ) : Antitone fun j => nnrealDef_94 p a c j μ := by
  refine antitone_nat_of_succ_le fun j => ?_
  rcases j with _ | j
  · simp [nnrealDef_94, le_max_left]
  · simp only [nnrealDef_94, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, aux_eq_lem_14884]
    split_ifs
    · exact ha.2.2.1 j μ
    · exact le_rfl

theorem aux_eq_zero_lem_698 (ha : AuxNs5949 n a) (μ : ℝ) : nnrealDef_94 p a c (n + 1) μ = 0 := by
  simp [nnrealDef_94, ha.2.2.2 n le_rfl, aux_eq_lem_14884]

theorem aux_eq_lem_15282 (μ : ℝ) : nnrealDef_94 p a c 0 μ = nnrealDef_94 p c a 0 μ := by
  simp [nnrealDef_94, max_comm]

theorem finset_sum_eq_lem_56 (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (m : ℕ) :
    aux_sym_9833.aux_sym_23 p (a m - a (m + 1)) = ∑ j' ∈ Finset.range (n + 1), nnrealDef_170 p a c (m + 1) j' := by
  funext μ
  rw [Finset.sum_apply]
  simp only [nnrealDef_170]
  rw [NnrealFinsetNs3.finset_sum_eq_of_nnreal_lem_2 (aux_lem_17224 ha μ) (aux_lem_17224 hc μ) (aux_eq_lem_15282 μ) (aux_eq_zero_lem_698 hc μ)]
  simp only [nnrealDef_94, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, aux_eq_lem_14884, Pi.sub_apply]
  split_ifs <;> simp

theorem finset_sum_eq_lem_118 (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (m' : ℕ) :
    aux_sym_9833.aux_sym_23 p (c m' - c (m' + 1)) = ∑ j ∈ Finset.range (n + 1), nnrealDef_170 p a c j (m' + 1) := by
  funext μ
  rw [Finset.sum_apply]
  simp only [nnrealDef_170]
  rw [NnrealFinsetNs3.finset_sum_eq_of_nnreal_lem_9 (aux_lem_17224 ha μ) (aux_lem_17224 hc μ) (aux_eq_lem_15282 μ) (aux_eq_zero_lem_698 ha μ)]
  simp only [nnrealDef_94, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, aux_eq_lem_14884, Pi.sub_apply]
  split_ifs <;> simp

theorem aux_eq_zero_lem_1831 (ha : AuxNs5949 n a) {i : ℕ} (h : ∀ m, ∀ μ ∈ aux_decl_165 p, a (m + i) μ ≤ c m μ) {j j' : ℕ}
    (h_step_34372 : j' + i < j) : nnrealDef_170 p a c j j' = 0 := by
  funext μ
  apply NnrealFinsetNs3.eq_zero_of_nnreal_lem_24
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [nnrealDef_94, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, aux_eq_lem_14884]
  split_ifs with hμ
  · exact (aux_lem_30506 ha μ (by omega : j' + i ≤ k)).trans (h j' μ hμ)
  · exact le_rfl

theorem measurable_lem_153 {f : ℝ → ℝ≥0} (hf : Measurable f) : Measurable (aux_sym_9833.aux_sym_23 p f) :=
  hf.indicator (by unfold aux_decl_165; exact measurableSet_Ioo)

theorem aux_sym_10251 (f : ℝ → ℝ≥0) (μ : ℝ) : aux_sym_9833.aux_sym_23 p f μ ≤ f μ := by
  rw [aux_eq_lem_14884]; split_ifs <;> simp

theorem measurable_lem_121 (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (j : ℕ) :
    Measurable (nnrealDef_94 p a c j) := by
  rcases j with _ | j
  · unfold nnrealDef_94
    simp only [↓reduceIte]
    exact (measurable_lem_153 (ha.1 0)).max (measurable_lem_153 (hc.1 0))
  · unfold nnrealDef_94
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact measurable_lem_153 (ha.1 _)

theorem aux_lem_13975 (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (j j' : ℕ) : aux_sym_8188 p (nnrealDef_170 p a c j j') := by
  obtain ⟨A, hA⟩ := ha.2.1
  obtain ⟨C, hC⟩ := hc.2.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact ((measurable_lem_121 ha hc j).min (measurable_lem_121 hc ha j')).sub
      ((measurable_lem_121 ha hc (j + 1)).max (measurable_lem_121 hc ha (j' + 1)))
  · refine ⟨max A C, ?_⟩
    rintro _ ⟨μ, -, rfl⟩
    calc nnrealDef_170 p a c j j' μ ≤ nnrealDef_94 p a c j μ := tsub_le_self.trans (min_le_left _ _)
      _ ≤ nnrealDef_94 p a c 0 μ := aux_lem_17224 ha μ (Nat.zero_le j)
      _ ≤ max A C := by
        simp only [nnrealDef_94, if_true]
        exact max_le_max ((aux_sym_10251 _ μ).trans (hA 0 μ)) ((aux_sym_10251 _ μ).trans (hC 0 μ))
  · intro μ hμ
    simp [nnrealDef_170, nnrealDef_94, aux_eq_lem_14884, hμ, NnrealFinsetNs3.nnrealDef_56]

section AuxNs972
variable {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)

theorem eq_zero_of_zmod_lem_37 {j : ℕ} (hj : j ≤ n) {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) : S.G 0 n j E = 0 := by
  have h := S.aux_eq_lem_8545 (aux_sym_8188.aux_sym_256 (p := p)) 0 hj hE
  rw [_root_.smul_zero] at h
  rw [h, aux_sym_10020.zero_smul']

theorem zmod_lem_67 (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (i : Fin 2) (h : ∀ m, ∀ μ ∈ aux_decl_165 p, a (m + i) μ ≤ c m μ)
    (χ : ZMod (p ^ n)) : AuxNs4970.AuxStruct242 ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (zmodPrimeNnrealDef_6 S n a) (zmodPrimeNnrealDef_6 S n c) := by
  have hγ : ∀ j j', aux_sym_8188 p (nnrealDef_170 p a c j j') := aux_lem_13975 ha hc
  have gen : ∀ (γ : ℝ → ℝ≥0) (l : ℕ), aux_sym_8188 p γ → l ≤ n → ∀ E : aux_sym_1797 → ZMod (p ^ n),
      Cone (S.aux_sym_1281 n E) (S.G γ n l E) := fun γ l hγ' hl E => Cone.gen (Or.inl ⟨γ, l, hγ', hl, rfl⟩)
  refine AuxNs4970.AuxStruct242.congr (of_zmod_finset_lem_20 S (Finset.range (n + 1))
    (x := fun j E => aux_sym_4518 (Finset.range (n + 1)) fun j' => S.G (nnrealDef_170 p a c j j') n j E)
    (y := fun j E => aux_sym_4518 (Finset.range (n + 1)) fun j' => S.G (nnrealDef_170 p a c j j') n j' E)
    (fun j hj E hE => mem_of_finset_lem_69 (S.aux_lem_5543 hE).1 fun j' _ =>
      gen _ _ (hγ j j') (by simp at hj; omega) E)
    (fun j _ E hE => mem_of_finset_lem_69 (S.aux_lem_5543 hE).1 fun j' hj' =>
      gen _ _ (hγ j j') (by simp at hj'; omega) E)
    fun j hj => of_zmod_finset_lem_20 S (Finset.range (n + 1)) (x := fun j' => S.G (nnrealDef_170 p a c j j') n j)
      (y := fun j' => S.G (nnrealDef_170 p a c j j') n j')
      (fun j' _ E _ => gen _ _ (hγ j j') (by simp at hj; omega) E)
      (fun j' hj' E _ => gen _ _ (hγ j j') (by simp at hj'; omega) E) fun j' hj' => ?_) ?_ ?_
  · simp only [Finset.mem_range] at hj hj'
    by_cases h_step_34372 : j ≤ j' + i
    · exact (S.sh (nnrealDef_170 p a c j j') n j j' i (hγ j j') (by omega) (by omega) h_step_34372).mul χ
    · rw [aux_eq_zero_lem_1831 ha h (by omega)]
      intro E E' hE
      rw [eq_zero_of_zmod_lem_37 S (by omega) (AuxNs4970.of_zmod_lem_22 hE _).aux_decl_90, eq_zero_of_zmod_lem_37 S (by omega) hE.aux_decl_90,
        eq_zero_of_zmod_lem_37 S (by omega) hE.snd]
  · intro E hE
    have hK := (S.aux_lem_5543 hE).1
    rw [finset_eq_lem_29 hK (g := fun j => aux_sym_4518 (Finset.range (n + 1)) fun j' => S.G (nnrealDef_170 p a c j j') n j E) n
      fun j hj => mem_of_finset_lem_69 hK fun j' _ => gen _ _ (hγ _ _) hj E]
    beta_reduce
    rw [AuxNs2796.eq_zero_of_finset_lem_6 (s := Finset.range (n + 1)) (u := fun j' => S.G (nnrealDef_170 p a c 0 j') n 0 E)
      fun j' _ => S.aux_sym_478 (hγ _ _) hE, aux_sym_3680]
    unfold zmodPrimeNnrealDef_6
    refine aux_sym_1256.aux_eq_lem_11186 fun m hm => ?_
    simp only [Finset.mem_range] at hm
    rw [finset_sum_eq_lem_56 ha hc m, S.sum_eq_of_nnreal_finset_lem_4 (fun j' _ => hγ _ _) (by omega) hE]
  · intro E hE
    have hK := (S.aux_lem_5543 hE).1
    rw [eq_of_finset_lem_368 hK (Finset.range (n + 1)) (Finset.range (n + 1))
      (f := fun j j' => S.G (nnrealDef_170 p a c j j') n j' E) fun j _ j' hj' => gen _ _ (hγ _ _) (by simp at hj'; omega) E]
    rw [finset_eq_lem_29 hK (g := fun j' => aux_sym_4518 (Finset.range (n + 1)) fun j => S.G (nnrealDef_170 p a c j j') n j' E) n
      fun j' hj' => mem_of_finset_lem_69 hK fun j _ => gen _ _ (hγ _ _) hj' E]
    beta_reduce
    rw [AuxNs2796.eq_zero_of_finset_lem_6 (s := Finset.range (n + 1)) (u := fun j => S.G (nnrealDef_170 p a c j 0) n 0 E)
      fun j _ => S.aux_sym_478 (hγ _ _) hE, aux_sym_3680]
    unfold zmodPrimeNnrealDef_6
    refine aux_sym_1256.aux_eq_lem_11186 fun m hm => ?_
    simp only [Finset.mem_range] at hm
    rw [finset_sum_eq_lem_118 ha hc m, S.sum_eq_of_nnreal_finset_lem_4 (fun j _ => hγ _ _) (by omega) hE]

end AuxNs972

end aux_sym_9833.Cone.Order
