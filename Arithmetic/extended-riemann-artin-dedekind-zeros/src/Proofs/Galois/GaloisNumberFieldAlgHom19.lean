module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs2
public import Proofs.Measure.MeasurableMeasureIntegrable65

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3401
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs316

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def algHomDef_136 (E : AuxNs3964 L) (F : ℕ → AuxNs3964.AuxNs2220 L) (r i : ℕ) (τ : L ≃ₐ[ℚ] L) : AuxNs38 E.g where
  φ := fun _ => 1
  f := fun t => if t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.aux_sym_7328 then F (min i r) τ (t / E.N₁) else 0
  fld_1363 := fun _ => le_rfl
  φ_one := fun _ _ => rfl

theorem lt_of_alg_hom_lem_33 (E : AuxNs3964 L) (F : ℕ → AuxNs3964.AuxNs2220 L) (r i : ℕ) (τ : L ≃ₐ[ℚ] L) (t : ℕ) :
    (algHomDef_136 E F r i τ).f t =
      if t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.aux_sym_7328 then F (min i r) τ (t / E.N₁) else 0 := rfl

theorem eq_of_alg_hom_lem_100 (E : AuxNs3964 L) (F : ℕ → AuxNs3964.AuxNs2220 L) (r i : ℕ) (τ : L ≃ₐ[ℚ] L) (t : ℕ) :
    (algHomDef_136 E F r i τ).φ t = 1 := rfl

theorem aux_iff_lem_1729 {N j t : ℕ} (hN : 0 < N) :
    (j * N ≤ t ∧ t < j * N + (N - 1)) ↔ (t / N = j ∧ t % N < N - 1) := by
  have e := Nat.div_add_mod t N
  have hm := Nat.mod_lt t hN
  have aux_sym_7858 : j * N = N * j := mul_comm _ _
  constructor
  · rintro ⟨h1, h2⟩
    have hd : t / N = j := by
      refine Nat.div_eq_of_lt_le h1 ?_
      have h3 : t < j * N + N := by omega
      simpa [Nat.succ_mul, add_mul] using h3
    refine ⟨hd, ?_⟩
    rw [hd] at e
    omega
  · rintro ⟨hd, h2⟩
    rw [hd] at e
    omega

theorem nnreal_finset_lt_of_alg_hom_lem (E : AuxNs3964 L) (f : AuxNs3964.AuxNs2220 L) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    (∑ t ∈ Finset.range E.g.K, if k < (if t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.aux_sym_7328 then f τ (t / E.N₁) else 0)
      then (1 : ℝ≥0) * (E.g.aux_sym_2084 t).indicator 1 μ else 0) =
    ∑ j ∈ Finset.range E.aux_sym_7328, if k < f τ j then (E.aux_sym_3794 j).indicator 1 μ else 0 := by
  have hN : 0 < E.N₁ := by have := E.fld_1473; omega
  rw [E.aux_sym_8422, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range E.aux_sym_7328) (g := fun t => t / E.N₁)
    (fun t ht => by
      rw [Finset.mem_range] at ht ⊢
      exact Nat.div_lt_of_lt_mul ht)]
  beta_reduce
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have h_step_19583 : (E.aux_sym_3794 j).indicator (1 : ℝ → ℝ≥0) μ = ∑ t ∈ E.aux_decl_89 j, (E.g.aux_sym_2084 t).indicator 1 μ := by
    unfold AuxNs3964.aux_sym_3794
    exact Finset.indicator_biUnion_apply _ _ (fun a _ b _ hab => E.g.aux_lem_23971 hab) μ
  have hmem : ∀ t, t ∈ E.aux_decl_89 j ↔ (t / E.N₁ = j ∧ t % E.N₁ < E.N₁ - 1) := fun t => by
    unfold AuxNs3964.aux_decl_89
    have e1 : (j + 1) * E.N₁ - 1 = j * E.N₁ + (E.N₁ - 1) := by
      rw [add_mul, one_mul]
      omega
    rw [Finset.mem_Ico, e1]
    exact aux_iff_lem_1729 hN
  have hsub : E.aux_decl_89 j ⊆ (Finset.range (E.N₁ * E.aux_sym_7328)).filter (fun t => t / E.N₁ = j) := by
    intro t ht
    obtain ⟨hd, hm⟩ := (hmem t).1 ht
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hd⟩
    have e := Nat.div_add_mod t E.N₁
    rw [hd] at e
    have h1 : E.N₁ * (j + 1) ≤ E.N₁ * E.aux_sym_7328 := Nat.mul_le_mul_left _ hj
    have e2 : E.N₁ * (j + 1) = E.N₁ * j + E.N₁ := by ring
    omega
  rw [← Finset.sum_subset hsub ?_]
  · rw [h_step_19583]
    split_ifs with hk
    · refine Finset.sum_congr rfl fun t ht => ?_
      obtain ⟨hd, hm⟩ := (hmem t).1 ht
      have hA : t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.aux_sym_7328 := ⟨hm, by rw [hd]; exact hj⟩
      rw [if_pos hA, hd, if_pos hk, one_mul]
    · refine Finset.sum_eq_zero fun t ht => ?_
      obtain ⟨hd, hm⟩ := (hmem t).1 ht
      have hA : t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.aux_sym_7328 := ⟨hm, by rw [hd]; exact hj⟩
      rw [if_pos hA, hd, if_neg hk]
  · intro t ht hnot
    rw [Finset.mem_filter] at ht
    have hm : ¬ t % E.N₁ < E.N₁ - 1 := fun hm => hnot ((hmem t).2 ⟨ht.2, hm⟩)
    rw [if_neg (show ¬ (t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.aux_sym_7328) from fun h => hm h.1)]
    simp

theorem alg_hom_le_lem_46 (E : AuxNs3964 L) {m r : ℕ} {F : ℕ → AuxNs3964.AuxNs2220 L} (hF : E.AuxNs232 m r F) :
    ∃ aux_sym_5829 : ℕ → (L ≃ₐ[ℚ] L), ∀ (n : ℕ) (ϑ : ℝ), n = r → (E.P : ℝ) * (1 - 1 / E.sc.T) ≤ ϑ →
      ∃ C : AuxNs6553 E.g m n aux_sym_5829 ϑ, ∀ i ≤ n, C.aux_sym_8338 i = E.aux_sym_205 (F i) := by
  classical
  obtain ⟨hF0, hFs, h_step_25088⟩ := hF
  choose! aux_sym_5829 aux_sym_4775 h_step_34372 aux_sym_5024 using hFs
  refine ⟨aux_sym_5829, fun n ϑ hn aux_sym_4395 => ?_⟩
  have hN : 0 < E.N₁ := by have := E.fld_1473; omega
  have h_step_3053 : Real.exp (((E.N₁ - 1 : ℕ) : ℝ) * E.g.η) ≤ ϑ := by
    have hη := E.g.fld_2681
    have h1 : ((E.N₁ - 1 : ℕ) : ℝ) * E.g.η ≤ 1 / 50 := by
      have h0 : ((E.N₁ - 1 : ℕ) : ℝ) ≤ E.N₁ := by exact_mod_cast Nat.sub_le _ _
      nlinarith [E.fld_1624]
    have h2 : Real.exp (1 / 50 : ℝ) ≤ 2 := by
      have h := Real.abs_exp_sub_one_sub_id_le (x := 1 / 50) (by rw [abs_le]; constructor <;> norm_num)
      rw [abs_le] at h
      nlinarith [h.2]
    have hT : (1 : ℝ) / E.sc.T ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by linarith [E.sc.aux_sym_5686]) (by norm_num)]
      linarith [E.sc.aux_sym_5686]
    have hP : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.aux_sym_10850
    calc Real.exp (((E.N₁ - 1 : ℕ) : ℝ) * E.g.η) ≤ Real.exp (1 / 50) := Real.exp_le_exp.2 h1
      _ ≤ 2 := h2
      _ ≤ (E.P : ℝ) * (1 - 1 / E.sc.T) := by nlinarith
      _ ≤ ϑ := aux_sym_4395
  refine ⟨{
      S := fun i τ => algHomDef_136 E F r i τ
      l := fun i => aux_sym_4775 i * E.N₁
      Lw := fun _ => E.N₁ - 1
      aux_sym_5963 := fun _ _ _ => rfl
      aux_sym_1246 := ?_
      aux_sym_6420 := ?_
      aux_sym_6851 := fun _ _ => h_step_3053
      aux_sym_2959 := ?_
      fld_2627 := ?_ }, ?_⟩
  · intro i τ t
    simp only [lt_of_alg_hom_lem_33]
    split_ifs
    · exact h_step_25088 _ (min_le_right _ _) _ _
    · exact Nat.zero_le _
  · intro τ t
    simp only [lt_of_alg_hom_lem_33, Nat.zero_min, hF0]
    simp
  · intro i hi t
    have hir : i < r := by omega
    have hjk := h_step_34372 i hir
    have hw : (aux_sym_4775 i * E.N₁ ≤ t ∧ t < aux_sym_4775 i * E.N₁ + (E.N₁ - 1)) ↔ (t / E.N₁ = aux_sym_4775 i ∧ t % E.N₁ < E.N₁ - 1) :=
      aux_iff_lem_1729 hN
    simp only [lt_of_alg_hom_lem_33, min_eq_left (show i + 1 ≤ r by omega), min_eq_left hir.le, aux_sym_5024 i hir,
      Function.update_self, Function.update_apply, hw]
    clear aux_sym_5024 h_step_25088 hw
    split_ifs <;> simp_all <;> omega
  · intro i hi τ' hτ'
    have hir : i < r := by omega
    funext t
    simp only [lt_of_alg_hom_lem_33, min_eq_left (show i + 1 ≤ r by omega), min_eq_left hir.le, aux_sym_5024 i hir,
      Function.update_apply, if_neg hτ']
  · intro i hi
    funext τ k μ
    simp only [AuxNs6553.aux_sym_8338, AuxNs38.aux_sym_3831, AuxNs3964.aux_sym_205, lt_of_alg_hom_lem_33, eq_of_alg_hom_lem_100,
      min_eq_left (show i ≤ r by omega)]
    exact nnreal_finset_lt_of_alg_hom_lem E (F i) τ k μ

end aux_sym_10207.AuxNs3401

end
