module
public import Proofs.Measure.MeasureMatrixDet37
public import Proofs.Measure.MeasurableMeasureZmod53
public import Proofs.Measure.MeasureZmodPrimeEq82

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.MeasurableMeasureNs75
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_9833.Cone aux_sym_9833.Cone.Order

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0}


theorem finset_sum_le_lem_142 {f : ℕ → ℝ} {k N : ℕ} (hk : k ≤ N) :
    ∑ j ∈ Finset.range N, (if k ≤ j then f j - f (j + 1) else 0) = f k - f N := by
  have h : ∀ j, (if k ≤ j then f j - f (j + 1) else 0) = f (max k j) - f (max k (j + 1)) := by
    intro j
    split_ifs with hj
    · rw [max_eq_right hj, max_eq_right (by omega)]
    · rw [max_eq_left (by omega), max_eq_left (by omega)]
      ring
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_range_sub' (fun j => f (max k j)) N]
  simp [max_eq_right hk]

theorem finset_sum_le_of_nnreal_lem {u v : ℕ → ℝ≥0} (hu : Antitone u) (aux_sym_6589 : Antitone v) {N : ℕ}
    (h_step_28530 : u N = 0) (h_step_54789 : v N = 0) {k k' : ℕ} (hk : k ≤ N) (hk' : k' ≤ N) :
    ∑ j ∈ Finset.range N, ∑ j' ∈ Finset.range N,
      (if k ≤ j ∧ k' ≤ j' then Order.NnrealFinsetNs3.nnrealDef_56 (u (j + 1)) (u j) (v (j' + 1)) (v j') else 0) =
      min (u k) (v k') := by
  have inner : ∀ j, ((∑ j' ∈ Finset.range N,
      (if k ≤ j ∧ k' ≤ j' then Order.NnrealFinsetNs3.nnrealDef_56 (u (j + 1)) (u j) (v (j' + 1)) (v j') else 0) : ℝ≥0) : ℝ) =
      if k ≤ j then ((min (u j) (v k') : ℝ≥0) : ℝ) - ((min (u (j + 1)) (v k') : ℝ≥0) : ℝ) else 0 := by
    intro j
    rw [NNReal.coe_sum]
    split_ifs with hj
    · have h_step_12338 : ∀ j', (((if k ≤ j ∧ k' ≤ j' then Order.NnrealFinsetNs3.nnrealDef_56 (u (j + 1)) (u j) (v (j' + 1)) (v j')
            else 0 : ℝ≥0)) : ℝ) =
          if k' ≤ j' then ((min (u j) (v j') - u (j + 1) : ℝ≥0) : ℝ) -
            ((min (u j) (v (j' + 1)) - u (j + 1) : ℝ≥0) : ℝ) else 0 := by
        intro j'
        by_cases hj' : k' ≤ j'
        · simp only [hj, hj', and_self, ↓reduceIte]
          exact Order.NnrealFinsetNs3.nnreal_eq_lem_72 (aux_sym_6589 (Nat.le_succ j'))
        · simp [hj']
      rw [Finset.sum_congr rfl fun j' _ => h_step_12338 j',
        finset_sum_le_lem_142 (f := fun j' => ((min (u j) (v j') - u (j + 1) : ℝ≥0) : ℝ)) hk', h_step_54789]
      have h1 : (u (j + 1) : ℝ) ≤ u j := NNReal.coe_le_coe.2 (hu (Nat.le_succ j))
      have h2 := (v k').2
      have h3 := (u (j + 1)).2
      simp only [NNReal.coe_sub_def, NNReal.coe_min, NNReal.coe_zero]
      simp only [max_def, min_def]
      split_ifs <;> linarith
    · exact Finset.sum_eq_zero fun j' _ => by simp [hj]
  apply NNReal.coe_injective
  rw [NNReal.coe_sum, Finset.sum_congr rfl fun j _ => inner j,
    finset_sum_le_lem_142 (f := fun j => ((min (u j) (v k') : ℝ≥0) : ℝ)) hk, h_step_28530]
  simp

theorem finset_sum_le_lem_66 (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) {k k' : ℕ} (hk : k ≤ n + 1)
    (hk' : k' ≤ n + 1) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if k ≤ j ∧ k' ≤ j' then nnrealDef_170 p a c j j' μ else 0) =
      min (nnrealDef_94 p a c k μ) (nnrealDef_94 p c a k' μ) :=
  finset_sum_le_of_nnreal_lem (aux_lem_17224 ha μ) (aux_lem_17224 hc μ) (aux_eq_zero_lem_698 ha μ) (aux_eq_zero_lem_698 hc μ) hk hk'

theorem finset_sum_lt_lem (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (i : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j ∧ i < j' then nnrealDef_170 p a c j j' μ else 0) = min (aux_sym_9833.aux_sym_23 p (a i) μ) (aux_sym_9833.aux_sym_23 p (c i) μ) := by
  rcases le_or_gt i n with hi | hi
  · have h := finset_sum_le_lem_66 (p := p) ha hc (k := i + 1) (k' := i + 1) (by omega) (by omega) μ
    simp only [Nat.add_one_le_iff] at h
    rw [h]
    simp [nnrealDef_94]
  · rw [ha.2.2.2 i hi.le, hc.2.2.2 i hi.le]
    refine (Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun j' _ => ?_).trans (by simp [aux_eq_lem_14884])
    simp only [Finset.mem_range] at hj
    simp only [show ¬ (i < j ∧ i < j') from fun h => by omega, ↓reduceIte]

theorem finset_sum_lt_lem_20 (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (i : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j then nnrealDef_170 p a c j j' μ else 0) = aux_sym_9833.aux_sym_23 p (a i) μ := by
  rcases le_or_gt i n with hi | hi
  · have h := finset_sum_le_lem_66 (p := p) ha hc (k := i + 1) (k' := 0) (by omega) (by omega) μ
    simp only [Nat.add_one_le_iff, Nat.zero_le, and_true] at h
    rw [h, min_eq_left ((aux_lem_17224 ha μ (Nat.zero_le _)).trans (aux_eq_lem_15282 (a := a) (c := c) μ).le)]
    simp [nnrealDef_94]
  · rw [ha.2.2.2 i hi.le]
    refine (Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun j' _ => ?_).trans (by simp [aux_eq_lem_14884])
    simp only [Finset.mem_range] at hj
    simp only [show ¬ i < j from fun h => by omega, ↓reduceIte]

theorem finset_sum_lt_lem_19 (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (i : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j' then nnrealDef_170 p a c j j' μ else 0) = aux_sym_9833.aux_sym_23 p (c i) μ := by
  rcases le_or_gt i n with hi | hi
  · have h := finset_sum_le_lem_66 (p := p) ha hc (k := 0) (k' := i + 1) (by omega) (by omega) μ
    simp only [Nat.add_one_le_iff, Nat.zero_le, true_and] at h
    rw [h, min_eq_right ((aux_lem_17224 hc μ (Nat.zero_le _)).trans (aux_eq_lem_15282 (a := a) (c := c) μ).ge)]
    simp [nnrealDef_94]
  · rw [hc.2.2.2 i hi.le]
    refine (Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' hj' => ?_).trans (by simp [aux_eq_lem_14884])
    simp only [Finset.mem_range] at hj'
    simp only [show ¬ i < j' from fun h => by omega, ↓reduceIte]




theorem le_of_nnreal_lem_41 (γ γ' : ℝ → ℝ≥0) : 0 ≤ integralPrimeNnrealDef p γ γ' := by
  unfold integralPrimeNnrealDef
  exact integral_nonneg fun μ => by positivity

theorem eq_zero_of_nnreal_lem_12 (γ : ℝ → ℝ≥0) : integralPrimeNnrealDef p 0 γ = 0 := by
  rw [AuxNs2241.eq_of_nnreal_lem_179, AuxNs2241.eq_zero_of_nnreal_lem_2]

theorem eq_of_nnreal_lem_434 {γ : ℝ → ℝ≥0} (h : ∀ μ ∉ aux_decl_165 p, γ μ = 0) : aux_sym_9833.aux_sym_23 p γ = γ := by
  funext μ
  rw [aux_eq_lem_14884]
  split_ifs with hμ
  · rfl
  · exact (h μ hμ).symm

theorem of_measurable_nnreal_lem_6 {f : ℝ → ℝ≥0} (hf : Measurable f) (B : ℝ≥0) (hB : ∀ μ, f μ ≤ B) :
    aux_sym_8188 p (aux_sym_9833.aux_sym_23 p f) := by
  refine ⟨⟨measurable_lem_153 hf, ⟨B, ?_⟩⟩, fun μ hμ => by simp [aux_eq_lem_14884, hμ]⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (aux_sym_10251 f μ).trans (hB μ)

theorem aux_lem_11181 (ha : AuxNs5949 n a) (i : ℕ) : aux_sym_8188 p (aux_sym_9833.aux_sym_23 p (a i)) := by
  obtain ⟨B, hB⟩ := ha.2.1
  exact of_measurable_nnreal_lem_6 (ha.1 i) B (hB i)

theorem aux_lem_2411 (hb : AuxNs5949 n b) (he : AuxNs5949 n e) (i : ℕ) :
    aux_sym_8188 p (aux_sym_9833.aux_sym_23 p (b i - e i)) := by
  obtain ⟨B, hB⟩ := hb.2.1
  exact of_measurable_nnreal_lem_6 ((hb.1 i).sub (he.1 i)) B fun μ => tsub_le_self.trans (hB i μ)

theorem eq_of_nnreal_lem_510 (f g : ℝ → ℝ≥0) : aux_sym_9833.aux_sym_23 p (f + g) = aux_sym_9833.aux_sym_23 p f + aux_sym_9833.aux_sym_23 p g := by
  funext μ
  simp only [Pi.add_apply, aux_eq_lem_14884]
  split_ifs <;> simp

theorem eq_of_nnreal_lem_87 {f g : ℝ → ℝ≥0} (h : ∀ μ ∈ aux_decl_165 p, g μ ≤ f μ) :
    aux_sym_9833.aux_sym_23 p f = aux_sym_9833.aux_sym_23 p g + aux_sym_9833.aux_sym_23 p (f - g) := by
  funext μ
  simp only [Pi.add_apply, Pi.sub_apply, aux_eq_lem_14884]
  split_ifs with hμ
  · exact (add_tsub_cancel_of_le (h μ hμ)).symm
  · simp

theorem eq_of_nnreal_lem_130 {δ γ γ' : ℝ → ℝ≥0} (hδ : aux_sym_8188 p δ) (hγ : aux_sym_8188 p γ) (hγ' : aux_sym_8188 p γ') :
    integralPrimeNnrealDef p δ (γ + γ') = integralPrimeNnrealDef p δ γ + integralPrimeNnrealDef p δ γ' :=
  eq_of_nnreal_lem_165 hγ.1 hγ'.1 hδ.1

theorem finset_sum_lt_of_nnreal_lem_3 {γ : ℝ → ℝ≥0} (hγ : aux_sym_8188 p γ) (k : ℕ) (f : ℕ → ℝ → ℝ≥0) :
    aux_decl_156 p n (auxDef_5939 k γ) f = ∑ i ∈ Finset.range n, if i < k then integralPrimeNnrealDef p γ (aux_sym_9833.aux_sym_23 p (f i)) else 0 := by
  unfold aux_decl_156
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [auxDef_5939]
  split_ifs
  · rw [eq_of_nnreal_lem_434 hγ.2]
  · rw [show aux_sym_9833.aux_sym_23 p (0 : ℝ → ℝ≥0) = 0 from eq_of_nnreal_lem_434 fun _ _ => rfl, eq_zero_of_nnreal_lem_12]

theorem eq_of_nnreal_lem_401 {δ γ γ' : ℝ → ℝ≥0} (hδ : aux_sym_8188 p δ) (hγ : aux_sym_8188 p γ) (hγ' : aux_sym_8188 p γ') :
    integralPrimeNnrealDef p (γ + γ') δ = integralPrimeNnrealDef p γ δ + integralPrimeNnrealDef p γ' δ := by
  rw [AuxNs2241.eq_of_nnreal_lem_179, eq_of_nnreal_lem_130 hδ hγ hγ', AuxNs2241.eq_of_nnreal_lem_179, AuxNs2241.eq_of_nnreal_lem_179 δ]

theorem le_of_nnreal_lem_138 {x y : ℕ → ℝ → ℝ≥0} (hx : AuxNs5949 n x) (hy : AuxNs5949 n y) (hb : AuxNs5949 n b)
    (he : AuxNs5949 n e) (hyx : ∀ i, ∀ μ ∈ aux_decl_165 p, y i μ ≤ x i μ) (h_step_42796 : ∀ i, ∀ μ ∈ aux_decl_165 p, e i μ ≤ b i μ) :
    aux_decl_156 p n x e + aux_decl_156 p n y b ≤ aux_decl_156 p n x b + aux_decl_156 p n y e := by
  unfold aux_decl_156
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have aux_sym_9633 := aux_lem_11181 (p := p) hy i
  have pE := aux_lem_11181 (p := p) he i
  have aux_sym_2382 := aux_lem_2411 (p := p) hb he i
  have aux_sym_861 := aux_lem_2411 (p := p) hx hy i
  have h_step_20447 := aux_lem_11181 (p := p) hx i
  have hxe : integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (x i)) (aux_sym_9833.aux_sym_23 p (e i)) =
      integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (y i)) (aux_sym_9833.aux_sym_23 p (e i)) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (x i - y i)) (aux_sym_9833.aux_sym_23 p (e i)) := by
    rw [eq_of_nnreal_lem_87 (hyx i), eq_of_nnreal_lem_401 pE aux_sym_9633 aux_sym_861]
  have hxd : integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (x i)) (aux_sym_9833.aux_sym_23 p (b i - e i)) =
      integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (y i)) (aux_sym_9833.aux_sym_23 p (b i - e i)) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (x i - y i)) (aux_sym_9833.aux_sym_23 p (b i - e i)) := by
    rw [eq_of_nnreal_lem_87 (hyx i), eq_of_nnreal_lem_401 aux_sym_2382 aux_sym_9633 aux_sym_861]
  have hxb : integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (x i)) (aux_sym_9833.aux_sym_23 p (b i)) =
      integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (x i)) (aux_sym_9833.aux_sym_23 p (e i)) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (x i)) (aux_sym_9833.aux_sym_23 p (b i - e i)) := by
    rw [eq_of_nnreal_lem_87 (h_step_42796 i), eq_of_nnreal_lem_130 h_step_20447 pE aux_sym_2382]
  have hyb : integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (y i)) (aux_sym_9833.aux_sym_23 p (b i)) =
      integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (y i)) (aux_sym_9833.aux_sym_23 p (e i)) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (y i)) (aux_sym_9833.aux_sym_23 p (b i - e i)) := by
    rw [eq_of_nnreal_lem_87 (h_step_42796 i), eq_of_nnreal_lem_130 aux_sym_9633 pE aux_sym_2382]
  have := le_of_nnreal_lem_41 (p := p) (aux_sym_9833.aux_sym_23 p (x i - y i)) (aux_sym_9833.aux_sym_23 p (b i - e i))
  linarith

theorem finset_sum_mem_lem_57 (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (hb : AuxNs5949 n b) (he : AuxNs5949 n e)
    (hca : ∀ i, ∀ μ ∈ aux_decl_165 p, c i μ ≤ a i μ) (h_step_42796 : ∀ i, ∀ μ ∈ aux_decl_165 p, e i μ ≤ b i μ) :
    aux_decl_156 p n a e + aux_decl_156 p n c b =
      aux_decl_156 p n (a + c) e + ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a m ⊓ c m)) (aux_sym_9833.aux_sym_23 p (b m - e m)) := by
  unfold aux_decl_156
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have aux_sym_2443 := aux_lem_11181 (p := p) ha i
  have aux_sym_10198 := aux_lem_11181 (p := p) hc i
  have pE := aux_lem_11181 (p := p) he i
  have aux_sym_2382 := aux_lem_2411 (p := p) hb he i
  have aux_sym_2099 : aux_sym_9833.aux_sym_23 p (a i ⊓ c i) = aux_sym_9833.aux_sym_23 p (c i) := by
    funext μ
    simp only [aux_eq_lem_14884, Pi.inf_apply]
    split_ifs with hμ
    · exact inf_eq_right.2 (hca i μ hμ)
    · rfl
  have hac : integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p ((a + c) i)) (aux_sym_9833.aux_sym_23 p (e i)) =
      integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a i)) (aux_sym_9833.aux_sym_23 p (e i)) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c i)) (aux_sym_9833.aux_sym_23 p (e i)) := by
    rw [Pi.add_apply, eq_of_nnreal_lem_510, eq_of_nnreal_lem_401 pE aux_sym_2443 aux_sym_10198]
  have hcb : integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c i)) (aux_sym_9833.aux_sym_23 p (b i)) =
      integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c i)) (aux_sym_9833.aux_sym_23 p (e i)) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c i)) (aux_sym_9833.aux_sym_23 p (b i - e i)) := by
    rw [eq_of_nnreal_lem_87 (h_step_42796 i), eq_of_nnreal_lem_130 aux_sym_10198 pE aux_sym_2382]
  rw [aux_sym_2099, hac, hcb]
  ring

theorem of_nnreal_lem_54 {γ : ℝ → ℝ≥0} (hγ : aux_sym_8188 p γ) (P : Prop) [Decidable P] :
    aux_sym_8188 p (fun μ => if P then γ μ else 0) := by
  by_cases h : P
  · simpa [h] using hγ
  · simp only [h, ite_false]
    exact aux_sym_8188.aux_sym_256 (p := p)

theorem eq_of_nnreal_lem_181 (δ γ : ℝ → ℝ≥0) (P : Prop) [Decidable P] :
    integralPrimeNnrealDef p δ (fun μ => if P then γ μ else 0) = if P then integralPrimeNnrealDef p δ γ else 0 := by
  by_cases h : P
  · simp [h]
  · simp only [h, ite_false]
    exact AuxNs2241.eq_zero_of_nnreal_lem_2 δ

theorem sum_eq_of_nnreal_finset_lem_8 {δ : ℝ → ℝ≥0} (hδ : aux_sym_8188 p δ) (s t : Finset ℕ) (g : ℕ → ℕ → ℝ → ℝ≥0)
    (hg : ∀ j j', aux_sym_8188 p (g j j')) :
    ∑ j ∈ s, ∑ j' ∈ t, integralPrimeNnrealDef p δ (g j j') = integralPrimeNnrealDef p δ (fun μ => ∑ j ∈ s, ∑ j' ∈ t, g j j' μ) := by
  rw [← Finset.sum_product' (f := fun j j' => integralPrimeNnrealDef p δ (g j j')),
    ← AuxNs2241.sum_eq_of_nnreal_finset_lem hδ (fun x _ => hg x.1 x.2)]
  congr 1
  funext μ
  rw [Finset.sum_apply, ← Finset.sum_product' (f := fun j j' => g j j' μ)]

theorem finset_sum_mem_lem_50 (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (hb : AuxNs5949 n b) (he : AuxNs5949 n e)
    (h_step_42796 : ∀ i, ∀ μ ∈ aux_decl_165 p, e i μ ≤ b i μ)
    (hI1 : ∀ i μ, ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j then nnrealDef_170 p a c j j' μ else 0) = aux_sym_9833.aux_sym_23 p (a i) μ)
    (hI2 : ∀ i μ, ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j' then nnrealDef_170 p a c j j' μ else 0) = aux_sym_9833.aux_sym_23 p (c i) μ)
    (aux_sym_6526 : ∀ i μ, ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j ∧ i < j' then nnrealDef_170 p a c j j' μ else 0) = min (aux_sym_9833.aux_sym_23 p (a i) μ) (aux_sym_9833.aux_sym_23 p (c i) μ)) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (aux_decl_156 p n (auxDef_5939 (max j j') (nnrealDef_170 p a c j j')) e + aux_decl_156 p n (auxDef_5939 (min j j') (nnrealDef_170 p a c j j')) b) =
      aux_decl_156 p n (a + c) e + ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a m ⊓ c m)) (aux_sym_9833.aux_sym_23 p (b m - e m)) := by
  have hγ : ∀ j j', aux_sym_8188 p (nnrealDef_170 p a c j j') := aux_lem_13975 ha hc
  have key : ∀ j j', aux_decl_156 p n (auxDef_5939 (max j j') (nnrealDef_170 p a c j j')) e +
      aux_decl_156 p n (auxDef_5939 (min j j') (nnrealDef_170 p a c j j')) b =
      ∑ i ∈ Finset.range n, (integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (e i)) (fun μ => if i < j then nnrealDef_170 p a c j j' μ else 0) +
        integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (e i)) (fun μ => if i < j' then nnrealDef_170 p a c j j' μ else 0) +
        integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (b i - e i)) (fun μ => if i < j ∧ i < j' then nnrealDef_170 p a c j j' μ else 0)) := by
    intro j j'
    rw [finset_sum_lt_of_nnreal_lem_3 (hγ j j'), finset_sum_lt_of_nnreal_lem_3 (hγ j j'), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eq_of_nnreal_lem_181, eq_of_nnreal_lem_181, eq_of_nnreal_lem_181]
    have hB : integralPrimeNnrealDef p (nnrealDef_170 p a c j j') (aux_sym_9833.aux_sym_23 p (b i)) = integralPrimeNnrealDef p (nnrealDef_170 p a c j j') (aux_sym_9833.aux_sym_23 p (e i)) +
        integralPrimeNnrealDef p (nnrealDef_170 p a c j j') (aux_sym_9833.aux_sym_23 p (b i - e i)) := by
      rw [eq_of_nnreal_lem_87 (h_step_42796 i), eq_of_nnreal_lem_130 (hγ j j') (aux_lem_11181 he i) (aux_lem_2411 hb he i)]
    rw [hB, AuxNs2241.eq_of_nnreal_lem_179 (aux_sym_9833.aux_sym_23 p (e i)), AuxNs2241.eq_of_nnreal_lem_179 (aux_sym_9833.aux_sym_23 p (b i - e i))]
    simp only [lt_max_iff, lt_min_iff]
    by_cases h1 : i < j <;> by_cases h2 : i < j' <;> (simp [h1, h2]; try ring)
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => key j j']
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
  unfold aux_decl_156
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_add_distrib]
  have pE := aux_lem_11181 (p := p) he i
  have aux_sym_2382 := aux_lem_2411 (p := p) hb he i
  have s1 := sum_eq_of_nnreal_finset_lem_8 pE (Finset.range (n + 1)) (Finset.range (n + 1))
    (fun j j' μ => if i < j then nnrealDef_170 p a c j j' μ else 0) (fun j j' => of_nnreal_lem_54 (hγ j j') _)
  have s2 := sum_eq_of_nnreal_finset_lem_8 pE (Finset.range (n + 1)) (Finset.range (n + 1))
    (fun j j' μ => if i < j' then nnrealDef_170 p a c j j' μ else 0) (fun j j' => of_nnreal_lem_54 (hγ j j') _)
  have aux_sym_7098 := sum_eq_of_nnreal_finset_lem_8 aux_sym_2382 (Finset.range (n + 1)) (Finset.range (n + 1))
    (fun j j' μ => if i < j ∧ i < j' then nnrealDef_170 p a c j j' μ else 0) (fun j j' => of_nnreal_lem_54 (hγ j j') _)
  beta_reduce at s1 s2 aux_sym_7098
  rw [s1, s2, aux_sym_7098, show (fun μ => ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j then nnrealDef_170 p a c j j' μ else 0)) = aux_sym_9833.aux_sym_23 p (a i) from funext (hI1 i),
    show (fun μ => ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j' then nnrealDef_170 p a c j j' μ else 0)) = aux_sym_9833.aux_sym_23 p (c i) from funext (hI2 i),
    show (fun μ => ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j ∧ i < j' then nnrealDef_170 p a c j j' μ else 0)) = aux_sym_9833.aux_sym_23 p (a i ⊓ c i) from ?_]
  · rw [Pi.add_apply, eq_of_nnreal_lem_510, eq_of_nnreal_lem_401 pE (aux_lem_11181 ha i) (aux_lem_11181 hc i), AuxNs2241.eq_of_nnreal_lem_179 (aux_sym_9833.aux_sym_23 p (e i)),
      AuxNs2241.eq_of_nnreal_lem_179 (aux_sym_9833.aux_sym_23 p (e i)), AuxNs2241.eq_of_nnreal_lem_179 (aux_sym_9833.aux_sym_23 p (b i - e i))]
  · funext μ
    rw [aux_sym_6526 i μ]
    simp only [aux_eq_lem_14884, Pi.inf_apply]
    split_ifs <;> simp


end aux_sym_9833.MeasurableMeasureNs75
