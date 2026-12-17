import Proofs.Galois.GaloisIntermediateFieldValuation6
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs5253

open Module
open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}

theorem finset_eq_of_nnreal_lem_6 {n : ℕ} (f : Fin (n + 1) → ℝ≥0) :
    Finset.univ.sup f = max (f 0) (Finset.univ.sup fun i : Fin n => f i.succ) := by
  rw [Fin.univ_succ, Finset.sup_cons, Finset.sup_map]
  rfl

theorem finset_sum_iff_lem {n : ℕ} {y : V} {x : Fin n → V} :
    AuxNs3290 b ν (Fin.cons y x : Fin (n + 1) → V) ↔ ∀ (a₀ : Ω) (a : Fin n → Ω),
      ν (a₀ • y + ∑ i, a i • x i) = max (b a₀) (Finset.univ.sup fun i => b (a i)) := by
  constructor
  · intro h a₀ a
    have h1 := h (Fin.cons a₀ a)
    rw [Fin.sum_univ_succ, finset_eq_of_nnreal_lem_6] at h1
    simpa using h1
  · intro h a
    rw [Fin.sum_univ_succ, finset_eq_of_nnreal_lem_6]
    simpa using h (a 0) fun i => a i.succ

theorem AuxNs3290.aux_decl_195 {n : ℕ} {y : V} {x : Fin n → V} (h : AuxNs3290 b ν (Fin.cons y x : Fin (n + 1) → V)) :
    AuxNs3290 b ν x := by
  intro a
  have h1 := finset_sum_iff_lem.mp h 0 a
  rw [zero_smul, zero_add, Valuation.map_zero] at h1
  rw [h1]
  exact max_eq_right (by positivity)

theorem eq_of_nnreal_lem_82 {x y : Ω} {m : ℝ≥0} (hy : b y ≤ m) : max (b (x + y)) m = max (b x) m := by
  apply le_antisymm
  · exact max_le ((Valuation.map_add b x y).trans (max_le_max le_rfl hy)) (le_max_right _ _)
  · refine max_le ?_ (le_max_right _ _)
    calc b x = b ((x + y) + -y) := by rw [add_neg_cancel_right]
      _ ≤ max (b (x + y)) (b (-y)) := Valuation.map_add b _ _
      _ ≤ max (b (x + y)) m := max_le_max le_rfl (by rwa [Valuation.map_neg])

theorem finset_eq_of_nnreal_lem_12 {n : ℕ} {a d : Fin n → Ω} {m : ℝ≥0} (hd : ∀ i, b (d i) ≤ m) :
    max m (Finset.univ.sup fun i => b (a i + d i)) = max m (Finset.univ.sup fun i => b (a i)) := by
  apply le_antisymm
  · refine max_le (le_max_left _ _) (Finset.sup_le fun i _ => ?_)
    have hi : b (a i) ≤ Finset.univ.sup fun i => b (a i) :=
      Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
    exact (Valuation.map_add b _ _).trans (max_le (hi.trans (le_max_right _ _)) ((hd i).trans (le_max_left _ _)))
  · refine max_le (le_max_left _ _) (Finset.sup_le fun i _ => ?_)
    have hi : b (a i + d i) ≤ Finset.univ.sup fun i => b (a i + d i) :=
      Finset.le_sup (f := fun i => b (a i + d i)) (Finset.mem_univ i)
    calc b (a i) = b ((a i + d i) + -d i) := by rw [add_neg_cancel_right]
      _ ≤ max (b (a i + d i)) (b (-d i)) := Valuation.map_add b _ _
      _ ≤ max m (Finset.univ.sup fun i => b (a i + d i)) :=
          max_le (hi.trans (le_max_right _ _)) ((by rw [Valuation.map_neg]; exact hd i : b (-d i) ≤ m).trans (le_max_left _ _))

theorem AuxNs3290.sum_lem_54 {n : ℕ} {y : V} {x : Fin n → V} (h : AuxNs3290 b ν (Fin.cons y x : Fin (n + 1) → V))
    {t : Fin n → Ω} (ht : ∀ i, b (t i) ≤ 1) :
    AuxNs3290 b ν (Fin.cons (y + ∑ i, t i • x i) x : Fin (n + 1) → V) := by
  rw [finset_sum_iff_lem] at h ⊢
  intro a₀ a
  have hs : a₀ • (y + ∑ i, t i • x i) + ∑ i, a i • x i = a₀ • y + ∑ i, (a i + a₀ * t i) • x i := by
    simp only [smul_add, Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]
    abel
  rw [hs, h]
  refine finset_eq_of_nnreal_lem_12 fun i => ?_
  rw [map_mul]
  exact mul_le_of_le_one_right (by positivity) (ht i)

theorem AuxNs3290.aux_lem_1032 {n : ℕ} {y : V} {x : Fin n → V} (h : AuxNs3290 b ν (Fin.cons y x : Fin (n + 1) → V))
    {t : Fin n → Ω} (ht : ∀ i, b (t i) ≤ 1) :
    AuxNs3290 b ν (Fin.cons y (fun i => x i + t i • y) : Fin (n + 1) → V) := by
  rw [finset_sum_iff_lem] at h ⊢
  intro a₀ a
  have hs : a₀ • y + ∑ i, a i • (x i + t i • y) = (a₀ + ∑ i, a i * t i) • y + ∑ i, a i • x i := by
    simp only [smul_add, Finset.sum_add_distrib, add_smul, Finset.sum_smul, smul_smul]
    abel
  rw [hs, h]
  refine eq_of_nnreal_lem_82 (Valuation.map_sum_le b fun i _ => ?_)
  rw [map_mul]
  exact (mul_le_of_le_one_right (by positivity) (ht i)).trans
    (Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i))

theorem AuxNs3290.of_submodule_lem_23 {n : ℕ} {y : V} {x x' : Fin n → V}
    (h : AuxNs3290 b ν (Fin.cons y x : Fin (n + 1) → V)) (h' : AuxNs3290 b ν x')
    (hs : Submodule.span Ω (Set.range x') = Submodule.span Ω (Set.range x)) :
    AuxNs3290 b ν (Fin.cons y x' : Fin (n + 1) → V) := by
  have hx : AuxNs3290 b ν x := AuxNs3290.aux_decl_195 h
  rw [finset_sum_iff_lem] at h ⊢
  intro a₀ a
  have hm : ∑ i, a i • x' i ∈ Submodule.span Ω (Set.range x) :=
    hs ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨β, hβ⟩ := AuxNs3290.aux_sym_143 _ hm
  rw [hβ, h, ← hx, ← hβ, h']

theorem AuxNs3290.aux_lem_610 {m n : ℕ} {e : Fin n → V} (h : AuxNs3290 b ν e) (σ : Fin m ≃ Fin n) :
    AuxNs3290 b ν (e ∘ σ) := by
  intro a
  have hs : ∑ i, a i • (e ∘ σ) i = ∑ j, a (σ.symm j) • e j :=
    (Equiv.sum_comp σ fun j => a (σ.symm j) • e j).symm.trans (by simp) |>.symm
  rw [hs, h]
  apply le_antisymm
  · exact Finset.sup_le fun j _ => Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ (σ.symm j))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun j => b (a (σ.symm j))) (Finset.mem_univ (σ i))
    simpa using this

theorem submodule_eq_of_lin_indep_lem {n : ℕ} {x y : Fin n → V} (hx : LinearIndependent Ω x)
    (hy : LinearIndependent Ω y) (hm : ∀ i, x i ∈ Submodule.span Ω (Set.range y)) :
    Submodule.span Ω (Set.range x) = Submodule.span Ω (Set.range y) := by
  have : FiniteDimensional Ω (Submodule.span Ω (Set.range y)) :=
    FiniteDimensional.span_of_finite Ω (Set.finite_range y)
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.range_subset_iff.mpr hm)) ?_
  rw [finrank_span_eq_card hx, finrank_span_eq_card hy]

end aux_sym_5167.AuxNs6291.AuxNs5253
