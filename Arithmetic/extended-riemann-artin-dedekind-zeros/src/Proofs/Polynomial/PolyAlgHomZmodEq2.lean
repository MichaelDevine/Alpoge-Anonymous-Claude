module
public import Proofs.Polynomial.PolyRingHomAlgHom18
public import Proofs.Topology.ZmodFilterFinset

@[expose] public section

open Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs857.AuxNs4557

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10033 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs1905 aux_sym_10207.Filter

section Closure

variable {p : ℕ} [Fact p.Prime]

theorem alg_hom_zmod_eq_lem_8 (f g : (ZMod p)[X]) :
    aux_sym_6382 (f.map (algebraMap (ZMod p) (aux_sym_7932 p))) (g.map (algebraMap (ZMod p) (aux_sym_7932 p))) = aux_sym_6382 f g := by
  simp only [aux_sym_6382, Polynomial.natDegree_map]

theorem aux_lem_28551 (a b : ZMod p) :
    aux_sym_177 (algebraMap (ZMod p) (aux_sym_7932 p) a) (algebraMap (ZMod p) (aux_sym_7932 p) b) = aux_sym_138 (K := aux_sym_7932 p) p (aux_sym_177 a b) := by
  unfold aux_sym_177
  by_cases ha : a = 0
  · simp [ha, aux_sym_138]
  · have ha' : algebraMap (ZMod p) (aux_sym_7932 p) a ≠ 0 := (_root_.map_ne_zero _).mpr ha
    simp [ha, ha', aux_sym_138, map_div₀]

theorem aux_sym_2753 : aux_sym_138 (K := aux_sym_7932 p) p (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty := by
  simp [aux_sym_138]

theorem alg_hom_zmod_eq_lem_3 (v : ZMod p) :
    aux_sym_138 (K := aux_sym_7932 p) p (v : OnePoint (ZMod p)) = ((algebraMap (ZMod p) (aux_sym_7932 p) v : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) := by
  simp [aux_sym_138]

theorem eq_of_zmod_lem_384 (f g : (ZMod p)[X]) (x : OnePoint (ZMod p)) :
    aux_decl_216 f g (aux_sym_138 (K := aux_sym_7932 p) p x) = aux_sym_138 (K := aux_sym_7932 p) p (polyCoeffEvalDef_11 f g x) := by
  unfold aux_decl_216 algHomZmodDef_3
  cases x with
  | infty =>
    rw [aux_sym_2753]
    simp only [polyCoeffEvalDef_11, OnePoint.elim_infty, alg_hom_zmod_eq_lem_8, Polynomial.coeff_map]
    exact aux_lem_28551 _ _
  | coe v =>
    rw [alg_hom_zmod_eq_lem_3]
    simp only [polyCoeffEvalDef_11, OnePoint.elim_some, Polynomial.eval_map, Polynomial.eval₂_at_apply]
    exact aux_lem_28551 _ _

theorem alg_hom_zmod_lem (f g : (ZMod p)[X]) (x : OnePoint (ZMod p)) :
    aux_sym_5435 (aux_sym_138 (K := aux_sym_7932 p) p x) (f.map (algebraMap (ZMod p) (aux_sym_7932 p))) (g.map (algebraMap (ZMod p) (aux_sym_7932 p))) =
      (aux_sym_5435 x f g).map (algebraMap (ZMod p) (aux_sym_7932 p)) := by
  cases x with
  | infty =>
    rw [aux_sym_2753]
    simp only [aux_sym_5435, OnePoint.elim_infty]
  | coe v =>
    rw [alg_hom_zmod_eq_lem_3]
    simp only [aux_sym_5435, OnePoint.elim_some, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C]

theorem alg_hom_zmod_eq_lem_7 (D : ℕ) (q : (ZMod p)[X]) (x : OnePoint (ZMod p)) :
    aux_sym_7900 (aux_sym_138 (K := aux_sym_7932 p) p x) D (q.map (algebraMap (ZMod p) (aux_sym_7932 p))) = aux_sym_7900 x D q := by
  cases x with
  | infty =>
    rw [aux_sym_2753]
    simp only [aux_sym_7900, OnePoint.elim_infty, Polynomial.natDegree_map]
  | coe v =>
    rw [alg_hom_zmod_eq_lem_3]
    simp only [aux_sym_7900, OnePoint.elim_some]
    exact (Polynomial.eq_rootMultiplicity_map (algebraMap (ZMod p) (aux_sym_7932 p)).injective v).symm

theorem eq_of_zmod_lem_382 (f g : (ZMod p)[X]) (x : OnePoint (ZMod p)) (hx : polyCoeffEvalDef_11 f g x = x) :
    aux_decl_216 f g (aux_sym_138 (K := aux_sym_7932 p) p x) = aux_sym_138 (K := aux_sym_7932 p) p x ∧
      zmodDef_205 f g (aux_sym_138 (K := aux_sym_7932 p) p x) = aux_sym_7900 x (aux_sym_6382 f g) (aux_sym_5435 x f g) := by
  have h1 := eq_of_zmod_lem_384 f g x
  rw [hx] at h1
  refine ⟨h1, ?_⟩
  unfold zmodDef_205
  rw [h1]
  exact (congrArg (aux_sym_7900 (aux_sym_138 (K := aux_sym_7932 p) p x) (aux_sym_6382 f g)) (alg_hom_zmod_lem f g x)).trans (alg_hom_zmod_eq_lem_7 _ _ x)

end Closure

section Identity

variable {k : Type} [Field k]

theorem aux_eq_lem_2445 : aux_sym_6382 (1 : k[X]) X = 1 := by
  simp [aux_sym_6382]

theorem poly_eq_lem_135 (x : OnePoint k) : polyCoeffEvalDef_11 (1 : k[X]) X x = x := by
  cases x with
  | infty => simp [polyCoeffEvalDef_11, aux_eq_lem_2445, aux_sym_177, Polynomial.coeff_one]
  | coe v => simp [polyCoeffEvalDef_11, aux_sym_177]

theorem poly_eq_lem_85 (x : OnePoint k) : aux_sym_7900 x 1 (aux_sym_5435 x (1 : k[X]) X) = 1 := by
  cases x with
  | infty => simp [aux_sym_7900, aux_sym_5435]
  | coe v => simp [aux_sym_7900, aux_sym_5435, Polynomial.rootMultiplicity_X_sub_C_self]

end Identity

section AuxNs5259

variable {p : ℕ} [Fact p.Prime]

theorem aux_injective_lem_32 : Function.Injective fun v : Fin 3 => AuxNs269.aux_sym_205 p (aux_sym_115 v) := by
  intro i j h
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  fin_cases i <;> fin_cases j <;> simp [AuxNs269.aux_sym_205, aux_sym_115] at h ⊢
  all_goals first | exact h1 (by linear_combination h) | exact h1 (by linear_combination -h)

theorem aux_eq_lem_1997 (v : Fin 3) : zmodDef_246 p (AuxNs269.aux_sym_205 p (aux_sym_115 v)) = v := by
  have hinj := aux_injective_lem_32 (p := p)
  unfold zmodDef_246
  split_ifs with h0 h1
  · exact (hinj h0).symm
  · exact (hinj h1).symm
  · fin_cases v
    · exact absurd rfl h0
    · exact absurd rfl h1
    · rfl

theorem sum_eq_lem_872 {β : Type*} [AddCommMonoid β] (f : Fin 3 → β) :
    ∑ x ∈ zmodFinsetDef_21 p, f (zmodDef_246 p x) = ∑ v, f v := by
  classical
  unfold zmodFinsetDef_21
  rw [Finset.sum_image (fun a _ b _ h => aux_injective_lem_32 h)]
  exact Finset.sum_congr rfl fun v _ => by rw [aux_eq_lem_1997]

theorem card_eq_lem_147 : (zmodFinsetDef_21 p).card = 3 := by
  classical
  unfold zmodFinsetDef_21
  rw [Finset.card_image_of_injective _ aux_injective_lem_32]
  simp

theorem eq_of_zmod_lem_4 {x : OnePoint (ZMod p)} (hx : x ∈ zmodFinsetDef_21 p) : AuxNs269.aux_sym_205 p (aux_sym_115 (zmodDef_246 p x)) = x := by
  classical
  unfold zmodFinsetDef_21 at hx
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
  rw [aux_eq_lem_1997]

theorem aux_mem_lem_2752 (v : Fin 3) : AuxNs269.aux_sym_205 p (aux_sym_115 v) ∈ zmodFinsetDef_21 p := by
  classical
  unfold zmodFinsetDef_21
  exact Finset.mem_image.2 ⟨v, Finset.mem_univ _, rfl⟩

theorem aux_lem_17329 (x : OnePoint (ZMod p)) : ∃ t : AuxNs269, AuxNs269.aux_sym_205 p t = x := by
  cases x with
  | infty => exact ⟨none, rfl⟩
  | coe k =>
    refine ⟨some ((k.val : ℕ) : ℤ), ?_⟩
    show ((((k.val : ℕ) : ℤ) : ZMod p) : OnePoint (ZMod p)) = (k : OnePoint (ZMod p))
    simp

end AuxNs5259

end aux_sym_10207.Filter.AuxNs857.AuxNs4557
