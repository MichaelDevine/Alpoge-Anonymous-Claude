module
public import Proofs.Measure.MeasurePolyFilterLe5
public import Proofs.Measure.MeasurePolyRingHom2

@[expose] public section

open Polynomial Matrix
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs560
variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k') {ι : Type}
theorem eq_of_poly_lem_44 (l : OnePoint k) (x y : k[X]) :
    aux_sym_5435 (l.map φ) (x.map φ) (y.map φ) = (aux_sym_5435 l x y).map φ := by
  cases l <;> simp [aux_sym_5435, Polynomial.map_sub]
theorem eq_of_poly_lem_43 (b : OnePoint k) (D : ℕ) (q : k[X]) :
    aux_sym_7900 (b.map φ) D (q.map φ) = aux_sym_7900 b D q := by
  cases b <;> simp [aux_sym_7900, ← eq_rootMultiplicity_map φ.injective]
theorem of_poly_finset_lem_7 {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D : ℕ} {x y : k[X]}
    (h : auxDef_8598 n N b l D x y) :
    auxDef_8598 n N (fun v => (b v).map φ) (fun v => (l v).map φ) D (x.map φ) (y.map φ) := by
  refine ⟨by simpa using h.1, by simpa using h.2.1, fun v aux_sym_6589 => ?_⟩
  rw [eq_of_poly_lem_44, eq_of_poly_lem_43, Polynomial.map_eq_zero]
  exact h.2.2 v aux_sym_6589
theorem eq_of_finset_lem_193 (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    polyProdDef_10 n N (fun v => (b v).map φ) = (polyProdDef_10 n N b).map φ := by
  rw [polyProdDef_10, polyProdDef_10, Polynomial.map_prod]
  exact Finset.prod_congr rfl fun v _ => by cases b v <;> simp
theorem le_of_poly_finset_lem_7 {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : auxDef_13083 (fun v => 2 * n v) N f g) {f' g' : k'[X]} (h' : IsCoprime f' g') :
    auxDef_1133 (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤
      aux_sym_2569 (fun v => 2 * n v) N f g := by
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ :=
    poly_sum_le_of_finset_lem n N (id : OnePoint k → OnePoint k) id (Set.injOn_id _)
  obtain ⟨f₀, g₀, h₀, h₀'⟩ := aux_lem_23328 (fun v => 2 * n v) (fun v => even_two_mul _) N
  have hle := h.2 f₀ g₀ h₀.1
  have hk := le_of_poly_finset_lem_9 (Set.injOn_id _) hG hs hs' hd h.1
  have e1 : f * y = g * x → aux_sym_2569 (fun v => 2 * n v) N f g = 2 * G := hk.1
  have e2 : f * y ≠ g * x → aux_sym_2569 (fun v => 2 * n v) N f g ≤ -(2 * G) := hk.2
  have hinj : Set.InjOn (fun v : OnePoint k => v.map φ) N :=
    fun u _ v _ e => Option.map_injective φ.injective e
  have hd' : x.map φ * y'.map φ - y.map φ * x'.map φ = polyProdDef_10 n N (fun v => (id v).map φ) := by
    rw [eq_of_finset_lem_193, ← hd, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul]
  have hk' := le_of_poly_finset_lem_9 hinj hG (of_poly_finset_lem_7 φ hs) (of_poly_finset_lem_7 φ hs') hd' h'
  have aux_sym_7858 : f' * y.map φ = g' * x.map φ →
      auxDef_1133 (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' = 2 * G := hk'.1
  have aux_sym_755 : f' * y.map φ ≠ g' * x.map φ →
      auxDef_1133 (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤ -(2 * G) := hk'.2
  by_cases e : f * y = g * x <;> by_cases e' : f' * y.map φ = g' * x.map φ
  all_goals first | have := e1 e | have := e2 e
  all_goals first | have := aux_sym_7858 e' | have := aux_sym_755 e'
  all_goals omega
theorem finset_eq_of_poly_lem (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    auxDef_1133 (fun v => a (N.equivFin.symm v)) Finset.univ (fun v => b (N.equivFin.symm v))
      (fun v => l (N.equivFin.symm v)) f g = auxDef_1133 a N b l f g := by
  rw [auxDef_1133, auxDef_1133, Equiv.sum_comp N.equivFin.symm fun v : N => aux_sym_2126 (a v) (b v) (l v) f g,
    Finset.sum_coe_sort N fun v => aux_sym_2126 (a v) (b v) (l v) f g]
variable [DecidableEq k']
theorem aux_eq_lem_4125 [Finite k] [Infinite k'] : ∃ (γ : GL (Fin 2) k') (b : OnePoint k → k'),
    ∀ v, γ • (b v : OnePoint k') = v.map φ := by
  obtain ⟨c, hc⟩ : ∃ c : k', ∀ a, φ a - c ≠ 0 := by
    by_contra! h
    have : Finite k' := Finite.of_surjective φ fun c => (h c).imp fun a e => (sub_eq_zero.1 e)
    exact not_finite k'
  refine ⟨GeneralLinearGroup.mkOfDetNeZero !![c, 1; 1, 0] (by simp),
    fun v => v.elim 0 fun a => (φ a - c)⁻¹, fun v => ?_⟩
  cases v with
  | infty => simp [OnePoint.smul_some_eq_ite]
  | coe a =>
    simp [OnePoint.smul_some_eq_ite, hc a]
    linear_combination c * mul_inv_cancel₀ (hc a)
theorem aux_lem_2244 {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : auxDef_13083 (fun v => 2 * n v) N f g) (γ : GL (Fin 2) k') (b : OnePoint k → OnePoint k')
    (hb : ∀ v, γ • b v = v.map φ) : ∃ F G : k'[X], IsCoprime F G ∧
      auxDef_1133 (fun v => 2 * n v) N b (fun v => v.map φ) F G = aux_sym_2569 (fun v => 2 * n v) N f g ∧
      (∀ s, polyCoeffEvalDef_11 F G (b s) = (polyCoeffEvalDef_11 f g s).map φ) ∧
      ∀ F' G', IsCoprime F' G' →
        auxDef_1133 (fun v => 2 * n v) N b (fun v => v.map φ) F' G' ≤
          aux_sym_2569 (fun v => 2 * n v) N f g := by
  obtain ⟨aux_sym_5060, aux_sym_1515⟩ := eq_of_poly_ring_hom_lem_29 φ (fun v => 2 * n v) N id id f g
  have hc : IsCoprime (f.map φ) (g.map φ) := by simpa using h.1.map (mapRingHom φ)
  obtain ⟨hcop, aux_sym_3898, hlv⟩ :=
    of_poly_finset_lem γ (fun v => 2 * n v) N b (fun v : OnePoint k => v.map φ) hc
  refine ⟨_, _, hcop, ?_, fun s => by rw [hlv, hb]; exact aux_sym_1515 s, fun F' G' hFG => ?_⟩
  · rw [aux_sym_3898, show (fun v => γ • b v) = fun v : OnePoint k => v.map φ from funext hb]
    exact aux_sym_5060
  obtain ⟨h_step_35309, h_step_24109, -⟩ := of_poly_finset_lem γ⁻¹ (fun v => 2 * n v) N
    (fun v : OnePoint k => v.map φ) (fun v => v.map φ) hFG
  rw [show (fun v : OnePoint k => γ⁻¹ • v.map φ) = b from
    funext fun v => by rw [← hb, inv_smul_smul]] at h_step_24109
  rw [← h_step_24109]
  exact le_of_poly_finset_lem_7 φ h h_step_35309

end aux_sym_4249.aux_sym_1256.AuxNs560
