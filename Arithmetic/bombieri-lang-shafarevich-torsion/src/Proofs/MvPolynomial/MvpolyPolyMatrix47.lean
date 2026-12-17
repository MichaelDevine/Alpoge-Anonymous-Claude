import Proofs.MvPolynomial.MvpolyMatrixFilter
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom4
import Proofs.Derivation.DerivationMatrixDet12
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_10004.AuxNs3998.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open AuxNs (aux_sym_7787 aux_sym_7951 AuxNs781)
open aux_sym_10004.AuxNs6173 (AuxStruct101 AuxNs2883 aux_sym_7939)
open scoped Classical
open AuxNs (aux_sym_377 aux_sym_9762)
abbrev Φ : Type := RatFunc aux_sym_7787
instance : AuxNs.AuxNs699 aux_sym_7787 Φ := AuxNs.aux_lem_11441 RatFunc.transcendental_X RatFunc.adjoin_X
def aux_decl_268 : Fin 2 → Φ := ![RatFunc.X, 1]
theorem aux_ne_zero_lem_189 : aux_decl_268 ≠ 0 := fun h => one_ne_zero (congrFun h 1)
theorem eq_zero_of_aeval_lem_4 {G : aux_sym_7951 aux_sym_7787 1} {d : ℕ} (h : G.IsHomogeneous d) (z : aeval aux_decl_268 G = 0) : G = 0 := by
  rw [← Polynomial.homogenize_eq_of_isHomogeneous h rfl, transcendental_iff.1 RatFunc.transcendental_X _
    ((comp_aeval_apply _ (Polynomial.aeval RatFunc.X) G).trans ((congrArg (aeval · G) (funext fun i => by
      fin_cases i <;> simp [aux_decl_268])).trans z)), Polynomial.homogenize_zero]
theorem aeval_eq_of_eval_lem {ι : Type} [Fintype ι] {G : ι → aux_sym_7951 aux_sym_7787 1} {m : ℕ} (h : ∀ i, (G i).IsHomogeneous m)
    (z : ∀ t, (∀ i, eval t (G i) = 0) → t = 0) : AuxNs.ht aux_sym_7787 (fun i => aeval aux_decl_268 (G i)) = m * AuxNs.ht aux_sym_7787 aux_decl_268 := by
  have : ∀ v : aux_sym_9762 aux_sym_7787 Φ, v.aux_decl_853 (fun i => aeval aux_decl_268 (G i)) = m * v.aux_decl_853 aux_decl_268 := fun v => by
    obtain ⟨x, hx⟩ := v.aux_lem_30106 aux_ne_zero_lem_189
    obtain ⟨i, hi⟩ := not_forall.1 fun h => hx.1 (z x h)
    exact aux_sym_9762.aux_eq_lem_7032 (i := i) (fun j => ((aux_sym_9762.aux_iff_lem_1017 (h j)).1 (v.aux_lem_30857 aux_decl_268 _)).mono (add_zero _).ge)
      fun k => hi ((hx.aux_iff_lem_1017 (h i)).1 ((aux_sym_9762.aux_iff_lem_1017 (h i)).2 k))
  simp only [AuxNs.ht, this, ← mul_neg]
  exact ((AddMonoidHom.mulLeft (m : ℤ)).map_finsum (AuxNs.aux_lem_11095 aux_decl_268)).symm
theorem alg_hom_eq_zero_lem_25 (c : aux_sym_7787) : aux_sym_377 aux_sym_7787 (algebraMap aux_sym_7787 Φ c) = 0 := by
  simpa [-RatFunc.algebraMap_eq_C] using (AuxNs.sum_eq_lem_78 (k := aux_sym_7787) (algebraMap aux_sym_7787 Φ c)).symm
theorem aux_eq_zero_lem_847 : aux_sym_377 aux_sym_7787 (1 : Φ) = 0 := map_one (algebraMap aux_sym_7787 Φ) ▸ alg_hom_eq_zero_lem_25 1
theorem aux_eq_lem_1496 (u : Φ) : aux_sym_377 aux_sym_7787 u⁻¹ = aux_sym_377 aux_sym_7787 u := by
  have := AuxNs.sum_eq_lem_78 (k := aux_sym_7787) u⁻¹
  simp only [aux_sym_9762.aux_eq_lem_15486, AuxNs.sum_eq_lem_668] at this
  exact_mod_cast this.symm
theorem aux_sym_4050 (u : Φ) : AuxNs.ht aux_sym_7787 ![u, 1] = aux_sym_377 aux_sym_7787 u :=
  le_antisymm (by simpa [aux_eq_zero_lem_847] using AuxNs.sum_le_lem_119 (k := aux_sym_7787) ![u, 1] (j := 1) one_ne_zero)
    (by simpa using AuxNs.aux_le_lem_6376 (k := aux_sym_7787) ![u, 1] 0 1)
theorem aux_lt_lem_568 : 0 < AuxNs.ht aux_sym_7787 aux_decl_268 := (Nat.cast_pos.2 (AuxNs.aux_lem_386 RatFunc.transcendental_X)).trans_eq (aux_sym_4050 _).symm
theorem aux_sym_393 (u w : Φ) : AuxNs.ht aux_sym_7787 ![1, u, w] ≤ aux_sym_377 aux_sym_7787 u + aux_sym_377 aux_sym_7787 w := by
  simpa [aux_eq_zero_lem_847, Fin.sum_univ_succ] using AuxNs.sum_le_lem_119 (k := aux_sym_7787) ![1, u, w] (j := 0) one_ne_zero
theorem aux_lem_25787 (u w : Φ) : aux_sym_377 aux_sym_7787 (u + w) ≤ aux_sym_377 aux_sym_7787 u + aux_sym_377 aux_sym_7787 w := by
  exact_mod_cast (AuxNs.aux_le_lem_515 (k := aux_sym_7787) (y := ![1, u, w]) (u := u + w) (j := 0) fun h => ⟨one_ne_zero, fun v _ => by
    simpa using (v.aux_iff_lem_29 h).1 ((v.aux_lem_13899 ![1, u, w] 1).add (v.aux_lem_13899 ![1, u, w] 2))⟩).trans (aux_sym_393 u w)
theorem aux_lem_20898 (u w : Φ) : aux_sym_377 aux_sym_7787 (u * w) ≤ aux_sym_377 aux_sym_7787 u + aux_sym_377 aux_sym_7787 w := by
  have := (AuxNs.aux_le_lem_6376 (k := aux_sym_7787) ![1, u, w⁻¹] 1 2).trans (aux_sym_393 u w⁻¹)
  rw [aux_eq_lem_1496, show ![1, u, w⁻¹] 1 / ![1, u, w⁻¹] 2 = u * w from div_inv_eq_mul u w] at this
  exact_mod_cast this

end aux_sym_10004.AuxNs3998.U
