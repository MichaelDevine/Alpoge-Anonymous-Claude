import Proofs.Valuation.ValuationDerivationPoly
import Proofs.Valuation.ValuationRingHomAlgHomEq

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal

section Linear
variable {k V V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

theorem mem_of_submodule_lem_48 {U : Submodule k V} {U' : Submodule k V'} {u : V} {q : V'} (hu : u ∈ U) (hq : q ∈ U') :
    u ⊗ₜ[k] q ∈ box U U' := Submodule.apply_mem_map₂ (TensorProduct.mk k V V') hu hq

theorem of_submodule_lem_39 {U : Submodule k V} {U' : Submodule k V'} {p : V ⊗[k] V' → Prop}
    (tmul : ∀ u ∈ U, ∀ q ∈ U', p (u ⊗ₜ[k] q)) (add : ∀ s t, p s → p t → p (s + t)) {s : V ⊗[k] V'}
    (hs : s ∈ box U U') : p s := by
  refine Submodule.iSup_induction _ (motive := p) hs ?_ ?_ add
  · rintro u _ ⟨q, hq, rfl⟩
    exact tmul u u.2 q hq
  · simpa using tmul 0 U.zero_mem 0 U'.zero_mem

theorem aux_lem_19508 {U W : Submodule k V} {U' W' : Submodule k V'} (h : U ≤ W) (h' : U' ≤ W') : box U U' ≤ box W W' :=
  Submodule.map₂_le_map₂ h h'

theorem submodule_mem_lem_31 (s : V ⊗[k] V') : s ∈ box (⊤ : Submodule k V) (⊤ : Submodule k V') := by
  induction s using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul u q => exact mem_of_submodule_lem_48 trivial trivial
  | add s t hs ht => exact Submodule.add_mem _ hs ht

theorem aux_mem_lem_279 {A : Set V} {A' : Set V'} {u : V} {q : V'} (hu : u ∈ A) (hq : q ∈ A') :
    u ⊗ₜ[k] q ∈ aux_sym_10018 k A A' := AddSubgroup.subset_closure ⟨u, hu, q, hq, rfl⟩

theorem aux_lem_19310 {A : Set V} {A' : Set V'} {p : V ⊗[k] V' → Prop}
    (tmul : ∀ u ∈ A, ∀ q ∈ A', p (u ⊗ₜ[k] q)) (zero : p 0) (add : ∀ s t, p s → p t → p (s + t))
    (neg : ∀ s, p s → p (-s)) {s : V ⊗[k] V'} (hs : s ∈ aux_sym_10018 k A A') : p s := by
  induction hs using AddSubgroup.closure_induction with
  | mem _ h => obtain ⟨u, hu, q, hq, rfl⟩ := h; exact tmul u hu q hq
  | zero => exact zero
  | add s t _ _ hs ht => exact add s t hs ht
  | neg s _ hs => exact neg s hs

theorem aux_lem_22183 {A B : Set V} {A' B' : Set V'} (h : A ⊆ B) (h' : A' ⊆ B') : aux_sym_10018 k A A' ≤ aux_sym_10018 k B B' :=
  AddSubgroup.closure_mono (Set.image2_subset h h')

variable {b : Valuation k ℝ≥0} {ν : V → ℝ≥0} {r : ℕ} {e : Fin r → V}

theorem aux_eq_zero_lem_229 (h : AuxNs3290 b ν e) : ν 0 = 0 := by
  have := h 0
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, map_zero] at this
  rw [this]
  exact le_antisymm (Finset.sup_le fun _ _ => le_rfl) zero_le

theorem aux_lem_4613 (h : AuxNs3290 b ν e) (c : k) (l : Fin r) : ν (c • e l) = b c := by
  classical
  have := h (Pi.single l c)
  rw [Finset.sum_eq_single l (fun m _ hm => by simp [hm]) (by simp), Pi.single_eq_same] at this
  rw [this]
  refine le_antisymm (Finset.sup_le fun m _ => ?_) ?_
  · by_cases hm : m = l
    · subst hm; simp
    · simp [hm]
  · simpa using Finset.le_sup (f := fun m => b ((Pi.single l c : Fin r → k) m)) (Finset.mem_univ l)

theorem aux_eq_lem_14122 (h : AuxNs3290 b ν e) (l : Fin r) : ν (e l) = 1 := by simpa using aux_lem_4613 h 1 l

theorem aux_lem_31098 (h : AuxNs3290 b ν e) (a : Fin r → k) (l : Fin r) : b (a l) ≤ ν (∑ m, a m • e m) := by
  rw [h a]
  exact Finset.le_sup (f := fun m => b (a m)) (Finset.mem_univ l)

theorem lin_indep_lem_72 (h : AuxNs3290 b ν e) : LinearIndependent k e := by
  rw [Fintype.linearIndependent_iff]
  intro a ha l
  have := aux_lem_31098 h a l
  rw [ha, aux_eq_zero_lem_229 h] at this
  simpa using this

end Linear

theorem aux_lem_10854 {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_6360 (x * y) = aux_sym_6360 x + aux_sym_6360 y := by
  unfold aux_sym_6360
  rw [NNReal.coe_mul, Real.log_mul (by simpa using hx) (by simpa using hy)]
  ring

theorem aux_lem_27474 (x : ℝ≥0) (n : ℕ) : aux_sym_6360 (x ^ n) = n * aux_sym_6360 x := by
  unfold aux_sym_6360
  rw [NNReal.coe_pow, Real.log_pow]
  ring

theorem le_of_nnreal_lem_177 {x y : ℝ≥0} (hx : x ≠ 0) (h : x ≤ y) : aux_sym_6360 y ≤ aux_sym_6360 x :=
  neg_le_neg (Real.log_le_log (by simpa using pos_iff_ne_zero.2 hx) (by exact_mod_cast h))

theorem aux_sym_1385 : aux_sym_6360 1 = 0 := by simp [aux_sym_6360]

theorem aux_le_lem_9167 {x : ℝ≥0} (h : x ≤ 1) : 0 ≤ aux_sym_6360 x :=
  neg_nonneg.2 (Real.log_nonpos x.2 (by exact_mod_cast h))

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem eq_of_derivation_lem_311 (D : Derivation k F F) (i : ℕ) (u q : F) : aux_sym_7426 D i (u ⊗ₜ[k] q) = u * D^[i] q := by
  simp [aux_sym_7426, Module.End.pow_apply]

theorem eq_of_derivation_lem_82 (D : Derivation k F F) (i : ℕ) (f : F) (s : F ⊗[k] F) : aux_sym_7426 D i (f • s) = f * aux_sym_7426 D i s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul u q => rw [smul_tmul', eq_of_derivation_lem_311, eq_of_derivation_lem_311, smul_eq_mul, mul_assoc]
  | add s t hs ht => rw [smul_add, map_add, map_add, hs, ht, mul_add]

theorem aux_iff_lem_205 {D : Derivation k F F} {i : ℕ} {s : F ⊗[k] F} : s ∈ aux_sym_7754 D i ↔ ∀ j < i, aux_sym_7426 D j s = 0 := by
  simp [aux_sym_7754, Submodule.mem_iInf]

theorem aux_lem_30857 (D : Derivation k F F) : aux_sym_7754 D 0 = ⊤ := by
  ext s
  simp [aux_iff_lem_205]

theorem linear_map_eq_of_derivation_lem_2 (D : Derivation k F F) (i : ℕ) : aux_sym_7754 D (i + 1) = aux_sym_7754 D i ⊓ LinearMap.ker (aux_sym_7426 D i) := by
  ext s
  simp only [aux_iff_lem_205, Submodule.mem_inf, LinearMap.mem_ker, Nat.lt_succ_iff_lt_or_eq]
  exact ⟨fun h => ⟨fun j hj => h j (Or.inl hj), h i (Or.inr rfl)⟩,
    fun h j hj => hj.elim (h.1 j) fun e => e ▸ h.2⟩

theorem aux_le_lem_4962 (D : Derivation k F F) {i j : ℕ} (h : i ≤ j) : aux_sym_7754 D j ≤ aux_sym_7754 D i :=
  fun _ hs => aux_iff_lem_205.2 fun m hm => aux_iff_lem_205.1 hs m (hm.trans_le h)

theorem mem_of_derivation_lem_10 {D : Derivation k F F} {i : ℕ} (f : F) {s : F ⊗[k] F} (hs : s ∈ aux_sym_7754 D i) : f • s ∈ aux_sym_7754 D i :=
  aux_iff_lem_205.2 fun j hj => by rw [eq_of_derivation_lem_82, aux_iff_lem_205.1 hs j hj, mul_zero]

theorem aux_eq_lem_10874 (f : F) (s : F ⊗[k] F) : f • s = f ⊗ₜ[k] (1 : F) * s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul u q => simp [smul_tmul']
  | add s t hs ht => rw [smul_add, mul_add, hs, ht]

theorem aux_mem_lem_1640 {U U' W W' : Submodule k F} {u u' : F} (h : ∀ f ∈ U, u * f ∈ W) (h' : ∀ f ∈ U', u' * f ∈ W')
    {s : F ⊗[k] F} (hs : s ∈ box U U') : u ⊗ₜ[k] u' * s ∈ box W W' := by
  refine of_submodule_lem_39 (p := fun s => u ⊗ₜ[k] u' * s ∈ box W W') (fun f hf q hq => ?_) (fun s t hs ht => ?_) hs
  · rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact mem_of_submodule_lem_48 (h f hf) (h' q hq)
  · rw [mul_add]
    exact Submodule.add_mem _ hs ht

theorem mem_of_submodule_lem_49 {U U' W : Submodule k F} {u : F} (h : ∀ f ∈ U, u * f ∈ W) {s : F ⊗[k] F} (hs : s ∈ box U U') :
    u • s ∈ box W U' := by
  rw [aux_eq_lem_10874]
  exact aux_mem_lem_1640 h (fun f hf => by simpa using hf) hs

theorem aux_mem_lem_128 {A A' B B' : Set F} {u u' : F} (h : ∀ f ∈ A, u * f ∈ B) (h' : ∀ f ∈ A', u' * f ∈ B')
    {s : F ⊗[k] F} (hs : s ∈ aux_sym_10018 k A A') : u ⊗ₜ[k] u' * s ∈ aux_sym_10018 k B B' := by
  refine aux_lem_19310 (p := fun s => u ⊗ₜ[k] u' * s ∈ aux_sym_10018 k B B') (fun f hf q hq => ?_) ?_ (fun s t hs ht => ?_)
    (fun s hs => ?_) hs
  · rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact aux_mem_lem_279 (h f hf) (h' q hq)
  · simp
  · rw [mul_add]
    exact AddSubgroup.add_mem _ hs ht
  · rw [mul_neg]
    exact AddSubgroup.neg_mem _ hs

theorem aux_lem_25787 (E E' : AuxNs84 k F) : (E + E').aux_sym_377 = E.aux_sym_377 + E'.aux_sym_377 :=
  Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl

theorem finsupp_eq_lem_38 (P : aux_sym_9762 k F) (n : ℤ) : AuxNs84.aux_sym_377 (Finsupp.single P n) = n := Finsupp.sum_single_index rfl

noncomputable def auxDef_6724 : AuxNs84 k F →+ ℤ := AddMonoidHom.mk' AuxNs84.aux_sym_377 aux_lem_25787

theorem aux_lem_3835 : AuxNs84.aux_sym_377 (0 : AuxNs84 k F) = 0 := map_zero (auxDef_6724 (k := k) (F := F))

theorem aux_eq_lem_6122 (E : AuxNs84 k F) : (-E).aux_sym_377 = -E.aux_sym_377 := map_neg auxDef_6724 E

theorem aux_lem_22815 (E E' : AuxNs84 k F) : (E - E').aux_sym_377 = E.aux_sym_377 - E'.aux_sym_377 := map_sub auxDef_6724 E E'

theorem aux_eq_lem_11932 (n : ℤ) (E : AuxNs84 k F) : (n • E).aux_sym_377 = n * E.aux_sym_377 := map_zsmul auxDef_6724 n E

theorem aux_eq_lem_1796 {P P' : aux_sym_9762 k F} (h : P.R = P'.R) : P = P' := by
  cases P
  cases P'
  congr

theorem derivation_lem_2 (D : Derivation k F F) : AuxNs1031 (0 : Derivation ℤ k k) (D.restrictScalars ℤ) := fun c => by
  simp

namespace AuxNs161
variable {X : Frame k F} (Q : AuxNs161 X)

theorem alg_hom_eq_lem_187 (u q : F) : Q.ι (u ⊗ₜ[k] q) = algebraMap Q.Φ Q.G (Q.i u) * Q.j q := rfl

theorem aux_eq_lem_205 (f : F) (s : F ⊗[k] F) : Q.ι (f • s) = Q.i f • Q.ι s := by
  rw [aux_eq_lem_10874, map_mul, alg_hom_eq_lem_187, map_one, mul_one, Algebra.smul_def]

end AuxNs161

end aux_sym_5167.AuxNs6291.AuxNs417
