import Proofs.Finset.FinsetSumEq6

namespace aux_sym_5167.AuxNs6291.AuxNs253

open Module
open scoped Classical

theorem SubmoduleLinearMapNs2.finset_sum_eq_lem_8 {k : Type} [Field k] (N : ℕ) (φ : ℤ → k) (M : ℕ) :
    ∑ l ∈ Finset.Ico (-(M : ℤ)) N, φ l = ∑ i ∈ Finset.range M, φ (aux_sym_6568 i) + ∑ l ∈ Finset.range N, φ l := by
  rw [← Finset.Ico_union_Ico_eq_Ico (b := 0) (by omega) (by omega), Finset.sum_union
    (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
  congr 1
  · refine (Finset.sum_nbij aux_sym_6568 (fun i => by simp [aux_sym_6568]; omega) (fun i _ j _ => by simp [aux_sym_6568])
      (fun l hl => ⟨(-l - 1).toNat, ?_, ?_⟩) fun _ _ => rfl).symm <;> simp [aux_sym_6568] at hl ⊢ <;> omega
  · refine (Finset.sum_nbij Nat.cast (fun i => by simp) (fun i _ j _ => by simp)
      (fun l hl => ⟨l.toNat, ?_, ?_⟩) fun _ _ => rfl).symm <;> simp at hl ⊢ <;> omega

theorem aux_lem_32341 : auxDef_9663 := by
  intro fl aux_sym_638 aux_sym_3452 k A B _ _ _ Y s T T' D N hs hT hT'
  obtain ⟨low, add, aux_sym_2265⟩ := aux_sym_3452 k A B Y
  have out : ∀ {U}, Y.AuxNs3906 U D N → ∀ y ∉ D ×ˢ Finset.range N, ∀ f, Y.G y.1 0 f → Y.c y.1 (aux_sym_6568 y.2) (U f) = 0 :=
    fun hU y hy f hf => by
      by_cases c : y.1 ∈ D
      · exact hU.1 _ _ _ hf _ (by simp [c] at hy; rw [aux_sym_6568]; omega)
      · exact hU.2 _ c _ hf _ (by rw [aux_sym_6568]; omega)
  have fin : ∀ {U}, Y.AuxNs3906 U D N → linearMapDef_128 (Y.aux_sym_5331 ∘ₗ U - Y.aux_sym_7739 U ∘ₗ Y.aux_sym_5331) := fun {U} hU =>
    have : Module.Finite k (Finsupp.supported k k (↑(D ×ˢ Finset.range N) : Set (B × ℕ))) :=
      .equiv (Finsupp.supportedEquivFinsupp _).symm
    Submodule.finiteDimensional_of_le (S₂ := Finsupp.supported k k ↑(D ×ˢ Finset.range N)) (by
      rintro _ ⟨f, rfl⟩
      exact (Finsupp.mem_supported' _ _).2 fun y hy => sub_eq_zero.2 ((aux_sym_2265 U D N hU).2.2.2 f _ _ (out hU y hy)))
  obtain ⟨r1, r2, aux_sym_1252, -⟩ := aux_sym_638 k A _ Y.aux_sym_5331 s T T' _ _ hs (fin hT) (fin hT')
  refine ⟨by rw [aux_sym_10109.aux_sym_358, add, aux_sym_1252]; rfl, ?_⟩
  have one : ∀ (U : End k A) x y,
      Y.aux_sym_7739 U (.single x 1) y = if y.1 = x.1 then Y.m U x.1 (aux_sym_6568 y.2) (aux_sym_6568 x.2) else 0 := fun U x y => by
    rw [aux_sym_10109.aux_sym_7739, Finsupp.linearCombination_single, one_smul, Finsupp.filter_apply]
    split_ifs with h
    exacts [by rw [aux_sym_10109.aux_eq_lem_10422, h, aux_sym_10109.m], rfl]
  have two : ∀ {U U'}, Y.AuxNs3906 U D N → ∀ x y, Y.aux_sym_7739 U (Y.aux_sym_7739 U' (.single x 1)) y = Y.aux_sym_7739 (U * U') (.single x 1) y -
      if y.1 = x.1 then ∑ l ∈ Finset.range N, Y.m U x.1 (aux_sym_6568 y.2) l * Y.m U' x.1 l (aux_sym_6568 x.2) else 0 := by
    intro U U' hU x y
    obtain ⟨i, hi⟩ := low x.1 (U' (Y.t x.1 (aux_sym_6568 x.2)))
    have e : Y.aux_sym_7739 U' (.single x 1) =
        ∑ l ∈ Finset.range i.natAbs, Y.m U' x.1 (aux_sym_6568 l) (aux_sym_6568 x.2) • Finsupp.single (x.1, l) 1 := by
      ext ⟨β, j⟩
      simp only [one, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, Prod.mk.injEq, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      by_cases c : β = x.1
      · simp only [c, true_and, Finset.sum_ite_eq', Finset.mem_range, if_true]
        split_ifs with h
        exacts [rfl, hi _ (by rw [aux_sym_6568]; omega)]
      · simp [c, Ne.symm c]
    rw [e, map_sum, Finsupp.finsetSum_apply, one]
    simp only [map_smul, Finsupp.smul_apply, one, smul_eq_mul]
    split_ifs with h
    · have := hU.aux_decl_412 (j := aux_sym_6568 y.2) (lo := -(i.natAbs : ℕ)) (hi := N) (fun l hl => hi l (by omega))
        (by rw [aux_sym_6568]; omega)
      rw [SubmoduleLinearMapNs2.finset_sum_eq_lem_8] at this
      exact eq_sub_of_add_eq ((congrArg (· + _) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)).trans this.symm)
    · simp
  have sub : Y.aux_sym_7739 (T * T' - T' * T) = Y.aux_sym_7739 (T * T') - Y.aux_sym_7739 (T' * T) := by
    rw [eq_sub_iff_add_eq, ← add, sub_add_cancel]
  have aux_sym_6188 : ∀ x y, (Y.aux_sym_7739 T * Y.aux_sym_7739 T' - Y.aux_sym_7739 T' * Y.aux_sym_7739 T - Y.aux_sym_7739 (T * T' - T' * T)) (.single x 1) y =
      if y.1 = x.1 then ∑ l ∈ Finset.range N, (Y.m T' x.1 (aux_sym_6568 y.2) l * Y.m T x.1 l (aux_sym_6568 x.2) -
        Y.m T x.1 (aux_sym_6568 y.2) l * Y.m T' x.1 l (aux_sym_6568 x.2)) else 0 := fun x y => by
    simp only [sub, LinearMap.sub_apply, End.mul_apply, Finsupp.sub_apply, two hT, two hT', Finset.sum_sub_distrib]
    split_ifs <;> ring
  obtain ⟨f1, f2⟩ := (fl k A A).2.2.2.2.2 _ (D ×ˢ Finset.range N)
    (Y.aux_sym_7739 T * Y.aux_sym_7739 T' - Y.aux_sym_7739 T' * Y.aux_sym_7739 T - Y.aux_sym_7739 (T * T' - T' * T)) fun v y hy => by
      by_contra c
      refine Finsupp.mem_support_iff.1 hy ?_
      clear hy
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v w h h' => rw [map_add, Finsupp.add_apply, h, h', add_zero]
      | single x a =>
        rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, aux_sym_6188]
        split_ifs with h
        · have g : ∀ l : ℕ, Y.G y.1 0 (Y.t y.1 l) := fun l j hj => by rw [Y.dual, if_neg (by omega)]
          simp [← h, aux_sym_10109.m, out hT y c _ (g _), out hT' y c _ (g _)]
        · simp
  rw [aux_sym_10109.aux_sym_358, (aux_sym_638 k A _ Y.aux_sym_5331 s _ _ _ _ hs r2 r2).2.2.2 _ f1, r1, zero_add, f2, Finset.sum_product]
  simp only [aux_sym_6188, if_true]

end aux_sym_5167.AuxNs6291.AuxNs253
