import Proofs.General.AuxDefs10
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly76

set_option autoImplicit false
open MvPolynomial aux_sym_7646.D.aux_sym_2948

namespace aux_sym_7646.D

theorem aux_lem_30793 : AuxStruct216 → mvpolyAevalDef_11 := by
  classical
  intro _ μ ι K _ _ _ s a ψ Γ T ⟨⟨e, he⟩, d, aux_sym_1573⟩ fg E _ _ p x τ top aux_sym_4565
  have aux_sym_6025 : ∀ (L : Type) [Field L] [CharZero L] (y : ι → L) γ P, eval γ (G a y P) = aeval (aux_sym_8472 a γ y) P := fun L _ _ => ev a
  obtain ⟨q, u, w, u0, aux_sym_3055, aux_sym_2416, aux_sym_4494⟩ := aux_sym_4565 K (insert 2⁻¹ T) fg
  by_cases st : ∀ P, aeval x P = 0 → G a x P = 0
  swap
  · obtain ⟨P, p0, n⟩ := not_forall₂.1 st
    obtain ⟨β, n⟩ := ne_zero_iff.1 n
    refine ⟨(aux_sym_5889 a P).coeff β, u, fun i => w (.inl i), by rw [map_mul, ← co]; exact mul_ne_zero n u0, aux_sym_3055,
      Set.finite_empty.subset fun v ⟨S, o, sl, y, m, h, _⟩ => h ?_⟩
    rw [map_mul, ← co, aux_lem_168 d (R := G a y P) fun γ k => (aux_sym_6025 K y _ P).trans (sl _ ((o.1 y m).1 γ k) P p0)]
    exact zero_mul _
  refine ⟨1, u, fun i => w (.inl i), by rwa [one_mul], aux_sym_3055, (aux_sym_4494.image (· ∘ Sum.inl)).subset fun v ⟨S, o, sl, y, m, h, aux_sym_6589⟩ =>
    ⟨fun i => aeval y (w i) / aeval y u, fun O t => ?_, (funext aux_sym_6589).symm⟩⟩
  rw [one_mul] at h
  obtain ⟨y', m', g'⟩ := o.2 O fun c k => t c (Finset.mem_insert_of_mem k)
  obtain ⟨l, hl⟩ := g'.2
  have aux_sym_7933 : aeval x (ψ l) ≠ 0 := fun z => by
    rw [sl y' m' _ z, map_zero] at hl
    exact zero_ne_one hl
  obtain ⟨q', u', w', a0, a1, -, a2⟩ := aux_sym_4565 E (insert 2⁻¹ ({aeval x (ψ l), (aeval x (ψ l))⁻¹} ∪ Finset.univ.image x))
    ⟨Finset.univ.image x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, top]⟩
  have aux_sym_1850 := fun i => low he top st (Set.forall_mem_range.2 fun b => ⟨w' (.inl b), u', a0, a1 b, fin he d a0 (a2.image (· (.inl b))) fun γ k n =>
    ⟨fun i => eval (Rat.cast ∘ γ) (G a x (w' i)) / eval (Rat.cast ∘ γ) (G a x u'), fun O t => by
      have aux_sym_3591 : ∀ i, x i ∈ O := fun i => t _ (by simp)
      simp only [aux_sym_6025] at n ⊢
      refine ⟨_, fun P z => (aux_sym_6025 E x _ P).symm.trans ((congrArg _ (st P z)).trans (map_zero _)), n, aux_sym_1573 E O x (t _ (Finset.mem_insert_self _ _)) ⟨aux_sym_3591, l, ?_⟩ γ k,
        fun i => (mul_div_cancel₀ _ n).symm⟩
      have aux_sym_8407 := (O.valuation_le_one_iff _).2 (t (aeval x (ψ l))⁻¹ (by simp))
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 aux_sym_7933))] at aux_sym_8407
      exact ((O.valuation_le_one_iff _).2 (t _ (by simp))).antisymm aux_sym_8407, rfl⟩⟩) u0 (aux_sym_2416 i)
  obtain ⟨γ₀, e₀⟩ := (o.1 y' m').2 y m
  obtain ⟨γ, k, n⟩ := not_forall₂.1 (mt (aux_lem_168 d (R := G a y' u)) fun z => h (by rw [e₀, ← aux_sym_6025, z, map_zero]))
  rw [aux_sym_6025] at n
  have m₂ := (o.1 y' m').1 γ k
  refine ⟨_, sl _ m₂, n, aux_sym_1573 K O y' (t _ (Finset.mem_insert_self _ _)) g' γ k, fun i => ?_⟩
  obtain ⟨γ₁, e₁⟩ := (o.1 y m).2 _ m₂
  have := congrArg (eval γ₁) ((aux_sym_1850 i).aux_sym_251 a (sl y m))
  rw [map_mul, map_mul, eval_C, eval_C, aux_sym_6025, aux_sym_6025, ← e₁] at this
  beta_reduce
  rw [← mul_div_assoc, eq_div_iff h, mul_comm, this, mul_comm]

end aux_sym_7646.D
