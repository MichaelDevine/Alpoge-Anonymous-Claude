import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix55

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_604
open aux_sym_9078 Matrix MvPolynomial AuxNs893
open aux_sym_3620 (aux_sym_6058 E AuxNs6792 AuxNs781 Le aux_sym_302 aux_sym_10407 aux_le_lem_6896 aux_le_lem_9176 aux_eq_lem_9873)
open aux_sym_9078.aux_sym_3096 (aux_sym_4958)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

variable {A κ : Type} [Fintype κ] {Y : Set A} {θ : A → κ → ℂ}
theorem aux_decl_33 (G : AuxStruct184) {𝒯} (aux_sym_1403 : F.AuxNs400 Y θ 𝒯) {V : Set A} (hV : F.auxDef_14139 Y (F.aux_sym_4243 θ) V) {e : ℕ}
    (hd : AuxNs6861 θ (F.dim Y (F.aux_sym_4243 θ) V) e V) : F.dim Y (F.aux_sym_4243 θ) V ≤ Fintype.card κ ∧
    ∃ (c₀ : κ) (I : Fin (F.dim Y (F.aux_sym_4243 θ) V) → κ), (∀ D f, AuxNs217 D f → (∃ y, f y ≠ 0) →
      ∃ T ∈ V, θ T c₀ ≠ 0 ∧ f (fun i => F.aux_sym_138 θ c₀ T (I i)) ≠ 0) ∧ ∀ c, ∃ f, AuxNs217 e f ∧ (∃ y, f y ≠ 0) ∧
      ∀ T ∈ V, θ T c₀ ≠ 0 → f (fun o : Option _ => o.elim (F.aux_sym_138 θ c₀ T c) fun i => F.aux_sym_138 θ c₀ T (I i)) = 0 := by
  obtain ⟨T₀, h₀⟩ := hV.2.1
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (aux_sym_1403.ne T₀ (aux_sym_2832.aux_sym_220.aux_sym_840 hV.1 h₀))
  have aux_sym_2926 : ∀ n ∈ {n | ∃ j : Fin n → κ, F.AuxNs5689 (F.aux_sym_3151 θ c₀ V) j}, n ≤ Fintype.card κ := fun n ⟨j, hj⟩ => by
    simpa using Fintype.card_le_of_injective j fun a b e => X_injective (R := ℂ) (sub_eq_zero.1 (hj _ (by simp [e])))
  have m := Nat.sSup_mem (s := {n | ∃ j : Fin n → κ, F.AuxNs5689 (F.aux_sym_3151 θ c₀ V) j}) ⟨0, Fin.elim0, fun P h => MvPolynomial.funext fun y => by
    have : eval _ (rename Fin.elim0 P) = 0 := h _ ⟨T₀, ⟨h₀, hc⟩, rfl⟩
    rw [eval_rename] at this
    rw [map_zero, ← this, Subsingleton.elim y]⟩ ⟨_, aux_sym_2926⟩
  rw [show sSup {n | ∃ j : Fin n → κ, F.AuxNs5689 (F.aux_sym_3151 θ c₀ V) j} = F.dim Y (F.aux_sym_4243 θ) V from
    ((G.f.fld_1818 _ _ _ _ _ aux_sym_1403).2 V c₀ hV ⟨T₀, h₀, hc⟩).symm] at m
  refine ⟨aux_sym_2926 _ m, ?_⟩
  obtain ⟨I, hI⟩ := m
  refine ⟨c₀, I, fun D f ⟨P, _, p⟩ ⟨y, hy⟩ => by_contra fun hn => hy ?_, fun c => ?_⟩
  · rw [p, hI P ?_, map_zero]
    rintro _ ⟨T, t, rfl⟩
    exact (eval_rename I _ P).trans ((p _).symm.trans (by_contra fun z => hn ⟨T, t.1, t.2, z⟩))
  obtain ⟨P, p0, ⟨⟨k, aux_sym_5336, aux_sym_5555⟩, -⟩, p1⟩ := hd (Fin.cons c₀ (Fin.cons c I))
  have sc : ∀ x : Fin _ → ℂ, x 0 ≠ 0 → ∀ y : Option _ → ℂ, y none = x 1 / x 0 → (∀ i, y (some i) = x i.succ.succ / x 0) →
      aeval (fun k => Sum.elim id y (Fin.cons (α := fun _ => ℂ ⊕ Option _) (.inl 1)
        (Fin.cons (α := fun _ => ℂ ⊕ Option _) (.inr none) fun i => .inr (some i)) k)) P = (x 0)⁻¹ ^ k * eval x P :=
    fun x z y aux_sym_2778 y2 => by
      rw [← aux_lem_5346 aux_sym_5555]
      refine congrArg (eval · P) (funext fun i => ?_)
      refine Fin.cases (by simp [z]) (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · simp [aux_sym_2778, div_eq_inv_mul]
      · simp [y2, div_eq_inv_mul]
  refine ⟨_, aeval_of_mvpoly_complex_lem_10 (aux_sym_5555.totalDegree_le.trans aux_sym_5336) _, ?_, fun T t z =>
    (sc (θ T ∘ Fin.cons c₀ (Fin.cons c I)) z _ rfl fun _ => rfl).trans (by rw [p1 T t, mul_zero])⟩
  obtain ⟨x, hx⟩ : ∃ x, eval x (X 0 * P) ≠ 0 := by_contra fun hn => mul_ne_zero (X_ne_zero 0) p0
    (MvPolynomial.funext fun x => not_not.1 fun z => hn ⟨x, z⟩)
  rw [map_mul, eval_X, mul_ne_zero_iff] at hx
  exact ⟨fun o => o.elim (x 1 / x 0) fun i => x i.succ.succ / x 0,
    (sc x hx.1 _ rfl fun _ => rfl).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hx.1)) hx.2)⟩
end aux_sym_2832.aux_sym_604
