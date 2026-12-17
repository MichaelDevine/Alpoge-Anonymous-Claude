import Proofs.IntermediateField.IntermediateFieldValuationDerivationMem2
set_option autoImplicit false

namespace AuxNs2186.AuxNs2093.C
open aux_sym_9017 aux_sym_9017.AuxNs3097 IntermediateField Set AuxNs5267.aux_sym_2504.J aux_sym_10583 Submodule Filter aux_sym_9017.AuxNs572.AuxNs57
open AuxNs5267.aux_sym_9203 (aux_sym_7723 aux_sym_7879 aux_sym_22)
open AuxNs5946 (aux_sym_7787)
theorem le_of_derivation_mvpoly_lem_3 (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_9394 : aux_sym_9017.cardDef_144) (lim : aux_sym_9017.AuxNs5132) (hres : aux_sym_9017.AuxNs3175) {L S σ σ' : Type} [Field L] [Field S] [Algebra aux_sym_7787 L]
    [Algebra aux_sym_7787 S] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {O : ValuationSubring L} {φ : O →+* S} {i : σ}
    (ε : {j // j ≠ i} ≃ σ') {u : σ → L} {E : σ → Derivation aux_sym_7787 L L} {w : σ' → S} {Δ : σ' → Derivation aux_sym_7787 S S} (aux_sym_6786 : Function.Surjective φ)
    (lo : IsLocalHom φ) (cs : ∀ c : aux_sym_7787, aux_sym_6687 φ (algebraMap aux_sym_7787 L c) (algebraMap aux_sym_7787 S c)) (f : AuxStruct153 u E) (aux_sym_3308 : aux_sym_2744 aux_sym_7787 O u i) (un : AuxNs2909 O (u i))
    (hw : ∀ j, aux_sym_6687 φ (u j.1) (w (ε j))) (f' : AuxStruct153 w Δ) {v : σ' → S} {P : MvPolynomial σ' aux_sym_7787} {A : S} {n r : ℕ} {g η : L} (z : aux_sym_7980 Δ v ≠ 0)
    (n0 : 0 < n) (aux_sym_1009 : r % n = 1 % n) {γ : σ' →₀ ℕ} (hγ : γ ∈ P.support) (hg : aux_sym_6687 φ g ((A * ∏ i, v i) ^ n))
    (hη : aux_sym_6687 φ (u i * η) ((A * ∏ i, v i) ^ r * MvPolynomial.aeval v P / (∏ i, v i ^ (γ i + 1)) * aux_sym_7980 Δ v)) :
    ∃ m, aux_sym_6687 φ (u i * m) (A * aux_sym_7980 Δ v) ∧ ∀ U, aux_sym_10287 aux_sym_7787 U → ∀ β ≠ (0 : L), U.valuation g < U.valuation β ^ n ∨
      U.valuation g ≤ U.valuation β ^ n ∧ aux_sym_6738 E U 1 η (U.valuation β ^ r) → aux_sym_6738 E U 1 m (U.valuation β) := by
  obtain ⟨W, red⟩ := AuxNs5267.aux_sym_9203.aux_lem_87 (k := aux_sym_7787)
  have := aux_sym_5923 f.fg
  have := aux_sym_5923 f'.fg
  obtain ⟨M, aux_sym_6060, aux_sym_1573, -, l⟩ := lim W red L σ u n r _ _ n0 (fg_span_singleton g) (fg_span_singleton η) E f
  obtain ⟨d, aux_sym_8300, -⟩ := aux_sym_1466 aux_sym_7787 L f.fg σ O u i aux_sym_3308
  have aux_sym_2887 : ∀ a b, a * b ∈ O → ∀ b' ∈ span aux_sym_7787 {b}, a * b' ∈ O := fun a b m b' q => by
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 q
    rw [mul_smul_comm, Algebra.smul_def]
    exact mul_mem (d.2 c) m
  have h_step_53953 : ∀ m ∈ M, u i * m ∈ O := fun m q => aux_sym_308 aux_sym_9394 f d aux_sym_3308 un (l O d 0 _ (inv_ne_zero un.1) (.inl ⟨1, by
    rw [map_inv₀]
    exact one_lt_pow₀ ((one_lt_inv₀ ((Valuation.pos_iff _).2 un.1)).2 un.2.1) n0.ne', aux_sym_4680 ⟨u, aux_sym_8300, ((O.valuation_le_one_iff g).2 hg.1).trans_eq
      (by rw [mul_zero, pow_zero, one_mul])⟩ d.2⟩) m q)
  obtain ⟨N, fN, hN⟩ := aux_sym_4418 cs aux_sym_6060 h_step_53953
  have aux_sym_8178 := hres W red L σ u n r _ _ n0 (fg_span_singleton g) (fg_span_singleton η) S O i φ (w ∘ ε) M aux_sym_3308 un aux_sym_6786 lo cs hw aux_sym_6060
      (fun b q => one_mul b ▸ aux_sym_2887 1 g (mul_mem (one_mem O) hg.1) b q) (fun b q => by
        obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 q
        rw [mul_add]
        exact add_mem (aux_sym_2887 _ _ hη.1 a p) (h_step_53953 a' p')) aux_sym_1573
  obtain ⟨m, q, e⟩ := (hN _).1 (mem_of_derivation_mvpoly_lem (A := A) (h := v) (U := aux_decl_375 φ ((u i * ·) '' M)) (G := span aux_sym_7787 (aux_decl_375 φ (span aux_sym_7787 {g} : Submodule aux_sym_7787 L)))
    (H := span aux_sym_7787 (aux_decl_375 φ ((u i * ·) '' (span aux_sym_7787 {η} : Submodule aux_sym_7787 L)))) red f' fN
    (fun b ⟨a, ⟨m, q, e⟩, e'⟩ => (hN b).2 ⟨m, q, h_step_53953 m q, (congrArg φ (Subtype.ext e)).trans e'⟩)
    (of_submodule_finset_lem_3 ε aux_sym_8178) z n0 aux_sym_1009 hγ (subset_span ⟨⟨g, hg.1⟩, mem_span_singleton_self g, hg.2⟩)
    (subset_span ⟨⟨_, hη.1⟩, ⟨η, mem_span_singleton_self η, rfl⟩, hη.2⟩))
  have z0 : ∀ (U : ValuationSubring L) (γ : U.ValueGroup), U.valuation g ≤ γ → aux_sym_6738 E U (n * 0) g γ := fun U γ x =>
    ⟨0, fun _ => zero_mem U, by rwa [mul_zero, pow_zero, mul_one]⟩
  exact ⟨m, e, fun U aux_sym_1596 β h_step_31829 x => l U aux_sym_1596 0 β h_step_31829 (x.imp (fun x => ⟨_, x, aux_sym_4680 (z0 U _ le_rfl) aux_sym_1596.2⟩)
    fun x => ⟨aux_sym_4680 (z0 U _ x.1) aux_sym_1596.2, aux_sym_4680 x.2 aux_sym_1596.2⟩) m q⟩

end AuxNs2186.AuxNs2093.C
