import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom25
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe25
import Proofs.MvPolynomial.MvpolyMatrixSubgroupMem5
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly19

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs6148.AuxNs674
open aux_sym_6671 aux_sym_6671.AuxStruct54 MvPolynomial aux_sym_4729.aux_sym_6412 AuxNs6332 AuxNs6332.IntermediateFieldMvpolyNs32
open aux_sym_9078 (aux_sym_5591)
open aux_sym_3620 (AuxNs6792 AuxNs781)
section
variable {B κ μ : Type} {X V : Set B} {θ : B → κ → ℂ}
theorem aux_sym_6495 [Fintype κ] (dq : aux_sym_9078.aux_sym_6091.aux_sym_8132) {K : Subfield ℂ} {δ : ℕ} (n : Countable K) (c : AuxNs6792 X θ Set.univ δ V)
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∀ y ∈ V, ∃ y' ∈ V, aux_sym_5591 (σ ∘ θ y) (θ y')) : AuxNs6792 X θ K δ V := by
  have d := dq B κ V θ K n fun σ s y m => (h σ s y m).imp fun _ u => ⟨m, u.1, u.2⟩
  obtain ⟨𝒢, g, e⟩ := c
  refine ⟨{Q | AuxNs781 K δ Q ∧ ∀ y ∈ V, eval (θ y) Q = 0}, fun _ q => q.1, Set.ext fun y =>
    ⟨fun m => ⟨(e.le m).1, fun Q q => q.2 y m⟩, fun m => e.ge ⟨m.1, fun P p => ?_⟩⟩⟩
  obtain ⟨⟨k, l, v⟩, -⟩ := g P p
  refine Submodule.span_induction (p := fun Q _ => eval (θ y) Q = 0) (fun Q q => m.2 Q ⟨⟨⟨k, l, q.1⟩, q.2.1⟩, q.2.2⟩) (map_zero _)
    (fun _ _ _ _ a b => ?_) (fun _ _ _ a => ?_) (d k P v fun x u => (e.le u).2 P p)
  · rw [map_add, a, b, add_zero]
  · rw [smul_eval, a, mul_zero]
theorem of_complex_lem_40 {p : B → μ → ℂ} (h : AuxNs262 X θ p) {x y : B} (u : x ∈ X) (v : y ∈ X) {τ : ℂ} (e : p x = τ • p y) : aux_sym_5591 (θ x) (θ y) := by
  obtain ⟨-, t, n, P, p1, p2, aux_sym_838⟩ := h x u
  have a := (aux_sym_838 x u).2 p2
  have b := (aux_sym_838 x u).1
  simp only [e, fun i => aux_sym_2832.aux_lem_5346 (p1 i) τ (p y)] at p2 b
  refine ⟨θ y t / θ x t, div_ne_zero ((aux_sym_838 y v).2 (right_ne_zero_of_mul p2)) a, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff a]
  exact mul_right_cancel₀ p2 (by linear_combination τ ^ n * θ x t * (aux_sym_838 y v).1 i - θ y t * b i)
theorem aux_lem_2589 (σ : ℂ ≃+* ℂ) {P : MvPolynomial κ ℂ} (h : ∀ m, σ (P.coeff m) = P.coeff m) (x : κ → ℂ) : eval (σ ∘ x) P = σ (eval x P) := by
  have := map_eval σ.toRingHom x P
  rw [show map σ.toRingHom P = P from MvPolynomial.ext _ _ fun n => (coeff_map _ _ _).trans (h n)] at this
  exact this.symm
end
theorem aux_lem_4984 {d : ℕ} {K : IntermediateField ℚ ℂ} (h : AuxNs317 d K) : Countable K.toSubfield := by
  obtain ⟨m, t, L, -, h1, -, rfl⟩ := h
  have : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max
    (IntermediateField.adjoin ℚ (Set.range t)) L).trans (max_le ((IntermediateField.cardinalMk_adjoin_le _ _).trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)) le_rfl))
  exact this
theorem aux_sym_4255 {D : AuxStruct54} {κ : Type} {r k l : ℕ} {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {θ' : Fin r → aux_sym_2504 D.L D.y₀ → ℂ} {Θ a} (ch : AuxStruct68 D θ θ' Θ k l a)
    {σ : ℂ ≃+* ℂ} (s : ∀ m i, σ ((a m).coeff i) = (a m).coeff i) {x y y'} (u : x ∈ D.X) (v : y ∈ D.X) (v' : y' ∈ D.X)
    (p : aux_sym_5591 (σ ∘ θ y) (θ x)) (e : (σ ∘ ·) '' aux_decl_194 D.L D.y₀ θ' {y} = aux_decl_194 D.L D.y₀ θ' {y'}) : aux_sym_5591 (σ ∘ θ y) (θ y') := by
  rw [ch.cone y v, ch.cone y' v'] at e
  obtain ⟨_, rfl, t, -, e : σ ∘ Θ y = _⟩ := e.le ⟨Θ y, ⟨y, rfl, 1, one_ne_zero, (one_smul _ _).symm⟩, rfl⟩
  obtain ⟨⟨c, c0, p⟩, ⟨s₁, -, e₁⟩, s₂, s0, e₂⟩ := And.intro p (And.intro (ch.par y v) (ch.par x u))
  obtain ⟨j, z : Θ x j ≠ 0⟩ := Function.ne_iff.1 (ch.inv x u).1
  obtain ⟨c', c1, p'⟩ := of_complex_lem_40 ch.inv u v' (τ := c ^ k * (σ s₁ * σ (Θ y j) ^ l) / (s₂ * Θ x j ^ l) * t) (by
    rw [mul_smul, ← e]
    refine funext fun i => ?_
    have a1 : eval (θ y) (a (i, j)) = s₁ * (Θ y i * Θ y j ^ l) := congrFun e₁ (i, j)
    have a2 : eval (θ x) (a (i, j)) = s₂ * (Θ x i * Θ x j ^ l) := congrFun e₂ (i, j)
    rw [p, aux_sym_2832.aux_lem_5346 (ch.hom.2 _), aux_lem_2589 σ (s _), a1, map_mul, map_mul, map_pow] at a2
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero s0 (pow_ne_zero l z)), Function.comp_apply]
    linear_combination -a2)
  exact ⟨c' * c, mul_ne_zero c1 c0, by rw [p', p, smul_smul]⟩

theorem aux_sym_1110 (dq : aux_sym_9078.aux_sym_6091.aux_sym_8132) (lv : aux_sym_6671.F.aux_sym_3085) (fr : AuxStruct23.auxDef_9268) (ho : AuxStruct23.complexContinuousNormDef_2) (aux_sym_6886 : AuxStruct23.auxDef_11677) (aux_sym_5033 : mvpolyComplexEvalDef_25) (dim : auxDef_10271) : auxDef_768 :=
    fun D M κ _ θ 𝒯 _ _ B r θ' Θ k l a ζ b C aux_sym_6518 ch aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_9087 al co aux_sym_4629 h Λ u g V δ d e K e0 f ⟨T, t1, t2⟩ st => by
  obtain ⟨-, h⟩ := h Λ u g V ⟨T, fun f m => (t1 f m).imp fun _ => And.right, t2⟩
  have aux_sym_10462 : V ⊆ D.X := fun y m => (t2.le m).1
  obtain ⟨d0, K', f', z', aux_sym_2730, rk⟩ := le_of_intermediate_field_complex_lem_9 f al
  have aux_sym_7136 : ∀ m i, (a m).coeff i ∈ K' := fun m i => IntermediateField.adjoin_simple_le_iff.2 z' (co m i)
  have aux_sym_3389 : 0 < b := by omega
  obtain ⟨aux_sym_4494, ω, o, n, h⟩ := h δ _ (b * e) K' (Nat.mul_pos aux_sym_3389 e0) f' z' (aux_sym_6495 dq (K := K'.toSubfield) (aux_lem_4984 f') (F.aux_sym_10442 lv fr ho aux_sym_6886 B
    ⟨T, fun f m => (t1 f m).imp fun _ z => ⟨z.1, z.2.1, z.2.2, fun γ i => z.2.3 γ (u i), z.2.4⟩, t2⟩) fun σ s y m =>
      let ⟨y', m', q⟩ := st σ (fun z i => s z (aux_sym_2730 i)) y m
      let ⟨_, aux_sym_4537, p⟩ := aux_sym_4629 σ (s ζ z') y (aux_sym_10462 m)
      ⟨y', m', aux_sym_4255 ch (fun j i => s _ (aux_sym_7136 j i)) aux_sym_4537 (aux_sym_10462 m) (aux_sym_10462 m') p q⟩)
  have o' := aux_sym_373 (c' := aux_sym_8248 3 b * (C δ (b * e) + C δ 1 + 1) ^ b) d0 aux_sym_3389 e0 o (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) b))
  refine ⟨aux_sym_4494, (Nat.cast_le.2 (n.trans ((ω.le_succ.trans (Nat.le_self_pow aux_sym_3389.ne' _)).trans
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))))).trans o', fun W m => ?_⟩
  obtain ⟨⟨w, aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648⟩, S, s, A, s1, s2⟩ := h W m
  choose P p0 p1 p2 using fun c : Fin (w + 2) → Fin r => aux_sym_5033 _ κ (Fin r) θ K K' w ω k b W (fun j i => a (c i, j)) aux_sym_2730 rk aux_sym_6691
    ((Fintype.card_fin r).trans_le aux_sym_5404) (aux_sym_3055.trans aux_sym_6691) aux_sym_9087 aux_sym_8407 aux_sym_9490 fun j i => ⟨ch.hom.2 _, aux_sym_7136 _⟩
  refine ⟨⟨_, aux_lem_15603 ch ⟨Set.range fun c => rename c (P c), Set.forall_mem_range.2 fun c => F.of_mvpoly_subfield_lem_6 (K := K.toSubfield) (p1 c) c, rfl⟩ o',
    aux_sym_4648 _ (fun y m => ⟨aux_sym_2416 m, Set.forall_mem_range.2 fun c => (eval_rename _ _ _).trans
      ((p1 c).1.elim fun n v => (aux_sym_10146 ch (aux_sym_2416 m) c v.2).1 (p2 c y m))⟩) fun Y aux_sym_2778 y2 => dim D κ r θ θ' Θ k l a ch Y w _ y2 fun c =>
        ⟨P c, p0 c, ⟨(p1 c).1, fun _ => trivial⟩, fun y m => (eval_rename _ _ _).symm.trans ((aux_sym_2778 m).2 _ ⟨c, rfl⟩)⟩⟩,
    S, s, A, fun x m i => (s1 x m i).trans ?_, s2⟩
  have : C δ 1 * (d * b) ≤ aux_sym_8248 3 b * (C δ (b * 1) + C δ 1 + 1) ^ b * d := by
    rw [mul_comm d, ← mul_assoc, mul_comm _ b]
    exact Nat.mul_le_mul_right d (Nat.mul_le_mul ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (aux_decl_934 b))
      (le_trans (by omega) (Nat.le_self_pow aux_sym_3389.ne' _)))
  exact_mod_cast Nat.pow_le_pow_left this aux_sym_6518

end aux_sym_4729.AuxNs6148.AuxNs674
