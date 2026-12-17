import Proofs.Convex.ConvexIntermediateFieldMvpoly
import Proofs.Matrix.MatrixDetLinearMapLe6

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs6211.AuxNs4028
open aux_sym_6671
open AuxStruct23 (aux_sym_4778)
open aux_sym_10665 (aux_sym_364 aux_sym_120 auxDef_10560 subalgebraComplexDef_3)
open aux_sym_10665.P (aux_sym_9938 aux_sym_10662 aux_sym_1428 aux_sym_8275 aux_sym_4150)

section
variable {D : AuxStruct54} {w : ℕ} {f : aux_sym_3583 D.n ℝ → ℂ} {y : aux_sym_3583 D.n ℝ} {γ δ : aux_sym_5527 D.n} (cn : auxDef_10560)
include cn
theorem aux_eq_lem_3391 (h : auxDef_4889 D.L D.y₀ γ) (hy : y ∈ D.X) : aux_sym_120 D δ w f (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ w * aux_sym_120 D (δ * γ) w f y := by
  rw [aux_sym_120, aux_sym_120, aux_sym_10662, aux_sym_1428, (aux_sym_8275 cn h hy).2.1, mul_pow, ← mul_div_assoc, mul_comm (D.aux_sym_9256 (aux_sym_364 D γ) y ^ w),
    mul_div_mul_right _ _ (pow_ne_zero _ (aux_sym_8275 cn h hy).1)]
theorem aux_eq_lem_8152 {Γ : Subgroup (aux_sym_5527 D.n)} (l : aux_sym_4778 D Γ w f) (m : δ ∈ Γ) (d : auxDef_4889 D.L D.y₀ δ) (h : auxDef_4889 D.L D.y₀ γ) (hy : y ∈ D.X) :
    aux_sym_120 D (δ * γ) w f y = aux_sym_120 D γ w f y := by
  rw [aux_sym_120, aux_sym_120, aux_sym_10662, aux_sym_1428, (aux_sym_8275 cn h hy).2.1, mul_pow, l δ m _ (aux_sym_9938 h hy),
    mul_div_mul_left _ _ (pow_ne_zero _ (aux_sym_8275 cn d (aux_sym_9938 h hy)).1)]
end

theorem aux_decl_369 {A : Type} (Y : Set A) (S : (A → ℂ) → Prop) (d : ℕ)
    (h : ∀ n (f : A → Fin n → ℂ), (∀ i, S (f · i)) → (LinearIndependent ℂ fun i (y : Y) => f y i) → n ≤ d) :
    ∃ m ≤ d, ∃ f : A → Fin m → ℂ, (∀ i, S (f · i)) ∧ ∀ φ, S φ → ∃ c : Fin m → ℂ, ∀ y ∈ Y, φ y = ∑ i, c i * f y i := by
  classical
  let T : ℕ → Prop := fun n => ∃ f : A → Fin n → ℂ, (∀ i, S (f · i)) ∧ LinearIndependent ℂ fun i (y : Y) => f y i
  obtain ⟨f, a, b⟩ : T (Nat.findGreatest T d) := Nat.findGreatest_spec d.zero_le ⟨fun _ => Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
  refine ⟨_, Nat.findGreatest_le d, f, a, fun φ p => ?_⟩
  have m : (fun y : Y => φ y) ∈ Submodule.span ℂ (Set.range fun i (y : Y) => f y i) := by
    by_contra n
    have t : T (Nat.findGreatest T d + 1) := ⟨fun y => Fin.cons (φ y) (f y), fun i => Fin.cases p a i, by
      convert linearIndependent_finCons.2 ⟨b, n⟩ using 1
      funext i
      refine Fin.cases rfl (fun _ => rfl) i⟩
    obtain ⟨f', a', b'⟩ := id t
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (h _ f' a' b') t
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 m
  exact ⟨c, fun y hy => (congrFun e ⟨y, hy⟩).symm.trans (by simp)⟩

theorem aux_sym_3249 (cn : auxDef_10560) (aux_sym_6198 : subalgebraComplexDef_3) (lv : F.aux_sym_3085) : complexDef_325 := fun D M w d Γ le _ aux_sym_9982 dim sep => by
  have aux_sym_1524 : ∀ g : D.aux_sym_5807 M, auxDef_4889 D.L D.y₀ g.1 := fun g => (((lv D M).1 g.1).1 g.2).1
  obtain ⟨m, aux_sym_5355, f, a, b⟩ := aux_decl_369 D.X (fun φ => φ ∈ D.aux_sym_4913 ∧ aux_sym_4778 D Γ w φ) d fun n f a b => dim n f (fun i =>
    let ⟨⟨p, B, c, q⟩, l⟩ := a i
    ⟨⟨p, B, c, fun y hy => q y hy.1⟩, fun γ hγ _ y hy => l γ hγ y hy.1⟩) b
  let H := Γ.subgroupOf (D.aux_sym_5807 M)
  let φ : D.aux_sym_5807 M ⧸ H ≃ Fin (Γ.relIndex (D.aux_sym_5807 M)) := Nat.equivFinOfCardPos aux_sym_9982
  let U : D.aux_sym_5807 M → aux_sym_3583 D.n ℝ → Fin m → ℂ := fun g y i => aux_sym_120 D g⁻¹.1 w (f · i) y
  have u1 : ∀ g g' : D.aux_sym_5807 M, ∀ y ∈ D.X, U g y = U g' y ↔ (g : D.aux_sym_5807 M ⧸ H) = g' := fun g g' y hy => by
    rw [QuotientGroup.eq]
    refine ⟨fun e => by_contra fun n => ?_, fun e => funext fun i => ?_⟩
    · obtain ⟨ψ, p1, p2, aux_sym_838, aux_sym_2364⟩ := sep _ (aux_sym_9938 (aux_sym_1524 g'⁻¹) hy)
      obtain ⟨c, q⟩ := b ψ ⟨p1, p2⟩
      have s : ∀ x : D.aux_sym_5807 M, aux_sym_120 D x⁻¹.1 w ψ y = ∑ i, c i * U x y i := fun x => by
        simp only [U, aux_sym_120, q _ (aux_sym_9938 (aux_sym_1524 x⁻¹) hy), Finset.sum_div, mul_div_assoc]
      have z := aux_sym_2364 _ (g⁻¹ * g').2 n
      rw [← aux_sym_10662, ← Subgroup.coe_mul, mul_inv_cancel_right] at z
      have r := s g
      rw [e, ← s g', aux_sym_120, z, zero_div] at r
      exact div_ne_zero aux_sym_838 (pow_ne_zero _ (aux_sym_8275 cn (aux_sym_1524 g'⁻¹) hy).1) r.symm
    · have := aux_eq_lem_8152 cn (a i).2 (δ := (g⁻¹ * g').1) e (aux_sym_1524 _) (aux_sym_1524 g'⁻¹) hy
      rwa [← Subgroup.coe_mul, mul_inv_cancel_right] at this
  let u : aux_sym_3583 D.n ℝ → Fin (Γ.relIndex (D.aux_sym_5807 M)) → Fin m → ℂ := fun y q => U (φ.symm q).out y
  have inj : ∀ y ∈ D.X, Function.Injective (u y) := fun y hy q q' e => φ.symm.injective (by
    have := (u1 _ _ y hy).1 e
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this)
  have mv : ∀ (γ : D.aux_sym_5807 M) q, aux_sym_8306 D w u γ.1 q (φ (γ⁻¹ • φ.symm q)) := fun γ q y hy => by
    have e : U (γ⁻¹ * (φ.symm q).out) y = u y (φ (γ⁻¹ • φ.symm q)) := (u1 _ _ y hy).2 (by
      rw [QuotientGroup.out_eq', Equiv.symm_apply_apply]
      exact MulAction.Quotient.mk_smul_out H γ⁻¹ _)
    rw [← e]
    funext i
    have := aux_eq_lem_3391 cn (w := w) (f := (f · i)) (δ := (φ.symm q).out⁻¹.1) (aux_sym_1524 γ) hy
    rw [← Subgroup.coe_mul, show (φ.symm q).out⁻¹ * γ = (γ⁻¹ * (φ.symm q).out)⁻¹ by rw [mul_inv_rev, inv_inv]] at this
    exact this
  have aux_sym_1403 : ∀ γ : D.aux_sym_5807 M, aux_sym_8306 D w u γ.1 (φ (1 : D.aux_sym_5807 M)) (φ (γ⁻¹ : D.aux_sym_5807 M)) := fun γ => by
    have := mv γ (φ (1 : D.aux_sym_5807 M))
    rwa [Equiv.symm_apply_apply, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at this
  refine ⟨m, aux_sym_5355, u, φ (1 : D.aux_sym_5807 M), ⟨fun q i => ((aux_sym_6198 D).2.2 _ w _ (aux_sym_1524 _)).1 (a i).1, fun γ hγ =>
    ⟨(φ.symm.trans (MulAction.toPerm (⟨γ, hγ⟩ : D.aux_sym_5807 M)⁻¹)).trans φ, mv ⟨γ, hγ⟩⟩⟩, inj, le, fun γ hγ => ⟨fun p => ?_, fun p => ?_⟩,
    fun q => ⟨_, (φ.symm q).out⁻¹.2, ?_⟩⟩
  · have := aux_sym_1403 ⟨γ, hγ⟩
    rwa [show (((⟨γ, hγ⟩ : D.aux_sym_5807 M)⁻¹ : D.aux_sym_5807 M) : D.aux_sym_5807 M ⧸ H) = (1 : D.aux_sym_5807 M) from QuotientGroup.eq.2 (by rw [inv_inv, mul_one]; exact p)] at this
  · have e := smul_right_injective _ (pow_ne_zero w (aux_sym_8275 cn (aux_sym_1524 ⟨γ, hγ⟩) aux_sym_4150).1) ((aux_sym_1403 ⟨γ, hγ⟩ _ aux_sym_4150).symm.trans (p _ aux_sym_4150))
    have := QuotientGroup.eq.1 (φ.injective (inj _ aux_sym_4150 e))
    rwa [inv_inv, mul_one] at this
  · have := aux_sym_1403 (φ.symm q).out⁻¹
    rwa [inv_inv, QuotientGroup.out_eq', Equiv.apply_symm_apply] at this

end aux_sym_4729.AuxNs6211.AuxNs4028
