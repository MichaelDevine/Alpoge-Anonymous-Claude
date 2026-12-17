import Proofs.Matrix.MatrixFinrankSubmodule45
import Proofs.Matrix.MatrixSubmoduleLinearMapMem4
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_2902.AuxStruct26
open Matrix Module aux_sym_6671.L aux_sym_6671.AuxStruct54
variable {D D' E : AuxStruct54} {α : aux_sym_9930 D'.n D.n ℚ} {U : aux_sym_5898 D.n}

theorem aux_eq_lem_5764 (h : aux_sym_10518 D D' α) (x : aux_sym_3583 D.n ℝ) : aux_sym_4062 α * ad D.L ℝ x = ad D'.L ℝ (aux_sym_4062 α *ᵥ x) * aux_sym_4062 α := by
  induction (aux_lem_29828 : x ∈ _) using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, -, rfl⟩ := a
    rw [eq_of_matrix_lem_481, aux_eq_lem_11692, aux_eq_lem_11692, ← aux_eq_lem_15563, h, aux_eq_lem_15563]
  | zero => simp [aux_eq_zero_lem_1359]
  | add x z _ _ a b => rw [mulVec_add, aux_sym_5935, aux_sym_5935, Matrix.mul_add, Matrix.add_mul, a, b]
  | smul c x _ a => rw [mulVec_smul, aux_sym_8511, aux_sym_8511, Matrix.mul_smul, Matrix.smul_mul, a]
theorem aux_eq_lem_4663 (h : aux_sym_10518 D D' α) (x x' : aux_sym_3583 D.n ℚ) : α *ᵥ ad D.L ℚ x *ᵥ x' = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ x' := by
  rw [mulVec_mulVec, h, mulVec_mulVec]
theorem aux_eq_lem_11971 (h : aux_sym_10518 D D' α) (y : aux_sym_3583 D.n ℝ) (x : aux_sym_3583 D.n ℚ) :
    ad D'.L ℝ (aux_sym_4062 α *ᵥ y) *ᵥ aux_sym_8218 (α *ᵥ x) = aux_sym_4062 α *ᵥ ad D.L ℝ y *ᵥ aux_sym_8218 x := by
  rw [← eq_of_matrix_lem_481, mulVec_mulVec, ← aux_eq_lem_5764 h, mulVec_mulVec]
theorem aux_lem_23446 (h : aux_sym_10518 D D' α) {y : aux_sym_3583 D.n ℝ} {x : aux_sym_3583 D.n ℚ} (a : aux_sym_8701 D y x) : aux_sym_8701 D' (aux_sym_4062 α *ᵥ y) (α *ᵥ x) := by
  rw [aux_sym_8701, aux_eq_lem_11971 h, show _ *ᵥ aux_sym_8218 x = 0 from a, mulVec_zero]
theorem aux_lem_4545 {β : aux_sym_9930 E.n D'.n ℚ} (h : aux_sym_10518 D D' α) (h' : aux_sym_10518 D' E β) : aux_sym_10518 D E (β * α) := fun x => by
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h', mulVec_mulVec, Matrix.mul_assoc]
theorem aux_lem_33335 {β : aux_sym_9930 D.n D'.n ℚ} (h : aux_sym_10518 D D' α) (i : α * β = 1) (i' : β * α = 1) : aux_sym_10518 D' D β := fun x => by
  have := congrArg (fun A => β * A * β) (h (β *ᵥ x))
  simp only [mulVec_mulVec, i, one_mulVec] at this
  rw [← Matrix.mul_assoc, i', Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, i, Matrix.mul_one] at this
  exact this.symm
theorem aux_eq_lem_1252 (h : aux_sym_10518 D D' α) (d : D.aux_sym_1508 U = U) : D'.aux_sym_1508 (U.map α.mulVecLin) = U.map α.mulVecLin := by
  refine .trans ?_ (congrArg _ d)
  rw [AuxStruct54.aux_sym_1508, AuxStruct54.aux_sym_1508, Submodule.map_span]
  refine congrArg _ (Set.ext fun z => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨x, a, rfl⟩, _, ⟨x', b, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, a, x', b, rfl⟩, aux_eq_lem_4663 h x x'⟩
  · rintro ⟨_, ⟨x, a, x', b, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, a, rfl⟩, _, ⟨x', b, rfl⟩, aux_eq_lem_4663 h x x'⟩
theorem aux_lem_26548 {n n' : ℕ} {β : aux_sym_9930 n' n ℚ} (h : β.rank = n) (e : n = n') : ∃ β' : aux_sym_9930 n n' ℚ, β * β' = 1 ∧ β' * β = 1 := by
  subst e
  obtain ⟨u, rfl⟩ := mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (h.trans (finrank_fin_fun ℚ).symm)))
  exact ⟨_, u.mul_inv, u.inv_mul⟩

variable {T : AuxNs3698 D} {T' : AuxNs3698 D'} {σ : ℂ ≃+* ℂ} {y y' : aux_sym_3583 D.n ℝ} {y'' : aux_sym_3583 D'.n ℝ} {u : ℕ → aux_sym_5046 D.n ℤ} {v : ℕ → aux_sym_5046 D'.n ℤ}
theorem aux_lem_14039 (m : T.AuxNs1714 σ y y' u) {a : aux_sym_3583 D.n ℚ} (h : ∀ x ∈ D.X, aux_sym_8701 D x a) : aux_sym_6097 u a a := by
  obtain ⟨d, A, -, p, e, -⟩ := aux_lt_lem_566 a a
  refine ⟨d, A, A, p, e, e, fun N q => ((T.wf _ _ _ _ m).2.2.2.2 N q A).2 fun x s => ?_⟩
  rw [e, show aux_sym_8218 ((d : ℚ) • a) = (d : ℝ) • aux_sym_8218 a from funext fun i => by simp [aux_sym_8218], mulVec_smul, show _ *ᵥ aux_sym_8218 a = 0 from h x s,
    smul_zero]
theorem aux_sym_216 (m0 : aux_sym_67) (aux_sym_1390 : auxDef_13884) (hx : auxDef_3783) (aux_sym_8744 : finrankDef_25) (pa : Pair T T') (h : D.Hom D' α) (m : T.AuxNs1714 σ y y' u)
    (m' : T'.AuxNs1714 σ (aux_sym_4062 α *ᵥ y) y'' v) (c : IsCompl U (D.aux_sym_5619 U)) (c' : ∀ a, a ∈ D.aux_sym_5619 U ↔ ∀ x ∈ D.X, aux_sym_8701 D x a)
    (t : ∀ y ∈ D.X, D.AuxNs458 U y ∧ y ∈ aux_sym_4713 U ∧ ∀ V, D.AuxNs458 V y → V ≤ U) (s : ∀ a ∈ D.aux_sym_5619 U, ∃ b, aux_sym_6097 v (α *ᵥ a) b) :
    ∃ β, aux_sym_10518 D D' β ∧ β.rank = α.rank ∧ aux_sym_5838 u v α β ∧ AuxNs339 u U U ∧ (∀ x ∈ U, aux_sym_8701 D' (y'' - aux_sym_4062 β *ᵥ y') (β *ᵥ x)) ∧
      (y'' = aux_sym_4062 β *ᵥ y' → D.Hom D' β ∧ ∀ N, 0 < N → ∀ x ∈ D.X, ∃ x', T.aux_sym_2561 σ u N x x' ∧ T'.aux_sym_2561 σ v N (aux_sym_4062 α *ᵥ x) (aux_sym_4062 β *ᵥ x')) := by
  obtain ⟨u', w, -⟩ := (m0 D T σ y y' u m).1
  obtain ⟨v', w', -⟩ := (m0 D' T' σ _ _ v m').1
  obtain ⟨a, a', -⟩ := T.wf _ _ _ _ m
  obtain ⟨U', β, r, k, f, l, q⟩ := aux_sym_8744 D D' T T' σ U α y y' u (aux_sym_4062 α *ᵥ y) _ v pa
    ⟨(t y a).1, h.2 y a, fun x _ => ⟨fun x' _ => aux_eq_lem_4663 h.1 x x', aux_eq_lem_11971 h.1 y x⟩⟩ m m'
  obtain rfl := Submodule.eq_of_le_of_finrank_eq ((t y' a').2.2 U' r.1) f
  obtain ⟨β₁, li, b⟩ := ((aux_sym_1390 D D' u u' v v' α w w').2 _ _ β l k).2 _ c c fun a p => ⟨aux_lem_14039 m ((c' a).1 p), s a p⟩
  obtain ⟨rk, aux_sym_2211⟩ := (aux_sym_1390 D D' u u' v v' α w w').1 β₁ li
  have b' : ∀ x ∈ aux_sym_4713 U', aux_sym_4062 β *ᵥ x = aux_sym_4062 β₁ *ᵥ x := (aux_lem_31391 (W := LinearMap.eqLocus (aux_sym_4062 β).mulVecLin (aux_sym_4062 β₁).mulVecLin)).2
    fun x p => show aux_sym_4062 β *ᵥ aux_sym_8218 x = aux_sym_4062 β₁ *ᵥ aux_sym_8218 x by rw [eq_of_matrix_lem_481, eq_of_matrix_lem_481, b x p]
  have ws : ∀ x ∈ D.X, ∀ z ∈ D.X, x ∈ D.aux_sym_179 U' z := fun x p z p' => ⟨p, sub_mem (t x p).2.1 (t z p').2.1⟩
  refine ⟨β₁, aux_sym_2211 h.1, rk, li, k, fun x p => ?_, fun e => ?_⟩
  · rw [aux_sym_8701, aux_sym_6328, sub_mulVec, aux_eq_lem_11971 (aux_sym_2211 h.1), b x p, (r.2.2 x p).2, b' _ (r.1.1.2.2 x p), sub_self]
  · have e' : ∀ x ∈ D.aux_sym_179 U' y', y'' + aux_sym_4062 β *ᵥ (x - y') = aux_sym_4062 β₁ *ᵥ x := fun x p => by
      rw [b' _ p.2, e, mulVec_sub, add_sub_cancel]
    refine ⟨⟨aux_sym_2211 h.1, fun x p => ?_⟩, fun N p x b => ?_⟩
    · have := hx D D' U' β y' y'' r x (ws x p _ a')
      rwa [e' x (ws x p _ a')] at this
    · obtain ⟨x', i, j⟩ := q N p x (ws x b _ a)
      rw [e' x' i, mulVec_sub, add_sub_cancel] at j
      exact ⟨x', j⟩

end aux_sym_6671.aux_sym_2902.AuxStruct26
