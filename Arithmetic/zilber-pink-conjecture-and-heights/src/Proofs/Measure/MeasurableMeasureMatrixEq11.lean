module

public import Proofs.Measure.MeasureSubmoduleLinearMap19
public import Proofs.Measure.MeasurableMeasureLinIndepNe4
public import Proofs.Measure.MeasureZmodPrime167

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
export _root_.aux_sym_4249.aux_sym_1256.AuxNs2796 (aux_eq_lem_14272 aux_lem_26128 aux_lem_17280)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (AuxNs466 aux_eq_zero_lem_1539 eq_of_nnreal_lem_301)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256 _root_.aux_sym_4249.aux_sym_1256.AuxNs2796
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {η l : ℝ}

theorem zmod_eq_lem_169 (c : ZMod p) : aux_sym_1611 p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  have hc : c.val < p ^ (j + 1) :=
    (ZMod.val_lt c).trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) p)
  rw [aux_sym_1611, ZMod.val_cast_of_lt hc, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]
theorem aux_sym_2273 : aux_sym_1611 p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
  have e : (((1 : ZMod p).val : ℕ) : ZMod (p ^ (j + 1))) = 1 := by rw [ZMod.val_one, Nat.cast_one]
  rw [← e, zmod_eq_lem_169]
theorem aux_eq_lem_8300 (a b : aux_sym_7019 p j) : zmodDef_53 (a + b) = zmodDef_53 a + zmodDef_53 b := by
  exact Finsupp.ext fun l => aux_sym_1907 (a l) (b l)
theorem eq_of_zmod_lem_286 (c : ZMod (p ^ (j + 1))) (a : aux_sym_7019 p j) : zmodDef_53 (c • a) = aux_sym_1611 p 0 c • zmodDef_53 a := by
  exact Finsupp.ext fun l => aux_sym_2518 c (a l)
theorem aux_lem_21082 (g : aux_sym_2902 p j) {a b : ℕ} (h : a ≠ b) :
    LinearIndependent (ZMod p) ![zmodDef_53 (aux_sym_53 g a), zmodDef_53 (aux_sym_53 g b)] := by
  obtain ⟨aux_sym_8675, -, hb, -⟩ := zmod_eq_lem_14 (p := p) (n := j)
  have := (lin_indep_zmod_lem_8 (p := p) h).map' (aux_sym_8675 g).1.toLinearMap (LinearEquiv.ker _)
  convert this using 1
  ext1 i
  fin_cases i <;> simp [← hb, finsupp_eq_lem_118]
theorem aux_ne_zero_lem_581 (g : aux_sym_2902 p j) (a : ℕ) : zmodDef_53 (aux_sym_53 g a) ≠ 0 := by
  simpa using (aux_lem_21082 g (a := a) (b := a + 1) (by omega)).ne_zero 0
omit [Fact p.Prime] in
theorem aux_lem_26581 {g : aux_sym_2902 p j} {a b : ℕ} {x : aux_sym_7019 p j} (h : x ∈ aux_sym_5458 g {a, b}) :
    auxDef_10189 (aux_sym_9634 x) (aux_sym_352 (aux_sym_9634 (aux_sym_53 g a)) (aux_sym_9634 (aux_sym_53 g b))) := by
  simp only [aux_sym_5458, Finset.coe_pair, Set.image_pair] at h
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 h
  intro ω ω' e
  have e₁ : aux_sym_9634 (aux_sym_53 g a) ω = aux_sym_9634 (aux_sym_53 g a) ω' := congrArg Prod.fst e
  have e₂ : aux_sym_9634 (aux_sym_53 g b) ω = aux_sym_9634 (aux_sym_53 g b) ω' := congrArg Prod.snd e
  simp only [aux_sym_9634, aux_lem_32335, aux_eq_lem_4425] at e₁ e₂ ⊢
  rw [e₁, e₂]
abbrev aux_sym_3836 (j : ℕ) (s : ZMod p) : ZMod (p ^ (j + 1)) := (s.val : ℕ)
def matrixZmodPrimeDef_11 (p j : ℕ) [Fact p.Prime] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1))) :=
  !![1, aux_sym_3836 j (6 : ZMod p); 1, aux_sym_3836 j (2 : ZMod p)]
theorem zmod_lem_12 (h : aux_sym_5591 p η l) : IsUnit (aux_sym_3836 j (6 : ZMod p) - aux_sym_3836 j (2 : ZMod p)) := by
  rw [aux_sym_8872]
  intro z
  have e := aux_sym_1907 (p := p) (aux_sym_3836 j (6 : ZMod p) - aux_sym_3836 j (2 : ZMod p)) (aux_sym_3836 j (2 : ZMod p))
  rw [sub_add_cancel, z, zero_add, zmod_eq_lem_169, zmod_eq_lem_169] at e
  exact zmod_ne_zero_lem_29 h (by linear_combination e)
theorem aux_lem_9865 (h : aux_sym_5591 p η l) : IsUnit (matrixZmodPrimeDef_11 p j) := by
  rw [Matrix.isUnit_iff_isUnit_det, matrixZmodPrimeDef_11, Matrix.det_fin_two_of]
  convert (zmod_lem_12 (j := j) h).neg using 1
  ring
structure Base (g : aux_sym_2902 p j) : Prop where
  aux_sym_843 : aux_sym_53 g 0 + aux_sym_3836 j (6 : ZMod p) • aux_sym_53 g 1 = aux_sym_253 0
  two : aux_sym_53 g 0 + aux_sym_3836 j (2 : ZMod p) • aux_sym_53 g 1 = aux_sym_253 1
  sp : aux_sym_5458 g {0, 1} = aux_sym_5458 1 {0, 1}

theorem aux_lem_29971 (h : aux_sym_5591 p η l) : ∃ g : aux_sym_2902 p j, Base g := by
  obtain ⟨u, hu⟩ := zmod_lem_12 (j := j) h
  set aux_sym_6327 := aux_sym_3836 j (6 : ZMod p)
  set c2 := aux_sym_3836 j (2 : ZMod p)
  obtain ⟨Y, h_step_53363⟩ : ∃ Y : aux_sym_7019 p j, Y = (↑u⁻¹ : ZMod (p ^ (j + 1))) • (aux_sym_253 0 - aux_sym_253 1) := ⟨_, rfl⟩
  have hY : (aux_sym_6327 - c2) • Y = aux_sym_253 0 - aux_sym_253 1 := by rw [h_step_53363, smul_smul, ← hu, Units.mul_inv, one_smul]
  have aux_sym_8197 := sub_add_cancel (aux_sym_253 0 : aux_sym_7019 p j) (aux_sym_6327 • Y)
  have e2 : aux_sym_253 0 - aux_sym_6327 • Y + c2 • Y = aux_sym_253 1 := by linear_combination (norm := module) -hY
  have w : LinearIndependent (ZMod p)
      ![zmodDef_53 (aux_sym_253 0 - aux_sym_6327 • Y + aux_sym_6327 • Y), zmodDef_53 (aux_sym_253 0 - aux_sym_6327 • Y + c2 • Y)] := by
    rw [aux_sym_8197, e2, finsupp_eq_lem_118, finsupp_eq_lem_118]; exact lin_indep_zmod_lem_8 zero_ne_one
  rw [aux_eq_lem_8300, aux_eq_lem_8300, eq_of_zmod_lem_286, eq_of_zmod_lem_286, zmod_eq_lem_169, zmod_eq_lem_169] at w
  obtain ⟨g, aux_sym_6713, g1⟩ := AuxNs3348.eq_of_lin_indep_zmod_lem_9 (a := aux_sym_253 0 - aux_sym_6327 • Y) (b := Y)
    ((LinearIndependent.pair_add_smul_add_smul_iff (a := (1 : ZMod p)) (b := 6) (c := 1)
      (d := 2)).1
      (by simpa using w)).1
  have e0 : aux_sym_253 0 ∈ aux_sym_5458 (1 : aux_sym_2902 p j) {0, 1} := aux_sym_1381 1 (by simp)
  have e1 : aux_sym_253 1 ∈ aux_sym_5458 (1 : aux_sym_2902 p j) {0, 1} := aux_sym_1381 1 (by simp)
  have h_step_31370 : Y ∈ aux_sym_5458 (1 : aux_sym_2902 p j) {0, 1} := h_step_53363 ▸ Submodule.smul_mem _ _ (sub_mem e0 e1)
  have aux_sym_2697 : aux_sym_53 g 0 + aux_sym_6327 • aux_sym_53 g 1 = aux_sym_253 0 := by rw [aux_sym_6713, g1]; exact aux_sym_8197
  have s2 : aux_sym_53 g 0 + c2 • aux_sym_53 g 1 = aux_sym_253 1 := by rw [aux_sym_6713, g1]; exact e2
  have m : ∀ c, aux_sym_53 g 0 + c • aux_sym_53 g 1 ∈ aux_sym_5458 g {0, 1} := fun c =>
    add_mem (aux_sym_1381 g (by simp)) (Submodule.smul_mem _ c (aux_sym_1381 g (by simp)))
  refine ⟨g, aux_sym_2697, s2, aux_eq_lem_7846 ?_ ?_⟩ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  · exact ⟨aux_sym_6713 ▸ sub_mem e0 (Submodule.smul_mem _ _ h_step_31370), g1 ▸ h_step_31370⟩
  · exact ⟨by show aux_sym_253 0 ∈ aux_sym_5458 g {0, 1}; rw [← aux_sym_2697]; exact m _,
      by show aux_sym_253 1 ∈ aux_sym_5458 g {0, 1}; rw [← s2]; exact m _⟩
namespace Base
variable {g : aux_sym_2902 p j} (hg : Base g)
include hg
theorem zmod_eq_lem_38 : aux_sym_7866 p j 0 = fun ω => aux_sym_9634 (aux_sym_53 g 0) ω + aux_sym_3836 j (6 : ZMod p) * aux_sym_9634 (aux_sym_53 g 1) ω := by
  funext ω
  show aux_sym_9634 (aux_sym_253 0) ω = _
  rw [← hg.aux_sym_843]
  simp only [aux_sym_9634, aux_lem_32335, aux_eq_lem_4425]
theorem zmod_eq_lem_243 : aux_sym_7866 p j 1 = fun ω => aux_sym_9634 (aux_sym_53 g 0) ω + aux_sym_3836 j (2 : ZMod p) * aux_sym_9634 (aux_sym_53 g 1) ω := by
  funext ω
  show aux_sym_9634 (aux_sym_253 1) ω = _
  rw [← hg.two]
  simp only [aux_sym_9634, aux_lem_32335, aux_eq_lem_4425]
theorem aux_lem_11381 : aux_sym_378 (matrixZmodPrimeDef_11 p j 0) ![aux_sym_9634 (aux_sym_53 g 0), aux_sym_9634 (aux_sym_53 g 1)] = aux_sym_7866 p j 0 := by
  rw [hg.zmod_eq_lem_38]
  funext ω
  simp [aux_sym_378, matrixZmodPrimeDef_11, Fin.sum_univ_two]
theorem aux_eq_lem_5504 : aux_sym_378 (matrixZmodPrimeDef_11 p j 1) ![aux_sym_9634 (aux_sym_53 g 0), aux_sym_9634 (aux_sym_53 g 1)] = aux_sym_7866 p j 1 := by
  rw [hg.zmod_eq_lem_243]
  funext ω
  simp [aux_sym_378, matrixZmodPrimeDef_11, Fin.sum_univ_two]
theorem aux_decl_1006 : auxDef_10189 (aux_sym_352 (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1))) (aux_sym_9334 p j 0 1) := by
  have m : ∀ l ∈ ({0, 1} : Finset ℕ), aux_sym_53 g l ∈ aux_sym_5458 (1 : aux_sym_2902 p j) {0, 1} := fun l hl =>
    hg.sp ▸ aux_sym_1381 g hl
  intro ω ω' e
  exact Prod.ext (aux_lem_26581 (m 0 (by simp)) ω ω' e) (aux_lem_26581 (m 1 (by simp)) ω ω' e)
theorem zmod_finsupp_eq_lem : zmodDef_303 p (zmodDef_53 (aux_sym_53 g 0)) (zmodDef_53 (aux_sym_53 g 1)) (6 : ZMod p) = Finsupp.single 0 1 := by
  have e := congrArg zmodDef_53 hg.aux_sym_843
  have d : aux_sym_1611 p 0 (aux_sym_3836 j (6 : ZMod p)) = 6 := zmod_eq_lem_169 _
  rw [aux_eq_lem_8300, eq_of_zmod_lem_286, d, finsupp_eq_lem_118] at e
  exact e
theorem aux_eq_lem_14203 : zmodDef_303 p (zmodDef_53 (aux_sym_53 g 0)) (zmodDef_53 (aux_sym_53 g 1)) (2 : ZMod p) = Finsupp.single 1 1 := by
  have e := congrArg zmodDef_53 hg.two
  have d : aux_sym_1611 p 0 (aux_sym_3836 j (2 : ZMod p)) = 2 := zmod_eq_lem_169 _
  rw [aux_eq_lem_8300, eq_of_zmod_lem_286, d, finsupp_eq_lem_118] at e
  exact e
end Base

section Shift
variable {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]
theorem aux_lem_6219 {a : aux_sym_1797 → Γ} {b : aux_sym_1797 → Δ} {c : aux_sym_1797 → Θ} (h : AuxNs2909 (aux_sym_352 (aux_sym_352 a b) c)) :
    AuxNs2909 (aux_sym_352 b (aux_sym_352 a c)) := by
  exact aux_lem_29502 h (((Equiv.prodComm Γ Δ).prodCongr (Equiv.refl Θ)).trans
    (Equiv.prodAssoc Δ Γ Θ)).bijective
theorem eq_of_nnreal_lem_101 [W.IsDense] [AddCommGroup Γ] {x : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • aux_sym_9505 W E) {L A : aux_sym_1797 → Γ} {Y : aux_sym_1797 → Δ} (h : AuxNs2909 (aux_sym_352 (aux_sym_352 L Y) A))
    {y : W.M.F}
    (hN : AuxNs3846 y) (hy : aux_sym_34 Y y) :
    (y ⊞₂ x fun ω => L ω + A ω) ⊞₂ ϱ • aux_sym_9505 W A = (y ⊞₂ x L) ⊞₂ ϱ • aux_sym_9505 W A := by
  obtain ⟨h_step_33823, aux_sym_9707, i⟩ := aux_sym_3104.1 h
  have hL := (aux_sym_3104.1 h_step_33823).1
  have h_step_1736 : Indep L A := i.mono (aux_sym_10186 L Y) fun _ _ e => e
  have iY := (aux_sym_3104.1 (aux_lem_6219 h)).2.2
  have aux_sym_5055 : aux_sym_34 (aux_sym_352 L A) (ϱ • aux_sym_9505 W A) :=
    ((aux_lem_5172 A).1.smul ϱ _ (aux_sym_9660 aux_sym_9707.1)).mono (aux_sym_2975 L A)
  rw [← (dist_eq_lem_62 iY hN hy ((hx.aux_sym_35 (aux_sym_3104.1 (aux_lem_3356 (aux_sym_3104.2
      ⟨hL, aux_sym_9707, h_step_1736⟩))).1).mono fun _ _ e => congrArg (fun z : Γ × Γ => z.1 + z.2) e) aux_sym_5055).2,
    ← (dist_eq_lem_62 iY hN hy ((hx.aux_sym_35 hL).mono (aux_sym_10186 L A)) aux_sym_5055).2,
    (eq_of_nnreal_lem_301 hx hle hL h_step_1736 fun a => a : x (fun ω => L ω + A ω) ⊞₂ _ = _)]

private theorem eq_of_zmod_nnreal_lem_71 [W.IsDense] {x y : (aux_sym_1797 → ZMod (p ^ (j + 1))) → W.M.F} {ϱ : ℝ≥0}
    (hx : AuxStruct273 x) (hy : AuxStruct273 y) (lx : Le x fun E => ϱ • aux_sym_9505 W E) (ly : Le y fun E => ϱ • aux_sym_9505 W E)
    {E₁ E₂ A : aux_sym_1797 → ZMod (p ^ (j + 1))} (hE : AuxNs2909 (aux_sym_352 (aux_sym_352 E₁ E₂) A)) {τ : auxDef_4947}
    (t₁ : aux_decl_574 τ E₁ = fun ω => E₁ ω + A ω) (t₂ : aux_decl_574 τ E₂ = E₂) (aux_sym_6470 : aux_decl_574 τ A = A)
    (v : OnePoint (ZMod p)) :
    τ • (aux_sym_5829 x y E₁ E₂ v ⊞₂ ϱ • aux_sym_9505 W A) = aux_sym_5829 x y E₁ E₂ v ⊞₂ ϱ • aux_sym_9505 W A := by
  obtain ⟨u, aux_sym_9707, i⟩ := aux_sym_3104.1 hE
  obtain ⟨l, c, -⟩ := aux_lem_14401 (p := p) u v
  obtain ⟨h_step_54936, aux_sym_3191, -⟩ := aux_sym_3104.1 l
  rw [aux_sym_5795, smul_comm τ ϱ, aux_sym_7913 τ aux_sym_9707.1, aux_sym_6470, aux_sym_5829, aux_sym_5795, hx.eqv τ _ h_step_54936, hy.eqv τ _ aux_sym_3191]
  cases v with
  | infty =>
    erw [t₁, t₂]
    exact eq_of_nnreal_lem_101 hy.eqv ly hE (hx.aux_sym_3123 _ h_step_54936) (hx.eqv.aux_sym_35 h_step_54936)
  | coe s =>
    have t : aux_decl_574 τ (aux_sym_4010 (p := p) E₁ E₂ s) = fun ω => aux_sym_4010 (p := p) E₁ E₂ s ω + A ω :=
      funext fun ω => by
        have a : E₁ (τ.1.symm ω) = E₁ ω + A ω := congrFun t₁ ω
        have b : E₂ (τ.1.symm ω) = E₂ ω := congrFun t₂ ω
        show E₁ (τ.1.symm ω) + _ * E₂ (τ.1.symm ω) = E₁ ω + _ * E₂ ω + A ω
        rw [a, b]
        ring
    rw [t, show aux_decl_574 τ (aux_sym_8286 (p := p) E₁ E₂ s) = _ from t₂, aux_sym_7494 (x _), aux_sym_7494 (x _)]
    exact eq_of_nnreal_lem_101 hx.eqv lx (aux_sym_3104.2 ⟨l, aux_sym_9707, i.mono c fun _ _ e => e⟩)
      (hy.aux_sym_3123 _ aux_sym_3191) (hy.eqv.aux_sym_35 aux_sym_3191)
end Shift

variable {D : AuxNs413 W} {G : aux_sym_6687 W j}
structure AuxStruct209 (O : AuxNs5555 D η l G) (c : ℝ≥0) (a a' : ℝ → ℝ≥0) (u : W.M.F) : Prop where
  fix : aux_sym_34 (aux_sym_9334 p j 0 1) u
  aux_sym_4902 : AuxNs1563 G 1 (aux_sym_5783 {0, 1} c) u
  aux_sym_8744 : O.aux_sym_8744 u = c • (O.G' (aux_sym_253 0) ⊞₂ O.G' (aux_sym_253 1)) ⊞₂
    (O.Z.F a (Finsupp.single 0 1) ⊞₂ O.Z.F a' (Finsupp.single 1 1))
  aux_sym_3679 : aux_sym_7087 (auxDef_1815 W j) u (aux_sym_92 D η l j c a (aux_sym_7866 p j 0) ⊞₂ aux_sym_92 D η l j c a' (aux_sym_7866 p j 1))
  shift : ∃ τ : auxDef_4947, aux_decl_574 τ (aux_sym_7866 p j 0) = (fun ω => aux_sym_7866 p j 0 ω + aux_sym_7866 p j 2 ω) ∧
    aux_decl_574 τ (aux_sym_7866 p j 1) = (fun ω => aux_sym_7866 p j 1 ω + aux_sym_7866 p j 2 ω) ∧ aux_decl_574 τ (aux_sym_7866 p j 2) = aux_sym_7866 p j 2 ∧
    τ • (c • aux_sym_9505 W (aux_sym_7866 p j 2) ⊞₂ u) = c • aux_sym_9505 W (aux_sym_7866 p j 2) ⊞₂ u

theorem aux_lem_641 : AuxNs2909 (aux_sym_352 (aux_sym_9334 p j 0 1) (aux_sym_7866 p j 2)) := by
  exact ((aux_lem_31127 (p := p) (j := j) zero_ne_one).aux_sym_352 (aux_lem_10079 2)
    (by simp [aux_sym_1563, aux_iff_lem_757])).aux_sym_4795
variable [W.IsDense] (O : AuxNs5555 D η l G) (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G)
include h hG
theorem aux_eq_lem_11569 (g : aux_sym_2902 p j) {a b : ℕ} (hab : a ≠ b) :
    O.G' (aux_sym_53 g a) ⊞₂ O.G' (aux_sym_53 g b) = O.aux_sym_8744 (aux_sym_2010 G g {a, b}) := by
  rw [aux_sym_2010, aux_eq_lem_14272 hab,
    O.aux_eq_lem_8526 h hG (AuxNs5555.nnreal_finsupp_lem h hG g a).aux_sym_208 (AuxNs5555.nnreal_finsupp_lem h hG g b).aux_sym_208]
variable {O}
theorem aux_sym_5632 {h_step_12601 h_step_26546 : ℝ → ℝ≥0} (hb : AuxNs2234 p η l h_step_12601 h_step_26546) {S : Set ℝ} (hS : MeasurableSet S)
    {x : aux_sym_6687 W (j + 1)}
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {g : aux_sym_2902 p j} (hg : Base g) :
    AuxStruct209 O (aux_sym_162 p l) (S.indicator h_step_12601) (S.indicator h_step_26546) (aux_sym_312 p (aux_sym_1150 p)
      (aux_sym_5829 x (fun E => l.toNNReal • G.up (j + 1) E) (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1))) (6 : ZMod p)) := by
  have hE := aux_lem_33160 g zero_ne_one
  have hy := O.of_nnreal_lem_43 h hG l.toNNReal
  obtain ⟨h_step_36518, aux_sym_6147, h_step_10429⟩ := aux_sym_3104.1 (aux_lem_641 (p := p) (j := j))
  have ind := h_step_10429.mono hg.aux_decl_1006 fun _ _ e => e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    refine aux_sym_34.mono (fun σ hσ => ?_) hg.aux_decl_1006
    rw [eq_of_zmod_lem_330]
    exact congrArg (aux_sym_312 p (aux_sym_1150 p) · _) (funext fun v =>
      (aux_lem_10403 hx.aux_sym_2841.eqv hy.aux_sym_2841.eqv (aux_lem_14401 hE v).1).mono (aux_lem_14401 hE v).2.1 σ hσ)
  ·
    have fib := AuxNs1563.aux_sym_347 h hG (g := g) (aux_sym_1150 p)
      (fun v _ => (hx.finsupp_lem_16 h hG g v).1) (6 : ZMod p)
    refine aux_lem_23856 h hG hg.sp ?_
    convert fib using 1
    rw [finsupp_eq_of_nnreal_lem_3 zero_ne_one, Finset.sum_const, aux_sym_162, card_eq_lem_58 h]
    ext i
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, NNReal.coe_mul,
      NNReal.coe_natCast, nsmul_eq_mul]
    split_ifs <;> push_cast <;> ring
  ·
    rw [hx.of_zmod_finset_lem_17 h hG g (aux_sym_1150 p) (6 : ZMod p),
      hb.aux_sym_5632 _ O.Z _ _ (aux_lem_21082 g zero_ne_one) S hS, hg.zmod_finsupp_eq_lem, hg.aux_eq_lem_14203,
      aux_eq_lem_11569 O h hG g zero_ne_one, eq_of_submodule_zmod_lem h hG g 1 {0, 1} {0, 1} hg.sp,
      ← aux_eq_lem_11569 O h hG 1 zero_ne_one]
    rfl
  ·
    have n₁ := (hx.nnreal_card_lem_3 h hG hE (aux_sym_1150 p) (card_eq_lem_58 h).ge (zmod_lem_42 h)).1
    rw [hb.aux_decl_193 D h hS _ hE, zmodFinsetDef_2, finset_eq_lem_94] at n₁
    have n₂ := aux_lem_9134 D (le_trans (by norm_num) h.aux_sym_9678) hE (aux_lem_9865 (j := j) h)
      (γ := aux_sym_7499 η l j (aux_sym_162 p l) (S.indicator h_step_12601))
      (γ' := aux_sym_7499 η l j (aux_sym_162 p l) (S.indicator h_step_26546))
      (fun i => aux_sym_10382 (hb.hp.aux_decl_155 hS) i)
      (fun i => aux_sym_10382 (hb.hm.aux_decl_155 hS) i)
    rw [hg.aux_lem_11381, hg.aux_eq_lem_5504] at n₂
    simp only [matrixZmodPrimeDef_11, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      aux_sym_2273, zmod_eq_lem_169] at n₂
    have h_step_33693 : auxDef_1815 W j = aux_sym_6141 W (j + 1) (aux_sym_9634 (aux_sym_53 g 0)) ⊞₂ aux_sym_6141 W (j + 1) (aux_sym_9634 (aux_sym_53 g 1)) := by
      have e := (finset_eq_of_matrix_zmod_lem (W := W) (aux_lem_1808 hE) (matrixZmodPrimeDef_11 p j) (aux_lem_9865 (j := j) h)).1
      have row : (fun α => aux_sym_378 (matrixZmodPrimeDef_11 p j α) ![aux_sym_9634 (aux_sym_53 g 0), aux_sym_9634 (aux_sym_53 g 1)]) =
          ![aux_sym_7866 p j 0, aux_sym_7866 p j 1] := by
        funext α
        fin_cases α
        exacts [hg.aux_lem_11381, hg.aux_eq_lem_5504]
      rw [row, zmodFinsetDef_2, zmodFinsetDef_2, finset_eq_lem_94, finset_eq_lem_94] at e
      exact e
    rw [h_step_33693]
    exact aux_lem_17280 n₁ (aux_lem_26128 n₂)
  ·
    let τ : auxDef_4947 := aux_sym_7793 _ aux_sym_5913 (aux_sym_4519 p j (a := 0) (b := 2) (c := 1) (d := 2) (by omega))
    have act : ∀ a : aux_sym_7019 p j, aux_decl_574 τ (aux_sym_9634 a) = fun ω => aux_sym_9634 a ω + (a 0 + a 1) * aux_sym_7866 p j 2 ω :=
      fun a => by
        rw [aux_eq_lem_9780, aux_eq_lem_3516]
        funext ω
        simp only [aux_sym_7866, aux_sym_9634, aux_lem_32335, aux_eq_lem_4425]
        ring
    have h_step_2410 := zmod_lem_12 (j := j) h
    have h_step_1136 := congrArg (fun v : aux_sym_7019 p j => v 0 + v 1) hg.aux_sym_843
    have k₂ := congrArg (fun v : aux_sym_7019 p j => v 0 + v 1) hg.two
    generalize aux_sym_3836 j (6 : ZMod p) = aux_sym_6327 at h_step_1136 h_step_2410
    generalize aux_sym_3836 j (2 : ZMod p) = c2 at k₂ h_step_2410
    simp at h_step_1136 k₂
    have S1 : aux_sym_53 g 1 0 + aux_sym_53 g 1 1 = 0 := h_step_2410.mul_right_eq_zero.1 (by linear_combination h_step_1136 - k₂)
    have S0 : aux_sym_53 g 0 0 + aux_sym_53 g 0 1 = 1 := by linear_combination k₂ - c2 * S1
    have t₂ : aux_decl_574 τ (aux_sym_7866 p j 2) = aux_sym_7866 p j 2 := by rw [act]; funext; simp
    refine ⟨τ, by rw [act]; funext; simp, by rw [act]; funext; simp, t₂, ?_⟩
    have K : aux_sym_312 p (aux_sym_1150 p) (fun _ => l.toNNReal • aux_sym_9505 W (aux_sym_7866 p j 2)) (6 : ZMod p) =
        aux_sym_162 p l • aux_sym_9505 W (aux_sym_7866 p j 2) := by
      let B := auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) 2
      have top : B.top W = aux_sym_9505 W (aux_sym_7866 p j 2) := (aux_lem_1318 1 2).top
      have := sum_eq_of_nnreal_lem_13 p ((aux_sym_1150 p).map (aux_sym_138 p)) (fun _ => (0 : W.M.F))
        (aux_sym_138 p ((6 : ZMod p) : OnePoint (ZMod p))) B.aux_sym_2786 (fun _ _ => (aux_lem_18574 B.aux_sym_2786).zero)
        (fun _ => l.toNNReal)
      rw [aux_eq_zero_lem_1539, aux_sym_3680, Finset.sum_const, Finset.card_map, nsmul_eq_mul, top] at this
      simp only [aux_sym_3680] at this
      exact this
    have box := hx.of_zmod_lem_119 h hG hE (aux_sym_1150 p) ind (fun _ => l.toNNReal • aux_sym_9505 W (aux_sym_7866 p j 2))
      (fun _ _ => (aux_lem_5172 _).1.smul _ _ (aux_sym_9660 aux_sym_6147.1)) (6 : ZMod p)
    rw [K] at box
    rw [aux_sym_7494 (aux_sym_162 p l • _), ← box, eq_of_zmod_lem_330]
    exact congrArg (aux_sym_312 p (aux_sym_1150 p) · _) (funext (eq_of_zmod_nnreal_lem_71 hx.aux_sym_2841 hy.aux_sym_2841 hx.le hy.le
      (aux_sym_3104.2 ⟨hE, aux_sym_6147, ind⟩) (by rw [act, S0]; funext; simp)
      (by rw [act, S1]; funext; simp) t₂))
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
