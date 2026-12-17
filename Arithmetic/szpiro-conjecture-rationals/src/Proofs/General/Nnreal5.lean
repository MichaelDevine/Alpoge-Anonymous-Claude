module

public import Proofs.Topology.TendstoNhdsFilter
import Proofs.Finset.SubgroupNnrealFinset

@[expose] public section

open scoped NNReal
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs148
open aux_sym_10020 aux_sym_1256 AuxNs6234
variable {K : Type} [Field K] {W : AuxStruct53 K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

def aux_sym_7863 (Γ : Type) [AddCommGroup Γ] : Γ × Γ ≃+ Γ × Γ where
  toFun c := (c.2, c.1 + c.2)
  invFun c := (c.2 - c.1, c.1)
  left_inv c := by simp
  right_inv c := by simp
  map_add' a b := Prod.ext rfl (add_add_add_comm _ _ _ _)

omit [AddCommGroup Γ] in
theorem of_nnreal_lem_113 {x : (aux_sym_1797 → Γ) → W.M.F} (hx : AuxStruct273 x) (c : ℝ≥0) : AuxStruct273 fun E => c • x E :=
  ⟨hx.eqv.smul c, fun E hE => (hx.aux_sym_3123 E hE).smul c⟩

variable [W.IsDense] {x y : (aux_sym_1797 → Γ) → W.M.F}
theorem of_nnreal_lem_227 (hx : AuxStruct273 x) (hy : AuxStruct273 y) (c : ℝ≥0) (hx' : AuxStruct273 (aux_decl_243 W c x)) (hy' : AuxStruct273 (aux_decl_243 W c y))
    {E E' V V' : aux_sym_1797 → Γ} (h : AuxNs2909 (aux_sym_352 (aux_sym_352 E E') (aux_sym_352 V V'))) :
    aux_decl_921 (aux_sym_352 E V) ((x E' ⊞₂ c • aux_sym_9505 W fun ω => E ω + E' ω) ⊞₂ (y V' ⊞₂ c • aux_sym_9505 W fun ω => V ω + V' ω)) =
      aux_decl_243 W c x E ⊞₂ aux_decl_243 W c y V := by
  obtain ⟨u, u', ind⟩ := aux_sym_3104.1 h
  have hF : AuxStruct273 fun E : aux_sym_1797 → Γ => c • aux_sym_9505 W E := of_nnreal_lem_113 aux_lem_8376 c
  have fix : ∀ {z : (aux_sym_1797 → Γ) → W.M.F} {A A' : aux_sym_1797 → Γ}, Eqv z → AuxNs2909 (aux_sym_352 A A') →
      aux_sym_34 (aux_sym_352 A A') (z A' ⊞₂ c • aux_sym_9505 W fun ω => A ω + A' ω) := fun hz hA =>
    ((aux_lem_15649 hz hF.eqv).comp (aux_lem_18682 (aux_sym_7863 Γ).toEquiv)).aux_sym_35 hA
  have aux_sym_3679 := dist_le_lem_52 ind (aux_sym_10186 E E') (aux_sym_10186 V V') (fix hx.eqv u) (fix hy.eqv u')
    (aux_lem_26905 hx hF (u.aux_lem_5600 id).swap) (eq_of_nnreal_lem_159 hx.eqv c u ▸ hx'.aux_sym_3123 E u.aux_decl_90)
  rw [← eq_of_nnreal_lem_159 hx.eqv c u, ← eq_of_nnreal_lem_159 hy.eqv c u', (aux_iff_lem_2107 _).1 (hy'.aux_sym_3123 V u'.aux_decl_90), aux_eq_zero_lem_2150, mul_zero] at aux_sym_3679
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm aux_sym_3679 (sq_nonneg _)))

theorem of_nnreal_lem_37 (hx : AuxStruct273 x) (hy : AuxStruct273 y) (c : ℝ≥0) (hx' : AuxStruct273 (aux_decl_243 W c x)) (hy' : AuxStruct273 (aux_decl_243 W c y))
    (h : Le x y) : Le (aux_decl_243 W c x) (aux_decl_243 W c y) := fun E V hE => by
  obtain ⟨B, hB, ind⟩ := aux_lem_9289 (Γ × Γ) hE.1
  have all : AuxNs2909 (aux_sym_352 (aux_sym_352 E fun ω => (B ω).1) (aux_sym_352 V fun ω => (B ω).2)) :=
    aux_lem_26407 (aux_sym_3104.2 ⟨hE, (hB :), ind.symm⟩ : AuxNs2909 (aux_sym_352 (aux_sym_352 E V) B))
  have aux_sym_864 : AuxNs2909 (aux_sym_352 (aux_sym_352 (fun ω => E ω + V ω) fun ω => (B ω).1 + (B ω).2) (aux_sym_352 V fun ω => (B ω).2)) :=
    all.aux_lem_5600 id
  have hF : AuxStruct273 fun E : aux_sym_1797 → Γ => c • aux_sym_9505 W E := of_nnreal_lem_113 aux_lem_8376 c
  rw [← of_nnreal_lem_227 hx hy c hx' hy' all, ← of_nnreal_lem_227 hx hy c hx' hy' aux_sym_864, aux_eq_lem_4188]
  have fixed := aux_lem_8828 (aux_sym_7863 Γ) (aux_lem_4465 hx hF hy.eqv hF.eqv h (aux_lem_10197.smul c)) _ _ all
  exact congrArg (aux_decl_921 (aux_sym_352 E V)) fixed

end aux_sym_4249.AuxNs4096.AuxNs148
