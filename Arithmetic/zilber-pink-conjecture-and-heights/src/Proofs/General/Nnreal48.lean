module

public import Proofs.Topology.TendstoNhdsFilter34
import Proofs.Finset.NnrealFinset20

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096.AuxNs148
open _root_.aux_sym_4249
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
  ⟨fun g E hE => by rw [smul_comm, hx.eqv g E hE], fun E hE => (hx.aux_sym_3123 E hE).smul c⟩

variable [W.IsDense] {x y : (aux_sym_1797 → Γ) → W.M.F}
theorem of_nnreal_lem_227 (hx : AuxStruct273 x) (hy : AuxStruct273 y) (c : ℝ≥0) (hx' : AuxStruct273 (aux_decl_243 W c x))
    (hy' : AuxStruct273 (aux_decl_243 W c y)) {E E' V V' : aux_sym_1797 → Γ} (h : AuxNs2909 (aux_sym_352 (aux_sym_352 E E') (aux_sym_352 V V'))) :
    aux_decl_921 (aux_sym_352 E V) ((x E' ⊞₂ c • aux_sym_9505 W fun ω => E ω + E' ω) ⊞₂
      (y V' ⊞₂ c • aux_sym_9505 W fun ω => V ω + V' ω)) = aux_decl_243 W c x E ⊞₂ aux_decl_243 W c y V := by
  have part : ∀ {A A' : aux_sym_1797 → Γ} {z : (aux_sym_1797 → Γ) → W.M.F}, AuxStruct273 z → AuxNs2909 (aux_sym_352 A A') →
      (fun u => AuxNs3846 u ∧ aux_sym_34 (aux_sym_352 A A') u) (z A' ⊞₂ c • aux_sym_9505 W fun ω => A ω + A' ω) :=
    fun {A A' z} hz u =>
      have t : AuxNs2909 (aux_sym_352 A' fun ω => A ω + A' ω) := u.comp (aux_lem_18682 (aux_sym_7863 Γ).toEquiv)
      ⟨aux_lem_26905 hz (of_nnreal_lem_113 aux_lem_8376 c) t, ((aux_lem_15649 hz.eqv (of_nnreal_lem_113 aux_lem_8376 c).eqv).aux_sym_35 t).mono
        (aux_lem_24822 (fun p : Γ × Γ => (p.2, p.1 + p.2)) _)⟩
  have bound := dist_le_lem_52 h.aux_lem_150 (aux_sym_10186 E E') (aux_sym_10186 V V') (part hx h.aux_decl_90).2
    (part hy h.snd).2 (part hx h.aux_decl_90).1 (eq_of_nnreal_lem_159 hx.eqv c h.aux_decl_90 ▸ hx'.aux_sym_3123 E h.aux_decl_90.aux_decl_90)
  rw [← eq_of_nnreal_lem_159 hx.eqv c h.aux_decl_90, ← eq_of_nnreal_lem_159 hy.eqv c h.snd,
    (aux_iff_lem_2107 _).1 (hy'.aux_sym_3123 V h.snd.aux_decl_90)] at bound
  simpa using bound

theorem of_nnreal_lem_37 (hx : AuxStruct273 x) (hy : AuxStruct273 y) (c : ℝ≥0) (hx' : AuxStruct273 (aux_decl_243 W c x))
    (hy' : AuxStruct273 (aux_decl_243 W c y)) (h : Le x y) : Le (aux_decl_243 W c x) (aux_decl_243 W c y) := fun E V h_step_41553 => by
  have F := of_nnreal_lem_113 aux_lem_8376 (W := W) (Γ := Γ) c
  obtain ⟨B, hB, ind⟩ := aux_lem_9289 (Γ × Γ) h_step_41553.1
  have all : AuxNs2909 (aux_sym_352 (aux_sym_352 E fun ω => (B ω).1) (aux_sym_352 V fun ω => (B ω).2)) :=
    aux_lem_26407 (aux_sym_3104.2 ⟨h_step_41553, hB, ind.symm⟩ : AuxNs2909 (aux_sym_352 (aux_sym_352 E V) B))
  have aux_sym_864 : AuxNs2909 (aux_sym_352 (aux_sym_352 (fun ω => E ω + V ω) fun ω => (B ω).1 + (B ω).2)
    (aux_sym_352 V fun ω => (B ω).2)) := all.aux_lem_5600 id
  have step := aux_lem_8828 (aux_sym_7863 Γ) (aux_lem_4465 hx F hy.eqv F.eqv h (aux_lem_10197.smul c)) _ _ all
  simp only [aux_sym_105, Function.comp_def, aux_sym_7863, AddEquiv.coe_mk, Equiv.coe_fn_mk] at step
  rw [← of_nnreal_lem_227 hx hy c hx' hy' all, ← of_nnreal_lem_227 hx hy c hx' hy' aux_sym_864, aux_eq_lem_4188]
  exact congrArg (aux_decl_921 (aux_sym_352 E V)) step

end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096.AuxNs148
