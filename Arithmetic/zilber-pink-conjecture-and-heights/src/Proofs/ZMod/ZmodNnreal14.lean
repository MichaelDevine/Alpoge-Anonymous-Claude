module
public import Proofs.Finset.ExpLogNnreal12
import Proofs.Measure.MeasureFinsetCard2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069

namespace AuxNs1641
variable (L : AuxNs1641)

theorem aux_lem_21396 (j : ℕ) (hj : j < L.N) :
    AuxNs2909 fun ω => ((fun k : Fin L.n => L.X k ω), L.Z ω, L.aux_sym_491 j ω, fun i : Fin 0 => (L.aux_sym_491 i ω, L.aux_sym_1100 i ω)) := by
  have h := L.aux_sym_4795
  let f := AddMonoidHom.mk' (fun x : ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) ×
      ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
      (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀)) =>
      ((x.1, x.2.1, (x.2.2.2 ⟨j, hj⟩).1, fun i : Fin 0 => i.elim0) :
        ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) ×
        ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
        (Fin 0 → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))))
    (fun x y => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => i.elim0))))
  have hf : Function.Surjective f := by
    intro y
    refine ⟨(y.1, y.2.1, 0, Function.update 0 ⟨j, hj⟩ (y.2.2.1, 0)), ?_⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Subsingleton.elim _ _)))
    simp [f]
  have h2 := h.comp (aux_lem_30302 f hf)
  convert h2 using 1
  funext ω
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))

def aux_decl_709 (j : ℕ) (hj : j < L.N) : AuxNs1641 where
  q₀ := L.q₀
  b := L.b
  b₀ := L.b₀
  b₁ := L.b₁
  n := L.n
  N := 0
  aux_sym_8662 := L.aux_sym_8662
  fld_437 := L.fld_437
  fld_2715 := L.fld_2715
  fld_459 := L.fld_459
  X := L.X
  Z := L.Z
  R := L.aux_sym_491 j
  aux_sym_491 := L.aux_sym_491
  aux_sym_1100 := L.aux_sym_1100
  aux_sym_4795 := L.aux_lem_21396 j hj

theorem AuxNs1035.aux_decl_709 {L : AuxNs1641} {c : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {Lp : ℕ} {t : AuxStruct14 g Lp} {G₀ e₀ ε₀ : ℝ}
    (h : L.AuxNs1035 c sc g t G₀ e₀ ε₀) (j : ℕ) (hj : j < L.N) : (L.aux_decl_709 j hj).AuxNs1035 c sc g t G₀ e₀ ε₀ :=
  ⟨h.aux_sym_7415, h.fld_2985, h.n_eq, h.aux_sym_9024, h.card_le, h.aux_sym_6851, h.fld_2973, h.fld_1346, h.aux_sym_1041, h.aux_sym_7128, h.size_le, h.fld_2091,
    h.share, h.fld_2645, h.fld_5, h.log_fld_12, h.fld_440⟩

theorem aux_lem_1620 {k : ℕ} (hk : k < L.n) : AuxNs2909 (L.X k) := by
  have h := L.aux_sym_4795
  let f := (Pi.evalAddMonoidHom (fun k : Fin L.n => ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀)))
    ⟨k, hk⟩).comp (AddMonoidHom.fst _ (ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
      (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))))
  have hf : Function.Surjective f := fun y => ⟨(Pi.single ⟨k, hk⟩ y, 0), by simp [f]⟩
  exact h.comp (aux_lem_30302 f hf)

end AuxNs1641
end aux_sym_9833
