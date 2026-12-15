module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Trunc
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

namespace CoreArithmeticNs884
variable (L : CoreArithmeticNs884)

theorem core_arithmetic_eq_lem_16526 (j : ℕ) (hj : j < L.N) :
    MatrixLinearNs1134 fun ω => ((fun k : Fin L.n => L.X k ω), L.Z ω, L.CoreArithmeticNs286 j ω, fun i : Fin 0 => (L.CoreArithmeticNs286 i ω, L.MatrixLinearNs332 i ω)) := by
  have h := L.deriv_norm_eventually_lem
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
  have h2 := h.comp (convex_measure_prop_of_surj_lem_8 f hf)
  convert h2 using 1
  funext ω
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))

def coreArithmeticDef_1430 (j : ℕ) (hj : j < L.N) : CoreArithmeticNs884 where
  q₀ := L.q₀
  b := L.b
  b₀ := L.b₀
  b₁ := L.b₁
  n := L.n
  N := 0
  artin_galois_le_lem_2964 := L.artin_galois_le_lem_2964
  prop_fld_338 := L.prop_fld_338
  prop_fld_2184 := L.prop_fld_2184
  prop_fld_350 := L.prop_fld_350
  X := L.X
  Z := L.Z
  R := L.CoreArithmeticNs286 j
  CoreArithmeticNs286 := L.CoreArithmeticNs286
  MatrixLinearNs332 := L.MatrixLinearNs332
  deriv_norm_eventually_lem := L.core_arithmetic_eq_lem_16526 j hj

theorem MatrixLinearNs364.coreArithmeticDef_1430 {L : CoreArithmeticNs884} {c : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {Lp : ℕ} {t : TowerConstants g Lp} {G₀ e₀ ε₀ : ℝ}
    (h : L.MatrixLinearNs364 c sc g t G₀ e₀ ε₀) (j : ℕ) (hj : j < L.N) : (L.coreArithmeticDef_1430 j hj).MatrixLinearNs364 c sc g t G₀ e₀ ε₀ :=
  ⟨h.exp_eventually_lem_18, h.prop_fld_2394, h.n_eq, h.inj_le_lem_42, h.card_le, h.contNormDef, h.card_le_fld_26, h.card_le_fld_20, h.artin_galois_ne_lem_14, h.prop_fld_1504, h.size_le, h.val_fld_4774,
    h.share, h.card_le_fld_24, h.prop_fld_4, h.log_le_fld_8, h.card_le_fld_4⟩

theorem core_arithmetic_eq_lem_1118 {k : ℕ} (hk : k < L.n) : MatrixLinearNs1134 (L.X k) := by
  have h := L.deriv_norm_eventually_lem
  let f := (Pi.evalAddMonoidHom (fun k : Fin L.n => ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀)))
    ⟨k, hk⟩).comp (AddMonoidHom.fst _ (ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
      (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))))
  have hf : Function.Surjective f := fun y => ⟨(Pi.single ⟨k, hk⟩ y, 0), by simp [f]⟩
  exact h.comp (convex_measure_prop_of_surj_lem_8 f hf)

end CoreArithmeticNs884
end AnalyticZeroFree
