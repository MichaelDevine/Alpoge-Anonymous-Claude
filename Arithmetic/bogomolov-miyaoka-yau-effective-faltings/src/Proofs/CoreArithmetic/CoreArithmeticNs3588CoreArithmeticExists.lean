import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs3588
open Polynomial

variable {K Ω : Type} [Field K] [Field Ω]

def IsCoreArithmeticExistsPred500 (G : Subring (K × Ω)) : Prop := ∀ b : Ω, ((0 : K), b) ∈ G → b = 0

theorem val_exists_lem_2 (Γ : Subring (K × Ω)) (hΓ : IsCoreArithmeticExistsPred500 Γ) :
    ∃ M, Γ ≤ M ∧ IsCoreArithmeticExistsPred500 M ∧ ∀ G, M ≤ G → IsCoreArithmeticExistsPred500 G → G = M := by
  obtain ⟨M, h_step_hyp_9174, hM⟩ := zorn_le_nonempty₀ {G : Subring (K × Ω) | IsCoreArithmeticExistsPred500 G}
    (fun c hc ch y hy => ⟨sSup c, fun b hb => by
      obtain ⟨G, hG, h⟩ := (Subring.mem_sSup_of_directedOn ⟨y, hy⟩ ch.directedOn).1 hb
      exact hc hG b h, fun G hG => le_sSup hG⟩) Γ hΓ
  exact ⟨M, h_step_hyp_9174, hM.prop, fun G h hG => (hM.eq_of_le hG h).symm⟩

def card_abs_prod_le_lem (M : Subring (K × Ω)) : M →+* K := (RingHom.fst K Ω).comp M.subtype

theorem schemes_curves_eq_of_inj_lem_14 {M : Subring (K × Ω)} (hM : IsCoreArithmeticExistsPred500 M) : Function.Injective (card_abs_prod_le_lem M) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h1 : a.1.1 = 0 := ha
  have m : ((0 : K), a.1.2) ∈ M := by
    have := a.2
    rwa [show a.1 = (0, a.1.2) from Prod.ext h1 rfl] at this
  exact Subtype.ext (Prod.ext h1 (hM _ m))

def matrix_linear_prop_of_mvpoly_poly_lem_2 (M : Subring (K × Ω)) : Subring K := (card_abs_prod_le_lem M).range

def sum_eq_lem_4 {M : Subring (K × Ω)} (hM : IsCoreArithmeticExistsPred500 M) : M ≃+* matrix_linear_prop_of_mvpoly_poly_lem_2 M :=
  RingEquiv.ofBijective (card_abs_prod_le_lem M).rangeRestrict ⟨fun _ _ h => schemes_curves_eq_of_inj_lem_14 hM (congrArg Subtype.val h),
    (card_abs_prod_le_lem M).rangeRestrict_surjective⟩

def polynomial_rings_eq_lem_74 {M : Subring (K × Ω)} (hM : IsCoreArithmeticExistsPred500 M) : matrix_linear_prop_of_mvpoly_poly_lem_2 M →+* Ω :=
  ((RingHom.snd K Ω).comp M.subtype).comp (sum_eq_lem_4 hM).symm.toRingHom

theorem core_arithmetic_mem_lem_390 {M : Subring (K × Ω)} {m : K × Ω} (hm : m ∈ M) : m.1 ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 M := ⟨⟨m, hm⟩, rfl⟩

theorem combinatorics_graph_eq_lem_4398 {M : Subring (K × Ω)} (hM : IsCoreArithmeticExistsPred500 M) {m : K × Ω} (hm : m ∈ M) :
    polynomial_rings_eq_lem_74 hM ⟨m.1, core_arithmetic_mem_lem_390 hm⟩ = m.2 := by
  have : (⟨m.1, core_arithmetic_mem_lem_390 hm⟩ : matrix_linear_prop_of_mvpoly_poly_lem_2 M) = sum_eq_lem_4 hM ⟨m, hm⟩ := rfl
  simp only [polynomial_rings_eq_lem_74, this, RingEquiv.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
    RingEquiv.symm_apply_apply]
  rfl

def IsCoreArithmeticEqZeroPred2 (B : Subring K) (g : B →+* Ω) : Prop :=
  ∀ (y : K) (ω : Ω), (∀ p : B[X], eval₂ B.subtype y p = 0 → eval₂ g ω p = 0) → y ∈ B

theorem core_arithmetic_prop_lem_2984 {M : Subring (K × Ω)} (hM : IsCoreArithmeticExistsPred500 M) (hmax : ∀ G, M ≤ G → IsCoreArithmeticExistsPred500 G → G = M) :
    IsCoreArithmeticEqZeroPred2 (matrix_linear_prop_of_mvpoly_poly_lem_2 M) (polynomial_rings_eq_lem_74 hM) := fun y ω h => by
  let Φ : (matrix_linear_prop_of_mvpoly_poly_lem_2 M)[X] →+* K × Ω := RingHom.prod (eval₂RingHom (matrix_linear_prop_of_mvpoly_poly_lem_2 M).subtype y) (eval₂RingHom (polynomial_rings_eq_lem_74 hM) ω)
  have hle : M ≤ Φ.range := fun m hm => ⟨C ⟨m.1, core_arithmetic_mem_lem_390 hm⟩, by
    simp only [Φ, RingHom.prod_apply, coe_eval₂RingHom, eval₂_C, combinatorics_graph_eq_lem_4398 hM hm]; rfl⟩
  have hf : IsCoreArithmeticExistsPred500 Φ.range := by
    rintro b ⟨p, hp⟩
    have h1 : eval₂ (matrix_linear_prop_of_mvpoly_poly_lem_2 M).subtype y p = 0 := congrArg Prod.fst hp
    have h2 : eval₂ (polynomial_rings_eq_lem_74 hM) ω p = b := congrArg Prod.snd hp
    rw [← h2]
    exact h p h1
  have e := hmax _ hle hf
  have hX : (y, ω) ∈ M := e ▸ ⟨X, by simp [Φ]⟩
  exact core_arithmetic_mem_lem_390 hX

end Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs3588
