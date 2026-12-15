module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2
public import Mathlib.FieldTheory.Fixed

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
namespace CoreArithmeticGroupNs
open Module

variable {g M : ℕ}

theorem matrix_eq_lem_798 (τ : Matrix (Fin g) (Fin g) ℂ) (q q' : Fin g ⊕ Fin g → ℚ) :
    convex_measure_exists_lem_240 τ (q + q') = convex_measure_exists_lem_240 τ q + convex_measure_exists_lem_240 τ q' := by
  simp only [convex_measure_exists_lem_240, ← Matrix.mulVec_add]
  congr 1
  funext j
  simp

def zmodDef_356 (a : CoreArithmeticNs172 g M) : Fin g ⊕ Fin g → ℤ := fun j => ((a j).val : ℤ)

theorem zmod_eq_lem_1152 [NeZero (M ^ 2)] (a : CoreArithmeticNs172 g M) : (fun j => ((zmodDef_356 a j : ℤ) : ZMod (M ^ 2))) = a := by
  funext j
  simp [zmodDef_356]

section Group
variable {E H : Type} [Field E] [Algebra ArtinGaloisStruct462 E] [AddCommGroup H] (Θ : CoreArithmeticNs2220 E H)

theorem artin_galois_eq_lem_6776 (y : E) : Θ.t 0 y = y := by
  have h := Θ.combinatorics_graph_eq_lem_3012 0 0 y
  rw [add_zero] at h
  exact ((Θ.t 0).injective h).symm

theorem core_arithmetic_eq_lem_378 {a b : H} (h : ∀ y, Θ.t a y = Θ.t b y) : a = b := by
  have h0 : ∀ y, Θ.t (a - b) y = y := fun y => by
    have h1 := Θ.combinatorics_graph_eq_lem_3012 b (a - b) y
    rw [add_sub_cancel, h] at h1
    exact ((Θ.t b).injective h1).symm
  exact sub_eq_zero.1 (Θ.faithful _ h0)

end Group

public theorem core_arithmetic_eq_lem_16422 : IsCoreArithmeticEqPred2486 := by
  classical
  intro prop_fld_480 _ h_subset_hyp_122 _ g M hM τ hEven hτ E _ _ x hx Θ Λ G z ev σ w hT hR hz h_exists_hyp_124
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero _ hM.ne'⟩
  have prop_fld_1538 : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hM2 : ((M : ZMod (M ^ 2))) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  obtain ⟨-, h_step_hyp_9872, -, -⟩ := h_subset_hyp_122 g M hM τ hEven hτ E x hx z ev hz
  have hw : CombinatoricsGraphAnalyticNs τ x w ((σ : ℂ →ₐ[ArtinGaloisStruct462] ℂ).comp ev) := (h_step_hyp_9872 σ w).1 h_exists_hyp_124
  obtain ⟨h_step_hyp_122, -, h_step_hyp_14604, -⟩ := h_subset_hyp_122 g M hM τ hEven hτ E x hx w _ hw
  constructor
  · intro hfix
    obtain ⟨a, haG, ha⟩ : ∃ a ∈ G, (σ : ℂ →ₐ[ArtinGaloisStruct462] ℂ).comp ev = ev.comp (Θ.t a : E →ₐ[ArtinGaloisStruct462] E) := by
      obtain ⟨h_step_hyp_48678, h_step_hyp_6498⟩ := prop_fld_480 E (CoreArithmeticNs172 g M) Θ
      obtain ⟨Fg, hFg⟩ := h_step_hyp_48678 G
      have coreArithmeticDef_2274 : Θ.IsArtinGaloisIffPred44 ⊥ (AlgHom.id ArtinGaloisStruct462 E) := fun y => by simp [artin_galois_eq_lem_6776]
      obtain ⟨_, hrank, -⟩ := h_step_hyp_6498 Fg E ⊥ G (AlgHom.id ArtinGaloisStruct462 E) Fg.val bot_le coreArithmeticDef_2274 hFg (fun _ => rfl)
      rw [AddSubgroup.relIndex_bot_left] at hrank
      letI : Algebra Fg ℂ := ((ev : E →+* ℂ).comp (algebraMap Fg E)).toAlgebra
      let ι : E →ₐ[Fg] ℂ := { (ev : E →+* ℂ) with commutes' := fun _ => rfl }
      let ρ : E →ₐ[Fg] ℂ := { ((σ : ℂ →ₐ[ArtinGaloisStruct462] ℂ).comp ev : E →+* ℂ) with
        commutes' := fun c => hfix _ ((hFg _).1 ⟨c, rfl⟩) }
      let tendstoDef_4 : G → (E →ₐ[Fg] E) := fun a => { (Θ.t a : E →+* E) with
        commutes' := fun c => (hFg _).1 ⟨c, rfl⟩ a a.2 }
      by_contra coeff_ne_zero_of_val_lem
      push_neg at coeff_ne_zero_of_val_lem
      let f : Option G → (E →ₐ[Fg] ℂ) := fun o => o.elim ρ fun a => ι.comp (tendstoDef_4 a)
      have key : ∀ a : G, ρ ≠ ι.comp (tendstoDef_4 a) := fun a h => coeff_ne_zero_of_val_lem a a.2 (AlgHom.ext fun y => DFunLike.congr_fun h y)
      have hf : Function.Injective f := by
        rintro (_ | a) (_ | b) h
        · rfl
        · exact absurd h (key b)
        · exact absurd h.symm (key a)
        · congr 1
          exact Subtype.ext (core_arithmetic_eq_lem_378 Θ fun y => (ev : E →+* ℂ).injective (DFunLike.congr_fun h y))
      have hcard := ((linearIndependent_toLinearMap Fg E ℂ).comp f hf).fintype_card_le_finrank
      rw [Module.finrank_linearMap_self, hrank, Fintype.card_option, Nat.card_eq_fintype_card] at hcard
      omega
    have core_arithmetic_eq_lem_15176 := hT.value (zmodDef_356 a) z ev hz
    rw [zmod_eq_lem_1152, ← ha] at core_arithmetic_eq_lem_15176
    obtain ⟨m, hm⟩ := (h_step_hyp_14604 _).1 core_arithmetic_eq_lem_15176
    refine (hR (w - z)).2 ⟨fun j => zmodDef_356 a j + (M : ℤ) ^ 2 * m j, ?_, ?_⟩
    · have e : w - z = convex_measure_exists_lem_240 τ (fun j => (zmodDef_356 a j : ℚ) / M) + convex_measure_exists_lem_240 τ (fun j => (M : ℚ) * m j) := by
        rw [← hm]; abel
      rw [e, ← matrix_eq_lem_798]
      congr 1
      funext j
      simp only [Pi.add_apply]
      push_cast
      field_simp
    · convert haG using 1
      funext j
      simp [zmodDef_356, hM2]
  · intro hΛ y hy
    obtain ⟨n, hn, h_ne_zero_hyp_784⟩ := (hR (w - z)).1 hΛ
    have core_arithmetic_eq_lem_15176 := hT.value n z ev hz
    have hzw : z + convex_measure_exists_lem_240 τ (fun j => (n j : ℚ) / M) = w := by rw [← hn]; abel
    rw [hzw] at core_arithmetic_eq_lem_15176
    have h := DFunLike.congr_fun (h_step_hyp_122 _ core_arithmetic_eq_lem_15176) y
    simp only [AlgHom.comp_apply, AlgHom.coe_coe] at h
    rw [AlgEquiv.coe_algHom, hy _ h_ne_zero_hyp_784] at h
    exact h.symm

end CoreArithmeticGroupNs
end Arithmetic2.AbelianHeights.Dual
