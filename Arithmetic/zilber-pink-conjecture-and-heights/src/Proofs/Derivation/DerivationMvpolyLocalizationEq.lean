import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly23
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix2
import Proofs.Derivation.DerivationMvpolyPolyEq8
import Proofs.Analytic.SubgroupComplexAnalytic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs3786.B

open Filter Topology MvPolynomial
open aux_sym_2662.Z (aux_sym_10665 auxDef_1609)

noncomputable section

theorem mvpoly_aeval_eq_of_derivation_lem_23 {k F κ : Type} [Field k] [Field F] [Algebra k ℂ] [Algebra ℂ F] [Algebra k F]
    [IsScalarTower k ℂ F] [Fintype κ] (D : Derivation ℂ F F) (y : κ → F) (G : MvPolynomial κ k) :
    D (aeval y G) = ∑ j, aeval y (pderiv j G) * D (y j) := by
  classical
  induction G using MvPolynomial.induction_on with
  | C c => simp [IsScalarTower.algebraMap_apply k ℂ F]
  | add p q hp hq => simp [add_mul, Finset.sum_add_distrib, hp, hq]
  | mul_X p i hp =>
    simp only [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib, D.leibniz, hp, smul_eq_mul,
      Finset.mul_sum]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · rw [Finset.sum_eq_single i (fun k _ hk => by simp [pderiv_X_of_ne hk.symm]) (by simp)]
      simp

def aux_decl_984 (s : auxDef_1609) : aux_sym_10665 →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : auxDef_1609 => ℂ) s).comp aux_sym_10665.val

theorem complex_eq_lem_724 (s : auxDef_1609) (f : aux_sym_10665) : aux_decl_984 s f = (f : auxDef_1609 → ℂ) s := rfl

theorem aux_eq_lem_10933 {f g : aux_sym_10665} (h : ∀ s, aux_decl_984 s f = aux_decl_984 s g) : f = g := Subtype.ext (funext h)

theorem aux_ne_zero_lem_830 [IsDomain aux_sym_10665] {f : aux_sym_10665} (s : auxDef_1609) (hs : aux_decl_984 s f ≠ 0) : algebraMap aux_sym_10665 (FractionRing aux_sym_10665) f ≠ 0 :=
  fun h => hs (by rw [(map_eq_zero_iff _ (IsFractionRing.injective aux_sym_10665 (FractionRing aux_sym_10665))).1 h, map_zero])

def complexDef_481 (z : aux_sym_10665) (hz : ∀ s, 0 < ((z : auxDef_1609 → ℂ) s).im) : aux_sym_10665 := ⟨_, (aux_sym_2662.Z.aux_lem_13394 _ z.2 hz).1⟩
def complexDef_64 (z : aux_sym_10665) (hz : ∀ s, 0 < ((z : auxDef_1609 → ℂ) s).im) : aux_sym_10665 := ⟨_, (aux_sym_2662.Z.aux_lem_13394 _ z.2 hz).2.1⟩
def complexDef_377 (z : aux_sym_10665) (hz : ∀ s, 0 < ((z : auxDef_1609 → ℂ) s).im) : aux_sym_10665 := ⟨_, (aux_sym_2662.Z.aux_lem_13394 _ z.2 hz).2.2.1⟩
def complexDef_453 (z : aux_sym_10665) (hz : ∀ s, 0 < ((z : auxDef_1609 → ℂ) s).im) : aux_sym_10665 := ⟨_, (aux_sym_2662.Z.aux_lem_13394 _ z.2 hz).2.2.2.1⟩
def complexDef_195 : aux_sym_10665 := ⟨fun s => ((s : ℝ) : ℂ), ⟨Complex.ofRealCLM, fun t _ => Complex.ofRealCLM.analyticAt t,
  fun t => (Complex.ofRealCLM_apply _).symm⟩⟩

theorem eq_of_complex_lem_534 (z : aux_sym_10665) (hz : ∀ s, 0 < ((z : auxDef_1609 → ℂ) s).im) (s : auxDef_1609) :
    aux_decl_984 s (complexDef_481 z hz) = aux_sym_6470 z s := rfl

theorem localization_alg_hom_eq_of_derivation_lem_2 [IsDomain aux_sym_10665] (aux_sym_1531 : Derivation ℂ (FractionRing aux_sym_10665) (FractionRing aux_sym_10665))
    (hD0 : ∀ f : aux_sym_10665, ∃ g : aux_sym_10665, (g : auxDef_1609 → ℂ) = aux_sym_2662.Z.aux_decl_179 f ∧
      aux_sym_1531 (algebraMap aux_sym_10665 (FractionRing aux_sym_10665) f) = algebraMap aux_sym_10665 (FractionRing aux_sym_10665) g)
    (z : aux_sym_10665) (hz : ∀ s, 0 < ((z : auxDef_1609 → ℂ) s).im) :
    aux_sym_1531 (algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (complexDef_64 z hz)) = aux_sym_1531 (algebraMap aux_sym_10665 _ (complexDef_481 z hz)) *
             (algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (complexDef_64 z hz) ^ 2 - algebraMap aux_sym_10665 _ (complexDef_377 z hz)) ∧
      aux_sym_1531 (algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (complexDef_377 z hz)) = aux_sym_1531 (algebraMap aux_sym_10665 _ (complexDef_481 z hz)) *
        (4 * (algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (complexDef_64 z hz) * algebraMap aux_sym_10665 _ (complexDef_377 z hz) -
          algebraMap aux_sym_10665 _ (complexDef_453 z hz))) ∧
      aux_sym_1531 (algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (complexDef_453 z hz)) = aux_sym_1531 (algebraMap aux_sym_10665 _ (complexDef_481 z hz)) *
        (6 * (algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (complexDef_64 z hz) * algebraMap aux_sym_10665 _ (complexDef_453 z hz) -
          algebraMap aux_sym_10665 _ (complexDef_377 z hz) ^ 2)) := by
  have h5 := (aux_sym_2662.Z.aux_lem_13394 _ z.2 hz).2.2.2.2.1
  obtain ⟨gt, hgt, ht⟩ := hD0 (complexDef_481 z hz)
  obtain ⟨gp, hgp, hp⟩ := hD0 (complexDef_64 z hz)
  obtain ⟨aux_sym_5088, hgq, hq⟩ := hD0 (complexDef_377 z hz)
  obtain ⟨aux_sym_8744, hgr, hr⟩ := hD0 (complexDef_453 z hz)
  rw [ht, hp, hq, hr]
  refine ⟨?_, ?_, ?_⟩
  · have e : gp = gt * (complexDef_64 z hz ^ 2 - complexDef_377 z hz) := aux_eq_lem_10933 fun s => by
      simp only [map_mul, map_sub, map_pow, complex_eq_lem_724]
      rw [congrFun hgp s, congrFun hgt s]
      exact (h5 s).1
    rw [e]; simp only [map_mul, map_sub, map_pow]
  · have e : aux_sym_5088 = gt * (4 * (complexDef_64 z hz * complexDef_377 z hz - complexDef_453 z hz)) := aux_eq_lem_10933 fun s => by
      simp only [map_mul, map_sub, map_ofNat, complex_eq_lem_724]
      rw [congrFun hgq s, congrFun hgt s]
      exact (h5 s).2.1
    rw [e]; simp only [map_mul, map_sub, map_ofNat]
  · have e : aux_sym_8744 = gt * (6 * (complexDef_64 z hz * complexDef_453 z hz - complexDef_377 z hz ^ 2)) := aux_eq_lem_10933 fun s => by
      simp only [map_mul, map_sub, map_ofNat, map_pow, complex_eq_lem_724]
      rw [congrFun hgr s, congrFun hgt s]
      exact (h5 s).2.2.1
    rw [e]; simp only [map_mul, map_sub, map_ofNat, map_pow]

theorem localization_alg_hom_ne_zero_of_complex_lem [IsDomain aux_sym_10665] (z : aux_sym_10665) (hz : ∀ s, 0 < ((z : auxDef_1609 → ℂ) s).im) (s0 : auxDef_1609) :
    algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (complexDef_377 z hz) ^ 3 - algebraMap aux_sym_10665 _ (complexDef_453 z hz) ^ 2 ≠ 0 := by
  rw [← map_pow, ← map_pow, ← map_sub]
  refine aux_ne_zero_lem_830 s0 ?_
  simp only [map_sub, map_pow]
  exact sub_ne_zero.2 ((aux_sym_2662.Z.aux_lem_13394 _ z.2 hz).2.2.2.2.1 s0).2.2.2.1

theorem aux_sym_10451 [IsDomain aux_sym_10665] (z : aux_sym_10665) (hz : ∀ s, 0 < ((z : auxDef_1609 → ℂ) s).im) (s0 : auxDef_1609) (aux_sym_4731 : aux_sym_10665)
    (h_step_14654 : ∀ s, (aux_sym_4731 : auxDef_1609 → ℂ) s = aux_sym_2662.aux_sym_5590 ((z : auxDef_1609 → ℂ) s)) :
    1728 * algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (complexDef_377 z hz) ^ 3 /
      (algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (complexDef_377 z hz) ^ 3 - algebraMap aux_sym_10665 _ (complexDef_453 z hz) ^ 2) =
        algebraMap aux_sym_10665 _ aux_sym_4731 := by
  have hxj : 1728 * complexDef_377 z hz ^ 3 = aux_sym_4731 * (complexDef_377 z hz ^ 3 - complexDef_453 z hz ^ 2) := aux_eq_lem_10933 fun s => by
    simp only [map_mul, map_sub, map_pow, map_ofNat, complex_eq_lem_724, h_step_14654]
    have h4 := ((aux_sym_2662.Z.aux_lem_13394 _ z.2 hz).2.2.2.2.1 s).2.2.2.1
    have h5 := ((aux_sym_2662.Z.aux_lem_13394 _ z.2 hz).2.2.2.2.1 s).2.2.2.2
    simp only [aux_sym_2662.auxDef_2825] at h5
    exact (div_eq_iff (sub_ne_zero.2 h4)).1 h5
  rw [div_eq_iff (localization_alg_hom_ne_zero_of_complex_lem z hz s0)]
  have := congrArg (algebraMap aux_sym_10665 (FractionRing aux_sym_10665)) hxj
  simpa only [map_mul, map_sub, map_pow, map_ofNat] using this

end

end AuxNs3786.B
