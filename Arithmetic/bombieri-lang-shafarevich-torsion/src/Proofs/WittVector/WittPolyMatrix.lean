module
public import Proofs.WittVector.WittMvpolyPoly2
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.Henselian
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable

public section

namespace aux_sym_5167.aux_sym_6953

open Polynomial

private theorem matrix_eval_of_poly_lem {R : Type*} [CommRing R] [Nontrivial R]
    {c : R[X]} {d : ℕ} (hc : c.Monic) (hd : c.natDegree = d) (aux_sym_6653 : d ≠ 0) {ρ : Fin d → R}
    (aux_sym_5102 : ∀ σ, c.eval (ρ σ) = 0) (h : R[X]) :
    Matrix.vandermonde ρ * polyMatrixDef_5 c d h =
      Matrix.diagonal (fun σ => h.eval (ρ σ)) * Matrix.vandermonde ρ := by
  ext σ j
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply]
  have hc1 : c ≠ 1 := by
    rintro rfl
    exact aux_sym_6653 (by simpa using hd.symm)
  have hlt : (X ^ (j : ℕ) * h %ₘ c).natDegree < d :=
    (natDegree_modByMonic_lt _ hc hc1).trans_eq hd
  have heval : (X ^ (j : ℕ) * h %ₘ c).eval (ρ σ) = ρ σ ^ (j : ℕ) * h.eval (ρ σ) := by
    have := aeval_modByMonic_eq_self_of_root (p := X ^ (j : ℕ) * h) (x := ρ σ)
      (by rw [coe_aeval_eq_eval]; exact aux_sym_5102 σ)
    simpa [coe_aeval_eq_eval] using this
  rw [eval_eq_sum_range' hlt, Finset.sum_range] at heval
  simp only [Matrix.vandermonde_apply, polyMatrixDef_5, polyCoeffDef_13, Matrix.of_apply]
  rw [mul_comm (h.eval _), ← heval]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem eval_prod_eq_of_poly_lem_4 {R : Type*} [CommRing R] [IsDomain R] {c : R[X]} {d : ℕ}
    (hc : c.Monic) (hd : c.natDegree = d) {ρ : Fin d → R} (aux_sym_5102 : ∀ σ, c.eval (ρ σ) = 0)
    (hinj : Function.Injective ρ) (h : R[X]) : aux_sym_9797 c d h = ∏ σ, h.eval (ρ σ) := by
  unfold aux_sym_9797
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · simp
  have key := congrArg Matrix.det (matrix_eval_of_poly_lem hc hd hpos.ne' aux_sym_5102 h)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    mul_comm _ (Matrix.vandermonde ρ).det] at key
  exact mul_left_cancel₀ (Matrix.det_vandermonde_ne_zero_iff.mpr hinj) key

private theorem witt_coeff_eq_zero_of_poly_lem (p : ℕ) [Fact p.Prime] (S : Type) [Field S]
    [CharP S p] [IsAlgClosed S] (d : ℕ) (c : (WittVector p S)[X]) (hc : c.Monic)
    (hd : c.natDegree = d)
    (hsep : (c.map (WittVector.constantCoeff (p := p) (R := S))).Separable) :
    ∃ ρ : Fin d → WittVector p S, (∀ σ, c.eval (ρ σ) = 0) ∧
      Function.Injective (fun σ => (ρ σ).coeff 0) := by
  classical
  set φ : WittVector p S →+* S := WittVector.constantCoeff
  set aux_sym_3044 := c.map φ with hcb
  have h_step_34191 : aux_sym_3044.natDegree = d := by rw [hcb, hc.natDegree_map, hd]
  have hcard : aux_sym_3044.roots.toFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
      h_step_34191]
  let e := aux_sym_3044.roots.toFinset.equivFinOfCardEq hcard
  let r : Fin d → S := fun σ => (e.symm σ : S)
  have hr : ∀ σ, aux_sym_3044.eval (r σ) = 0 := fun σ => by
    have hmem := (e.symm σ).2
    rw [Multiset.mem_toFinset, mem_roots (hc.map φ).ne_zero] at hmem
    exact hmem
  have h_step_54495 : Function.Injective r := fun a b hab => e.symm.injective (Subtype.ext hab)
  have hlift : ∀ σ, ∃ a : WittVector p S, c.eval a = 0 ∧ φ a = r σ := by
    intro σ
    obtain ⟨a₀, ha₀⟩ := WittVector.constantCoeff_surjective p (r σ)
    have aux_sym_398 : φ (c.eval a₀) = aux_sym_3044.eval (r σ) := by
      rw [hcb, eval_map, ← ha₀, eval₂_at_apply]
    have aux_sym_2511 : φ ((derivative c).eval a₀) = (derivative aux_sym_3044).eval (r σ) := by
      rw [hcb, derivative_map, eval_map, ← ha₀, eval₂_at_apply]
    have hI : c.eval a₀ ∈ Ideal.span {(p : WittVector p S)} := by
      rw [← WittVector.ker_constantCoeff, RingHom.mem_ker]
      exact aux_sym_398.trans (hr σ)
    have hunit : IsUnit ((derivative c).eval a₀) := by
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      change φ _ ≠ 0
      rw [aux_sym_2511]
      have := hsep.aeval_derivative_ne_zero (x := r σ) (by rw [coe_aeval_eq_eval]; exact hr σ)
      rwa [coe_aeval_eq_eval] at this
    obtain ⟨a, ha, hsub⟩ := HenselianRing.is_henselian (I := Ideal.span {(p : WittVector p S)})
      c hc a₀ hI (hunit.map _)
    refine ⟨a, ha, ?_⟩
    rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, sub_eq_zero] at hsub
    exact hsub.trans ha₀
  choose ρ hρ h_step_7491 using hlift
  refine ⟨ρ, hρ, fun a b hab => h_step_54495 ?_⟩
  have : φ (ρ a) = φ (ρ b) := hab
  rwa [h_step_7491, h_step_7491] at this

theorem aux_lem_16838 : wittPolyPrimeDef_18 := by
  intro p _ S _ _ _ d c hc hd hsep
  obtain ⟨ρ, aux_sym_5102, hinj⟩ := witt_coeff_eq_zero_of_poly_lem p S d c hc hd hsep
  exact ⟨ρ, aux_sym_5102, hinj, eval_prod_eq_of_poly_lem_4 hc hd aux_sym_5102
    (fun a b hab => hinj (congrArg (fun x => x.coeff 0) hab))⟩

end aux_sym_5167.aux_sym_6953
