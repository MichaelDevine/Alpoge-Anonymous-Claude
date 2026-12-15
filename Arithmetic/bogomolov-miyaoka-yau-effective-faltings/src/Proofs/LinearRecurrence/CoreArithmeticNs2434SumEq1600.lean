import Proofs.LinearRecurrence.CoreArithmeticNs2434LinearRecurrenceEq
import Proofs.LinearRecurrence.LinearRecurrenceNs130LinearRecurrenceNs156

noncomputable section

open Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2434
open Genus (CoreArithmeticNs2430)
open LinearRecurrenceNs130 (coeff_tot_deg_le_of_abs_lem MatrixLinearNs1476 shift)

private theorem sum_eq_lem_1600 (pl : CoreArithmeticStruct500) {R : Type} [CommRing R] {g : ℕ} {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs)
    {p : ℕ → R} (hp : IsWittSubspacePropPred52 C p) (k : ℕ) (a : Fin k → R) :
    value_2 p (shift C k a) = p k + ∑ j, a j * p j := by
  obtain ⟨⟨χ, hχ⟩, hf, -⟩ := (pl R g C hC).2 p hp
  have mem : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have hs : shift C k a = ((⟨C.f k, mem k⟩ + ∑ j, a j • ⟨C.f j, mem j⟩ : C.ring) : R⸨X⸩) := by
    rw [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum]
    simp only [LinearRecurrenceNs130.core_arithmetic_mem_lem_12, shift]
  rw [hs, ← hχ, map_add, map_sum]
  simp only [map_smul, smul_eq_mul]
  simp only [hχ, hf]

private theorem linear_recurrence_prop_lem_194 {A : Type} [CommRing A] [Algebra ℂ A] {k d : ℕ} (u : Plane k d) (φ f : A)
    (χ : A →ₐ[ℂ] ℂ) (h : coeff_tot_deg_le_of_abs_lem u.1 φ f = 0) : (u.F (χ φ)).IsRoot (χ f) := by
  have h' := congrArg χ h
  simp only [coeff_tot_deg_le_of_abs_lem, map_add, map_sub, map_sum, map_smul, map_mul, map_pow, map_zero, smul_eq_mul] at h'
  simp only [Plane.F, IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum, eval_mul, mul_assoc]
  exact h'

theorem linear_recurrence_eq_lem_172 : IsLinearRecurrenceEqPred214 := by
  intro e scheme_eq_lem_284 g n k d P S G M a a' hk hg hd hM h_step_hyp_1538 ha ha'
  classical
  let C : P → CoreArithmeticNs2430 ℂ g := fun p => (M p).toCoreArithmeticNs2430
  obtain ⟨w, hw₁, hw₂, h_mem_hyp_2902, hw⟩ := e.val_fld_3800 g k d P S G C a a' hk hg hd (fun p => ⟨(hM p).1.1, (hM p).2⟩)
    (fun j l => h_step_hyp_1538 (Sum.inl (j, l))) ha ha'
  let T : Fin n → P → ℂ := fun i p => value_2 ((M p).val i) (shift (C p) k (a p))
  let Y : Fin n → P → ℂ := fun i p => value_2 ((M p).val i) (shift (C p) (k + 1) (a' p))
  have zmodDef_48 : ∀ i l, (fun p => (M p).val i l) ∈ S := fun i l => h_step_hyp_1538 (Sum.inr (i, l))
  have hT : ∀ i, T i ∈ S := fun i => by
    have : T i = fun p => (M p).val i k + ∑ j, a p j * (M p).val i j := funext fun p =>
      sum_eq_lem_1600 e.points (hM p).1.1 ((hM p).1.2 i) k (a p)
    rw [this]
    have hs : (∑ j : Fin k, (fun p => a p j) * fun p => (M p).val i j) ∈ S :=
      S.sum_mem fun j _ => S.mul_mem (ha j) (zmodDef_48 i j)
    convert S.add_mem (zmodDef_48 i k) hs using 1
    funext p
    simp [Finset.sum_apply]
  have hY : ∀ i, Y i ∈ S := fun i => by
    have : Y i = fun p => (M p).val i (k + 1) + ∑ j, a' p j * (M p).val i j := funext fun p =>
      sum_eq_lem_1600 e.points (hM p).1.1 ((hM p).1.2 i) (k + 1) (a' p)
    rw [this]
    have hs : (∑ j : Fin (k + 1), (fun p => a' p j) * fun p => (M p).val i j) ∈ S :=
      S.sum_mem fun j _ => S.mul_mem (ha' j) (zmodDef_48 i j)
    convert S.add_mem (zmodDef_48 i (k + 1)) hs using 1
    funext p
    simp [Finset.sum_apply]
  let u : P → LinearRecurrenceNs90 k d n := fun p => (w p, fun i => (T i p, Y i p))
  let ev : P → S →+* ℂ := fun p => (Pi.evalRingHom (fun _ : P => ℂ) p).comp S.val.toRingHom
  obtain ⟨Θ, hΘ⟩ := scheme_eq_lem_284 k hk
  let τ : Fin n → S := fun i => MvPolynomial.aeval
    (fun o : Option (CoreArithmeticNs30 k) => o.elim (⟨T i, hT i⟩ : S) fun q => (⟨fun p => (w p).1 q, hw₁ q⟩ : S)) Θ
  have hτ : ∀ i p, (τ i).1 p = MvPolynomial.aeval (fun o : Option (CoreArithmeticNs30 k) => o.elim (T i p) (w p).1) Θ := by
    intro i p
    change ev p (τ i) = _
    dsimp only [τ]
    rw [MvPolynomial.map_aeval, MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom]
    congr 1
    funext o
    cases o <;> rfl
  let θ : S := ⟨_, h_mem_hyp_2902⟩ * ((∏ i, τ i) * ∏ q ∈ Finset.univ.offDiag, ((⟨T q.1, hT q.1⟩ : S) - ⟨T q.2, hT q.2⟩))
  have hθ : ∀ p, θ.1 p = (coeff_le_lem_2 (w p).2).discr * ((∏ i, (τ i).1 p) * ∏ q ∈ Finset.univ.offDiag, (T q.1 p - T q.2 p)) := by
    intro p
    change ev p θ = _
    simp only [θ, map_mul, map_prod, map_sub]
    rfl
  refine ⟨u, θ, τ, hw₁, hw₂, fun i => ⟨hT i, hY i⟩, fun p => ?_⟩
  have h_mvpoly_poly_ne_zero_hyp_6 : (C p).CoreArithmeticModelNs := (hM p).1.1
  obtain ⟨φ, hφ, -⟩ := e.val_fld_2524.log_sum_ne_zero_lem h_mvpoly_poly_ne_zero_hyp_6 hg (a p)
  obtain ⟨f, hf, -⟩ := e.val_fld_2524.log_sum_ne_zero_lem h_mvpoly_poly_ne_zero_hyp_6 (hg.trans k.le_succ) (a' p)
  have matrix_linear_eq_lem_8968 : MatrixLinearNs1476 φ f (w p) := (hw p φ f hφ hf (w p)).2 rfl
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ i, ((w p).F (T i p)).IsRoot (Y i p) := fun i => by
    obtain ⟨⟨χ, hχ⟩, -⟩ := (e.points ℂ g (C p) h_mvpoly_poly_ne_zero_hyp_6).2 _ ((hM p).1.2 i)
    have h := linear_recurrence_prop_lem_194 (w p) φ f χ matrix_linear_eq_lem_8968.2.2.1
    rwa [hχ, hχ, hφ, hf] at h
  have h_step_hyp_58940 : (w p).CoreArithmeticNs3170 ↔ (coeff_le_lem_2 (w p).2).Separable :=
    ⟨fun h => h.2, (e.val_fld_1196 (C p).ring g k d φ f (w p) (e.val_fld_2382.1 g (C p) h_mvpoly_poly_ne_zero_hyp_6) hk matrix_linear_eq_lem_8968).2.1⟩
  have hsep : ∀ i, (τ i).1 p ≠ 0 ↔ ((w p).F (T i p)).Separable := fun i => by
    rw [hτ]
    exact hΘ d (w p) (T i p)
  refine ⟨fun v => ⟨fun core_arithmetic_eq_lem_15176 => ?_, fun core_arithmetic_eq_lem_15176 => ?_⟩, ?_, fun i => ⟨witt_subspace_prop_of_mvpoly_poly_lem_138 i, hsep i⟩⟩
  · obtain ⟨hv₁, hv₂⟩ := core_arithmetic_eq_lem_15176
    refine Prod.ext ((hw p φ f hφ hf v.1).1 (hv₁ φ f hφ hf)) (funext fun i => ?_)
    exact hv₂ i
  · subst core_arithmetic_eq_lem_15176
    exact ⟨fun φ' f' hφ' hf' => (hw p φ' f' hφ' hf' (w p)).2 rfl, fun i => rfl⟩
  · rw [hθ, mul_ne_zero_iff, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff,
      ← LinearRecurrenceNs130.discr_separable_abs_iff_lem, ← h_step_hyp_58940]
    simp only [LinearRecurrenceNs90.CoreArithmeticNs3170, u, Plane.polynomial_rings_mem_of_has_deriv_deriv_lem, Set.mem_univ, true_and, Finset.mem_univ, forall_const,
      Finset.mem_offDiag, sub_ne_zero, hsep]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₁, fun i => ⟨h₂ i, witt_subspace_prop_of_mvpoly_poly_lem_138 i⟩, fun i j hij => by_contra fun h => h₃ (i, j) h hij⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₁, fun i => (h₂ i).1, fun q hq h => hq (h₃ h)⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2434
