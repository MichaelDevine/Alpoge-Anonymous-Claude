import Proofs.Polynomial.PolyLaurentRingHom3
import Proofs.MvPolynomial.MvpolyPolyLaurentNeZero

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.aux_sym_3661
open AuxNs3968 AuxNs5282
open AuxNs5459 (AuxStruct22)

variable {B Y : Type} [TopologicalSpace Y] {n : ℕ}

def mvpolySubalgebraComplexDef (l : mvpolyPolyComplexDef_9) {U : aux_sym_2191 Y n} (hU : U.mvpolyEvalDef_9) : Subalgebra ℂ (Y → ℂ) where
  carrier := {f | U.AuxNs3221 f}
  mul_mem' hf hg := ((l n Y U hU).2.1 _ _ hf hg).2
  add_mem' hf hg := ((l n Y U hU).2.1 _ _ hf hg).1
  algebraMap_mem' c := (l n Y U hU).2.2.1 _ _ ((l n Y U hU).1 (MvPolynomial.C c)) fun _ _ => MvPolynomial.eval_C c

theorem eval_of_poly_subalgebra_lem {T : aux_sym_2191 Y n} {S : Subalgebra ℂ (B → ℂ)} {q : Y → B} {t : Y → ℂ}
    (hS : ∀ f ∈ S, T.aux_sym_8435 fun z => f (q z)) (ht : T.aux_sym_8435 t) (Q : S[X]) :
    T.aux_sym_8435 fun z => Q.eval₂ (aux_sym_636 S (q z)) (t z) := fun O σ hσ => by
  simp only [eval₂_eq_sum_range, Function.comp_def]
  exact DifferentiableOn.fun_sum fun i _ => (hS _ (Q.coeff i).2 O σ hσ).mul ((ht O σ hσ).pow i)

theorem aux_lem_16772 : auxDef_7213 := by
  intro l e aux_sym_4243 du aux_sym_9569 fb aux_sym_4713 g B _ U C G hg hU hC hc
  have hk : 0 < 2 * g := by omega
  obtain ⟨u, E, Q, N, hu, H⟩ := complex_lem_277 e aux_sym_4243 du hg (mvpolySubalgebraComplexDef l.aux_sym_11016 hU)
    (fun x => ⟨(hC x).1, (hC x).2.1, (hC x).2.2.1⟩) hc
  choose φ f a D aux_sym_7039 ha hE H using H
  have hsum : ∀ x t, ∑ i : Fin (E.natDegree + 1), (E.coeff i).1 x * t ^ (i : ℕ) = E.eval₂ (aux_sym_636 _ x) t := fun x t => by
    rw [eval₂_eq_sum_range, Finset.sum_range]
    rfl
  obtain ⟨T, hT, hp, hY, hB, aux_sym_8036, h_step_54887⟩ := aux_sym_4713 _ _ E.natDegree B U u (fun i => (E.coeff i).1) hk hU hu
    (fun i => (E.coeff i).2) fun x _ => ⟨by
      obtain ⟨t, ht⟩ := hE x
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum x t ▸ ht)
      exact ⟨i, left_ne_zero_of_mul hi⟩, fun t ht => (H x t (hsum x t ▸ ht)).1⟩
  replace H := fun (z : B × ℂ × ℂ) (hz : z ∈ T.Ω) => H z.1 z.2.1 (hsum z.1 z.2.1 ▸ aux_sym_8036 z hz)
  have ht : T.aux_sym_8435 fun z => z.2.1 := by simpa [hp] using ((l.aux_sym_11016 2 _ T hT.2.1).1 (MvPolynomial.X 1)).1
  have hQ := eval_of_poly_subalgebra_lem (S := mvpolySubalgebraComplexDef l.aux_sym_11016 hU) (fun f hf => hB f hf.1) ht
  let h (i : Fin g) (z : B × ℂ × ℂ) : ℂ :=
    (∑ j, (N i j).eval₂ (aux_sym_636 _ z.1) z.2.1 * z.2.2 ^ (j : ℕ)) / (Q i).eval₂ (aux_sym_636 _ z.1) z.2.1
  have hh : ∀ i, T.aux_sym_8435 (h i) := fun i O σ hσ =>
    (DifferentiableOn.fun_sum fun j _ => (hQ (N i j) O σ hσ).mul ((hY.1 O σ hσ).pow j)).mul
      ((hQ (Q i) O σ hσ).inv fun ξ hξ => ((H _ (hσ.2.2 ξ hξ).1).2 i).1)
  refine ⟨T, h, hT, hh, fun x hx M hM => ?_⟩
  have hF := ((aux_sym_9569 0 B _ U T Prod.fst hT).2.2 x hx).1
  obtain ⟨w, hw, hbij⟩ := mvpoly_alg_hom_ne_zero_of_laurent_lem e.fld_1465 e.aux_sym_10183 (e.aux_sym_4016.1 g _ (hC x).1) hk (aux_sym_7039 x).1
    (aux_sym_7039 x).2.1 (hC x).2.2.2 hx (aux_sym_7039 x).2.2.1 hp h_step_54887 fun z hz => (H z hz).1
  refine fb g _ (C x) (φ x) (f x) (a x) (D x) M _ _ w h (hC x).1 (hC x).2.2.2 hk (aux_sym_7039 x).1 (aux_sym_7039 x).2.1 (ha x) hM hF hbij
    ((l.aux_sym_11016 1 _ _ hF).2.2.1 _ _ (hT.aux_lem_3557 l.slice hx hY) fun z hz => (hw z hz).2.symm)
    fun i => ⟨hT.aux_lem_7918 l.slice hx (hh i), fun z hz => ?_⟩
  obtain rfl : z.1 = x := hz.2
  have hz' : (mvpolyAevalDef_37 U T Prod.fst z.1).p z 0 = z.2.1 := by simp [mvpolyAevalDef_37, hp]
  rw [hz', ← ((H z hz.1).2 i).2 (w z) (hw z hz).1, (hw z hz).2]

end aux_sym_5167.aux_sym_7962.aux_sym_3661
