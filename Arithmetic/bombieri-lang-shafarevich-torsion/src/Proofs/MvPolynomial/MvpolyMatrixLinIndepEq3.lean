import Proofs.MvPolynomial.MvpolyMatrixDet94
import Proofs.MvPolynomial.MvpolyPolyMatrixEqZero
import Proofs.MvPolynomial.MvpolyMatrixAlgHom6
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_10004.AuxNs3998.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open AuxNs (aux_sym_7787 aux_sym_7951 AuxNs781)
open aux_sym_10004.AuxNs6173 (AuxStruct101 AuxNs2883 aux_sym_7939)
open scoped Classical
open AuxNs (aux_sym_377 aux_sym_9762)
variable {δ : ℕ} (S : AuxNs274 δ)
def ev (j : ℤ) (A : aux_sym_7951 S.auxDef_206 2) (n : ℕ) : Φ := aeval aux_decl_268 (bind₁ (S.ι n j) (S.aux_decl_411 n A))
theorem aux_lem_6943 (j : ℤ) (c : S.auxDef_206) : aux_sym_7426 Φ (ev S j (C c)) = aux_sym_7426 Φ fun n => algebraMap aux_sym_7787 Φ (aux_sym_5381 (c : Q) n) :=
  Germ.coe_eq.2 ((S.mvpoly_eventually_eq_lem_4 (τ := Fin 3) c).mono fun n h => by rw [ev, h, bind₁_C_right, aeval_C])
def auxDef_114 (j : ℤ) : aux_sym_7951 S.auxDef_206 2 →+* Germ auxDef_11078 Φ := RingHom.mk' ⟨⟨fun A => aux_sym_7426 Φ (ev S j A), (aux_lem_6943 S j 1).trans (Germ.coe_eq.2
    ((eventually_eq_lem_14 (K := aux_sym_7787)).mono fun _ h => (congrArg _ h).trans (map_one _)))⟩, fun A B => Germ.coe_eq.2
      ((S.aux_lem_15618 A B).mono fun n h => by rw [ev, h, map_mul, map_mul]; rfl)⟩
  fun A B => Germ.coe_eq.2 ((S.eventually_eq_of_mvpoly_lem_10 A B).mono fun n h => by rw [ev, h, map_add, map_add]; rfl)
theorem aux_lem_25856 (aux_sym_5256 : auxDef_2537) {f} (hf : S.AuxNs706 f) (u : S.AuxNs4102) (j : ℤ) (d : ℕ) : ∀ᶠ n in auxDef_11078, ∀ G : aux_sym_7951 aux_sym_7787 2, G.IsHomogeneous d →
    aeval aux_decl_268 (bind₁ (S.ι n j) G) = 0 → G = 0 := (aux_sym_7269 S hf u j (d + 1)).mono fun n l G h z => by_contra fun n0 => by
  have := totalDegree_le_of_dvd_of_isDomain (((aux_sym_5256 aux_sym_7787 _ _ _ (S.aux_sym_297 n j)).1 G (AuxNs781.mvpoly_eq_lem_164 h n0).1).1
    (eq_zero_of_aeval_lem_4 (h.aeval _ (S.aux_sym_297 n j).hom.1) z)) n0
  rw [h.totalDegree n0, (S.aux_sym_297 n j).hom.2.totalDegree (S.aux_sym_297 n j).prime.ne_zero] at this
  omega
theorem eventually_sum_eq_zero_of_lin_indep_lem {r : ℕ} {A : Fin r → aux_sym_7951 S.auxDef_206 2} (h : LinearIndependent S.auxDef_206 A) :
    ∀ᶠ n in auxDef_11078, ∀ c : Fin r → aux_sym_7787, ∑ i, C (c i) * S.aux_decl_411 n (A i) = 0 → c = 0 := aux_sym_4951 fun c => by
  by_cases z : ∀ᶠ n in auxDef_11078, ∑ i, C (c n i) * S.aux_decl_411 n (A i) = 0
  swap
  · exact (eventually_lem_17 z).mono fun _ a b => (a b).elim
  suffices ∀ i, aux_sym_7426 aux_sym_7787 (fun n => c n i) = 0 from
    (eventually_all.2 fun i => Germ.coe_eq.1 (this i)).mono fun n a _ => funext a
  refine fun i => by_contra fun n0 => ?_
  obtain ⟨φ, -, f1, f2, -⟩ := mvpoly_coeff_ne_zero_of_ring_hom_lem (σ := Fin 3) (algebraMap S.auxDef_206 Q) n0
  refine f1 (Fintype.linearIndependent_iff.1 h (fun i => φ (aux_sym_7426 aux_sym_7787 fun n => c n i)) (MvPolynomial.ext _ _ fun α => ?_) i)
  have : aux_sym_7426 aux_sym_7787 (∑ i, (fun n => c n i) * aux_sym_5381 (algebraMap S.auxDef_206 Q ((A i).coeff α))) = aux_sym_7426 aux_sym_7787 0 :=
    Germ.coe_eq.2 ((z.and (mvpoly_eventually_eq_lem_5 (τ := Fin 3) (K := aux_sym_7787))).mono fun n a => by
      simpa [coeff_sum, AuxNs274.aux_decl_411, a.2, coeff_map] using congrArg (·.coeff α) a.1)
  simp only [map_sum, map_mul, map_zero, show ∀ a, aux_sym_7426 aux_sym_7787 (aux_sym_5381 a) = a from aux_eq_lem_6385] at this
  simp only [coeff_sum, coeff_smul, smul_eq_mul, ← f2, ← map_sum]
  exact (congrArg φ this).trans φ.map_zero

end aux_sym_10004.AuxNs3998.U
