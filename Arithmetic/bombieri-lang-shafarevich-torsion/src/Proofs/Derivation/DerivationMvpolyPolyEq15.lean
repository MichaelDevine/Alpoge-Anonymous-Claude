import Proofs.Polynomial.PolyAlgHomEventuallyLe
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationEq
import Proofs.NumberField.NumberFieldMvpolyMatrixDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10004.aux_sym_1358
open MvPolynomial Filter aux_sym_10583 AuxNs aux_sym_10004.AuxNs3998
noncomputable section

theorem eventually_eq_of_ring_hom_finset_lem {K F : Type} [Field K] [Field F] (f : K →+* F) (G : Finset (Germ auxDef_11078 K)) :
    ∀ᶠ n in auxDef_11078, ∃ z : aux_sym_5167.V.AuxStruct13 (Germ auxDef_11078 K) F, ∀ g ∈ G, g ∈ z.A ∧ z.val g = f (aux_sym_5381 g n) := by
  let ψ : MvPolynomial G ℤ →+* ℕ → K := eval₂Hom (Int.castRingHom _) fun g => aux_sym_5381 g.1
  have x : ∀ g : G, ψ (X g) = aux_sym_5381 g.1 := fun g => eval₂Hom_X' _ _ g
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian _ : (RingHom.ker ((aux_sym_7426 K).comp ψ)).FG)
  filter_upwards [(eventually_all_finset s).2 fun P hP => Germ.coe_eq.1 (show (ψ P : Germ auxDef_11078 K) = ((0 : ℕ → K) : Germ auxDef_11078 K)
    from RingHom.mem_ker.1 (hs ▸ Submodule.subset_span hP : P ∈ RingHom.ker ((aux_sym_7426 K).comp ψ)))] with n h
  have le : RingHom.ker ((aux_sym_7426 K).comp ψ) ≤ RingHom.ker (f.comp ((Pi.evalRingHom _ n).comp ψ)) :=
    hs ▸ Submodule.span_le.2 fun P hP => (congrArg f (h P hP)).trans f.map_zero
  obtain ⟨z, hz⟩ := AuxStruct276.aux_lem_593 _ _ fun P h => le h
  refine ⟨z, fun g hg => ?_⟩
  obtain ⟨h1, h2⟩ := hz g (X ⟨g, hg⟩) 1 (by rw [map_one]; exact one_ne_zero) (by
    rw [map_one, mul_one]; exact ((congrArg (aux_sym_7426 K) (x ⟨g, hg⟩)).trans (aux_eq_lem_6385 g)).symm)
  exact ⟨h1, h2.trans (by rw [map_one, div_one]; exact congrArg (fun p : ℕ → K => f (p n)) (x ⟨g, hg⟩))⟩

theorem ring_hom_eventually_eq_lem_2 {K L : Type} [Field K] [Field L] (f : K →+* L) :
    ∃ φ : Germ auxDef_11078 K →+* Germ auxDef_11078 L, ∀ a, ∀ᶠ n in auxDef_11078, aux_sym_5381 (φ a) n = f (aux_sym_5381 a n) :=
  ⟨{ toFun := Germ.map f
     map_one' := congrArg (aux_sym_7426 L) (_root_.funext fun _ => f.map_one)
     map_zero' := congrArg (aux_sym_7426 L) (_root_.funext fun _ => f.map_zero)
     map_mul' := fun a b => Germ.inductionOn₂ a b fun _ _ => congrArg (aux_sym_7426 L) (_root_.funext fun _ => f.map_mul _ _)
     map_add' := fun a b => Germ.inductionOn₂ a b fun _ _ => congrArg (aux_sym_7426 L) (_root_.funext fun _ => f.map_add _ _) },
    fun a => eventually_eq_lem_49 (f := fun n => f (aux_sym_5381 a n)) (congrArg (Germ.map f) (aux_eq_lem_6385 a).symm)⟩

def aux_sym_1602 : aux_sym_7951 aux_sym_7787 1 →ₐ[aux_sym_7787] Polynomial aux_sym_7787 := aeval ![1, Polynomial.X]

theorem eval_eq_lem_57 (G : aux_sym_7951 aux_sym_7787 1) (P : aux_sym_7787) : (aux_sym_1602 G).eval P = eval ![1, P] G :=
  (aeval_eval_eq_of_mvpoly_lem_36 _ P G).trans (congrArg (aeval · G) (_root_.funext fun i => by fin_cases i <;> simp))

theorem mvpoly_eq_lem_11 (G : aux_sym_7951 aux_sym_7787 1) : (aux_sym_1602 G).derivative = aux_sym_1602 (pderiv 1 G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [aux_sym_1602]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    fin_cases i <;> simp [aux_sym_1602] <;> ring

theorem aux_sym_7565 {t : Fin 2 → aux_sym_7787} (h : t 0 ≠ 0) : t = t 0 • ![1, t 1 / t 0] := by
  funext i
  fin_cases i
  · simp
  · simp [mul_div_cancel₀ _ h]

theorem eval_eq_lem_68 {G : aux_sym_7951 aux_sym_7787 1} {e : ℕ} (h : G.IsHomogeneous e) {t : Fin 2 → aux_sym_7787} (h0 : t 0 ≠ 0) :
    eval t G = t 0 ^ e * (aux_sym_1602 G).eval (t 1 / t 0) := by rw [eval_eq_lem_57, ← eval_lem h, ← aux_sym_7565 h0]

theorem aux_ne_zero_lem_433 {G : aux_sym_7951 aux_sym_7787 1} {e : ℕ} (h : G.IsHomogeneous e) (h0 : G ≠ 0) : aux_sym_1602 G ≠ 0 := fun c =>
  mul_ne_zero (X_ne_zero 0) h0 (MvPolynomial.funext fun t => by
    rw [map_mul, eval_X, map_zero]
    by_cases z : t 0 = 0
    · rw [z, zero_mul]
    · rw [eval_eq_lem_68 h z, c, Polynomial.eval_zero, mul_zero, mul_zero])

theorem mvpoly_lem_102 {k : Type} [Field k] {f : Fin 2 → aux_sym_7951 k 2} (h : ∀ i, AuxNs781 (f i)) :
    (aux_sym_7980 f).IsHomogeneous ((f 0).totalDegree - 1 + ((f 1).totalDegree - 1)) :=
  ((h 0).2.pderiv.mul (h 1).2.pderiv).sub (add_comm ((f 1).totalDegree - 1) _ ▸ (h 1).2.pderiv.mul (h 0).2.pderiv)

def Core (m : ℕ → ℕ) (ι : ℕ → Fin 3 → aux_sym_7951 aux_sym_7787 1) : Prop :=
  ∀ (B : Type) [Fintype B] (f : B → Fin 2 → aux_sym_7951 Q 2), (∀ β i, AuxNs781 (f β i)) →
    ∀ᶠ n in auxDef_11078, ∃ S : Finset aux_sym_7787, S.card ≤ 7 * m n ∧ ∀ P, ((aux_sym_1602 (ι n 0)).eval P ≠ 0 → ∃ β,
      eval (fun i => (aux_sym_1602 (ι n i)).eval P) (aux_sym_158 n (aux_sym_7980 (f β))) ≠ 0 ∧
        (Polynomial.X - Polynomial.C P) ^ 2 ∣ aeval (fun i => aux_sym_1602 (ι n i)) (aux_sym_158 n (f β 0 * f β 1))) → P ∈ S

variable (aux_sym_5256 : auxDef_2537) {m : ℕ → ℕ} {ι : ℕ → Fin 3 → aux_sym_7951 aux_sym_7787 1} {q : ℕ → aux_sym_7951 aux_sym_7787 2}
  (hp : ∀ n, aux_sym_7730 (m n) (ι n) (q n)) (hm : Tendsto m auxDef_11078 atTop)
include aux_sym_5256 hp hm

theorem nz {F : aux_sym_7951 Q 2} (h : AuxNs781 F) : ∀ᶠ n in auxDef_11078, aeval (fun i => aux_sym_1602 (ι n i)) (aux_sym_158 n F) ≠ 0 := by
  filter_upwards [eventually_lem_10 h, mvpoly_eventually_eq_lem_6 F, hm.eventually_gt_atTop F.totalDegree] with n h1 h2 h3
  rw [← comp_aeval]
  refine aux_ne_zero_lem_433 (h1.2.aeval _ (hp n).hom.1) fun e => h3.not_ge ?_
  rw [← h2, ← (hp n).hom.2.totalDegree (hp n).prime.ne_zero]
  exact totalDegree_le_of_dvd_of_isDomain (((aux_sym_5256 aux_sym_7787 _ _ _ (hp n)).1 _ h1).1 e) h1.1

end
end aux_sym_10004.aux_sym_1358
