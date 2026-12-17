import Proofs.MvPolynomial.MvpolyMatrixComplex96
import Proofs.MvPolynomial.MvpolyIdealComplexLe2
import Proofs.Convex.ConvexMvpolyMatrix10
import Proofs.MvPolynomial.MvpolyPolyMatrixIff11

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxNs674
open aux_sym_6671 aux_sym_4729.K Matrix MvPolynomial aux_sym_6671.aux_sym_7188.K aux_sym_6671.aux_sym_6529.AuxNs5161
open aux_sym_10278 (aux_sym_4509)

theorem aux_eq_lem_10476 {κ : Type} {P : MvPolynomial κ ℂ} {j : ℕ} (h : P.IsHomogeneous j) (t : ℂ) (x : κ → ℂ) : eval (t • x) P = t ^ j * eval x P :=
  W.AuxNs6544.aux_lem_30646 (RingHom.id ℂ) h t x
theorem aux_sym_205 : auxDef_6581 := fun Y κ _ S s d R b n l h => by
  classical
  choose t t0 ta using fun y : S => (h y y.2).2
  obtain ⟨x, hx⟩ : ∃ x : S → κ → ℂ, ∀ y, x y = t y • s y := ⟨_, fun _ => rfl⟩
  have : aux_sym_2733 (aux_sym_4813 b) (Fintype.card κ) 0 := ⟨n⟩
  have : aux_sym_2733 (aux_sym_4813 b) d 0 := ⟨l⟩
  have : ∀ y, aux_sym_8737 ℂ (aux_sym_4813 b) (x y) 0 := fun y => ⟨fun i => hx y ▸ ta y i.1⟩
  have k : aux_sym_7604 (A 1 R) fun p : κ → ℂ => ∀ j : ℕ, j ≤ d → ∀ c : aux_sym_5412 κ d → ℂ, (∀ m, c m ≠ 0 → Finsupp.weight 1 (aux_sym_1403 m) = j) →
      (∀ y, eval (x y) (aux_sym_9551 c) = 0) → eval p (aux_sym_9551 c) = 0 := aux_lem_3209 b
  intro _ p _ p' e H j hj P hP v
  have q := coeff_eq_of_mvpoly_lem_9 (hP.totalDegree_le.trans hj)
  refine q ▸ k () p () p' e (fun j hj c u v => ?_) j hj _ (fun m a => hP a) fun y => ?_
  · have hc : (aux_sym_9551 c).IsHomogeneous j := fun μ a => by
      obtain ⟨m, rfl⟩ : μ ∈ Set.range (aux_sym_1403 : aux_sym_5412 κ d → _) := by_contra fun z => a (coeff_eq_zero_lem_10 c z)
      exact u m (coeff_eq_lem_174 c m ▸ a)
    refine H j hj _ hc fun y hy => ?_
    have := v ⟨y, hy⟩
    rw [hx, aux_eq_lem_10476 hc] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (t0 _))
  · rw [q, hx, aux_eq_lem_10476 hP, v y y.2, mul_zero]

variable {D : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)} {k j : ℕ} {κ : Type} {s : aux_sym_3583 D.n ℝ → κ → ℂ}
theorem eval_of_mvpoly_complex_lem_7 (h : ∀ i, aux_sym_4509 D Γ 1 k (s · i)) {P : MvPolynomial κ ℂ} (hP : P.IsHomogeneous j) : aux_sym_4509 D Γ 1 (k * j) fun y => eval (s y) P := by
  refine aux_iff_lem_1079.2 ⟨?_, fun γ hγ y hy => ?_⟩
  · clear hP
    induction P using MvPolynomial.induction_on with
    | C r => simpa using (show (fun _ => r) ∈ D.aux_sym_4913 from (aux_sym_10665.P.aux_sym_10006 D).algebraMap_mem _)
    | add p q hp hq => simp only [map_add]; exact (aux_sym_10665.P.aux_sym_10006 D).add_mem hp hq
    | mul_X p o hp => simp only [map_mul, eval_X]; exact (aux_sym_10665.P.aux_sym_10006 D).mul_mem hp (aux_iff_lem_1079.1 (h o)).1
  · rw [show s (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_10665.aux_sym_364 D γ) y ^ k • s y from funext fun i => (aux_iff_lem_1079.1 (h i)).2 γ hγ y hy, aux_eq_lem_10476 hP, pow_mul]
theorem aux_sym_10829 (aux_sym_1028 : aux_sym_7188.complexDef_243) {f g : aux_sym_3583 D.n ℝ → ℂ} (h : D.aux_sym_8435 f) (h' : D.aux_sym_8435 g) (e : ∀ y ∈ D.X, f y * g y = 0) :
    (∀ y ∈ D.X, f y = 0) ∨ ∀ y ∈ D.X, g y = 0 := by
  obtain ⟨β, hβ⟩ := (aux_sym_1028 D).1
  obtain ⟨cd, c⟩ := aux_sym_7188.K.ex aux_sym_1028 hβ
  exact c.aux_sym_10829 h h' e
theorem aux_sym_6588 : auxDef_12206 := fun aux_sym_1028 aux_sym_5033 D Γ k κ _ s Δ d R S aux_sym_10903 b n l hd fs aux_sym_9439 ind ap aux_sym_4091 => by
  have H := aux_sym_5033 (W.aux_decl_190 D) (Δ * (k + 1) ^ W.aux_decl_190 D) _ κ D.X s
    (fun j j' P P' a a' e => aux_sym_10829 aux_sym_1028 (eval_of_mvpoly_complex_lem_7 fs a).1.1 (eval_of_mvpoly_complex_lem_7 fs a').1.1 fun y hy => (map_mul _ _ _).symm.trans (e y hy))
    (fun j m P a i => (aux_sym_9439 (k * j) m (fun y i => eval (s y) (P i)) (fun i => eval_of_mvpoly_complex_lem_7 fs (a i)) i).trans (by
      rw [mul_assoc, ← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _))) ind
  intro _ p _ p' e z
  exact H p' fun j hj P hP v => aux_sym_205 _ κ S s d R b n l ap () p () p' e
    (fun j hj P hP v => z j P hP (aux_sym_4091 j hj _ (eval_of_mvpoly_complex_lem_7 fs hP) v)) j (hj.trans hd) P hP fun y hy => v y (aux_sym_10903 hy)

end aux_sym_4729.aux_sym_6445.AuxNs674
