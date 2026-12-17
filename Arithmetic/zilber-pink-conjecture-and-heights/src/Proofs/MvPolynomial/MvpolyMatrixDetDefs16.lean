import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix60
import Proofs.MvPolynomial.MvpolyMatrixDetNeZero13
import Proofs.MvPolynomial.MvpolyMatrixRingHomIff5
import Proofs.Matrix.MatrixDetSubmoduleIff7

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxNs3854
open aux_sym_6671 Matrix MvPolynomial Filter Topology aux_sym_7188.K
open W (aux_decl_190 aux_sym_816 aux_decl_266)
open aux_sym_2962 (complexEventuallyNhdsDef_25)
variable {D : AuxStruct54} {σ κ : Type} {M w r j k d : ℕ} {β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ} {cd : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D) → ℂ} {y : aux_sym_3583 D.n ℝ}
  {u : aux_sym_3583 D.n ℝ → σ → ℂ} {η : aux_sym_3583 D.n ℝ → Fin r → ℂ} {P : MvPolynomial σ ℂ} {f g : aux_sym_3583 D.n ℝ → ℂ}
variable (c : AuxStruct245 D β cd)
include c
omit c in
structure aux_sym_10430 (β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ) (α : aux_sym_5046 D.n ℚ) (q : ℕ) (δ : aux_sym_3583 D.n ℝ → ℂ) : Prop where
  ne : (∀ y ∈ D.X, δ y ≠ 0 ∧ aux_sym_816 α y ∈ D.X) ∧ D.aux_sym_8435 δ ∧ ∀ f, D.aux_sym_8435 f → D.aux_sym_8435 fun x => f (aux_sym_816 α x)
  wr : ∀ s, (∀ j, D.aux_sym_8435 (s · j)) → ∀ y ∈ D.X, W.aux_decl_357 D β (fun x => s (aux_sym_816 α x)) y = δ y * W.aux_decl_357 D β s (aux_sym_816 α y)
  aux_sym_4243 : ∀ M k f, D.AuxStruct153 M k f → D.AuxStruct153 (M * q) k fun y => δ y ^ k * f (aux_sym_816 α y)
variable {α : aux_sym_5046 D.n ℚ} {q : ℕ} {δ : aux_sym_3583 D.n ℝ → ℂ}
theorem aux_decl_212 (ja : aux_sym_7188.auxDef_6107) (a : D.AuxNs199 D α) {N : ℕ} (n : ∀ i k, (α i k).den ∣ N) (p : 0 < N) :
    ∃ δ, aux_sym_10430 β α (N ^ 2 * (aux_sym_9261 D.L ℤ).det.natAbs) δ := by
  obtain ⟨-, h, J, aux_sym_7167, aux_sym_4350, aux_sym_725, aux_sym_5151⟩ := ja D D α N β β a n p c.bs c.bs
  exact ⟨_, ⟨fun y m => ⟨aux_sym_7167 y m, a.2.2.2 y m⟩, aux_sym_4350, fun f h => (aux_sym_725 f h).1⟩, fun s h y m => Eq.trans (congrArg (aux_sym_197 _)
    (funext fun j => funext ((aux_sym_725 _ (h j)).2 y m))) (det_complex_of_matrix_lem_3 (J y) (s (aux_sym_816 α y)) fun j k => aux_decl_266 D (β k) (s · j) (aux_sym_816 α y)),
      fun M k f h => mul_assoc M _ _ ▸ aux_sym_5151 M k f h⟩
omit c in
theorem aux_lem_7358 : 0 < (aux_sym_9261 D.L ℤ).det.natAbs := Int.natAbs_pos.2 fun e => L.det_ne_zero_lem_7 (R := ℝ) D.mem
  ((Int.cast_det (aux_sym_9261 D.L ℤ)).symm.trans (by rw [e, Int.cast_zero]))
theorem of_norm_lem_27 (ja : aux_sym_7188.auxDef_6107) (a : D.AuxNs199 D α) (h : aux_sym_10430 β α q δ) (p : 0 < w) (ho : ∀ i, D.aux_sym_8435 (η · i))
    (im : ∀ y ∈ D.X, ∃ I, W.aux_decl_357 D β (fun x => η x ∘ I) y ≠ 0)
    (b : ∀ M j f, 0 < M → D.AuxStruct153 M (w * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖η y‖ ^ j) :
    aux_sym_9049 D w fun y i => δ y ^ w * η (aux_sym_816 α y) i := ⟨p, fun j f m => by
  obtain ⟨δ', h'⟩ := aux_decl_212 c ja (aux_sym_6529.aux_sym_7990.aux_lem_29732 a) (N := ∏ x : _ × _, (α⁻¹ x.1 x.2).den)
    (fun i k => Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, k))) (Finset.prod_pos fun _ _ => Rat.den_pos _)
  have e : ∀ x, aux_sym_816 α⁻¹ (aux_sym_816 α x) = x := fun x => ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ x)
    ((Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans ((congrArg (Matrix.map · (Rat.castHom ℝ)) (mul_eq_one_comm.1 (aux_sym_6529.aux_sym_7990.aux_decl_695 a))).trans
      (Matrix.map_one _ (map_zero _) (map_one _)))))).trans (one_mulVec x)
  refine (b _ j _ (mul_pos three_pos (mul_pos (Nat.pow_pos (Finset.prod_pos fun _ _ => Rat.den_pos _)) aux_lem_7358))
    (h'.aux_sym_4243 3 _ f m)).imp fun C t y n => ?_
  obtain ⟨I, i⟩ := im y n
  have s := h.wr (fun x => η (aux_sym_816 α⁻¹ x) ∘ I) (fun j => h'.ne.2.2 _ (ho _)) y n
  rw [h'.wr (fun x => η x ∘ I) (fun j => ho _) _ (h.ne.1 y n).2] at s
  simp only [e] at s
  rw [← mul_assoc, right_eq_mul₀ i] at s
  have := mul_le_mul_of_nonneg_left (t _ (h.ne.1 y n).2) (norm_nonneg (δ y ^ (w * j)))
  rw [← norm_mul, ← mul_assoc, ← mul_pow, s, one_pow, one_mul, e, mul_left_comm, pow_mul, norm_pow, ← mul_pow, ← norm_smul] at this
  exact this⟩
theorem aux_sym_6944 (it : aux_sym_2962.auxDef_4442) (h : aux_sym_10430 β α q δ) (m : y ∈ D.X) (fx : aux_sym_816 α y = y) (li : ∀ u a, complexEventuallyNhdsDef_25 D u y → u y ≠ 0 →
      (∀ᶠ x in 𝓝[D.X] y, u (aux_sym_816 α x) = a * u x) → ∀ᶠ x in 𝓝[D.X] y, u x = u y) (a : D.aux_sym_8435 f) (b : D.aux_sym_8435 g) (aux_sym_1305 : f y ≠ 0) (aux_sym_6713 : g y ≠ 0)
    {ρ : ℂ} (e : ∀ x ∈ D.X, f (aux_sym_816 α x) * g x = ρ * (g (aux_sym_816 α x) * f x)) : ∀ x ∈ D.X, f x = f y / g y * g x := by
  have ho := fun f h => (it D f).1.1 h
  have n := (c.aux_decl_22 b y m).eventually_ne aux_sym_6713
  refine (it D f).2.2 (fun x => f y / g y * g x) D.X (fun x p => ⟨p, self_mem_nhdsWithin⟩) isPreconnected_connectedComponentIn
    (fun x p => ⟨ho f a x p, ho _ ((aux_decl_241 D).smul_mem b _) x p⟩) y m ((n.and (li (fun x => f x / g x) ρ ?_ (div_ne_zero aux_sym_1305 aux_sym_6713)
      ((n.and (((c.aux_decl_22 (h.ne.2.2 g b) y m).eventually_ne ((congrArg g fx).trans_ne aux_sym_6713)).and self_mem_nhdsWithin)).mono fun x t => ?_))).mono
        fun x t => (div_eq_iff t.1).1 t.2)
  · obtain ⟨φ, p1, p2⟩ := ho f a y m
    obtain ⟨ψ, aux_sym_1323, aux_sym_1492⟩ := ho g b y m
    exact ⟨_, p1.div aux_sym_1323 ((aux_sym_1492.self_of_nhdsWithin m).symm.trans_ne aux_sym_6713), (p2.and aux_sym_1492).mono fun x t => congrArg₂ (· / ·) t.1 t.2⟩
  · rw [← mul_div_assoc, div_eq_div_iff t.2.1 t.1, e x t.2.2]; ring
end aux_sym_4729.aux_sym_6445.AuxNs3854
