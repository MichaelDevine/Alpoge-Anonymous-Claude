import Proofs.Matrix.MatrixLinearMapSubalgebra
import Proofs.MvPolynomial.MvpolyMatrixFinrank20
import Proofs.MvPolynomial.MvpolyMatrixTraceLe2

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.N
open Matrix Complex Filter Topology Metric MvPolynomial aux_sym_6671 aux_sym_6671.N aux_sym_6671.N.MatrixDetNs5 AuxNs6218
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5591 mvpolyComplexDistDef_12 aux_sym_345)
open aux_sym_9078.AuxNs20 (aux_sym_8398)
open aux_sym_9078.AuxNs20.aux_sym_1701 (aux_sym_8258)
open aux_sym_6671.N.AuxNs1064 (mvpolySubalgebraComplexDef_4)
open aux_sym_6671.N.MatrixDetNs35 (aux_sym_260 aux_sym_231)
open aux_sym_2832.N (aux_sym_10990)
variable {g r : ℕ} {B : AuxNs6218 g} {α β : Type}

abbrev aux_sym_6119 (B : AuxNs6218 g) (r : ℕ) := ((aux_sym_6975 (g + r) × aux_sym_6975 (g + r)) × aux_sym_6975 (g + r) × aux_sym_6975 (g + r)) ⊕ Fin B.E.n × Fin B.E.n
def aux_sym_10539 {R : Type} (d : aux_sym_6119 B r → R) : aux_sym_5046 B.E.n R := of fun i j => d (.inr (i, j))
def aux_sym_9784 (μ : ℕ × ℕ) (d : aux_sym_6119 B r → ℂ) (T : aux_sym_3628 (g + r)) : Prop :=
  aux_sym_2832.aux_sym_5170 (aux_sym_10990 fun e => d (.inl e)) T ≤ μ.1 ∧ aux_sym_2832.aux_sym_10299 (aux_sym_10990 fun e => d (.inl e)) T ≤ μ.2
def aux_sym_3505 (μ : ℕ × ℕ) (d : aux_sym_6119 B r → ℂ) (x : B.P r) : Prop := aux_sym_9784 μ d x.1 ∧ B.E.AuxNs5301 (aux_sym_10539 d) (B.aux_decl_311 x)
def aux_decl_1005 (l : B.L r) (x : B.P r) : ℕ × ℕ := (aux_sym_2832.aux_sym_5170 (aux_sym_2832.aux_sym_13 l.1) x.1, aux_sym_2832.aux_sym_10299 (aux_sym_2832.aux_sym_13 l.1) x.1)
structure AuxStruct249 (l : B.L r) (Y : ℝ) (v : aux_sym_6119 B r → ℤ) : Prop where
  aux_sym_2926 : ∀ e, |(v e : ℝ)| ≤ Y
  sp : (aux_sym_10990 fun e => (v (.inl e) : ℂ)) = aux_sym_2832.aux_sym_13 l.1
  du : ∃ L : aux_sym_6975 (g + r) × aux_sym_6975 (g + r) → AuxNs196 (g + r) ℤ, (∀ k i j, |(L k i j : ℝ)| ≤ Y) ∧
    ∀ W, W ∈ aux_sym_2832.aux_sym_13 l.1 ↔ ∀ k, (aux_sym_2832.toC (aux_sym_345 (L k)) * W).trace = 0
  pj : ∃ N, B.E.AuxNs244 l.2 N (aux_sym_10539 v)
theorem aux_iff_lem_1993 (a : AuxStruct182) (b : AuxStruct44) {l : B.L r} {Y v} (h : AuxStruct249 l Y v) {p x : B.P r} (hp : aux_sym_7570 l p) (hx : x ∈ B.X r) :
    aux_sym_3505 (aux_decl_1005 l p) (fun e => v e) x ↔ aux_sym_7570 l x := by
  obtain ⟨N, pj⟩ := h.pj
  refine and_congr (by rw [aux_sym_9784, h.sp]; exact (((a.l.fld_315 g r).1 _ _ hp.1).1 _ hx.1).symm)
    (((b.aux_sym_10256 _ _ _ (aux_sym_8411.aux_lem_13982 hp.2)).2.2.2.2.2.2.2.2 N _ pj _ (aux_lem_4089 hx)).trans ⟨fun u => ?_, aux_sym_8411.aux_lem_13982⟩)
  exact ((b.aux_sym_9088 _ _ _).1 hp.2).1 _ (aux_sym_8411.aux_lem_26489 b.aux_sym_10256 b.aux_sym_5791 hp.2 u)

abbrev AuxStruct153 (α β : Type) (δ : ℕ) := {f : β → MvPolynomial α ℂ // ∀ k, ∃ e ≤ δ, (f k).IsHomogeneous e}
variable (Θ : B.P r → α → ℂ) {δ : ℕ}
def aux_sym_10496 (c : ℝ) (f : AuxStruct153 α β δ) (Y : ℝ) (p : B.P r) (l : B.L r) : Prop :=
  (∀ k, eval (Θ p) (f.1 k) = 0) ∧ aux_sym_2832.auxDef_12497 c p.1 ∧ aux_sym_7570 l p ∧ ∃ v, AuxStruct249 l Y v
def AuxNs451 (f : AuxStruct153 α β δ) (p : B.P r) (l : B.L r) : Prop := ∃ (Y : ℝ) (v : aux_sym_6119 B r → ℤ) (p' : B.P r) (x : ℂ → B.P r) (d : ℂ → aux_sym_6119 B r → ℂ),
  AuxStruct249 l Y v ∧ aux_sym_7570 l p' ∧ AuxNs4853 x ∧ x 0 = p ∧ aux_sym_9078.aux_sym_8435 d ∧ (d 0 = fun e => (v e : ℂ)) ∧ mvpolyComplexDistDef_12 1 d ∧
    ∀ t ∈ ball (0 : ℂ) 1, (∀ k, eval (Θ (x t)) (f.1 k) = 0) ∧ aux_sym_3505 (aux_decl_1005 l p') (d t) (x t)
variable {Θ}
theorem eval_iff_of_complex_lem_3 (f : AuxStruct153 α β δ) {x y : α → ℂ} (h : aux_sym_5591 x y) : (∀ k, eval x (f.1 k) = 0) ↔ ∀ k, eval y (f.1 k) = 0 := by
  obtain ⟨s, s0, rfl⟩ := h
  refine forall_congr' fun k => ?_
  obtain ⟨e, -, u⟩ := f.2 k
  rw [AuxNs1064.hom u, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]
theorem aux_lem_9174 {D : AuxStruct54} {u v G G' : aux_sym_5046 D.n ℂ} (a : AuxNs120 D G) (a' : AuxNs120 D G') (e : G' = u * G) (c : u * v = v * u) :
    aux_sym_260 G' * v * G' = aux_sym_260 G * v * G := by
  refine eq_of_det_lem_39 a'.1.ne_zero ?_
  rw [← mul_assoc, ← mul_assoc, aux_sym_231 a', one_mul, e, mul_assoc u, ← mul_assoc G, ← mul_assoc G, aux_sym_231 a, one_mul, ← mul_assoc,
    ← mul_assoc, c]
theorem subring_complex_mem_lem {D : AuxStruct54} {x : aux_sym_3583 D.n ℂ} (h : aux_sym_1421 x) (i j : Fin D.n) : ad D.L ℂ x i j ∈ (⊥ : Subring ℂ) := by
  simp only [aux_sym_6671.ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
  exact sum_mem fun k _ => mul_mem (h k) (intCast_mem _ _)

theorem aux_sym_4531 {K : ℕ} {κ : Type} {Λ : (Fin K → ℂ) →ₗ[ℂ] aux_sym_3628 (g + r)} {Z : (Fin K → ℂ) →ₗ[ℂ] aux_sym_3583 B.E.n ℂ} {A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ}
    (z : (∀ ζ, aux_sym_1421 ζ → ∀ a b, Λ ζ a b ∈ (⊥ : Subring ℂ)) ∧ complexDef_271 Z ∧ complexDef_271 A) {c : ℝ} (hc : 0 ≤ c) : ∃ c' : ℝ, 1 ≤ c' ∧
    ∀ (l : B.L r) Y v, 1 ≤ Y → AuxStruct249 l Y v → ∃ A' : (Fin K → ℂ) →ₗ[ℂ] ((aux_sym_6975 (g + r) × aux_sym_6975 (g + r)) ⊕ aux_sym_2832.AuxNs119 B.E.n) ⊕ κ → ℂ, complexDef_271 A' ∧
      (∀ s, A' s = 0 → aux_sym_8258 (Λ s) ∈ aux_sym_2832.aux_sym_13 l.1 ∧ Commute (aux_sym_10539 fun e => (v e : ℂ)) (ad B.E.L ℂ (Z s)) ∧ A s = 0) ∧
      ∀ ζ, ∀ W ∈ aux_sym_2832.aux_sym_13 l.1, ∀ w, (∀ i j, ‖aux_sym_8258 (Λ ζ) i j - W i j‖ ≤ c) → Commute (aux_sym_10539 fun e => (v e : ℂ)) (ad B.E.L ℂ w) →
        ‖Z ζ + w‖ ≤ c → (∀ k, ‖A ζ k‖ ≤ c) → ∀ k, ‖A' ζ k‖ ≤ c' * Y := by
  obtain ⟨b, aux_sym_3389, hb⟩ := AuxNs1064.aux_sym_3044 (D := B.E)
  obtain ⟨m, m0, hm⟩ : ∃ m : ℝ, 0 ≤ m ∧ m = (g + r : ℕ) + (g + r : ℕ) := ⟨_, by positivity, rfl⟩
  have p1 : 0 ≤ m * m * c := by positivity
  have p2 : 0 ≤ b * c := by positivity
  refine ⟨m * m * c + b * c + c + 1, by linarith, fun l Y v y h => ?_⟩
  obtain ⟨L, l1, aux_sym_1247⟩ := h.du
  have aux_sym_9435 : ‖(fun i j => (v (.inr (i, j)) : ℂ) : aux_sym_6047 B.E.n)‖ ≤ Y := (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => (Complex.norm_intCast _).trans_le (h.aux_sym_2926 _)
  replace hb : ∀ w i j, ‖(ad B.E.L ℂ w * (aux_sym_10539 fun e => (v e : ℂ)) - (aux_sym_10539 fun e => (v e : ℂ)) * ad B.E.L ℂ w) i j‖ ≤ _ := fun w => hb w _
  have aux_sym_5670 : ∀ i j, (aux_sym_10539 fun e => (v e : ℂ)) i j ∈ (⊥ : Subring ℂ) := fun _ _ => intCast_mem _ _
  generalize (aux_sym_10539 fun e => (v e : ℂ)) = V at *
  refine ⟨aux_decl_561 (aux_decl_561 (LinearMap.pi fun k => traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ (aux_sym_2832.toC (aux_sym_345 (L k))) ∘ₗ aux_sym_8258 ∘ₗ Λ)
    (auxDef_10998 ∘ₗ (LinearMap.mulRight ℂ V - LinearMap.mulLeft ℂ V) ∘ₗ aux_sym_8411.aux_sym_5248 B.E.L ℂ ∘ₗ Z)) A, fun ζ u => ?_, fun s u =>
      ⟨(aux_sym_1247 _).2 fun k => congrFun u (.inl (.inl k)), (sub_eq_zero.1 (Matrix.ext fun i j => congrFun u (.inl (.inr (i, j))))).symm,
        funext fun k => congrFun u (.inr k)⟩, fun ζ W aux_sym_3055 w aux_sym_2416 aux_sym_9490 aux_sym_4648 h_step_39768 => ?_⟩
  · rintro ((k | ⟨i, j⟩) | k)
    · exact (aux_sym_2832.N.trace_complex_eq_lem_7 (L k) (Λ ζ)).subst (motive := (· ∈ (⊥ : Subring ℂ)))
        (sum_mem fun e _ => mul_mem (intCast_mem _ _) (z.1 ζ u _ _))
    · exact sub_mem (sum_mem (t := Finset.univ) fun e _ => mul_mem (subring_complex_mem_lem (z.2.1 ζ u) i e) (aux_sym_5670 e j))
        (sum_mem (t := Finset.univ) fun e _ => mul_mem (aux_sym_5670 i e) (subring_complex_mem_lem (z.2.1 ζ u) e j))
    · exact z.2.2 ζ u k
  · rintro ((k | ⟨i, j⟩) | k)
    · have := aux_sym_2832.N.aux_lem_12023 (Y := aux_sym_8258 (Λ ζ) - W) (l1 k) aux_sym_2416
      rw [Matrix.mul_sub, trace_sub, (aux_sym_1247 W).1 aux_sym_3055 k, sub_zero, ← hm] at this
      exact this.trans (by nlinarith)
    · have := (hb (Z ζ + w) i j).trans (mul_le_mul (mul_le_mul_of_nonneg_left aux_sym_4648 aux_sym_3389) aux_sym_9435 (norm_nonneg _) p2)
      rw [aux_sym_8411.aux_sym_5935, add_mul, mul_add, aux_sym_9490.eq, add_sub_add_right_eq_sub] at this
      exact this.trans (by nlinarith)
    · exact (h_step_39768 k).trans (by nlinarith)

section
variable {K : ℕ} {κ : Type} {X : (Fin K → ℂ) → B.P r} {Λ z₀ G Z} {A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ} {aux_sym_10149 𝔉 c F}
  (h : complex_aux_3 Θ X Λ z₀ G Z A aux_sym_10149 𝔉 c F) (μ : ℕ × ℕ)
def aux_sym_491 (_ : complex_aux_3 Θ X Λ z₀ G Z A aux_sym_10149 𝔉 c F) (μ : ℕ × ℕ) (d : aux_sym_6119 B r → ℂ) (ζ : Fin K → ℂ) : Prop :=
  (aux_sym_9784 μ d (Λ ζ) ∧ B.E.AuxNs5301 (aux_sym_260 (G ζ) * aux_sym_10539 d * G ζ) z₀) ∧ aux_sym_10149 ζ
theorem aux_lem_31297 (a : AuxStruct182) : AuxNs217 (mvpolySubalgebraComplexDef_4 (aux_sym_6119 B r ⊕ Fin K)) fun x => aux_sym_491 h μ (fun e => x (.inl e)) fun j => x (.inr j) := by
  obtain ⟨L, _, R, hR⟩ := aux_sym_2832.N.aux_decl_135 a.k (g + r) μ.1 μ.2 (aux_sym_6975 (g + r) × aux_sym_6975 (g + r))
  have p : aux_sym_9621 (mvpolySubalgebraComplexDef_4 (aux_sym_6119 B r ⊕ Fin K)) fun x j => x (.inr j) := fun j => aux_mem_lem_1990 (Sum.inr j)
  obtain ⟨p1, p2⟩ := h.pm _ _ p
  have aux_sym_838 : aux_sym_5904 (mvpolySubalgebraComplexDef_4 (aux_sym_6119 B r ⊕ Fin K)) fun x => aux_sym_10539 fun e => x (.inl e) := fun i j => aux_mem_lem_1990 (Sum.inl (Sum.inr (i, j)))
  have aux_sym_2364 : aux_sym_9621 (mvpolySubalgebraComplexDef_4 (aux_sym_6119 B r ⊕ Fin K)) fun x => Sum.elim (fun e => x (.inl (.inl e))) (aux_sym_2832.aux_sym_261 (Λ fun j => x (.inr j))) := by
    rintro (e | e)
    exacts [aux_mem_lem_1990 (Sum.inl (Sum.inl e)), of_linear_map_complex_lem_3 p (auxDef_10998 ∘ₗ Λ) e]
  have aux_sym_7726 : AuxNs217 (mvpolySubalgebraComplexDef_4 (aux_sym_6119 B r ⊕ Fin K)) fun x => aux_sym_9784 μ (fun e => x (.inl e)) (Λ fun j => x (.inr j)) :=
    ⟨L, inferInstance, fun x l => eval (Sum.elim (fun e => x (.inl (.inl e))) (aux_sym_2832.aux_sym_261 (Λ fun j => x (.inr j)))) (R l),
      fun l => eval_mem_of_mvpoly_complex_lem_2 aux_sym_2364 (R l), fun x => (hR _ _).1.symm⟩
  exact (aux_sym_7726.aux_decl_400 (of_complex_lem_680 (((of_complex_lem_37 p1).mul aux_sym_838).mul p1) z₀)).aux_decl_400 p2
variable {μ}
theorem aux_iff_lem_953 (b : AuxStruct44) {ζ d} (t : complexDef_122 B.E (G ζ) z₀ (B.aux_decl_311 (X ζ))) : aux_sym_491 h μ d ζ ↔ aux_sym_3505 μ d (X ζ) ∧ aux_sym_10149 ζ := by
  rw [aux_sym_491, aux_sym_3505, h.fst, (((b.aut _).2.2 _ h.mem).2.2.2 _ _ (h.aut ζ) t).2.2, inv_eq_right_inv (aux_sym_231 (h.aut ζ))]
theorem aux_lem_14232 (a : AuxStruct182) {l : B.L r} {Y v p} (aux_sym_6589 : AuxStruct249 l Y v) (hp : aux_sym_7570 l p) {ζ t} (e1 : aux_sym_8258 (Λ t) ∈ aux_sym_2832.aux_sym_13 l.1)
    (e2 : Commute (aux_sym_10539 fun e => (v e : ℂ)) (ad B.E.L ℂ (Z t))) (aux_sym_7858 : A t = 0) (u : aux_sym_491 h μ (fun e => v e) ζ) :
    aux_sym_491 h μ (fun e => v e) (ζ + t) := by
  obtain ⟨aux_sym_755, aux_sym_6595⟩ := ((a.l.fld_315 g r).1 _ _ hp.1).2.1 (Λ ζ) (Λ t) e1
  rw [aux_sym_491, aux_lem_9174 (h.aut ζ) (h.aut _) (h.add ζ t aux_sym_7858).1
    (((Commute.one_right _).add_right e2).add_right ((e2.pow_right 2).smul_right _)).eq.symm, aux_sym_9784, aux_sym_6589.sp, map_add, aux_sym_755, aux_sym_6595, ← aux_sym_6589.sp]
  exact ⟨u.1, (h.add ζ t aux_sym_7858).2 u.2⟩
theorem aux_sym_81 (b : AuxStruct44) {l : B.L r} {Y v p'} (aux_sym_6589 : AuxStruct249 l Y v) (hp' : aux_sym_7570 l p') (f : AuxStruct153 α β δ) {p} (hp : p ∈ 𝔉)
    (k : aux_sym_9078.AuxNs20.Germ (fun d ζ => (∀ k, eval (F (aux_sym_8398 ζ)) (f.1 k) = 0) ∧ aux_sym_491 h (aux_decl_1005 l p') d ζ) v p) : AuxNs451 Θ f (X p) l := by
  obtain ⟨d, ζ, h1, h2, rfl, h4, h5, aux_sym_10106, h7⟩ := k
  choose H H0 hH using h7
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := h.aux_sym_8474 ζ h2 hp
  obtain ⟨ρ, r1, r2⟩ := AuxNs1064.aux_lem_27236 (aux_sym_8407.eventually_analyticAt.and (h1.eventually_analyticAt.and (aux_sym_6691.and
    (aux_sym_10106.and (eventually_all.2 fun e => eventually_all.2 (hH e))))))
  have o := AuxNs1064.aux_sym_5811 (f := fun s => aux_decl_368 (X (ζ s))) fun t ht => (r1 t ht).1
  refine ⟨Y, v, p', fun t => X (ζ (ρ * t)), fun t => d (ρ * t), aux_sym_6589, hp', ⟨⟨fun i => o (.inl i), fun t ht => (r1 t ht).2.2.1.1.1⟩,
      fun i => o (.inr i), fun t ht => (r1 t ht).2.2.1.1.2, by_contra fun n => h5 (r2 (fun s => ζ s = ζ 0) fun t ht =>
        (r1 t ht).2.2.1.2.2.2 (r1 t ht).2.2.2.1.2.2 (by_contra fun m => n ⟨t, ht, by simpa only [mul_zero] using m⟩))⟩,
    by simp only [mul_zero], AuxNs1064.aux_sym_5811 (f := d) fun t ht => (r1 t ht).2.1, by simp only [mul_zero, h4],
    fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩, fun t ht => ⟨(eval_iff_of_complex_lem_3 f (r1 t ht).2.2.1.2.2.1).1 (r1 t ht).2.2.2.1.1,
      ((aux_iff_lem_953 h b (r1 t ht).2.2.1.2.1).1 (r1 t ht).2.2.2.1.2).1⟩⟩
  refine (congrArg (eval · _) (funext fun i => ?_)).trans ((r1 t ht).2.2.2.2 (j 0) (j 1))
  fin_cases i <;> rfl
end

theorem aux_sym_4293 (a : AuxStruct182) (b : AuxStruct44) [Fintype α] [Fintype β] {𝔊} (h : aux_sym_1681 Θ 𝔊) {c₁ ε : ℝ} (hc : 0 < c₁) (hε : 0 < ε) (μ : ℕ × ℕ) :
    AuxNs5826 ε (aux_sym_10496 (β := β) (δ := δ) Θ c₁) (AuxNs451 Θ) {q | q.1 ∈ 𝔊 ∧ aux_decl_1005 q.2 q.1 = μ} := by
  classical
  obtain ⟨K, κ, _, X, Λ, z₀, G, Z, A, aux_sym_10149, 𝔉, c, F, h, s⟩ := h
  obtain ⟨C₁, aux_sym_10648⟩ := (a.l.fld_315 g r).2 c₁ hc
  obtain ⟨C, hC⟩ := complex_lem_131 a.G.aux_sym_4283 δ (((aux_sym_6975 (g + r) × aux_sym_6975 (g + r)) ⊕ aux_sym_2832.AuxNs119 B.E.n) ⊕ κ) β (fun ζ m => (h.box ζ m).1) h.aux_sym_5420
    (aux_lem_31297 h μ a) hε
  obtain ⟨x₁, x1⟩ := Finite.exists_le fun e : Fin K × aux_sym_6975 (g + r) × aux_sym_6975 (g + r) => ‖aux_sym_8258 (Λ (Pi.single e.1 1)) e.2.1 e.2.2 - 0‖
  obtain ⟨x₂, aux_sym_9368⟩ := Finite.exists_le fun j : Fin K => ‖Z (Pi.single j 1) + 0‖
  obtain ⟨x₃, aux_sym_9616⟩ := Finite.exists_le fun e : Fin K × κ => ‖A (Pi.single e.1 1) e.2‖
  obtain ⟨c₂, c0⟩ := Finite.exists_le ![0, c, C₁, x₁, x₂, x₃]
  obtain ⟨c', aux_sym_10046, aux_sym_6762⟩ := aux_sym_4531 h.int (c0 0)
  refine ⟨C * c' ^ ε, fun f Y S l y hS hcard => ?_⟩
  obtain ⟨S', hS', rfl⟩ := (Finset.subset_set_image_iff (s := 𝔉) (f := X)).1 fun p hp => s (hS p hp).1.1
  replace hS := fun ζ (m : ζ ∈ S') => hS _ (Finset.mem_image_of_mem _ m)
  have rk : ∀ ζ ∈ S', aux_decl_1005 (l (X ζ)) (X ζ) = μ := fun ζ m => (hS ζ m).1.2
  choose! v aux_sym_6589 using fun ζ m => (hS ζ m).2.2.2.2
  have y' : Y ≤ c' * Y := le_mul_of_one_le_left (by linarith) aux_sym_10046
  have aux_sym_2072 := fun ζ (m : ζ ∈ S') => (h.aux_sym_8474 (fun _ => ζ) analyticAt_const (hS' m)).2.self_of_nhds
  have ad : ∀ p' ∈ S', ∀ p ∈ S', aux_sym_3505 μ (fun e => v p' e) (X p) ↔ aux_sym_7570 (l (X p')) (X p) := fun p' m' p m => by
    rw [← rk p' m']
    exact aux_iff_lem_1993 a b (aux_sym_6589 p' m') (hS p' m').2.2.2.1 (aux_sym_2072 p m).1
  obtain ⟨p, hp, p', hp', k⟩ := hC (c' * Y) S' v f.1 (y.trans y')
    (fun k => (f.2 k).elim fun e u => u.2.totalDegree_le.trans u.1)
    (fun p m => ⟨hS' m, (eval_iff_of_complex_lem_3 f (aux_sym_2072 p m).2.2.1).2 (hS p m).2.1, (aux_iff_lem_953 h b (aux_sym_2072 p m).2.1).2 ⟨(ad p m p m).2 (hS p m).2.2.2.1,
      (h.box p (hS' m)).2.2.2⟩, fun e => ((aux_sym_6589 p m).aux_sym_2926 e).trans y'⟩)
    (fun p' m' => by
      obtain ⟨A', a1, a2, a3⟩ := aux_sym_6762 _ Y _ y (aux_sym_6589 p' m')
      refine ⟨A', a1, fun j => a3 _ 0 (zero_mem _) 0 (fun i i' => (x1 (j, i, i')).trans (c0 3))
        (by rw [aux_sym_8411.aux_eq_zero_lem_300]; exact Commute.zero_right _) ((aux_sym_9368 j).trans (c0 4)) fun k => (aux_sym_9616 (j, k)).trans (c0 5),
        fun t ζ e => aux_lem_14232 h a (aux_sym_6589 p' m') (hS p' m').2.2.2.1 (a2 t e).1 (a2 t e).2.1 (a2 t e).2.2, fun p m u => ?_⟩
      have u1 := ((aux_iff_lem_953 h b (aux_sym_2072 p m).2.1).1 u).1
      obtain ⟨W, aux_sym_3055, aux_sym_2416⟩ := aux_sym_10648 _ _ (hS p m).2.2.1 ((ad p' m' p m).1 u1).1
      obtain ⟨-, aux_sym_8407, aux_sym_6691, -⟩ := h.box p (hS' m)
      rw [h.fst] at aux_sym_2416
      refine a3 p W aux_sym_3055 _ (fun i j => (aux_sym_2416 i j).trans (c0 2)) ?_ (aux_sym_6691.trans (c0 1)) fun k => (aux_sym_8407 k).trans (c0 1)
      rw [aux_sym_8411.aux_sym_8511]
      exact Commute.smul_right (AuxNs1064.aux_decl_411 b.aut (aux_lem_4089 (aux_sym_2072 p m).1) (v := aux_sym_10539 (v p')) u1.2) _)
    (by
      rw [Real.mul_rpow (by linarith) (by linarith), ← mul_assoc]
      exact hcard.trans_le (Nat.cast_le.2 Finset.card_image_le))
  rw [← rk p' hp'] at k
  exact ⟨_, Finset.mem_image_of_mem _ hp, _, Finset.mem_image_of_mem _ hp', aux_sym_81 h b (aux_sym_6589 p' hp') (hS p' hp').2.2.2.1 f (hS' hp) k⟩
end AuxNs1671.N
