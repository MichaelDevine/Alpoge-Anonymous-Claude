import Proofs.MvPolynomial.MvpolyPolyMatrix192
import Proofs.Matrix.MatrixDetComplex39

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_4729.AuxNs475.AuxNs4441
open MvPolynomial Complex Matrix
open scoped Real
variable {a m m' n q R R' : ℕ} {S : Set (V a)}

section
variable {f : V a → V m} {g g' : V a → ℂ}
theorem aux_lem_25548 {F : V a → V m'} (ρ : Fin m → Fin m') (e : ∀ x i, F x (ρ i) = f x i) (hR : R ≤ R') (h : aux_sym_360 R S f g) : aux_sym_360 R' S F g := by
  obtain ⟨P, h1, h2⟩ := h
  exact ⟨rename ρ P, ((totalDegree_rename_le ρ P).trans h1).trans hR, fun x hx => by
    rw [h2 x hx, eval_rename, show F x ∘ ρ = f x from funext (e x)]⟩
theorem aux_lem_7638 (h : aux_sym_360 R S f g) (e : ∀ x ∈ S, g' x = g x) : aux_sym_360 R S f g' :=
  h.imp fun _ h => ⟨h.1, fun x hx => (e x hx).trans (h.2 x hx)⟩
theorem aux_lem_19099 (c : ℂ) : aux_sym_360 R S f fun _ => c := ⟨C c, by simp, fun _ _ => (eval_C c).symm⟩
theorem of_complex_lem_704 (i : Fin m) (c : ℂ) (h : aux_sym_360 R S f g) : aux_sym_360 (R + 1) S f fun x => c * f x i * g x := by
  obtain ⟨P, h1, h2⟩ := h
  refine ⟨C c * X i * P, (totalDegree_mul _ _).trans ?_, fun x hx => by simp [h2 x hx]⟩
  have := totalDegree_mul (C c : MvPolynomial (Fin m) ℂ) (X i)
  rw [totalDegree_C, totalDegree_X] at this
  omega

theorem of_complex_deriv_lem_8 (h : ∀ i, AnalyticOnNhd ℂ (f · i) S ∧ ∀ j, aux_sym_360 R S f fun x => fderiv ℂ (f · i) x (Pi.single j 1)) : aux_sym_4937 R S f := by
  have aux_sym_5420 : AnalyticOnNhd ℂ f S := fun x hx => AnalyticAt.pi fun i => (h i).1 x hx
  exact ⟨aux_sym_5420, fun i j => aux_lem_7638 ((h i).2 j) fun x hx => by rw [fderiv_apply (aux_sym_5420 x hx).differentiableAt]; rfl⟩
end

theorem aux_lem_11905 (i : Fin a) (z : V a) : AnalyticAt ℂ (fun z : V a => z i) z := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt z
theorem complex_analytic_lem_109 (c : ℂ) (i : Fin a) (z : V a) : AnalyticAt ℂ (fun z : V a => exp (c * z i)) z :=
  (analyticAt_const.mul (aux_lem_11905 i z)).cexp'
theorem aux_lem_18992 (c : ℂ) (i : Fin a) (z v : V a) : fderiv ℂ (fun z : V a => exp (c * z i)) z v = c * v i * exp (c * z i) * 1 := by
  rw [((hasFDerivAt_apply i z).const_mul c).cexp.fderiv]
  simp [mul_comm]
theorem complex_analytic_lem_114 (z : V a) : AnalyticAt ℂ aux_sym_2758 z := AnalyticAt.pi fun i => complex_analytic_lem_109 _ i z
theorem complex_deriv_eq_lem_37 (z : V a) (j : Fin a) : fderiv ℂ aux_sym_2758 z (Pi.single j 1) = (2 * π * I * aux_sym_2758 z j) • Pi.single j 1 := funext fun i => by
  refine (DFunLike.congr_fun (fderiv_apply (complex_analytic_lem_114 z).differentiableAt i) _).symm.trans ((aux_lem_18992 _ i z _).trans ?_)
  rcases eq_or_ne i j with rfl | h
  · simp [aux_sym_2758]
  · simp [h]
theorem exp_eq_lem_98 (z : V a) (j : Fin a) : (aux_sym_2758 z j)⁻¹ = exp (-(2 * π * I) * z j) := by rw [neg_mul, exp_neg, aux_sym_2758]
theorem norm_exp_eq_lem (w : ℂ) : ‖exp (2 * π * I * w)‖ = Real.exp (-(2 * π) * w.im) := by rw [norm_exp]; simp
theorem aux_mem_lem_640 {z : V a} (h : z ∈ aux_sym_2849 (3 / 4) a) : aux_sym_2758 z ∈ aux_sym_6279 1000 a := fun j => ⟨exp_ne_zero _, by
  rw [aux_sym_2758, norm_exp_eq_lem]
  have aux_sym_10106 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  have : Real.exp 1 ^ 6 ≤ 3 ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 6
  refine (Real.exp_le_exp.2 (show _ ≤ (6 : ℝ) by nlinarith [h j, Real.pi_le_four, Real.pi_pos])).trans_lt ?_
  linarith⟩
theorem aux_mem_lem_2074 {z : V a} (h : z ∈ aux_sym_8115 a) : z ∈ aux_sym_2849 (3 / 4) a := fun j => by linarith [(h j).2]

def aux_sym_9571 (f : V a → V m) (z : V a) : V (m + a + (a + a)) :=
  Fin.append (Fin.append (f (aux_sym_2758 z)) (aux_sym_2758 z)) (Fin.append (fun j => (aux_sym_2758 z j)⁻¹) z)

section
variable {f : V a → V m}
theorem of_complex_lem_414 {P : (V a → ℂ) → Prop} (h1 : ∀ i, P fun z => f (aux_sym_2758 z) i) (h2 : ∀ j, P (aux_sym_2758 · j)) (h3 : ∀ j, P fun z => (aux_sym_2758 z j)⁻¹)
    (h4 : ∀ j, P (· j)) (i : Fin (m + a + (a + a))) : P (aux_sym_9571 f · i) := by
  refine Fin.addCases (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i <;>
    simp only [aux_sym_9571, Fin.append_left, Fin.append_right]
  exacts [h1 i, h2 i, h3 i, h4 i]
theorem aux_eq_lem_11181 (z : V a) (i : Fin m) : aux_sym_9571 f z ((i.castAdd a).castAdd _) = f (aux_sym_2758 z) i := by simp only [aux_sym_9571, Fin.append_left]
theorem aux_eq_lem_16644 (z : V a) (j : Fin a) : aux_sym_9571 f z ((j.natAdd m).castAdd _) = aux_sym_2758 z j := by simp only [aux_sym_9571, Fin.append_left, Fin.append_right]
theorem aux_eq_lem_12627 (z : V a) (j : Fin a) : aux_sym_9571 f z ((j.castAdd a).natAdd _) = (aux_sym_2758 z j)⁻¹ := by simp only [aux_sym_9571, Fin.append_left, Fin.append_right]
theorem aux_eq_lem_7367 (z : V a) (j : Fin a) : aux_sym_9571 f z ((j.natAdd a).natAdd _) = z j := by simp only [aux_sym_9571, Fin.append_right]

theorem complex_deriv_lem_184 (h : aux_sym_4937 R (aux_sym_6279 1000 a) f) : ∀ i, AnalyticOnNhd ℂ (aux_sym_9571 f · i) (aux_sym_2849 (3 / 4) a) ∧
    ∀ j, aux_sym_360 (R + 1) (aux_sym_2849 (3 / 4) a) (aux_sym_9571 f) fun x => fderiv ℂ (aux_sym_9571 f · i) x (Pi.single j 1) := by
  refine (of_complex_lem_414 (P := fun g => AnalyticOnNhd ℂ g (aux_sym_2849 (3 / 4) a) ∧
    ∀ j, aux_sym_360 (R + 1) (aux_sym_2849 (3 / 4) a) (aux_sym_9571 f) fun x => fderiv ℂ g x (Pi.single j 1)) (fun i => ⟨fun z hz => ?_, fun j => ?_⟩)
      (fun i => ⟨fun z _ => complex_analytic_lem_109 _ i z, fun j => ?_⟩) (fun i => ?_) fun i => ⟨fun z _ => aux_lem_11905 i z, fun j => ?_⟩)
  · exact (aux_lem_11905 i _).comp ((h.1 _ (aux_mem_lem_640 hz)).comp (complex_analytic_lem_114 z))
  · obtain ⟨P, h1, h2⟩ := h.2 i j
    refine aux_lem_7638 (of_complex_lem_704 ((j.natAdd m).castAdd _) (2 * π * I) (aux_lem_25548 (f := fun z => f (aux_sym_2758 z)) _ aux_eq_lem_11181 le_rfl
      ⟨P, h1, fun z hz => h2 _ (aux_mem_lem_640 hz)⟩)) fun z hz => ?_
    have d := (h.1 _ (aux_mem_lem_640 hz)).differentiableAt
    have e := (complex_analytic_lem_114 z).differentiableAt
    rw [fderiv_apply (d.fun_comp' z e), fderiv_fun_comp z d e, aux_eq_lem_16644]
    simp [complex_deriv_eq_lem_37]
  · exact aux_lem_7638 (of_complex_lem_704 ((i.natAdd m).castAdd _) _ (aux_lem_19099 1)) fun z _ => by rw [aux_eq_lem_16644]; exact aux_lem_18992 _ i z _
  · simp only [exp_eq_lem_98]
    exact ⟨fun z _ => complex_analytic_lem_109 _ i z, fun j => aux_lem_7638 (of_complex_lem_704 ((i.castAdd a).natAdd _) _ (aux_lem_19099 1)) fun z _ => by
      rw [aux_eq_lem_12627, exp_eq_lem_98]; exact aux_lem_18992 _ i z _⟩
  · exact aux_lem_7638 (aux_lem_19099 ((Pi.single j 1 : V a) i)) fun z _ => by rw [(hasFDerivAt_apply i z).fderiv]; rfl

theorem complex_deriv_lem_64 (h : aux_sym_4937 R (aux_sym_6279 1000 a) f) (i : Fin m) : AnalyticOnNhd ℂ (fun z => f (aux_sym_2758 z) i) (aux_sym_2849 (3 / 4) a) ∧
    ∀ j, aux_sym_360 (R + 1) (aux_sym_2849 (3 / 4) a) (aux_sym_9571 f) fun x => fderiv ℂ (fun z => f (aux_sym_2758 z) i) x (Pi.single j 1) := by
  simpa only [aux_eq_lem_11181] using complex_deriv_lem_184 h ((i.castAdd a).castAdd _)

theorem aux_lem_3899 (j : Fin a) : aux_sym_360 (R + 1) S (aux_sym_9571 f) (· j) ∧ aux_sym_360 (R + 1) S (aux_sym_9571 f) (aux_sym_2758 · j) ∧ aux_sym_360 (R + 1) S (aux_sym_9571 f) fun z => (aux_sym_2758 z j)⁻¹ :=
  ⟨aux_lem_7638 (of_complex_lem_704 ((j.natAdd a).natAdd _) 1 (aux_lem_19099 1)) fun z _ => by rw [aux_eq_lem_7367, one_mul, mul_one],
    aux_lem_7638 (of_complex_lem_704 ((j.natAdd m).castAdd _) 1 (aux_lem_19099 1)) fun z _ => by rw [aux_eq_lem_16644, one_mul, mul_one],
    aux_lem_7638 (of_complex_lem_704 ((j.castAdd a).natAdd _) 1 (aux_lem_19099 1)) fun z _ => by rw [aux_eq_lem_12627, one_mul, mul_one]⟩

theorem aux_lem_4511 {G : V a → aux_sym_3528 n q} (h : aux_sym_10109 R (fun z => Fin.append (f (aux_sym_2758 z)) (aux_sym_2758 z)) G) : aux_sym_10109 (R + 1) (aux_sym_9571 f) G := fun j =>
  (h j).imp fun _ h => ⟨fun i k => aux_lem_25548 (Fin.castAdd _) (fun z i => by simp only [aux_sym_9571, Fin.append_left]) R.le_succ (h.1 i k), h.2⟩

theorem complex_lem_152 {g : V a → ℂ} (hS : IsOpen S) (hf : AnalyticOnNhd ℂ f S) (h : aux_sym_360 R S f g) : AnalyticOnNhd ℂ g S := by
  obtain ⟨P, -, h2⟩ := h
  exact (AnalyticOnNhd.aeval_mvPolynomial (f := f) (fun i z hz => (aux_lem_11905 i _).comp (hf z hz)) P).congr hS fun z hz => (h2 z hz).symm
end

theorem aux_lem_4326 (η : ℝ) : IsOpen (aux_sym_2849 η a) := by
  rw [aux_sym_2849, Set.setOf_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_im.comp (continuous_apply j))

theorem aux_lem_22431 {G : V a → aux_sym_3528 n q} {G' : V a → aux_sym_3528 q n} {T : Fin a → aux_sym_9930 n} (h : AuxNs462 R G G' T) (hR : R ≤ R') : AuxNs462 R' G G' T := by
  have r : (R : ℝ) ≤ R' := Nat.cast_le.2 hR
  refine ⟨⟨h.dim.1.trans hR, h.dim.2.1.trans hR, h.dim.2.2.trans hR⟩, h.aux_sym_5420,
    fun j => ⟨(h.aux_sym_3790 j).1, (h.aux_sym_3790 j).2.1, fun i k => ((h.aux_sym_3790 j).2.2 i k).trans r⟩, h.aux_sym_5201, fun z hz hr i k => ?_⟩
  have s : 0 ≤ ∑ j, ((z j).im + 1) := Finset.sum_nonneg fun j _ => by linarith [hz j]
  have : R * Real.exp (R * ∑ j, ((z j).im + 1)) ≤ R' * Real.exp (R' * ∑ j, ((z j).im + 1)) := by gcongr
  exact ⟨(h.aux_sym_8744 z hz hr i k).1.trans this, (h.aux_sym_8744 z hz hr i k).2.trans this⟩

theorem aux_sym_4294 {P : MvPolynomial (Fin a) ℂ} (h : ∀ z ∈ aux_sym_8115 a, eval (aux_sym_2758 z) P = 0) : P = 0 := by
  refine MvPolynomial.funext_set (fun _ => (fun y : ℝ => exp (2 * π * I * (y * I))) '' Set.Ioi 0) (fun p => ?_) fun x hx => ?_
  · refine (Set.Ioi_infinite 0).image fun u _ v _ huv => ?_
    have := congrArg norm huv
    simp only [norm_exp_eq_lem, Real.exp_eq_exp] at this
    simpa using this
  · choose u hu hu' using fun p => hx p (Set.mem_univ p)
    rw [map_zero, ← h (fun j => u j * I) fun j => ⟨by simp, by simpa using lt_trans (by norm_num) (hu j)⟩]
    congr 2
    exact funext fun p => (hu' p).symm

theorem mvpoly_le_of_complex_lem_4 {s : ℕ} {ζ : V s} {κ : Type} {Q : MvPolynomial κ ℂ} (h : aux_sym_4942 ζ R Q) : Q.totalDegree ≤ R := by
  obtain ⟨P, h, rfl⟩ := h
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [show algebraMap ℤ (MvPolynomial κ ℂ) (P.coeff d) = C (P.coeff d : ℂ) by simp, totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans (le_trans (Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_)
    ((le_totalDegree hd).trans h.1))
  rcases i with i | i <;> simp

theorem aux_sym_9271 {c : aux_sym_9930 n} (h : ∀ i k, ‖(c - 1 : aux_sym_9930 n) i k‖ ≤ 1 / (2 * n)) :
    c.det ≠ 0 ∧ ∀ i k, ‖c i k‖ ≤ 2 ∧ ‖c⁻¹ i k‖ ≤ 2 := by
  have k : ∀ v, ‖v‖ ≤ 2 * ‖c *ᵥ v‖ := fun v => by
    have : ‖(c - 1) *ᵥ v‖ ≤ ‖v‖ / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      have : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ =>
        norm_mul_le_of_le (h i k) (norm_le_pi_norm v k)).trans_eq ?_)
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [sub_mulVec, one_mulVec] at this
    linarith [norm_sub_norm_le v (c *ᵥ v), norm_sub_rev v (c *ᵥ v)]
  have d : c.det ≠ 0 := fun d => by
    obtain ⟨v, v0, aux_sym_6589⟩ := exists_mulVec_eq_zero_iff.2 d
    exact v0 (norm_le_zero_iff.1 (by simpa [aux_sym_6589] using k v))
  refine ⟨d, fun i l => ⟨?_, ?_⟩⟩
  · have n1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 i.pos
    have : ‖(1 : aux_sym_9930 n) i l‖ ≤ 1 := by rw [one_apply]; split_ifs <;> simp
    have e : (1 : ℝ) / (2 * n) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    linarith [h i l, norm_sub_norm_le (c i l) ((1 : aux_sym_9930 n) i l), show ‖(c - 1 : aux_sym_9930 n) i l‖ = ‖c i l - (1 : aux_sym_9930 n) i l‖ from rfl]
  · have := k (c⁻¹ *ᵥ Pi.single l 1)
    rw [mulVec_mulVec, mul_nonsing_inv _ d.isUnit, one_mulVec, Pi.norm_single, norm_one, mul_one, mulVec_single_one] at this
    exact (norm_le_pi_norm (c⁻¹.col l) i).trans this

theorem aux_decl_16 {G : aux_sym_3528 n q} {B : aux_sym_3528 q n} {κ : aux_sym_9930 n} (hκ : κ.det ≠ 0) (h : (G * B).det ≠ 0) : (Bᵀ * (Gᵀ * κ * G) * B).det ≠ 0 ∧
    G * B * ((Bᵀ * (Gᵀ * κ * G) * B).det⁻¹ • (Bᵀ * (Gᵀ * κ * G) * B).adjugate * (Bᵀ * (Gᵀ * κ * G))) = G := by
  have e : Bᵀ * (Gᵀ * κ * G) = (G * B)ᵀ * κ * G := by simp only [transpose_mul, Matrix.mul_assoc]
  have d : ((G * B)ᵀ * κ).det ≠ 0 := by rw [det_mul, det_transpose]; exact mul_ne_zero h hκ
  rw [e, Matrix.mul_assoc _ G B]
  generalize G * B = c at *
  generalize cᵀ * κ = u at *
  refine ⟨det_mul u c ▸ mul_ne_zero d h, ?_⟩
  rw [← Ring.inverse_eq_inv', ← Matrix.inv_def, Matrix.mul_inv_rev, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ h.isUnit,
    nonsing_inv_mul_cancel_left _ _ d.isUnit]

theorem aux_sym_6438 {x : ℕ} (h : x ^ 4 ≤ 2 ^ x) : x ^ 4 ≤ A 1 x := by
  have := ack_mono_left x (show 3 ≤ 6 by norm_num)
  simp only [ack_three, pow_add] at this
  have p := Nat.two_pow_pos x
  exact h.trans (le_trans (by omega) this)

end aux_sym_4729.AuxNs475.AuxNs4441

namespace aux_sym_4729.AuxNs475.AuxNs4441
open Complex Matrix Finset
open aux_sym_3620 (aux_sym_5576 aux_sym_6304 auxDef_11768 derivDef_5 aux_sym_10302)
open aux_sym_3620.AuxNs931 hiding aux_sym_2758 aux_sym_4294
open AuxNs6402 (aux_sym_6047 W listDef_44 AuxNs423)
open scoped Real ContDiff
variable {J : Type} [Fintype J] [DecidableEq J] {a m n q b B c : ℕ} {L : List (aux_sym_6047 J)} {z : (J → ℝ) → V a}

structure AuxStruct50 (L : List (aux_sym_6047 J)) (z : (J → ℝ) → V a) (d : ℕ) : Prop where
  aux_sym_9531 : listDef_44 d L
  aux_sym_5420 : ContDiff ℝ ω z
  aux_sym_5923 : Set.range z = aux_sym_8115 a
  w : ∀ j, aux_sym_5576 L d (z · j) ∧ (aux_sym_5576 L d fun t => aux_sym_2758 (z t) j) ∧ (aux_sym_5576 L d fun t => (aux_sym_2758 (z t) j)⁻¹) ∧
    (fun t => Real.exp (-π * (z t j).im)) ∈ W L ^ d

theorem AuxStruct50.aux_sym_3409 (h : AuxStruct50 L z b) (t : J → ℝ) : z t ∈ aux_sym_8115 a := h.aux_sym_5923 ▸ Set.mem_range_self t
theorem AuxStruct50.up (h : AuxStruct50 L z b) {L' : List (aux_sym_6047 J)} {d : ℕ} (hL : ∀ u ∈ L, u ∈ L') (hd : b ≤ d) (hn : listDef_44 d L') : AuxStruct50 L' z d :=
  ⟨hn, h.aux_sym_5420, h.aux_sym_5923, fun j => ⟨aux_lem_31096 (aux_lem_26670 hL (h.w j).1) hd, aux_lem_31096 (aux_lem_26670 hL (h.w j).2.1) hd, aux_lem_31096 (aux_lem_26670 hL (h.w j).2.2.1) hd,
    AuxNs6402.A.up hd (AuxNs6402.A.aux_sym_60 hL (h.w j).2.2.2)⟩⟩

omit [DecidableEq J] in
theorem complex_deriv_eq_lem_56 (h : ContDiff ℝ ω z) {g : V a → ℂ} {t : J → ℝ} (hg : DifferentiableAt ℂ g (z t)) (ξ : J → ℝ) :
    fderiv ℝ (fun t => g (z t)) t ξ = ∑ k, fderiv ℝ (z · k) t ξ * fderiv ℂ g (z t) (Pi.single k 1) := by
  have d := h.differentiable (by simp) t
  rw [(complex_deriv_eq_lem_20 hg d ξ).2, pi_eq_sum_univ' (fderiv ℝ z t ξ), map_sum]
  simp only [map_smul, smul_eq_mul, fderiv_apply d]
  rfl

theorem aux_sym_7858 {w : V a} (h : w ∈ aux_sym_8115 a) (k : Fin a) : Real.exp (-π * (w k).im) ≤ 3 :=
  (Real.exp_le_exp.2 (show _ ≤ (1 : ℝ) by nlinarith [(h k).2, Real.pi_le_four, Real.pi_pos])).trans (by linarith [Real.exp_one_lt_d9])

omit [DecidableEq J] in
theorem deriv_norm_le_lem_3 (h : ContDiff ℝ ω z) {t : J → ℝ} (hz : z t ∈ aux_sym_8115 a) (k : Fin a) (ξ : J → ℝ) :
    ‖fderiv ℝ (z · k) t ξ‖ * Real.exp (-π * (z t k).im) ≤
      3 * (|fderiv ℝ (fun t => (z t k).re) t ξ| + |fderiv ℝ (fun t => Real.exp (-π * (z t k).im)) t ξ|) := by
  have d : DifferentiableAt ℝ (z · k) t := differentiableAt_pi.1 (h.differentiable (by simp) t) k
  have d1 : DifferentiableAt ℝ (fun t => (z t k).re) t := reCLM.differentiableAt.comp t d
  have d2 : DifferentiableAt ℝ (fun t => (z t k).im) t := imCLM.differentiableAt.comp t d
  have e1 := complex_deriv_le_lem_5 (ξ := ξ) d1 d2
  simp only [re_add_im] at e1
  have E := aux_sym_7858 hz k
  have aux_sym_5432 := Real.exp_pos (-π * (z t k).im)
  rw [deriv_eq_lem_11 d2 (h := fun s => Real.exp (-π * s)) ((hasDerivAt_id' _).const_mul (-π)).exp ξ, abs_mul, abs_mul, abs_of_pos aux_sym_5432,
    mul_one, abs_neg, abs_of_pos Real.pi_pos]
  have aux_sym_6612 := mul_nonneg aux_sym_5432.le (abs_nonneg (fderiv ℝ (fun t => (z t k).im) t ξ))
  nlinarith [mul_le_mul_of_nonneg_right e1 aux_sym_5432.le, mul_nonneg (abs_nonneg (fderiv ℝ (fun t => (z t k).re) t ξ)) (sub_nonneg.2 E),
    mul_nonneg aux_sym_6612 (sub_nonneg.2 Real.two_le_pi)]

theorem of_complex_lem_242 (h_step_3116 : aux_sym_3620.mvpolyComplexNormDef_13) {S : Set (V a)} {F : V a → V m} {g : V a → ℂ} {R : ℕ} (h : ∀ t, z t ∈ S) (hR : R ≤ b)
    (hF : ∀ i, aux_sym_5576 L b fun t => F (z t) i) (hg : aux_sym_360 R S F g) : aux_sym_5576 L (b * b) fun t => g (z t) := by
  obtain ⟨P, h1, h2⟩ := hg
  simp only [h2 _ (h _)]
  exact (h_step_3116 _ L b b 0 0).2.2.2.1 _ _ P hF (h1.trans hR)

theorem aux_sym_6716 (adj : aux_sym_3620.auxDef_3765) (h_step_3116 : aux_sym_3620.mvpolyComplexNormDef_13) (h : AuxStruct50 L z b) (hK : aux_sym_6304 L c B) (hb : 16 ≤ b) (hB : b * b ≤ B) {R s : ℕ} {ζ : V s}
    {f : V a → V m} (hR : R + 1 ≤ b) (hm : m ≤ R) (hN : aux_sym_4937 R (aux_sym_6279 1000 a) f) (hA : ∀ i, aux_sym_9214 ζ R (aux_sym_6279 1000 a) (f · i)) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ (∀ i, aux_sym_5576 L' b fun t => aux_sym_9571 f (z t) i) ∧ listDef_44 (3 * (b * b)) L' ∧ aux_sym_6304 L' (c + 1) B := by
  obtain ⟨L', a1, a2, a3, aux_sym_6438⟩ := (h_step_3116 _ L (3 * (b * b)) 0 0 0).2.2.2.2 (Fin m) fun i t => f (aux_sym_2758 (z t)) i
  have tb := fun t => aux_mem_lem_2074 (h.aux_sym_3409 t)
  have aux_sym_5420 : ∀ i, ContDiff ℝ ω fun t => f (aux_sym_2758 (z t)) i := fun i => of_complex_analytic_lem_13 (fun t => (complex_deriv_lem_64 hN i).1 _ (tb t)) h.aux_sym_5420
  have aux_sym_8407 : 16 * b ≤ b * b := Nat.mul_le_mul_right b hb
  have Q := fun i => show ∃ Q : ℕ → aux_sym_10302 J, (∀ k, aux_sym_5576 L B (Q k) ∧ ContDiff ℝ ω (Q k)) ∧
      (∀ t, ∑ k ∈ range (B + 1), Q k t * f (aux_sym_2758 (z t)) i ^ k = 0) ∧
      ∃ t, ∑ k ∈ range B, (k + 1) * Q (k + 1) t * f (aux_sym_2758 (z t)) i ^ k ≠ 0 by
    obtain ⟨P, p1, p0, p2⟩ := hA i
    obtain ⟨r, r1, r2, ⟨k, aux_sym_1252⟩, aux_sym_8663⟩ := aux_decl_4 p0 ((mvpoly_le_of_complex_lem_4 p1).trans (show R ≤ b by omega)) (show b ≤ B by omega)
    refine aux_decl_321 (P := fun g => aux_sym_5576 L B g ∧ ContDiff ℝ ω g) (fun c _ h => ⟨of_complex_lem_898 c h.1, contDiff_const.mul h.2⟩) _ (show b ≤ B by omega)
      (q := fun k t => MvPolynomial.eval (aux_sym_2758 (z t)) (r k))
      (fun k => ⟨aux_lem_31096 ((h_step_3116 _ L b b 0 0).2.2.2.1 _ _ (r k) (fun j => (h.w j).2.1) (r1 k)) hB,
        of_complex_analytic_lem_13 (f := fun w => MvPolynomial.eval (aux_sym_2758 w) (r k)) (fun t => complex_lem_152 isOpen_univ (fun w _ => complex_analytic_lem_114 w) ⟨r k, r1 k, fun _ _ => rfl⟩ _ trivial) h.aux_sym_5420⟩)
      (fun k l t => by rw [r2 k l, map_zero]) (fun t => ?_) ⟨k, not_forall.1 fun e => aux_sym_1252 (aux_sym_4294 ?_)⟩
    · rw [aux_sym_8663]
      exact p2 _ (aux_mem_lem_640 (tb t))
    · rw [← h.aux_sym_5923]
      rintro _ ⟨t, rfl⟩
      exact e t
  choose Q aux_sym_1323 aux_sym_1492 aux_sym_4257 using Q
  have aux_sym_2950 : ∀ i, aux_sym_5576 L' b fun t => aux_sym_9571 f (z t) i := of_complex_lem_414 (P := fun g => aux_sym_5576 L' b fun t => g (z t)) (fun i => aux_lem_31096 (a3 i) (by omega))
    (fun j => aux_lem_26670 a2 (h.w j).2.1) (fun j => aux_lem_26670 a2 (h.w j).2.2.1) fun j => aux_lem_26670 a2 (h.w j).1
  refine ⟨L', a2, aux_sym_2950, aux_sym_6438 (aux_lem_3265 h.aux_sym_9531 (by omega)) fun i => ⟨fun _ => (aux_sym_5420 i).of_le le_top, fun j => ?_⟩,
    adj _ L L' c B _ _ Q (by omega) hK (fun u hu => (h.aux_sym_9531 u hu).1) (by rw [Fintype.card_fin]; omega)
      (fun i _ => (aux_sym_5420 i).of_le le_top) (fun i k => (aux_sym_1323 i k).1) aux_sym_1492 (fun i => aux_ne_zero_lem_375 (ContDiff.sum fun k _ =>
        (contDiff_const.mul (aux_sym_1323 i _).2).mul ((aux_sym_5420 i).pow k)) (aux_sym_4257 i)) a1⟩
  rw [show derivDef_5 j (fun t => f (aux_sym_2758 (z t)) i) = _ from funext fun t => complex_deriv_eq_lem_56 h.aux_sym_5420 ((complex_deriv_lem_64 hN i).1 _ (tb t)).differentiableAt _]
  exact sum_mem_of_finset_lem_13 _ fun k => aux_lem_31096 (aux_lem_32003 (aux_lem_26670 a2 ((aux_lem_12079 h_step_3116 (h.w k).1 h.aux_sym_9531).2 j))
    (of_complex_lem_242 h_step_3116 tb hR aux_sym_2950 ((complex_deriv_lem_64 hN i).2 k))) (by omega)

theorem aux_sym_7381 (adj : aux_sym_3620.auxDef_3765) (lin : aux_sym_3620.aux_sym_556) (h_step_3116 : aux_sym_3620.mvpolyComplexNormDef_13) {L₀ : List (aux_sym_6047 J)} (h : AuxStruct50 L₀ z b) (hb : 16 ≤ b)
    (hB : 16 * (b * (b * b)) ≤ B) (ha : a ≤ b) (hn : n ≤ b) {F : V a → V m} {G : V a → aux_sym_3528 n q} {β : V a → aux_sym_3528 q n} {κ : aux_sym_9930 n} {R : ℕ}
    (hR : R ≤ b) (aux_sym_4940 : AnalyticOnNhd ℂ F (aux_sym_2849 (3 / 4) a)) (aux_sym_10526 : ∀ i k, AnalyticOnNhd ℂ (G · i k) (aux_sym_2849 (3 / 4) a)) (hS : aux_sym_10109 R F G)
    (hκ : κ.det ≠ 0) (hΓ : ∀ i k, aux_sym_360 R (aux_sym_2849 (3 / 4) a) F fun z => ((G z)ᵀ * κ * G z : aux_sym_9930 q) i k)
    (hβ : ∀ i k, aux_sym_360 b (aux_sym_2849 (3 / 4) a) F (β · i k)) (aux_sym_2926 : ∀ z ∈ aux_sym_8115 a, ∀ i k, ‖(G z * β z - 1 : aux_sym_9930 n) i k‖ ≤ 1 / (2 * n) ∧
      ∀ j, ‖fderiv ℂ (fun w => (G w * β w : aux_sym_9930 n) i k) z (Pi.single j 1)‖ ≤ b * Real.exp (-π * (z j).im))
    (l1 : ∀ u ∈ L₀, u ∈ L) (aux_sym_1247 : ∀ i, aux_sym_5576 L b fun t => F (z t) i) (aux_sym_2187 : listDef_44 (3 * (b * b)) L) (aux_sym_3490 : aux_sym_6304 L (c + 1) B) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ (∀ i k, aux_sym_5576 L' B fun t => G (z t) i k) ∧ listDef_44 B L' ∧ aux_sym_6304 L' (c + 6) B := by
  have tb := fun t => aux_mem_lem_2074 (h.aux_sym_3409 t)
  have aux_sym_8407 : 16 * b ≤ b * b := Nat.mul_le_mul_right b hb
  have aux_sym_6691 : 16 * (b * b) ≤ b * (b * b) := Nat.mul_le_mul_right _ hb
  have aux_sym_5404 : Fintype.card (Fin n) * (b * b + b * b + b * b) ≤ 3 * (b * (b * b)) := by
    rw [Fintype.card_fin]; exact (Nat.mul_le_mul_right _ hn).trans_eq (by ring)
  have n1 := fun t => aux_sym_9271 fun i k => (aux_sym_2926 _ (h.aux_sym_3409 t) i k).1
  have aux_sym_6869 := fun t => aux_decl_16 hκ (n1 t).1
  have h_step_40550 : ∀ i k, aux_sym_5576 L (b * b) fun t => β (z t) i k := fun i k => of_complex_lem_242 h_step_3116 tb le_rfl aux_sym_1247 (hβ i k)
  have aux_sym_3055 := of_matrix_complex_lem_38 (P := fun t => (β (z t))ᵀ) (fun i k => h_step_40550 k i) fun i k => of_complex_lem_242 h_step_3116 tb hR aux_sym_1247 (hΓ i k)
  have aux_sym_2416 := of_matrix_complex_lem_38 aux_sym_3055 h_step_40550
  obtain ⟨L₂, s1, s2, aux_sym_7098, aux_sym_9858⟩ := aux_mem_lem_2400 adj h_step_3116 (by omega) (by omega) (aux_lem_31096 (det_card_lem aux_sym_2416) aux_sym_5404) (fun t => (aux_sym_6869 t).1)
    (aux_lem_3265 aux_sym_2187 (by omega)) aux_sym_3490
  obtain ⟨X, h_step_47567, aux_sym_10074⟩ : ∃ X : (J → ℝ) → aux_sym_3528 n q, (∀ i k, aux_sym_5576 L₂ (5 * (b * (b * b))) fun t => X t i k) ∧
      ∀ t, G (z t) * β (z t) * X t = G (z t) :=
    ⟨_, fun i k => aux_lem_31096 (of_matrix_complex_lem_38 (fun i k => aux_lem_32003 s2 (aux_lem_26670 s1 (aux_lem_31096 (matrix_card_lem_2 aux_sym_2416 i k) aux_sym_5404))) (fun i k => aux_lem_26670 s1 (aux_sym_3055 i k)) i k)
      (by omega), fun t => (aux_sym_6869 t).2⟩
  have aux_sym_741 : ∀ t i k, AnalyticAt ℂ (fun w => (G w * β w : aux_sym_9930 n) i k) (z t) := fun t i k => by
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun l _ => (aux_sym_10526 i l _ (tb t)).mul (complex_lem_152 (aux_lem_4326 _) aux_sym_4940 (hβ l k) _ (tb t))
  have aux_sym_5420 : ∀ i k, auxDef_11768 fun t => (G (z t) * β (z t) : aux_sym_9930 n) i k := fun i k _ => (of_complex_analytic_lem_13 (fun t => aux_sym_741 t i k) h.aux_sym_5420).of_le le_top
  choose Ω aux_sym_9003 aux_sym_6212 using hS
  obtain ⟨O, hO⟩ : ∃ O : J → (J → ℝ) → aux_sym_9930 n, O = fun j t => X t *
    ((∑ k, derivDef_5 j (z · k) t • Ω k (z t)) * β (z t) + of fun i k => derivDef_5 j (fun t => β (z t) i k) t) := ⟨_, rfl⟩
  have aux_sym_3723 : ∀ j i k, aux_sym_5576 L₂ (6 * (b * (b * b))) fun t => O j t i k := fun j i k => by
    rw [hO]
    refine aux_lem_31096 (of_matrix_complex_lem_38 h_step_47567 (D' := b * b + 3 * (b * b)) (fun i k => aux_lem_26670 s1 ?_) i k) (by omega)
    simp only [Matrix.add_apply, of_apply]
    refine aux_lem_8843 (aux_lem_31096 (of_matrix_complex_lem_38 (D := b + b + b * b) (fun i k => ?_) h_step_40550 i k) (by omega)) ((aux_lem_12079 h_step_3116 (h_step_40550 i k) aux_sym_2187).2 j)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact sum_mem_of_finset_lem_13 _ fun l => aux_lem_32003 (aux_lem_26670 l1 ((aux_lem_12079 h_step_3116 (h.w l).1 h.aux_sym_9531).2 j)) (of_complex_lem_242 h_step_3116 tb hR aux_sym_1247 (aux_sym_9003 l i k))
  have aux_sym_4312 : ∀ j t i k, derivDef_5 j (fun t => (G (z t) * β (z t) : aux_sym_9930 n) i k) t = (G (z t) * β (z t) * O j t : aux_sym_9930 n) i k := fun j t i k => by
    have e : (of fun i k => fderiv ℝ (fun t => G (z t) i k) t (Pi.single j 1)) =
        G (z t) * ∑ k, derivDef_5 j (z · k) t • Ω k (z t) := Matrix.ext fun i k => by
      refine (complex_deriv_eq_lem_56 h.aux_sym_5420 (aux_sym_10526 i k _ (tb t)).differentiableAt _).trans ?_
      simp only [aux_sym_6212 _ _ (tb t), Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, derivDef_5]
    rw [hO, ← Matrix.mul_assoc, aux_sym_10074, Matrix.mul_add, ← Matrix.mul_assoc, ← e]
    exact deriv_of_matrix_complex_lem_2 (fun i k => (complex_deriv_eq_lem_20 (aux_sym_10526 i k _ (tb t)).differentiableAt (h.aux_sym_5420.differentiable (by simp) t) 0).1)
      (fun i k => ((aux_lem_12079 h_step_3116 (h_step_40550 i k) aux_sym_2187).1 1).differentiable one_ne_zero t) i k
  obtain ⟨L', a1, a2, a3, aux_sym_6438⟩ := (h_step_3116 _ L₂ B 0 0 0).2.2.2.2 _ fun (p : Fin n × Fin n) t => (G (z t) * β (z t) : aux_sym_9930 n) p.1 p.2
  have aux_sym_6544 : listDef_44 B L₂ := aux_lem_3265 aux_sym_7098 (by omega)
  have aux_sym_1455 : 3 * (b : ℝ) ≤ B := by exact_mod_cast (show 3 * b ≤ B by omega)
  have aux_sym_3389 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (by omega)
  have h2 := h.up (fun u hu => s1 u (l1 u hu)) (show b ≤ B by omega) aux_sym_6544
  refine ⟨L', fun u hu => a2 u (s1 u hu), fun i k => ?_, aux_sym_6438 aux_sym_6544 fun p => ⟨aux_sym_5420 _ _, fun j => ?_⟩,
    lin _ L₂ L' _ B (Fin n) (Fin a ⊕ Fin a) (fun t => G (z t) * β (z t)) (fun t => (G (z t) * β (z t))⁻¹) O
      (Sum.elim (fun j t => (z t j).re) fun j t => Real.exp (-π * (z t j).im)) (by omega) (by omega) aux_sym_9858 aux_sym_6544
      (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_sum, Fintype.card_fin]; omega) aux_sym_5420 (fun j i k => aux_lem_31096 (aux_sym_3723 j i k) (by omega)) aux_sym_4312
      (fun t => ⟨mul_nonsing_inv _ (n1 t).1.isUnit, fun i k => ⟨by linarith [((n1 t).2 i k).1], by linarith [((n1 t).2 i k).2]⟩⟩)
      (fun l => ?_) (fun t ξ i k => ?_) a1⟩
  · rw [show (fun t => G (z t) i k) = _ from funext fun t => (congrFun₂ (aux_sym_10074 t) i k).symm]
    exact aux_lem_31096 (of_matrix_complex_lem_38 (fun i k => a3 (i, k)) (fun i k => aux_lem_26670 a2 (h_step_47567 i k)) i k) (by omega)
  · rw [show derivDef_5 j (fun t => (G (z t) * β (z t) : aux_sym_9930 n) p.1 p.2) = _ from funext fun t => aux_sym_4312 j t _ _]
    exact aux_lem_31096 (of_matrix_complex_lem_38 (fun i k => a3 (i, k)) (fun i k => aux_lem_26670 a2 (aux_sym_3723 j i k)) _ _) (by omega)
  · rcases l with l | l
    · exact ⟨(h2.w l).1.1, fun t => (h.aux_sym_3409 t l).1.le.trans (by linarith)⟩
    · exact ⟨(h2.w l).2.2.2, fun t => (abs_of_pos (Real.exp_pos _)).trans_le ((aux_sym_7858 (h.aux_sym_3409 t) l).trans (by linarith))⟩
  · rw [complex_deriv_eq_lem_56 h.aux_sym_5420 (aux_sym_741 t i k).differentiableAt, Fintype.sum_sum_type, ← sum_add_distrib, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => (norm_mul_le_of_le le_rfl ((aux_sym_2926 _ (h.aux_sym_3409 t) i k).2 l)).trans ?_)
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (deriv_norm_le_lem_3 h.aux_sym_5420 (h.aux_sym_3409 t) l ξ) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem aux_sym_216 (adj : aux_sym_3620.auxDef_3765) (lin : aux_sym_3620.aux_sym_556) (h_step_3116 : aux_sym_3620.mvpolyComplexNormDef_13) (aux_sym_4440 : auxDef_9806) {R s : ℕ} {ζ : V s} (h : AuxStruct50 L z R) (hK : aux_sym_6304 L c B)
    (hB : A 3 R ≤ B) {f : V a → V m} {G : V a → aux_sym_3528 n q} {G' : V a → aux_sym_3528 q n} {T : Fin a → aux_sym_9930 n} {κ : aux_sym_9930 n} (hR : aux_sym_6058 R) (hm : m ≤ R)
    (hN : aux_sym_4937 R (aux_sym_6279 1000 a) f) (hA : ∀ i, aux_sym_9214 ζ R (aux_sym_6279 1000 a) (f · i)) (hM : AuxNs462 R G G' T)
    (hS : aux_sym_10109 R (fun z => Fin.append (f (aux_sym_2758 z)) (aux_sym_2758 z)) G) (hκ : κ.det ≠ 0)
    (hΓ : ∀ i k, aux_sym_360 R (aux_sym_2849 (3 / 4) a) (fun z => f (aux_sym_2758 z)) fun z => ((G z)ᵀ * κ * G z : aux_sym_9930 q) i k) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ listDef_44 B L' ∧ aux_sym_6304 L' (c + 6) B ∧ (∀ i, aux_sym_5576 L' B fun t => f (aux_sym_2758 (z t)) i) ∧
      ∀ i k, aux_sym_5576 L' B fun t => G (z t) i k := by
  have aux_sym_4826 := of_complex_deriv_lem_8 (complex_deriv_lem_184 hN)
  obtain ⟨β, h_step_39726, h_step_6302⟩ := aux_sym_4440 (R + 1) a n q _ (aux_sym_9571 f) G G' T (hR.trans R.le_succ) (aux_lem_22431 hM R.le_succ) aux_sym_4826 (aux_lem_4511 hS) aux_lem_3899
  have r1 : R + 1 ≤ A 1 (R + 1) := (lt_ack_right 6 _).le
  have r2 : A 1 (A 1 (R + 1)) ≤ B := le_trans (ack_mono_right 6 (ack_mono_right 6 (lt_ack_right 6 R))) hB
  generalize A 1 (R + 1) = b at *
  have hb : 16 ≤ b := by unfold aux_sym_6058 at hR; omega
  have aux_sym_1252 : 16 * (b * (b * b)) ≤ B := ((Nat.mul_le_mul_right _ hb).trans_eq (by ring)).trans
    ((aux_sym_6438 ((AuxNs6402.A.aux_lem_12351.2.2 0 0 b 0).2.2 hb)).trans r2)
  have aux_sym_8407 : 16 * b ≤ b * b := Nat.mul_le_mul_right b hb
  have aux_sym_6691 : 16 * (b * b) ≤ b * (b * b) := Nat.mul_le_mul_right _ hb
  have h' : AuxStruct50 L z b := h.up (fun _ => id) (by omega) (aux_lem_3265 h.aux_sym_9531 (by omega))
  have aux_sym_3558 := hM.dim
  obtain ⟨L₁, l1, aux_sym_1247, aux_sym_2187, aux_sym_3490⟩ := aux_sym_6716 adj h_step_3116 h' hK hb (by omega) r1 hm hN hA
  obtain ⟨L', aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := aux_sym_7381 adj lin h_step_3116 h' hb aux_sym_1252 (by omega) (by omega) r1 aux_sym_4826.1 (fun i k => (hM.aux_sym_5420 i k).1) (aux_lem_4511 hS) hκ
    (fun i k => aux_lem_25548 _ aux_eq_lem_11181 R.le_succ (hΓ i k)) h_step_39726 h_step_6302 l1 aux_sym_1247 aux_sym_2187 aux_sym_3490
  exact ⟨L', fun u hu => aux_sym_5336 u (l1 u hu), aux_sym_3657, aux_sym_9236, fun i => by
    simpa only [aux_eq_lem_11181] using aux_lem_31096 (aux_lem_26670 aux_sym_5336 (aux_sym_1247 ((i.castAdd a).castAdd _))) (show b ≤ B by omega), aux_sym_5555⟩

section
variable (e : Fin a ⊕ Fin a → J)
def aux_sym_6666 (j : Fin a) : aux_sym_6047 J := fun t => Real.exp (t (e (.inr j))) - 1 / 4
def aux_decl_63 (t : J → ℝ) : V a := fun j => aux_sym_5344 (t (e (.inl j))) + aux_sym_6666 e j t * I
def aux_decl_138 : Fin 3 → ℝ := ![-(2 * π), 2 * π, -π]
def aux_sym_1090 (J : Type) [Fintype J] : List (aux_sym_6047 J) := (univ.toList.map fun l t => (1 + t l * t l)⁻¹) ++ []
def AuxNs358 (J : Type) [Fintype J] : List (aux_sym_6047 J) := (univ.toList.map fun l t => Real.arctan (t l)) ++ aux_sym_1090 J
def aux_sym_7414 (J : Type) [Fintype J] : List (aux_sym_6047 J) := (univ.toList.map fun l t => Real.exp (t l)) ++ AuxNs358 J
def aux_sym_9823 : List (aux_sym_6047 J) := (univ.toList.map fun (p : Fin 3 × Fin a) t => Real.exp (aux_decl_138 p.1 * aux_sym_6666 e p.2 t)) ++ aux_sym_7414 J

omit [Fintype J] [DecidableEq J] in
theorem aux_sym_7160 (l : J) : (fun t => t l) ∈ W L ^ 1 := (pow_one (W L)).ge (AuxNs6402.A.aux_lem_6079 l)
omit [DecidableEq J] in
theorem aux_mem_lem_622 (j : Fin a) : aux_sym_6666 e j ∈ W (aux_sym_7414 J) ^ 1 :=
  sub_mem (aux_sym_3055 (aux_mem_lem_2033 (fun l (t : J → ℝ) => Real.exp (t l)) (e (.inr j)))) (AuxNs6402.A.aux_sym_3826 (1 / 4))
omit [DecidableEq J] in
theorem card_eq_lem_74 : (aux_sym_9823 e).length = 3 * a + 3 * Fintype.card J := by simp [aux_sym_9823, aux_sym_7414, AuxNs358, aux_sym_1090]; ring

theorem aux_mem_lem_239 : AuxNs423 13 (aux_sym_9823 e) ∧ ∀ f ∈ aux_sym_9823 e, ContDiff ℝ ω f := by
  have c1 := mem_of_deriv_list_lem (L := []) (α := 0) (D := 2) (u := fun l (t : J → ℝ) => 1 + t l * t l) (h := fun s => s⁻¹)
    ⟨trivial, by simp⟩ (fun l => add_mem (AuxNs6402.A.aux_sym_3826 1) (AuxNs6402.A.aux_mem_lem_20 (aux_sym_7160 l) (aux_sym_7160 l)))
    (fun l t => deriv_lem_11 (by nlinarith [mul_self_nonneg (t l)])) (fun _ => aux_mem_lem_1890) univ.toList
  have c2 := mem_of_deriv_list_lem (L := aux_sym_1090 J) (q := fun l t => (1 + t l * t l)⁻¹) (h := Real.arctan) c1 aux_sym_7160
    (fun l t => ⟨sq (t l) ▸ Real.hasDerivAt_arctan' _, Real.contDiff_arctan.contDiffAt⟩)
    (fun l => AuxNs6402.A.up one_le_two (aux_sym_3055 (List.mem_cons_of_mem _ (aux_mem_lem_2033 (fun l (t : J → ℝ) => (1 + t l * t l)⁻¹) l))))
    univ.toList
  have aux_sym_10146 := mem_of_deriv_list_lem (L := AuxNs358 J) (h := Real.exp) c2 aux_sym_7160 (fun _ _ => ⟨Real.hasDerivAt_exp _, Real.contDiff_exp.contDiffAt⟩)
    (fun _ => AuxNs6402.A.up one_le_two (aux_sym_3055 List.mem_cons_self)) univ.toList
  exact mem_of_deriv_list_lem (L := aux_sym_7414 J) (u := fun (p : Fin 3 × Fin a) t => aux_decl_138 p.1 * aux_sym_6666 e p.2 t) (h := Real.exp) aux_sym_10146
    (fun p => Submodule.smul_mem _ (aux_decl_138 p.1) (aux_mem_lem_622 e _)) (fun _ _ => ⟨Real.hasDerivAt_exp _, Real.contDiff_exp.contDiffAt⟩)
    (fun _ => AuxNs6402.A.up one_le_two (aux_sym_3055 List.mem_cons_self)) univ.toList

omit [Fintype J] [DecidableEq J] in
theorem aux_lem_3931 {u y : aux_sym_6047 J} (hu : u ∈ W L ^ 1) (hw : (fun t => (1 + u t * u t)⁻¹) ∈ L) (he : (fun t => Real.exp (-(2 * π) * y t)) ∈ L) :
    aux_sym_5576 L 7 fun t => exp (2 * π * I * (aux_sym_5344 (u t) + y t * I)) := by
  simp only [exp_lem_11]
  have s : aux_sym_5576 L 1 fun t => 1 + I * (u t : ℝ) := aux_lem_8843 (of_complex_lem_695 1 1) (of_complex_lem_898 _ (complex_lem_112 hu))
  have r := aux_lem_32003 (aux_lem_32003 s s) (complex_lem_112 (aux_sym_3055 hw))
  exact aux_lem_32003 (aux_lem_32003 r r) (complex_lem_112 (aux_sym_3055 he))

omit [Fintype J] [DecidableEq J] in
theorem aux_eq_lem_12964 (t : J → ℝ) (j : Fin a) : (aux_decl_63 e t j).re = aux_sym_5344 (t (e (.inl j))) ∧ (aux_decl_63 e t j).im = aux_sym_6666 e j t := by simp [aux_decl_63]

theorem aux_lem_31813 (he : Function.Injective e) : AuxStruct50 (aux_sym_9823 e) (aux_decl_63 e) 13 := by
  have aux_sym_3185 := fun p => show _ ∈ aux_sym_9823 e from aux_mem_lem_2033 (fun (p : Fin 3 × Fin a) t => Real.exp (aux_decl_138 p.1 * aux_sym_6666 e p.2 t)) p
  have m1 := fun l => show _ ∈ aux_sym_9823 e from List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (aux_mem_lem_2033 (fun l (t : J → ℝ) => (1 + t l * t l)⁻¹) l)))
  have aux_sym_2275 : ∀ j, aux_sym_5576 (aux_sym_9823 e) 1 (aux_decl_63 e · j) := fun j => aux_lem_8843 (complex_lem_112 (Submodule.smul_mem _ (2 / π) (aux_sym_3055 (List.mem_append_right _
    (List.mem_append_right _ (aux_mem_lem_2033 (fun l (t : J → ℝ) => Real.arctan (t l)) (e (.inl j))))))))
      (aux_lem_32003 (complex_lem_112 (AuxNs6402.A.aux_sym_60 (List.subset_append_right _ (aux_sym_7414 J)) (aux_mem_lem_622 e j))) (of_complex_lem_695 0 _))
  refine ⟨((AuxNs6402.A.aux_lem_12351.1 _ _ _ 0).2.2.2.2.2.2.1 (aux_mem_lem_239 e).1).1, contDiff_pi.2 fun j => aux_lem_5529 (aux_mem_lem_239 e).2 (aux_sym_2275 j),
    Set.ext fun w => ⟨?_, fun h => ?_⟩, fun j => ⟨aux_lem_31096 (aux_sym_2275 j) (by norm_num), aux_lem_31096 (aux_lem_3931 (aux_sym_7160 _) (m1 _) (aux_sym_3185 (0, j))) (by norm_num),
      aux_lem_31096 ?_ (show 7 ≤ 13 by norm_num), ?_⟩⟩
  · rintro ⟨t, rfl⟩ j
    rw [(aux_eq_lem_12964 e t j).1, (aux_eq_lem_12964 e t j).2, aux_sym_6666]
    exact ⟨aux_lt_lem_901 _, by linarith [Real.exp_pos (t (e (.inr j)))]⟩
  · obtain ⟨t, ht⟩ := he.surjective_comp_right
      (Sum.elim (fun j => Real.tan (π / 2 * (w j).re)) fun j => Real.log ((w j).im + 1 / 4))
    refine ⟨t, funext fun j => Complex.ext ((aux_eq_lem_12964 e t j).1.trans ?_) ((aux_eq_lem_12964 e t j).2.trans ?_)⟩
    · rw [show t (e (.inl j)) = _ from congrFun ht (.inl j)]
      exact aux_eq_lem_16363 (h j).1
    · rw [aux_sym_6666, show t (e (.inr j)) = _ from congrFun ht (.inr j), Sum.elim_inr, Real.exp_log (by linarith [(h j).2]), add_sub_cancel_right]
  · have := aux_lem_3931 (L := aux_sym_9823 e) (u := fun t => -t (e (.inl j))) (y := fun t => -aux_sym_6666 e j t) (neg_mem (aux_sym_7160 _))
      (by simpa only [neg_mul_neg] using m1 _) (by simp only [neg_mul_neg]; exact aux_sym_3185 (1, j))
    convert this using 2 with t
    rw [exp_eq_lem_98, aux_decl_63, aux_sym_5344, aux_sym_5344, Real.arctan_neg]
    congr 1
    generalize Real.arctan _ = s
    push_cast
    ring
  · simp only [(aux_eq_lem_12964 e _ j).2]
    exact AuxNs6402.A.up (by norm_num) (aux_sym_3055 (aux_sym_3185 (2, j)))
end

theorem aux_injective_lem_234 : Function.Injective (aux_decl_63 (a := a) id) := fun t t' h => funext fun l => by
  rcases l with j | j
  · exact aux_eq_lem_8749 ((aux_eq_lem_12964 id t j).1.symm.trans (h ▸ (aux_eq_lem_12964 id t' j).1))
  · exact Real.exp_injective (sub_left_injective ((aux_eq_lem_12964 id t j).2.symm.trans (h ▸ (aux_eq_lem_12964 id t' j).2)))

theorem aux_lem_15865 {c' : ℕ} (h : aux_sym_6304 L c B) (hc : c ≤ c') : aux_sym_6304 L c' B := fun κ _ _ n e S H P h1 h2 h3 h4 h5 =>
  (h κ n e S H P h1 h2 h3 h4 h5).trans ((AuxNs6402.A.aux_lem_12351.2.2 c c' S S).2.1 hc le_rfl)

end aux_sym_4729.AuxNs475.AuxNs4441
