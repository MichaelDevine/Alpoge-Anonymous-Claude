import Proofs.Finrank.FinrankComplexAnalytic
import Proofs.Matrix.MatrixDetComplexEq40
import Proofs.Matrix.MatrixDetSubalgebra2
import Proofs.Matrix.MatrixDetTraceEq3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10665.Y
open Matrix Complex Filter Topology Metric
open aux_sym_6671.N (AuxNs120 complexDef_122 auxDef_11238 aux_sym_8136)
open aux_sym_6671.N.MatrixDetNs5 (aux_sym_5904 aux_sym_9621 subalgebraComplexAnalyticDef_2 aux_sym_2164 aux_lem_273)
open aux_sym_6671.aux_sym_10665.P (aux_sym_4150 aux_eq_lem_6851 aux_eq_lem_10405)
variable {D : AuxStruct54} {x y : aux_sym_3583 D.n ℝ} {g : aux_sym_5046 D.n ℂ}

theorem aux_sym_6847 : D.co x x = 0 := by
  rw [AuxStruct54.co, show D.pm x *ᵥ aux_sym_135 x = 0 from N.MatrixDetNs5.aux_eq_zero_lem_293 (N.MatrixDetNs5.aux_sym_6513 _), mulVec_zero, smul_zero]
theorem aux_eq_lem_1009 : D.e2 0 = 1 := by rw [AuxStruct54.e2, L.aux_eq_zero_lem_1359]; simp
theorem eq_of_complex_lem_1033 (g : aux_sym_5046 D.n ℂ) (x : aux_sym_3583 D.n ℝ) : D.aux_sym_9256 g x = D.aux_sym_9256 (g * D.e2 (D.co D.y₀ x)) D.y₀ := by
  rw [AuxStruct54.aux_sym_9256, AuxStruct54.aux_sym_9256, aux_sym_6847, aux_eq_lem_1009, mul_one, mul_assoc _ g]
theorem mem_of_subalgebra_complex_lem_2 {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {A : X → aux_sym_5046 D.n ℂ} (h : aux_sym_5904 𝓡 A) (x : aux_sym_3583 D.n ℝ) :
    (fun p => D.aux_sym_9256 (A p) x) ∈ 𝓡 := by
  have k := ((((aux_sym_5904.const (D.aux_sym_68 D.y₀)).mul h).mul (aux_sym_5904.const (D.e2 (D.co D.y₀ x)))).mul (aux_sym_5904.const (D.aux_sym_68 D.y₀))).add
    (aux_sym_5904.const (1 - D.aux_sym_68 D.y₀))
  convert sum_mem fun (σ : Equiv.Perm (Fin D.n)) (_ : σ ∈ Finset.univ) => 𝓡.smul_mem
    (prod_mem fun i (_ : i ∈ Finset.univ) => k (σ i) i) ((Equiv.Perm.sign σ : ℤ) : ℂ) using 1
  ext p
  simp only [AuxStruct54.aux_sym_9256, det_apply', Finset.sum_apply, Pi.smul_apply, Finset.prod_apply, smul_eq_mul]
def aux_sym_489 (x : aux_sym_3583 D.n ℝ) (g : aux_sym_5046 D.n ℂ) : aux_sym_3583 D.n ℝ := Classical.epsilon (complexDef_122 D g x)
theorem aux_lem_340 (h : ∃ y, complexDef_122 D g x y) : complexDef_122 D g x (aux_sym_489 x g) := Classical.epsilon_spec h
theorem aux_eq_lem_11619 (g : aux_sym_5046 D.n ℝ) (w : aux_sym_3583 D.n ℝ) : g.map ofReal *ᵥ aux_sym_135 w = aux_sym_135 (g *ᵥ w) :=
  funext fun i => (RingHom.map_mulVec ofRealHom g w i).symm
theorem aux_eq_lem_5899 {g : aux_sym_5046 D.n ℝ} (t : complexDef_122 D (g.map ofReal) x y) : y = g *ᵥ x := by
  have e := t.2
  rw [aux_eq_lem_11619, show aux_sym_135 y - aux_sym_135 (g *ᵥ x) = aux_sym_135 (y - g *ᵥ x) from funext fun i => (ofReal_sub _ _).symm] at e
  have := congrArg (D.aux_sym_905 y *ᵥ ·) e
  beta_reduce at this
  rw [mulVec_mulVec, aux_eq_lem_6851 t.1, smul_mulVec, e, N.MatrixDetNs5.aux_eq_lem_5369, aux_eq_lem_11619] at this
  exact sub_eq_zero.1 (funext fun i => by simpa [aux_sym_135] using congrArg im (congrFun this i))
theorem aux_eq_lem_15097 (R : Type) [CommRing R] (v : aux_sym_3583 D.n ℤ) :
    ad D.L R (fun i => (v i : R)) = (Int.castRingHom R).mapMatrix (ad D.L ℤ v) := by
  ext i j; simp [ad, Matrix.sum_apply, -zsmul_eq_mul]
theorem mono (p : Polynomial ℂ) (h : ∀ ζ : ℂ, 0 ≤ ζ.im → p.eval ζ ≠ 0) : ‖p.eval 0‖ ≤ ‖p.eval I‖ := by
  have k : ∀ s : Multiset ℂ, (∀ r ∈ s, r.im < 0) → ‖(s.map (0 - ·)).prod‖ ≤ ‖(s.map (I - ·)).prod‖ := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      intro h
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, norm_mul, norm_mul]
      refine mul_le_mul ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_) (ih fun a m => h a (Multiset.mem_cons_of_mem m))
        (norm_nonneg _) (norm_nonneg _)
      have := h r (Multiset.mem_cons_self _ _)
      simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, zero_re, zero_im, I_re, I_im]
      linarith
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, (IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (k _ fun r m => not_le.1 fun c => h r c (Polynomial.isRoot_of_mem_roots m)) (norm_nonneg _)
theorem aux_decl_80 (a : D.AuxNs3719) (g : aux_sym_5046 D.n ℂ) (c : Fin a.m → ℂ) (x : aux_sym_3583 D.n ℝ) :
    ∃ p : Polynomial ℂ, ∀ ζ, p.eval ζ = D.aux_sym_9256 (g * D.e2 (a.aux_sym_4347 (ζ • c))) x := by
  have k : aux_sym_9621 (Polynomial.aeval (R := ℂ) (id : ℂ → ℂ)).range fun ζ : ℂ => ζ • c := fun j =>
    (AlgHom.mem_range _).2 ⟨Polynomial.X * Polynomial.C (c j), by rw [map_mul, Polynomial.aeval_X, Polynomial.aeval_C]; rfl⟩
  obtain ⟨p, hp⟩ := (AlgHom.mem_range _).1 (mem_of_subalgebra_complex_lem_2 ((aux_sym_5904.const g).mul (aux_sym_9621.e2 (D := D) (k.aux_decl_322 fun j i => (a.N j i : ℂ)))) x)
  exact ⟨p, fun ζ => Eq.trans (by simp [Polynomial.aeval_fn_apply]) (congrFun hp ζ)⟩
def grw {X : Type} (ν : X → ℝ) (h : ∀ x, 1 ≤ ν x) : Subalgebra ℂ (X → ℂ) where
  carrier := {φ | ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C * ν x ^ c}
  mul_mem' := fun ⟨C, c, p, a⟩ ⟨C', c', p', b⟩ => ⟨C * C', c + c', mul_nonneg p p', fun x => by
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (a x) (b x) (norm_nonneg _) ((norm_nonneg _).trans (a x))⟩
  add_mem' := fun ⟨C, c, p, a⟩ ⟨C', c', p', b⟩ => ⟨C + C', c + c', add_nonneg p p', fun x => by
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((a x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (h x) (by omega)) p))
      ((b x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (h x) (by omega)) p')))⟩
  algebraMap_mem' r := ⟨‖r‖, 0, norm_nonneg _, fun x => by simp⟩
theorem complex_analytic_of_eventually_lem_3 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {f : aux_sym_3583 D.n ℝ → ℂ}
    (h : D.aux_sym_8435 f) {c : E → aux_sym_3583 D.n ℝ} {p : E} (m : ∀ᶠ q in 𝓝 p, c q ∈ D.X)
    (a : AnalyticAt ℂ (fun q => D.co D.y₀ (c q)) p) : AnalyticAt ℂ (fun q => f (c q)) p := by
  obtain ⟨φ, d, e⟩ := h
  obtain ⟨U, h1, h2, h3⟩ := _root_.eventually_nhds_iff.1 (m.and a.eventually_analyticAt)
  have k := d.comp (fun q hq => (h1 q hq).2.differentiableAt.differentiableWithinAt) fun q (hq : q ∈ U) =>
    ⟨_, (h1 q hq).1, rfl⟩
  exact (aux_sym_1335 h2 k.continuousOn (fun q hq v => DifferentiableAt.comp (f := fun t : ℂ => q + t • v) 0
    (k.differentiableAt (h2.mem_nhds (by simpa using hq))) (by fun_prop)) p h3).congr (m.mono fun q hq => (e _ hq).symm)

variable (aux_sym_1524 : auxDef_11238)
include aux_sym_1524
theorem aux_lem_30529 (hx : x ∈ D.X) (a : AuxNs120 D g) (t : complexDef_122 D g x y) : aux_sym_489 x g = y :=
  (((aux_sym_1524 D).2.2 x hx).2.2.2 g y a t).1 _ (aux_lem_340 ⟨y, t⟩)
theorem aux_lem_12298 (hx : x ∈ D.X) (a : AuxNs120 D g) (t : complexDef_122 D g x y) {g' y'} (a' : AuxNs120 D g') :
    complexDef_122 D g' y y' ↔ complexDef_122 D (g' * g) x y' := (((aux_sym_1524 D).2.2 x hx).2.2.2 g y a t).2.1 g' y' a'
theorem aux_sym_8472 (aux_sym_6407 : N.auxDef_13518) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : E → aux_sym_5046 D.n ℂ} {p : E} (hx : x ∈ D.X)
    (aux_sym_5420 : aux_sym_5904 (subalgebraComplexAnalyticDef_2 p) G) (ga : ∀ q, AuxNs120 D (G q)) (t : complexDef_122 D (G p) x y) : (∀ᶠ q in 𝓝 p, complexDef_122 D (G q) x (aux_sym_489 x (G q))) ∧
      Tendsto (fun q => aux_sym_489 x (G q)) (𝓝 p) (𝓝[D.X] y) ∧ AnalyticAt ℂ (fun q => D.co D.y₀ (aux_sym_489 x (G q))) p := by
  obtain ⟨Φ, aux_sym_1240, -, h⟩ := aux_sym_6407 D _ aux_sym_4150 y t.1
  have u := mul_nonsing_inv _ (ga p).1
  have a1 := aux_sym_5904.aux_sym_5420 (A := fun q => (G q * (G p)⁻¹ : aux_sym_5046 D.n ℂ)) (aux_sym_5420.mul (aux_sym_5904.const _))
  have t1 : Tendsto (fun q => G q * (G p)⁻¹) (𝓝 p) (𝓝 1) := by rw [← u]; exact a1.continuousAt.tendsto
  have k : ∀ O ∈ 𝓝[D.X] y, ∀ᶠ q in 𝓝 p, aux_sym_489 x (G q) ∈ O ∧ complexDef_122 D (G q) x (aux_sym_489 x (G q)) ∧
      Φ (G q * (G p)⁻¹ : aux_sym_5046 D.n ℂ) = D.co D.y₀ (aux_sym_489 x (G q)) := fun O hO => (t1.eventually (h O hO)).mono fun q hq => by
    have a2 := aux_sym_2164 (ga q) (aux_lem_273 (ga p) u)
    obtain ⟨y', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := hq a2
    rw [aux_lem_12298 aux_sym_1524 hx (ga p) t a2, nonsing_inv_mul_cancel_right _ _ (ga p).1] at aux_sym_6691
    rw [aux_lem_30529 aux_sym_1524 hx (ga q) aux_sym_6691]; exact ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404.symm⟩
  exact ⟨(k _ univ_mem).mono fun q h => h.2.1, fun O hO => (k O hO).mono fun q h => h.1,
    (aux_sym_1240.comp_of_eq a1 u).congr ((k _ univ_mem).mono fun q h => h.2.2)⟩
variable (a : D.AuxNs3719)
theorem of_complex_lem_42 (z : Fin a.m → ℂ) : AuxNs120 D (D.e2 (a.aux_sym_4347 z)) := (aux_sym_1524 D).1 _ (by
  simp only [AuxStruct54.AuxNs3719.aux_sym_4347, L.sum_eq_of_finset_lem_161, L.aux_sym_8511, aux_eq_lem_15097, pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, ← map_mul, (a.aux_sym_1126 _ _ _).2, map_zero, smul_zero, Finset.sum_const_zero])
theorem aux_eq_lem_2314 {z z' : Fin a.m → ℂ} (h : z + z' = 0) : D.e2 (a.aux_sym_4347 z) * D.e2 (a.aux_sym_4347 z') = 1 := by
  rw [← (aux_sym_1524 D).2.1, h, show a.aux_sym_4347 0 = 0 by simp [AuxStruct54.AuxNs3719.aux_sym_4347], aux_eq_lem_1009]
theorem aux_sym_9676 (M : ℕ) (n : Fin a.m → ℤ) :
    ∃ γ ∈ D.aux_sym_5807 M, auxDef_4889 D.L D.y₀ γ ∧ aux_sym_364 D γ = D.e2 (a.aux_sym_4347 fun j => 2 * M * n j) := by
  obtain ⟨B, hB⟩ : ∃ B : (Fin a.m → ℤ) → aux_sym_5046 D.n ℤ, ∀ n, B n = 1 + (M : ℤ) • ((2 : ℤ) • ad D.L ℤ (∑ j, n j • a.N j) +
    (2 * M : ℤ) • ad D.L ℤ (∑ j, n j • a.N j) ^ 2) := ⟨_, fun _ => rfl⟩
  have e : ∀ n, (Int.castRingHom ℂ).mapMatrix (B n) = D.e2 (a.aux_sym_4347 fun j => 2 * M * n j) := fun n => by
    rw [show (a.aux_sym_4347 fun j => 2 * M * n j) = (2 * M : ℂ) • fun i => ((∑ j, n j • a.N j) i : ℂ) by
      ext i; simp [AuxStruct54.AuxNs3719.aux_sym_4347, Finset.mul_sum, mul_assoc], AuxStruct54.e2, L.aux_sym_8511, aux_eq_lem_15097, hB, map_add, map_one, map_zsmul,
      map_add, map_zsmul, map_zsmul, map_pow, smul_pow]
    module
  have inj : Function.Injective ((Int.castRingHom ℂ).mapMatrix : aux_sym_5046 D.n ℤ →+* aux_sym_5046 D.n ℂ) :=
    Matrix.map_injective Int.cast_injective
  have i : ∀ n n', n + n' = 0 → B n * B n' = 1 := fun n n' h => inj (by
    rw [map_mul, e, e, map_one]
    exact aux_eq_lem_2314 aux_sym_1524 a (funext fun j => by
      rw [Pi.add_apply, ← mul_add, ← Int.cast_add, show n j + n' j = 0 from congrFun h j]; simp))
  have m : ∀ n, ∀ x ∈ D.X, (B n).map (Int.cast : ℤ → ℝ) *ᵥ x ∈ D.X := fun n x hx => by
    obtain ⟨y, t⟩ := a.pos (fun j => 2 * M * n j) (fun j => by simp) x hx
    have t' : complexDef_122 D (((B n).map (Int.cast : ℤ → ℝ)).map ofReal) x y := by
      rw [show ((B n).map (Int.cast : ℤ → ℝ)).map ofReal = _ from e n]; exact t
    exact aux_eq_lem_5899 t' ▸ t.1
  have ia : auxDef_4889 D.L D.y₀ ⟨B n, B (-n), i _ _ (add_neg_cancel n), i _ _ (neg_add_cancel n)⟩ := ⟨fun x => inj (by
    rw [map_mul, map_mul, ← aux_eq_lem_15097, ← aux_eq_lem_15097, e, (of_complex_lem_42 aux_sym_1524 a _).2, ← e]
    congr 2; exact funext fun i => (RingHom.map_mulVec (Int.castRingHom ℂ) (B n) x i).symm),
    Set.Subset.antisymm (Set.image_subset_iff.2 (m n)) fun x hx => ⟨_, m (-n) x hx, (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x)
      (L.aux_eq_lem_10532 (R := ℝ) ⟨B n, B (-n), i _ _ (add_neg_cancel n), i _ _ (neg_add_cancel n)⟩).1).trans (one_mulVec x))⟩⟩
  exact ⟨_, Subgroup.subset_closure ⟨ia, fun i j => by
    simp only [hB, add_sub_cancel_left]; exact Dvd.intro _ rfl⟩, ia, e n⟩
variable (cn : auxDef_10560)
include cn
theorem norm_eq_of_complex_lem_15 {z : Fin a.m → ℂ} (hx : x ∈ D.X) (t : D.aux_sym_1065 (a.aux_sym_4347 z) x y) :
    aux_decl_156 D y * ‖D.aux_sym_9256 (D.e2 (a.aux_sym_4347 z)) x‖ ^ 2 = ‖D.aux_sym_9256 (aux_sym_6806 D x * D.e2 (a.aux_sym_4347 (-star z + z))) x‖ := by
  have e : (D.e2 (a.aux_sym_4347 z)).map star = D.e2 (a.aux_sym_4347 (star z)) := by
    have e1 : (starRingEnd ℂ).mapMatrix (ad D.L ℂ (a.aux_sym_4347 z)) = ad D.L ℂ (a.aux_sym_4347 (star z)) := by
      ext i j; simp [ad, AuxStruct54.AuxNs3719.aux_sym_4347, Matrix.sum_apply]
    change (starRingEnd ℂ).mapMatrix _ = _
    rw [AuxStruct54.e2, AuxStruct54.e2, map_add, map_add, map_one, ← e1, ← map_pow]
    congr 1; ext i j; simp [map_ofNat]
  rw [((cn D).1 _ (of_complex_lem_42 aux_sym_1524 a z) x hx y t).2.2, e, inv_eq_right_inv (aux_eq_lem_2314 aux_sym_1524 a (add_neg_cancel _)), (aux_sym_1524 D).2.1, mul_assoc]
theorem low {z : Fin a.m → ℂ} (hz : ∀ j, 0 ≤ (z j).im) (hx : x ∈ D.X) (t : D.aux_sym_1065 (a.aux_sym_4347 z) x y) :
    aux_decl_156 D x ≤ aux_decl_156 D y * ‖D.aux_sym_9256 (D.e2 (a.aux_sym_4347 z)) x‖ ^ 2 := by
  obtain ⟨p, hp⟩ := aux_decl_80 a (aux_sym_6806 D x) (fun j => (2 * (z j).im : ℝ)) x
  obtain ⟨c1, -, -, c2, C, c, aux_sym_10146, -⟩ := cn D
  have := mono p fun ζ h => by
    obtain ⟨y, t⟩ := a.pos (ζ • fun j => ((2 * (z j).im : ℝ) : ℂ)) (fun j => by
      rw [Pi.smul_apply, smul_eq_mul, im_mul_ofReal]; exact mul_nonneg h (mul_nonneg zero_le_two (hz j))) x hx
    obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := c1 _ (of_complex_lem_42 aux_sym_1524 a _) x hx y t
    rw [hp, aux_sym_6691]
    refine mul_ne_zero (fun c => ?_) aux_sym_8407
    by_cases e : x = y
    · subst e; exact (aux_sym_10146 x hx).1.ne' (by rw [aux_decl_156, c, norm_zero])
    · exact (mul_pos (aux_sym_10146 x hx).1 (aux_sym_10146 y t.1).1).not_gt (by simpa [c] using c2 x hx y t.1 e)
  rwa [hp, hp, zero_smul, show a.aux_sym_4347 0 = 0 by simp [AuxStruct54.AuxNs3719.aux_sym_4347], aux_eq_lem_1009, mul_one,
    show (I • fun j => ((2 * (z j).im : ℝ) : ℂ)) = -star z + z by
      ext j; apply Complex.ext <;> simp [two_mul], ← norm_eq_of_complex_lem_15 aux_sym_1524 a cn hx t] at this
omit aux_sym_1524 in
theorem norm_le_lem_110 : ∃ (B : ℝ) (b : ℕ), 0 ≤ B ∧ ∀ z, ∀ x ∈ D.X, ‖D.aux_sym_9256 (D.e2 (a.aux_sym_4347 z)) x‖ ≤ B * (1 + ‖z‖) ^ b := by
  obtain ⟨C, c, aux_sym_10146, -⟩ := (cn D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (aux_sym_10146 _ aux_sym_4150).2.2.2.2
  have k : aux_sym_9621 (grw (fun p : (Fin a.m → ℂ) × D.X => 1 + ‖p.1‖) fun p => by simp) Prod.fst := fun j =>
    ⟨1, 1, zero_le_one, fun p => by linarith [norm_le_pi_norm p.1 j]⟩
  obtain ⟨B, b, aux_sym_9577, hB⟩ := mem_of_subalgebra_complex_lem_2 ((aux_sym_9621.e2 (D := D) (k.aux_decl_322 fun j i => (a.N j i : ℂ))).mul
    (aux_sym_9621.e2 (v := fun p => D.co D.y₀ p.2.1) fun j => ⟨C, 0, C0, fun p => by
      linarith [norm_le_pi_norm (D.co D.y₀ p.2.1) j, (aux_sym_10146 _ p.2.2).2.2.2.2]⟩)) D.y₀
  exact ⟨B, b, aux_sym_9577, fun z x hx => by rw [eq_of_complex_lem_1033]; exact hB (z, ⟨x, hx⟩)⟩
theorem aux_sym_6938 {f : aux_sym_3583 D.n ℝ → ℂ} (hf : f ∈ D.aux_sym_4913) (k : ℕ) (R : ℝ) : ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ x ∈ D.X, ‖x‖ ≤ R →
    ∀ z y, (∀ j, 0 ≤ (z j).im) → D.aux_sym_1065 (a.aux_sym_4347 z) x y → ‖f y / D.aux_sym_9256 (D.e2 (a.aux_sym_4347 z)) x ^ k‖ ≤ C * (1 + ‖z‖) ^ c := by
  obtain ⟨-, A, e, hA⟩ := hf
  obtain ⟨C, c, aux_sym_10146, -⟩ := (cn D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (aux_sym_10146 _ aux_sym_4150).2.2.2.2
  obtain ⟨B, b, aux_sym_9577, hB⟩ := norm_le_lem_110 a cn
  obtain ⟨T, hT⟩ : ∃ T, T = C * (1 + |R|) ^ c := ⟨_, rfl⟩
  have aux_sym_8380 : 0 ≤ T := by rw [hT]; positivity
  refine ⟨|A| * (1 + T * C * B ^ 2) ^ e * T ^ k, b * 2 * e, by positivity, fun x hx hR z y hz t => ?_⟩
  have h1 := low aux_sym_1524 a cn hz hx t
  have h2 := hB z x hx
  obtain ⟨x1, aux_sym_9368, -, aux_sym_9616, -⟩ := aux_sym_10146 x hx
  obtain ⟨aux_sym_2778, y2, h_step_28263, -⟩ := aux_sym_10146 y t.1
  have h3 : 1 ≤ T * aux_decl_156 D x := aux_sym_9616.trans (by rw [hT]; gcongr; exact hR.trans (le_abs_self R))
  have h0 := hA y t.1
  have aux_sym_3336 := norm_nonneg (D.aux_sym_9256 (D.e2 (a.aux_sym_4347 z)) x)
  rw [norm_div, norm_pow]
  generalize ‖D.aux_sym_9256 (D.e2 (a.aux_sym_4347 z)) x‖ = j at h1 h2 aux_sym_3336
  have h4 : 1 ≤ T * (aux_decl_156 D y * j ^ 2) := h3.trans (mul_le_mul_of_nonneg_left h1 aux_sym_8380)
  have T1 : 1 ≤ T := h3.trans (mul_le_of_le_one_right aux_sym_8380 aux_sym_9368)
  have h5 : 1 ≤ T * j := by
    refine (sq_le_sq₀ zero_le_one (by positivity)).1 ?_
    have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg j) y2) aux_sym_8380
    nlinarith [mul_le_mul_of_nonneg_right T1 (mul_nonneg aux_sym_8380 (sq_nonneg j))]
  have v1 : 1 ≤ (1 + ‖z‖) ^ (b * 2) := one_le_pow₀ (by simp)
  have aux_sym_10106 : 1 + ‖y‖ ≤ (1 + T * C * B ^ 2) * (1 + ‖z‖) ^ (b * 2) := by
    have s1 := mul_le_mul_of_nonneg_left h4 (norm_nonneg y)
    have s2 := mul_le_mul_of_nonneg_left h_step_28263 (mul_nonneg aux_sym_8380 (sq_nonneg j))
    have aux_sym_7098 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ aux_sym_3336 h2 2) (mul_nonneg aux_sym_8380 C0)
    rw [mul_pow, ← pow_mul] at aux_sym_7098
    linarith
  refine div_le_of_le_mul₀ (by positivity) (by positivity) (h0.trans ((mul_le_mul (le_abs_self A)
    (pow_le_pow_left₀ (by positivity) aux_sym_10106 e) (by positivity) (abs_nonneg A)).trans
      ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n := k) h5)).trans_eq ?_)))
  rw [mul_pow, mul_pow, ← pow_mul]; ring

end aux_sym_6671.aux_sym_10665.Y
