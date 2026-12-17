import Proofs.Matrix.MatrixDetTrace55

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.aux_sym_6270
open Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.A Filter Topology
open NormedSpace (exp)
open W (aux_sym_11009)
open aux_sym_10665 (aux_sym_4497 aux_decl_156 aux_sym_6806 auxDef_10560)
open aux_sym_10665.P (aux_decl_406 E aux_sym_4150)
open N (AuxNs120 complexDef_122)
open Z.aux_sym_4567 (aux_lem_24750 aux_lem_4067 aux_sym_6450)

section
variable {n : ℕ} {P A B : aux_sym_5046 n ℂ}
theorem det_eq_lem_33 (p : P * P = P) (b : P * B * P = B * P) : (aux_decl_406 P (A * B)).det = (aux_decl_406 P A).det * (aux_decl_406 P B).det := by
  rw [← det_mul, ← aux_sym_10665.P.aux_lem_31598 p]
  exact congrArg det (aux_sym_10665.P.aux_eq_lem_3567 (by simp only [mul_assoc] at b ⊢; rw [b]))
theorem aux_sym_196 {μ : ℂ} : μ ∈ A.charpoly.roots ↔ ∃ v ≠ 0, A *ᵥ v = μ • v := by
  rw [Polynomial.mem_roots A.charpoly_monic.ne_zero, Polynomial.IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  simp only [sub_mulVec, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm (b := A *ᵥ _)]
theorem ne_zero_of_complex_lem_56 (p : P * P = P) (a : P * A * P = A * P) {μ : ℂ} (m : μ ∈ (aux_decl_406 P A).charpoly.roots) :
    μ = 1 ∨ ∃ v ≠ 0, P *ᵥ v = v ∧ A *ᵥ v = μ • v := by
  obtain ⟨v, v0, e⟩ := aux_sym_196.1 m
  have k := congrArg (P *ᵥ ·) e
  simp only [aux_decl_406, a, mulVec_mulVec, mul_add, mul_sub, ← mul_assoc, p, mul_one, sub_self, add_zero, mulVec_smul] at k
  rw [aux_decl_406, a, add_mulVec, k, sub_mulVec, one_mulVec] at e
  refine (smul_eq_zero.1 (show (μ - 1) • (P *ᵥ v - v) = 0 by linear_combination (norm := module) e)).imp sub_eq_zero.1 fun f => ?_
  rw [← mulVec_mulVec, sub_eq_zero.1 f] at k
  exact ⟨v, v0, sub_eq_zero.1 f, k⟩
theorem aux_lem_26642 (S : Submonoid ℂ) (p : P * P = P) (a : P * A * P = A * P) (h : ∀ μ v, v ≠ 0 → A *ᵥ v = μ • v → μ ∈ S) :
    (aux_decl_406 P A).det ∈ S := by
  rw [det_eq_prod_roots_charpoly]
  exact multiset_prod_mem _ fun μ m => (ne_zero_of_complex_lem_56 p a m).elim (· ▸ one_mem S) fun ⟨v, v0, _, e⟩ => h μ v v0 e
end
theorem aux_lem_12049 {H : AuxStruct54} {P : aux_sym_5046 H.n ℝ → Prop} (o : P 1) (m : ∀ g x, P g → P (g * exp (ad H.L ℝ x))) {g : aux_sym_5046 H.n ℝ} (hg : g ∈ aux_sym_11009 H) :
    P g := by
  refine (isPreconnected_connectedComponentIn.induction₂' (fun a b => P a → P b) (fun a ha => ?_) (fun _ _ _ _ _ _ p r => r ∘ p)
    aux_mem_lem_1225 hg) o
  have u := (aux_sym_2952 ha).1.1
  have c : Tendsto (a⁻¹ * ·) (𝓝[aux_sym_11009 H] a) (𝓝 1) :=
    ((continuous_const.matrix_mul continuous_id).tendsto' a 1 (nonsing_inv_mul a u)).mono_left nhdsWithin_le_nhds
  filter_upwards [c.eventually (aux_sym_3679 univ_mem), self_mem_nhdsWithin] with b k hb
  obtain ⟨x, -, e⟩ := k (aux_sym_2952 (aux_mem_lem_2090 (aux_mem_lem_502 ha) hb)).1
  obtain rfl : a * exp (ad H.L ℝ x) = b := by rw [e, mul_nonsing_inv_cancel_left _ _ u]
  exact ⟨m a x, fun p => by simpa only [mul_assoc, aux_eq_lem_14178, exp_eq_lem_88, mul_one] using m _ (-x) p⟩

variable {H D : AuxStruct54} {φ : Matrix (Fin D.n) (Fin H.n) ℝ} {z : aux_sym_3583 D.n ℝ} {q : ℝ} {x y : aux_sym_3583 H.n ℝ} {a b : ℕ} {g k : aux_sym_5046 D.n ℝ}
  {g' k' : aux_sym_5046 H.n ℝ}
def AuxNs3073 (D : AuxStruct54) {m : ℕ} (φ : Matrix (Fin D.n) (Fin m) ℂ) (P : aux_sym_5046 D.n ℂ) : Prop :=
  P * P = P ∧ ∀ Z, P * ad D.L ℂ (φ *ᵥ Z) * P = ad D.L ℂ (φ *ᵥ Z) * P
structure Lift (H D : AuxStruct54) (φ : Matrix (Fin D.n) (Fin H.n) ℝ) (z : aux_sym_3583 D.n ℝ) (a b : ℕ) (g : aux_sym_5046 D.n ℝ) (g' : aux_sym_5046 H.n ℝ) : Prop where
  aux_sym_5026 : aux_sym_4497 D g ∧ aux_sym_4497 H g'
  aux_sym_5892 : g * φ = φ * g' ∧ g *ᵥ z = z
  j : ∀ y ∈ H.X, aux_sym_10170 D g (φ *ᵥ y + z) ^ b = aux_sym_10170 H g' y ^ a
  st : ∀ P, AuxNs3073 D (φ.map ofReal) P → P * g.map ofReal * P = g.map ofReal * P ∧ (aux_decl_406 P (g.map ofReal)).det = 1
  cm : ∀ T, aux_sym_2962.AuxNs4467.aux_sym_9224 D T → g * T = T * g
theorem aux_decl_833 (i : g * φ = φ * g' ∧ g *ᵥ z = z) (y : aux_sym_3583 H.n ℝ) : g *ᵥ (φ *ᵥ y + z) = φ *ᵥ g' *ᵥ y + z := by
  rw [mulVec_add, aux_sym_6373 i.1, i.2]
namespace aux_sym_9407
variable (h : aux_sym_9407 H D φ z q)
include h
theorem mul (l : Lift H D φ z a b g g') (m : Lift H D φ z a b k k') : Lift H D φ z a b (g * k) (g' * k') where
  aux_sym_5026 := ⟨aux_sym_6450 l.aux_sym_5026.1 m.aux_sym_5026.1, aux_sym_6450 l.aux_sym_5026.2 m.aux_sym_5026.2⟩
  aux_sym_5892 := ⟨aux_lem_7356 l.aux_sym_5892.1 m.aux_sym_5892.1, by rw [← mulVec_mulVec, m.aux_sym_5892.2, l.aux_sym_5892.2]⟩
  j y hy := by
    rw [aux_sym_10170, aux_sym_10170, aux_eq_lem_11993, aux_eq_lem_11993, eq_of_complex_lem_163 m.aux_sym_5026.1 (h.mem y hy), eq_of_complex_lem_163 m.aux_sym_5026.2 hy, mul_pow, mul_pow, m.j y hy, aux_decl_833 m.aux_sym_5892]
    exact congrArg (· * _) (l.j _ (m.aux_sym_5026.2.2 y hy))
  st P p := by
    rw [aux_eq_lem_11993, det_eq_lem_33 p.1 (m.st P p).1, (m.st P p).2, (l.st P p).2, mul_assoc, mul_assoc, ← (m.st P p).1]
    exact ⟨by simp only [← mul_assoc, (l.st P p).1], mul_one _⟩
  cm T t := by rw [mul_assoc, m.cm T t, ← mul_assoc, l.cm T t, mul_assoc]
theorem ex (x : aux_sym_3583 H.n ℝ) : exp (ad D.L ℝ (φ *ᵥ x)) * φ = φ * exp (ad H.L ℝ x) ∧ exp (ad D.L ℝ (φ *ᵥ x)) *ᵥ z = z :=
  ⟨exp_mem_of_subalgebra_lem (AuxNs1221 φ) (h.hom x), funext fun i => by
    have : _ * _ = _ * _ := exp_mem_of_subalgebra_lem (AuxNs1221 (replicateCol (Fin 1) z)) (A := ad D.L ℝ (φ *ᵥ x)) (B := 0)
      (show _ * _ = _ * _ from Matrix.ext fun i j => (congrFun (h.aux_sym_364 x) i).trans (by simp))
    rw [NormedSpace.exp_zero, Matrix.mul_one] at this
    exact congrFun (congrFun this i) 0⟩
variable (cn : auxDef_10560) (bs : D.y₀ = φ *ᵥ H.y₀ + z) (aux_sym_1303 : b * q = a)
include cn bs aux_sym_1303
theorem exp_lem_44 (x : aux_sym_3583 H.n ℝ) : Lift H D φ z a b (exp (ad D.L ℝ (φ *ᵥ x))) (exp (ad H.L ℝ x)) := by
  have d := exp_lem_68 (ad D.L ℝ (φ *ᵥ x))
  have d' := exp_lem_68 (ad H.L ℝ x)
  rw [← complex_eq_lem_106] at d d'
  rw [eq_of_matrix_lem_759] at d
  refine ⟨⟨exp_mem_lem_10 D _, exp_mem_lem_10 H _⟩, h.ex x, fun y hy => ?_, fun P p => ?_, fun T t => exp_mem_of_subalgebra_lem (AuxNs1221 T) (t _)⟩
  · simpa only [one_smul, aux_sym_10170] using h.aux_decl_104 cn bs aux_sym_1303 d d' hy fun t _ => by
      rw [← aux_sym_8511, ← aux_sym_8511, ← mulVec_smul]
      exact ⟨aux_lem_24750 (exp_mem_lem_10 D _).1, aux_lem_24750 (exp_mem_lem_10 H _).1, _, aux_lem_4067 (exp_mem_lem_10 H _) hy,
        aux_decl_833 (h.ex (t • x)) y ▸ aux_lem_4067 (exp_mem_lem_10 D _) (h.mem y hy)⟩
  let S : Subalgebra ℝ (aux_sym_5046 D.n ℝ × aux_sym_5046 D.n ℝ) :=
    { carrier := {M | P * M.1.map ofReal * P = M.1.map ofReal * P}
      mul_mem' := fun {M N} (u : _ = _) (v : _ = _) => show P * (M.1 * N.1).map _ * P = (M.1 * N.1).map _ * P by
        rw [aux_eq_lem_11993, mul_assoc, mul_assoc, ← v]; simp only [← mul_assoc, u]
      add_mem' := fun {M N} (u : _ = _) (v : _ = _) => show P * (M.1 + N.1).map _ * P = (M.1 + N.1).map _ * P by
        rw [Matrix.map_add _ ofReal_add, mul_add, add_mul, add_mul, u, v]
      algebraMap_mem' := fun c => show P * (diagonal fun _ => c).map _ * P = (diagonal fun _ => c).map _ * P by
        rw [diagonal_map ofReal_zero, ← smul_one_eq_diagonal]; simp [p.1] }
  have s : ∀ t : ℝ, _ * _ = _ * _ := fun t => exp_mem_of_subalgebra_lem S (A := t • ad D.L ℝ (φ *ᵥ x)) (B := t • 0) (S.smul_mem (x := (ad D.L ℝ (φ *ᵥ x), 0))
    (show _ * _ = _ * _ by rw [← complex_eq_lem_106, eq_of_matrix_lem_759]; exact p.2 _) t)
  have t := aux_sym_8108 d (show P * 1 * P = P by rw [mul_one, p.1])
  replace t := t.congr_deriv (aux_sym_3853 (((traceLinearMap _ ℂ ℂ).comp ((LinearMap.mulRight ℂ P).comp ((LinearMap.mulLeft ℂ P).comp
    (LinearMap.mulRight ℂ 1)))).comp ((aux_sym_5248 D.L ℂ).comp (φ.map ofReal).mulVecLin)) (fun u v => by
      change trace (P * (ad D.L ℂ (_ *ᵥ _) * 1) * P) = 0
      rw [← aux_sym_6373 (h.complex_eq_zero_lem_24 u).1, aux_eq_lem_5927, mul_one, mul_sub, sub_mul, trace_sub, mul_assoc, mul_assoc, mul_assoc, mul_assoc, ← p.2,
        ← p.2 u, sub_eq_zero]
      simp only [← mul_assoc]
      rw [trace_mul_comm _ P, trace_mul_comm _ P]
      simp only [← mul_assoc, p.1]
      rw [mul_assoc, trace_mul_comm, ← mul_assoc]) (aux_sym_135 x))
  simp only [mul_one] at t
  have := aux_sym_2745 (ψ := fun t => (aux_decl_406 P ((exp (t • ad D.L ℝ (φ *ᵥ x))).map ofReal)).det) fun u _ => ⟨_, t, fun v =>
    (congrArg (fun M => (aux_decl_406 P M).det) (d.2.1 v u)).trans (det_eq_lem_33 p.1 (s u))⟩
  exact ⟨by simpa only [one_smul] using s 1, by simpa [aux_decl_406, p.1] using this⟩
theorem lift (m : g' ∈ aux_sym_11009 H) : ∃ g, Lift H D φ z a b g g' :=
  aux_lem_12049 (P := fun g' => ∃ g, Lift H D φ z a b g g') ⟨_, by simpa only [aux_eq_zero_lem_1359, NormedSpace.exp_zero] using h.exp_lem_44 cn bs aux_sym_1303 0⟩
    (fun _ x ⟨_, l⟩ => ⟨_, h.mul l (h.exp_lem_44 cn bs aux_sym_1303 x)⟩) m
theorem aux_decl_156 (hy : y ∈ H.X) : aux_decl_156 D (φ *ᵥ y + z) ^ b = aux_decl_156 H y ^ a := by
  obtain ⟨v, -, rfl, -⟩ := aux_sym_2787 aux_sym_4150 hy
  have l := h.exp_lem_44 cn bs aux_sym_1303 v
  have p := aux_eq_lem_15060 l.aux_sym_5026.1 (h.mem _ aux_sym_4150)
  have r := aux_eq_lem_15060 l.aux_sym_5026.2 aux_sym_4150
  rw [aux_decl_833 l.aux_sym_5892, aux_sym_10665.aux_decl_156.eq_1 D (φ *ᵥ H.y₀ + z), ← bs, aux_eq_lem_10140 cn aux_sym_4150, bs, norm_one] at p
  rw [aux_sym_10665.aux_decl_156.eq_1 H H.y₀, aux_eq_lem_10140 cn aux_sym_4150, norm_one] at r
  rw [eq_inv_of_mul_eq_one_right p, eq_inv_of_mul_eq_one_right r, inv_pow, inv_pow, pow_right_comm, ← norm_pow, l.j _ aux_sym_4150,
    norm_pow, pow_right_comm]
end aux_sym_9407
end aux_sym_6671.aux_sym_6529.aux_sym_6270
