import Proofs.Matrix.MatrixSubmoduleLinearMap56

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxNs3549
open aux_sym_6671 Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_10278.A aux_sym_6671.aux_sym_6529.aux_sym_6270 Function AuxNs1203
open W (auxDef_194)
open aux_sym_10278 (aux_sym_3395 aux_sym_4509 AuxNs5727 aux_sym_8323 aux_sym_10170)
open aux_sym_10665 (aux_sym_364 auxDef_10560 aux_sym_4497)
open aux_sym_10665.P (aux_sym_4150 aux_sym_9938 aux_sym_8370)
open N (AuxNs120 complexDef_122)
open Z.aux_sym_4567 (aux_lem_24750 aux_lem_4067 aux_eq_lem_9659 aux_lem_27576 aux_eq_lem_5421)
section
variable {H D : AuxStruct54} {φ : Matrix (Fin D.n) (Fin H.n) ℝ} {z : aux_sym_3583 D.n ℝ} {x y : aux_sym_3583 H.n ℝ}
structure aux_sym_3730 (H D : AuxStruct54) (φ : Matrix (Fin D.n) (Fin H.n) ℝ) (z : aux_sym_3583 D.n ℝ) : Prop where
  hom : ∀ x, ad D.L ℝ (φ *ᵥ x) * φ = φ * ad H.L ℝ x
  aux_sym_7755 : ad D.L ℝ z * φ = 0
  mem : ∀ y ∈ H.X, φ *ᵥ y + z ∈ D.X
namespace aux_sym_3730
variable (h : aux_sym_3730 H D φ z)
include h
theorem pm (y : aux_sym_3583 H.n ℝ) : D.pm (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.pm y :=
  have a : D.aux_sym_905 (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.aux_sym_905 y := by
    rw [AuxStruct54.aux_sym_905, AuxStruct54.aux_sym_905, complex_eq_lem_106, complex_eq_lem_106, ← aux_eq_lem_11993, ← aux_eq_lem_11993, aux_sym_5935, Matrix.add_mul, h.hom, h.aux_sym_7755, add_zero]
  aux_eq_lem_2081 _ (aux_eq_lem_11273 (aux_eq_lem_2081 I a) (aux_eq_lem_6751 a))
theorem complex_eq_lem_645 (y : aux_sym_3583 H.n ℝ) : D.aux_sym_905 (φ *ᵥ y + z) *ᵥ aux_sym_135 z = (0 : ℂ) • aux_sym_135 z := by
  rw [aux_eq_lem_7300, aux_sym_5935, add_mulVec, aux_eq_lem_10312 (φ *ᵥ y), mulVec_mulVec, h.aux_sym_7755, zero_mulVec, neg_zero, aux_sym_6513, add_zero, aux_lem_28124, map_zero, zero_smul]
theorem co (hy : y ∈ H.X) (hx : x ∈ H.X) : D.co (φ *ᵥ y + z) (φ *ᵥ x + z) = φ.map ofReal *ᵥ H.co y x := by
  have k := aux_lem_28311 (aux_eq_lem_3490 (aux_lem_7356 (h.pm x) (h.pm y)) (aux_lem_7356 (aux_eq_lem_11273 aux_eq_lem_14783 (h.pm x)) (aux_eq_lem_11273 aux_eq_lem_14783 (h.pm y))))
    (((aux_lem_6194 D).1 _ (h.mem y hy)).2 _ (h.mem x hx)).2.2.1.isUnit (((aux_lem_6194 H).1 _ hy).2 _ hx).2.2.1.isUnit
  rw [AuxStruct54.co, AuxStruct54.co, aux_sym_9407.aux_eq_lem_9298, mulVec_add, (eq_of_complex_lem_859 (h.complex_eq_lem_645 x)).1, aux_sym_6373 (h.pm x), mulVec_smul, ← aux_sym_6373 k]
  simp
theorem aux_sym_4913 (k : aux_sym_8323) {f : aux_sym_3583 D.n ℝ → ℂ} (a : f ∈ D.aux_sym_4913) : (fun y => f (φ *ᵥ y + z)) ∈ H.aux_sym_4913 := by
  obtain ⟨a, C, c, b⟩ := a
  obtain ⟨F, p, r⟩ := ((k D _ (h.mem _ aux_sym_4150)).1 f).1 a
  refine ⟨⟨fun ξ => F (φ.map ofReal *ᵥ ξ), p.comp (LinearMap.toContinuousLinearMap (φ.map ofReal).mulVecLin).differentiableOn
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, h.mem x hx, h.co aux_sym_4150 hx⟩), fun x hx => (r _ (h.mem x hx)).trans (congrArg F (h.co aux_sym_4150 hx))⟩,
    |C| * (1 + ‖z‖ + ‖LinearMap.toContinuousLinearMap φ.mulVecLin‖) ^ c, c, fun y hy => (b _ (h.mem y hy)).trans ?_⟩
  have t : ‖φ *ᵥ y‖ ≤ _ := (LinearMap.toContinuousLinearMap φ.mulVecLin).le_opNorm y
  rw [mul_assoc, ← mul_pow]
  gcongr
  · exact le_abs_self C
  · nlinarith [norm_add_le (φ *ᵥ y) z, norm_nonneg y, norm_nonneg z, norm_nonneg (LinearMap.toContinuousLinearMap φ.mulVecLin)]
theorem aux_lem_14570 : aux_sym_3730 H (aux_sym_8370 (h.mem _ aux_sym_4150)) φ z := ⟨h.hom, h.aux_sym_7755, fun y hy => (aux_sym_10665.P.aux_eq_lem_1843 _).ge (h.mem y hy)⟩
end aux_sym_3730

theorem aux_ne_zero_lem_907 (cn : auxDef_10560) (hz : z ∈ D.X) : ∃ u ∈ D.aux_sym_4913, ∀ y ∈ D.X, u y ≠ 0 ∧ ∀ g, aux_sym_4497 D g →
    u (g *ᵥ y) * aux_sym_10170 D g y = aux_sym_10170 (aux_sym_8370 hz) g y * u y := by
  obtain ⟨G, G', r, r', e, f⟩ := aux_eq_lem_9659 hz
  have i : Is D.L D.L G' G := ⟨mul_eq_one_comm.1 e, r'.1.2⟩
  have f' : D.y₀ = G' *ᵥ z := by rw [← f, i.symm.aux_sym_73]
  have j : ∀ M y, (aux_sym_8370 hz).aux_sym_9256 M y = D.aux_sym_9256 (i.aux_sym_4629 M) (G' *ᵥ y) := fun M y => (i.aux_sym_9256 (m := aux_sym_10665.P.aux_sym_283 hz) (m' := D.mem) f' M y).symm
  have o : ∀ y ∈ D.X, ∀ M, (aux_sym_8370 hz).aux_sym_9256 M y * aux_sym_10170 D G' y = D.aux_sym_9256 (G'.map ofReal * M) y := fun y m M => by
    rw [j, ← eq_of_complex_lem_163 r' m, i.aux_lem_11961, mul_assoc, aux_eq_lem_5421 e, mul_one]
  exact ⟨aux_sym_10170 D G', aux_sym_10665.P.mem_of_complex_lem_2 cn (G'.map ofReal), fun y m => ⟨((cn D).1 _ (aux_lem_24750 r'.1) _ m _ (aux_lem_4067 r' m)).1, fun g p =>
    (eq_of_complex_lem_163 p m _).symm.trans (o y m _).symm⟩⟩

theorem aux_eq_lem_2214 (cn : auxDef_10560) (hz : z ∈ D.X) : aux_sym_10170 D 1 z = 1 := by
  rw [aux_sym_10170, Matrix.map_one _ ofReal_zero ofReal_one, aux_sym_10665.P.aux_eq_lem_13875 cn hz]
theorem aux_eq_zero_lem_1764 : D.co z z = 0 := by
  rw [AuxStruct54.co, (eq_of_complex_lem_859 (s := 0) (by rw [aux_eq_lem_7300, aux_sym_6513, aux_lem_28124, map_zero, zero_smul])).1]; simp

theorem aux_decl_202 (cn : auxDef_10560) {t₀ t u v : aux_sym_3583 D.n ℝ} {g : aux_sym_5046 D.n ℝ} (c₀ : ad D.L ℝ t₀ * φ = 0) (c : ad D.L ℝ t * φ = 0)
    (b : D.y₀ = φ *ᵥ y + t₀) (m : φ *ᵥ y + t ∈ D.X) (m₀ : φ *ᵥ x + t₀ ∈ D.X) (m₁ : φ *ᵥ x + t ∈ D.X)
    (w : D.co D.y₀ (φ *ᵥ y + t) = aux_sym_135 u + I • aux_sym_135 v) (aux_sym_1945 : ad D.L ℝ u * φ = 0) (aux_sym_3836 : ad D.L ℝ v * φ = 0) (a : AuxNs120 D g)
    (f : ∀ s, ad D.L ℝ s * φ = 0 → g *ᵥ s = s) : aux_sym_10170 D g (φ *ᵥ x + t) = aux_sym_10170 D g (φ *ᵥ x + t₀) := by
  obtain ⟨n1, aux_sym_6544, aux_sym_1186⟩ := aux_sym_10665.P.aux_sym_7565 aux_lem_6194 aux_lem_11768 m
  have aux_sym_3055 : ad D.L ℂ (D.co D.y₀ (φ *ᵥ y + t)) * φ.map ofReal = 0 := by
    rw [w, aux_sym_5935, aux_sym_8511, Matrix.add_mul, Matrix.smul_mul, complex_eq_lem_106, complex_eq_lem_106, ← aux_eq_lem_11993, ← aux_eq_lem_11993, aux_sym_1945, aux_sym_3836, Matrix.map_zero _ ofReal_zero,
      smul_zero, add_zero]
  have aux_sym_2416 : ad D.L ℂ (D.co D.y₀ (φ *ᵥ y + t)) * g.map ofReal = g.map ofReal * ad D.L ℂ (D.co D.y₀ (φ *ᵥ y + t)) := by
    rw [(aux_lem_24750 a).2, w, mulVec_add, mulVec_smul, ← eq_of_matrix_lem_759, ← eq_of_matrix_lem_759, f u aux_sym_1945, f v aux_sym_3836]
  have e1 : aux_sym_10665.P.E D (φ *ᵥ y + t) * φ.map ofReal = φ.map ofReal := by
    rw [aux_sym_10665.P.E, AuxStruct54.e2, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, pow_two, Matrix.mul_assoc, aux_sym_3055]; simp
  have e2 : aux_sym_10665.P.E D (φ *ᵥ y + t) * g.map ofReal = g.map ofReal * aux_sym_10665.P.E D (φ *ᵥ y + t) :=
    aux_eq_lem_3490 (aux_eq_lem_3490 aux_eq_lem_14783 aux_sym_2416) (aux_eq_lem_2081 _ (aux_eq_lem_6751 aux_sym_2416))
  generalize aux_sym_10665.P.E D (φ *ᵥ y + t) = N at n1 aux_sym_6544 aux_sym_1186 e1 e2
  have k : ∀ M y, D.aux_sym_9256 (N * M) y = D.aux_sym_9256 M y := fun M y => by rw [AuxStruct54.aux_sym_9256, AuxStruct54.aux_sym_9256, ← mul_assoc _ N, aux_sym_1186]
  have d : ∀ y, aux_sym_135 (φ *ᵥ y + t) - N *ᵥ aux_sym_135 (φ *ᵥ y + t₀) = aux_sym_135 t - N *ᵥ aux_sym_135 t₀ := fun y => by
    rw [aux_sym_9407.aux_eq_lem_9298, aux_sym_9407.aux_eq_lem_9298, mulVec_add, mulVec_mulVec, e1, add_sub_add_left_eq_sub]
  have o : ∀ {s}, ad D.L ℝ s * φ = 0 → ∀ y, ad D.L ℂ (aux_sym_135 (φ *ᵥ y)) *ᵥ aux_sym_135 s = 0 := fun e y => by
    rw [complex_eq_lem_106, ← eq_of_matrix_lem_759, aux_eq_lem_10312, mulVec_mulVec, e, zero_mulVec, neg_zero, aux_lem_28124, map_zero]
  have r : ∀ y, D.aux_sym_905 (φ *ᵥ y + t) *ᵥ (aux_sym_135 t - N *ᵥ aux_sym_135 t₀) = D.aux_sym_905 t *ᵥ (aux_sym_135 t - N *ᵥ aux_sym_135 t₀) := fun y => by
    have := n1.2 (aux_sym_135 (φ *ᵥ y))
    rw [show N *ᵥ aux_sym_135 (φ *ᵥ y) = aux_sym_135 (φ *ᵥ y) by rw [eq_of_matrix_lem_759, mulVec_mulVec, e1]] at this
    rw [AuxStruct54.aux_sym_905, aux_sym_9407.aux_eq_lem_9298, ← eq_of_matrix_lem_759, aux_sym_5935, add_mulVec, mulVec_sub, o c, aux_sym_6373 this.symm, o c₀, mulVec_zero, sub_zero, zero_add, AuxStruct54.aux_sym_905]
  have p := aux_sym_6544.2
  rw [b, d] at p
  have q : D.aux_sym_905 (φ *ᵥ y + t) *ᵥ (aux_sym_135 t - N *ᵥ aux_sym_135 t₀) = I • (aux_sym_135 t - N *ᵥ aux_sym_135 t₀) := by
    rw [← p, mulVec_mulVec, aux_sym_10665.P.aux_eq_lem_6851 m, smul_mulVec]
  have := aux_sym_10665.P.aux_eq_lem_16433 aux_lem_6194 aux_lem_11768 m₀ n1 (y' := φ *ᵥ x + t) ⟨m₁, by
    rw [d, (eq_of_complex_lem_859 ((r x).trans ((r y).symm.trans q))).2, ← (eq_of_complex_lem_859 q).2, p]⟩ (g.map ofReal)
  rw [← e2, k, ← mul_one N, k, aux_sym_10665.P.aux_eq_lem_13875 cn m₀, mul_one] at this
  exact this.symm

theorem aux_lt_lem_951 (hz : z ∈ D.X) {v : aux_sym_3583 D.n ℝ} (e : ad D.L ℝ z *ᵥ v = 0) (n : v ≠ 0) : v ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v < 0 := by
  have := (aux_sym_10665.P.aux_sym_283 hz).2.dotProduct_mulVec_pos n
  rwa [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, e, mulVec_zero,
    smul_zero, add_zero, dotProduct_neg, neg_pos] at this
theorem aux_lt_lem_350 {q : ℝ} (h : aux_sym_9407 H D φ z q) (n : H.y₀ ≠ 0) : 0 < q := by
  have a := aux_lt_lem_951 (h.mem _ aux_sym_4150) (v := φ *ᵥ H.y₀) (by rw [aux_sym_6373 (h.aux_sym_2692 _), aux_sym_6513, mulVec_zero])
    fun e => n (h.inj (e.trans (mulVec_zero φ).symm))
  rw [← vecMul_transpose φ, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, h.aux_sym_9261, smul_mulVec, dotProduct_smul] at a
  exact pos_of_mul_neg_left a (aux_lt_lem_951 aux_sym_4150 (aux_sym_6513 _) n).le
end

section
variable {H D : AuxStruct54} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {γ : aux_sym_5527 D.n}
theorem aux_lem_3031 (f : ∀ t, ad D.L ℚ t * φ = 0 → aux_sym_5088 γ *ᵥ t = t) (t : aux_sym_3583 D.n ℝ) (c : ad D.L ℝ t * aux_sym_4062 φ = 0) : aux_sym_7426 ℝ γ *ᵥ t = t :=
  (aux_lem_31391 (U := LinearMap.eqLocus (aux_sym_3395 γ).mulVecLin LinearMap.id) (W := LinearMap.eqLocus (aux_sym_7426 ℝ γ).mulVecLin LinearMap.id)).2
    (fun x (e : aux_sym_3395 γ *ᵥ x = x) => show aux_sym_7426 ℝ γ *ᵥ aux_sym_8218 x = aux_sym_8218 x by rw [← aux_sym_6386, eq_of_matrix_lem_481, e]) (aux_lem_33201.2 fun l => f _ (Matrix.ext fun i j => by
      have := congrFun (aux_eq_lem_3564 (L := D.L) l t (φ *ᵥ Pi.single j 1)) i
      rw [← eq_of_matrix_lem_481, mulVec_mulVec, c, zero_mulVec, mulVec_mulVec, mulVec_single_one] at this
      exact this.symm.trans (map_zero l)))
theorem aux_eq_lem_58 (s : auxDef_194 H) (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (n : φ ≠ 0) : φ.rank = H.n := by
  have k : LinearMap.ker φ.mulVecLin = ⊥ := (s.2 _ fun x y (e : φ *ᵥ y = 0) => show φ *ᵥ _ = 0 by
    rw [← aux_sym_6373 (a x).symm, e, mulVec_zero]).resolve_right fun t => n (mulVec_injective (funext fun v =>
      (show φ *ᵥ v = 0 from t.ge Submodule.mem_top).trans (zero_mulVec v).symm))
  have := φ.mulVecLin.finrank_range_add_finrank_ker
  rwa [k, finrank_bot, add_zero, Module.finrank_fin_fun] at this
theorem aux_eq_zero_lem_1274 (s : auxDef_194 H) {q : ℚ} (n : φ = 0) (k : φᵀ * aux_sym_9261 D.L ℚ * φ = q • aux_sym_9261 H.L ℚ) : q = 0 := by
  have : NeZero H.n := ⟨(aux_sym_6529.aux_sym_7990.aux_sym_10535 s).ne'⟩
  rw [n, Matrix.mul_zero] at k
  exact (smul_eq_zero.1 k.symm).resolve_right fun e => det_ne_zero_lem_7 (R := ℚ) H.mem (by rw [e, det_zero])
end

variable {D D' : AuxStruct54} {m : ℕ} {E : Fin m → AuxStruct54} {π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ} {ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ}
  {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {z : aux_sym_3583 D'.n ℝ} {y : aux_sym_3583 D.n ℝ} {j : Fin m} {q : ℚ}
variable (π ι α z j) in
def aux_sym_5955 (y : aux_sym_3583 D.n ℝ) : aux_sym_3583 D'.n ℝ := aux_sym_4062 α *ᵥ (y - aux_sym_4062 (ι j) *ᵥ aux_sym_4062 (π j) *ᵥ y) + z
theorem aux_decl_399 (y x) : aux_sym_4062 α *ᵥ (aux_sym_4062 (ι j) *ᵥ x + (y - aux_sym_4062 (ι j) *ᵥ aux_sym_4062 (π j) *ᵥ y)) + z = aux_sym_4062 (α * ι j) *ᵥ x + aux_sym_5955 π ι α z j y := by
  rw [mulVec_add, mulVec_mulVec x, aux_eq_lem_15563, add_assoc, aux_sym_5955]
variable (π ι j) in
theorem aux_decl_131 (y) : aux_sym_4062 α *ᵥ y + z = aux_sym_4062 (α * ι j) *ᵥ aux_sym_4062 (π j) *ᵥ y + aux_sym_5955 π ι α z j y := by rw [← aux_decl_399, add_sub_cancel]
variable (c : AuxNs399 D E π ι)
include c
theorem aux_sym_6641 (x y) : aux_sym_4062 (π j) *ᵥ (aux_sym_4062 (ι j) *ᵥ x + (y - aux_sym_4062 (ι j) *ᵥ aux_sym_4062 (π j) *ᵥ y)) = x := by
  rw [mulVec_add, mulVec_sub, mulVec_mulVec x, mulVec_mulVec _ (aux_sym_4062 (π j)), c.o', one_mulVec, one_mulVec, sub_self, add_zero]
theorem aux_sym_4129 {i} (n : i ≠ j) (x y) : aux_sym_4062 (π i) *ᵥ (aux_sym_4062 (ι j) *ᵥ x + (y - aux_sym_4062 (ι j) *ᵥ aux_sym_4062 (π j) *ᵥ y)) = aux_sym_4062 (π i) *ᵥ y := by
  rw [mulVec_add, mulVec_sub, mulVec_mulVec x, mulVec_mulVec _ (aux_sym_4062 (π i)), c.z' i j n, zero_mulVec, zero_mulVec, sub_zero, zero_add]
theorem aux_decl_27 (l : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) (j x) :
    α * ι j * ad (E j).L ℚ x = ad D'.L ℚ ((α * ι j) *ᵥ x) * (α * ι j) := by
  rw [← mulVec_mulVec, ← Matrix.mul_assoc, ← l, Matrix.mul_assoc, Matrix.mul_assoc, c.aux_sym_5555, mulVec_mulVec, c.o, one_mulVec]
variable (h : aux_sym_3730 D D' (aux_sym_4062 α) z)
include h
theorem aux_sym_173 {u} (e : aux_sym_4062 (π j) *ᵥ u = 0) : ad D'.L ℝ (aux_sym_4062 α *ᵥ u) * aux_sym_4062 (α * ι j) = 0 := by
  rw [aux_eq_lem_15563, ← Matrix.mul_assoc, h.hom, Matrix.mul_assoc, c.aux_sym_1630, e, aux_eq_zero_lem_1359, Matrix.mul_zero, Matrix.mul_zero]
theorem aux_sym_10075 (j y) : ad D'.L ℝ (aux_sym_5955 π ι α z j y) * aux_sym_4062 (α * ι j) = 0 := by
  rw [aux_sym_5955, aux_sym_5935, Matrix.add_mul, aux_sym_173 c h (by simpa using aux_sym_6641 c (j := j) 0 y), aux_eq_lem_15563, ← Matrix.mul_assoc, h.aux_sym_7755, Matrix.zero_mul, add_zero]
theorem aux_sym_4469 (hy : y ∈ D.X) (x) (hx : x ∈ (E j).X) : aux_sym_4062 (α * ι j) *ᵥ x + aux_sym_5955 π ι α z j y ∈ D'.X := by
  rw [← aux_decl_399]; exact h.mem _ ((c.aux_sym hy j).mem x hx)
variable (l : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) (k : (α * ι j)ᵀ * aux_sym_9261 D'.L ℚ * (α * ι j) = q • aux_sym_9261 (E j).L ℚ)
include l k
theorem aux_sym_9022 (n : α * ι j ≠ 0) : aux_sym_9407 (E j) D' (aux_sym_4062 (α * ι j)) (aux_sym_5955 π ι α z j D.y₀) q :=
  aux_lem_16372 (aux_eq_lem_58 (c.s j) (aux_decl_27 c l j) n) (aux_decl_27 c l j) (fun x => by rw [← eq_of_matrix_lem_481, mulVec_mulVec, aux_sym_10075 c h, zero_mulVec]) (aux_sym_4469 c h aux_sym_4150) k
theorem aux_sym_4426 : 0 ≤ q := by
  by_cases n : α * ι j = 0
  · exact (aux_eq_zero_lem_1274 (c.s j) n k).ge
  · exact_mod_cast (aux_lt_lem_350 (aux_sym_9022 c h l k n) (c.s j).1).le
theorem aux_sym_62 (cn : auxDef_10560) (aux_sym_9570 : aux_sym_6529.auxDef_4023) (bs : D'.y₀ = aux_sym_4062 α *ᵥ D.y₀ + z) {γ : aux_sym_5527 D'.n} {δ : aux_sym_5527 (E j).n} {a b n : ℕ} (aux_sym_1303 : (b : ℝ) * q = a)
    (aux_sym_9054 : D'.n ≤ n) (g : γ ∈ D'.aux_sym_5807 3) (d : δ ∈ (E j).aux_sym_5807 3) (e : aux_sym_5088 γ * (α * ι j) = α * ι j * aux_sym_5088 δ)
    (f : ∀ t, ad D'.L ℚ t * (α * ι j) = 0 → aux_sym_5088 γ *ᵥ t = t) (hy : y ∈ D.X) :
    aux_sym_7426 ℝ γ *ᵥ (aux_sym_4062 α *ᵥ y + z) = aux_sym_4062 α *ᵥ (aux_sym_4062 (ι j) *ᵥ aux_sym_47 δ (aux_sym_4062 (π j) *ᵥ y) + (y - aux_sym_4062 (ι j) *ᵥ aux_sym_4062 (π j) *ᵥ y)) + z ∧
      aux_sym_10170 D' (aux_sym_7426 ℝ γ) (aux_sym_4062 α *ᵥ y + z) ^ (b * n.factorial) = aux_sym_10170 (E j) (aux_sym_7426 ℝ δ) (aux_sym_4062 (π j) *ᵥ y) ^ (a * n.factorial) := by
  have e' := aux_eq_lem_14826 (D := E j) (D' := D') e
  refine ⟨by rw [aux_decl_399, aux_decl_131 π ι j]; exact aux_decl_833 ⟨e', aux_lem_3031 f _ (aux_sym_10075 c h j y)⟩ _, ?_⟩
  by_cases n0 : α * ι j = 0
  · rw [n0] at f
    rw [aux_eq_zero_lem_1274 (c.s j) n0 k, Rat.cast_zero, mul_zero] at aux_sym_1303
    rw [show aux_sym_7426 ℝ γ = 1 from aux_sym_4537 fun v => (aux_lem_3031 f v (by
      rw [show aux_sym_4062 (0 : Matrix (Fin D'.n) (Fin (E j).n) ℚ) = 0 from Matrix.map_zero _ Rat.cast_zero, Matrix.mul_zero])).trans
        (one_mulVec v).symm, aux_eq_lem_2214 cn (h.mem y hy), Nat.cast_eq_zero.1 aux_sym_1303.symm, one_pow, zero_mul, pow_zero]
  have b' : D'.y₀ = aux_sym_4062 (α * ι j) *ᵥ (E j).y₀ + aux_sym_5955 π ι α z j D.y₀ := by rw [bs, aux_decl_131 π ι j, c.b j]
  have hx := aux_sym_41 (c.h j) hy
  have aux_sym_2778 := (c.aux_sym hy j).mem _ aux_sym_4150
  obtain ⟨u, v, w⟩ := aux_sym_9828 (D.co D.y₀ (aux_sym_4062 (ι j) *ᵥ (E j).y₀ + (y - aux_sym_4062 (ι j) *ᵥ aux_sym_4062 (π j) *ᵥ y)))
  have o := aux_sym_8282 (c.h j) aux_sym_4150 aux_sym_2778
  rw [aux_sym_6641 c, ← c.b j, aux_eq_zero_lem_1764, w, mulVec_add, mulVec_smul, ← eq_of_matrix_lem_759, ← eq_of_matrix_lem_759] at o
  rw [aux_decl_131 π ι j, aux_decl_202 cn (aux_sym_10075 c h j _) (aux_sym_10075 c h j y) b' (aux_sym_4469 c h hy _ aux_sym_4150) (aux_sym_4469 c h aux_sym_4150 _ hx) (aux_sym_4469 c h hy _ hx)
    (u := aux_sym_4062 α *ᵥ u) (v := aux_sym_4062 α *ᵥ v) (by rw [bs, ← aux_decl_399, h.co aux_sym_4150 aux_sym_2778, w, mulVec_add, mulVec_smul, eq_of_matrix_lem_759, eq_of_matrix_lem_759])
    (aux_sym_173 c h (funext fun i => by simpa [aux_sym_135] using congrArg re (congrFun o.symm i)))
    (aux_sym_173 c h (funext fun i => by simpa [aux_sym_135] using congrArg im (congrFun o.symm i))) (aux_lem_27576 (la g)).1 (aux_lem_3031 f)]
  exact aux_sym_6144 (aux_sym_9022 c h l k n0) cn b' aux_sym_1303 g (aux_decl_44 aux_sym_9570 (c.s j) (aux_eq_lem_58 (c.s j) (aux_decl_27 c l j) n0) (aux_decl_27 c l j) g e fun y t => aux_sym_9938 (la d) t)
    ⟨e', aux_lem_3031 f _ (aux_sym_10075 c h j _)⟩ aux_sym_9054 hx
omit l k in
theorem all (cn : auxDef_10560) {K : Subgroup (aux_sym_5527 D'.n)} (aux_sym_5026 : ∀ β ∈ K, aux_sym_4497 D' (aux_sym_7426 ℝ β)) {b : ℕ} {a : Fin m → ℕ} {γ : Fin m → aux_sym_5527 D'.n}
    {δ : ∀ j, aux_sym_5527 (E j).n} (g : ∀ j, γ j ∈ K) (d : ∀ j, δ j ∈ (E j).aux_sym_5807 3) (o : ∀ j, ∀ y ∈ D.X, aux_sym_7426 ℝ (γ j) *ᵥ (aux_sym_4062 α *ᵥ y + z) =
      aux_sym_4062 α *ᵥ (aux_sym_4062 (ι j) *ᵥ aux_sym_47 (δ j) (aux_sym_4062 (π j) *ᵥ y) + (y - aux_sym_4062 (ι j) *ᵥ aux_sym_4062 (π j) *ᵥ y)) + z ∧
      aux_sym_10170 D' (aux_sym_7426 ℝ (γ j)) (aux_sym_4062 α *ᵥ y + z) ^ b = aux_sym_10170 (E j) (aux_sym_7426 ℝ (δ j)) (aux_sym_4062 (π j) *ᵥ y) ^ a j) (hy : y ∈ D.X) (s : Finset (Fin m)) :
    ∃ β ∈ K, ∃ x ∈ D.X, (∀ j, aux_sym_4062 (π j) *ᵥ x = if j ∈ s then aux_sym_47 (δ j) (aux_sym_4062 (π j) *ᵥ y) else aux_sym_4062 (π j) *ᵥ y) ∧
      aux_sym_7426 ℝ β *ᵥ (aux_sym_4062 α *ᵥ y + z) = aux_sym_4062 α *ᵥ x + z ∧
      aux_sym_10170 D' (aux_sym_7426 ℝ β) (aux_sym_4062 α *ᵥ y + z) ^ b = ∏ j ∈ s, aux_sym_10170 (E j) (aux_sym_7426 ℝ (δ j)) (aux_sym_4062 (π j) *ᵥ y) ^ a j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, y, hy, by simp, by rw [aux_eq_lem_9070, one_mulVec], by rw [aux_eq_lem_9070, aux_eq_lem_2214 cn (h.mem y hy), one_pow]; rfl⟩
  | insert j s n ih =>
    obtain ⟨β, aux_sym_8407, x, hx, p, r, t⟩ := ih
    have pj := (p j).trans (if_neg n)
    refine ⟨γ j * β, mul_mem (g j) aux_sym_8407, _, (c.aux_sym hx j).mem _ (aux_sym_9938 (la (d j)) (aux_sym_41 (c.h j) hx)), fun i => ?_,
      by rw [aux_eq_lem_4990, ← mulVec_mulVec, r, (o j x hx).1], ?_⟩
    · by_cases e : i = j
      · subst e; rw [aux_sym_6641 c, pj, if_pos (Finset.mem_insert_self _ _)]
      · rw [aux_sym_4129 c e, p i]; simp [e]
    · rw [Finset.prod_insert n, ← t, ← pj, ← (o j x hx).2, ← r, ← mul_pow, aux_sym_10170, aux_eq_lem_4990, aux_eq_lem_11993, eq_of_complex_lem_163 (aux_sym_5026 β aux_sym_8407) (h.mem y hy)]
      rfl
omit k in
theorem aux_sym_216 (cn : auxDef_10560) (aux_sym_6806 : aux_sym_8323) (aux_sym_9570 : aux_sym_6529.auxDef_4023) {M b n T W : ℕ} (aux_sym_7414 : 3 ∣ M) {q : Fin m → ℚ} {a : Fin m → ℕ}
    (aux_sym_5119 : ∀ j, (α * ι j)ᵀ * aux_sym_9261 D'.L ℚ * (α * ι j) = q j • aux_sym_9261 (E j).L ℚ) (aux_sym_1303 : ∀ j, (b : ℝ) * q j = a j) (aux_sym_9054 : D'.n ≤ n)
    (aux_sym_6784 : ∀ j, a j * n.factorial ≤ T) {Γ : Subgroup (aux_sym_5527 D.n)} (t : ∀ β ∈ Γ, auxDef_4889 D.L D.y₀ β ∧ ∀ j, ∃ δ ∈ (E j).aux_sym_5807 3,
      aux_sym_3395 δ * π j = π j * aux_sym_3395 β ∧ ∃ γ ∈ D'.aux_sym_5807 M, aux_sym_5088 γ * (α * ι j) = α * ι j * aux_sym_5088 δ ∧ ∀ t, ad D'.L ℚ t * (α * ι j) = 0 → aux_sym_5088 γ *ᵥ t = t)
    {Ξ : Set (aux_sym_3583 D.n ℝ)} (s : Ξ ⊆ D.X) (aux_sym_4243 : ∀ j, ∃ g ∈ AuxNs1597 (E j) ((E j).aux_sym_5807 3) W, ∀ y ∈ Ξ, g (aux_sym_4062 (π j) *ᵥ y) ≠ 0) :
    ∃ G, D.aux_sym_8435 G ∧ (∀ y ∈ Ξ, G y ≠ 0) ∧ ∀ w f, D'.AuxStruct153 M (b * n.factorial * W * w) f →
      aux_sym_4509 D Γ 1 (T * W * w) fun y => G y ^ w * f (aux_sym_4062 α *ᵥ y + z) := by
  choose g g1 g2 using aux_sym_4243
  obtain ⟨u, u1, aux_sym_8753⟩ := aux_ne_zero_lem_907 cn (h.mem _ aux_sym_4150)
  have G : ((fun y => u (aux_sym_4062 α *ᵥ y + z)) ^ (b * n.factorial * W) * ∏ j, (fun y => g j (aux_sym_4062 (π j) *ᵥ y)) ^ (T - a j * n.factorial)) ∈
      aux_sym_10665.P.aux_sym_10006 D := mul_mem (pow_mem (h.aux_sym_4913 aux_sym_6806 u1) _) (prod_mem fun j _ => pow_mem (aux_sym_5455 (c.h j) (c.b j) (g1 j).1) _)
  refine ⟨_, G.1, fun y m => ?_, fun w f p => aux_sym_2220.2 ⟨mul_mem (s := aux_sym_10665.P.aux_sym_10006 D) (pow_mem G w) (h.aux_sym_4913 aux_sym_6806 p.1), fun β i y hy => ?_⟩⟩
  · simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]
    exact mul_ne_zero (pow_ne_zero _ (aux_sym_8753 _ (h.mem y (s m))).1) (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (g2 j y m))
  choose δ d r γ aux_sym_7635 aux_sym_4725 aux_sym_5959 using (t β i).2
  obtain ⟨β', aux_sym_8407, x, hx, e1, e2, aux_sym_7858⟩ := all c h.aux_lem_14570 cn (K := D'.aux_sym_5807 M) (fun β i => aux_lem_27576 (la (aux_mem_lem_771 _ i))) aux_sym_7635 d (fun j y hy =>
    aux_sym_62 c h.aux_lem_14570 l (aux_sym_5119 j) cn aux_sym_9570 rfl (aux_sym_1303 j) aux_sym_9054 (aux_mem_lem_771 _ (aux_sym_10111 aux_sym_7414 (aux_sym_7635 j))) (d j) (aux_sym_4725 j) (aux_sym_5959 j) hy) hy Finset.univ
  simp only [Finset.mem_univ, if_true] at e1
  obtain rfl : x = aux_sym_47 β y := (c.p x hx).symm.trans ((Finset.sum_congr rfl fun j _ => by rw [e1 j]).trans (c.aux_eq_lem_6100 (t β i).1 r hy).symm)
  replace e2 : aux_sym_7426 ℝ β' *ᵥ (aux_sym_4062 α *ᵥ y + z) = aux_sym_4062 α *ᵥ aux_sym_47 β y + z := e2
  have f1 : f (aux_sym_7426 ℝ β' *ᵥ (aux_sym_4062 α *ᵥ y + z)) = D'.aux_sym_9256 (aux_sym_364 D' β') _ ^ _ * _ := p.2 β' aux_sym_8407 _ (h.mem y hy)
  have f2 := congrArg (· ^ (b * n.factorial)) ((aux_sym_8753 _ (h.mem y hy)).2 _ (aux_lem_27576 (la aux_sym_8407)))
  simp only [mul_pow] at f2
  replace f2 := f2.trans (congrArg (· * _) aux_sym_7858)
  have aux_sym_2616 := fun j => (g1 j).2 _ (d j) _ (aux_sym_41 (c.h j) hy)
  simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, e1, aux_sym_2616, c.prod_eq_lem_130 r hy, ← e2, f1]
  simp only [aux_eq_lem_10805, aux_sym_10170] at f2 ⊢
  generalize D'.aux_sym_9256 _ (aux_sym_4062 α *ᵥ y + z) = J at f2 ⊢
  have aux_sym_9157 : ∀ v : Fin m → ℂ, (∏ j, v j ^ (a j * n.factorial)) ^ W * ∏ j, (v j ^ W) ^ (T - a j * n.factorial) = (∏ j, v j) ^ (T * W) :=
    fun v => by
      rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by rw [pow_right_comm, ← pow_add, Nat.add_sub_cancel' (aux_sym_6784 j), ← pow_mul, mul_comm]
  rw [pow_mul J _ w, pow_mul _ (T * W) w, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, ← aux_sym_9157]
  simp only [mul_pow _ (g _ _), Finset.prod_mul_distrib]
  rw [mul_right_comm (u _ ^ _), pow_mul (u _) _ W, pow_mul J _ W, ← mul_pow, f2]
  congr 2
  ring
end aux_sym_4729.aux_sym_6445.AuxNs3549
