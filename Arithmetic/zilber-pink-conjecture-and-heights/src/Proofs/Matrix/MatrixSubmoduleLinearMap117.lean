import Proofs.MvPolynomial.MvpolyPolyMatrix54
import Proofs.Matrix.MatrixDetComplex32

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_8411
open Matrix Complex aux_sym_6671.AuxStruct54

section
variable {n : ℕ} (L : MatrixSumStruct n) {R S : Type} [CommRing R] [CommRing S]
def aux_sym_5248 (R : Type) [CommRing R] : aux_sym_3583 n R →ₗ[R] aux_sym_5046 n R := Fintype.linearCombination R fun i => (L.c i).map Int.cast
theorem aux_sym_5935 (x y : aux_sym_3583 n R) : ad L R (x + y) = ad L R x + ad L R y := map_add (aux_sym_5248 L R) x y
theorem aux_sym_6328 (x y : aux_sym_3583 n R) : ad L R (x - y) = ad L R x - ad L R y := map_sub (aux_sym_5248 L R) x y
theorem aux_sym_8511 (c : R) (x : aux_sym_3583 n R) : ad L R (c • x) = c • ad L R x := map_smul (aux_sym_5248 L R) c x
theorem aux_eq_zero_lem_300 : ad L R 0 = 0 := map_zero (aux_sym_5248 L R)
theorem aux_eq_lem_10227 (φ : R →+* S) (x : aux_sym_3583 n R) : (ad L R x).map φ = ad L S (φ ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply]
theorem aux_lem_20762 (φ : R →+* S) (x y : aux_sym_3583 n R) : ad L S (φ ∘ x) *ᵥ (φ ∘ y) = φ ∘ (ad L R x *ᵥ y) :=
  funext fun i => by rw [← aux_eq_lem_10227]; exact (φ.map_mulVec _ _ i).symm
theorem aux_sym_144 (x y : aux_sym_3583 n R) : ad L R x *ᵥ y = -(ad L R y *ᵥ x) := by
  ext k
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Finset.sum_mul,
    Pi.neg_apply, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [L.alt i j k]; push_cast; ring
theorem aux_sym_211 (x y : aux_sym_3583 n R) : ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x := by
  have h : ∀ i j, (L.c i).map (Int.cast : ℤ → R) * (L.c j).map Int.cast - (L.c j).map Int.cast * (L.c i).map Int.cast =
      ∑ k, (L.c i k j : R) • (L.c k).map Int.cast := fun i j => by
    have := congrArg (Int.castRingHom R).mapMatrix (L.jac i j)
    simp only [map_sub, map_mul, map_sum, map_zsmul] at this
    simp only [Int.cast_smul_eq_zsmul]
    exact this
  have e : ∀ x y : aux_sym_3583 n R, ad L R x * ad L R y = ∑ i, ∑ j, (x i * y j) • ((L.c i).map Int.cast * (L.c j).map Int.cast) :=
    fun x y => by simp only [ad, Finset.sum_mul_sum, smul_mul_smul_comm]
  rw [e, e, Finset.sum_comm (f := fun i j => (y i * x j) • _)]
  simp only [mul_comm (y _), ← Finset.sum_sub_distrib, ← smul_sub, h, Finset.smul_sum, smul_smul]
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Finset.sum_mul,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  simp only [mul_right_comm]

theorem aux_mem_lem_1350 {U U' : aux_sym_5898 n} {W : Submodule ℝ (aux_sym_3583 n ℝ)} (h : ∀ a ∈ U, ∀ b ∈ U', aux_sym_8218 (ad L ℚ a *ᵥ b) ∈ W) {x y : aux_sym_3583 n ℝ}
    (hx : x ∈ aux_sym_4713 U) (hy : y ∈ aux_sym_4713 U') : ad L ℝ x *ᵥ y ∈ W :=
  by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    refine (Submodule.span_le (p := W.comap (ad L ℝ (aux_sym_8218 a)).mulVecLin)).2 ?_ hy
    rintro _ ⟨b, hb, rfl⟩
    have e : ad L ℝ (aux_sym_8218 a) *ᵥ aux_sym_8218 b = aux_sym_8218 (ad L ℚ a *ᵥ b) := aux_lem_20762 L (Rat.castHom ℝ) a b
    rw [SetLike.mem_coe, Submodule.mem_comap, mulVecLin_apply, e]
    exact h a ha b hb
  | zero => rw [aux_eq_zero_lem_300, zero_mulVec]; exact zero_mem _
  | add _ _ _ _ a b => rw [aux_sym_5935, add_mulVec]; exact add_mem a b
  | smul _ _ _ a => rw [aux_sym_8511, smul_mulVec]; exact W.smul_mem _ a
theorem aux_sym_7129 {U U' : aux_sym_5898 n} (h : U ≤ U') : aux_sym_4713 U ≤ aux_sym_4713 U' := Submodule.span_mono (Set.image_mono h)
theorem aux_sym_7515 {U : aux_sym_5898 n} {x : aux_sym_3583 n ℚ} (h : x ∈ U) : aux_sym_8218 x ∈ aux_sym_4713 U := Submodule.subset_span ⟨x, h, rfl⟩
end

variable {D : AuxStruct54} {U : aux_sym_5898 D.n} {x y : aux_sym_3583 D.n ℝ} {u ξ η : aux_sym_3583 D.n ℂ} {a b : ℂ} {N : ℕ} {v : aux_sym_5046 D.n ℤ}

theorem aux_lem_12873 (h : y ∈ D.X) : y ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ h
theorem aux_lem_13982 (h : D.aux_sym_7570 U y) : D.aux_sym_5787 U y :=
  ⟨h.1, h.2.1, fun _ hx => aux_mem_lem_1350 D.L (fun a u b w => aux_sym_7515 (h.2.1 a u b w)) h.2.2 (aux_sym_7515 hx)⟩
theorem aux_mem_lem_1057 (h : D.aux_sym_5787 U y) (hx : x ∈ aux_sym_4713 U) : ad D.L ℝ y *ᵥ x ∈ aux_sym_4713 U :=
  (Submodule.span_le (p := (aux_sym_4713 U).comap (ad D.L ℝ y).mulVecLin)).2 (Set.forall_mem_image.2 h.2.2) hx

theorem aux_lem_26489 (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (h : D.aux_sym_7570 U y) (hx : D.aux_sym_5787 U x) : x ∈ D.aux_sym_179 U y := by
  have n1 := aux_lem_13982 h
  have aux_sym_6544 := (aux_sym_10256 D U y n1).2.2.2.1
  obtain ⟨a, a1, a2⟩ := (aux_sym_10256 D U x hx).2.2.1
  have z : ∀ a ∈ U, ∀ b ∈ D.aux_sym_5619 U, ad D.L ℚ a *ᵥ b = 0 := fun a u b w =>
    (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 w a) u
  have s : aux_sym_4713 (U ⊔ D.aux_sym_5619 U) ≤ aux_sym_4713 U ⊔ aux_sym_4713 (D.aux_sym_5619 U) := Submodule.span_le.2 (Set.forall_mem_image.2 fun c w => by
    obtain ⟨p, p1, q, aux_sym_1323, rfl⟩ := Submodule.mem_sup.1 w
    exact Submodule.mem_sup.2 ⟨_, aux_sym_7515 p1, _, aux_sym_7515 aux_sym_1323, funext fun i => (Rat.cast_add _ _).symm⟩)
  refine (((aux_sym_5791 D U y n1).2.1 (U ⊔ D.aux_sym_5619 U) ⟨h.1, fun c w c' w' => ?_, fun c w => ?_⟩ fun c w =>
    ⟨w.1, aux_sym_7129 le_sup_left w.2⟩).2 (Nat.div_le_div_right (Submodule.finrank_mono fun c w => ⟨?_, w.2⟩))).ge ⟨hx.1, ?_⟩
  · obtain ⟨p, p1, q, aux_sym_1323, rfl⟩ := Submodule.mem_sup.1 w
    obtain ⟨p', p2, q', aux_sym_1492, rfl⟩ := Submodule.mem_sup.1 w'
    rw [aux_sym_5935, add_mulVec, mulVec_add, mulVec_add, z p p1 q' aux_sym_1492, aux_sym_144 _ q p', z p' p2 q aux_sym_1323, neg_zero, add_zero, zero_add]
    exact Submodule.add_mem_sup (h.2.1 p p1 p' p2) (aux_sym_6544.2.1 q aux_sym_1323 q' aux_sym_1492)
  · obtain ⟨p, p1, q, aux_sym_1323, e⟩ := Submodule.mem_sup.1 (s (aux_sym_7515 w))
    rw [← e, mulVec_add]
    exact add_mem (aux_sym_7129 le_sup_left (aux_mem_lem_1057 n1 p1)) (aux_sym_7129 le_sup_right (aux_mem_lem_1057 aux_sym_6544 aux_sym_1323))
  · obtain ⟨p, p1, q, aux_sym_1323, e⟩ := Submodule.mem_sup.1 (s w.1)
    obtain ⟨t, rfl⟩ := w.2
    have aux_sym_1492 : ad D.L ℝ y *ᵥ q = 0 := aux_mem_lem_1350 D.L (W := ⊥) (fun a u b w => by
      rw [z a u b w]; exact funext fun _ => Rat.cast_zero) h.2.2 aux_sym_1323
    have := congrArg (fun c => ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ c)) e
    simp only [mulVec_add, aux_sym_1492, add_zero, mulVecLin_apply] at this
    rw [mulVec_mulVec t, mulVec_mulVec t, ← pow_three, (aux_lem_12873 h.1).1, neg_mulVec] at this
    exact neg_mem_iff.1 (this ▸ aux_mem_lem_1057 n1 (aux_mem_lem_1057 n1 p1))
  · rw [← sub_add_sub_cancel x a y]
    exact add_mem (aux_sym_7129 le_sup_right a2) (aux_sym_7129 le_sup_left (sub_mem a1 h.2.2))

def aux_decl_406 (N : ℕ) (v : aux_sym_5046 D.n ℂ) : aux_sym_5046 D.n ℂ := (N : ℂ) • 1 - v

theorem aux_sym_139 (v : aux_sym_5046 D.n ℤ) {R : Type} [CommRing R] (x : aux_sym_3583 D.n R) :
    v.map Int.cast *ᵥ x = ∑ j, x j • fun i => (((v *ᵥ Pi.single j 1) i : ℤ) : R) := by
  ext i; simp [mulVec, dotProduct, Pi.single_apply, mul_comm]

theorem aux_mem_lem_2765 (h : D.AuxNs244 U N v) (e : aux_decl_406 N (v.map Int.cast) *ᵥ ξ = 0) : ξ ∈ aux_sym_13 U := by
  rw [aux_decl_406, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, aux_sym_139] at e
  rw [← (aux_sym_13 U).smul_mem_iff (show (N : ℂ) ≠ 0 from Nat.cast_ne_zero.2 h.1.ne'), e]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span 
    ⟨_, (h.2 (Pi.single j 1)).1, funext fun i => by simp [aux_sym_135, aux_sym_8218, aux_sym_7755]⟩)

theorem aux_eq_zero_lem_77 (h : D.AuxNs244 U N v) (hy : D.aux_sym_5787 U y) (hx : x ∈ aux_sym_4713 U) : aux_decl_406 N (v.map Int.cast) *ᵥ aux_sym_135 x = 0 := by
  obtain ⟨r, hr⟩ : ∃ r, r = (N : ℝ) • x - v.map Int.cast *ᵥ x := ⟨_, rfl⟩
  have r1 : r ∈ aux_sym_4713 U := by
    rw [hr, aux_sym_139]
    exact sub_mem (Submodule.smul_mem _ _ hx) (sum_mem fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, (h.2 (Pi.single j 1)).1, funext fun i => by simp [aux_sym_8218, aux_sym_7755]⟩))
  have r2 : ∀ z ∈ aux_sym_4713 U, r ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ z = 0 := fun z hz => (Submodule.span_le (p := LinearMap.ker
    ((dotProductBilin ℝ ℝ r).comp (aux_sym_9261 D.L ℝ).mulVecLin))).2 (Set.forall_mem_image.2 fun c w => by
      have e : r = ∑ j, x j • aux_sym_8218 ((N : ℚ) • aux_sym_7755 (Pi.single j 1) - aux_sym_7755 (v *ᵥ Pi.single j 1)) := by
        rw [hr, aux_sym_139]; ext i; simp [aux_sym_8218, aux_sym_7755, mul_sub, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ), mul_comm]
      change r ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_sym_8218 c = 0
      rw [e, sum_dotProduct]
      refine Finset.sum_eq_zero fun j _ => (smul_dotProduct _ _ _).trans (smul_eq_zero_of_right _ ?_)
      have := (h.2 (Pi.single j 1)).2 c w
      generalize (N : ℚ) • aux_sym_7755 (Pi.single j 1) - aux_sym_7755 (v *ᵥ Pi.single j 1) = t at this ⊢
      simp only [dotProduct, mulVec, aux_sym_8218, aux_sym_9261, of_apply] at this ⊢
      exact_mod_cast this) hz
  have aux_sym_6612 : r = 0 := by_contra fun e => ((aux_lem_12873 hy.1).2.dotProduct_mulVec_pos e).ne' (by
    rw [neg_mulVec, ← mulVec_mulVec, dotProduct_neg, star_trivial, r2 _, neg_zero]
    rw [add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
    exact add_mem r1 (Submodule.smul_mem _ _ (aux_mem_lem_1057 hy (aux_mem_lem_1057 hy r1))))
  rw [aux_decl_406, sub_mulVec, smul_mulVec, one_mulVec]
  ext i
  have := congrFun (hr.symm.trans aux_sym_6612) i
  simp only [mulVec, dotProduct, aux_sym_135, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_apply, Pi.zero_apply] at this ⊢
  exact_mod_cast this

theorem aux_eq_lem_5369 (y : aux_sym_3583 D.n ℝ) : D.aux_sym_905 y = ofRealHom.mapMatrix (ad D.L ℝ y) := (aux_eq_lem_10227 D.L ofRealHom y).symm

theorem aux_eq_lem_3764 (aux_sym_1524 : aux_sym_6671.N.auxDef_11238) (hx : x ∈ D.X) (h : D.AuxNs5301 (v.map Int.cast) x) :
    aux_decl_406 N (v.map Int.cast) * D.aux_sym_905 x = D.aux_sym_905 x * aux_decl_406 N (v.map Int.cast) := by
  have e : ofRealHom.mapMatrix (v.map (Int.cast : ℤ → ℝ)) = v.map Int.cast := by ext i j; simp
  have := congrArg ofRealHom.mapMatrix (((aux_sym_1524 D).2.2 x hx).2.2.1 (v.map Int.cast) ((congrArg (D.AuxNs5301 · x) e).mpr h))
  rw [map_mul, map_mul, e, ← aux_eq_lem_5369] at this
  rw [aux_decl_406, sub_mul, mul_sub, this, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

def aux_sym_7418 (y : aux_sym_3583 D.n ℝ) (a : ℂ) (u : aux_sym_3583 D.n ℂ) : Prop := D.aux_sym_905 y *ᵥ u = a • u

theorem aux_sym_8728 (h : y ∈ D.X) : D.aux_sym_905 y * (D.aux_sym_905 y * D.aux_sym_905 y) = -D.aux_sym_905 y := by
  rw [← pow_three, aux_eq_lem_5369, ← map_pow, (aux_lem_12873 h).1, map_neg]
theorem aux_eq_lem_15222 (h : y ∈ D.X) : D.aux_sym_905 y * D.pm y = -I • D.pm y ∧ D.pm y * D.aux_sym_905 y = -I • D.pm y ∧
    D.aux_sym_905 y * D.aux_sym_68 y = I • D.aux_sym_68 y := by
  simp only [pm, aux_sym_68, sq, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_add, mul_neg, mul_assoc, aux_sym_8728 h]
  refine ⟨?_, ?_, ?_⟩ <;> match_scalars <;> first | ring1 | linear_combination (1 / 2) * I_mul_I
theorem of_complex_lem_64 (h : y ∈ D.X) (u : aux_sym_3583 D.n ℂ) : aux_sym_7418 y (-I) (D.pm y *ᵥ u) := by
  rw [aux_sym_7418, mulVec_mulVec, (aux_eq_lem_15222 h).1, smul_mulVec]
theorem of_complex_lem_594 (h : y ∈ D.X) (u : aux_sym_3583 D.n ℂ) : aux_sym_7418 y I (D.aux_sym_68 y *ᵥ u) := by
  rw [aux_sym_7418, mulVec_mulVec, (aux_eq_lem_15222 h).2.2, smul_mulVec]
theorem aux_sym_7418.smul (h : aux_sym_7418 y a u) (c : ℂ) : aux_sym_7418 y a (c • u) := by rw [aux_sym_7418, mulVec_smul, h, smul_comm]
theorem aux_sym_7418.aux_sym_191 (h : aux_sym_7418 y a u) : aux_sym_7418 y a (-u) := by rw [aux_sym_7418, mulVec_neg, h, smul_neg]
theorem aux_sym_7418.pm (h : aux_sym_7418 y a u) (e : I * a = a * a) : D.pm y *ᵥ u = 0 := by
  rw [AuxStruct54.pm, smul_mulVec, sub_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h, mulVec_smul, h, smul_smul, smul_smul, e,
    sub_self, smul_zero]
theorem aux_sym_7418.shift (h : aux_sym_7418 y a ξ) : D.aux_sym_905 y * ad D.L ℂ ξ = ad D.L ℂ ξ * D.aux_sym_905 y + a • ad D.L ℂ ξ := by
  rw [← aux_sym_8511, ← h, aux_sym_905, aux_sym_211, add_sub_cancel]
theorem aux_sym_7418.aux_sym_1028 (h : aux_sym_7418 y a ξ) (h' : aux_sym_7418 y b u) : aux_sym_7418 y (a + b) (ad D.L ℂ ξ *ᵥ u) := by
  rw [aux_sym_7418, mulVec_mulVec, h.shift, add_mulVec, ← mulVec_mulVec, h', mulVec_smul, smul_mulVec, add_smul, add_comm]
theorem aux_sym_7418.aux_sym_256 (hy : y ∈ D.X) (k : ℤ) (h : aux_sym_7418 y a u) (e : a = k * I) (e' : k - k ^ 3 ≠ 0) : u = 0 := by
  have := congrArg (· *ᵥ u) (aux_sym_8728 hy)
  simp only [← mulVec_mulVec, neg_mulVec, show D.aux_sym_905 y *ᵥ u = a • u from h, mulVec_smul, smul_smul] at this
  rw [eq_neg_iff_add_eq_zero, ← add_smul] at this
  refine (smul_eq_zero.1 this).resolve_left fun z => mul_ne_zero (Int.cast_ne_zero.2 e') I_ne_zero ?_
  rw [e] at z
  push_cast
  linear_combination z - k ^ 3 * I * I_mul_I
theorem aux_lem_27724 (y : aux_sym_3583 D.n ℝ) : aux_sym_7418 y 0 (aux_sym_135 y) :=
  (self_eq_neg.1 (aux_sym_144 D.L (aux_sym_135 y) (aux_sym_135 y))).trans (zero_smul ℂ (aux_sym_135 y)).symm

theorem aux_sym_9805 (hy : y ∈ D.X) {ζ : aux_sym_3583 D.n ℂ} (h1 : aux_sym_7418 y (-I) ξ) (h2 : aux_sym_7418 y (-I) η) (h3 : aux_sym_7418 y (-I) ζ) :
    ad D.L ℂ ξ * (ad D.L ℂ η * ad D.L ℂ ζ) = 0 := ext_iff_mulVec.2 fun u => by
  have h0 : aux_sym_7418 y 0 ((1 + D.aux_sym_905 y * D.aux_sym_905 y) *ᵥ u) := by
    rw [aux_sym_7418, mulVec_mulVec, mul_add, aux_sym_8728 hy, mul_one, add_neg_cancel, zero_mulVec, zero_smul]
  have e : u = (1 + D.aux_sym_905 y * D.aux_sym_905 y) *ᵥ u + D.pm y *ᵥ u + D.aux_sym_68 y *ᵥ u := by
    rw [← add_mulVec, ← add_mulVec, show 1 + D.aux_sym_905 y * D.aux_sym_905 y + D.pm y + D.aux_sym_68 y = 1 by rw [AuxStruct54.pm, aux_sym_68, sq]; module,
      one_mulVec]
  rw [zero_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e]
  simp only [mulVec_add]
  rw [(h1.aux_sym_1028 (h2.aux_sym_1028 (h3.aux_sym_1028 h0))).aux_sym_256 hy (-3) (by push_cast; ring) (by norm_num),
    (h1.aux_sym_1028 (h2.aux_sym_1028 (h3.aux_sym_1028 (of_complex_lem_64 hy u)))).aux_sym_256 hy (-4) (by push_cast; ring) (by norm_num),
    (h1.aux_sym_1028 (h2.aux_sym_1028 (h3.aux_sym_1028 (of_complex_lem_594 hy u)))).aux_sym_256 hy (-2) (by push_cast; ring) (by norm_num), add_zero, add_zero]

theorem aux_eq_lem_10759 (hy : y ∈ D.X) (h1 : aux_sym_7418 y (-I) ξ) (h2 : aux_sym_7418 y (-I) η) : D.e2 (ξ + η) = D.e2 ξ * D.e2 η := by
  have c := aux_sym_211 D.L η ξ
  rw [(h2.aux_sym_1028 h1).aux_sym_256 hy (-2) (by push_cast; ring) (by norm_num), aux_eq_zero_lem_300, eq_comm, sub_eq_zero] at c
  simp only [e2, aux_sym_5935, sq, add_mul, mul_add, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, c,
    aux_sym_9805 hy h1 h1 h2, aux_sym_9805 hy h1 h2 h2, mul_zero, smul_zero]
  module
theorem aux_eq_lem_2314 (hy : y ∈ D.X) (h : aux_sym_7418 y (-I) ξ) : D.e2 (-ξ) * D.e2 ξ = 1 ∧ D.e2 ξ * D.e2 (-ξ) = 1 := by
  rw [← aux_eq_lem_10759 hy h.aux_sym_191 h, ← aux_eq_lem_10759 hy h h.aux_sym_191, neg_add_cancel, add_neg_cancel]
  simp [e2, aux_eq_zero_lem_300]
theorem complex_eq_lem_11 (ξ u : aux_sym_3583 D.n ℂ) :
    D.e2 ξ *ᵥ u = u + ad D.L ℂ ξ *ᵥ u + (2 : ℂ)⁻¹ • ad D.L ℂ ξ *ᵥ (ad D.L ℂ ξ *ᵥ u) := by
  rw [e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, mulVec_mulVec]
theorem aux_eq_lem_9601 (h : aux_sym_7418 y (-I) ξ) : D.e2 ξ *ᵥ aux_sym_135 y = aux_sym_135 y + I • ξ := by
  have e : ad D.L ℂ ξ *ᵥ aux_sym_135 y = I • ξ := (aux_sym_144 _ _ _).trans ((congrArg Neg.neg h).trans (by rw [neg_smul, neg_neg]))
  rw [complex_eq_lem_11, e, mulVec_smul, self_eq_neg.1 (aux_sym_144 D.L ξ ξ), smul_zero, smul_zero, add_zero]

end aux_sym_6671.aux_sym_8411
