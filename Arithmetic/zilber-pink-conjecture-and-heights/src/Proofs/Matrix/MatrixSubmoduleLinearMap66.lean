import Proofs.MvPolynomial.MvpolyPolyMatrix216
import Proofs.Matrix.MatrixDetTraceEqZero6
import Proofs.Polynomial.PolyMatrixRingHomEqZero
import Proofs.Matrix.MatrixSubmoduleLinearMapMem4
import Proofs.Matrix.MatrixSubgroupFinset
import Proofs.Matrix.MatrixDetSubmodule19
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.MatrixSubmoduleNs20
open Matrix Complex aux_sym_6671.L NormedSpace
open aux_sym_10665 (aux_sym_364)
open aux_sym_10665.G (aux_eq_lem_10227 exp_lem_50)
def aux_sym_10117 : Prop := ∀ (D : AuxStruct54) M, 0 < M → 3 ∣ M → ∃ U, D.AuxNs458 U D.y₀ ∧ D.aux_sym_179 U D.y₀ = D.X ∧
  ∀ x ∈ U, ad D.L ℚ x ∈ Submodule.span ℚ ((fun γ => aux_sym_5088 γ - 1) '' (D.aux_sym_5807 M : Set (aux_sym_5527 D.n)))
theorem aux_sym_2926 (bs : auxDef_369) (aux_sym_6313 : aux_sym_122) (al : auxDef_9491) (aux_sym_3939 : F.compactDef_3) (aux_sym_5655 : F.AuxNs5713) : aux_sym_10117 := fun D M M0 aux_sym_7414 => by
  obtain ⟨r, θ, 𝒯, hB⟩ := bs D M M0 aux_sym_7414
  have ho : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have n0 : D.aux_sym_5787 ⊤ D.y₀ := ⟨ho, fun _ _ _ _ => trivial, fun _ _ => aux_lem_29828⟩
  have hW := (al D M _ θ 𝒯 M0 aux_sym_7414 hB _ _ n0).1
  obtain ⟨B, h, U, -, h1, ⟨y₁, m1, n1⟩, h2, -, h3, h4⟩ := aux_sym_6313 D M _ θ 𝒯 M0 aux_sym_7414 hB _ hW
  obtain ⟨-, -, y, hy, -⟩ := h2 _ m1 n1
  obtain ⟨t, sub⟩ := h3 y hy
  have h5 := (hW.2.2 _ {x ∈ D.X | ∀ f ∈ ({h} : Set _), f x = 0} (al D M _ θ 𝒯 M0 aux_sym_7414 hB _ _ t.1).1.1
    ⟨_, Set.singleton_subset_iff.2 h1, rfl⟩ fun x m => (ne_or_eq (h x) 0).imp
      (fun k => (h2 x m k).imp fun _ k => ⟨k.1, k.2.imp fun _ k => ⟨sub k.1, k.2⟩⟩)
      fun k => ⟨hW.1.elim fun _ e => (e.2.le m).1, fun f e => e ▸ k⟩).resolve_right fun k => n1 ((k m1).2 h rfl)
  obtain ⟨γ, hγ, aux_sym_10106⟩ := (aux_sym_3939 D U y t.1).2 M _ _ n0 fun x m => h5 ⟨1, one_mem _, x, m,
    ((congrArg (· *ᵥ x) aux_eq_lem_9070).trans (one_mulVec x)).symm⟩
  have h7 : D.X ⊆ D.aux_sym_179 U y := by
    have := Set.image_mono (f := aux_sym_47 γ⁻¹) (show D.X ⊆ _ from fun x m => aux_sym_10106 ⟨m, aux_lem_29828⟩)
    rwa [(((aux_lem_8125 D M).1 _).1 (inv_mem hγ)).1.2, ← aux_sym_10662, inv_mul_cancel, aux_sym_324] at this
  refine ⟨U, ((aux_sym_5655 D U y).2 t).1 _ (h7 ho), Set.ext fun x => ⟨And.left, fun m => ⟨m, ?_⟩⟩, fun x m => ?_⟩
  · exact sub_sub_sub_cancel_right x D.y₀ y ▸ sub_mem (h7 m).2 (h7 ho).2
  · obtain ⟨_, c, γ, a, e⟩ := h4 x m
    exact e ▸ sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ i, (a i).1, rfl⟩)

variable {D : AuxStruct54} {e : aux_sym_5046 D.n ℝ} {w : aux_sym_3583 D.n ℝ}
theorem aux_lem_21472 (h : ∀ y ∈ D.X, w ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ (y - D.y₀) = 0) : ∀ y ∈ D.X, ad D.L ℝ y *ᵥ w = 0 := fun y hy =>
  aux_sym_10665.G.aux_lem_12857 (aux_sym_10142 hy) (by
    generalize aux_sym_2332 D.L y *ᵥ _ = v
    have := exp_lem_50 (ad D.L ℝ v) (w ᵥ* aux_sym_9261 D.L ℝ) y 0
    rw [show (fun s : ℝ => _) = fun _ => w ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ D.y₀ from funext fun s => by
      have := h _ (exp_mem_lem_9 (s • v) hy)
      rwa [mulVec_sub, dotProduct_sub, sub_eq_zero, aux_sym_8511, dotProduct_mulVec] at this] at this
    have := this.unique (hasDerivAt_const _ _)
    rw [zero_smul, NormedSpace.exp_zero, one_mulVec, ← dotProduct_mulVec] at this
    rw [aux_eq_lem_8861, aux_eq_lem_10312 y v, mulVec_neg, dotProduct_neg, this, neg_zero, neg_zero])
theorem aux_eq_lem_15514 (aux_sym_2 : complexEventuallyNhdsDef_17) (h : submoduleDef_111 D e) (v : aux_sym_3583 D.n ℝ) : ad D.L ℝ v * e = ad D.L ℝ (e *ᵥ v) :=
  Matrix.map_injective ofReal_injective (by
    have := ((aux_sym_2 D e h).2.1 (aux_sym_135 v)).2
    rw [← eq_of_matrix_lem_759, complex_eq_lem_106, complex_eq_lem_106] at this
    exact (Matrix.map_mul (f := ofRealHom)).trans this)
theorem aux_sym_3256 (aux_sym_2 : complexEventuallyNhdsDef_17) (h : submoduleDef_111 D e) (k : ∀ y ∈ D.X, ad D.L ℝ y *ᵥ w = 0) : e *ᵥ w = 0 :=
  aux_eq_zero_lem_300 D.mem (mulVec_injective (funext fun v => by
    rw [← aux_eq_lem_15514 aux_sym_2 h, ← mulVec_mulVec, zero_mulVec]
    exact Submodule.span_le (p := LinearMap.ker (ad D.L ℝ w).mulVecLin) |>.2 (fun y hy =>
      (aux_eq_lem_10312 w y).trans (neg_eq_zero.2 (k y hy))) (h.2 v).1))
theorem aux_eq_lem_15695 (aux_sym_2 : complexEventuallyNhdsDef_17) (h : submoduleDef_111 D e) {e'} (h' : submoduleDef_111 D e') : e = e' := mulVec_injective (funext fun v => by
  have := aux_sym_3256 aux_sym_2 h (h'.2 v).2
  rw [mulVec_sub, sub_eq_zero] at this
  exact this.trans (Submodule.span_le (p := LinearMap.eqLocus e.mulVecLin LinearMap.id) |>.2 h.1 (h'.2 v).1))
abbrev ι {n : ℕ} : aux_sym_5046 n ℚ →+* aux_sym_5046 n ℂ := (Rat.castHom ℂ).mapMatrix
theorem aux_eq_lem_13948 {n : ℕ} (B : aux_sym_5046 n ℚ) : (aux_sym_4062 B).map ofReal = ι B := Matrix.ext fun _ _ => ofReal_ratCast _
theorem aux_eq_lem_5553 {n : ℕ} (B : aux_sym_5046 n ℚ) (v : aux_sym_3583 n ℚ) : ι B *ᵥ aux_sym_135 (aux_sym_8218 v) = aux_sym_135 (aux_sym_8218 (B *ᵥ v)) := by rw [← aux_eq_lem_13948, ← eq_of_matrix_lem_759, eq_of_matrix_lem_481]
theorem complex_eq_lem_425 (v : aux_sym_3583 D.n ℚ) : ι (ad D.L ℚ v) = ad D.L ℂ (aux_sym_135 (aux_sym_8218 v)) := by rw [complex_eq_lem_106, aux_eq_lem_11692, aux_eq_lem_13948]
theorem eq_of_complex_lem_275 {n : ℕ} {A B : aux_sym_5046 n ℂ} (h : ∀ j, A *ᵥ aux_sym_135 (aux_sym_8218 (Pi.single j 1)) = B *ᵥ aux_sym_135 (aux_sym_8218 (Pi.single j 1))) : A = B :=
  Matrix.ext_of_mulVec_single fun j => by
    rw [← show aux_sym_135 (aux_sym_8218 (Pi.single j 1)) = Pi.single j 1 from funext fun k => by
      by_cases e : k = j <;> simp [aux_sym_135, aux_sym_8218, e]]
    exact h j
theorem aux_sym_3763 (aux_sym_10256 : F.aux_sym_3740) (aux_sym_2 : aux_sym_6966) (aux_sym_8116 : complexEventuallyNhdsDef_17) (h : submoduleDef_111 D e) {U : aux_sym_5898 D.n} (t : D.AuxNs458 U D.y₀) (s : D.aux_sym_179 U D.y₀ = D.X) :
    ∃ π : aux_sym_5046 D.n ℚ, (∀ v, π *ᵥ v ∈ U) ∧ e.map ofReal * ι π = e.map ofReal ∧ (∀ v, e *ᵥ aux_sym_8218 v = 0 → π *ᵥ v = 0) ∧
      (∀ B B', e.map ofReal * ι B = e.map ofReal * ι B' → π * B = π * B') ∧
      ∀ v, π * ad D.L ℚ v = ad D.L ℚ v * π ∧ ad D.L ℚ (π *ᵥ v) = π * ad D.L ℚ v := by
  obtain ⟨N, aux_sym_3759, hN⟩ := (aux_sym_10256 D U _ t.1).1
  have h0 : ∀ j, ∃ u ∈ U, ∀ x ∈ U, (Pi.single j 1 - u) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ x = 0 := fun j => by
    obtain ⟨b, m, k⟩ := hN (Pi.single j 1)
    refine ⟨_, U.smul_mem (N : ℚ)⁻¹ m, fun x i => ?_⟩
    rw [← smul_zero (N : ℚ)⁻¹, ← k x i, ← smul_dotProduct, smul_sub, inv_smul_smul₀ (Nat.cast_ne_zero.2 aux_sym_3759.ne'),
      show aux_sym_7755 (Pi.single j 1) = Pi.single j 1 from funext fun k => by by_cases e : k = j <;> simp [aux_sym_7755, e]]
  choose u u1 aux_sym_8753 using h0
  obtain ⟨π, hπ⟩ : ∃ π : aux_sym_5046 D.n ℚ, ∀ j, π *ᵥ Pi.single j 1 = u j := ⟨(of u)ᵀ, fun j => mulVec_single_one _ j⟩
  have p1 : ∀ v, π *ᵥ v ∈ U := fun v => by
    rw [pi_eq_sum_univ' v, mulVec_sum]
    exact sum_mem fun j _ => by rw [mulVec_smul, hπ]; exact U.smul_mem _ (u1 j)
  have p2 : e.map ofReal * ι π = e.map ofReal := eq_of_complex_lem_275 fun j => by
    have := aux_sym_3256 aux_sym_8116 h (w := aux_sym_8218 (Pi.single j 1 - u j)) (aux_lem_21472 fun y hy => aux_lem_31391 (W := LinearMap.ker
      (dotProductBilin ℝ ℝ (aux_sym_8218 (Pi.single j 1 - u j)) ∘ₗ (aux_sym_9261 D.L ℝ).mulVecLin)) |>.2 (fun x m => by
        simpa [aux_sym_8218, dotProduct, mulVec, aux_sym_9261] using congrArg (Rat.cast : ℚ → ℝ) (aux_sym_8753 j x m)) (s.ge hy).2)
    rw [show aux_sym_8218 (Pi.single j 1 - u j) = aux_sym_8218 _ - aux_sym_8218 _ from funext fun _ => Rat.cast_sub _ _, mulVec_sub, sub_eq_zero] at this
    rw [← mulVec_mulVec, aux_eq_lem_5553, hπ, ← eq_of_matrix_lem_759, ← eq_of_matrix_lem_759, this]
  have aux_sym_838 : ∀ v v', e.map ofReal *ᵥ aux_sym_135 (aux_sym_8218 v) = e.map ofReal *ᵥ aux_sym_135 (aux_sym_8218 v') → π *ᵥ v = π *ᵥ v' := fun v v' k => by
    obtain ⟨e', a, -, -, b⟩ := aux_sym_2 D
    refine sub_eq_zero.1 ((b U t s).1 _ (sub_mem (p1 v) (p1 v')) ?_)
    rw [← p2, ← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_5553, aux_eq_lem_5553, ← eq_of_matrix_lem_759, ← eq_of_matrix_lem_759] at k
    rw [← aux_eq_lem_15695 aux_sym_8116 h a, show aux_sym_8218 (π *ᵥ v - π *ᵥ v') = aux_sym_8218 _ - aux_sym_8218 _ from funext fun _ => Rat.cast_sub _ _, mulVec_sub,
      sub_eq_zero]
    exact funext fun i => ofReal_injective (congrFun k i)
  have aux_sym_2364 : ∀ B B', e.map ofReal * ι B = e.map ofReal * ι B' → π * B = π * B' := fun B B' k =>
    mulVec_injective (funext fun v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      exact aux_sym_838 _ _ (by rw [← aux_eq_lem_5553, ← aux_eq_lem_5553, mulVec_mulVec, mulVec_mulVec, k]))
  have aux_sym_7726 : aux_sym_9261 D.L ℚ * π = πᵀ * aux_sym_9261 D.L ℚ * π := Matrix.ext fun i j => by
    have := aux_sym_8753 i _ (u1 j)
    rw [sub_dotProduct, sub_eq_zero, ← hπ, ← hπ, ← vecMul_transpose π (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec,
      mulVec_mulVec, ← mul_assoc] at this
    simp only [single_one_dotProduct, mulVec_single_one] at this
    exact this
  have aux_sym_8279 : πᵀ * aux_sym_9261 D.L ℚ = aux_sym_9261 D.L ℚ * π := by
    have := congrArg transpose aux_sym_7726
    rwa [transpose_mul, transpose_mul, transpose_mul, transpose_transpose, aux_eq_lem_13520, ← mul_assoc, ← aux_sym_7726] at this
  have aux_sym_9678 : ∀ v, π * ad D.L ℚ v = ad D.L ℚ v * π := fun v => by
    have a := aux_sym_2364 (ad D.L ℚ v * π) (ad D.L ℚ v) (by
      rw [map_mul, complex_eq_lem_425, ← mul_assoc, ((aux_sym_8116 D e h).2.1 _).1, ← ((aux_sym_8116 D e h).2.1 _).2, mul_assoc, p2])
    have b := congrArg (·ᵀ * aux_sym_9261 D.L ℚ) a
    simp only [transpose_mul, mul_assoc, aux_sym_8279] at b
    simp only [← mul_assoc _ (aux_sym_9261 D.L ℚ), aux_eq_lem_351, neg_mul, mul_neg, neg_inj, mul_assoc (aux_sym_9261 D.L ℚ), aux_sym_8279, a] at b
    exact ((isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_7 D.mem).isUnit).mul_left_cancel b
  exact ⟨π, p1, p2, fun v k => (aux_sym_838 v 0 (by
    rw [← eq_of_matrix_lem_759, ← eq_of_matrix_lem_759, k, show aux_sym_8218 (0 : aux_sym_3583 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero])).trans
    (mulVec_zero _), aux_sym_2364, fun v => ⟨aux_sym_9678 v, mulVec_injective (funext fun z => by
      rw [aux_eq_lem_10312, mulVec_mulVec, ← aux_sym_9678, ← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_10312 z, mulVec_neg, neg_neg])⟩⟩

theorem aux_lem_290 (aux_sym_10256 : F.aux_sym_3740) (cn : aux_sym_10665.auxDef_10560) (aux_sym_2926 : aux_sym_10117) (aux_sym_9569 : auxDef_12860) (aux_sym_2 : aux_sym_6966) (aux_sym_8116 : complexEventuallyNhdsDef_17) (ch : auxDef_8715) (aux_sym_7353 : mvpolyTraceRingHomDef) : auxDef_4475 := by
  intro D e c Γ h σ1 hc aux_sym_4494 hΓ
  obtain ⟨U, t, s, sp⟩ := aux_sym_2926 D 3 three_pos dvd_rfl
  obtain ⟨π, p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ := aux_sym_3763 aux_sym_10256 aux_sym_2 aux_sym_8116 h t s
  obtain ⟨K⟩ := ch D
  have tr := ((aux_sym_7353 D K c).2.2.2.2.2.2.2.2.1 σ1).1
  obtain ⟨e1, e2, -⟩ := aux_sym_8116 D e h
  have aux_sym_7858 : ∀ γ ∈ D.aux_sym_5807 3, ι (aux_sym_5088 γ) = aux_sym_364 D γ ∧ e.map ofReal * aux_sym_364 D γ = aux_sym_364 D γ * e.map ofReal := fun γ m => by
    obtain ⟨e', a, -, b, -⟩ := aux_sym_2 D
    have := congrArg (·.map ofRealHom) (b _ ((cn D).2.2.1 γ (((aux_lem_8125 D 3).1 γ).1 m).1))
    simp only [Matrix.map_mul, ← aux_eq_lem_15695 aux_sym_8116 h a] at this
    refine ⟨Matrix.ext fun _ _ => Rat.cast_intCast _, ?_⟩
    rw [show aux_sym_364 D γ = (γ.1.map (Int.cast : ℤ → ℝ)).map ofRealHom from Matrix.ext fun _ _ => (ofReal_intCast _).symm]
    exact this.symm
  replace e1 : e.map ofReal * e.map ofReal = e.map ofReal :=
    (Matrix.map_mul (f := ofRealHom)).symm.trans (congrArg (·.map ofReal) e1)
  have aux_sym_5223 : e.map ofReal *ᵥ aux_sym_135 c.y = aux_sym_135 c.y := by rw [← eq_of_matrix_lem_759, h.1 _ c.ok.1]
  have e0 : ∀ v, e.map ofReal *ᵥ aux_sym_135 v = 0 → e *ᵥ v = 0 := fun v k =>
    funext fun i => ofReal_injective (congrFun ((eq_of_matrix_lem_759 e v).trans k) i)
  have em : ∀ a, (e * aux_sym_4062 a).map ofReal = e.map ofReal * ι a := fun a =>
    (Matrix.map_mul (f := ofRealHom)).trans (congrArg _ (aux_eq_lem_13948 a))
  simp only [em]
  generalize e.map ofReal = E at *
  have aux_sym_755 := fun x => (e2 x).1.trans (e2 x).2.symm
  obtain ⟨g, u⟩ := ((isUnit_iff_isUnit_det _).2 c.ok.2.2.1.1).exists_right_inv
  have u' := mul_eq_one_comm.1 u
  have hg := aux_sym_10576.aux_decl_130 c.ok.2.2.1.2 u
  have aux_sym_3303 : g * E = E * g := by rw [← mul_one (g * E), ← u, ← mul_assoc, mul_assoc g, ← hc, ← mul_assoc, u', one_mul]
  have am : ∀ q : ℚ, ι (algebraMap ℚ (aux_sym_5046 D.n ℚ) q) = q • 1 := fun q => by
    rw [Algebra.algebraMap_eq_smul_one, map_rat_smul, map_one]
  let 𝒜 : Subalgebra ℚ (aux_sym_5046 D.n ℚ) :=
    { carrier := {A | E * ι A = ι A * E ∧ ∃ B : aux_sym_5046 D.n ℚ, E * ι A * c.h = E * c.h * ι B}
      mul_mem' := fun ⟨a, B, b⟩ ⟨a', B', b'⟩ => ⟨by rw [map_mul, ← mul_assoc, a, mul_assoc, a', mul_assoc], B * B', by
        rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, ← b, a, mul_assoc _ E, mul_assoc, b', ← mul_assoc, ← mul_assoc]⟩
      add_mem' := fun ⟨a, B, b⟩ ⟨a', B', b'⟩ => ⟨by rw [map_add, mul_add, add_mul, a, a'], B + B', by
        rw [map_add, map_add, mul_add, add_mul, mul_add, b, b']⟩
      algebraMap_mem' := fun q => ⟨by simp only [am, mul_smul_comm, smul_mul_assoc, mul_one, one_mul], algebraMap _ _ q, by
        simp only [am, mul_smul_comm, smul_mul_assoc, mul_one]⟩ }
  have a1 : ∀ γ ∈ D.aux_sym_5807 3, aux_sym_5088 γ ∈ 𝒜 := fun γ m => by
    obtain ⟨d, d0, -, k⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero aux_sym_4494 m
    obtain ⟨β, b, q⟩ := hΓ _ k
    refine Algebra.adjoin_le (Set.singleton_subset_iff.2 ?_) (aux_sym_9569 _ γ d d0 (((aux_lem_8125 D 3).1 γ).1 m).2)
    rw [show aux_sym_5088 γ ^ d = aux_sym_5088 (γ ^ d) from (map_pow (Int.castRingHom ℚ).mapMatrix γ.1 d).symm.trans
      (congrArg _ (Units.val_pow_eq_pow_val γ d).symm)]
    exact ⟨(aux_sym_7858 _ k.2).1.symm ▸ (aux_sym_7858 _ k.2).2, aux_sym_5088 β, by rw [(aux_sym_7858 _ k.2).1, (aux_sym_7858 _ b).1, q]⟩
  have a2 : ∀ x, ∃ x', E *ᵥ aux_sym_135 (aux_sym_8218 x') = (E * g) *ᵥ aux_sym_135 (aux_sym_8218 x) := fun x => by
    obtain ⟨-, B, b⟩ := Submodule.span_le (p := 𝒜.toSubmodule) |>.2 (by
      rintro _ ⟨γ, m, rfl⟩
      exact 𝒜.sub_mem (a1 γ m) 𝒜.one_mem) (sp _ (p1 x))
    have aux_sym_8407 : E * ι B = E * ad D.L ℂ (g *ᵥ aux_sym_135 (aux_sym_8218 x)) := by
      rw [(aux_sym_7726 x).2, map_mul, ← mul_assoc, p2, complex_eq_lem_425, ← hc] at b
      rw [hg.aux_eq_lem_13733 u', ← mul_assoc, ← mul_assoc, ← aux_sym_3303, mul_assoc g, mul_assoc g, b, ← mul_assoc, ← mul_assoc, u', one_mul]
    rw [← mulVec_mulVec]
    generalize g *ᵥ aux_sym_135 (aux_sym_8218 x) = z at aux_sym_8407
    obtain ⟨x', k⟩ := eq_of_matrix_lem_467 D.mem (δ := π * B) fun v => by
      rw [← mulVec_mulVec, (aux_sym_7726 _).2, ← mul_assoc, ← (aux_sym_7726 v).1, mul_assoc, mul_assoc, ← mul_sub]
      refine aux_sym_2364 _ _ ?_
      rw [map_sub, map_mul, map_mul, complex_eq_lem_425, complex_eq_lem_425, (e2 _).1, ← aux_eq_lem_5553, mulVec_mulVec, aux_sym_8407, ← mulVec_mulVec, ← (e2 _).1, aux_eq_lem_5927,
        mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, aux_sym_8407, aux_sym_755 (aux_sym_135 (aux_sym_8218 v)), mul_assoc _ E, mul_assoc _ E, aux_sym_8407]
    exact ⟨x', aux_injective_lem_139 D.mem (by rw [← (e2 _).1, ← (e2 _).1, ← complex_eq_lem_425, ← k, map_mul, ← mul_assoc, p2, aux_sym_8407])⟩
  obtain ⟨b, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ : ∃ b : aux_sym_5046 D.n ℚ, E * ι b = E * g ∧ (1 - π) * b = 1 - π ∧ b * (1 - π) = 1 - π := by
    choose f hf using a2
    have k : E * ι (of fun j => f (Pi.single j 1))ᵀ = E * g := eq_of_complex_lem_275 fun j => by
      rw [← hf, ← mulVec_mulVec, aux_eq_lem_5553, mulVec_single_one]
      rfl
    generalize (of fun j => f (Pi.single j 1))ᵀ = b at k
    have i := aux_sym_2364 π 1 (by rw [p2, map_one, mul_one])
    have j := aux_sym_2364 (b * π) b (by rw [map_mul, ← mul_assoc, k, ← aux_sym_3303, mul_assoc, p2])
    refine ⟨π * b + (1 - π), by rw [map_add, map_mul, map_sub, mul_add, mul_sub, ← mul_assoc, p2, k, map_one, mul_one,
      sub_self, add_zero], ?_, ?_⟩
    · linear_combination (norm := noncomm_ring) i - i * b
    · linear_combination (norm := noncomm_ring) i - j
  have aux_sym_9087 : aux_sym_10576 D.L b := fun v => by
    have i := aux_sym_2364 (b * ad D.L ℚ v) (ad D.L ℚ (b *ᵥ v) * b) (by
      rw [map_mul, map_mul, complex_eq_lem_425, complex_eq_lem_425, ← mul_assoc, ← mul_assoc, aux_sym_8407, mul_assoc, hg, (e2 _).1, ← aux_eq_lem_5553, mulVec_mulVec, aux_sym_8407,
        ← mulVec_mulVec, ← (e2 _).2, mul_assoc, aux_sym_8407, ← mul_assoc, aux_sym_755, mul_assoc])
    have j := congrArg (fun M => ad D.L ℚ (M *ᵥ v)) aux_sym_6691
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, aux_sym_6328, (aux_sym_7726 _).2] at j
    linear_combination (norm := noncomm_ring) i + aux_sym_6691 * ad D.L ℚ v - j - ad D.L ℚ (b *ᵥ v) * aux_sym_6691 + (aux_sym_7726 (b *ᵥ v)).1 * b -
      (aux_sym_7726 (b *ᵥ v)).1
  obtain ⟨a, v⟩ := (mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero b.mulVecLin).2 fun v (k : b *ᵥ v = 0) => by
    have i := congrArg (· *ᵥ v) aux_sym_6691
    simp only [← mulVec_mulVec, k, mulVec_zero, sub_mulVec, one_mulVec] at i
    rwa [aux_sym_838 v (e0 _ (by
      rw [← one_mul E, ← u, mul_assoc, aux_sym_3303, ← aux_sym_8407, ← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_5553, k,
        show aux_sym_135 (aux_sym_8218 (0 : aux_sym_3583 D.n ℚ)) = 0 from funext fun _ => by simp [aux_sym_135, aux_sym_8218], mulVec_zero, mulVec_zero])), sub_zero,
      eq_comm] at i)).exists_right_inv
  have v' := mul_eq_one_comm.1 v
  have c1 : E * ι a = E * c.h := by
    rw [← hc, ← mul_one (c.h * E), ← map_one ι, ← v, map_mul, mul_assoc, ← mul_assoc E, aux_sym_8407, ← aux_sym_3303, ← mul_assoc, ← mul_assoc, u,
      one_mul]
  have c2 : aux_sym_10576 D.L (aux_sym_4062 a) := fun x => by
    rw [pi_eq_sum_univ' x, mulVec_sum, sum_eq_of_finset_lem_161, sum_eq_of_finset_lem_161, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show Pi.single j (1 : ℝ) = aux_sym_8218 (Pi.single j 1) from funext fun k => by by_cases e : k = j <;> simp [aux_sym_8218, e],
      mulVec_smul, aux_sym_8511, aux_sym_8511, eq_of_matrix_lem_481, aux_eq_lem_11692, aux_eq_lem_11692, mul_smul_comm, smul_mul_assoc, ← aux_eq_lem_15563, ← aux_eq_lem_15563, aux_sym_9087.aux_decl_130 v]
  have aux_sym_10146 : c.y' = aux_sym_4062 a *ᵥ c.y := aux_sym_10665.Y.aux_eq_lem_5899 (by
    have i : ι a *ᵥ aux_sym_135 c.y = c.h *ᵥ aux_sym_135 c.y := aux_injective_lem_139 D.mem (by
      have j : aux_sym_10576 D.L (ι a) := aux_eq_lem_13948 a ▸ aux_sym_10665.G.aux_lem_10617 c2
      conv_rhs => rw [← aux_sym_5223, mulVec_mulVec, hc, ← c1, ← mulVec_mulVec, ← (e2 _).2]
      rw [j.aux_eq_lem_13733 (g' := ι b) (by rw [← map_mul, v', map_one]), ← aux_sym_5223, ← (e2 _).2]
      simp only [mul_assoc, aux_sym_8407]
      rw [aux_sym_3303, ← mul_assoc E, e1])
    rw [N.complexDef_122, aux_eq_lem_13948, i]
    exact tr)
  refine ⟨a, ⟨⟨(rank_of_isUnit _ (IsUnit.of_mul_eq_one _ v')).trans (Fintype.card_fin _), rfl, aux_sym_9087.aux_decl_130 v, fun x m => ?_⟩,
    fun x k => ?_⟩, c1, aux_sym_10146.symm⟩
  · exact (connectedComponentIn_eq c.ok.2.1).ge ((isPreconnected_connectedComponentIn.image (aux_sym_4062 a *ᵥ ·)
      (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn (F := aux_sym_8060 D.L)
      ⟨_, c.ok.1, aux_sym_10146.symm⟩ (Set.image_subset_iff.2 fun z m => c2.aux_sym_8060 (g' := aux_sym_4062 b) (by rw [← aux_eq_lem_15563, v', aux_eq_lem_4667])
        (aux_sym_10142 m)) ⟨x, m, rfl⟩)
  · have i := congrArg (fun M => a *ᵥ M *ᵥ x) aux_sym_5404
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, aux_sym_838 x (aux_sym_3256 aux_sym_8116 h k), sub_zero] at i
    rw [← i, mulVec_mulVec, v', one_mulVec]
end aux_sym_6671.aux_sym_2962.MatrixSubmoduleNs20
