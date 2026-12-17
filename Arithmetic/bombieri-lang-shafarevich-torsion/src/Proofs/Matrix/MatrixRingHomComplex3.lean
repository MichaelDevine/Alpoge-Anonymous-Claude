import Proofs.NumberField.NumberFieldMvpolyMatrixDefs5
import Proofs.Matrix.MatrixSubmoduleRingHomMem
set_option autoImplicit false

noncomputable section
namespace aux_sym_3085.P.MatrixRingHomNs8
open AuxNs1944 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 aux_sym_4240 aux_sym_4240.aux_sym_7528 Matrix Module

def aux_sym_5630 {I J : Type} (x : I → ℂ) (y : J → ℂ) : I × J → ℂ := fun p => x p.1 * y p.2

section
variable {I J : Type}

theorem eq_of_complex_lem_816 (c d : ℂ) (x : I → ℂ) (y : J → ℂ) : aux_sym_5630 (c • x) (d • y) = (c * d) • aux_sym_5630 x y := by
  funext p
  simp only [aux_sym_5630, Pi.smul_apply, smul_eq_mul]
  ring

theorem eq_of_complex_lem_1039 (c : ℂ) (x : I → ℂ) (y : J → ℂ) : aux_sym_5630 (c • x) y = c • aux_sym_5630 x y := by
  funext p
  simp only [aux_sym_5630, Pi.smul_apply, smul_eq_mul]
  ring

theorem eq_of_complex_lem_388 (c : ℂ) (x : I → ℂ) (y : J → ℂ) : aux_sym_5630 x (c • y) = c • aux_sym_5630 x y := by
  funext p
  simp only [aux_sym_5630, Pi.smul_apply, smul_eq_mul]
  ring

theorem aux_ne_zero_lem_73 {x : I → ℂ} {y : J → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_5630 x y ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  exact Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩

theorem aux_ne_zero_lem_478 {x : I → Q} {y : J → Q} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_4751 x y ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  exact Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩

theorem eq_of_ring_hom_complex_lem_57 (e : Q →+* ℂ) (a : I → Q) (b : J → Q) : aux_sym_5630 (e ∘ a) (e ∘ b) = e ∘ aux_sym_4751 a b := by
  funext p
  simp only [aux_sym_5630, aux_sym_4751, Function.comp_apply, map_mul]

theorem complex_deriv_of_norm_lem_12 [Fintype I] [Fintype J] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → I → ℂ} {f' : E → J → ℂ}
    (h : Differentiable ℂ f) (h' : Differentiable ℂ f') : Differentiable ℂ fun z => aux_sym_5630 (f z) (f' z) :=
  differentiable_pi.2 fun p => (differentiable_pi.1 h p.1).mul (differentiable_pi.1 h' p.2)

end

theorem aux_sym_4160 (χ χ' a b c d : ℂ) (h : a + b = c + d) :
    χ * Complex.exp a * (χ' * Complex.exp b) = χ * Complex.exp c * (χ' * Complex.exp d) := by
  have e : Complex.exp a * Complex.exp b = Complex.exp c * Complex.exp d := by
    rw [← Complex.exp_add, ← Complex.exp_add, h]
  linear_combination χ * χ' * e

variable {g : ℕ}

theorem aux_sym_8343 (H : Matrix (Fin g) (Fin g) ℂ) (z w l : Fin g → ℂ) : aux_sym_106 H (z + w) l = aux_sym_106 H z l + aux_sym_106 H w l := by
  simp only [aux_sym_106, Matrix.mulVec_add, dotProduct_add]

theorem aux_sym_6822 (H : Matrix (Fin g) (Fin g) ℂ) (z w l : Fin g → ℂ) : aux_sym_106 H (z - w) l = aux_sym_106 H z l - aux_sym_106 H w l := by
  simp only [aux_sym_106, Matrix.mulVec_sub, dotProduct_sub]

theorem aux_sym_875 (H : Matrix (Fin g) (Fin g) ℂ) (z l : Fin g → ℂ) : aux_sym_106 H (-z) l = -aux_sym_106 H z l := by
  simp only [aux_sym_106, Matrix.mulVec_neg, dotProduct_neg]

theorem aux_sym_7267 (H : Matrix (Fin g) (Fin g) ℂ) (z l : Fin g → ℂ) : aux_sym_106 H z (-l) = -aux_sym_106 H z l := by
  simp only [aux_sym_106, star_neg, neg_dotProduct]

theorem aux_sym_3969 {ι : Type} [Fintype ι] {Λ : AddSubgroup (Fin g → ℂ)} {X : (Fin g → ℂ) → ι → ℂ}
    (h : aux_sym_5356 (RingHom.id ℂ) Λ X) : Cone Set.univ fun p : (Fin g → ℂ) × (Fin g → ℂ) => aux_sym_5630 (X p.1) (X p.2) := by
  have hd : Differentiable ℂ fun p : (Fin g → ℂ) × (Fin g → ℂ) => aux_sym_5630 (X p.1) (X p.2) :=
    complex_deriv_of_norm_lem_12 (h.diff.comp differentiable_fst) (h.diff.comp differentiable_snd)
  refine ⟨isOpen_univ, isPreconnected_univ, AuxNs2092.K.complex_of_deriv_lem_4 isOpen_univ hd.differentiableOn,
    fun p _ => aux_ne_zero_lem_73 (h.ne _) (h.ne _), ?_, ?_⟩
  · obtain ⟨C, hC, hc⟩ := h.aux_sym_1588
    refine ⟨C ×ˢ C, hC.prod hC, Set.subset_univ _, fun p _ => ?_⟩
    obtain ⟨z, hz, h1⟩ := hc p.1
    obtain ⟨w, hw, h2⟩ := hc p.2
    obtain ⟨c, e1⟩ := (h.inj _ _).2 h1
    obtain ⟨d, e2⟩ := (h.inj _ _).2 h2
    refine ⟨(z, w), ⟨hz, hw⟩, c * d, ?_⟩
    show aux_sym_5630 (X p.1) (X p.2) = (c * d) • aux_sym_5630 (X z) (X w)
    rw [e1, e2, eq_of_complex_lem_816]
  · intro p _ t c hc
    have key : ∀ i j, X p.1 i * fderiv ℂ X p.2 t.2 j + X p.2 j * fderiv ℂ X p.1 t.1 i = c * (X p.1 i * X p.2 j) := by
      intro i j
      have a1 : HasFDerivAt (fun q : (Fin g → ℂ) × (Fin g → ℂ) => X q.1 i)
          (((ContinuousLinearMap.proj i).comp (fderiv ℂ X p.1)).comp (ContinuousLinearMap.fst ℂ _ _)) p :=
        (hasFDerivAt_pi'.1 (h.diff p.1).hasFDerivAt i).comp p hasFDerivAt_fst
      have a2 : HasFDerivAt (fun q : (Fin g → ℂ) × (Fin g → ℂ) => X q.2 j)
          (((ContinuousLinearMap.proj j).comp (fderiv ℂ X p.2)).comp (ContinuousLinearMap.snd ℂ _ _)) p :=
        (hasFDerivAt_pi'.1 (h.diff p.2).hasFDerivAt j).comp p hasFDerivAt_snd
      have a3 := hasFDerivAt_pi'.1 (hd p).hasFDerivAt (i, j)
      have aux_sym_6438 := a3.unique (a1.mul a2)
      have aux_sym_6135 : fderiv ℂ (fun p : (Fin g → ℂ) × (Fin g → ℂ) => aux_sym_5630 (X p.1) (X p.2)) p t (i, j) =
          X p.1 i * fderiv ℂ X p.2 t.2 j + X p.2 j * fderiv ℂ X p.1 t.1 i := DFunLike.congr_fun aux_sym_6438 t
      rw [← aux_sym_6135, hc]
      rfl
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne p.1)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne p.2)
    rw [Pi.zero_apply] at hi hj
    refine Prod.ext (h.aux_sym_8220 p.1 t.1 (c - fderiv ℂ X p.2 t.2 j / X p.2 j) ?_)
      (h.aux_sym_8220 p.2 t.2 (c - fderiv ℂ X p.1 t.1 i / X p.1 i) ?_)
    · funext i'
      rw [Pi.smul_apply, smul_eq_mul]
      refine mul_left_cancel₀ hj ?_
      have e := div_mul_cancel₀ (fderiv ℂ X p.2 t.2 j) hj
      linear_combination key i' j + X p.1 i' * e
    · funext j'
      rw [Pi.smul_apply, smul_eq_mul]
      refine mul_left_cancel₀ hi ?_
      have e := div_mul_cancel₀ (fderiv ℂ X p.1 t.1 i) hi
      linear_combination key i j' + X p.2 j' * e

variable {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ}

theorem aux_lem_6004 (h : aux_sym_3548 Λ H ϑ) {l : Fin g → ℂ} (hl : l ∈ Λ) (z w : Fin g → ℂ) : ∃ c : ℂ,
    aux_sym_5630 (ϑ (z + l + w)) (ϑ (z + l - w)) = c • aux_sym_5630 (ϑ (z + w)) (ϑ (z - w)) ∧ aux_sym_5630 (ϑ (z + l)) (ϑ (z + l)) = c • aux_sym_5630 (ϑ z) (ϑ z) := by
  obtain ⟨χ, -, e⟩ := h.aux_sym_5201 l hl
  refine ⟨_, ?_, by rw [e, eq_of_complex_lem_816]⟩
  rw [add_right_comm z l w, add_sub_right_comm z l w, e, e, eq_of_complex_lem_816]
  congr 1
  refine aux_sym_4160 _ _ _ _ _ _ ?_
  rw [aux_sym_8343, aux_sym_6822]
  ring

theorem aux_eq_lem_15237 (h : aux_sym_3548 Λ H ϑ) {l : Fin g → ℂ} (hl : l ∈ Λ) (z w : Fin g → ℂ) : ∃ c : ℂ,
    aux_sym_5630 (ϑ (z + (w + l))) (ϑ (z - (w + l))) = c • aux_sym_5630 (ϑ (z + w)) (ϑ (z - w)) ∧
      aux_sym_5630 (ϑ (w + l)) (ϑ (-(w + l))) = c • aux_sym_5630 (ϑ w) (ϑ (-w)) := by
  obtain ⟨χ, -, e⟩ := h.aux_sym_5201 l hl
  obtain ⟨χ', -, e'⟩ := h.aux_sym_5201 (-l) (neg_mem hl)
  refine ⟨_, ?_, by rw [neg_add, e, e', eq_of_complex_lem_816]⟩
  rw [← add_assoc, show z - (w + l) = z - w + -l by abel, e, e', eq_of_complex_lem_816]
  congr 1
  refine aux_sym_4160 _ _ _ _ _ _ ?_
  simp only [aux_sym_8343, aux_sym_6822, aux_sym_875, aux_sym_7267]
  ring

theorem complex_eq_lem_368 (h : aux_sym_3548 Λ H ϑ) {l m : Fin g → ℂ} (hl : l ∈ Λ) (hm : m ∈ Λ) (z w : Fin g → ℂ) : ∃ c : ℂ,
    aux_sym_5630 (ϑ (z + l + (w + m))) (ϑ (z + l - (w + m))) = c • aux_sym_5630 (ϑ (z + w)) (ϑ (z - w)) ∧
      aux_sym_5630 (aux_sym_5630 (ϑ (z + l)) (ϑ (z + l))) (aux_sym_5630 (ϑ (w + m)) (ϑ (-(w + m)))) = c • aux_sym_5630 (aux_sym_5630 (ϑ z) (ϑ z)) (aux_sym_5630 (ϑ w) (ϑ (-w))) := by
  obtain ⟨c, h1, h2⟩ := aux_lem_6004 h hl z (w + m)
  obtain ⟨d, h3, h4⟩ := aux_eq_lem_15237 h hm z w
  exact ⟨c * d, by rw [h1, h3, smul_smul], by rw [h2, h4, eq_of_complex_lem_816]⟩

end aux_sym_3085.P.MatrixRingHomNs8

open aux_sym_3085.P.MatrixRingHomNs8 in
theorem aux_sym_3085.P.aux_sym_6125 (hk : aux_sym_3085.aux_sym_7685) (aux_sym_10135 : aux_sym_3085.auxDef_9635) (cmp : aux_sym_3085.auxDef_10406) : aux_sym_3085.auxDef_578 := by
  intro g G _ e Λ u hb I _ H y hs
  obtain ⟨ϑ, hT, aux_sym_8036, aux_sym_6589⟩ := hs.ex
  obtain ⟨n, Λ', X, hle, hX⟩ := hb.aux_sym_3763
  obtain ⟨r, hr⟩ := aux_sym_2950.T.complex_dist_mem_lem_4 hb.aux_sym_5846
  obtain ⟨B, hB⟩ := cmp ((Fin g → ℂ) × (Fin g → ℂ)) (I × I) ((I × I) × (I × I)) (Fin n × Fin n) e
    (fun p => aux_sym_5630 (ϑ (p.1 + p.2)) (ϑ (p.1 - p.2))) (fun p => aux_sym_5630 (aux_sym_5630 (ϑ p.1) (ϑ p.1)) (aux_sym_5630 (ϑ p.2) (ϑ (-p.2))))
    (fun p => aux_sym_5630 (X p.1) (X p.2)) (Metric.closedBall 0 r ×ˢ Metric.closedBall 0 r)
    (complex_deriv_of_norm_lem_12 (hT.diff.comp (differentiable_fst.add differentiable_snd))
      (hT.diff.comp (differentiable_fst.sub differentiable_snd)))
    (complex_deriv_of_norm_lem_12 (complex_deriv_of_norm_lem_12 (hT.diff.comp differentiable_fst) (hT.diff.comp differentiable_fst))
      (complex_deriv_of_norm_lem_12 (hT.diff.comp differentiable_snd) (hT.diff.comp differentiable_snd.neg)))
    (fun p => ⟨aux_ne_zero_lem_73 (aux_sym_8036 _) (aux_sym_8036 _), aux_ne_zero_lem_73 (aux_ne_zero_lem_73 (aux_sym_8036 _) (aux_sym_8036 _)) (aux_ne_zero_lem_73 (aux_sym_8036 _) (aux_sym_8036 _))⟩) (aux_sym_3969 hX)
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) (by
      rintro ⟨z, w⟩
      obtain ⟨l, hl, h1⟩ := hr z
      obtain ⟨m, hm, h2⟩ := hr w
      obtain ⟨c, h3, h4⟩ := complex_eq_lem_368 hT (neg_mem hl) (neg_mem hm) (z + l) (w + m)
      rw [add_neg_cancel_right, add_neg_cancel_right] at h3 h4
      obtain ⟨c1, e1⟩ := (hX.inj z (z + l)).2 (by rw [sub_add_cancel_left]; exact neg_mem (hle hl))
      obtain ⟨c2, e2⟩ := (hX.inj w (w + m)).2 (by rw [sub_add_cancel_left]; exact neg_mem (hle hm))
      refine ⟨(z + l, w + m), ⟨h1, h2⟩, c, c1 * c2, h3, h4, ?_⟩
      show aux_sym_5630 (X z) (X w) = (c1 * c2) • aux_sym_5630 (X (z + l)) (X (w + m))
      rw [← eq_of_complex_lem_816, ← e1, ← e2])
  have hy : ∀ a, y a ≠ 0 := by
    intro a h0
    obtain ⟨z, hz⟩ := hb.aux_sym_1139 a
    obtain ⟨c, hc⟩ := aux_sym_6589 z a hz
    refine aux_sym_8036 z ?_
    rw [hc, h0]
    funext i
    simp
  have main : ∀ a b, |(aux_sym_3085.ht ∘ y) (a + b) + (aux_sym_3085.ht ∘ y) (a - b) - 2 * (aux_sym_3085.ht ∘ y) a - (aux_sym_3085.ht ∘ y) b -
      (aux_sym_3085.ht ∘ y) (-b)| ≤ B := by
    intro a b
    obtain ⟨z, hz⟩ := hb.aux_sym_1139 a
    obtain ⟨w, hw⟩ := hb.aux_sym_1139 b
    obtain ⟨c1, e1⟩ := aux_sym_6589 (z + w) (a + b) (add_mem hz hw)
    obtain ⟨c2, e2⟩ := aux_sym_6589 (z - w) (a - b) (sub_mem hz hw)
    obtain ⟨aux_sym_10146, aux_sym_7858⟩ := aux_sym_6589 z a hz
    obtain ⟨aux_sym_10046, aux_sym_755⟩ := aux_sym_6589 w b hw
    obtain ⟨aux_sym_4544, aux_sym_6595⟩ := aux_sym_6589 (-w) (-b) (neg_mem hw)
    have h1 := hB (z, w) (aux_sym_3085.aux_sym_4751 (y (a + b)) (y (a - b))) (aux_sym_3085.aux_sym_4751 (aux_sym_3085.aux_sym_4751 (y a) (y a)) (aux_sym_3085.aux_sym_4751 (y b) (y (-b))))
      (c1 * c2) (aux_sym_10146 * aux_sym_10146 * (aux_sym_10046 * aux_sym_4544)) (by
        show aux_sym_5630 (ϑ (z + w)) (ϑ (z - w)) = _
        rw [e1, e2, eq_of_complex_lem_816, eq_of_ring_hom_complex_lem_57]) (by
        show aux_sym_5630 (aux_sym_5630 (ϑ z) (ϑ z)) (aux_sym_5630 (ϑ w) (ϑ (-w))) = _
        rw [aux_sym_7858, aux_sym_755, aux_sym_6595, eq_of_complex_lem_816, eq_of_complex_lem_816, eq_of_complex_lem_816, eq_of_ring_hom_complex_lem_57, eq_of_ring_hom_complex_lem_57, eq_of_ring_hom_complex_lem_57])
    rw [(hk I I _ _).2.2.2.1 (hy _) (hy _),
      (hk (I × I) (I × I) _ _).2.2.2.1 (aux_ne_zero_lem_478 (hy _) (hy _)) (aux_ne_zero_lem_478 (hy _) (hy _)),
      (hk I I (y a) (y a)).2.2.2.1 (hy _) (hy _), (hk I I (y b) (y (-b))).2.2.2.1 (hy _) (hy _)] at h1
    simp only [Function.comp_apply]
    convert h1 using 2
    ring
  obtain ⟨h1, h2⟩ := aux_sym_10135 G (aux_sym_3085.ht ∘ y) B (fun a => (hk I I (y a) (y a)).1) main
  exact ⟨h1, 4 * B, h2⟩
