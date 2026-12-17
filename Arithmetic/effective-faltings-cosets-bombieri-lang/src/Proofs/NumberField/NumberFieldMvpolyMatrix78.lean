module
public import Proofs.MvPolynomial.MvpolyPolyMatrix48

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389.AuxNs5524
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def mvpolyMatrixFinsetDef_3 {A : Type} [CommRing A] [Algebra ℤ A] (T : Finset ι) (aux_sym_6104 : ι → MvPolynomial ι ℤ)
    (x : ι → A) :
    Matrix {i // i ∉ T} {i // i ∉ T} A :=
  Matrix.of fun i l => aeval x (pderiv l.1 (aux_sym_6104 i.1))

private lemma aeval_eq_of_mvpoly_ring_hom_lem_9 {σ A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A]
    [Algebra ℤ B] (φ : A →+* B) (w : σ → A) (p : MvPolynomial σ ℤ) :
    aeval (φ ∘ w) p = φ (aeval w p) := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private lemma sum_eq_of_finset_lem_18 {M : Type} [AddCommMonoid M] (T : Finset ι)
    (f : ι → M) (hf : ∀ l ∈ T, f l = 0) :
    ∑ l, f l = ∑ l : {l // l ∉ T}, f l := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f,
    Finset.sum_eq_zero (fun l _ => hf l.1 l.2), zero_add]

private lemma det_aeval_iff_of_mvpoly_lem {F : Type} [Field F] [Algebra ℤ F] (T : Finset ι)
    (aux_sym_6104 : ι → MvPolynomial ι ℤ) (x : ι → F) :
    mvpolyFinsetAevalDef_14 T aux_sym_6104 x ↔ (∀ i ∉ T, aeval x (aux_sym_6104 i) = 0) ∧ (mvpolyMatrixFinsetDef_3 T aux_sym_6104 x).det ≠ 0 := by
  refine and_congr_right fun _ => ⟨fun h aux_sym_6395 => ?_, fun aux_sym_6395 v aux_sym_6589 hs => ?_⟩
  · obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr aux_sym_6395
    let v : ι → F := fun l => if h : l ∈ T then 0 else u ⟨l, h⟩
    have aux_sym_6589 : v = 0 := by
      refine h v (fun l hl => by simp [v, hl]) (fun i hi => ?_)
      rw [sum_eq_of_finset_lem_18 T _ (fun l hl => by simp [v, hl])]
      have := congrFun hu ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, mvpolyMatrixFinsetDef_3, Matrix.of_apply, Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v, l.2, mul_comm]
    exact hu0 (funext fun d => by simpa [v, d.2] using congrFun aux_sym_6589 d.1)
  · by_contra aux_sym_8036
    let u : {i // i ∉ T} → F := fun d => v d.1
    have hu : (mvpolyMatrixFinsetDef_3 T aux_sym_6104 x).mulVec u = 0 := by
      funext i
      have := hs i.1 i.2
      rw [sum_eq_of_finset_lem_18 T _ (fun l hl => by simp [aux_sym_6589 l hl])] at this
      simp only [Matrix.mulVec, dotProduct, mvpolyMatrixFinsetDef_3, Matrix.of_apply, Pi.zero_apply, u]
      rw [← this]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have hu0 : u ≠ 0 := by
      intro h0
      refine aux_sym_8036 (funext fun l => ?_)
      by_cases hl : l ∈ T
      · exact aux_sym_6589 l hl
      · exact congrFun h0 ⟨l, hl⟩
    exact aux_sym_6395 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu0, hu⟩)

theorem localization_alg_hom_of_mvpoly_lem {ι F : Type} [Fintype ι] [Field F] (T : Finset ι)
    (aux_sym_6104 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : mvpolyFinsetAevalDef_14 T aux_sym_6104 x) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l) (hw : ∀ i ∉ T, aeval w (aux_sym_6104 i) = 0) :
    mvpolyFinsetAevalDef_14 T aux_sym_6104
      (fun i => algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F)) (w i)) := by
  classical
  set φ := algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
  have hW : (fun i => φ (w i)) = φ ∘ w := rfl
  have hx0 : (MvPowerSeries.constantCoeff : MvPowerSeries T F →+* F) ∘ w = x := funext hw0
  rw [det_aeval_iff_of_mvpoly_lem] at hx ⊢
  refine ⟨fun i hi => by rw [hW, aeval_eq_of_mvpoly_ring_hom_lem_9, hw i hi, map_zero], ?_⟩
  have h_step_24634 : mvpolyMatrixFinsetDef_3 T aux_sym_6104 (φ ∘ w) = φ.mapMatrix (mvpolyMatrixFinsetDef_3 T aux_sym_6104 w) := by
    ext i l
    simp [mvpolyMatrixFinsetDef_3, aeval_eq_of_mvpoly_ring_hom_lem_9]
  have h_step_30343 : (MvPowerSeries.constantCoeff : MvPowerSeries T F →+* F).mapMatrix
      (mvpolyMatrixFinsetDef_3 T aux_sym_6104 w) = mvpolyMatrixFinsetDef_3 T aux_sym_6104 x := by
    ext i l
    simp [mvpolyMatrixFinsetDef_3, ← hx0, aeval_eq_of_mvpoly_ring_hom_lem_9]
  rw [hW, h_step_24634, ← RingHom.map_det]
  intro h0
  apply hx.2
  have hinj := IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
  rw [← h_step_30343, ← RingHom.map_det, hinj (h0.trans (map_zero φ).symm), map_zero]

end AuxNs3019.AuxNs4389.AuxNs5524
