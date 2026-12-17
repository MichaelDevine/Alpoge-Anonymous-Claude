import Mathlib
import Proofs.Derivation.DerivationMvpolyMatrix95

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7961
open Matrix MvPolynomial
open AuxNs6498 (AuxNs38)

section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {s : AuxNs38} {n N : ℕ}

theorem eq_of_ring_hom_lem_225 (P : aux_sym_6279 A s.N n) (φ : A →+* B) (ψ : B →+* B') (x : aux_sym_3583 s.N B) :
    (P.ad φ x).map ψ = P.ad (ψ.comp φ) (ψ ∘ x) := by
  ext i j; simp [aux_sym_6279.ad, aux_decl_296, Matrix.sum_apply, map_sum]

theorem eq_of_ring_hom_lem_370 (L : MatrixSumStruct N) (ψ : B →+* B') (x : aux_sym_3583 N B) : (ad L B x).map ψ = ad L B' (ψ ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]

theorem eq_of_ring_hom_lem_17 (ψ : B →+* B') : (aux_sym_5325 s B).map ψ = aux_sym_5325 s B' := by
  ext i j; by_cases h : i = j <;> simp [aux_sym_5325, diagonal_apply, h]

theorem sum_eq_lem_126 (L : MatrixSumStruct N) (g : aux_sym_5046 N B) (x : aux_sym_3583 N B) :
    ad L B (g *ᵥ x) = ∑ i, x i • ad L B (fun a => g a i) := by
  simp only [ad, mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

theorem eq_of_ring_hom_lem_11 (P : aux_sym_6279 A s.N n) (φ : A →+* B) (i : Fin s.N) : P.ad φ (Pi.single i 1) = (P.c i).map φ := by
  simp [aux_sym_6279.ad, aux_decl_296, Pi.single_apply]

theorem of_ring_hom_lem_202 {P : aux_sym_6279 A s.N n} {φ : A →+* B} {g : aux_sym_5046 s.N B} (hu : IsUnit g)
    (hb : ∀ i, g * (P.c i).map φ = ad s.L B (fun a => g a i) * g) (hd : g * P.ad φ (φ ∘ P.h) = aux_sym_5325 s B * g) :
    aux_sym_5294 P φ g := by
  refine ⟨hu, fun x => ?_, hd⟩
  calc g * P.ad φ x = ∑ i, x i • (g * (P.c i).map φ) := by
        simp [aux_sym_6279.ad, aux_decl_296, Matrix.mul_sum, Matrix.mul_smul]
    _ = ∑ i, x i • (ad s.L B (fun a => g a i) * g) := by simp only [hb]
    _ = ad s.L B (g *ᵥ x) * g := by rw [sum_eq_lem_126, Finset.sum_mul]; simp [Matrix.smul_mul]

theorem eq_of_ring_hom_lem_37 {P : aux_sym_6279 A s.N n} {φ : A →+* B} {g : aux_sym_5046 s.N B} (h : aux_sym_5294 P φ g) (i : Fin s.N) :
    g * (P.c i).map φ = ad s.L B (fun a => g a i) * g := by
  have e := h.2.1 (Pi.single i 1)
  rw [eq_of_ring_hom_lem_11] at e
  have h2 : g *ᵥ Pi.single i 1 = fun a => g a i := by funext a; simp [mulVec_single]
  rwa [h2] at e

variable (A N) in
abbrev mvpolyDef_173 := MvPolynomial (Fin N × Fin N) A

variable (A N) in
def matrixDef_353 : aux_sym_5046 N (mvpolyDef_173 A N) := Matrix.of fun i j => X (i, j)

variable (P : aux_sym_6279 A s.N n)

def idealAlgHomDef_2 : Ideal (mvpolyDef_173 A s.N) := Ideal.span
  ({r | ∃ i a b, r = (matrixDef_353 A s.N * (P.c i).map (algebraMap A (mvpolyDef_173 A s.N)) -
      ad s.L (mvpolyDef_173 A s.N) (fun a => matrixDef_353 A s.N a i) * matrixDef_353 A s.N) a b} ∪
    {r | ∃ a b, r = (matrixDef_353 A s.N * P.ad (algebraMap A (mvpolyDef_173 A s.N)) (algebraMap A _ ∘ P.h) - aux_sym_5325 s (mvpolyDef_173 A s.N) * matrixDef_353 A s.N) a b})

abbrev detIdealLocalizationDef (w : mvpolyDef_173 A s.N) := Localization.Away (Ideal.Quotient.mk (idealAlgHomDef_2 P) ((matrixDef_353 A s.N).det * w))

def idealRingHomAlgHomDef_4 (w : mvpolyDef_173 A s.N) : mvpolyDef_173 A s.N →+* detIdealLocalizationDef P w :=
  (algebraMap (mvpolyDef_173 A s.N ⧸ idealAlgHomDef_2 P) (detIdealLocalizationDef P w)).comp (Ideal.Quotient.mk (idealAlgHomDef_2 P))

def ringHomAlgHomDef_27 (w : mvpolyDef_173 A s.N) : A →+* detIdealLocalizationDef P w := (idealRingHomAlgHomDef_4 P w).comp (algebraMap A (mvpolyDef_173 A s.N))

def auxDef_1367 (w : mvpolyDef_173 A s.N) : aux_sym_5046 s.N (detIdealLocalizationDef P w) := (matrixDef_353 A s.N).map (idealRingHomAlgHomDef_4 P w)

theorem alg_hom_of_ring_hom_lem_6 (f : mvpolyDef_173 A s.N →+* B) (i : Fin s.N) :
    (matrixDef_353 A s.N * (P.c i).map (algebraMap A (mvpolyDef_173 A s.N)) - ad s.L (mvpolyDef_173 A s.N) (fun a => matrixDef_353 A s.N a i) * matrixDef_353 A s.N).map f =
      (matrixDef_353 A s.N).map f * (P.c i).map (f.comp (algebraMap A (mvpolyDef_173 A s.N))) -
        ad s.L B (fun a => (matrixDef_353 A s.N).map f a i) * (matrixDef_353 A s.N).map f := by
  rw [Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, eq_of_ring_hom_lem_370, Matrix.map_map]
  rfl

theorem alg_hom_of_ring_hom_lem_2 (f : mvpolyDef_173 A s.N →+* B) :
    (matrixDef_353 A s.N * P.ad (algebraMap A (mvpolyDef_173 A s.N)) (algebraMap A _ ∘ P.h) - aux_sym_5325 s (mvpolyDef_173 A s.N) * matrixDef_353 A s.N).map f =
      (matrixDef_353 A s.N).map f * P.ad (f.comp (algebraMap A (mvpolyDef_173 A s.N))) (f.comp (algebraMap A (mvpolyDef_173 A s.N)) ∘ P.h) -
        aux_sym_5325 s B * (matrixDef_353 A s.N).map f := by
  rw [Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, eq_of_ring_hom_lem_225, eq_of_ring_hom_lem_17]
  rfl

theorem ring_hom_le_of_alg_hom_lem_2 (f : mvpolyDef_173 A s.N →+* B) (hf : aux_sym_5294 P (f.comp (algebraMap A (mvpolyDef_173 A s.N))) ((matrixDef_353 A s.N).map f)) :
    idealAlgHomDef_2 P ≤ RingHom.ker f := by
  rw [idealAlgHomDef_2, Ideal.span_le]
  rintro r (⟨i, a, b, rfl⟩ | ⟨a, b, rfl⟩)
  · have hz := alg_hom_of_ring_hom_lem_6 P f i
    rw [eq_of_ring_hom_lem_37 hf i, sub_self] at hz
    have e := congrFun (congrFun hz a) b
    simpa using e
  · have hz := alg_hom_of_ring_hom_lem_2 P f
    rw [hf.2.2, sub_self] at hz
    have e := congrFun (congrFun hz a) b
    simpa using e

theorem aux_lem_25231 (w : mvpolyDef_173 A s.N) : aux_sym_5294 P (ringHomAlgHomDef_27 P w) (auxDef_1367 P w) := by
  have hq : ∀ r ∈ idealAlgHomDef_2 P, idealRingHomAlgHomDef_4 P w r = 0 := fun r hr => by
    simp only [idealRingHomAlgHomDef_4, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
  have hunit : IsUnit (idealRingHomAlgHomDef_4 P w ((matrixDef_353 A s.N).det * w)) :=
    IsLocalization.Away.algebraMap_isUnit (S := detIdealLocalizationDef P w) (Ideal.Quotient.mk (idealAlgHomDef_2 P) ((matrixDef_353 A s.N).det * w))
  refine of_ring_hom_lem_202 ?_ (fun i => ?_) ?_
  · rw [isUnit_iff_isUnit_det, auxDef_1367, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rw [map_mul (idealRingHomAlgHomDef_4 P w)] at hunit
    exact isUnit_of_mul_isUnit_left hunit
  · have e := alg_hom_of_ring_hom_lem_6 P (idealRingHomAlgHomDef_4 P w) i
    have z : (matrixDef_353 A s.N * (P.c i).map (algebraMap A (mvpolyDef_173 A s.N)) - ad s.L (mvpolyDef_173 A s.N) (fun a => matrixDef_353 A s.N a i) * matrixDef_353 A s.N).map
        (idealRingHomAlgHomDef_4 P w) = 0 := by
      ext a b; simp only [Matrix.map_apply, Matrix.zero_apply]
      exact hq _ (Ideal.subset_span (Or.inl ⟨i, a, b, rfl⟩))
    rw [z] at e
    exact sub_eq_zero.mp e.symm
  · have e := alg_hom_of_ring_hom_lem_2 P (idealRingHomAlgHomDef_4 P w)
    have z : (matrixDef_353 A s.N * P.ad (algebraMap A (mvpolyDef_173 A s.N)) (algebraMap A _ ∘ P.h) - aux_sym_5325 s (mvpolyDef_173 A s.N) * matrixDef_353 A s.N).map
        (idealRingHomAlgHomDef_4 P w) = 0 := by
      ext a b; simp only [Matrix.map_apply, Matrix.zero_apply]
      exact hq _ (Ideal.subset_span (Or.inr ⟨a, b, rfl⟩))
    rw [z] at e
    exact sub_eq_zero.mp e.symm

theorem eq_of_ring_hom_lem_76 (w : mvpolyDef_173 A s.N) (y₁ y₂ : detIdealLocalizationDef P w →+* B) (h : y₁.comp (idealRingHomAlgHomDef_4 P w) = y₂.comp (idealRingHomAlgHomDef_4 P w)) : y₁ = y₂ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (Ideal.Quotient.mk (idealAlgHomDef_2 P) ((matrixDef_353 A s.N).det * w))) ?_
  refine Ideal.Quotient.ringHom_ext ?_
  simpa only [idealRingHomAlgHomDef_4, RingHom.comp_assoc] using h

theorem eq_of_ring_hom_lem_133 (w : mvpolyDef_173 A s.N) (y₁ y₂ : detIdealLocalizationDef P w →+* B) (h1 : y₁.comp (ringHomAlgHomDef_27 P w) = y₂.comp (ringHomAlgHomDef_27 P w))
    (h2 : (auxDef_1367 P w).map y₁ = (auxDef_1367 P w).map y₂) : y₁ = y₂ := by
  refine eq_of_ring_hom_lem_76 P w y₁ y₂ (MvPolynomial.ringHom_ext (fun a => ?_) (fun aux_sym_9412 => ?_))
  · have := congrArg (fun f : A →+* B => f a) h1
    simpa [ringHomAlgHomDef_27, MvPolynomial.algebraMap_eq] using this
  · have := congrFun (congrFun h2 aux_sym_9412.1) aux_sym_9412.2
    simpa [auxDef_1367, matrixDef_353] using this

theorem ring_hom_eq_of_mvpoly_eval_lem (w : mvpolyDef_173 A s.N) (φ : A →+* B) (g : aux_sym_5046 s.N B) (hg : aux_sym_5294 P φ g)
    (hw : IsUnit (MvPolynomial.eval₂Hom φ (fun aux_sym_9412 : Fin s.N × Fin s.N => g aux_sym_9412.1 aux_sym_9412.2) w)) :
    ∃! y : detIdealLocalizationDef P w →+* B, y.comp (ringHomAlgHomDef_27 P w) = φ ∧ (auxDef_1367 P w).map y = g := by
  set ev := MvPolynomial.eval₂Hom φ (fun aux_sym_9412 : Fin s.N × Fin s.N => g aux_sym_9412.1 aux_sym_9412.2) with aux_sym_398
  have h_step_55723 : (matrixDef_353 A s.N).map ev = g := by ext i j; simp [matrixDef_353, ev]
  have h_step_22370 : ev.comp (algebraMap A (mvpolyDef_173 A s.N)) = φ := by ext a; simp [ev, MvPolynomial.algebraMap_eq]
  have hgi : aux_sym_5294 P (ev.comp (algebraMap A (mvpolyDef_173 A s.N))) ((matrixDef_353 A s.N).map ev) := by rw [h_step_55723, h_step_22370]; exact hg
  have aux_sym_5181 := ring_hom_le_of_alg_hom_lem_2 P ev hgi
  set aux_sym_6025 := Ideal.Quotient.lift (idealAlgHomDef_2 P) ev (fun a ha => (RingHom.mem_ker).1 (aux_sym_5181 ha)) with h_step_33668
  have hu : IsUnit (aux_sym_6025 (Ideal.Quotient.mk (idealAlgHomDef_2 P) ((matrixDef_353 A s.N).det * w))) := by
    rw [h_step_33668, Ideal.Quotient.lift_mk, map_mul, RingHom.map_det, RingHom.mapMatrix_apply, h_step_55723]
    exact ((isUnit_iff_isUnit_det _).mp hg.1).mul hw
  set y := IsLocalization.Away.lift (S := detIdealLocalizationDef P w) (Ideal.Quotient.mk (idealAlgHomDef_2 P) ((matrixDef_353 A s.N).det * w)) hu with hy
  have aux_sym_4921 : y.comp (idealRingHomAlgHomDef_4 P w) = ev := by
    ext r
    · simp [y, idealRingHomAlgHomDef_4, aux_sym_6025, IsLocalization.Away.lift, IsLocalization.lift_eq]
    · simp [y, idealRingHomAlgHomDef_4, aux_sym_6025, IsLocalization.Away.lift, IsLocalization.lift_eq]
  refine ⟨y, ⟨?_, ?_⟩, fun y' ⟨h1, h2⟩ => eq_of_ring_hom_lem_133 P w y' y ?_ ?_⟩
  · rw [ringHomAlgHomDef_27, ← RingHom.comp_assoc, aux_sym_4921, h_step_22370]
  · rw [auxDef_1367, Matrix.map_map, ← RingHom.coe_comp, aux_sym_4921, h_step_55723]
  · rw [h1, ringHomAlgHomDef_27, ← RingHom.comp_assoc, aux_sym_4921, h_step_22370]
  · rw [h2, auxDef_1367, Matrix.map_map, ← RingHom.coe_comp, aux_sym_4921, h_step_55723]

theorem of_ring_hom_lem_45 {φ : A →+* B} {g : aux_sym_5046 s.N B} (h : aux_sym_5294 P φ g) (ψ : B →+* B') :
    aux_sym_5294 P (ψ.comp φ) (g.map ψ) := by
  refine of_ring_hom_lem_202 (h.1.map (RingHom.mapMatrix ψ)) (fun i => ?_) ?_
  · have e := congrArg (fun M => M.map ψ) (eq_of_ring_hom_lem_37 h i)
    simp only [Matrix.map_mul, eq_of_ring_hom_lem_370, Matrix.map_map] at e
    exact e
  · have e := congrArg (fun M => M.map ψ) h.2.2
    simp only [Matrix.map_mul, eq_of_ring_hom_lem_225, eq_of_ring_hom_lem_17] at e
    simpa [Function.comp_def] using e

theorem mvpoly_eval_of_ring_hom_lem_4 (w : mvpolyDef_173 A s.N) (y : detIdealLocalizationDef P w →+* B) (r : mvpolyDef_173 A s.N) :
    MvPolynomial.eval₂Hom (y.comp (ringHomAlgHomDef_27 P w)) (fun aux_sym_9412 : Fin s.N × Fin s.N => (auxDef_1367 P w).map y aux_sym_9412.1 aux_sym_9412.2) r =
      y (idealRingHomAlgHomDef_4 P w r) := by
  have : MvPolynomial.eval₂Hom (y.comp (ringHomAlgHomDef_27 P w)) (fun aux_sym_9412 : Fin s.N × Fin s.N => (auxDef_1367 P w).map y aux_sym_9412.1 aux_sym_9412.2) =
      y.comp (idealRingHomAlgHomDef_4 P w) := MvPolynomial.ringHom_ext (fun a => by simp [ringHomAlgHomDef_27, MvPolynomial.algebraMap_eq])
    (fun aux_sym_9412 => by simp [auxDef_1367, matrixDef_353])
  exact congrArg (fun f : mvpolyDef_173 A s.N →+* B => f r) this

theorem of_ideal_lem_47 (I : Ideal B) (hI : I ^ 2 = ⊥) (b : B) (h : IsUnit (Ideal.Quotient.mk I b)) : IsUnit b := by
  obtain ⟨c', hc'⟩ := h.exists_right_inv
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c'
  have hj : b * c - 1 ∈ I := by
    rw [← Ideal.Quotient.eq, map_mul, hc', map_one]
  have h_step_34372 : (b * c - 1) * (b * c - 1) = 0 := by
    have : (b * c - 1) * (b * c - 1) ∈ I ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul hj hj
    rwa [hI, Ideal.mem_bot] at this
  have h1 : b * (c * (1 - (b * c - 1))) = 1 := by linear_combination -h_step_34372
  exact isUnit_iff_exists_inv.mpr ⟨_, h1⟩

theorem of_det_lem_18 (hW : idealDef_46) (P : aux_sym_6279 A s.N s.m) (h_step_6258 : P.AuxNs149) (w : mvpolyDef_173 A s.N) (h2 : IsUnit (2 : detIdealLocalizationDef P w))
    (hk : IsUnit (aux_sym_9261 s.L (detIdealLocalizationDef P w)).det) : (ringHomAlgHomDef_27 P w).FormallySmooth := by
  letI := (ringHomAlgHomDef_27 P w).toAlgebra
  show Algebra.FormallySmooth A (detIdealLocalizationDef P w)
  refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI f => ?_
  have h_step_49351 : (f : detIdealLocalizationDef P w →+* B ⧸ I).comp (ringHomAlgHomDef_27 P w) = (Ideal.Quotient.mk I).comp (algebraMap A B) := by
    ext a
    have := f.commutes a
    simp only [RingHom.algebraMap_toAlgebra] at this
    simp [this, Ideal.Quotient.algebraMap_eq]
  set gb := (auxDef_1367 P w).map (f : detIdealLocalizationDef P w →+* B ⧸ I) with hgb
  have h_step_15153 : aux_sym_5294 P ((Ideal.Quotient.mk I).comp (algebraMap A B)) gb := by
    rw [← h_step_49351]; exact of_ring_hom_lem_45 P (aux_lem_25231 P w) _
  set g : aux_sym_5046 s.N B := fun i j => (Ideal.Quotient.mk_surjective (gb i j)).choose with hg
  have h_step_24584 : g.map (Ideal.Quotient.mk I) = gb := by
    ext i j; exact (Ideal.Quotient.mk_surjective (gb i j)).choose_spec
  have h_step_51652 : aux_sym_3254 s B := by
    constructor
    · refine of_ideal_lem_47 I hI _ ?_
      have := h2.map (f : detIdealLocalizationDef P w →+* B ⧸ I)
      have e : (f : detIdealLocalizationDef P w →+* B ⧸ I) 2 = Ideal.Quotient.mk I 2 := by rw [map_ofNat, map_ofNat]
      rwa [e] at this
    · refine of_ideal_lem_47 I hI _ ?_
      have := hk.map (f : detIdealLocalizationDef P w →+* B ⧸ I)
      rw [RingHom.map_det] at this ⊢
      have e1 : (RingHom.mapMatrix (f : detIdealLocalizationDef P w →+* B ⧸ I)) (aux_sym_9261 s.L (detIdealLocalizationDef P w)) = aux_sym_9261 s.L (B ⧸ I) := by
        ext i j; simp [aux_sym_9261]
      have e2 : (RingHom.mapMatrix (Ideal.Quotient.mk I)) (aux_sym_9261 s.L B) = aux_sym_9261 s.L (B ⧸ I) := by
        ext i j; simp [aux_sym_9261]
      rwa [e1, ← e2] at this
  have h_step_41930 : I * I = ⊥ := by rw [← pow_two]; exact hI
  obtain ⟨g', h_step_18392, h_step_11110⟩ := hW s A B P (algebraMap A B) h_step_6258 h_step_51652 I g h_step_41930 (by rw [h_step_24584]; exact h_step_15153)
  have h_step_43012 : g'.map (Ideal.Quotient.mk I) = gb := by
    rw [← h_step_24584]; ext i j
    simp only [Matrix.map_apply]
    exact Ideal.Quotient.eq.mpr (h_step_11110 i j)
  have hw : IsUnit (MvPolynomial.eval₂Hom (algebraMap A B) (fun aux_sym_9412 : Fin s.N × Fin s.N => g' aux_sym_9412.1 aux_sym_9412.2) w) := by
    refine of_ideal_lem_47 I hI _ ?_
    have e : Ideal.Quotient.mk I (MvPolynomial.eval₂Hom (algebraMap A B) (fun aux_sym_9412 : Fin s.N × Fin s.N => g' aux_sym_9412.1 aux_sym_9412.2) w) =
        (f : detIdealLocalizationDef P w →+* B ⧸ I) (idealRingHomAlgHomDef_4 P w w) := by
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, ← mvpoly_eval_of_ring_hom_lem_4 P w (f : detIdealLocalizationDef P w →+* B ⧸ I) w,
        MvPolynomial.coe_eval₂Hom, h_step_49351]
      congr 1
      funext aux_sym_9412
      simp only [Function.comp_apply]
      rw [← hgb, ← h_step_43012, Matrix.map_apply]
    rw [e]
    refine IsUnit.map _ ?_
    have hu := IsLocalization.Away.algebraMap_isUnit (S := detIdealLocalizationDef P w)
      (Ideal.Quotient.mk (idealAlgHomDef_2 P) ((matrixDef_353 A s.N).det * w))
    have : idealRingHomAlgHomDef_4 P w ((matrixDef_353 A s.N).det * w) = idealRingHomAlgHomDef_4 P w (matrixDef_353 A s.N).det * idealRingHomAlgHomDef_4 P w w := map_mul _ _ _
    exact isUnit_of_mul_isUnit_right (this ▸ hu)
  obtain ⟨y, ⟨hy1, hy2⟩, -⟩ := ring_hom_eq_of_mvpoly_eval_lem P w (algebraMap A B) g' h_step_18392 hw
  have hcomm : ∀ a, y (algebraMap A (detIdealLocalizationDef P w) a) = algebraMap A B a := fun a => by
    rw [RingHom.algebraMap_toAlgebra]
    exact congrArg (fun h : A →+* B => h a) hy1
  let y' : detIdealLocalizationDef P w →ₐ[A] B := { toRingHom := y, commutes' := hcomm }
  refine ⟨y', ?_⟩
  apply AlgHom.coe_ringHom_injective
  refine eq_of_ring_hom_lem_133 P w _ _ ?_ ?_
  · rw [h_step_49351]; ext a
    have := congrArg (fun h : A →+* B => h a) hy1
    simp only [RingHom.comp_apply] at this
    show Ideal.Quotient.mk I (y (ringHomAlgHomDef_27 P w a)) = Ideal.Quotient.mk I (algebraMap A B a)
    rw [this]
  · rw [← hgb, ← h_step_43012, ← hy2, Matrix.map_map]
    rfl

theorem aux_lem_17392 : (idealAlgHomDef_2 P).FG := by
  refine Submodule.fg_span (Set.Finite.union ?_ ?_)
  · have : {r | ∃ i a b, r = (matrixDef_353 A s.N * (P.c i).map (algebraMap A (mvpolyDef_173 A s.N)) -
        ad s.L (mvpolyDef_173 A s.N) (fun a => matrixDef_353 A s.N a i) * matrixDef_353 A s.N) a b} =
        Set.range (fun t : Fin s.N × Fin s.N × Fin s.N => (matrixDef_353 A s.N * (P.c t.1).map (algebraMap A (mvpolyDef_173 A s.N)) -
          ad s.L (mvpolyDef_173 A s.N) (fun a => matrixDef_353 A s.N a t.1) * matrixDef_353 A s.N) t.2.1 t.2.2) := by
      ext r; constructor
      · rintro ⟨i, a, b, rfl⟩; exact ⟨(i, a, b), rfl⟩
      · rintro ⟨⟨i, a, b⟩, rfl⟩; exact ⟨i, a, b, rfl⟩
    rw [this]; exact Set.finite_range _
  · have : {r | ∃ a b, r = (matrixDef_353 A s.N * P.ad (algebraMap A (mvpolyDef_173 A s.N)) (algebraMap A (mvpolyDef_173 A s.N) ∘ P.h) -
        aux_sym_5325 s (mvpolyDef_173 A s.N) * matrixDef_353 A s.N) a b} =
        Set.range (fun t : Fin s.N × Fin s.N => (matrixDef_353 A s.N * P.ad (algebraMap A (mvpolyDef_173 A s.N))
          (algebraMap A (mvpolyDef_173 A s.N) ∘ P.h) - aux_sym_5325 s (mvpolyDef_173 A s.N) * matrixDef_353 A s.N) t.1 t.2) := by
      ext r; constructor
      · rintro ⟨a, b, rfl⟩; exact ⟨(a, b), rfl⟩
      · rintro ⟨⟨a, b⟩, rfl⟩; exact ⟨a, b, rfl⟩
    rw [this]; exact Set.finite_range _

theorem aux_lem_23594 (w : mvpolyDef_173 A s.N) : (ringHomAlgHomDef_27 P w).FinitePresentation := by
  refine RingHom.FinitePresentation.comp ?_ (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  refine RingHom.FinitePresentation.comp ?_
    (RingHom.FinitePresentation.of_surjective _ Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact aux_lem_17392 P))
  exact RingHom.finitePresentation_algebraMap.mpr
    (IsLocalization.Away.finitePresentation (Ideal.Quotient.mk (idealAlgHomDef_2 P) ((matrixDef_353 A s.N).det * w)))

theorem of_det_lem_6 (hW : idealDef_46) (P : aux_sym_6279 A s.N s.m) (h_step_6258 : P.AuxNs149) (u : mvpolyDef_173 A s.N) (N₀ : ℕ)
    (hN : (aux_sym_9261 s.L ℤ).det ∣ (N₀ : ℤ)) (h2 : 2 ∣ N₀) : (ringHomAlgHomDef_27 P (C (N₀ : A) * u)).Smooth := by
  have hu := IsLocalization.Away.algebraMap_isUnit (S := detIdealLocalizationDef P (C (N₀ : A) * u))
    (Ideal.Quotient.mk (idealAlgHomDef_2 P) ((matrixDef_353 A s.N).det * (C (N₀ : A) * u)))
  have e : algebraMap _ (detIdealLocalizationDef P (C (N₀ : A) * u)) (Ideal.Quotient.mk (idealAlgHomDef_2 P) ((matrixDef_353 A s.N).det * (C (N₀ : A) * u)))
      = idealRingHomAlgHomDef_4 P _ (matrixDef_353 A s.N).det * ((N₀ : detIdealLocalizationDef P (C (N₀ : A) * u)) * idealRingHomAlgHomDef_4 P _ u) := by
    rw [← RingHom.comp_apply, ← idealRingHomAlgHomDef_4, map_mul (idealRingHomAlgHomDef_4 P _), map_mul (idealRingHomAlgHomDef_4 P _),
      map_natCast (C : A →+* mvpolyDef_173 A s.N) N₀, map_natCast (idealRingHomAlgHomDef_4 P _) N₀]
  rw [e] at hu
  have hN' : IsUnit (N₀ : detIdealLocalizationDef P (C (N₀ : A) * u)) := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right hu)
  rw [RingHom.smooth_def]
  refine ⟨of_det_lem_18 hW P h_step_6258 _ ?_ ?_, aux_lem_23594 P _⟩
  · refine isUnit_of_dvd_unit ?_ hN'
    have := Nat.cast_dvd_cast (α := detIdealLocalizationDef P (C (N₀ : A) * u)) h2
    simpa using this
  · have aux_sym_6527 : aux_sym_9261 s.L (detIdealLocalizationDef P (C (N₀ : A) * u)) = (Int.castRingHom _).mapMatrix (aux_sym_9261 s.L ℤ) := by
      ext i j; simp [aux_sym_9261]
    rw [aux_sym_6527, ← RingHom.map_det]
    refine isUnit_of_dvd_unit ?_ hN'
    have := map_dvd (Int.castRingHom (detIdealLocalizationDef P (C (N₀ : A) * u))) hN
    simpa using this

end

theorem eq_zero_of_ring_hom_complex_lem_8 {R : Type} [CommRing R] [IsReduced R] [hft : Algebra.FiniteType ℤ R]
    (htf : ∀ (m : ℤ) (r : R), m ≠ 0 → (m : R) * r = 0 → r = 0) (r : R) (h : ∀ y : R →+* ℂ, y r = 0) : r = 0 := by
  classical
  by_contra hr
  let M : Submonoid R := Submonoid.powers r ⊔ (nonZeroDivisors ℤ).map (Int.castRingHom R)
  have h0 : (0 : R) ∉ M := by
    intro hm
    obtain ⟨a, ha, b, hb, hab⟩ := Submonoid.mem_sup.mp hm
    obtain ⟨k, rfl⟩ := ha
    obtain ⟨n, hn, rfl⟩ := hb
    have e : ((n : ℤ) : R) * r ^ k = 0 := by rw [mul_comm]; simpa using hab
    exact hr (IsNilpotent.eq_zero ⟨k, htf n _ (nonZeroDivisors.ne_zero hn) e⟩)
  let T := Localization M
  haveI : Nontrivial T := by
    refine ⟨⟨0, 1, fun e => ?_⟩⟩
    have e' : algebraMap R T 0 = algebraMap R T 1 := by simpa using e
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M T).mp e'
    simp only [mul_zero, mul_one] at hc
    exact h0 (hc ▸ c.2)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal T
  letI : Field (T ⧸ m) := Ideal.Quotient.field m
  let y₀ : R →+* T ⧸ m := (Ideal.Quotient.mk m).comp (algebraMap R T)
  have hunit : ∀ x ∈ M, IsUnit (y₀ x) := fun x hx => by
    show IsUnit ((Ideal.Quotient.mk m) (algebraMap R T x))
    exact (IsLocalization.map_units T (⟨x, hx⟩ : M)).map (Ideal.Quotient.mk m)
  have hint : ∀ n : ℤ, n ≠ 0 → ((n : R) : R) ∈ M := fun n hn =>
    Submonoid.mem_sup_right ⟨n, mem_nonZeroDivisors_of_ne_zero hn, rfl⟩
  haveI : CharZero (T ⧸ m) := by
    refine charZero_of_inj_zero fun n hn => ?_
    by_contra aux_sym_1930
    have hu := hunit _ (hint n (by exact_mod_cast aux_sym_1930))
    have : y₀ ((n : ℤ) : R) = 0 := by simpa using hn
    exact hu.ne_zero this
  have hr' : IsUnit (y₀ r) := hunit r (Submonoid.mem_sup_left (Submonoid.mem_powers r))
  obtain ⟨s, hs⟩ := hft.out
  have hfin : Algebra.FiniteType ℚ (T ⧸ m) := by
    refine ⟨⟨insert (y₀ r)⁻¹ (s.image y₀), ?_⟩⟩
    rw [eq_top_iff]
    intro z _
    set S := Algebra.adjoin ℚ (↑(insert (y₀ r)⁻¹ (s.image y₀)) : Set (T ⧸ m))
    have hR : ∀ a : R, y₀ a ∈ S := by
      intro a
      have ha : a ∈ Algebra.adjoin ℤ (s : Set R) := hs ▸ Algebra.mem_top
      induction ha using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)))
      | algebraMap n => simpa using S.intCast_mem n
      | add x y _ _ hx hy => simpa using S.add_mem hx hy
      | mul x y _ _ hx hy => simpa using S.mul_mem hx hy
    have hinv : (y₀ r)⁻¹ ∈ S := Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨a, ⟨x, hx⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M t
    obtain ⟨b, hb, c, hc, rfl⟩ := Submonoid.mem_sup.mp hx
    obtain ⟨k, rfl⟩ := hb
    obtain ⟨n, hn, rfl⟩ := hc
    have aux_sym_1930 : n ≠ 0 := nonZeroDivisors.ne_zero hn
    have h_step_16070 : y₀ ((n : ℤ) : R) = ((n : ℚ) : T ⧸ m) := by simp
    have e : Ideal.Quotient.mk m (IsLocalization.mk' T a (⟨r ^ k * Int.castRingHom R n, hx⟩ : M)) =
        y₀ a * ((y₀ r)⁻¹) ^ k * algebraMap ℚ (T ⧸ m) (n : ℚ)⁻¹ := by
      have hu2 : y₀ (r ^ k * Int.castRingHom R n) ≠ 0 := (hunit _ hx).ne_zero
      have key : Ideal.Quotient.mk m (IsLocalization.mk' T a (⟨r ^ k * Int.castRingHom R n, hx⟩ : M)) *
          y₀ (r ^ k * Int.castRingHom R n) = y₀ a := by
        show Ideal.Quotient.mk m _ * Ideal.Quotient.mk m (algebraMap R T _) = Ideal.Quotient.mk m (algebraMap R T a)
        rw [← map_mul]
        congr 1
        exact IsLocalization.mk'_spec T a ⟨_, hx⟩
      have hyr : y₀ r ≠ 0 := hr'.ne_zero
      have h_step_53006 : ((n : ℤ) : T ⧸ m) ≠ 0 := by
        have := (hunit _ (hint n aux_sym_1930)).ne_zero
        simpa using this
      rw [← key]
      simp only [map_mul, map_pow, eq_intCast, map_inv₀, eq_ratCast, Rat.cast_intCast]
      field_simp
      rw [map_intCast, one_div, inv_pow]
      field_simp
    rw [e]
    exact S.mul_mem (S.mul_mem (hR a) (S.pow_mem hinv k)) (S.algebraMap_mem _)
  haveI : Module.Finite ℚ (T ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℚ (T ⧸ m)
  haveI : Algebra.IsAlgebraic ℚ (T ⧸ m) := Algebra.IsAlgebraic.of_finite ℚ (T ⧸ m)
  let ι : T ⧸ m →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have := h ((ι : T ⧸ m →+* ℂ).comp y₀)
  rw [RingHom.comp_apply] at this
  exact (hr'.map (ι : T ⧸ m →+* ℂ)).ne_zero this

section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {s : AuxNs38} {n N : ℕ}

def mvpolyRingHomEvalDef_9 (g : aux_sym_5046 N B) : MvPolynomial (Fin N) B →+* MvPolynomial (Fin N) B :=
  eval₂Hom (C : B →+* MvPolynomial (Fin N) B) (g.map C *ᵥ X)

theorem eq_of_mvpoly_lem_103 (a b : aux_sym_5046 N B) (F : MvPolynomial (Fin N) B) :
    mvpolyRingHomEvalDef_9 b (mvpolyRingHomEvalDef_9 a F) = mvpolyRingHomEvalDef_9 (a * b) F := by
  have : (mvpolyRingHomEvalDef_9 b).comp (mvpolyRingHomEvalDef_9 a) = mvpolyRingHomEvalDef_9 (a * b) := by
    unfold mvpolyRingHomEvalDef_9
    refine MvPolynomial.ringHom_ext (fun r => by simp) (fun i => ?_)
    simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', mulVec, dotProduct, Matrix.map_apply, Matrix.mul_apply,
      map_sum, map_mul, MvPolynomial.eval₂Hom_C, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  exact congrArg (fun f : MvPolynomial (Fin N) B →+* MvPolynomial (Fin N) B => f F) this

theorem eq_of_mvpoly_lem_165 (F : MvPolynomial (Fin N) B) : mvpolyRingHomEvalDef_9 (1 : aux_sym_5046 N B) F = F := by
  unfold mvpolyRingHomEvalDef_9
  rw [Matrix.map_one _ (map_zero C) (map_one C), one_mulVec]
  have : eval₂Hom (C : B →+* MvPolynomial (Fin N) B) X = RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun r => by simp) (fun i => by simp)
  rw [this]; rfl

theorem mvpoly_eq_lem_126 (g : aux_sym_5046 N B) (Q : MvPolynomial (Fin N) ℤ) :
    aux_sym_6682 (Int.castRingHom B) g Q = mvpolyRingHomEvalDef_9 g (MvPolynomial.map (Int.castRingHom B) Q) := by
  unfold aux_sym_6682 mvpolyRingHomEvalDef_9
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map]

theorem mvpoly_eq_of_ring_hom_lem_23 (g : aux_sym_5046 N B) (Q : MvPolynomial (Fin N) ℤ) (ψ : B →+* B') :
    MvPolynomial.map ψ (aux_sym_6682 (Int.castRingHom B) g Q) = aux_sym_6682 (Int.castRingHom B') (g.map ψ) Q := by
  unfold aux_sym_6682
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i; simp [mulVec, dotProduct, map_sum]

theorem mvpoly_eq_of_ring_hom_lem_26 (g : aux_sym_5046 N B) (F : MvPolynomial (Fin N) B) (ψ : B →+* B') :
    MvPolynomial.map ψ (mvpolyRingHomEvalDef_9 g F) = mvpolyRingHomEvalDef_9 (g.map ψ) (MvPolynomial.map ψ F) := by
  unfold mvpolyRingHomEvalDef_9
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map,
    MvPolynomial.map_comp_C]
  congr 1
  funext i; simp [mulVec, dotProduct, map_sum]

theorem eq_of_ring_hom_lem_271 (g : aux_sym_5046 N B) (hg : IsUnit g) (ψ : B →+* B') : (g⁻¹).map ψ = (g.map ψ)⁻¹ := by
  have hd : IsUnit g.det := (isUnit_iff_isUnit_det _).mp hg
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← Matrix.map_mul, mul_nonsing_inv _ hd, Matrix.map_one _ (map_zero ψ) (map_one ψ)]

variable (P : aux_sym_6279 A s.N n)

def mvpolyRingHomDef (φ : A →+* B) (g : aux_sym_5046 s.N B) (Q : MvPolynomial (Fin s.N) ℤ) : MvPolynomial (Fin s.N) B :=
  mvpolyRingHomEvalDef_9 g⁻¹ (MvPolynomial.map φ (P.τ Q)) - MvPolynomial.map (Int.castRingHom B) Q

theorem mvpoly_eq_of_ring_hom_lem_7 (φ : A →+* B) (g : aux_sym_5046 s.N B) (hg : IsUnit g) (Q) (ψ : B →+* B') :
    MvPolynomial.map ψ (mvpolyRingHomDef P φ g Q) = mvpolyRingHomDef P (ψ.comp φ) (g.map ψ) Q := by
  rw [mvpolyRingHomDef, mvpolyRingHomDef, map_sub, mvpoly_eq_of_ring_hom_lem_26, eq_of_ring_hom_lem_271 g hg, MvPolynomial.map_map, MvPolynomial.map_map,
    show ψ.comp (Int.castRingHom B) = Int.castRingHom B' from RingHom.ext_int _ _]

theorem mvpoly_iff_of_ring_hom_lem {φ : A →+* B} {g : aux_sym_5046 s.N B} (hg : IsUnit g) {Q : MvPolynomial (Fin s.N) ℤ} :
    mvpolyRingHomDef P φ g Q = 0 ↔ aux_sym_6682 (Int.castRingHom B) g Q = MvPolynomial.map φ (P.τ Q) := by
  have hd : IsUnit g.det := (isUnit_iff_isUnit_det _).mp hg
  rw [mvpolyRingHomDef, sub_eq_zero, mvpoly_eq_lem_126]
  constructor
  · intro h
    rw [← h, eq_of_mvpoly_lem_103, nonsing_inv_mul _ hd, eq_of_mvpoly_lem_165]
  · intro h
    rw [← h, eq_of_mvpoly_lem_103, mul_nonsing_inv _ hd, eq_of_mvpoly_lem_165]

theorem eq_of_ring_hom_lem_155 {φ : A →+* B} {g g' : aux_sym_5046 s.N B} (hg : aux_sym_5294 P φ g) (hg' : aux_sym_5294 P φ g') :
    IsUnit (g * g'⁻¹) ∧ (∀ y, g * g'⁻¹ * ad s.L B y = ad s.L B ((g * g'⁻¹) *ᵥ y) * (g * g'⁻¹)) := by
  have hd' : IsUnit g'.det := (isUnit_iff_isUnit_det _).mp hg'.1
  have e1 : g'⁻¹ * g' = 1 := nonsing_inv_mul _ hd'
  have e2 : g' * g'⁻¹ = 1 := mul_nonsing_inv _ hd'
  refine ⟨hg.1.mul (isUnit_nonsing_inv_iff.2 hg'.1), fun y => ?_⟩
  set v := g'⁻¹ *ᵥ y with aux_sym_6589
  have hy : y = g' *ᵥ v := by rw [aux_sym_6589, mulVec_mulVec, e2, one_mulVec]
  have k' : ad s.L B y = g' * P.ad φ v * g'⁻¹ := by
    rw [hg'.2.1 v, ← hy, Matrix.mul_assoc, e2, Matrix.mul_one]
  rw [k', ← mulVec_mulVec, ← aux_sym_6589]
  calc g * g'⁻¹ * (g' * P.ad φ v * g'⁻¹) = (g * P.ad φ v) * g'⁻¹ := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g'⁻¹ g', e1, Matrix.one_mul]
    _ = ad s.L B (g *ᵥ v) * (g * g'⁻¹) := by rw [hg.2.1 v, Matrix.mul_assoc]

theorem eq_of_mvpoly_lem_124 (a b : aux_sym_5046 N B) (Q : MvPolynomial (Fin N) ℤ) :
    aux_sym_6682 (Int.castRingHom B) (a * b) Q = mvpolyRingHomEvalDef_9 b (aux_sym_6682 (Int.castRingHom B) a Q) := by
  rw [mvpoly_eq_lem_126, mvpoly_eq_lem_126, eq_of_mvpoly_lem_103]

def aux_sym_2029 (δ : aux_sym_5046 N ℚ) (Q : MvPolynomial (Fin N) ℤ) : MvPolynomial (Fin N) ℚ :=
  aux_sym_6682 (Int.castRingHom ℚ) δ Q - MvPolynomial.map (Int.castRingHom ℚ) Q

theorem mvpoly_complex_eq_of_ring_hom_lem_3 {l : ℕ} (H : aux_sym_7836.AuxNs4060 s.N l) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) (hL : s.L = H.L)
    (hinv : AuxNs262 H 𝒬) (S : Finset (aux_sym_5046 s.N ℚ))
    (hS : ∀ g, aux_sym_6671.Lie.AuxNs120 H.L g → ∃ δ ∈ S, ∃ k ∈ aux_sym_5566.G H ⊤ ⊤, g = k * AuxNs6498.aux_decl_38 δ)
    (ε : A →+* ℂ) (g : aux_sym_5046 s.N ℂ) (hg : aux_sym_5294 P ε g) (hε : ∃ g', AuxNs199 P 𝒬 ε g') :
    ∃ δ ∈ S, ∀ Q ∈ 𝒬, mvpolyRingHomDef P ε g Q = MvPolynomial.map (Rat.castHom ℂ) (aux_sym_2029 δ Q) := by
  obtain ⟨g', hg'⟩ := hε
  obtain ⟨⟨c, hc⟩, -, -⟩ := hinv
  have h_step_39787 : aux_sym_5566.AuxNs149 c (⊤ : Subring ℂ) :=
    ⟨(c.factorial : ℂ)⁻¹, trivial, inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_pos c).ne')⟩
  obtain ⟨hu, ha⟩ := eq_of_ring_hom_lem_155 P hg'.1 hg
  obtain ⟨δ, hδ, k, hk, hak⟩ := hS (g' * g⁻¹) ⟨hu, by rw [← hL]; exact ha⟩
  obtain ⟨-, h_step_39428⟩ := (hc ℂ h_step_39787 k).1.1 hk
  refine ⟨δ, hδ, fun Q hQ => ?_⟩
  rw [mvpolyRingHomDef, ← hg'.2 Q hQ, mvpoly_eq_lem_126, eq_of_mvpoly_lem_103, ← mvpoly_eq_lem_126, hak, eq_of_mvpoly_lem_124, h_step_39428 Q hQ, ← mvpoly_eq_lem_126,
    aux_sym_2029, map_sub, mvpoly_eq_of_ring_hom_lem_23, MvPolynomial.map_map,
    show (Rat.castHom ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from RingHom.ext_int _ _]
  rfl

theorem coeff_prod_eq_zero_of_mvpoly_lem {R₁ : Type} [CommRing R₁] [IsReduced R₁] [Algebra.FiniteType ℤ R₁]
    (htf : ∀ (m : ℤ) (r : R₁), m ≠ 0 → (m : R₁) * r = 0 → r = 0) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ))
    (ι : A →+* R₁) (g : aux_sym_5046 s.N R₁) (hg : IsUnit g) (S : Finset (aux_sym_5046 s.N ℚ))
    (aux_sym_1515 : ∀ y : R₁ →+* ℂ, ∃ δ ∈ S, ∀ Q ∈ 𝒬, mvpolyRingHomDef P (y.comp ι) (g.map y) Q =
      MvPolynomial.map (Rat.castHom ℂ) (aux_sym_2029 δ Q))
    (Q : MvPolynomial (Fin s.N) ℤ) (hQ : Q ∈ 𝒬) (m : Fin s.N →₀ ℕ) :
    ∏ v ∈ S.image (fun δ => (aux_sym_2029 δ Q).coeff m),
      ((v.den : R₁) * (mvpolyRingHomDef P ι g Q).coeff m - (v.num : R₁)) = 0 := by
  refine eq_zero_of_ring_hom_complex_lem_8 htf _ fun y => ?_
  obtain ⟨δ, hδ, hy⟩ := aux_sym_1515 y
  have hc : y ((mvpolyRingHomDef P ι g Q).coeff m) = (((aux_sym_2029 δ Q).coeff m : ℚ) : ℂ) := by
    have e1 := congrArg (fun p => p.coeff m) (mvpoly_eq_of_ring_hom_lem_7 P ι g hg Q y)
    simp only [MvPolynomial.coeff_map] at e1
    rw [e1, hy Q hQ, MvPolynomial.coeff_map]
    all_goals simp
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_image_of_mem _ hδ) ?_
  rw [map_sub, map_mul, map_natCast, map_intCast, hc]
  have hd : (((aux_sym_2029 δ Q).coeff m).den : ℂ) ≠ 0 := by exact_mod_cast (Rat.den_pos _).ne'
  rw [Rat.cast_def]
  have h3 : (((aux_sym_2029 δ Q).coeff m).den : ℂ) * ((((aux_sym_2029 δ Q).coeff m).num : ℂ) / (((aux_sym_2029 δ Q).coeff m).den : ℂ)) =
      (((aux_sym_2029 δ Q).coeff m).num : ℂ) := by field_simp
  rw [h3, sub_self]

end

section
variable {A : Type} [CommRing A] {s : AuxNs38}

theorem of_ring_hom_lem_16 (hR : auxDef_13361) [IsDomain A] {R : Type} [CommRing R] (ι : A →+* R) (hs : ι.Smooth) : IsReduced R := by
  letI := ι.toAlgebra
  exact hR A R hs

theorem of_ring_hom_lem_164 [Algebra.FiniteType ℤ A] {R : Type} [CommRing R] (ι : A →+* R) (hs : ι.FinitePresentation) :
    Algebra.FiniteType ℤ R := by
  letI := ι.toAlgebra
  haveI : Algebra.FinitePresentation A R := hs
  exact Algebra.FiniteType.trans (S := A) inferInstance inferInstance

theorem ne_zero_of_ring_hom_lem_12 [IsDomain A] [CharZero A] [IsNoetherianRing A] {R : Type} [CommRing R] (ι : A →+* R) (hs : ι.Smooth) :
    ∀ (m : ℤ) (r : R), m ≠ 0 → (m : R) * r = 0 → r = 0 := by
  letI := ι.toAlgebra
  haveI : Algebra.Smooth A R := hs
  haveI : Module.Flat A R := Algebra.Smooth.flat_of_isNoetherianRing A R
  intro m r hm h
  have h_step_52638 : (m : A) ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_ne_zero (Int.cast_ne_zero.mpr hm)
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := R) h_step_52638
  apply hreg
  simp only [Algebra.smul_def, map_intCast, smul_zero, mul_zero]
  exact h

theorem ring_hom_ne_zero_of_mvpoly_complex_lem (hW : idealDef_46) (hR : auxDef_13361) {l : ℕ} (H : aux_sym_7836.AuxNs4060 s.N l) (μ : Fin l → ℤ)
    (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A]
    (P : aux_sym_6279 A s.N s.m) (sh : AuxStruct242 s H μ 𝒬) (ok : P.AuxNs149) (hC : ∀ ε : A →+* ℂ, ∃ g, AuxNs199 P 𝒬 ε g) :
    ∃ (N₁ : ℕ) (R : Type) (_ : CommRing R) (ι : A →+* R) (g₀ : aux_sym_5046 s.N R), 0 < N₁ ∧ ι.Smooth ∧ AuxNs199 P 𝒬 ι g₀ ∧
      ∀ (k : Type) [Field k] (x : A →+* k), (N₁ : k) ≠ 0 → ∀ g, AuxNs199 P 𝒬 x g →
        ∃! y : R →+* k, y.comp ι = x ∧ g₀.map y = g := by
  classical
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  obtain ⟨hL, h_step_33362, -⟩ := sh.aux_sym_8325
  have hinv := sh.inv
  obtain ⟨-, ⟨S, hS⟩, -⟩ := sh.inv
  have hdk : (aux_sym_9261 s.L ℤ).det ≠ 0 := by
    have h := h_step_33362.aux_sym_9261
    rw [← hL] at h
    intro h0; apply h
    have : aux_sym_9261 s.L ℚ = (Int.castRingHom ℚ).mapMatrix (aux_sym_9261 s.L ℤ) := by ext i j; simp [aux_sym_9261]
    rw [this, ← RingHom.map_det, h0, map_zero]
  set W : Finset ℚ := (𝒬 ×ˢ S).biUnion (fun p => (aux_sym_2029 p.2 p.1).coeffs) with h_step_33335
  set N₁ : ℕ := 2 * (aux_sym_9261 s.L ℤ).det.natAbs * ∏ v ∈ W, v.num.natAbs with hN₁
  have h_step_19053 : ∀ v ∈ W, v ≠ 0 := fun v aux_sym_6589 => by
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp aux_sym_6589
    obtain ⟨m, hm, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hp
    exact MvPolynomial.mem_support_iff.mp hm
  have h_step_31426 : 0 < N₁ := Nat.mul_pos (Nat.mul_pos two_pos (Int.natAbs_pos.mpr hdk))
    (Finset.prod_pos fun v aux_sym_6589 => Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (h_step_19053 v aux_sym_6589)))
  have h_step_12064 : (aux_sym_9261 s.L ℤ).det ∣ (N₁ : ℤ) := by
    rw [hN₁]; push_cast
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (by simp : (aux_sym_9261 s.L ℤ).det ∣ |(aux_sym_9261 s.L ℤ).det|) _) _
  have h_step_16116 : 2 ∣ N₁ := by rw [hN₁, mul_assoc]; exact Dvd.intro _ rfl
  have h_step_31558 := of_det_lem_6 hW P ok 1 N₁ h_step_12064 h_step_16116
  haveI : IsReduced (detIdealLocalizationDef P (C (N₁ : A) * 1)) := of_ring_hom_lem_16 hR _ h_step_31558
  have h_step_39667 := of_ring_hom_lem_164 _ (RingHom.smooth_def.mp h_step_31558).2
  haveI : Algebra.FiniteType ℤ (detIdealLocalizationDef P (C (N₁ : A) * 1)) := by
    convert h_step_39667
    exact Subsingleton.elim _ _
  have htf := ne_zero_of_ring_hom_lem_12 _ h_step_31558
  have hg₁ : IsUnit (auxDef_1367 P (C (N₁ : A) * 1)) := (aux_lem_25231 P _).1
  have aux_sym_1515 : ∀ y : detIdealLocalizationDef P (C (N₁ : A) * 1) →+* ℂ, ∃ δ ∈ S, ∀ Q ∈ 𝒬,
      mvpolyRingHomDef P (y.comp (ringHomAlgHomDef_27 P _)) ((auxDef_1367 P _).map y) Q = MvPolynomial.map (Rat.castHom ℂ) (aux_sym_2029 δ Q) :=
    fun y => mvpoly_complex_eq_of_ring_hom_lem_3 P H 𝒬 hL hinv S hS _ _ (of_ring_hom_lem_45 P (aux_lem_25231 P _) y) (hC _)
  have hF := coeff_prod_eq_zero_of_mvpoly_lem P htf 𝒬 (ringHomAlgHomDef_27 P _) (auxDef_1367 P _) hg₁ S aux_sym_1515
  set R₁ := detIdealLocalizationDef P (C (N₁ : A) * 1) with hR₁
  set ι₁ := ringHomAlgHomDef_27 P (C (N₁ : A) * 1) with hι₁
  set g₁ := auxDef_1367 P (C (N₁ : A) * 1) with h_step_22278
  set U : R₁ := ∏ Q ∈ 𝒬, ∏ m ∈ (mvpolyRingHomDef P ι₁ g₁ Q).support,
    ∏ v ∈ (S.image (fun δ => (aux_sym_2029 δ Q).coeff m)).erase 0, ((v.den : R₁) * (mvpolyRingHomDef P ι₁ g₁ Q).coeff m - (v.num : R₁))
    with h_step_6651
  have hU : IsUnit (algebraMap R₁ (Localization.Away U) U) := IsLocalization.Away.algebraMap_isUnit U
  have aux_sym_2075 : ∀ Q ∈ 𝒬, ∀ m ∈ (mvpolyRingHomDef P ι₁ g₁ Q).support, IsUnit (algebraMap R₁ (Localization.Away U)
      (∏ v ∈ (S.image (fun δ => (aux_sym_2029 δ Q).coeff m)).erase 0,
        ((v.den : R₁) * (mvpolyRingHomDef P ι₁ g₁ Q).coeff m - (v.num : R₁)))) := fun Q hQ m hm =>
    isUnit_of_dvd_unit (map_dvd _ ((Finset.dvd_prod_of_mem (fun m => ∏ v ∈ (S.image (fun δ => (aux_sym_2029 δ Q).coeff m)).erase 0,
        ((v.den : R₁) * (mvpolyRingHomDef P ι₁ g₁ Q).coeff m - (v.num : R₁))) hm).trans
      (Finset.dvd_prod_of_mem (fun Q => ∏ m ∈ (mvpolyRingHomDef P ι₁ g₁ Q).support,
        ∏ v ∈ (S.image (fun δ => (aux_sym_2029 δ Q).coeff m)).erase 0,
          ((v.den : R₁) * (mvpolyRingHomDef P ι₁ g₁ Q).coeff m - (v.num : R₁))) hQ))) hU
  have hc0 : ∀ Q ∈ 𝒬, ∀ m, algebraMap R₁ (Localization.Away U) ((mvpolyRingHomDef P ι₁ g₁ Q).coeff m) = 0 := by
    intro Q hQ m
    by_cases hm : m ∈ (mvpolyRingHomDef P ι₁ g₁ Q).support
    · have h_step_7463 := hF Q hQ m
      have hu := aux_sym_2075 Q hQ m hm
      by_cases h0 : (0 : ℚ) ∈ S.image (fun δ => (aux_sym_2029 δ Q).coeff m)
      · rw [← Finset.mul_prod_erase _ _ h0] at h_step_7463
        have e0 : (((0 : ℚ).den : R₁) * (mvpolyRingHomDef P ι₁ g₁ Q).coeff m - ((0 : ℚ).num : R₁)) =
            (mvpolyRingHomDef P ι₁ g₁ Q).coeff m := by simp
        rw [e0] at h_step_7463
        have := congrArg (algebraMap R₁ (Localization.Away U)) h_step_7463
        rw [map_mul (algebraMap R₁ (Localization.Away U)), map_zero (algebraMap R₁ (Localization.Away U))] at this
        exact hu.mul_left_eq_zero.mp this
      · rw [Finset.erase_eq_of_notMem h0] at hu
        have := congrArg (algebraMap R₁ (Localization.Away U)) h_step_7463
        rw [map_zero (algebraMap R₁ (Localization.Away U))] at this
        rw [this] at hu
        haveI : Subsingleton (Localization.Away U) := subsingleton_of_zero_eq_one (isUnit_zero_iff.mp hu)
        exact Subsingleton.elim _ _
    · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero (algebraMap R₁ (Localization.Away U))]
  have h_step_28837 : IsUnit (g₁.map (algebraMap R₁ (Localization.Away U))) := hg₁.map (RingHom.mapMatrix _)
  have h_step_2266 : AuxNs199 P 𝒬 ((algebraMap R₁ (Localization.Away U)).comp ι₁) (g₁.map (algebraMap R₁ (Localization.Away U))) := by
    refine ⟨of_ring_hom_lem_45 P (aux_lem_25231 P _) _, fun Q hQ => ?_⟩
    rw [← mvpoly_iff_of_ring_hom_lem P h_step_28837, ← mvpoly_eq_of_ring_hom_lem_7 P ι₁ g₁ hg₁ Q]
    ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
    exact hc0 Q hQ m
  have h_step_39299 : ((algebraMap R₁ (Localization.Away U)).comp ι₁).Smooth :=
    RingHom.Smooth.comp h_step_31558 ((RingHom.smooth_algebraMap (R := R₁) (S := Localization.Away U)).mpr
      (Algebra.Smooth.of_isLocalization_Away U))
  refine ⟨N₁, Localization.Away U, inferInstance, (algebraMap R₁ (Localization.Away U)).comp ι₁,
    g₁.map (algebraMap R₁ (Localization.Away U)), h_step_31426, h_step_39299, h_step_2266, ?_⟩
  intro k _ x hN g hg
  have hw : IsUnit (MvPolynomial.eval₂Hom x (fun aux_sym_9412 : Fin s.N × Fin s.N => g aux_sym_9412.1 aux_sym_9412.2) (C (N₁ : A) * 1)) := by
    have e : MvPolynomial.eval₂Hom x (fun aux_sym_9412 : Fin s.N × Fin s.N => g aux_sym_9412.1 aux_sym_9412.2) (C (N₁ : A) * 1) = (N₁ : k) := by
      simp
    rw [e]
    exact isUnit_iff_ne_zero.mpr hN
  obtain ⟨y₁, ⟨hy1, hy2⟩, h_step_241⟩ := ring_hom_eq_of_mvpoly_eval_lem P _ x g hg.1 hw
  have h_step_36501 : ∀ Q ∈ 𝒬, ∀ m, y₁ ((mvpolyRingHomDef P ι₁ g₁ Q).coeff m) = 0 := by
    intro Q hQ m
    have e1 := congrArg (fun p => p.coeff m) (mvpoly_eq_of_ring_hom_lem_7 P ι₁ g₁ hg₁ Q y₁)
    simp only [MvPolynomial.coeff_map] at e1
    have e2 : y₁.comp ι₁ = x := hy1
    have aux_sym_7858 : g₁.map y₁ = g := hy2
    rw [e1, e2, aux_sym_7858, (mvpoly_iff_of_ring_hom_lem P hg.1.1).mpr (hg.2 Q hQ)]
    all_goals simp
  have hyU : IsUnit (y₁ U) := by
    rw [isUnit_iff_ne_zero, h_step_6651, map_prod y₁, Finset.prod_ne_zero_iff]
    intro Q hQ
    rw [map_prod y₁, Finset.prod_ne_zero_iff]
    intro m hm
    rw [map_prod y₁, Finset.prod_ne_zero_iff]
    intro v aux_sym_6589
    rw [map_sub y₁, map_mul y₁, map_natCast y₁, map_intCast y₁, h_step_36501 Q hQ m, mul_zero, zero_sub, neg_ne_zero]
    obtain ⟨aux_sym_10642, h_step_699⟩ := Finset.mem_erase.mp aux_sym_6589
    obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp h_step_699
    have h_step_144 : (aux_sym_2029 δ Q).coeff m ∈ W :=
      Finset.mem_biUnion.mpr ⟨(Q, δ), Finset.mem_product.mpr ⟨hQ, hδ⟩, MvPolynomial.coeff_mem_coeffs _ aux_sym_10642⟩
    intro h0
    apply hN
    have hd : ((aux_sym_2029 δ Q).coeff m).num.natAbs ∣ N₁ := by
      rw [hN₁]; exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ h_step_144) _
    obtain ⟨c, hc⟩ := hd
    rw [hc, Nat.cast_mul]
    have : ((((aux_sym_2029 δ Q).coeff m).num.natAbs : ℕ) : k) = 0 := by
      rw [← Int.cast_natCast]
      rcases Int.natAbs_eq ((aux_sym_2029 δ Q).coeff m).num with e | e
      · rw [← e]; exact h0
      · rw [show ((((aux_sym_2029 δ Q).coeff m).num.natAbs : ℕ) : ℤ) = -((aux_sym_2029 δ Q).coeff m).num by omega, Int.cast_neg, h0,
          neg_zero]
    rw [this, zero_mul]
  have hy₂ : (IsLocalization.Away.lift U hyU).comp (algebraMap R₁ (Localization.Away U)) = y₁ :=
    IsLocalization.Away.lift_comp U hyU
  refine ⟨IsLocalization.Away.lift U hyU, ⟨?_, ?_⟩, fun y ⟨h1, h2⟩ => ?_⟩
  · rw [← RingHom.comp_assoc, hy₂, hy1]
  · rw [Matrix.map_map, ← RingHom.coe_comp, hy₂, hy2]
  · apply IsLocalization.ringHom_ext (Submonoid.powers U)
    rw [hy₂]
    refine h_step_241 _ ⟨?_, ?_⟩
    · rw [RingHom.comp_assoc]; exact h1
    · rw [RingHom.coe_comp, ← Matrix.map_map]; exact h2

end

theorem of_mvpoly_ring_hom_lem_29 {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {s : AuxNs38} {n : ℕ} {P : aux_sym_6279 A s.N n}
    {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {φ : A →+* B} {g : aux_sym_5046 s.N B}
    (h : AuxNs199 P 𝒬 φ g) (ψ : B →+* B') : AuxNs199 P 𝒬 (ψ.comp φ) (g.map ψ) := by
  refine ⟨of_ring_hom_lem_45 P h.1 ψ, fun Q hQ => ?_⟩
  rw [← mvpoly_eq_of_ring_hom_lem_23, h.2 Q hQ, MvPolynomial.map_map]

theorem ring_hom_complex_le_of_ideal_lem {A : Type} [CommRing A] [IsDomain A] [CharZero A] [hft : Algebra.FiniteType ℤ A] (J : Ideal A)
    (aux_sym_5952 : ∀ n : ℤ, n ≠ 0 → (n : A) ∉ J) : ∃ ε : A →+* ℂ, J ≤ RingHom.ker ε := by
  classical
  let M : Submonoid A := (nonZeroDivisors ℤ).map (Int.castRingHom A)
  let T := Localization M
  have h_step_1732 : J.map (algebraMap A T) ≠ ⊤ := by
    intro htop
    have h1 : (1 : T) ∈ J.map (algebraMap A T) := htop ▸ Submodule.mem_top
    obtain ⟨⟨j, t⟩, h_step_15035⟩ := (IsLocalization.mem_map_algebraMap_iff M T).mp h1
    rw [one_mul] at h_step_15035
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M T).mp h_step_15035
    obtain ⟨n, hn, hnt⟩ := Submonoid.mem_map.mp t.2
    obtain ⟨n', hn', hnc⟩ := Submonoid.mem_map.mp c.2
    have hc0 : (c : A) ≠ 0 := by
      rw [← hnc]; exact Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hn')
    have aux_sym_3332 : (t : A) = j := mul_left_cancel₀ hc0 hc
    apply aux_sym_5952 n (nonZeroDivisors.ne_zero hn)
    have e : ((n : ℤ) : A) = j := by rw [← aux_sym_3332, ← hnt]; rfl
    rw [e]; exact j.2
  obtain ⟨m, hm, h_step_45809⟩ := Ideal.exists_le_maximal _ h_step_1732
  letI : Field (T ⧸ m) := Ideal.Quotient.field m
  let y₀ : A →+* T ⧸ m := (Ideal.Quotient.mk m).comp (algebraMap A T)
  have hunit : ∀ x ∈ M, IsUnit (y₀ x) := fun x hx => by
    show IsUnit ((Ideal.Quotient.mk m) (algebraMap A T x))
    exact (IsLocalization.map_units T (⟨x, hx⟩ : M)).map (Ideal.Quotient.mk m)
  have hint : ∀ n : ℤ, n ≠ 0 → ((n : A) : A) ∈ M := fun n hn =>
    Submonoid.mem_map.mpr ⟨n, mem_nonZeroDivisors_of_ne_zero hn, rfl⟩
  haveI : CharZero (T ⧸ m) := by
    refine charZero_of_inj_zero fun n hn => ?_
    by_contra aux_sym_1930
    have hu := hunit _ (hint n (by exact_mod_cast aux_sym_1930))
    have : y₀ ((n : ℤ) : A) = 0 := by simpa using hn
    exact hu.ne_zero this
  obtain ⟨s, hs⟩ := hft.out
  have hfin : Algebra.FiniteType ℚ (T ⧸ m) := by
    refine ⟨⟨s.image y₀, ?_⟩⟩
    rw [eq_top_iff]
    intro z _
    set S := Algebra.adjoin ℚ (↑(s.image y₀) : Set (T ⧸ m))
    have hR : ∀ a : A, y₀ a ∈ S := by
      intro a
      have ha : a ∈ Algebra.adjoin ℤ (s : Set A) := hs ▸ Algebra.mem_top
      induction ha using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
      | algebraMap n => simpa using S.intCast_mem n
      | add x y _ _ hx hy => simpa using S.add_mem hx hy
      | mul x y _ _ hx hy => simpa using S.mul_mem hx hy
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨a, ⟨x, hx⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M t
    obtain ⟨n, hn, rfl⟩ := Submonoid.mem_map.mp hx
    have aux_sym_1930 : n ≠ 0 := nonZeroDivisors.ne_zero hn
    have key : Ideal.Quotient.mk m (IsLocalization.mk' T a (⟨Int.castRingHom A n, hx⟩ : M)) *
        y₀ (Int.castRingHom A n) = y₀ a := by
      show Ideal.Quotient.mk m _ * Ideal.Quotient.mk m (algebraMap A T _) = Ideal.Quotient.mk m (algebraMap A T a)
      rw [← map_mul]
      congr 1
      exact IsLocalization.mk'_spec T a ⟨_, hx⟩
    have h_step_53006 : ((n : ℤ) : T ⧸ m) ≠ 0 := by
      have := (hunit _ (hint n aux_sym_1930)).ne_zero
      simpa using this
    have e : Ideal.Quotient.mk m (IsLocalization.mk' T a (⟨Int.castRingHom A n, hx⟩ : M)) =
        y₀ a * algebraMap ℚ (T ⧸ m) (n : ℚ)⁻¹ := by
      rw [← key]
      simp only [map_mul, eq_intCast, map_inv₀, eq_ratCast, Rat.cast_intCast, map_intCast]
      field_simp
    rw [e]
    exact S.mul_mem (hR a) (S.algebraMap_mem _)
  haveI : Module.Finite ℚ (T ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℚ (T ⧸ m)
  haveI : Algebra.IsAlgebraic ℚ (T ⧸ m) := Algebra.IsAlgebraic.of_finite ℚ (T ⧸ m)
  let ι : T ⧸ m →ₐ[ℚ] ℂ := IsAlgClosed.lift
  refine ⟨(ι : T ⧸ m →+* ℂ).comp y₀, fun j hj => ?_⟩
  rw [RingHom.mem_ker, RingHom.comp_apply]
  have : y₀ j = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (h_step_45809 (Ideal.mem_map_of_mem _ hj))
  rw [this, map_zero]

def idealRingHomAlgHomDef_2 : Prop := ∀ (A R k : Type) [CommRing A] [CommRing R] [Field k] [IsAlgClosed k] [Algebra A R],
  Algebra.FiniteType A R → ∀ (x : A →+* k) (q : Ideal R), q.IsPrime → q.comap (algebraMap A R) = RingHom.ker x →
    ∃ y : R →+* k, y.comp (algebraMap A R) = x

theorem aux_lem_6468 (hW : idealDef_46) (hR : auxDef_13361) (hP : idealRingHomAlgHomDef_2) : auxDef_11570 := by
  intro s l H μ 𝒬 A _ _ _ _ P sh ok hC
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  obtain ⟨N₁, R, _, ι, g₀, hN₁, aux_sym_4595, hiso, huniq⟩ := ring_hom_ne_zero_of_mvpoly_complex_lem hW hR H μ 𝒬 P sh ok hC
  have hlift : ∀ ε : A →+* ℂ, ∃ y : R →+* ℂ, y.comp ι = ε := fun ε => by
    obtain ⟨g, hg⟩ := hC ε
    obtain ⟨y, ⟨h1, -⟩, -⟩ := huniq ℂ ε (by exact_mod_cast hN₁.ne') g hg
    exact ⟨y, h1⟩
  letI := ι.toAlgebra
  haveI : Algebra.Smooth A R := aux_sym_4595
  haveI : Module.Flat A R := Algebra.Smooth.flat_of_isNoetherianRing A R
  have hopen : IsOpenMap (PrimeSpectrum.comap (algebraMap A R)) :=
    PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
  set Z := (Set.range (PrimeSpectrum.comap (algebraMap A R)))ᶜ with h_step_28647
  have aux_sym_5944 : IsClosed Z := hopen.isOpen_range.isClosed_compl
  set J := PrimeSpectrum.vanishingIdeal Z with h_step_5234
  have h_step_44086 : PrimeSpectrum.zeroLocus (J : Set A) = Z := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, aux_sym_5944.closure_eq]
  have aux_sym_5952 : ∃ n : ℤ, n ≠ 0 ∧ (n : A) ∈ J := by
    by_contra aux_sym_8036
    push_neg at aux_sym_8036
    obtain ⟨ε, hε⟩ := ring_hom_complex_le_of_ideal_lem J aux_sym_8036
    obtain ⟨y, hy⟩ := hlift ε
    have hmem : (⟨RingHom.ker ε, RingHom.ker_isPrime ε⟩ : PrimeSpectrum A) ∈ Z := by
      rw [← h_step_44086, PrimeSpectrum.mem_zeroLocus]; exact hε
    apply hmem
    refine ⟨⟨RingHom.ker y, RingHom.ker_isPrime y⟩, ?_⟩
    ext a
    simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, RingHom.mem_ker, RingHom.algebraMap_toAlgebra]
    rw [← hy, RingHom.comp_apply]
  obtain ⟨M₀, h_step_7816, h_step_27089⟩ := aux_sym_5952
  refine ⟨N₁ * M₀.natAbs, R, inferInstance, ι, g₀, Nat.mul_pos hN₁ (Int.natAbs_pos.mpr h_step_7816), aux_sym_4595, hiso, ?_⟩
  intro k _ x hN
  have hN1 : (N₁ : k) ≠ 0 := fun h => hN (by rw [Nat.cast_mul, h, zero_mul])
  have hM : (M₀ : k) ≠ 0 := by
    intro h
    apply hN
    rw [Nat.cast_mul, ← Int.cast_natCast (M₀.natAbs)]
    rcases Int.natAbs_eq M₀ with e | e
    · rw [← e, h, mul_zero]
    · rw [show ((M₀.natAbs : ℕ) : ℤ) = -M₀ by omega, Int.cast_neg, h, neg_zero, mul_zero]
  refine ⟨fun hac => ?_, fun g hg => huniq k x hN1 g hg⟩
  have hp : (⟨RingHom.ker x, RingHom.ker_isPrime x⟩ : PrimeSpectrum A) ∉ Z := by
    rw [← h_step_44086, PrimeSpectrum.mem_zeroLocus]
    intro hsub
    have := hsub h_step_27089
    simp only [SetLike.mem_coe, RingHom.mem_ker, map_intCast] at this
    exact hM this
  obtain ⟨q, hq⟩ := not_not.mp hp
  have hq' : q.asIdeal.comap (algebraMap A R) = RingHom.ker x := by
    have := congrArg PrimeSpectrum.asIdeal hq
    simpa using this
  obtain ⟨y, hy⟩ := hP A R k inferInstance x q.asIdeal q.2 hq'
  refine ⟨g₀.map y, ?_⟩
  have hy' : y.comp ι = x := hy
  rw [← hy']
  exact of_mvpoly_ring_hom_lem_29 hiso y

theorem aux_lem_28425 : idealRingHomAlgHomDef_2 := by
  intro A R k _ _ _ _ _ hft x q hq h_step_14307
  classical
  haveI := hq
  haveI : (RingHom.ker x).IsPrime := RingHom.ker_isPrime x
  let π : A →+* R ⧸ q := (Ideal.Quotient.mk q).comp (algebraMap A R)
  have hπ : ∀ a, π a = 0 ↔ x a = 0 := fun a => by
    rw [← RingHom.mem_ker (f := x), ← h_step_14307, Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem
  let M : Submonoid (R ⧸ q) := (RingHom.ker x).primeCompl.map π
  have h0 : (0 : R ⧸ q) ∉ M := by
    intro hm
    obtain ⟨a, ha, h⟩ := Submonoid.mem_map.mp hm
    exact ha ((hπ a).mp h)
  let T := Localization M
  haveI : Nontrivial T := by
    refine ⟨⟨0, 1, fun e => ?_⟩⟩
    have e' : algebraMap (R ⧸ q) T 0 = algebraMap (R ⧸ q) T 1 := by simpa using e
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M T).mp e'
    simp only [mul_zero, mul_one] at hc
    exact h0 (hc ▸ c.2)
  obtain ⟨n, hn⟩ := Ideal.exists_maximal T
  letI : Field (T ⧸ n) := Ideal.Quotient.field n
  let y₀ : R ⧸ q →+* T ⧸ n := (Ideal.Quotient.mk n).comp (algebraMap (R ⧸ q) T)
  have hunit : ∀ z ∈ M, IsUnit (y₀ z) := fun z hz => by
    show IsUnit ((Ideal.Quotient.mk n) (algebraMap (R ⧸ q) T z))
    exact (IsLocalization.map_units T (⟨z, hz⟩ : M)).map (Ideal.Quotient.mk n)
  let e : A ⧸ RingHom.ker x →+* T ⧸ n := Ideal.Quotient.lift (RingHom.ker x) (y₀.comp π) (fun a ha => by
    have : π a = 0 := (hπ a).mpr (RingHom.mem_ker.mp ha)
    simp [this])
  have he : Function.Injective e := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    by_contra aux_sym_8036
    have ha : a ∉ RingHom.ker x := fun h => aux_sym_8036 (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    have hu := hunit (π a) (Submonoid.mem_map.mpr ⟨a, ha, rfl⟩)
    exact hu.ne_zero hz
  letI : Algebra (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n) := (IsFractionRing.lift he).toAlgebra
  letI : Algebra (FractionRing (A ⧸ RingHom.ker x)) k := (IsFractionRing.lift (RingHom.kerLift_injective x)).toAlgebra
  have h_step_4308 : ∀ a, y₀ (π a) = algebraMap (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n)
      (algebraMap (A ⧸ RingHom.ker x) (FractionRing (A ⧸ RingHom.ker x)) (Ideal.Quotient.mk _ a)) := fun a => by
    rw [RingHom.algebraMap_toAlgebra, IsFractionRing.lift_algebraMap]
    rfl
  obtain ⟨s, hs⟩ := hft.out
  have hfin : Algebra.FiniteType (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n) := by
    refine ⟨⟨s.image (y₀.comp (Ideal.Quotient.mk q)), ?_⟩⟩
    rw [eq_top_iff]
    intro z _
    set S := Algebra.adjoin (FractionRing (A ⧸ RingHom.ker x))
      (↑(s.image (y₀.comp (Ideal.Quotient.mk q))) : Set (T ⧸ n))
    have hE : ∀ a : A, y₀ (π a) ∈ S := fun a => by rw [h_step_4308]; exact S.algebraMap_mem _
    have hR : ∀ r : R, y₀ (Ideal.Quotient.mk q r) ∈ S := by
      intro r
      have hr : r ∈ Algebra.adjoin A (s : Set R) := hs ▸ Algebra.mem_top
      induction hr using Algebra.adjoin_induction with
      | mem r hr => exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hr))
      | algebraMap a => exact hE a
      | add r t _ _ hr ht => simpa using S.add_mem hr ht
      | mul r t _ _ hr ht => simpa using S.mul_mem hr ht
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨d, ⟨m, hm⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M t
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective d
    have hu := hunit m hm
    have key : Ideal.Quotient.mk n (IsLocalization.mk' T (Ideal.Quotient.mk q r) (⟨m, hm⟩ : M)) * y₀ m =
        y₀ (Ideal.Quotient.mk q r) := by
      show Ideal.Quotient.mk n _ * Ideal.Quotient.mk n (algebraMap (R ⧸ q) T _) =
        Ideal.Quotient.mk n (algebraMap (R ⧸ q) T _)
      rw [← map_mul]
      congr 1
      exact IsLocalization.mk'_spec T _ ⟨m, hm⟩
    have hinv : (y₀ m)⁻¹ ∈ S := by
      obtain ⟨a, -, rfl⟩ := Submonoid.mem_map.mp hm
      rw [h_step_4308, ← map_inv₀]
      exact S.algebraMap_mem _
    have e2 : Ideal.Quotient.mk n (IsLocalization.mk' T (Ideal.Quotient.mk q r) (⟨m, hm⟩ : M)) =
        y₀ (Ideal.Quotient.mk q r) * (y₀ m)⁻¹ := by
      rw [← key, mul_assoc, mul_inv_cancel₀ hu.ne_zero, mul_one]
    rw [e2]
    exact S.mul_mem (hR r) hinv
  haveI : Module.Finite (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n) :=
    finite_of_finite_type_of_isJacobsonRing (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n)
  haveI : Algebra.IsAlgebraic (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n) :=
    Algebra.IsAlgebraic.of_finite (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n)
  haveI : Module.IsTorsionFree (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n) := by
    first
      | exact DivisionSemiring.to_moduleIsTorsionFree
      | exact Module.DivisionSemiring.to_moduleIsTorsionFree
      | exact (Module.isTorsionFree_iff_algebraMap_injective).2 (RingHom.injective _)
      | exact (Algebra.isTorsionFree_iff_algebraMap_injective).2 (RingHom.injective _)
  let ι : T ⧸ n →ₐ[FractionRing (A ⧸ RingHom.ker x)] k := IsAlgClosed.lift
  refine ⟨(ι : T ⧸ n →+* k).comp (y₀.comp (Ideal.Quotient.mk q)), ?_⟩
  ext a
  show ι (y₀ (π a)) = x a
  rw [h_step_4308, ι.commutes, RingHom.algebraMap_toAlgebra, IsFractionRing.lift_algebraMap]
  rfl

theorem aux_lem_8944 (hW : idealDef_46) (hR : auxDef_13361) : auxDef_11570 := aux_lem_6468 hW hR aux_lem_28425

end aux_sym_6671.aux_sym_7961
