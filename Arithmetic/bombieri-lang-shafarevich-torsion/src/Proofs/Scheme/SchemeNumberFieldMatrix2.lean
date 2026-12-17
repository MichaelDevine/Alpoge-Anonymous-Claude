import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.Matrix.MatrixLinearMapSubgroupIff
import Proofs.Scheme.SchemeMvpolyIdeal3

namespace AuxNs4304.AuxNs98

open AuxNs2092.K aux_sym_1701 Matrix SchemeGaloisNs NumberField Height CategoryTheory AlgebraicGeometry AuxNs3983

namespace AuxNs792

variable {K : AuxStruct297} {A : AuxNs4256 K} {m : ℕ}

def aux_sym_271 (c : AuxNs6103 A.X (Fin m)) : AuxStruct9 A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

theorem ring_hom_lem_17 (c : AuxNs6103 A.X (Fin m)) {R : Type} [CommRing R] (ψ : K →+* R)
    {P : aux_sym_3628 A (RingHom.id K)} {y : Fin m → K} (h : c.AuxNs2941 P.aux_decl_92 y) :
    c.AuxNs2941 (aux_sym_3628.map A ψ (RingHom.comp_id ψ) P).aux_decl_92 fun i => ψ (y i) :=
  AuxStruct9.aux_sym_6738.map (aux_sym_271 c) ψ h

theorem ne_zero_of_scheme_lem_2 (c : AuxNs6103 A.X (Fin m)) {R : Type} [CommRing R] [Nontrivial R]
    {P : Spec (.of R) ⟶ A.X.left} {y : Fin m → R} (h : c.AuxNs2941 P y) : y ≠ 0 := fun z => by
  obtain ⟨j, -, u, -⟩ := h
  exact u.ne_zero (congrFun z j)

theorem aux_lem_266 (c : AuxNs6103 A.X (Fin m)) {R : Type} [Field R] (ψ : K →+* R) :
    Function.Injective (aux_sym_3628.map A ψ (RingHom.comp_id ψ)) := fun P Q h => by
  let c' := aux_sym_271 c
  obtain ⟨x, hx⟩ := c'.aux_sym_4273 P.aux_decl_92
  obtain ⟨y, hy⟩ := c'.aux_sym_4273 Q.aux_decl_92
  have e : schemeRingHomDef_27 ψ ≫ P.aux_decl_92 = schemeRingHomDef_27 ψ ≫ Q.aux_decl_92 := congrArg aux_sym_3628.aux_decl_92 h
  have hy' := AuxStruct9.aux_sym_6738.map c' ψ hy
  rw [← e] at hy'
  obtain ⟨a, ha⟩ := (AuxStruct9.aux_sym_6738.smul c' (AuxStruct9.aux_sym_6738.map c' ψ hx)).1 hy'
  obtain ⟨j, -, xj, -⟩ := id hx
  have hψ : ψ (x j) ≠ 0 := (xj.map ψ).ne_zero
  have hj : ψ (y j) = a * ψ (x j) := by simpa [Units.smul_def] using congrFun ha j
  have hb : ∀ i, y i = y j / x j * x i := fun i => ψ.injective (by
    have hi : ψ (y i) = a * ψ (x i) := by simpa [Units.smul_def] using congrFun ha i
    rw [map_mul, map_div₀, hi, hj, mul_div_cancel_right₀ _ hψ])
  have hb₀ : y j / x j ≠ 0 := fun z => ne_zero_of_scheme_lem_2 c hy (funext fun i => by
    rw [hb i, z, zero_mul, Pi.zero_apply])
  have hP : c'.aux_sym_6738 P.aux_decl_92 y := (AuxStruct9.aux_sym_6738.smul c' hx).2 ⟨Units.mk0 _ hb₀, funext fun i => by
    simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul, ← hb i]⟩
  exact aux_sym_3628.ext (congrArg (fun f => f.left) (AuxStruct9.aux_sym_6738.ext c' (P := P.hom) (Q := Q.hom) hP hy))

end AuxNs792

open AuxNs792 in
theorem aux_sym_8918 : AuxNs1616 → AuxNs792 := by
  intro hS K _ A e m c U t u hu k Z X P hX
  have law := (hS K A e m c U t u hu k Z X hX).2.2
  have h_step_7675 := hu.surj
  set ι := e.comp (algebraMap K aux_sym_4014)
  let aux_sym_10091 := aux_sym_3628.map A ι (RingHom.comp_id ι)
  have h_step_38011 : ∀ Q, (aux_sym_10091 Q).aux_decl_92 = schemeRingHomDef_27 ι ≫ Q.aux_decl_92 := fun Q => rfl
  have aux_sym_625 : Function.Surjective Z.cover := fun Q => by
    obtain ⟨v, rfl⟩ := h_step_7675 Q
    obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 Z.det_ne_zero.isUnit) v
    obtain ⟨R, hR⟩ := Z.aux_sym_5808.aux_lem_29120
    obtain ⟨x, rfl⟩ := R.surjective w
    exact ⟨x, by rw [Z.aux_sym_7629, hR]⟩
  obtain ⟨a, ha⟩ := aux_sym_625 (aux_sym_10091 P)
  have hj : ∀ j : ℤ, Z.cover (j • a) = aux_sym_10091 (j • P) := fun j => by rw [map_zsmul, map_zsmul, ha]
  have hn : ∀ j : ℤ, Z.cover (-(j • a)) = aux_sym_10091 (-(j • P)) := fun j => by rw [map_neg, map_neg, hj]
  refine ⟨a, fun σ => (law σ a a).2 ?_, fun j => ⟨?_, ?_, fun y y' hy hy' => ?_⟩⟩
  · have fix : (σ.1 : ℂ →+* ℂ).comp ι = ι := RingHom.ext fun z => σ.2 _ ⟨_, z.2, rfl⟩
    show (Z.cover a).aux_decl_92 = schemeRingHomDef_27 (σ.1 : ℂ →+* ℂ) ≫ (Z.cover a).aux_decl_92
    rw [ha, h_step_38011, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, fix]
  · show (Z.cover (j • a)).aux_decl_92 = _
    rw [hj]
    rfl
  · rw [hX.periods, hj]
    exact ⟨fun h => aux_lem_266 c ι (h.trans (map_zero aux_sym_10091).symm), fun h => by rw [h, map_zero]⟩
  · have k₁ := Z.aux_sym_9165 (j • a)
    have k₂ := Z.aux_sym_9165 (-(j • a))
    rw [hj] at k₁
    rw [hn] at k₂
    obtain ⟨v, aux_sym_6589⟩ := (AuxStruct9.aux_sym_6738.smul (aux_sym_271 c) (ring_hom_lem_17 c ι hy)).1 k₁
    obtain ⟨v', hv'⟩ := (AuxStruct9.aux_sym_6738.smul (aux_sym_271 c) (ring_hom_lem_17 c ι hy')).1 k₂
    have h₁ : ∀ l, Z.form l (j • a) = v * ι (y l) := fun l => by simpa [Units.smul_def] using congrFun aux_sym_6589 l
    have h₂ : ∀ l, Z.form l (-(j • a)) = v' * ι (y' l) := fun l => by simpa [Units.smul_def] using congrFun hv' l
    refine ⟨fun i => y (i 0) * y' (i 1) * (y (i 2) * y' (i 3)),
      ⟨(v : ℂ) ^ 2 * (v' : ℂ) ^ 2, by simp, funext fun i => ?_⟩, ?_⟩
    · simp only [AuxNs6204.aux_decl_263, h₁, h₂, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
      ring
    · have hx : ∀ b : Fin 4, ![y, y', y, y'] b ≠ 0 := fun b => by
        fin_cases b
        exacts [ne_zero_of_scheme_lem_2 c hy, ne_zero_of_scheme_lem_2 c hy',
          ne_zero_of_scheme_lem_2 c hy, ne_zero_of_scheme_lem_2 c hy']
      have key := logHeight_fun_prod_eq (ι := fun _ : Fin 4 => Fin m) hx
      simp only [Fin.prod_univ_four, Fin.sum_univ_four] at key
      have hw : (fun i : Fin 4 → Fin m => y (i 0) * y' (i 1) * (y (i 2) * y' (i 3))) =
          fun I => ![y, y', y, y'] 0 (I 0) * ![y, y', y, y'] 1 (I 1) * ![y, y', y, y'] 2 (I 2) *
            ![y, y', y, y'] 3 (I 3) := funext fun i => by simp only [Matrix.cons_val]; ring
      rw [hw, key]
      simp only [Matrix.cons_val]
      ring

end AuxNs4304.AuxNs98
