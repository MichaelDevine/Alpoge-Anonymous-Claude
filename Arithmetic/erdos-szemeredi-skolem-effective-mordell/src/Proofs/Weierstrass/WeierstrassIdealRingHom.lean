import Mathlib

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs289
open WeierstrassCurve WeierstrassCurve.Projective

variable {R F k : Type} [CommRing R] [Field F] [Field k] {a : R} {φ : R →+* F} {ρ : R →+* k}
def aux_sym_3836 (a : R) : Projective R := ⟨a, 0, 1, 0, 0⟩
abbrev aux_sym_3628 (a : R) (φ : R →+* F) : Type := ((aux_sym_3836 a).map φ).Point
def aux_sym_5591 (y z : Fin 3 → R) : Prop := ∀ i j, y i * z j = y j * z i
variable {P Q : aux_sym_3628 a φ} {P' Q' : aux_sym_3628 a ρ} {r : Ideal R} {y z : Fin 3 → R}

theorem aux_iff_lem_698 {u v : Fin 3 → F} (hu : u ≠ 0) (aux_sym_6589 : v ≠ 0) : (⟦u⟧ : PointClass F) = ⟦v⟧ ↔ aux_sym_5591 u v := by
  refine ⟨fun h i j => ?_, fun h => ?_⟩
  · obtain ⟨c, rfl⟩ := Quotient.exact h
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul]
    ring
  obtain ⟨j, e⟩ := Function.ne_iff.1 aux_sym_6589
  have : u = (u j / v j) • v := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← h, mul_div_cancel_right₀ _ e]
  rw [this]
  exact smul_eq v (Ne.isUnit (left_ne_zero_of_smul (this ▸ hu)))
theorem aux_ne_zero_lem_830 {u : Fin 3 → F} (h : P.point = ⟦u⟧) : u ≠ 0 ∧ ((aux_sym_3836 a).map φ).Equation u := by
  have := (nonsingularLift_iff u).1 (h ▸ P.nonsingular)
  exact ⟨by rintro rfl; simp [nonsingular_iff] at this, this.1⟩
theorem aux_lem_27891 (hΔ : IsUnit (aux_sym_3836 a).Δ) (e : (aux_sym_3836 a).Equation z) (ne : ρ ∘ z ≠ 0) : ∃ P : aux_sym_3628 a ρ, P.point
    = ⟦ρ ∘ z⟧ := by
  refine ⟨⟨(nonsingularLift_iff _).2 ?_⟩, rfl⟩
  have e := e.map ρ
  generalize ρ ∘ z = u at e ne
  by_cases h : u 2 = 0
  · have x := X_eq_zero_of_Z_eq_zero e h
    refine (nonsingular_of_Z_eq_zero h).2 ⟨e, .inr fun q => ne (funext fun i => ?_)⟩
    fin_cases i
    exacts [x, by simpa [x] using q, h]
  · exact (nonsingular_of_Z_ne_zero h).2 ((Affine.equation_iff_nonsingular_of_Δ_ne_zero
      (((aux_sym_3836 a).map_Δ ρ).trans_ne (hΔ.map ρ).ne_zero)).1 ((equation_of_Z_ne_zero h).1 e))

def aux_sym_3947 (a : R) (φ : R →+* F) : aux_sym_3628 a φ :=
  ⟨(nonsingularLift_iff (φ ∘ ![0, 0, 1])).2 (by simp [nonsingular_iff, equation_iff, aux_sym_3836])⟩
theorem aux_ne_zero_lem_758 : aux_sym_3947 a φ ≠ 0 := fun h => by
  obtain ⟨u, hu⟩ := Quotient.exact (congrArg Point.point h)
  simpa using congrFun hu 2
theorem aux_eq_lem_12120 : aux_sym_3947 a φ + aux_sym_3947 a φ = -aux_sym_3947 a φ := Point.ext (by
  change (⟦((aux_sym_3836 a).map φ).add _ _⟧ : PointClass F) = ⟦((aux_sym_3836 a).map φ).neg _⟧
  rw [add_self]
  congr 1
  simp [dblXYZ, dblX, dblY, dblZ, negDblY, negY, Projective.neg, aux_sym_3836])

def aux_sym_22 (P : aux_sym_3628 a φ) (P' : aux_sym_3628 a ρ) : Prop := ∃ z : Fin 3 → R, P.point = ⟦φ ∘ z⟧ ∧ P'.point = ⟦ρ ∘ z⟧
theorem aux_sym_22.aux_sym_191 : aux_sym_22 P P' → aux_sym_22 (-P) (-P') := fun ⟨z, h, h'⟩ => ⟨(aux_sym_3836 a).neg z, by
  rw [Point.neg_point, Point.neg_point, h, h', negMap_eq, negMap_eq, Projective.map_neg, Projective.map_neg]
  exact ⟨rfl, rfl⟩⟩
variable (hφ : Function.Injective φ)
include hφ
theorem aux_sym_4935 (h : P.point = ⟦φ ∘ y⟧) (h' : P.point = ⟦φ ∘ z⟧) : aux_sym_5591 y z := fun i j => hφ (by
  simpa only [map_mul, Function.comp] using (aux_iff_lem_698 (aux_ne_zero_lem_830 h).1 (aux_ne_zero_lem_830 h').1).1 (h.symm.trans h') i j)
theorem aux_sym_22.aux_lem_29112 : aux_sym_22 P P' → aux_sym_22 Q Q' → P' ≠ Q' → aux_sym_22 (P + Q) (P' + Q') := by
  rintro ⟨y, h, h'⟩ ⟨z, e, e'⟩ ne
  refine ⟨(aux_sym_3836 a).addXYZ y z, ?_⟩
  rw [Point.add_point, Point.add_point, h, h', e, e', addMap_eq, addMap_eq, add_of_not_equiv,
      add_of_not_equiv, map_addXYZ,
    map_addXYZ]
  · exact ⟨rfl, rfl⟩
  · exact fun q => ne (Point.ext (h'.trans ((Quotient.sound q).trans e'.symm)))
  · exact fun q => ne (Point.ext (h'.trans (((aux_iff_lem_698 (aux_ne_zero_lem_830 h').1 (aux_ne_zero_lem_830 e').1).2 fun i j => by
      simpa only [map_mul, Function.comp] using congrArg ρ (aux_sym_4935 hφ h (h.trans (Quotient.sound q)) i
          j)).trans e'.symm)))
theorem aux_sym_22.shift (h : aux_sym_22 P P') : aux_sym_22 (P + aux_sym_3947 a φ) (P' + aux_sym_3947 a ρ) := by
  have o : aux_sym_22 (aux_sym_3947 a φ) (aux_sym_3947 a ρ) := ⟨_, rfl, rfl⟩
  rcases ne_or_eq P' (aux_sym_3947 a ρ) with e | rfl
  · exact h.aux_lem_29112 hφ o e
  have := (h.aux_lem_29112 hφ o.aux_sym_191 fun q => aux_ne_zero_lem_758 (add_eq_left.1 (aux_eq_lem_12120.trans q.symm))).aux_lem_29112 hφ o.aux_sym_191 (by
      simpa using aux_ne_zero_lem_758)
  rwa [add_assoc, add_assoc, ← neg_add, ← neg_add, aux_eq_lem_12120, aux_eq_lem_12120, neg_neg, neg_neg] at this
theorem aux_sym_22.add (h : aux_sym_22 P P') (h' : aux_sym_22 Q Q') : aux_sym_22 (P + Q) (P' + Q') := by
  rcases ne_or_eq P' Q' with e | rfl
  · exact h.aux_lem_29112 hφ h' e
  have := ((h.aux_lem_29112 hφ (h'.shift hφ) (by simpa using aux_ne_zero_lem_758)).shift hφ).shift hφ
  simpa only [add_assoc, aux_eq_lem_12120, neg_add_cancel, add_zero] using this

def aux_sym_6738 (r : Ideal R) (P : aux_sym_3628 a φ) : Prop := ∃ z : Fin 3 → R, P.point = ⟦φ ∘ z⟧ ∧ ∃ i, z i ∉ r
variable (hΔ : IsUnit (aux_sym_3836 a).Δ) [r.IsPrime]
include hΔ
theorem aux_sym_27 (h : P.point = ⟦φ ∘ z⟧) {i} (m : z i ∉ r) :
    ∃ P' : aux_sym_3628 a (algebraMap R r.ResidueField), P'.point = ⟦algebraMap R _ ∘ z⟧ :=
  aux_lem_27891 hΔ ((map_equation _ hφ z).1 (aux_ne_zero_lem_830 h).2) fun q => m (Ideal.algebraMap_residueField_eq_zero.1 (congrFun q i))
theorem aux_sym_6738.aux_sym_60 : aux_sym_6738 r P → aux_sym_6738 r Q → aux_sym_6738 r (P - Q) := by
  rintro ⟨y, h, _, m⟩ ⟨z, e, _, n⟩
  obtain ⟨_, h'⟩ := aux_sym_27 hφ hΔ h m
  obtain ⟨_, e'⟩ := aux_sym_27 hφ hΔ e n
  obtain ⟨v, p, q⟩ := aux_sym_22.add hφ ⟨y, h, h'⟩ (aux_sym_22.aux_sym_191 ⟨z, e, e'⟩)
  exact ⟨v, (sub_eq_add_neg P Q).symm ▸ p, (Function.ne_iff.1 (aux_ne_zero_lem_830 q).1).imp fun i =>
    mt Ideal.algebraMap_residueField_eq_zero.2⟩
theorem aux_sym_3679 (h : P.point = ⟦φ ∘ y⟧) (e : Q.point = ⟦φ ∘ z⟧) (c : ∀ i, y i - z i ∈ r) {i} (m : y i ∉ r) :
    ∃ v : Fin 3 → R, (P - Q).point = ⟦φ ∘ v⟧ ∧ v 1 ∉ r := by
  obtain ⟨P', h'⟩ := aux_sym_27 hφ hΔ h m
  obtain ⟨v, p, q⟩ := aux_sym_22.add hφ ⟨y, h, h'⟩ (aux_sym_22.aux_sym_191 ⟨z, e, h'.trans (congrArg _ (funext fun i => sub_eq_zero.1
    ((map_sub _ _ _).symm.trans (Ideal.algebraMap_residueField_eq_zero.2 (c i)))))⟩)
  rw [add_neg_cancel] at q
  obtain ⟨u, hu⟩ := Quotient.exact q
  exact ⟨v, (sub_eq_add_neg P Q).symm ▸ p, fun s => by
    simpa [Ideal.algebraMap_residueField_eq_zero.2 s] using congrFun hu 1⟩

end aux_sym_5167.aux_sym_6953.AuxNs289
