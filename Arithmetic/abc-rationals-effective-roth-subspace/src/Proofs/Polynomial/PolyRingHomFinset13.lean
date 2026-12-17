import Mathlib
import Proofs.Polynomial.PolyRingHomFinset12

noncomputable section

namespace aux_sym_4781

open Polynomial

variable {R : Type} [CommRing R]

def AuxNs2401 (A T : ℕ) (u : R[X][X]) : Prop := u.natDegree ≤ A ∧ ∀ i, (u.coeff i).natDegree ≤ T

def auxDef_7119 (A T : ℕ) (k : Fin ((A + 1) * (T + 1))) : ℕ × ℕ :=
  ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)

def aux_decl_703 (e : ℕ × ℕ) : R[X][X] := monomial e.1 (monomial e.2 1)

def auxDef_1910 (P : R[X][X]) (e : ℕ × ℕ) : R := (P.coeff e.1).coeff e.2

theorem eq_of_poly_lem_90 (P Q : R[X][X]) (e : ℕ × ℕ) :
    auxDef_1910 (P + Q) e = auxDef_1910 P e + auxDef_1910 Q e := by
  simp [auxDef_1910]

theorem eq_of_poly_lem_142 (P : R[X][X]) (e : ℕ × ℕ) : auxDef_1910 (-P) e = -auxDef_1910 P e := by
  simp [auxDef_1910]

theorem poly_eq_zero_lem_22 (e : ℕ × ℕ) : auxDef_1910 (0 : R[X][X]) e = 0 := by
  simp [auxDef_1910]

theorem sum_eq_of_poly_finset_lem_7 {ι : Type} (s : Finset ι) (f : ι → R[X][X]) (e : ℕ × ℕ) :
    auxDef_1910 (∑ i ∈ s, f i) e = ∑ i ∈ s, auxDef_1910 (f i) e := by
  simp [auxDef_1910]

theorem eq_of_poly_lem_103 (c : R) (P : R[X][X]) (e : ℕ × ℕ) :
    auxDef_1910 (C (C c) * P) e = c * auxDef_1910 P e := by
  simp [auxDef_1910, coeff_C_mul]

theorem poly_eq_lem_68 (e f : ℕ × ℕ) :
    auxDef_1910 (aux_decl_703 e : R[X][X]) f = if e = f then 1 else 0 := by
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨f₁, f₂⟩ := f
  by_cases h₁ : e₁ = f₁ <;> by_cases h₂ : e₂ = f₂ <;>
    simp [auxDef_1910, aux_decl_703, coeff_monomial, h₁, h₂]

theorem eq_of_poly_ring_hom_lem_39 {K : Type} [CommRing K] (φ : R →+* K) (P : R[X][X]) (e : ℕ × ℕ) :
    auxDef_1910 (P.map (mapRingHom φ)) e = φ (auxDef_1910 P e) := by
  simp [auxDef_1910, coeff_map]

theorem eq_of_ring_hom_lem_179 {K : Type} [CommRing K] (φ : R →+* K) (e : ℕ × ℕ) :
    (aux_decl_703 e : R[X][X]).map (mapRingHom φ) = aux_decl_703 e := by
  simp [aux_decl_703]

theorem aux_injective_lem_184 (A T : ℕ) : Function.Injective (auxDef_7119 A T) := by
  intro k l h
  apply finProdFinEquiv.symm.injective
  simp only [auxDef_7119, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

theorem aux_le_lem_6209 {A T : ℕ} (k : Fin ((A + 1) * (T + 1))) :
    (auxDef_7119 A T k).1 ≤ A ∧ (auxDef_7119 A T k).2 ≤ T :=
  ⟨Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).1.2,
    Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).2.2⟩

theorem aux_eq_lem_1988 {A T : ℕ} {e : ℕ × ℕ} (h1 : e.1 ≤ A) (h2 : e.2 ≤ T) :
    ∃ k, auxDef_7119 A T k = e :=
  ⟨finProdFinEquiv (⟨e.1, Nat.lt_succ_of_le h1⟩, ⟨e.2, Nat.lt_succ_of_le h2⟩),
    by simp [auxDef_7119]⟩

def polySumDef_28 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) : R[X][X] :=
  ∑ k, C (C (v k)) * aux_decl_703 (auxDef_7119 A T k)

theorem sum_eq_lem_293 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) (e : ℕ × ℕ) :
    auxDef_1910 (polySumDef_28 A T v) e = ∑ k, if auxDef_7119 A T k = e then v k else 0 := by
  simp only [polySumDef_28, sum_eq_of_poly_finset_lem_7, eq_of_poly_lem_103, poly_eq_lem_68, mul_ite, mul_one,
    mul_zero]

theorem aux_eq_lem_11164 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R)
    (k : Fin ((A + 1) * (T + 1))) :
    auxDef_1910 (polySumDef_28 A T v) (auxDef_7119 A T k) = v k := by
  rw [sum_eq_lem_293, Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    simp [(aux_injective_lem_184 A T).ne hl]
  · simp

theorem aux_eq_zero_lem_1684 {A T : ℕ} (v : Fin ((A + 1) * (T + 1)) → R) {e : ℕ × ℕ}
    (h : ¬ (e.1 ≤ A ∧ e.2 ≤ T)) : auxDef_1910 (polySumDef_28 A T v) e = 0 := by
  rw [sum_eq_lem_293]
  refine Finset.sum_eq_zero fun k _ => ite_eq_right_iff.mpr fun hk => absurd ?_ h
  exact hk ▸ aux_le_lem_6209 k

theorem iff_of_poly_lem_15 {A T : ℕ} {P : R[X][X]} :
    AuxNs2401 A T P ↔ ∀ e : ℕ × ℕ, auxDef_1910 P e ≠ 0 → e.1 ≤ A ∧ e.2 ≤ T := by
  constructor
  · rintro ⟨h₁, h₂⟩ e he
    refine ⟨not_lt.mp fun h => he ?_, not_lt.mp fun h => he ?_⟩
    · simp [auxDef_1910, coeff_eq_zero_of_natDegree_lt (h₁.trans_lt h)]
    · exact coeff_eq_zero_of_natDegree_lt ((h₂ e.1).trans_lt h)
  · intro h
    refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_,
      fun i => natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_⟩
    · ext j
      by_contra hc
      exact (h (i, j) hc).1.not_gt hi
    · by_contra hc
      exact (h (i, j) hc).2.not_gt hj

theorem aux_lem_30810 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) :
    AuxNs2401 A T (polySumDef_28 A T v) :=
  iff_of_poly_lem_15.mpr fun _ he => by_contra fun h => he (aux_eq_zero_lem_1684 v h)

theorem eq_of_poly_lem_18 {A T : ℕ} {P : R[X][X]} (hP : AuxNs2401 A T P) :
    polySumDef_28 A T (fun k => auxDef_1910 P (auxDef_7119 A T k)) = P := by
  ext i j
  change auxDef_1910 _ (i, j) = auxDef_1910 P (i, j)
  by_cases h : i ≤ A ∧ j ≤ T
  · obtain ⟨k, hk⟩ := aux_eq_lem_1988 (e := (i, j)) h.1 h.2
    rw [← hk, aux_eq_lem_11164]
  · rw [aux_eq_zero_lem_1684 _ h]
    by_contra hc
    exact h (iff_of_poly_lem_15.mp hP (i, j) (Ne.symm hc))

theorem eq_zero_of_poly_lem_25 {A T : ℕ} {P : R[X][X]} (hP : AuxNs2401 A T P)
    (h : ∀ k, auxDef_1910 P (auxDef_7119 A T k) = 0) : P = 0 := by
  rw [← eq_of_poly_lem_18 hP]
  simp [h, polySumDef_28]

theorem poly_lem_80 {A T : ℕ} : AuxNs2401 A T (0 : R[X][X]) :=
  ⟨by simp, fun _ => by simp⟩

theorem poly_lem_171 (e : ℕ × ℕ) : AuxNs2401 e.1 e.2 (aux_decl_703 e : R[X][X]) := by
  refine iff_of_poly_lem_15.mpr fun f hf => ?_
  rw [poly_eq_lem_68] at hf
  split_ifs at hf with h
  · exact h ▸ ⟨le_rfl, le_rfl⟩
  · exact absurd rfl hf

theorem AuxNs2401.mono {A T A' T' : ℕ} {u : R[X][X]} (h : AuxNs2401 A T u) (hA : A ≤ A')
    (hT : T ≤ T') : AuxNs2401 A' T' u :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

theorem AuxNs2401.aux_lem_207 {A T : ℕ} {P : R[X][X]} (c : R) (hP : AuxNs2401 A T P) :
    AuxNs2401 A T (C (C c) * P) :=
  iff_of_poly_lem_15.mpr fun e he =>
    iff_of_poly_lem_15.mp hP e (right_ne_zero_of_mul (by rwa [eq_of_poly_lem_103] at he))

theorem AuxNs2401.aux_lem_224 {A T : ℕ} {u : R[X][X]} (h : AuxNs2401 A T u) :
    AuxNs2401 A T (Polynomial.derivative u) := by
  refine ⟨(natDegree_derivative_le u).trans ((Nat.sub_le _ _).trans h.1), fun i => ?_⟩
  rw [coeff_derivative, ← C_eq_natCast, ← C_1, ← C_add]
  exact (natDegree_mul_C_le _ _).trans (h.2 _)

theorem AuxNs2401.aux_decl_487 {A T : ℕ} {u : R[X][X]} (h : AuxNs2401 A T u) :
    AuxNs2401 A T (aux_decl_487 u) := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_, fun i => ?_⟩
  · rw [aux_sym_3529, coeff_eq_zero_of_natDegree_lt (h.1.trans_lt hj), derivative_zero]
  · rw [aux_sym_3529]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h.2 i))

theorem AuxNs2401.add {A T : ℕ} {u v : R[X][X]} (hu : AuxNs2401 A T u) (aux_sym_6589 : AuxNs2401 A T v) :
    AuxNs2401 A T (u + v) := by
  refine ⟨natDegree_add_le_of_degree_le hu.1 aux_sym_6589.1, fun i => ?_⟩
  rw [coeff_add]
  exact natDegree_add_le_of_degree_le (hu.2 i) (aux_sym_6589.2 i)

theorem AuxNs2401.aux_sym_191 {A T : ℕ} {u : R[X][X]} (hu : AuxNs2401 A T u) : AuxNs2401 A T (-u) :=
  ⟨(natDegree_neg u).trans_le hu.1, fun i => by rw [coeff_neg, natDegree_neg]; exact hu.2 i⟩

theorem AuxNs2401.aux_sym_60 {A T : ℕ} {u v : R[X][X]} (hu : AuxNs2401 A T u) (aux_sym_6589 : AuxNs2401 A T v) :
    AuxNs2401 A T (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add aux_sym_6589.aux_sym_191

theorem AuxNs2401.mul {A T A₂ T₂ : ℕ} {u v : R[X][X]} (hu : AuxNs2401 A T u)
    (aux_sym_6589 : AuxNs2401 A₂ T₂ v) : AuxNs2401 (A + A₂) (T + T₂) (u * v) := by
  refine ⟨natDegree_mul_le.trans (add_le_add hu.1 aux_sym_6589.1), fun i => ?_⟩
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    natDegree_mul_le.trans (add_le_add (hu.2 _) (aux_sym_6589.2 _))

def aux_sym_8723 (A T A' T' : ℕ) (u w : R[X][X]) :
    Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R :=
  Fin.addCases (motive := fun _ => R) (fun k => auxDef_1910 u (auxDef_7119 A T k))
    (fun k => auxDef_1910 w (auxDef_7119 A' T' k))

def polyDef_64 (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    R[X][X] :=
  polySumDef_28 A T fun k => v (Fin.castAdd _ k)

def polyDef_108 (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    R[X][X] :=
  polySumDef_28 A' T' fun k => v (Fin.natAdd _ k)

section
variable {A T A' T' : ℕ}

theorem eq_of_poly_lem_218 {u : R[X][X]} (w : R[X][X]) (hu : AuxNs2401 A T u) :
    polyDef_64 A T A' T' (aux_sym_8723 A T A' T' u w) = u := by
  simpa only [polyDef_64, aux_sym_8723, Fin.addCases_left] using eq_of_poly_lem_18 hu

theorem eq_of_poly_lem_27 (u : R[X][X]) {w : R[X][X]} (hw : AuxNs2401 A' T' w) :
    polyDef_108 A T A' T' (aux_sym_8723 A T A' T' u w) = w := by
  simpa only [polyDef_108, aux_sym_8723, Fin.addCases_right] using eq_of_poly_lem_18 hw

theorem aux_eq_lem_6966 (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    aux_sym_8723 A T A' T' (polyDef_64 A T A' T' v) (polyDef_108 A T A' T' v) = v := by
  funext c
  refine Fin.addCases (fun k => ?_) (fun k => ?_) c <;>
    simp [aux_sym_8723, polyDef_64, polyDef_108, aux_eq_lem_11164]

theorem eq_of_poly_lem_75 (c : R) (u w : R[X][X]) :
    c • aux_sym_8723 A T A' T' u w = aux_sym_8723 A T A' T' (C (C c) * u) (C (C c) * w) := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [aux_sym_8723, eq_of_poly_lem_103]

theorem poly_eq_zero_lem_5 : aux_sym_8723 A T A' T' (0 : R[X][X]) 0 = 0 := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [aux_sym_8723, poly_eq_zero_lem_22]

theorem eq_of_poly_lem_101 {u w u' w' : R[X][X]} (hu : AuxNs2401 A T u) (hw : AuxNs2401 A' T' w)
    (hu' : AuxNs2401 A T u') (hw' : AuxNs2401 A' T' w')
    (h : aux_sym_8723 A T A' T' u w = aux_sym_8723 A T A' T' u' w') : u = u' ∧ w = w' :=
  ⟨by rw [← eq_of_poly_lem_218 w hu, h, eq_of_poly_lem_218 w' hu'],
    by rw [← eq_of_poly_lem_27 u hw, h, eq_of_poly_lem_27 u' hw']⟩

theorem aux_lem_11514 (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    AuxNs2401 A T (polyDef_64 A T A' T' v) :=
  aux_lem_30810 _ _ _

theorem aux_lem_30821 (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    AuxNs2401 A' T' (polyDef_108 A T A' T' v) :=
  aux_lem_30810 _ _ _

end

end aux_sym_4781
