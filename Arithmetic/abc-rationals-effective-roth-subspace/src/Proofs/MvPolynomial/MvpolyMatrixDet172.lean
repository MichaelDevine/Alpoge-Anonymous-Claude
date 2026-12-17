import Proofs.NumberField.NumberFieldMvpolyPoly114

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.aux_sym_2892
open aux_sym_5167 MvPolynomial Matrix aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

namespace AuxNs6245

def aux_sym_343 {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Algebra R F]
    (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) (x : ι → F) : Matrix {l // l ∉ T} {l // l ∉ T} F :=
  Matrix.of fun i j => aeval x (pderiv (j : ι) (ρ i))

theorem sum_eq_of_finset_lem_127 {ι K : Type} [Fintype ι] [DecidableEq ι] [CommRing K] (T : Finset ι)
    (v a : ι → K)
    (aux_sym_6589 : ∀ l ∈ T, v l = 0) : ∑ l, v l * a l = ∑ l : {l // l ∉ T}, v l * a l := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T),
      Finset.sum_eq_zero (fun l _ => by rw [aux_sym_6589 l l.2, zero_mul]),
    zero_add]

theorem det_aeval_iff_of_mvpoly_lem {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Algebra R F]
    (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) (x : ι → F) :
    mvpolyFinsetAevalDef_14 T ρ x ↔ (∀ i ∉ T, aeval x (ρ i) = 0) ∧ (aux_sym_343 T ρ x).det ≠ 0 := by
  have key : ∀ v : ι → F, (∀ l ∈ T, v l = 0) → ∀ i : {l // l ∉ T},
      ∑ l, v l * aeval x (pderiv l (ρ i)) = (aux_sym_343 T ρ x *ᵥ fun l => v l) i := by
    intro v aux_sym_6589 i
    rw [sum_eq_of_finset_lem_127 T v _ aux_sym_6589]
    simp only [aux_sym_343, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine and_congr_right fun _ => ⟨fun h aux_sym_6395 => ?_, fun aux_sym_6395 v aux_sym_6589 hrows => ?_⟩
  · obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr aux_sym_6395
    set v : ι → F := fun l => if hl : l ∈ T then 0 else w ⟨l, hl⟩
    have h_step_37996 : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have hvw : (fun l : {l // l ∉ T} => v l) = w := funext fun l => by simp [v, l.2]
    have aux_sym_6589 : v = 0 := h v h_step_37996 fun i hi => by rw [key v h_step_37996 ⟨i, hi⟩, hvw, hw]; rfl
    exact hw0 (funext fun j => by simpa [v, j.2] using congrFun aux_sym_6589 j)
  · have hw : (aux_sym_343 T ρ x *ᵥ fun l => v l) = 0 := funext fun i => by
      rw [← key v aux_sym_6589 i]; exact hrows i i.2
    have hw0 : (fun l : {l // l ∉ T} => v l) = 0 := by
      by_contra aux_sym_8036
      exact aux_sym_6395 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, aux_sym_8036, hw⟩)
    funext l
    by_cases hl : l ∈ T
    · exact aux_sym_6589 l hl
    · exact congrFun hw0 ⟨l, hl⟩

theorem aux_sym_2151 {π ι K : Type} [CommRing K] (p : π → K) (x : ι → K)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    aeval x (AuxNs3157.AuxNs47.subst p f) = aeval (Sum.elim p x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [AuxNs3157.AuxNs47.subst]
  | add f g hf hg => simp only [AuxNs3157.AuxNs47.subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf
      => simp only [AuxNs3157.AuxNs47.subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem alg_hom_lem_166 {π ι F K : Type} [CommRing F] [CommRing K] [Algebra F K] (c : π → F)
    (f : MvPolynomial (π ⊕ ι) ℤ) : AuxNs3157.AuxNs47.subst (algebraMap F K ∘ c) f =
        map (algebraMap F K) (AuxNs3157.AuxNs47.subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [AuxNs3157.AuxNs47.subst]
  | add f g hf hg => simp only [AuxNs3157.AuxNs47.subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf
      => simp only [AuxNs3157.AuxNs47.subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem aeval_eq_lem_158 {F K ι : Type} [Field F] [Field K] [Algebra F K] (z : aux_sym_5167.V.AuxStruct13 K F)
    (x : ι → F) (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (P : MvPolynomial ι F) :
    aeval x' P ∈ z.A ∧ z.val (aeval x' P) = aeval x P := by
  have aux_sym_1515 : ∀ a : z.A, z.val a = z.φ a := fun a => by simp [aux_sym_5167.V.AuxStruct13.val]
  let ev : MvPolynomial ι F →+* z.A :=
    eval₂Hom ((algebraMap F K).codRestrict z.A fun f => (hc f).1) fun l => ⟨x' l, (hx' l).1⟩
  have h1 : z.A.subtype.comp ev = (aeval x').toRingHom := by
    apply MvPolynomial.ringHom_ext <;> intro <;> simp [ev]
  have h2 : z.φ.comp ev = (aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro f
      rw [RingHom.comp_apply, ← aux_sym_1515]
      simpa [ev] using (hc f).2
    · intro l
      rw [RingHom.comp_apply, ← aux_sym_1515]
      simpa [ev] using (hx' l).2
  have e1 : (ev P : K) = aeval x' P := DFunLike.congr_fun h1 P
  have e2 : z.φ (ev P) = aeval x P := DFunLike.congr_fun h2 P
  rw [← e1, aux_sym_1515, e2]
  exact ⟨(ev P).2, rfl⟩

def subringDef (F : Type) [Field F] : aux_sym_5167.V.AuxStruct13 F F := ⟨⊤, (⊤ : Subring F).subtype⟩

theorem aux_eq_lem_2465 {F : Type} [Field F] (f : F) : (subringDef F).val f = f := by
  unfold aux_sym_5167.V.AuxStruct13.val
  split_ifs with h
  · rfl
  · exact (h (Subring.mem_top f)).elim

theorem subfield_eq_lem_7 (F : Type) [Field F] : Subfield.closure ((subringDef F).A : Set F) = ⊤ := by
  simp [subringDef]

theorem alg_hom_of_mvpoly_finset_lem {F K γ ι : Type} [Fintype ι] [DecidableEq ι] [Field F] [Field K] [Algebra F K]
    (z : aux_sym_5167.V.AuxStruct13 K F)
    {T : Finset ι} (c : γ → F) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F) (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l)
    (aux_sym_6647 : ∀ i ∉ T, aeval (Sum.elim (algebraMap F K ∘ c) x') (ρ i) = 0)
    (hx : mvpolyFinsetAevalDef_14 T (fun i => AuxNs3157.AuxNs47.subst c (ρ i)) x) :
    mvpolyFinsetAevalDef_14 T (fun i => AuxNs3157.AuxNs47.subst (algebraMap F K ∘ c) (ρ i)) x' := by
  rw [det_aeval_iff_of_mvpoly_lem] at hx ⊢
  refine ⟨fun i hi => by rw [aux_sym_2151]; exact aux_sym_6647 i hi, fun h => hx.2 ?_⟩
  let Q : Matrix {l // l ∉ T} {l // l ∉ T} (MvPolynomial ι F) :=
    Matrix.of fun i j => pderiv (j : ι) (AuxNs3157.AuxNs47.subst c (ρ i))
  have hJ' : aux_sym_343 T (fun i => AuxNs3157.AuxNs47.subst (algebraMap F K ∘ c) (ρ i)) x' =
      (aeval x').mapMatrix Q := by
    ext i j
    simp [aux_sym_343, Q, alg_hom_lem_166, pderiv_map, aeval_map_algebraMap]
  have aux_sym_5952 : aux_sym_343 T
      (fun i => AuxNs3157.AuxNs47.subst c (ρ i)) x = (aeval x).mapMatrix Q := by
    ext i j
    simp [aux_sym_343, Q]
  rw [hJ', ← AlgHom.map_det] at h
  rw [aux_sym_5952, ← AlgHom.map_det, ← (aeval_eq_lem_158 z x x' hc hx' Q.det).2, h]
  simp only [aux_sym_5167.V.AuxStruct13.val, zero_mem, dite_true]
  exact z.φ.map_zero

end AuxNs6245

theorem aux_lem_16130 : numberFieldMvpolyAlgHomDef_13 := by
  intro hlift F γ ι s _ _ _ c e ρ x hx
  classical
  have hcomp : (AuxNs6245.subringDef F).val ∘ c = c :=
      funext fun k => AuxNs6245.aux_eq_lem_2465 (c k)
  obtain ⟨K, aux_sym_1329, h_step_1582, x', z, hloc, hconst, h_step_40667, aux_sym_6647, hind, -⟩ :=
    hlift F F γ ι (AuxNs6245.subringDef F) c (Finset.univ.map e) ρ x (fun _ => Subring.mem_top _)
      (AuxNs6245.subfield_eq_lem_7 F) (by rwa [hcomp])
  have hconst' : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f := fun f => by
    simpa [AuxNs6245.aux_eq_lem_2465] using hconst f (Subring.mem_top _)
  have h_step_26414 := AuxNs6245.alg_hom_of_mvpoly_finset_lem z c ρ x x' hconst' h_step_40667 aux_sym_6647 hx
  let g : Fin s → Finset.univ.map e := fun k =>
      ⟨e k, Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
  have h_step_5858 := hind.comp g fun a b hab => e.injective (congrArg Subtype.val hab)
  have h_step_55675 : (fun t : Finset.univ.map e => x' t) ∘ g = x' ∘ e := rfl
  rw [h_step_55675] at h_step_5858
  exact ⟨K, aux_sym_1329, h_step_1582, x', z, hloc, hconst', h_step_40667, h_step_26414, h_step_5858⟩

end aux_sym_4781.aux_sym_9190.aux_sym_2892
