import Proofs.MvPolynomial.MvpolyPolyMatrix153
import Proofs.NumberField.NumberFieldMvpolyPoly123

section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.aux_sym_2892
open MvPolynomial

namespace AuxNs4881

theorem poly_le_of_ring_hom_eval_lem {R K : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [Field K]
    (f : R →+* K) (hf : Function.Injective f) {ϑ : K} {p b : Polynomial R} (hp : Irreducible p)
    (hp0 : 0 < p.natDegree) (h_step_50654 : p.eval₂ f ϑ = 0) (hb : b ≠ 0) (h_step_36094 : b.eval₂ f ϑ = 0) :
    p.natDegree ≤ b.natDegree := by
  let : Algebra (FractionRing R) K := (IsFractionRing.lift hf).toAlgebra
  have hcomp : ∀ q : Polynomial R,
      Polynomial.aeval ϑ (q.map (algebraMap R (FractionRing R))) = q.eval₂ f ϑ := by
    intro q
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    congr 1
    ext r
    exact IsFractionRing.lift_algebraMap hf r
  have hinj : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective _ _
  have hirr : Irreducible (p.map (algebraMap R (FractionRing R))) :=
    ((hp.isPrimitive hp0.ne').irreducible_iff_irreducible_map_fraction_map).1 hp
  have aux_sym_2099 := minpoly.eq_of_irreducible hirr (by rw [hcomp]; exact h_step_50654)
  have hb' : b.map (algebraMap R (FractionRing R)) ≠ 0 := by
    rwa [Ne, Polynomial.map_eq_zero_iff hinj]
  have hle := minpoly.degree_le_of_ne_zero (FractionRing R) ϑ hb' (by rw [hcomp]; exact h_step_36094)
  have hlc : (p.map (algebraMap R (FractionRing R))).leadingCoeff⁻¹ ≠ 0 :=
    inv_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hirr.ne_zero)
  rw [← aux_sym_2099, Polynomial.degree_mul_C hlc] at hle
  have := Polynomial.natDegree_le_natDegree hle
  rwa [Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.natDegree_map_eq_of_injective hinj] at this

theorem eq_zero_of_ring_hom_lem_12 {A K : Type} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A]
    [Field K] (φ : A →+* K) {W : A} (hW : W ≠ 0) (hφ : φ W = 0) :
    ∃ V, Irreducible V ∧ V ∣ W ∧ φ V = 0 := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hW
  have hu' : φ (UniqueFactorizationMonoid.factors W).prod = 0 := by
    rw [← hu, map_mul] at hφ
    exact (mul_eq_zero.1 hφ).resolve_right (u.isUnit.map φ).ne_zero
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hu'
  obtain ⟨V, hV, hV0⟩ := hu'
  exact ⟨V, UniqueFactorizationMonoid.irreducible_of_factor V hV,
    UniqueFactorizationMonoid.dvd_of_mem_factors hV, hV0⟩

theorem aeval_eval_of_mvpoly_lem_8 {s : ℕ} {F K : Type} [Field F] [Field K] [Algebra F K] (ϑ : K)
    (t : Fin s → K)
    (V : MvPolynomial (Option (Fin s)) F) :
    (optionEquivLeft F (Fin s) V).eval₂ (aeval t).toRingHom ϑ =
        aeval (fun o : Option (Fin s) => o.elim ϑ t) V := by
  have key : (Polynomial.eval₂RingHom (aeval t).toRingHom ϑ).comp
      (optionEquivLeft F (Fin s)).toRingEquiv.toRingHom =
          (aeval (fun o : Option (Fin s) => o.elim ϑ t)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun g : MvPolynomial (Option (Fin s)) F →+* K => g V) key

end AuxNs4881

open AuxNs4881 in
theorem aux_lem_24124 : AuxNs4881 := by
  intro s F K _ _ _ W ϑ t hW ht h_step_4185
  set φ := aeval (R := F) (fun o : Option (Fin s) => o.elim ϑ t) with hφ
  obtain ⟨V₀, h_step_38054, h_step_14117, h_step_47763⟩ := eq_zero_of_ring_hom_lem_12 φ.toRingHom hW h_step_4185
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 h_step_38054.ne_zero
  set V := C (V₀.coeff α)⁻¹ * V₀ with h_step_49860
  have hunit : IsUnit (C (V₀.coeff α)⁻¹ : MvPolynomial (Option (Fin s)) F) :=
    (isUnit_iff_ne_zero.2 (inv_ne_zero hα)).map C
  have hirr : Irreducible V := (irreducible_isUnit_mul hunit).2 h_step_38054
  have h_step_55841 : φ V = 0 := by
    rw [h_step_49860, map_mul]
    exact mul_eq_zero_of_right _ h_step_47763
  have hinj : Function.Injective (aeval (R := F) t) := ht
  set p := optionEquivLeft F (Fin s) V with hp
  have hpdeg : p.natDegree = V.degreeOf none := natDegree_optionEquivLeft F V
  have h_step_50654 : p.eval₂ (aeval t).toRingHom ϑ = 0 := by rw [hp, aeval_eval_of_mvpoly_lem_8]; exact h_step_55841
  have h_step_10367 : Irreducible p := (MulEquiv.irreducible_iff
      (optionEquivLeft F (Fin s)).toMulEquiv).2 hirr
  have hpos : 0 < V.degreeOf none := by
    rw [← hpdeg, Nat.pos_iff_ne_zero]
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C] at h_step_50654
    have hc : p.coeff 0 = 0 := hinj (by simpa using h_step_50654)
    have : p = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
    exact h_step_10367.ne_zero this
  refine ⟨V, ?_, ⟨α, ?_⟩, h_step_55841, hpos, fun b h_step_16948 h_step_36094 => ?_⟩
  · refine dvd_trans ⟨C (V₀.coeff α), ?_⟩ h_step_14117
    rw [h_step_49860, mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hα, map_one, one_mul]
  · rw [h_step_49860, coeff_C_mul, inv_mul_cancel₀ hα]
  · by_contra hb
    have := poly_le_of_ring_hom_eval_lem (aeval t).toRingHom hinj h_step_10367 (hpdeg ▸ hpos) h_step_50654 hb h_step_36094
    omega

end aux_sym_5167.AuxNs105.AuxNs6835.aux_sym_2892

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.aux_sym_2892
open MvPolynomial NumberField aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.V.AuxNs272 aux_sym_5167.V.AuxNs6735
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst intermediateFieldMvpolyAlgHomDef)
open aux_sym_5167.V.AuxNs1934 (AuxNs245)
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)
open Fintype (card)

def numberFieldMvpolyAlgHomDef_13 : Prop := intermediateFieldMvpolyAlgHomDef →
    ∀ (F γ ι : Type) (s : ℕ) [Field F] [NumberField F] [Fintype ι]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  mvpolyFinsetAevalDef_14 (Finset.univ.map e) (fun i => subst c (ρ i)) x →
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x' : ι → K) (z : AuxStruct13 K F), AuxNs245 z ∧
      (∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) ∧
          (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) ∧
      mvpolyFinsetAevalDef_14 (Finset.univ.map e) (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' ∧
          AlgebraicIndependent F (x' ∘ e)

def numberFieldMvpolyAevalDef_5 : Prop := ∀ (g s : ℕ) (F γ : Type) [Field F] [NumberField F] [Fintype γ]
    (c : γ → F)
  (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F), aux_sym_388 g q → subst c q ≠ 0 →
      aeval t (subst c q) = 0 →
    mvpolyDef_257 g ((g + 1) * (1 + ∑ k, ht (c k))) t

def AuxNs4621 (G : ℕ → ℕ) : Prop := ∀ (g s : ℕ) (F K γ ι Ψ : Type) [Field F] [CharZero F]
    [Field K] [Algebra F K]
  [Fintype γ] [Fintype ι] [Fintype Ψ] (c : γ → F) (e : Fin s ↪ ι) (x : ι → K)
      (θ : MvPolynomial (γ ⊕ ι) ℤ)
  (W B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ), 0 < s → card γ + card ι + card Ψ ≤ g → aux_sym_388 g θ →
      AuxNs4315 g W →
  AuxNs4315 g B → (∀ l, AuxNs4315 g (A l)) → W.Monic → AlgebraicIndependent F (x ∘ e) →
      (∀ l, x l ≠ 0) →
  (∀ f, aux_sym_388 g (num f) ∧ aux_sym_388 g (den f) ∧ aux_sym_636 (algebraMap F K ∘ c) x (num f) ≠ 0 ∧
    aux_sym_636 (algebraMap F K ∘ c) x (den f) ≠ 0) →
  mvpolyPolyEvalDef_14 (algebraMap F K ∘ c) (x ∘ e) (aux_sym_636 (algebraMap F K ∘ c) x θ) W = 0 →
  mvpolyPolyCoeffDef (algebraMap F K ∘ c) (x ∘ e) (aux_sym_636 (algebraMap F K ∘ c) x θ) W →
  mvpolyPolyEvalDef_14 (algebraMap F K ∘ c) (x ∘ e) (aux_sym_636 (algebraMap F K ∘ c) x θ) B ≠ 0 →
  (∀ l, mvpolyPolyEvalDef_14 (algebraMap F K ∘ c) (x ∘ e) (aux_sym_636 (algebraMap F K ∘ c) x θ) B * x l =
    mvpolyPolyEvalDef_14 (algebraMap F K ∘ c) (x ∘ e) (aux_sym_636 (algebraMap F K ∘ c) x θ) (A l)) →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : AuxNs400 γ s Φ Unit) (v : Φ → K) (co : ι → Φ) (sym : Ψ → Φ),
      AuxNs91 (G^[4] g) 𝓜 (aux_decl_31 c) ∧ 𝓜.W = W ∧
      aux_decl_954 𝓜 (algebraMap F K ∘ c) (x ∘ e) (aux_sym_636 (algebraMap F K ∘ c) x θ) v ∧ v ∘ co = x ∧
      ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
          AuxNs1139 (aux_decl_31 c) c'' →
        aux_decl_954 𝓜 c'' T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (aux_sym_636 c'' (v' ∘ co) (den f)) ∧
            v' (sym f) * aux_sym_636 c'' (v' ∘ co) (den f) = aux_sym_636 c'' (v' ∘ co) (num f)) ∧
          ∀ h, aux_sym_636 (algebraMap F K ∘ c) x h = 0 → aux_sym_636 c'' (v' ∘ co) h = 0

def auxDef_3703 : Prop := auxDef_8132 → mvpolyPolyDef_6 → ∀ a G, AuxNs6762 a G →
    AuxNs3634 G → AuxNs4621 G

end aux_sym_5167.AuxNs105.AuxNs6835.aux_sym_2892

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.aux_sym_2892
open MvPolynomial Matrix aux_sym_5167.V aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst intermediateFieldMvpolyAlgHomDef)
open aux_sym_5167.V.AuxNs1934 (AuxNs245)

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
    aeval x (subst p f) = aeval (Sum.elim p x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add f g hf hg => simp only [subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf => simp only [subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem alg_hom_lem_166 {π ι F K : Type} [CommRing F] [CommRing K] [Algebra F K] (c : π → F)
    (f : MvPolynomial (π ⊕ ι) ℤ) : subst (algebraMap F K ∘ c) f =
        map (algebraMap F K) (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add f g hf hg => simp only [subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf => simp only [subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem aeval_eq_lem_158 {F K ι : Type} [Field F] [Field K] [Algebra F K] (z : AuxStruct13 K F) (x : ι → F)
    (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (P : MvPolynomial ι F) :
    aeval x' P ∈ z.A ∧ z.val (aeval x' P) = aeval x P := by
  have aux_sym_1515 : ∀ a : z.A, z.val a = z.φ a := fun a => by simp [AuxStruct13.val]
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

def subringDef (F : Type) [Field F] : AuxStruct13 F F := ⟨⊤, (⊤ : Subring F).subtype⟩

theorem aux_eq_lem_2465 {F : Type} [Field F] (f : F) : (subringDef F).val f = f := by
  unfold AuxStruct13.val
  split_ifs with h
  · rfl
  · exact (h (Subring.mem_top f)).elim

theorem subfield_eq_lem_7 (F : Type) [Field F] : Subfield.closure ((subringDef F).A : Set F) = ⊤ := by
  simp [subringDef]

theorem alg_hom_of_mvpoly_finset_lem {F K γ ι : Type} [Fintype ι] [DecidableEq ι] [Field F] [Field K] [Algebra F K]
    (z : AuxStruct13 K F)
    {T : Finset ι} (c : γ → F) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F) (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l)
    (aux_sym_6647 : ∀ i ∉ T, aeval (Sum.elim (algebraMap F K ∘ c) x') (ρ i) = 0)
    (hx : mvpolyFinsetAevalDef_14 T (fun i => subst c (ρ i)) x) :
    mvpolyFinsetAevalDef_14 T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' := by
  rw [det_aeval_iff_of_mvpoly_lem] at hx ⊢
  refine ⟨fun i hi => by rw [aux_sym_2151]; exact aux_sym_6647 i hi, fun h => hx.2 ?_⟩
  let Q : Matrix {l // l ∉ T} {l // l ∉ T} (MvPolynomial ι F) :=
    Matrix.of fun i j => pderiv (j : ι) (subst c (ρ i))
  have hJ' : aux_sym_343 T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' =
      (aeval x').mapMatrix Q := by
    ext i j
    simp [aux_sym_343, Q, alg_hom_lem_166, pderiv_map, aeval_map_algebraMap]
  have aux_sym_5952 : aux_sym_343 T (fun i => subst c (ρ i)) x = (aeval x).mapMatrix Q := by
    ext i j
    simp [aux_sym_343, Q]
  rw [hJ', ← AlgHom.map_det] at h
  rw [aux_sym_5952, ← AlgHom.map_det, ← (aeval_eq_lem_158 z x x' hc hx' Q.det).2, h]
  simp only [AuxStruct13.val, zero_mem, dite_true]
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

end aux_sym_5167.AuxNs105.AuxNs6835.aux_sym_2892

end

end
