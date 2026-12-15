module
public import Proofs.PolynomialRings.FieldSized2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.Field
open MvPolynomial
open Fintype (card)

namespace PolynomialRingsBoundsNs10

section ConvexMeasureNs2232

variable {σ τ : Type}

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} (hg : g ≤ g') {P : MvPolynomial σ ℤ} (h : Bounded2 g P) : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {g : ℕ} {f : σ → τ} (hf : Function.Injective f) {P : MvPolynomial σ ℤ}
    (h : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa [coeff_rename_mapDomain f hf] using h.2

theorem artin_galois_prop_lem_3028 {K : Type} [CommRing K] {g g' : ℕ} (hg : g ≤ g') {y : τ → K} {x : K}
    (h : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 hg hb, hx⟩

theorem matrix_linear_iff_lem_602 {K : Type} [CommRing K] {g : ℕ} {y : τ → K} {x : K} (e : σ ≃ τ)
    (h : AlgOfSize g y x) : AlgOfSize g (y ∘ e) x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  refine ⟨rename (Option.map e.symm) H, ?_, polynomial_rings_prop_of_mvpoly_poly_lem_1020 (Option.map_injective e.symm.injective) hb, ?_⟩
  · exact (rename_injective _ (Option.map_injective e.symm.injective)).ne_iff' (map_zero _) |>.mpr hH
  · have hcomp : (fun o : Option σ => o.elim x (y ∘ e)) ∘ Option.map e.symm = fun o => o.elim x y := by
      funext o
      cases o <;> simp
    rw [aeval_rename, hcomp]
    exact hx

theorem artin_galois_prop_lem_1890 {K : Type} [Field K] [CharZero K] {g : ℕ} {y : τ → K} {x : K}
    (hy : AlgebraicIndependent ℚ y) (h : AlgOfSize g y x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) x := by
  rw [IntermediateField.isAlgebraic_adjoin_iff]
  by_contra hx
  obtain ⟨H, hH, -, witt_subspace_eq_zero_lem_174⟩ := h
  have hind := (hy.option_iff_transcendental x).mpr hx
  apply hH
  apply map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  apply hind
  rw [aeval_map_algebraMap, map_zero, map_zero]
  exact witt_subspace_eq_zero_lem_174

end ConvexMeasureNs2232

section PolynomialRingsCharZeroNs

variable {σ τ R : Type} [CommRing R]

theorem deriv_eq_of_mvpoly_poly_lem_14 {f : σ → τ} (hf : Function.Injective f) (k : σ) (p : MvPolynomial σ R) :
    pderiv (f k) (rename f p) = rename f (pderiv k p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, hp, smul_eq_mul, Pi.single_apply, hf.eq_iff]
    split_ifs <;> simp

theorem deriv_eq_zero_of_mvpoly_poly_lem_52 {f : σ → τ} {l : τ} (hl : ∀ k, f k ≠ l) (p : MvPolynomial σ R) :
    pderiv l (rename f p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp [Derivation.leibniz, hp, (hl i).symm]

theorem deriv_sum_eq_of_mvpoly_poly_lem_134 {F : Type} [Field F] [Fintype σ] [Fintype τ] {f : σ → τ} (hf : Function.Injective f)
    (u z : τ → F) (P : MvPolynomial σ ℤ) :
    ∑ l, u l * aeval z (pderiv l (rename f P)) = ∑ k, u (f k) * aeval (z ∘ f) (pderiv k P) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun l _ hl => ?_,
    Finset.sum_image fun a _ b _ hab => hf hab]
  · simp [deriv_eq_of_mvpoly_poly_lem_14 hf, aeval_rename]
  · rw [deriv_eq_zero_of_mvpoly_poly_lem_52 fun k hk => hl (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩), map_zero, mul_zero]

variable {γ F : Type} [Field F]

theorem mvpoly_poly_eq_lem_1168 (c : γ → F) (t : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval t (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial σ F) = aeval (Sum.elim c t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp only [map_mul, aeval_X, hp, Sum.elim_inl, Sum.elim_inr, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]

theorem mvpoly_poly_deriv_eq_lem_152 (c : γ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) (l : σ) :
    pderiv l (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial σ F) =
      aeval (Sum.elim (fun j => C (c j)) X) (pderiv (.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i with
    | inl j => simp [Derivation.leibniz, hp]
    | inr s =>
      simp only [map_mul, aeval_X, Sum.elim_inr, Derivation.leibniz, pderiv_X, hp, smul_eq_mul, Pi.single_apply,
        Sum.inr.injEq, map_add]
      split_ifs <;> simp

end PolynomialRingsCharZeroNs

section ConvexMeasureIndexNs2

variable {σ : Type} (S : MatrixLinearStateNs σ) (ν : Type)

def injDef_104 : S.γ ⊕ σ → S.γ ⊕ (σ ⊕ ν) := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)

theorem inj_abs_lt_lem_20 : Function.Injective (injDef_104 S ν) := by
  rintro (a | a) (b | b) h <;> simp_all [injDef_104]

theorem polynomial_rings_eq_lem_1486 {K : Type} (c : S.γ → K) (x : σ ⊕ ν → K) :
    Sum.elim c x ∘ injDef_104 S ν = Sum.elim c (x ∘ Sum.inl) := by
  funext a
  cases a <;> rfl

def IsMvpolyPolyAbsEqPred4 : Finset (S.γ ⊕ (σ ⊕ ν)) := S.U.disjSum (S.T.disjSum ∅)

variable {ν}

def IsAbsMvpolyPolyEqPred (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) : S.γ ⊕ (σ ⊕ ν) → MvPolynomial (S.γ ⊕ (σ ⊕ ν)) ℤ
  | .inl j => rename Sum.inl (S.H j)
  | .inr (.inl s) => rename (injDef_104 S ν) (S.R s)
  | .inr (.inr n) => rename Sum.inr (ρ n)

variable {S}

theorem mvpoly_poly_abs_eq_lem_2 {g : ℕ} {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} (hρ : ∀ i, Bounded2 g (ρ i)) (hS : S.PolynomialRingsNs10 g) :
    ∀ i, Bounded2 g (IsAbsMvpolyPolyEqPred S ρ i)
  | .inl j => polynomial_rings_prop_of_mvpoly_poly_lem_1020 Sum.inl_injective (hS.2.1 j)
  | .inr (.inl s) => polynomial_rings_prop_of_mvpoly_poly_lem_1020 (inj_abs_lt_lem_20 S ν) (hS.2.2 s)
  | .inr (.inr n) => polynomial_rings_prop_of_mvpoly_poly_lem_1020 Sum.inr_injective (hρ n)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_954 [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] {F : Type} [Field F]
    {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {c : S.γ → F} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (hx : Tangent2 ρ x v) (hS : S.ArtinGaloisNs1958 c (x ∘ Sum.inl)) :
    IsMvpolyPolyPropPred238 (IsMvpolyPolyAbsEqPred4 S ν) (IsAbsMvpolyPolyEqPred S ρ) (Sum.elim c x) := by
  refine ⟨?_, fun u hu matrixLinearDef_1242 => ?_⟩
  · rintro (j | s | n) hi
    · simpa [IsAbsMvpolyPolyEqPred, aeval_rename] using hS.1.1 j (by simpa [IsMvpolyPolyAbsEqPred4] using hi)
    · rw [IsAbsMvpolyPolyEqPred, aeval_rename, polynomial_rings_eq_lem_1486, ← mvpoly_poly_eq_lem_1168]
      exact hS.2.1 s (by simpa [IsMvpolyPolyAbsEqPred4] using hi)
    · simpa [IsAbsMvpolyPolyEqPred, aeval_rename] using hx.1 n
  have h1 : ∀ j, u (.inl j) = 0 := by
    have := hS.1.2 (u ∘ Sum.inl) (fun j hj => hu _ (by simp [IsMvpolyPolyAbsEqPred4, hj])) fun j hj => by
      have h := matrixLinearDef_1242 (.inl j) (by simp [IsMvpolyPolyAbsEqPred4, hj])
      rw [IsAbsMvpolyPolyEqPred, deriv_sum_eq_of_mvpoly_poly_lem_134 Sum.inl_injective] at h
      simpa using h
    exact fun j => congrFun this j
  have h2 : ∀ s, u (.inr (.inl s)) = 0 := by
    have := hS.2.2 (fun s => u (.inr (.inl s))) (fun s hs => hu _ (by simp [IsMvpolyPolyAbsEqPred4, hs])) fun s hs => by
      have h := matrixLinearDef_1242 (.inr (.inl s)) (by simp [IsMvpolyPolyAbsEqPred4, hs])
      rw [IsAbsMvpolyPolyEqPred, deriv_sum_eq_of_mvpoly_poly_lem_134 (inj_abs_lt_lem_20 S ν), polynomial_rings_eq_lem_1486, Fintype.sum_sum_type] at h
      simpa [injDef_104, h1, mvpoly_poly_deriv_eq_lem_152, mvpoly_poly_eq_lem_1168] using h
    exact fun s => congrFun this s
  have h3 : ∀ n, u (.inr (.inr n)) = 0 := by
    have := Matrix.eq_zero_of_mulVec_eq_zero hx.2.1 (v := fun n => u (.inr (.inr n))) (funext fun n => by
      have h := matrixLinearDef_1242 (.inr (.inr n)) (by simp [IsMvpolyPolyAbsEqPred4])
      rw [IsAbsMvpolyPolyEqPred, deriv_sum_eq_of_mvpoly_poly_lem_134 Sum.inr_injective, Fintype.sum_sum_type] at h
      simpa [Matrix.mulVec, dotProduct, h2, mul_comm] using h)
    exact fun n => congrFun this n
  funext i
  rcases i with j | s | n
  exacts [h1 j, h2 s, h3 n]

end ConvexMeasureIndexNs2

section Bounds

variable {G G' : ℕ → ℕ}

theorem polynomial_rings_le_lem_1140 (hG : CoreArithmeticNs3170 G) (b : ℕ) : 5 * b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc 5 * b ≤ (b + 2) ^ 2 := by nlinarith [Nat.le_mul_self b]
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem combinatorics_graph_le_lem_1586 (hG : CoreArithmeticNs3170 G) {m n : ℕ} (h : m ≤ n) (b : ℕ) : G^[m] b ≤ G^[n] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun b => (by omega : b ≤ 5 * b).trans (polynomial_rings_le_lem_1140 hG b)) k _

theorem polynomial_rings_le_lem_154 (h : Lift G G') (g : ℕ) : 5 * g ≤ G' g :=
  (polynomial_rings_le_lem_1140 h.1 g).trans ((combinatorics_graph_le_lem_1586 h.1 (by norm_num : 1 ≤ 99) g).trans (h.2 g))

theorem polynomial_rings_le_lem_1632 (h : Lift G G') (g : ℕ) : G (2 * g) ≤ G' g := by
  have h2 : G (2 * g) ≤ G^[2] g :=
    h.1.1 ((by omega : 2 * g ≤ 5 * g).trans (polynomial_rings_le_lem_1140 h.1 g))
  exact h2.trans ((combinatorics_graph_le_lem_1586 h.1 (by norm_num : 2 ≤ 99) g).trans (h.2 g))

end Bounds

section ArtinGaloisNs1996

variable {σ : Type} (S : MatrixLinearStateNs σ) (ν : Type)

def linIndepCardDef : S.U ⊕ S.T ≃ IsMvpolyPolyAbsEqPred4 S ν :=
  Equiv.ofBijective (Sum.elim (fun j => ⟨.inl j.1, by simp [IsMvpolyPolyAbsEqPred4]⟩) fun s => ⟨.inr (.inl s.1), by simp [IsMvpolyPolyAbsEqPred4]⟩)
    ⟨by rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) h <;> simp_all [Subtype.ext_iff], by
      rintro ⟨j | s | n, h⟩
      · exact ⟨.inl ⟨j, by simpa [IsMvpolyPolyAbsEqPred4] using h⟩, rfl⟩
      · exact ⟨.inr ⟨s, by simpa [IsMvpolyPolyAbsEqPred4] using h⟩, rfl⟩
      · simp [IsMvpolyPolyAbsEqPred4] at h⟩

theorem polynomial_rings_eq_lem_2864 {K : Type} (w : S.γ ⊕ (σ ⊕ ν) → K) :
    (fun t : IsMvpolyPolyAbsEqPred4 S ν => w t) ∘ linIndepCardDef S ν = S.ncard_supp_eq_zero_of_lin_indep_lem (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl) := by
  funext a
  cases a <;> rfl

end ArtinGaloisNs1996

section Basis

variable {K α β γ ι : Type} [Field K] [CharZero K]

theorem matrix_linear_prop_lem_662 [Finite ι] (a : α → K) (b : β → K) (c : γ → K) (w : ι → K)
    (hind : AlgebraicIndependent ℚ (Sum.elim a b)) (ha : ∀ i, a i ∈ gen c)
    (hc : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range a)) (c j)) (hw : gen w = ⊤)
    (hK : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Sum.elim a b))) (w l)) :
    IsTranscendenceBasis (gen c) b := by
  set inf_place_fld_8 := IntermediateField.adjoin ℚ (Set.range a)
  have hswap : Sum.elim a b ∘ Sum.swap = Sum.elim b a := by
    funext z
    cases z <;> rfl
  have hb₀ : AlgebraicIndependent inf_place_fld_8 b := IntermediateField.algebraicIndependent_adjoin_iff.mpr
    (AlgebraicIndependent.sumElim_iff.mp (hswap ▸ hind.comp Sum.swap (Function.LeftInverse.injective Sum.swap_swap))).2
  have hle : inf_place_fld_8 ≤ gen c := IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact ha i)
  let _ : Algebra inf_place_fld_8 (gen c) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower inf_place_fld_8 (gen c) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic inf_place_fld_8 (gen c) := ⟨fun z => by
    have polynomial_rings_eq_lem_148 : gen c ≤ (algebraicClosure inf_place_fld_8 K).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨j, rfl⟩; exact mem_algebraicClosure_iff.mpr (hc j))
    exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom inf_place_fld_8 (gen c) K) Subtype.val_injective).mp
      (mem_algebraicClosure_iff.mp (polynomial_rings_eq_lem_148 z.2))⟩
  have hb : AlgebraicIndependent (gen c) b := hb₀.extendScalars (gen c)
  refine hb.isTranscendenceBasis_iff_isAlgebraic.mpr (IntermediateField.isAlgebraic_adjoin_iff_top.mp ?_)
  set L := IntermediateField.adjoin (gen c) (Set.range b)
  set κ₁ := IntermediateField.adjoin ℚ (Set.range (Sum.elim a b))
  have hle₁ : κ₁ ≤ L.restrictScalars ℚ := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨i | i, rfl⟩
    · show a i ∈ L
      exact L.algebraMap_mem ⟨a i, ha i⟩
    · show b i ∈ L
      exact IntermediateField.subset_adjoin (gen c) (Set.range b) (Set.mem_range_self i))
  let φ : κ₁ →+* L :=
    { toFun := fun z => ⟨z, hle₁ z.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  let _ : Algebra κ₁ L := φ.toAlgebra
  have : IsScalarTower κ₁ L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have polynomial_rings_eq_lem_148 : gen w ≤ (algebraicClosure κ₁ K).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨l, rfl⟩; exact mem_algebraicClosure_iff.mpr (hK l))
  refine ⟨fun z => ?_⟩
  have hz : IsAlgebraic κ₁ z := mem_algebraicClosure_iff.mp (polynomial_rings_eq_lem_148 (by rw [hw]; trivial))
  have hinj : Function.Injective (algebraMap κ₁ L) := fun x y h => Subtype.ext (congrArg Subtype.val h :)
  exact hz.extendScalars hinj

end Basis

end PolynomialRingsBoundsNs10

open PolynomialRingsBoundsNs10 in
theorem polynomial_rings_eq_lem_2990 : PolynomialRingsBoundsNs10 := by
  intro dual lift etale G G' hGG' hL g σ ν F _ _ _ _ _ _ ρ S x v c hcard hρ h_step_hyp_45532 htan hat
  classical
  have h_step_hyp_35400 : PolynomialRingsNs10.ArtinGaloisNs90 G := hL.2.2.2.2.2.2.2.2.2.1
  have h_step_hyp_2324 := polynomial_rings_prop_of_mvpoly_poly_lem_954 htan hat
  obtain ⟨K, _, _, w, hgen, hspec, witt_subspace_eq_zero_lem_174, hind⟩ :=
    lift (S.γ ⊕ (σ ⊕ ν)) F (IsMvpolyPolyAbsEqPred4 S ν) (IsAbsMvpolyPolyEqPred S ρ) (Sum.elim c x) h_step_hyp_2324
  have h_eq_hyp_70 : IsMvpolyPolyPropPred238 (IsMvpolyPolyAbsEqPred4 S ν) (IsAbsMvpolyPolyEqPred S ρ) w :=
    etale _ K F (IsMvpolyPolyAbsEqPred4 S ν) (IsAbsMvpolyPolyEqPred S ρ) w (Sum.elim c x) hspec witt_subspace_eq_zero_lem_174 h_step_hyp_2324
  have h_supp_mem_hyp_54 : AlgebraicIndependent ℚ (S.ncard_supp_eq_zero_of_lin_indep_lem (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl)) := by
    rw [← polynomial_rings_eq_lem_2864]
    exact hind.comp _ (linIndepCardDef S ν).injective
  have h_step_hyp_21098 : card (S.γ ⊕ (σ ⊕ ν)) ≤ 2 * g := by
    rw [Fintype.card_sum]
    have := h_step_hyp_45532.1
    omega
  have hsize : ∀ l, AlgOfSize (G' g) (S.ncard_supp_eq_zero_of_lin_indep_lem (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl)) (w l) := fun l => by
    have h := h_step_hyp_35400 (2 * g) _ K (IsMvpolyPolyAbsEqPred4 S ν) (IsAbsMvpolyPolyEqPred S ρ) w h_step_hyp_21098
      (fun i _ => witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (mvpoly_poly_abs_eq_lem_2 hρ h_step_hyp_45532 i)) h_eq_hyp_70 l
    have h' := matrix_linear_iff_lem_602 (linIndepCardDef S ν) h
    rw [polynomial_rings_eq_lem_2864] at h'
    exact artin_galois_prop_lem_3028 (polynomial_rings_le_lem_1632 hGG' g) h'
  have h_step_hyp_47546 : Specialises (w ∘ Sum.inl) c := fun f hf => by
    have := hspec (rename Sum.inl f) (by rwa [aeval_rename])
    rwa [aeval_rename, Sum.elim_comp_inl] at this
  have h_step_hyp_15444 : ∀ j ∉ S.U, aeval (w ∘ Sum.inl) (S.H j) = 0 := fun j hj => by
    have := witt_subspace_eq_zero_lem_174 (.inl j) (by simpa [IsMvpolyPolyAbsEqPred4] using hj)
    rwa [IsAbsMvpolyPolyEqPred, aeval_rename] at this
  have h_step_hyp_53450 : IsMvpolyPolyPropPred238 S.U S.H (w ∘ Sum.inl) := etale S.γ K F S.U S.H (w ∘ Sum.inl) c h_step_hyp_47546 h_step_hyp_15444 hat.1
  let eT : Fin (card S.T) ≃ S.T := (Fintype.equivFin S.T).symm
  let a : S.U → K := fun j => w (.inl j)
  let b : Fin (card S.T) → K := fun i => w (.inr (.inl (eT i)))
  have hab : Sum.elim a b = S.ncard_supp_eq_zero_of_lin_indep_lem (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl) ∘ Equiv.sumCongr (Equiv.refl _) eT := by
    funext z
    cases z <;> rfl
  have h_step_hyp_58440 : AlgebraicIndependent ℚ (Sum.elim a b) := by
    rw [hab]
    exact h_supp_mem_hyp_54.comp _ (Equiv.injective _)
  have hbasis : IsTranscendenceBasis (gen (w ∘ Sum.inl)) b := by
    refine matrix_linear_prop_lem_662 a b (w ∘ Sum.inl) w h_step_hyp_58440
      (fun j => IntermediateField.subset_adjoin ℚ _ ⟨j.1, rfl⟩) (fun j => ?_) hgen fun l => ?_
    · exact artin_galois_prop_lem_1890 (h_step_hyp_58440.comp Sum.inl Sum.inl_injective)
        (h_step_hyp_35400 g S.γ K S.U S.H (w ∘ Sum.inl) h_step_hyp_45532.1 (fun i _ => h_step_hyp_45532.2.1 i) h_step_hyp_53450 j)
    · rw [hab] at h_step_hyp_58440 ⊢
      exact artin_galois_prop_lem_1890 h_step_hyp_58440 (matrix_linear_iff_lem_602 _ (hsize l))
  obtain ⟨D, h_step_hyp_23160, h_sum_hyp_218⟩ := dual K (gen (w ∘ Sum.inl)) _ b hbasis
  have hfg : (⊤ : IntermediateField (gen (w ∘ Sum.inl)) K).FG := by
    have htop : IntermediateField.adjoin (gen (w ∘ Sum.inl)) (Set.range w) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hle : gen w ≤ (IntermediateField.adjoin (gen (w ∘ Sum.inl)) (Set.range w)).restrictScalars ℚ :=
        IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin _ _)
      exact hle (by rw [hgen]; trivial)
    rw [← htop]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range w)
  let X : PolynomialRingsNs44 :=
    { K := K, κ := gen (w ∘ Sum.inl), val_fld_5326 := IntermediateField.fg_adjoin_of_finite (Set.finite_range _),
      fg := hfg, s := card S.T, T := b, basis := hbasis, D := D, vertical := h_step_hyp_23160, dual := h_sum_hyp_218 }
  refine ⟨X, w ∘ Sum.inl, w ∘ Sum.inr, eT, fun i => rfl, ⟨h_supp_mem_hyp_54, rfl, ?_, ?_, ?_⟩, ?_, fun i => ?_⟩
  · rw [Sum.elim_comp_inl_inr]
    exact hgen
  · have hU : card S.U ≤ card S.γ := by
      rw [Fintype.card_coe]
      exact S.U.card_le_univ
    have hT : card S.T ≤ card σ := by
      rw [Fintype.card_coe]
      exact S.T.card_le_univ
    have h5 := polynomial_rings_le_lem_154 hGG' g
    have := h_step_hyp_45532.1
    simp only [Fintype.card_sum] at hcard ⊢
    show card S.U + card S.T + card S.γ + (card σ + card ν) + card S.T ≤ G' g
    omega
  · exact ⟨fun j => hsize _, fun l => hsize _, fun i => hsize _⟩
  · rw [Sum.elim_comp_inl_inr]
    exact hspec
  · have := witt_subspace_eq_zero_lem_174 (.inr (.inr i)) (by simp [IsMvpolyPolyAbsEqPred4])
    rwa [IsAbsMvpolyPolyEqPred, aeval_rename] at this

end Arithmetic2.V.EffectiveForm.Field
