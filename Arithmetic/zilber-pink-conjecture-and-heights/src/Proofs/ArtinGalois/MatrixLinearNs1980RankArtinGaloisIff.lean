import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs2896Base
import Proofs.ArtinGalois.ArtinGaloisNs618ArtinGaloisIff
import Proofs.ArtinGalois.ArtinGaloisNs1082ArtinGaloisEventually

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2896.MatrixLinearNs1980

open Filter PolynomialRingsNs1492 PolynomialRingsNs360 MvPolynomial
open TensorLiouvilleNs66.Z (hyp CombinatoricsGraphNs1064 ArtinGaloisStruct74 artinGaloisDef_1336)

noncomputable section

section Rank

variable {C F : Type} [Field C] [Field F] [Algebra C F]

def IsArtinGaloisIffPred24 (C : Type) {F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) : IntermediateField C F :=
  (algebraicClosure (IntermediateField.adjoin C S) F).restrictScalars C

theorem artin_galois_iff_lem_126 {S : Set F} {a : F} : a ∈ IsArtinGaloisIffPred24 C S ↔ IsAlgebraic (IntermediateField.adjoin C S) a :=
  mem_algebraicClosure_iff

theorem artin_galois_subset_lem_54 (S : Set F) : (IsArtinGaloisIffPred24 C S : Set F) = (AlgebraicIndependent.matroid C F).closure S :=
  Set.ext fun a => artin_galois_iff_lem_126.trans (TensorLiouvilleNs66.S.ArtinGaloisNs618.artin_galois_iff_lem_24 S a).symm

theorem artin_galois_le_lem_2944 (S : Set F) : S ⊆ IsArtinGaloisIffPred24 C S := by
  rw [artin_galois_subset_lem_54]
  exact (AlgebraicIndependent.matroid C F).subset_closure S (Set.subset_univ S)

theorem artin_galois_le_lem_1554 {S S' : Set F} (h : S' ⊆ IsArtinGaloisIffPred24 C S) : IsArtinGaloisIffPred24 C S' ≤ IsArtinGaloisIffPred24 C S := by
  intro a ha
  have ha' : a ∈ (IsArtinGaloisIffPred24 C S' : Set F) := ha
  change a ∈ (IsArtinGaloisIffPred24 C S : Set F)
  rw [artin_galois_subset_lem_54] at h ha' ⊢
  exact Matroid.closure_subset_closure_of_subset_closure h ha'

theorem artin_galois_ne_zero_lem_396 {S : Set F} {a : F} {r : ℕ} (hr : 0 < r) (h : a ^ r ∈ IsArtinGaloisIffPred24 C S) : a ∈ IsArtinGaloisIffPred24 C S :=
  artin_galois_iff_lem_126.2 ((artin_galois_iff_lem_126.1 h).of_pow hr)

theorem artin_galois_mem_lem_870 {K : IntermediateField C F} {f p q : F} (hp : p ∈ K) (hq : q ∈ K) (polynomial_rings_eq_lem_1442 : q ≠ 0)
    (h : f * q = p) : f ∈ K := by
  rw [eq_div_of_mul_eq polynomial_rings_eq_lem_1442 h]
  exact K.div_mem hp hq

theorem card_le_lem_836 {ι κ : Type} [Fintype κ] (x : ι → F) (g : κ → F) (h : ∀ i, x i ∈ IsArtinGaloisIffPred24 C (Set.range g)) :
    mvpolyPolyIdealDef_142 C x ≤ Fintype.card κ := by
  have h1 : Set.range x ⊆ (AlgebraicIndependent.matroid C F).closure (Set.range g) := by
    rw [← artin_galois_subset_lem_54]
    exact Set.range_subset_iff.2 h
  have h2 : TensorLiouvilleNs66.artinGaloisDef_56 C (Set.range x) ≤ (Fintype.card κ : ℕ∞) :=
    (((AlgebraicIndependent.matroid C F).eRk_mono h1).trans
      ((AlgebraicIndependent.matroid C F).eRk_closure_eq _).le).trans ((Matroid.eRk_le_encard _ _).trans (by
        rw [← Set.image_univ]
        exact (Set.encard_image_le _ _).trans (by simp)))
  exact ENat.toNat_le_of_le_natCast h2

theorem card_le_lem_658 {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → F) (f : κ → ι)
    (h : AlgebraicIndependent C fun k => x (f k)) : Fintype.card κ ≤ mvpolyPolyIdealDef_142 C x := by
  have h1 : (AlgebraicIndependent.matroid C F).Indep (Set.range fun k => x (f k)) := h.to_subtype_range
  have h2 : (Fintype.card κ : ℕ∞) ≤ TensorLiouvilleNs66.artinGaloisDef_56 C (Set.range x) := by
    refine le_trans (le_of_eq ?_) (h1.encard_le_eRk_of_subset (Set.range_subset_iff.2 fun k => ⟨f k, rfl⟩))
    rw [← Set.image_univ, h.injective.encard_image]
    simp
  have h3 : TensorLiouvilleNs66.artinGaloisDef_56 C (Set.range x) ≠ ⊤ :=
    ne_top_of_le_ne_top (Set.finite_range x).encard_lt_top.ne (Matroid.eRk_le_encard _ _)
  simpa [mvpolyPolyIdealDef_142] using ENat.toNat_le_toNat h2 h3

theorem artin_galois_lt_lem_118 {ι : Type} [Fintype ι] (x : ι → F) {i : ι} (h : ¬ IsAlgebraic C (x i)) : 0 < mvpolyPolyIdealDef_142 C x := by
  have := card_le_lem_658 x (fun _ : Unit => i) ((algebraicIndependent_singleton_iff ()).2 h)
  rwa [Fintype.card_unit] at this

theorem artin_galois_le_of_mvpoly_poly_lem_58 (h4 : ArtinGaloisNs1758) {C' F' ι κ : Type} [Field C'] [Field F'] [Algebra C' F'] [Fintype ι] [Fintype κ]
    (φ : C →+* C') (x : ι → F) (y : ι → F') (f : κ → ι)
    (h : ∀ G : MvPolynomial ι C, aeval x G = 0 → eval₂ ((algebraMap C' F').comp φ) y G = 0) :
    mvpolyPolyIdealDef_142 C' (fun k => y (f k)) ≤ mvpolyPolyIdealDef_142 C x := by
  obtain ⟨I, hI, hind, -⟩ := h4.2.2.2 C' F' κ fun k => y (f k)
  rw [← hI, ← Fintype.card_coe]
  refine card_le_lem_658 x (fun i : I => f i) (algebraicIndependent_iff.2 fun G hG => ?_)
  have h1 := h (rename (fun i : I => f i) G) (by rwa [aeval_rename])
  rw [eval₂_rename, ← eval₂_map] at h1
  exact map_injective φ φ.injective ((algebraicIndependent_iff.1 hind _ h1).trans (map_zero _).symm)

theorem artin_galois_mem_of_mvpoly_poly_lem {ι : Type} (d : ι → F)
    (h : ∀ e e', ∃ H : MvPolynomial (Fin 2) C, H ≠ 0 ∧ aeval ![d e, d e'] H = 0) :
    ∃ δ : F, ∀ e, d e ∈ IsArtinGaloisIffPred24 C {δ} := by
  by_cases h0 : ∀ e, IsAlgebraic C (d e)
  · exact ⟨0, fun e => artin_galois_iff_lem_126.2 ((h0 e).tower_top _)⟩
  push Not at h0
  obtain ⟨e0, he0⟩ := h0
  refine ⟨d e0, fun e => ?_⟩
  by_contra he
  obtain ⟨H, hH, hz⟩ := h e e0
  have h1 : AlgebraicIndependent C fun _ : Fin 1 => d e0 := (algebraicIndependent_singleton_iff 0).2 he0
  have h2 : Transcendental (Algebra.adjoin C (Set.range fun _ : Fin 1 => d e0)) (d e) := by
    rw [Set.range_const]
    exact fun h3 => he (artin_galois_iff_lem_126.2 (IntermediateField.isAlgebraic_adjoin_iff.2 h3))
  have h3 := (AlgebraicIndependent.option_iff.2 ⟨h1, h2⟩).comp (finSuccEquiv 1) (finSuccEquiv 1).injective
  have h4 : ((fun o : Option (Fin 1) => o.elim (d e) fun _ => d e0) ∘ finSuccEquiv 1) = ![d e, d e0] := by
    funext i
    fin_cases i <;> rfl
  rw [h4] at h3
  exact hH (algebraicIndependent_iff.1 h3 H hz)

end Rank

section Ultra

theorem tendsto_exists_lem_36 {C σ : Type} [Field C] (G : MvPolynomial σ (TensorLiouvilleNs66.Z.CoreArithmeticNs212 C)) : ∃ MatrixLinearNs556 : ℕ → MvPolynomial σ C,
    ∀ (F : Type) [Field F] (φ : C →+* F) (y : ℕ → σ → F),
      eval₂ (artinGaloisDef_1336 φ) (matrix_linear_le_lem_32 y) G = Germ.ofFun fun m => eval₂ φ (y m) (MatrixLinearNs556 m) := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    induction a using Germ.inductionOn with
    | _ c => exact ⟨fun m => MvPolynomial.C (c m), fun F _ φ y => by simp only [eval₂_C]; rfl⟩
  | add p q hp hq =>
    obtain ⟨p', hp⟩ := hp
    obtain ⟨q', hq⟩ := hq
    exact ⟨fun m => p' m + q' m, fun F _ φ y => by simp only [eval₂_add, hp, hq]; rfl⟩
  | mul_X p i hp =>
    obtain ⟨p', hp⟩ := hp
    exact ⟨fun m => p' m * X i, fun F _ φ y => by simp only [eval₂_mul, eval₂_X, hp]; rfl⟩

theorem artin_galois_eq_lem_7622 {A B D : Type} [CommRing A] [CommRing B] [CommRing D] (f : A →+* B) (g : B →+* D) :
    (artinGaloisDef_1336 g).comp (artinGaloisDef_1336 f) = artinGaloisDef_1336 (g.comp f) :=
  RingHom.ext fun a => Germ.inductionOn a fun _ => rfl

variable {C C' F F' : Type} [Field C] [Field C'] [Field F] [Field F'] [Algebra C F] [Algebra C' F']

theorem artin_galois_le_of_mvpoly_poly_lem_44 (h4 : ArtinGaloisNs1758) {ι κ : Type} [Fintype ι] [Fintype κ] (φ : C →+* C') (x : ℕ → ι → F) (y : ℕ → ι → F')
    (f : κ → ι) (h : ∀ᶠ m in hyp, ∀ G : MvPolynomial ι C, aeval (x m) G = 0 →
      eval₂ ((algebraMap C' F').comp φ) (y m) G = 0) : artinGaloisDef_1206 C' (fun m k => y m (f k)) ≤ artinGaloisDef_1206 C x := by
  let _ := artinGaloisDef_708 C F
  let _ := artinGaloisDef_708 C' F'
  refine artin_galois_le_of_mvpoly_poly_lem_58 h4 (artinGaloisDef_1336 φ) (matrix_linear_le_lem_32 x) (matrix_linear_le_lem_32 y) f fun G hG => ?_
  obtain ⟨MatrixLinearNs556, h_measurable_hyp_90⟩ := tendsto_exists_lem_36 G
  have h1 : eval₂ (artinGaloisDef_1336 (algebraMap C F)) (matrix_linear_le_lem_32 x) G = 0 := hG
  change eval₂ ((artinGaloisDef_1336 (algebraMap C' F')).comp (artinGaloisDef_1336 φ)) (matrix_linear_le_lem_32 y) G = 0
  rw [h_measurable_hyp_90] at h1
  rw [artin_galois_eq_lem_7622, h_measurable_hyp_90]
  refine (TensorLiouvilleNs66.Z.ArtinGaloisNs1082.artin_galois_iff_lem_104 _).2 ?_
  filter_upwards [h, (TensorLiouvilleNs66.Z.ArtinGaloisNs1082.artin_galois_iff_lem_104 _).1 h1] with m h2 h3
  exact h2 _ h3

def IsAbelianHeightsLePred24 (F : Type) [Field F] : F →+* TensorLiouvilleNs66.Z.CoreArithmeticNs212 F := (Germ.coeRingHom hyp).comp (Pi.constRingHom ℕ F)

theorem artin_galois_le_of_mvpoly_poly_lem_52 (h4 : ArtinGaloisNs1758) {ι κ : Type} [Fintype ι] [Fintype κ] (φ : C →+* C') (x : ι → F) (y : ι → F')
    (f : κ → ι) (h : ∀ G : MvPolynomial ι C, aeval x G = 0 → eval₂ ((algebraMap C' F').comp φ) y G = 0) :
    artinGaloisDef_1206 C' (fun (_ : ℕ) k => y (f k)) ≤ mvpolyPolyIdealDef_142 C x := by
  let _ := artinGaloisDef_708 C' F'
  refine artin_galois_le_of_mvpoly_poly_lem_58 h4 ((IsAbelianHeightsLePred24 C').comp φ) x (fun i => IsAbelianHeightsLePred24 F' (y i)) f fun G hG => ?_
  have h1 := congrArg (IsAbelianHeightsLePred24 F') (h G hG)
  rw [map_zero, eval₂_comp_left] at h1
  exact h1

def ArtinGaloisClosureNs (C : Type) {A κ : Type} [Field C] [CommRing A] [Algebra C A] (g : κ → A) (f : A) : Prop :=
  ∃ p ∈ Submodule.span C (Set.range fun o : Option κ => o.elim 1 g),
    ∃ q ∈ Submodule.span C (Set.range fun o : Option κ => o.elim 1 g), q ≠ 0 ∧ f * q = p

theorem card_le_of_inj_lem_4 {A ι κ : Type} [CommRing A] [Algebra C A] [Fintype κ] (ψ : A →ₐ[C] F) (hψ : Function.Injective ψ)
    (g : ℕ → κ → A) (f : ℕ → ι → A) (h : ∀ i, ∀ᶠ m in hyp, ArtinGaloisClosureNs C (g m) (f m i)) :
    artinGaloisDef_1206 C (fun m i => ψ (f m i)) ≤ Fintype.card κ := by
  let _ := artinGaloisDef_708 C F
  refine card_le_lem_836 _ (matrix_linear_le_lem_32 fun m k => ψ (g m k)) fun i => ?_
  have matrixLinearDef_1242 : ∀ c : ℕ → Option κ → C, (Germ.ofFun fun m => ψ (∑ o, c m o • Option.elim o 1 (g m)) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 F) ∈
      IsArtinGaloisIffPred24 (TensorLiouvilleNs66.Z.CoreArithmeticNs212 C) (Set.range (matrix_linear_le_lem_32 fun m k => ψ (g m k))) := fun c => by
    have he : (fun m => ψ (∑ o, c m o • Option.elim o 1 (g m))) =
        ∑ o, (fun m => algebraMap C F (c m o)) * fun m => ψ (Option.elim o 1 (g m)) := by
      funext m
      simp [Algebra.smul_def]
    change Germ.coeRingHom hyp _ ∈ _
    rw [he, map_sum]
    refine sum_mem fun o _ => ?_
    rw [map_mul]
    refine mul_mem ((IsArtinGaloisIffPred24 _ _).algebraMap_mem (Germ.ofFun fun m => c m o)) ?_
    cases o with
    | none =>
      simp only [Option.elim_none, map_one]
      exact one_mem _
    | some k => exact artin_galois_le_lem_2944 _ ⟨k, rfl⟩
  obtain ⟨c, hc⟩ := TensorLiouvilleNs66.Z.ArtinGaloisNs1082.artin_galois_eventually_lem_84 (β := (Option κ → C) × (Option κ → C))
    (Q := fun m c => ∑ o, c.2 o • Option.elim o 1 (g m) ≠ 0 ∧
      f m i * ∑ o, c.2 o • Option.elim o 1 (g m) = ∑ o, c.1 o • Option.elim o 1 (g m)) ((h i).mono (by
    rintro m ⟨p, hp, q, hq, h0, h1⟩
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun C).1 hp
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun C).1 hq
    exact ⟨(a, b), h0, h1⟩))
  refine artin_galois_mem_lem_870 (matrixLinearDef_1242 fun m => (c m).1) (matrixLinearDef_1242 fun m => (c m).2) (fun h0 => ?_) ?_
  · obtain ⟨m, h1, h2⟩ := (hc.and ((TensorLiouvilleNs66.Z.ArtinGaloisNs1082.artin_galois_iff_lem_104 _).1 h0)).exists
    exact h1.1 (hψ (h2.trans (map_zero ψ).symm))
  · refine Germ.coe_eq.2 (hc.mono fun m hm => ?_)
    exact (map_mul ψ _ _).symm.trans (congrArg ψ hm.2)

end Ultra

section Lattice

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sum_eq_zero_of_submodule_card_lem (h2 : SchemesCurvesNs650) (B L : Submodule ℤ (ι → ℤ)) {κ : Type} [Fintype κ] (a : κ → ι → ℤ)
    (h : ∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range a)) :
    ∃ T : Finset κ, finrankSubmoduleSubmoduleDef_4 (B ⊔ L) ≤ T.card + finrankSubmoduleSubmoduleDef_4 B ∧
      ∀ lam : T → ℤ, (fun j => ∑ l, lam l * a l j) ∈ B → lam = 0 := by
  classical
  obtain ⟨T, hT, hind⟩ := (h2 ι B L).2.2.2.2.2 κ a h
  refine ⟨T, hT, fun lam val_fld_4140 => funext fun l => ?_⟩
  have := hind ℚ (fun k => if hk : k ∈ T then (lam ⟨k, hk⟩ : ℚ) else 0) (Submodule.subset_span ⟨_, val_fld_4140, by
    funext j
    rw [← Finset.sum_coe_sort, Finset.sum_apply]
    simp⟩) l l.2
  simpa using this

theorem artin_galois_eq_zero_of_submodule_card_lem (h2 : SchemesCurvesNs650) (n1 : WittSubspaceWeightNs10) (B : Submodule ℤ (ι → ℤ)) : ∃ (E : Finset ι) (r : ℕ), 0 < r ∧
    E.card + finrankSubmoduleSubmoduleDef_4 B = Fintype.card ι ∧
      ∀ j, ∃ v : ι → ℤ, (∀ i, i ∉ E → v i = 0) ∧ Pi.single j (r : ℤ) - v ∈ B := by
  obtain ⟨E, hE, hsup⟩ := (h2 ι B B).2.2.1
  have h1 := n1 ι (fun i => i ∈ E) (fun i k => i = k) eq_equivalence fun _ _ h => h ▸ id
  have hmem : ∀ v ∈ submoduleDef_98 E, ∀ i, i ∉ E → v i = 0 := fun v core_arithmetic_eq_lem_15176 i hi => by
    have := (h1.1 v).1 core_arithmetic_eq_lem_15176 i hi
    rwa [Finset.sum_eq_single_of_mem i (by simp) fun k hk hki => absurd (by simpa using hk) (Ne.symm hki)] at this
  have hbot : B ⊓ submoduleDef_98 E = ⊥ := eq_bot_iff.2 fun v core_arithmetic_eq_lem_15176 => hsup v core_arithmetic_eq_lem_15176.1 (hmem v core_arithmetic_eq_lem_15176.2)
  have hrk := (h2 ι B (submoduleDef_98 E)).1
  rw [hbot, (h1.2.2.2.2 E).1, show finrankSubmoduleSubmoduleDef_4 (⊥ : Submodule ℤ (ι → ℤ)) = 0 from finrank_bot _ _] at hrk
  obtain ⟨r, hr, core_arithmetic_eq_lem_7230⟩ := (h2 ι (B ⊔ submoduleDef_98 E) B).2.2.2.1 (by omega)
  refine ⟨E, r, hr, hE, fun j => ?_⟩
  obtain ⟨b, hb, v, core_arithmetic_eq_lem_15176, hbv⟩ := Submodule.mem_sup.1 (core_arithmetic_eq_lem_7230 (Pi.single j 1))
  refine ⟨v, hmem v core_arithmetic_eq_lem_15176, ?_⟩
  rw [← Pi.single_smul, smul_eq_mul, mul_one] at hbv
  rwa [← hbv, add_sub_cancel_right]

end Lattice

theorem artin_galois_iff_lem_574 (polynomial_rings_not_lem_24 : ArtinGaloisNs32) {α : Type} (x : α → ℂ) : Equivalence fun i k => ∃ N, IsPolynomialRingsExistsPred266 N (x i) (x k) :=
  ⟨fun i => ⟨1, polynomial_rings_not_lem_24.1 (x i)⟩, fun ⟨N, h⟩ => ⟨N, (polynomial_rings_not_lem_24.2.1 N _ _ h).1⟩, fun ⟨N, h⟩ ⟨M, h'⟩ =>
    (polynomial_rings_not_lem_24.2.2.1 N M _ _ _ h h').imp fun _ h => h.2⟩

theorem artin_galois_eq_lem_10430 (u : ℂ) : IsAlgebraic ℚ u ↔ ∃ c : AlgebraicNumbers, algebraMap AlgebraicNumbers ℂ c = u :=
  ⟨fun h => ⟨⟨u, mem_algebraicClosure_iff.2 h⟩, rfl⟩, fun ⟨c, h⟩ => h ▸ mem_algebraicClosure_iff.1 c.2⟩

def injDef_130 : CombinatoricsGraphNs1064 →ₐ[ℂ] CoreArithmeticNs3660 := IsScalarTower.toAlgHom ℂ CombinatoricsGraphNs1064 CoreArithmeticNs3660

theorem inj_eq_lem_328 : Function.Injective injDef_130 := IsFractionRing.injective CombinatoricsGraphNs1064 CoreArithmeticNs3660

def polynomialRingsDef_784 (s : ArtinGaloisStruct74) : CombinatoricsGraphNs1064 →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : ArtinGaloisStruct74 => ℂ) s).comp CombinatoricsGraphNs1064.val

theorem artin_galois_iff_lem_700 {f g : CombinatoricsGraphNs1064} (h : ∀ s, polynomialRingsDef_784 s f = polynomialRingsDef_784 s g) : f = g := Subtype.ext (funext h)

theorem mvpoly_poly_iff_lem_178 {f : CombinatoricsGraphNs1064} : LinearRecurrenceNs138 f ↔ ∃ c, algebraMap ℂ CombinatoricsGraphNs1064 c = f :=
  exists_congr fun _ => ⟨fun h => artin_galois_iff_lem_700 fun s => (h s).symm, fun h _ => h ▸ rfl⟩

theorem artin_galois_eq_of_mvpoly_poly_lem_234 {σ : Type} (f : σ → CombinatoricsGraphNs1064) (G : MvPolynomial σ AlgebraicNumbers) (s : ArtinGaloisStruct74) :
    polynomialRingsDef_784 s (eval₂ ((algebraMap ℂ CombinatoricsGraphNs1064).comp (algebraMap AlgebraicNumbers ℂ)) f G) = aeval (fun i => (f i : ArtinGaloisStruct74 → ℂ) s) G :=
  eval₂_comp_left (polynomialRingsDef_784 s : CombinatoricsGraphNs1064 →+* ℂ) _ f G

theorem artin_galois_eq_zero_of_mvpoly_poly_lem_22 {σ : Type} (f : σ → CombinatoricsGraphNs1064) (G : MvPolynomial σ AlgebraicNumbers)
    (h : ∀ s : ArtinGaloisStruct74, aeval (fun i => (f i : ArtinGaloisStruct74 → ℂ) s) G = 0) :
    eval₂ ((algebraMap ℂ CoreArithmeticNs3660).comp (algebraMap AlgebraicNumbers ℂ)) (toM f) G = 0 := by
  have h1 : eval₂ ((algebraMap ℂ CombinatoricsGraphNs1064).comp (algebraMap AlgebraicNumbers ℂ)) f G = 0 :=
    artin_galois_iff_lem_700 fun s => by rw [artin_galois_eq_of_mvpoly_poly_lem_234, h s, map_zero]
  have h2 := congrArg (algebraMap CombinatoricsGraphNs1064 CoreArithmeticNs3660) h1
  rwa [map_zero, eval₂_comp_left, ← RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq] at h2

end

end ArtinGaloisNs2896.MatrixLinearNs1980
