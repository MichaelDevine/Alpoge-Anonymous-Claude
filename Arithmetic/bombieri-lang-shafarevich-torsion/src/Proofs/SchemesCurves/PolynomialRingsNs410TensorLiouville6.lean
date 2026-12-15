import Proofs.SchemesCurves.PolynomialRingsNs410SchemesCurvesNs44
import Proofs.ArtinGalois.PolynomialRingsNs410Congr
import Proofs.WittSubspace.PolynomialRingsNs410MatrixLinearEq
import Proofs.SchemesCurves.PolynomialRingsNs410AbelianHeights758
import Proofs.SchemesCurves.ArtinGaloisNs1956AddPolynomialRingsExists

namespace PolynomialRingsNs410

open CategoryTheory AlgebraicGeometry Limits MvPolynomial ArtinGaloisNs790 SchemesCurvesNs36
variable {K F : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {B : SchemesCurvesNs602 F} {ι κ : Type} [Finite ι] [Finite κ]
namespace SchemesCurvesNs598

theorem tensorLiouvilleDef_6 {R S J σ : Type} [CommRing R] [CommRing S] (e : S →+* R) {π : σ → J}
    {p : MvPolynomial σ S} {d : J →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s => Finsupp.single (π s) 1) p d) (a : J → R) (z : σ → R) :
    eval₂ e (fun s => a (π s) * z s) p = (d.prod fun j n => a j ^ n) * eval₂ e z p := by
  have k : ∀ m : σ →₀ ℕ, ((Finsupp.weight (fun s => Finsupp.single (π s) 1) m).prod
      fun j n => a j ^ n) = m.prod fun s n => a (π s) ^ n := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add, Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _), hf, hg,
        Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _]
    | single s n => simp [Finsupp.weight_single]
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← hp (mem_support_iff.1 hm), k, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

variable {R : Type} [CommRing R] {T Y : Scheme.{0}} {V : T.Opens} {P : Spec (.of R) ⟶ T}

noncomputable def abelianHeightsDef_758 (h : ⊤ ≤ P ⁻¹ᵁ V) : Γ(T, V) →+* R :=
  (P.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

theorem mvpoly_poly_eq_lem_994 (h : ⊤ ≤ P ⁻¹ᵁ V) (s : Γ(T, V)) : ev P V s = abelianHeightsDef_758 h s := dif_pos h

theorem combinatorics_graph_eq_of_zmod_lem_60 (h : ⊤ ≤ P ⁻¹ᵁ V) (f : T ⟶ Y) {U : Y.Opens} (k : V ≤ f ⁻¹ᵁ U) (s : Γ(Y, U)) :
    ev P V (f.appLE U V k s) = ev (P ≫ f) U s := by
  rw [ev, ev, dif_pos h, dif_pos (show ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from fun x hx => k (h hx)),
    ← Scheme.Hom.appLE_comp_appLE P f U V ⊤ k h]
  rfl

theorem scheme_eq_lem_162 {S : Type} [CommRing S] (e : S →+* R) (a : S) :
    ev (specMap e) ⊤ ((Scheme.ΓSpecIso (.of S)).inv a) = e a := by
  rw [ev, dif_pos (show ⊤ ≤ specMap e ⁻¹ᵁ ⊤ from le_top)]
  refine Eq.trans ?_ (congrArg e (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of S)) a))
  exact congrArg (fun f => f.hom ((Scheme.ΓSpecIso (.of S)).inv a))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom e))

theorem schemes_curves_iff_lem_182 {Ω : Type} [Field Ω] {P : Spec (.of Ω) ⟶ T} (h : ⊤ ≤ P ⁻¹ᵁ V) (s : Γ(T, V)) :
    ⊤ ≤ P ⁻¹ᵁ T.basicOpen s ↔ ev P V s ≠ 0 := by
  have := Scheme.basicOpen_appLE P ⊤ V h s
  rw [top_inf_eq] at this
  rw [← this, basicOpen_eq_of_affine', ev, dif_pos h]
  generalize (Scheme.ΓSpecIso (.of Ω)).hom (P.appLE V ⊤ h s) = a
  refine ⟨fun k e => ?_, fun k x _ e => x.2.ne_top (Ideal.eq_top_of_isUnit_mem _ e k.isUnit)⟩
  exact k (Set.mem_univ (IsLocalRing.closedPoint Ω)) (e ▸ Ideal.zero_mem _)

theorem MvpolyPolyStruct62 {L : Type} [Field L] {X : Over (Spec (.of L))} (c : SchemesCurvesNs6 X ι)
    (t : T ⟶ Spec (.of AlgebraicNumbers)) {J : Type} (f : J → (T ⟶ X.left)) (j : J → ι)
    (hV : ∀ a, V ≤ f a ⁻¹ᵁ c.U (j a)) (p : MvPolynomial (Σ _ : J, ι) AlgebraicNumbers) :
    ∃ s : Γ(T, V), ∀ (R : Type) [CommRing R] (e : AlgebraicNumbers →+* R) (P : Spec (.of R) ⟶ T),
      P ≫ t = specMap e → ⊤ ≤ P ⁻¹ᵁ V → ev P V s =
        eval₂ e (fun s => ev (P ≫ f s.1) (c.U (j s.1)) (c.t (j s.1) s.2)) p := by
  let k : AlgebraicNumbers →+* Γ(T, V) := ((Scheme.ΓSpecIso (.of AlgebraicNumbers)).inv ≫ t.appLE ⊤ V le_top).hom
  let z : (Σ _ : J, ι) → Γ(T, V) := fun s =>
    (f s.1).appLE (c.U (j s.1)) V (hV s.1) (c.t (j s.1) s.2)
  refine ⟨eval₂ k z p, fun R _ e P hP h => ?_⟩
  rw [mvpoly_poly_eq_lem_994 h, eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun a => (mvpoly_poly_eq_lem_994 h _).symm.trans ((combinatorics_graph_eq_of_zmod_lem_60 h t le_top _).trans ?_)
    rw [hP]
    exact scheme_eq_lem_162 e a
  · exact funext fun s => (mvpoly_poly_eq_lem_994 h _).symm.trans (combinatorics_graph_eq_of_zmod_lem_60 h _ _ _)

theorem abs_eq_lem_358 (t : T ⟶ Spec (.of AlgebraicNumbers)) [LocallyOfFiniteType t] :
    IsClosedSchemeExistsPred {P : Spec (.of AlgebraicNumbers) ⟶ T | P ≫ t = 𝟙 _} := fun C V hC hV h => by
  have : LocallyOfFiniteType (Over.mk t).hom := ‹_›
  obtain ⟨_, ⟨P, rfl⟩, k⟩ := ideal_mem_of_mvpoly_poly_lem (RingHom.id AlgebraicNumbers) (Over.mk t) C V hC hV h
  exact ⟨P.left, (Over.w P).trans (ArtinGaloisNs1956.scheme_eq_lem_82 AlgebraicNumbers), k⟩

theorem polynomial_rings_eq_zero_lem_8 (t : T ⟶ Spec (.of AlgebraicNumbers)) [LocallyOfFiniteType t] [IsReduced T] {s : Γ(T, V)}
    (h : ∀ P : Spec (.of AlgebraicNumbers) ⟶ T, P ≫ t = 𝟙 _ → ⊤ ≤ P ⁻¹ᵁ V → ev P V s = 0) : s = 0 := by
  refine eq_zero_of_basicOpen_eq_bot s (by_contra fun n => ?_)
  obtain ⟨P, h1, h2⟩ := abs_eq_lem_358 t Set.univ (T.basicOpen s) isClosed_univ (T.basicOpen s).2 (by
    rw [Set.univ_inter]
    exact (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 n)
  have k : ⊤ ≤ P ⁻¹ᵁ T.basicOpen s := fun x _ => (h2 ⟨x, rfl⟩).2
  have k' : ⊤ ≤ P ⁻¹ᵁ V := fun x hx => T.basicOpen_le s (k hx)
  exact (schemes_curves_iff_lem_182 k' s).1 k (h P h1 k')

end SchemesCurvesNs598

open SchemesCurvesNs598 ArtinGaloisNs1956

open scoped CategoryTheory.MonObj in
theorem SchemesCurvesNs598.schemes_curves_eq_of_mvpoly_poly_lem_20 {I : Type} [Finite I] (c : SchemesCurvesNs6 A.X I) {x : CoreArithmeticNs1034 A → I → AlgebraicNumbers} (hx : ∀ P, c.ArtinGaloisNs1958 P.artinGaloisDef_16 (x P))
    {p : MvPolynomial (Σ _ : Fin 3, I) AlgebraicNumbers} {d : Fin 3 →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s : Σ _ : Fin 3, I => Finsupp.single s.1 1) p d)
    (h : ∀ P Q, eval (fun s => x (![P, Q, P + Q] s.1) s.2) p = 0) (R : Type) [CommRing R]
    (e : AlgebraicNumbers →+* R) (P Q : ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers))) {y : Fin 3 → I → R}
    (hy : ∀ j, c.ArtinGaloisNs1958 (![P, Q, P + Q] j).artinGaloisDef_16 (y j)) : eval₂ e (fun s => y s.1 s.2) p = 0 := by
  let u : IsPolynomialRingsExistsPred102 A ⟶ Spec (.of AlgebraicNumbers) := pullback.snd _ _
  let t : pullback u u ⟶ Spec (.of AlgebraicNumbers) := pullback.fst u u ≫ u
  have : IsLocallyNoetherian (IsPolynomialRingsExistsPred102 A) := LocallyOfFiniteType.isLocallyNoetherian u
  have : IsIntegral (pullback u u) := inferInstance
  let a : Over.mk (t ≫ specMap (algebraMap K AlgebraicNumbers)) ⟶ A.X :=
    Over.homMk (pullback.fst u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition]; exact (Category.assoc _ _ _).symm))
  let b : Over.mk (t ≫ specMap (algebraMap K AlgebraicNumbers)) ⟶ A.X :=
    Over.homMk (pullback.snd u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ _) pullback.condition.symm))
  let f : Fin 3 → (pullback u u ⟶ A.X.left) := ![a.left, b.left, (a * b).left]
  have hf : ∀ {Ω : Type} [CommRing Ω] {e : AlgebraicNumbers →+* Ω} {i : K →+* Ω}
      (ha : e.comp (algebraMap K AlgebraicNumbers) = i) (s : Spec (.of Ω) ⟶ pullback u u)
      (hs : s ≫ t = specMap e) {P Q : ArtinGaloisNs1088 A i}, matrix_linear_mem_lem_1994 t ha s hs ≫ a = P.hom →
      matrix_linear_mem_lem_1994 t ha s hs ≫ b = Q.hom → ∀ j, s ≫ f j = (![P, Q, P + Q] j).artinGaloisDef_16 := by
    intro Ω _ e i ha s hs P Q h1 h2 j
    fin_cases j
    · exact congrArg CommaMorphism.left h1
    · exact congrArg CommaMorphism.left h2
    · have := MonObj.comp_mul (matrix_linear_mem_lem_1994 t ha s hs) a b
      rw [h1, h2] at this
      exact congrArg CommaMorphism.left this
  choose j mvpolyPolyDef_950 core_arithmetic_eq_lem_9840 prop_fld_68 using hy
  obtain ⟨z, hz⟩ := MvpolyPolyStruct62 (V := ⨅ i, f i ⁻¹ᵁ c.U (j i)) c t f j (fun i => iInf_le _ i) p
  have z0 : z = 0 := polynomial_rings_eq_zero_lem_8 t fun s hs hV => by
    have hs' : s ≫ t = specMap (RingHom.id AlgebraicNumbers) := hs.trans (scheme_eq_lem_82 AlgebraicNumbers).symm
    have k := hf (schemes_curves_eq_lem_1826 K) s hs' (P := schemesCurvesDef_6 _) (Q := schemesCurvesDef_6 _) rfl rfl
    generalize schemesCurvesDef_6 (matrix_linear_mem_lem_1994 t (schemes_curves_eq_lem_1826 K) s hs' ≫ a) = P' at k
    generalize schemesCurvesDef_6 (matrix_linear_mem_lem_1994 t (schemes_curves_eq_lem_1826 K) s hs' ≫ b) = Q' at k
    have m := fun i => SchemesCurvesNs6.ArtinGaloisNs1958.artin_galois_eq_lem_7100 c (hx (![P', Q', P' + Q'] i)) (j i)
    have n : ∀ i, IsUnit (x (![P', Q', P' + Q'] i) (j i)) := fun i => (m i).1.1 (by
      rw [← k]
      exact fun w hw => iInf_le (fun i => f i ⁻¹ᵁ c.U (j i)) i (hV hw))
    have := tensorLiouvilleDef_6 (RingHom.id AlgebraicNumbers) hp (fun i => x (![P', Q', P' + Q'] i) (j i))
      fun s' => ev (s ≫ f s'.1) (c.U (j s'.1)) (c.t (j s'.1) s'.2)
    simp only [k, ← fun i => (m i).2 (n i)] at this
    rw [hz _ _ s hs' hV]
    simp only [k]
    exact (mul_eq_zero.1 (this.symm.trans (h P' Q'))).resolve_left
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (n i).ne_zero)
  let s : Spec (.of R) ⟶ pullback u u := pullback.lift (coeffSumDef_2 e rfl P) (coeffSumDef_2 e rfl Q)
    ((schemes_curves_eq_lem_1148 _ _ _).trans (schemes_curves_eq_lem_1148 _ _ _).symm)
  have hs : s ≫ t = specMap e := (pullback.lift_fst_assoc _ _ _ _).trans (schemes_curves_eq_lem_1148 _ _ _)
  have k := hf rfl s hs (P := P) (Q := Q)
    (Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans (schemes_curves_eq_lem_216 _ _ _)))
    (Over.OverMorphism.ext ((pullback.lift_snd_assoc _ _ _ _).trans (schemes_curves_eq_lem_216 _ _ _)))
  have hV : ⊤ ≤ s ⁻¹ᵁ ⨅ i, f i ⁻¹ᵁ c.U (j i) := fun w hw => by
    have : ∀ i, s w ∈ f i ⁻¹ᵁ c.U (j i) := fun i => (k i ▸ mvpolyPolyDef_950 i) hw
    change s w ∈ ((⨅ i, f i ⁻¹ᵁ c.U (j i) : (pullback u u).Opens) : Set _)
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.2 this
  have v := hz R e s hs hV
  rw [z0, mvpoly_poly_eq_lem_994 hV, map_zero] at v
  simp only [k] at v
  rw [show (fun s : Σ _ : Fin 3, I => y s.1 s.2) = _ from funext fun s => prop_fld_68 s.1 s.2,
    tensorLiouvilleDef_6 e hp fun i => y i (j i), ← v, mul_zero]

theorem schemes_curves_eq_of_mvpoly_poly_lem_110 (c : SchemesCurvesNs6 A.X ι) {x : CoreArithmeticNs1034 A → ι → AlgebraicNumbers} (hx : ∀ P, c.ArtinGaloisNs1958 P.artinGaloisDef_16 (x P))
    {p : MvPolynomial (Σ _ : Fin 3, ι) AlgebraicNumbers} {d : Fin 3 →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1) p d)
    (h : ∀ P Q, eval (fun s => x (![P, Q, P + Q] s.1) s.2) p = 0) (R : Type) [CommRing R]
    (e : AlgebraicNumbers →+* R) (P Q : ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers))) {y : Fin 3 → ι → R}
    (hy : ∀ j, c.ArtinGaloisNs1958 (![P, Q, P + Q] j).artinGaloisDef_16 (y j)) : eval₂ e (fun s => y s.1 s.2) p = 0 :=
  schemes_curves_eq_of_mvpoly_poly_lem_20 c hx hp h R e P Q hy

end PolynomialRingsNs410
