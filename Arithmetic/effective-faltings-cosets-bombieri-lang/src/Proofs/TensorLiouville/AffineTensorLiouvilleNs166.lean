import Mathlib.Order.Filter.FilterProduct
import Proofs.SchemesCurves.AffineGaloisSchemesCurves170
import Proofs.SchemesCurves.AbelianVarietyPointsSchemesCurvesPoints
import Proofs.ArtinGalois.PlaceUltraNormLe822

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety.Affine

open Filter Algebra.TensorProduct
open scoped TensorProduct

def TensorLiouvilleNs166 (Φ : ∀ (p : ℕ) [Fact p.Prime], (artinGaloisDef_782 →+* PadicAlgCl p) → Prop) : Prop :=
  ∀ᶠ m in atTop, ∀ (p : ℕ) [Fact p.Prime], m < p → ∀ e, Φ p e

variable {Φ Ψ : ∀ (p : ℕ) [Fact p.Prime], (artinGaloisDef_782 →+* PadicAlgCl p) → Prop}

theorem TensorLiouvilleNs166.mono (h : TensorLiouvilleNs166 Φ) (k : ∀ p [Fact p.Prime] e, Φ p e → Ψ p e) :
    TensorLiouvilleNs166 Ψ :=
  Eventually.mono h fun _ h p _ hp e => k p e (h p hp e)

theorem TensorLiouvilleNs166.core_arithmetic_eq_lem_264 (h : TensorLiouvilleNs166 Φ) (k : TensorLiouvilleNs166 Ψ) :
    TensorLiouvilleNs166 fun p _ e => Φ p e ∧ Ψ p e :=
  (Eventually.and h k).mono fun _ h p _ hp e => ⟨h.1 p hp e, h.2 p hp e⟩

theorem TensorLiouvilleNs166.core_arithmetic_eq_lem_180 (k : ∀ p [Fact p.Prime] e, Ψ p e) : TensorLiouvilleNs166 Ψ :=
  Filter.Eventually.of_forall fun _ p _ _ e => k p e

theorem TensorLiouvilleNs166.tensor_liouville_eq_of_prime_lem_4 {J : Type} [Finite J] {Φ : J → ∀ (p : ℕ) [Fact p.Prime],
    (artinGaloisDef_782 →+* PadicAlgCl p) → Prop}
    (h : ∀ j, TensorLiouvilleNs166 (Φ j)) : TensorLiouvilleNs166 fun p _ e => ∀ j, Φ j p e :=
  (eventually_all.2 h).mono fun _ h p _ hp e j => h j p hp e

variable {M : artinGaloisDef_1604} [NumberField M]

theorem norm_le_lem_578 (z : M) :
    TensorLiouvilleNs166 fun _ _ e => ‖e (algebraMap M artinGaloisDef_782 z)‖ ≤ 1 :=
  (norm_le_of_prime_lem_96 z).mono fun _ h p _ hp e =>
    h p hp (e.comp (algebraMap M artinGaloisDef_782))

variable {R : Type} [CommRing R] [Algebra M R] {n : ℕ} (x : Fin n → R)

structure TensorLiouvilleNs152 {p : ℕ} [Fact p.Prime] (e : artinGaloisDef_782 →+* PadicAlgCl p) (r : ℝ)
    (w w' : R →ₐ[M] artinGaloisDef_782) :
    Prop where
  left : ∀ l, ‖e (w (x l))‖ ≤ 1
  right : ∀ l, ‖e (w' (x l))‖ ≤ 1
  sub : ∀ l, ‖e (w (x l)) - e (w' (x l))‖ ≤ r

section
variable {x} {p : ℕ} [Fact p.Prime] {e : artinGaloisDef_782 →+* PadicAlgCl p} {r : ℝ}
    {w w' w'' : R →ₐ[M] artinGaloisDef_782}

omit [NumberField M] in
theorem TensorLiouvilleNs152.symm (h : TensorLiouvilleNs152 x e r w w') : TensorLiouvilleNs152 x e r w' w :=
  ⟨h.right, h.left, fun l => (norm_sub_rev _ _).trans_le (h.sub l)⟩

omit [NumberField M] in
theorem TensorLiouvilleNs152.trans (h : TensorLiouvilleNs152 x e r w w')
    (k : TensorLiouvilleNs152 x e r w' w'') : TensorLiouvilleNs152 x e r w w'' :=
  ⟨h.left, k.right, fun l => by simpa using Place.norm_le_lem_836 (h.sub l) (k.sub l)⟩

omit [NumberField M] in
theorem TensorLiouvilleNs152.core_arithmetic_eq_lem_114 (h : TensorLiouvilleNs152 x e r w w') (hr : 0 ≤ r) :
    TensorLiouvilleNs152 x e r w w :=
  ⟨h.left, h.left, fun l => by simpa using hr⟩

theorem norm_le_lem_168 {a b : PadicAlgCl p} {s t : ℝ} (h : ‖a‖ ≤ s) (k : ‖b‖ ≤ t) :
    ‖a * b‖ ≤ s * t :=
  (norm_mul _ _).trans_le (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))

theorem norm_le_lem_968 {a a' b b' : PadicAlgCl p} (h1 : ‖a‖ ≤ 1) (h2 : ‖b'‖ ≤ 1)
    (h3 : ‖a - a'‖ ≤ r)
    (h4 : ‖b - b'‖ ≤ r) : ‖a * b - a' * b'‖ ≤ r := by
  rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by ring]
  exact Place.norm_le_lem_836 (by simpa using norm_le_lem_168 h1 h4) (by
    simpa using norm_le_lem_168 h3 h2)

end

theorem norm_le_lem_744 (hx : Algebra.adjoin M (Set.range x) = ⊤) (a : R) :
    TensorLiouvilleNs166 fun _ _ e =>
    ∀ r, 0 ≤ r → ∀ w w' : R →ₐ[M] artinGaloisDef_782, TensorLiouvilleNs152 x e r w w' →
      ‖e (w a)‖ ≤ 1 ∧ ‖e (w a) - e (w' a)‖ ≤ r := by
  have ha : a ∈ Algebra.adjoin M (Set.range x) := hx ▸ trivial
  induction ha using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨l, rfl⟩ := h
    exact .core_arithmetic_eq_lem_180 fun _ _ _ _ _ _ _ h => ⟨h.left l, h.sub l⟩
  | algebraMap c =>
    exact (norm_le_lem_578 c).mono fun _ _ _ h r hr w w' _ => by simpa [hr] using h
  | add a b _ _ ha hb =>
    refine (ha.core_arithmetic_eq_lem_264 hb).mono fun _ _ _ h r hr w w' k => ?_
    simp only [map_add]
    exact ⟨Place.norm_le_lem_836 (h.1 r hr w w' k).1 (h.2 r hr w w' k).1, by
      rw [add_sub_add_comm]
      exact Place.norm_le_lem_836 (h.1 r hr w w' k).2 (h.2 r hr w w' k).2⟩
  | mul a b _ _ ha hb =>
    refine (ha.core_arithmetic_eq_lem_264 hb).mono fun _ _ _ h r hr w w' k => ?_
    simp only [map_mul]
    exact ⟨by simpa using norm_le_lem_168 (h.1 r hr w w' k).1 (h.2 r hr w w' k).1,
      norm_le_lem_968 (h.1 r hr w w' k).1 (h.2 r hr w' w k.symm).1 (h.1 r hr w w' k).2
        (h.2 r hr w w' k).2⟩

theorem norm_le_lem_1062 (hx : Algebra.adjoin M (Set.range x) = ⊤)
    (s : R ⊗[M] R) : TensorLiouvilleNs166 fun _ _ e =>
    ∀ r, 0 ≤ r → ∀ u u' w w' : R →ₐ[M] artinGaloisDef_782, TensorLiouvilleNs152 x e r u u' →
      TensorLiouvilleNs152 x e r w w' →
      ‖e (productMap u w s)‖ ≤ 1 ∧ ‖e (productMap u w s) - e (productMap u' w' s)‖ ≤ r ∧
      ‖e (productMap u w s) - e (productMap u' w s) -
        (e (productMap u w' s) - e (productMap u' w' s))‖ ≤ r * r := by
  induction s using TensorProduct.induction_on with
  | zero => exact .core_arithmetic_eq_lem_180 fun _ _ _ r hr _ _ _ _ _ _ => by simp [hr, mul_nonneg]
  | tmul a b =>
    refine ((norm_le_lem_744 x hx a).core_arithmetic_eq_lem_264
      (norm_le_lem_744 x hx b)).mono fun _ _ e h r hr u u' w w' k k' => ?_
    simp only [productMap_apply_tmul, map_mul]
    refine ⟨by simpa using norm_le_lem_168 (h.1 r hr _ _ k).1 (h.2 r hr _ _ k').1,
      norm_le_lem_968 (h.1 r hr _ _ k).1 (h.2 r hr _ _ k'.symm).1 (h.1 r hr _ _ k).2
        (h.2 r hr _ _ k').2, ?_⟩
    convert norm_le_lem_168 (h.1 r hr _ _ k).2 (h.2 r hr _ _ k').2 using 2
    ring
  | add a b ha hb =>
    refine (ha.core_arithmetic_eq_lem_264 hb).mono fun _ _ _ h r hr u u' w w' k k' => ?_
    obtain ⟨a1, a2, a3⟩ := h.1 r hr _ _ _ _ k k'
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := h.2 r hr _ _ _ _ k k'
    simp only [map_add]
    refine ⟨Place.norm_le_lem_836 a1 mvpoly_poly_eq_lem_1986, ?_, ?_⟩
    · convert Place.norm_le_lem_836 a2 polynomial_rings_eq_lem_4406 using 2
      ring
    · convert Place.norm_le_lem_836 a3 polynomial_rings_eq_lem_3516 using 2
      ring

end ExplicitBounds.AbelianVariety.Affine

end

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety.Affine

open CategoryTheory AlgebraicGeometry MonObj Filter Algebra.TensorProduct
open scoped TensorProduct
variable {M : artinGaloisDef_1604} {A : SchemesCurvesPointsNs M} (C : SchemesCurvesStruct256 A.X.hom)

def PolynomialRingsRepresentsNs (P : A.PointBounds (algebraMap M artinGaloisDef_782)) (w : C.R →ₐ[M] artinGaloisDef_782) : Prop :=
  P.left = schemesCurvesDef_170 (w : C.R →+* artinGaloisDef_782) ≫ C.ι

variable {C} {P P' : A.PointBounds (algebraMap M artinGaloisDef_782)} {w w' : C.R →ₐ[M] artinGaloisDef_782}

theorem tensor_liouville_exists_lem_76 {z : C.R →+* artinGaloisDef_782} (h : P.left = schemesCurvesDef_170 z ≫ C.ι) :
    ∃ w, PolynomialRingsRepresentsNs C P w ∧ ∀ a, w a = z a := by
  have h1 : schemesCurvesDef_170 (z.comp (algebraMap M C.R)) = schemesCurvesDef_170 (algebraMap M artinGaloisDef_782) := by
    rw [schemes_curves_eq_lem_3210, ← C.comp, ← Category.assoc, ← h]
    exact Over.w P
  exact ⟨⟨z, RingHom.congr_fun (schemes_curves_exists_lem_180 h1)⟩, h, fun _ => rfl⟩

theorem PolynomialRingsRepresentsNs.convex_measure_mem_lem_14 (h : PolynomialRingsRepresentsNs C P w) (h' : PolynomialRingsRepresentsNs C P w') : w = w' :=
  AlgHom.coe_ringHom_injective (schemes_curves_eq_lem_3716 C.ι (h.symm.trans h'))

theorem PolynomialRingsRepresentsNs.matrix_linear_eq_lem_9638 (h : PolynomialRingsRepresentsNs C P w) (h' : PolynomialRingsRepresentsNs C P' w') (e : ∀ l,
    w (C.x l) = w' (C.x l)) : P = P' := by
  obtain rfl : w = w' := AlgHom.ext_of_adjoin_eq_top C.gen (by rintro _ ⟨l, rfl⟩; exact e l)
  exact Over.OverMorphism.ext (h.trans h'.symm)

theorem PolynomialRingsRepresentsNs.tensor_liouville_exists_lem_70 (h : PolynomialRingsRepresentsNs C P w)
    (ψ : artinGaloisDef_994 (Set.range (algebraMap M artinGaloisDef_782))) :
    ∃ w', PolynomialRingsRepresentsNs C (schemesCurvesDef_260 A ψ P) w' ∧ ∀ a, w' a = ψ.1 (w a) :=
  tensor_liouville_exists_lem_76 (P := schemesCurvesDef_260 A ψ P) (z := (ψ.1 : artinGaloisDef_782 →+* artinGaloisDef_782).comp
    (w : C.R →+* artinGaloisDef_782)) (by
    rw [schemes_curves_eq_lem_3210, Category.assoc, ← show P.left = _ from h]
    rfl)

theorem tensor_liouville_exists_lem_106 {J : Type} (C : J → SchemesCurvesStruct256 A.X.hom) (h : ∀ y, ∃ j,
    y ∈ Set.range (C j).ι) :
    ∃ (j : J) (ε : (C j).R →+* M), η[A.X].left = schemesCurvesDef_170 ε ≫ (C j).ι := by
  obtain ⟨j, hj⟩ := h (η[A.X].left (IsLocalRing.closedPoint M))
  exact ⟨j, schemes_curves_eq_lem_2188 (C j).ι _ hj⟩

theorem tensor_liouville_exists_lem_86 (C C₀ : SchemesCurvesStruct256 A.X.hom) {ε : C₀.R →+* M}
    (hε : η[A.X].left = schemesCurvesDef_170 ε ≫ C₀.ι) :
    ∃ (f : C.R ⊗[M] C.R) (g : C₀.R → C.R ⊗[M] C.R) (k : C₀.R → ℕ),
      (∀ w : C.R →ₐ[M] artinGaloisDef_782, productMap w w f = 1) ∧ ∀ P P' w w', PolynomialRingsRepresentsNs C P w →
        PolynomialRingsRepresentsNs C P' w' →
        productMap w w' f ≠ 0 → ∃ u, PolynomialRingsRepresentsNs C₀ (P / P') u ∧
          ∀ a, u a * productMap w w' (f ^ k a) = productMap w w' (g a) := by
  let pt : ∀ {S : Type} [CommRing S] [Algebra M S], (C.R →ₐ[M] S) →
      (Over.mk (schemesCurvesDef_170 (algebraMap M S)) ⟶ A.X) := fun φ =>
    Over.homMk (schemesCurvesDef_170 φ.toRingHom ≫ C.ι) (by
      rw [Category.assoc, C.comp, ← schemes_curves_eq_lem_3210]
      exact congrArg schemesCurvesDef_170 φ.comp_algebraMap)
  let tr : ∀ {S T : Type} [CommRing S] [Algebra M S] [CommRing T] [Algebra M T], (S →ₐ[M] T) →
      (Over.mk (schemesCurvesDef_170 (algebraMap M T)) ⟶ Over.mk (schemesCurvesDef_170 (algebraMap M S))) := fun φ =>
    Over.homMk (schemesCurvesDef_170 φ.toRingHom) ((schemes_curves_eq_lem_3210 _ _).symm.trans
      (congrArg schemesCurvesDef_170 φ.comp_algebraMap))
  have e1 : ∀ {T : Type} [CommRing T] [Algebra M T] (φ : C.R ⊗[M] C.R →ₐ[M] T),
      schemesCurvesDef_170 φ.toRingHom ≫ (pt (S := C.R ⊗[M] C.R) includeLeft / pt includeRight).left =
        (pt (φ.comp includeLeft) / pt (φ.comp includeRight)).left := fun φ => by
    have k : ∀ ρ : C.R →ₐ[M] C.R ⊗[M] C.R, tr φ ≫ pt ρ = pt (φ.comp ρ) := fun ρ =>
      Over.OverMorphism.ext ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ C.ι) (schemes_curves_eq_lem_3210 ρ.toRingHom φ.toRingHom).symm))
    rw [← k, ← k, ← GrpObj.comp_div]
    rfl
  generalize (pt (S := C.R ⊗[M] C.R) includeLeft / pt includeRight).left = d at e1
  obtain ⟨f, h1, h2⟩ := ideal_prime_mem_of_surj_lem (T := C.R) («μ» :=
    (lmul' M (S := C.R)).toRingHom)
    (fun a => ⟨a ⊗ₜ 1, by simp⟩) (C₀.ι.isOpenEmbedding.isOpen_range.preimage d.continuous)
    fun q => by
      have := e1 (lmul' M)
      rw [lmul'_comp_includeLeft, lmul'_comp_includeRight, div_self', Hom.one_def, Over.comp_left,
        hε, ← Category.assoc] at this
      exact ⟨_, (congrArg (· q) this).symm⟩
  obtain ⟨g, k, h3⟩ := schemes_curves_eq_of_ideal_prime_lem_8 C₀.ι d f h2
  refine ⟨f, g, k, fun w => ?_, fun P P' w w' hw hw' h0 => ?_⟩
  · have : productMap w w = w.comp (lmul' M) := by ext <;> simp
    rw [this]
    exact (congrArg w h1).trans (map_one w)
  · obtain ⟨z, h4, h5⟩ := h3 artinGaloisDef_782 (productMap w w').toRingHom h0
    rw [e1, productMap_left, productMap_right, show pt w = P from Over.OverMorphism.ext hw.symm,
      show pt w' = P' from Over.OverMorphism.ext hw'.symm] at h4
    obtain ⟨u, core_arithmetic_eq_lem_23628, h7⟩ := tensor_liouville_exists_lem_76 h4
    exact ⟨u, core_arithmetic_eq_lem_23628, fun a => by rw [h7, map_pow]; exact h5 a⟩

theorem tensor_liouville_exists_lem_16 {C₀ : SchemesCurvesStruct256 A.X.hom} {ε : C₀.R →+* M}
    (hε : η[A.X].left = schemesCurvesDef_170 ε ≫ C₀.ι) :
    ∃ o, PolynomialRingsRepresentsNs C₀ 1 o ∧ ∀ a, o a = algebraMap M artinGaloisDef_782 (ε a) :=
  tensor_liouville_exists_lem_76 (P := 1) (C := C₀) (z := (algebraMap M artinGaloisDef_782).comp ε) (by
    rw [schemes_curves_eq_lem_3210, Category.assoc, ← hε]
    rfl)

variable [NumberField M]

theorem norm_exists_lem_152 {J : Type} [Finite J] (C : J → SchemesCurvesStruct256 A.X.hom)
    (h : ∀ y, ∃ j, y ∈ Set.range (C j).ι) :
      TensorLiouvilleNs166 fun _ _ e => ∀ P : A.PointBounds (algebraMap M artinGaloisDef_782),
      ∃ j w, PolynomialRingsRepresentsNs (C j) P w ∧ ∀ l, ‖e (w ((C j).x l))‖ ≤ 1 := by
  by_contra H
  simp only [TensorLiouvilleNs166, eventually_atTop, not_exists, not_forall] at H
  choose m hm p hp hmp e P hP using H
  choose i hi using fun n => h ((P n).left (IsLocalRing.closedPoint artinGaloisDef_782))
  obtain ⟨i₀, h0⟩ : ∃ i₀, ∀ᶠ n in hyperfilter ℕ, i n = i₀ := by
    simpa [Filter.Eventually] using (Ultrafilter.finite_biUnion_mem_iff (f := hyperfilter ℕ)
      (is := Set.univ)
      (s := fun j => {n | i n = j}) Set.finite_univ).1 (univ_mem' fun n => by simp)
  obtain ⟨n₀, hn₀⟩ := h0.exists
  have h1 : ∀ n, ∃ w : (C i₀).R →ₐ[M] artinGaloisDef_782, i n = i₀ → PolynomialRingsRepresentsNs (C i₀) (P n) w :=
    fun n => by
    by_cases k : i n = i₀
    · obtain ⟨z, hz⟩ := schemes_curves_eq_lem_2188 (C i₀).ι (P n).left (k ▸ hi n)
      exact (tensor_liouville_exists_lem_76 hz).imp fun w hw _ => hw.1
    · obtain ⟨z, hz⟩ := schemes_curves_eq_lem_2188 (C i₀).ι (P n₀).left (hn₀ ▸ hi n₀)
      exact (tensor_liouville_exists_lem_76 hz).imp fun w _ k' => (k k').elim
  choose w hw using h1
  let z : (C i₀).R →+* Germ (hyperfilter ℕ : Filter ℕ) artinGaloisDef_782 :=
    (Germ.coeRingHom _).comp (RingHom.pi fun n => (w n : (C i₀).R →+* artinGaloisDef_782))
  have hz : ∀ a, z a = ((fun n => w n a : ℕ → artinGaloisDef_782) : Germ _ artinGaloisDef_782) := fun _ => rfl
  let O : ValuationSubring (Germ (hyperfilter ℕ : Filter ℕ) artinGaloisDef_782) :=
    { carrier := {y | ∃ v : ℕ → artinGaloisDef_782, (v : Germ _ artinGaloisDef_782) = y ∧ ∀ᶠ n in hyperfilter ℕ,
      ‖e n (v n)‖ ≤ 1}
      one_mem' := ⟨1, rfl, .of_forall fun n => by simp⟩
      zero_mem' := ⟨0, rfl, .of_forall fun n => by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a * b, rfl, (ha.and hb).mono fun n k => by simpa using norm_le_lem_168 k.1 k.2⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a + b, rfl, (ha.and hb).mono fun n k => by
          simpa using Place.norm_le_lem_836 k.1 k.2⟩
      neg_mem' := by
        rintro _ ⟨a, rfl, ha⟩
        exact ⟨-a, rfl, ha.mono fun n k => by simpa using k⟩
      mem_or_inv_mem' := fun y => by
        induction y using Germ.inductionOn with | h a => ?_
        refine (Ultrafilter.em (hyperfilter ℕ) fun n => ‖e n (a n)‖ ≤ 1).imp
          (fun k => ⟨a, rfl, k⟩) fun k => ⟨a⁻¹, rfl, k.mono fun n k => ?_⟩
        simpa using inv_le_one_of_one_le₀ (not_le.1 k).le }
  have h2 : ∀ c : M, (z.comp (algebraMap M _)) c ∈ O := fun c => by
    refine ⟨_, (hz _).symm, ?_⟩
    obtain ⟨b, hb⟩ := eventually_atTop.1 (norm_le_lem_578 c)
    refine ((eventually_ge_atTop b).filter_mono Nat.hyperfilter_le_atTop).mono fun n hn => ?_
    rw [AlgHom.commutes]
    exact hb _ (hn.trans (hm n)) _ (hmp n) _
  obtain ⟨Q, hQ⟩ :=
    schemes_curves_eq_lem_3236 A.X.hom O ((z.comp (algebraMap M _)).codRestrict O h2)
    (schemesCurvesDef_170 z ≫ (C i₀).ι) (by rw [Category.assoc, (C i₀).comp, ← schemes_curves_eq_lem_3210]; rfl)
  obtain ⟨j, hj⟩ := h (Q (IsLocalRing.closedPoint O))
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := schemes_curves_eq_lem_2188 (C j).ι Q hj
  rw [core_arithmetic_eq_lem_15176, ← Category.assoc, ← schemes_curves_eq_lem_3210] at hQ
  obtain ⟨f, h3, h4⟩ := ideal_prime_mem_lem_14
    ((C j).ι.isOpenEmbedding.isOpen_range.preimage (C i₀).ι.continuous)
    (q := PrimeSpectrum.comap z (IsLocalRing.closedPoint _))
    ⟨_, (congrArg (· (IsLocalRing.closedPoint _)) hQ).symm⟩
  obtain ⟨g, k, h5⟩ := schemes_curves_eq_of_ideal_prime_lem_8 (C j).ι (C i₀).ι f h4
  have core_arithmetic_eq_lem_23628 : z f ≠ 0 := fun k => h3 (by
    change z f ∈ IsLocalRing.maximalIdeal _
    rw [k]
    exact zero_mem _)
  obtain ⟨v', h7, h_dvd_hyp_98⟩ := h5 _ z core_arithmetic_eq_lem_23628
  obtain rfl := schemes_curves_eq_lem_3716 _ (hQ.symm.trans h7)
  choose y core_arithmetic_le_lem_1694 y2 using fun l => (v ((C j).x l)).2
  have h_eq_hyp_32 : ∀ l, ∀ᶠ n in hyperfilter ℕ, y l n * w n f ^ k ((C j).x l) = w n (g ((C j).x l)) :=
    fun l => Germ.coe_eq.1 ((congrArg (· * z f ^ k ((C j).x l)) (core_arithmetic_le_lem_1694 l)).trans (h_dvd_hyp_98 ((C j).x l)))
  have h_step_hyp_48100 : ∀ᶠ n in hyperfilter ℕ, w n f ≠ 0 :=
    Ultrafilter.eventually_not.2 fun k => core_arithmetic_eq_lem_23628 (Germ.coe_eq.2 k)
  obtain ⟨n, ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ :=
    ((h0.and h_step_hyp_48100).and ((eventually_all.2 h_eq_hyp_32).and (eventually_all.2 y2))).exists
  obtain ⟨u, linear_recurrence_eq_lem_372, core_arithmetic_le_of_matrix_zmod_lem⟩ := h5 artinGaloisDef_782 (w n : (C i₀).R →+* artinGaloisDef_782) linear_recurrence_eq_lem_500
  obtain ⟨u', core_arithmetic_eq_lem_21820, core_arithmetic_eq_lem_17608⟩ := tensor_liouville_exists_lem_76 ((hw n linear_recurrence_eq_lem_486).trans linear_recurrence_eq_lem_372)
  refine hP n j u' ⟨core_arithmetic_eq_lem_21820, fun l => ?_⟩
  rw [core_arithmetic_eq_lem_17608, mul_right_cancel₀ (pow_ne_zero _ linear_recurrence_eq_lem_500) ((core_arithmetic_le_of_matrix_zmod_lem _).trans (linear_recurrence_eq_lem_320 l).symm)]
  exact linear_recurrence_eq_lem_844 l

end ExplicitBounds.AbelianVariety.Affine

end

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety.Affine

open CategoryTheory AlgebraicGeometry MonObj Filter Algebra.TensorProduct
open scoped TensorProduct
variable {M : artinGaloisDef_1604} [NumberField M] {A : SchemesCurvesPointsNs M} (C : SchemesCurvesStruct256 A.X.hom)
    {C₀ : SchemesCurvesStruct256 A.X.hom} {ε : C₀.R →+* M}
  (hε : η[A.X].left = schemesCurvesDef_170 ε ≫ C₀.ι) {o : C₀.R →ₐ[M] artinGaloisDef_782} (h1 : PolynomialRingsRepresentsNs C₀ 1 o)
  (h2 : ∀ a, o a = algebraMap M artinGaloisDef_782 (ε a))
include hε h2

theorem norm_exists_lem_234 :
    ∃ F H : Fin C₀.n → C.R ⊗[M] C.R, TensorLiouvilleNs166 fun _ _ e => ∀ r, 0 ≤ r → r < 1 →
    ∀ P P' w w', PolynomialRingsRepresentsNs C P w → PolynomialRingsRepresentsNs C P' w' → TensorLiouvilleNs152 C.x e r w w' → ∃ u,
      PolynomialRingsRepresentsNs C₀ (P / P') u ∧ ∀ l,
      ‖e (productMap w w' (F l)) - 1‖ ≤ r ∧ (e (u (C₀.x l)) - e (o (C₀.x l))) *
        e (productMap w w' (F l)) = e (productMap w w' (H l)) := by
  obtain ⟨f, g, k, h3, h4⟩ := tensor_liouville_exists_lem_86 C C₀ hε
  refine ⟨fun l => f ^ k (C₀.x l),
    fun l => g (C₀.x l) - algebraMap M _ (ε (C₀.x l)) * f ^ k (C₀.x l),
    ((norm_le_lem_1062 C.x C.gen f).core_arithmetic_eq_lem_264
      (TensorLiouvilleNs166.tensor_liouville_eq_of_prime_lem_4 fun l =>
      norm_le_lem_1062 C.x C.gen (f ^ k (C₀.x l)))).mono
      fun p _ e h r abelianHeightsDef_526 r1 P P' w w' linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 => ?_⟩
  have h5 := (h.1 r abelianHeightsDef_526 _ _ _ _ (linear_recurrence_eq_lem_320.core_arithmetic_eq_lem_114 abelianHeightsDef_526) linear_recurrence_eq_lem_320.symm).2.1
  obtain ⟨u, core_arithmetic_eq_lem_23628, h7⟩ := h4 P P' w w' linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 fun h0 => by
    rw [h0, h3, map_zero, map_one, zero_sub, norm_neg, norm_one] at h5
    exact h5.not_gt r1
  refine ⟨u, core_arithmetic_eq_lem_23628, fun l => ⟨?_, ?_⟩⟩
  · have := (h.2 l r abelianHeightsDef_526 _ _ _ _ (linear_recurrence_eq_lem_320.core_arithmetic_eq_lem_114 abelianHeightsDef_526) linear_recurrence_eq_lem_320.symm).2.1
    rwa [map_pow (productMap w w), h3, one_pow, map_one] at this
  · rw [map_sub, map_mul, AlgHom.commutes, ← h2, ← h7, ← map_sub, ← map_mul, sub_mul]

include h1

theorem tensor_liouville_exists_lem_50 : TensorLiouvilleNs166 fun _ _ e => ∀ r, 0 ≤ r → r < 1 →
    ∀ P P' w w', PolynomialRingsRepresentsNs C P w → PolynomialRingsRepresentsNs C P' w' →
    TensorLiouvilleNs152 C.x e r w w' → ∃ u, PolynomialRingsRepresentsNs C₀ (P / P') u ∧
      TensorLiouvilleNs152 C₀.x e r u o := by
  obtain ⟨F, H, h3⟩ := norm_exists_lem_234 C hε h2
  refine (h3.core_arithmetic_eq_lem_264 ((TensorLiouvilleNs166.tensor_liouville_eq_of_prime_lem_4 fun l =>
    norm_le_lem_1062 C.x C.gen (H l)).core_arithmetic_eq_lem_264
    (TensorLiouvilleNs166.tensor_liouville_eq_of_prime_lem_4 fun l =>
      norm_le_lem_578 (ε (C₀.x l))))).mono fun p _ e h r abelianHeightsDef_526 r1 P P' w w' linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 =>
        ?_
  obtain ⟨u, h4, h5⟩ := h.1 r abelianHeightsDef_526 r1 P P' w w' linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320
  obtain ⟨u', core_arithmetic_eq_lem_23628, h7⟩ := h.1 r abelianHeightsDef_526 r1 P P w w linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_486 (linear_recurrence_eq_lem_320.core_arithmetic_eq_lem_114 abelianHeightsDef_526)
  obtain rfl := h1.convex_measure_mem_lem_14 (div_self' P ▸ core_arithmetic_eq_lem_23628)
  have h_dvd_hyp_98 : ∀ l, ‖e (u (C₀.x l)) - e (o (C₀.x l))‖ ≤ r := fun l => by
    have linear_recurrence_eq_lem_844 := (h.2.1 l r abelianHeightsDef_526 _ _ _ _ (linear_recurrence_eq_lem_320.core_arithmetic_eq_lem_114 abelianHeightsDef_526) linear_recurrence_eq_lem_320.symm).2.1
    have linear_recurrence_eq_lem_372 : ‖e (productMap w w' (F l))‖ = 1 := by
      rw [Place.norm_sum_le_lem_116 (a := (1 : PadicAlgCl p))
        (by rw [norm_sub_rev, norm_one]; exact (h5 l).1.trans_lt r1), norm_one]
    rwa [← (h7 l).2, sub_self, zero_mul, sub_zero, ← (h5 l).2, norm_mul, linear_recurrence_eq_lem_372,
      _root_.mul_one] at linear_recurrence_eq_lem_844
  have h_eq_hyp_32 : ∀ l, ‖e (o (C₀.x l))‖ ≤ 1 := fun l => (h2 _).symm ▸ h.2.2 l
  exact ⟨u, h4, fun l => by
    simpa using Place.norm_le_lem_836 ((h_dvd_hyp_98 l).trans r1.le) (h_eq_hyp_32 l), h_eq_hyp_32, h_dvd_hyp_98⟩

omit C in
theorem norm_le_lem_682 : TensorLiouvilleNs166 fun _ _ e => ∀ r, 0 ≤ r → r < 1 →
    ∀ P P' w w' u, PolynomialRingsRepresentsNs C₀ P w →
    PolynomialRingsRepresentsNs C₀ P' w' → PolynomialRingsRepresentsNs C₀ (P / P') u → TensorLiouvilleNs152 C₀.x e r w o →
      TensorLiouvilleNs152 C₀.x e r w' o →
    TensorLiouvilleNs152 C₀.x e r u o → ∀ l, ‖e (u (C₀.x l)) - e (o (C₀.x l)) -
      (e (w (C₀.x l)) - e (w' (C₀.x l)))‖ ≤ r * r := by
  obtain ⟨F, H, h3⟩ := norm_exists_lem_234 C₀ hε h2
  refine (h3.core_arithmetic_eq_lem_264 (TensorLiouvilleNs166.tensor_liouville_eq_of_prime_lem_4 fun l =>
    norm_le_lem_1062 C₀.x C₀.gen (H l))).mono
    fun p _ e h r abelianHeightsDef_526 r1 P P' w w' u linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372 core_arithmetic_le_of_matrix_zmod_lem l => ?_
  obtain ⟨_, a1, a2⟩ := h.1 r abelianHeightsDef_526 r1 P P' w w' linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 (linear_recurrence_eq_lem_844.trans linear_recurrence_eq_lem_372.symm)
  obtain ⟨_, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := h.1 r abelianHeightsDef_526 r1 P 1 w o linear_recurrence_eq_lem_486 h1 linear_recurrence_eq_lem_844
  obtain ⟨_, c1, c2⟩ := h.1 r abelianHeightsDef_526 r1 P' 1 w' o linear_recurrence_eq_lem_500 h1 linear_recurrence_eq_lem_372
  obtain ⟨_, d1, d2⟩ := h.1 r abelianHeightsDef_526 r1 P' P' w' w' linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_500 (linear_recurrence_eq_lem_372.core_arithmetic_eq_lem_114 abelianHeightsDef_526)
  obtain rfl := linear_recurrence_eq_lem_320.convex_measure_mem_lem_14 a1
  obtain rfl := linear_recurrence_eq_lem_486.convex_measure_mem_lem_14 (div_one P ▸ mvpoly_poly_eq_lem_1986)
  obtain rfl := linear_recurrence_eq_lem_500.convex_measure_mem_lem_14 (div_one P' ▸ c1)
  obtain rfl := h1.convex_measure_mem_lem_14 (div_self' P' ▸ d1)
  have s1 := (h.2 l r abelianHeightsDef_526 _ _ _ _ linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372).2.2
  have s2 := (h.2 l r abelianHeightsDef_526 _ _ _ _ linear_recurrence_eq_lem_372 linear_recurrence_eq_lem_372).2.2
  convert Place.norm_le_lem_190 (Place.norm_le_lem_836 (Place.norm_le_lem_190
    (Place.norm_le_lem_190 s1 s2) (norm_le_lem_168 (core_arithmetic_le_of_matrix_zmod_lem.sub l) (a2 l).1))
    (norm_le_lem_168 (linear_recurrence_eq_lem_844.sub l) (polynomial_rings_eq_lem_4406 l).1)) (norm_le_lem_168 (linear_recurrence_eq_lem_372.sub l) (c2 l).1) using 2
  linear_combination (a2 l).2 - (polynomial_rings_eq_lem_4406 l).2 + (c2 l).2 - (d2 l).2

omit C in
theorem coprime_eq_lem_30 :
    TensorLiouvilleNs166 fun p _ e => ∀ Q u, PolynomialRingsRepresentsNs C₀ Q u → ∀ r < 1,
    TensorLiouvilleNs152 C₀.x e r u o →
    ∀ N : ℕ, N.Coprime p → Q ^ N = 1 → Q = 1 := by
  refine ((tensor_liouville_exists_lem_50 C₀ hε h1 h2).core_arithmetic_eq_lem_264
    (norm_le_lem_682 hε h1 h2)).mono
    fun p hp e h Q u linear_recurrence_eq_lem_486 r₀ r1 linear_recurrence_eq_lem_500 N hN hQ => ?_
  obtain ⟨r, hr⟩ : ∃ r, r = ‖fun l => e (u (C₀.x l)) - e (o (C₀.x l))‖ := ⟨_, rfl⟩
  have abelianHeightsDef_526 : 0 ≤ r := hr ▸ norm_nonneg _
  have r2 : r < 1 := hr ▸ (pi_norm_lt_iff one_pos).2 fun l => (linear_recurrence_eq_lem_500.sub l).trans_lt r1
  have linear_recurrence_eq_lem_320 : TensorLiouvilleNs152 C₀.x e r u o := ⟨linear_recurrence_eq_lem_500.left, linear_recurrence_eq_lem_500.right, fun l => hr ▸ norm_le_pi_norm
    (fun l => e (u (C₀.x l)) - e (o (C₀.x l))) l⟩
  have key : ∀ n : ℕ, ∃ v, PolynomialRingsRepresentsNs C₀ (Q⁻¹ ^ n) v ∧ TensorLiouvilleNs152 C₀.x e r v o ∧ ∀ l,
      ‖e (v (C₀.x l)) - e (o (C₀.x l)) + n * (e (u (C₀.x l)) - e (o (C₀.x l)))‖ ≤ r * r := by
    intro n
    induction n with
    | zero => exact ⟨o, h1, linear_recurrence_eq_lem_320.symm.core_arithmetic_eq_lem_114 abelianHeightsDef_526, fun l => by simpa using mul_nonneg abelianHeightsDef_526 abelianHeightsDef_526⟩
    | succ n ih =>
      obtain ⟨v, a1, a2, a3⟩ := ih
      obtain ⟨v', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := h.1 r abelianHeightsDef_526 r2 _ _ _ _ a1 linear_recurrence_eq_lem_486 (a2.trans linear_recurrence_eq_lem_320.symm)
      refine ⟨v', by rwa [pow_succ, ← div_eq_mul_inv], polynomial_rings_eq_lem_4406, fun l => ?_⟩
      convert Place.norm_le_lem_836 (h.2 r abelianHeightsDef_526 r2 _ _ _ _ _ a1 linear_recurrence_eq_lem_486 mvpoly_poly_eq_lem_1986 a2 linear_recurrence_eq_lem_320 polynomial_rings_eq_lem_4406 l) (a3 l) using 2
      push_cast
      ring
  obtain ⟨v, a1, -, a3⟩ := key N
  rw [inv_pow, hQ, inv_one] at a1
  obtain rfl := h1.convex_measure_mem_lem_14 a1
  have hN' : ‖(N : PadicAlgCl p)‖ = 1 := (IsUltrametricDist.norm_natCast_le_one _ _).antisymm
    (not_lt.1 fun k =>
      hp.out.coprime_iff_not_dvd.1 hN.symm (AbelianHeightsNs2.norm_iff_lem_4.1 k))
  have h3 : r ≤ r * r := hr.trans_le ((pi_norm_le_iff_of_nonneg (mul_nonneg abelianHeightsDef_526 abelianHeightsDef_526)).2 fun l => by
    simpa [hN'] using a3 l)
  have h4 : r = 0 := by nlinarith
  exact linear_recurrence_eq_lem_486.matrix_linear_eq_lem_9638 h1 fun l => e.injective (sub_eq_zero.1 (norm_le_zero_iff.1 (h4 ▸ linear_recurrence_eq_lem_320.sub l)))

omit C hε h1 h2 in
theorem tensor_liouville_eq_lem_880 : IsPrimeCoprimeExistsPred16 := by
  intro M _ A
  obtain ⟨J, _, C, hC⟩ := SchemesCurvesStruct286 A.X.hom
  obtain ⟨j₀, ε, hε⟩ := tensor_liouville_exists_lem_106 C hC
  obtain ⟨o, h1, h2⟩ := tensor_liouville_exists_lem_16 hε
  obtain ⟨m, hm⟩ :=
    ((norm_exists_lem_152 C hC).core_arithmetic_eq_lem_264 ((TensorLiouvilleNs166.tensor_liouville_eq_of_prime_lem_4 fun j =>
    tensor_liouville_exists_lem_50 (C j) hε h1 h2).core_arithmetic_eq_lem_264
    (coprime_eq_lem_30 hε h1 h2))).exists
  refine ⟨m, fun p _ e hp N hN ψ hψ hI P hP => ?_⟩
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := hm p hp e
  obtain ⟨j, w, a1, a2⟩ := linear_recurrence_eq_lem_486 P
  obtain ⟨w', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := a1.tensor_liouville_exists_lem_70 ⟨ψ, hψ⟩
  have c1 : ∀ l, ‖e (w' ((C j).x l)) - e (w ((C j).x l))‖ < 1 := fun l => by
    simpa [polynomial_rings_eq_lem_4406] using hI _ (a2 l)
  have c2 := (pi_norm_lt_iff one_pos).2 c1
  obtain ⟨u, d1, d2⟩ := linear_recurrence_eq_lem_500 j _ (norm_nonneg _) c2 _ _ _ _ mvpoly_poly_eq_lem_1986 a1
    ⟨fun l => by simpa using Place.norm_le_lem_836 (c1 l).le (a2 l), a2, norm_le_pi_norm
      fun l => e (w' ((C j).x l)) - e (w ((C j).x l))⟩
  exact (schemes_curves_iff_lem_8 ⟨ψ, hψ⟩).2 (div_eq_one.1 (linear_recurrence_eq_lem_320 _ u d1 _ c2 d2 N hN
    (by rw [div_pow, ← map_pow, hP, map_one, div_one])))

end ExplicitBounds.AbelianVariety.Affine

end
