import Mathlib.Order.Filter.FilterProduct
import Proofs.Scheme.SchemeGaloisIntermediateField4
import Proofs.Scheme.SchemeNumberFieldPolyDefs2
import Proofs.Galois.GaloisIntermediateFieldNumberFieldLt2

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036.Affine

open Filter Algebra.TensorProduct
open scoped TensorProduct

def AuxNs5454 (Φ : ∀ (p : ℕ) [Fact p.Prime], (auxDef_6726 →+* PadicAlgCl p) → Prop) : Prop :=
  ∀ᶠ m in atTop, ∀ (p : ℕ) [Fact p.Prime], m < p → ∀ e, Φ p e

variable {Φ Ψ : ∀ (p : ℕ) [Fact p.Prime], (auxDef_6726 →+* PadicAlgCl p) → Prop}

theorem AuxNs5454.mono (h : AuxNs5454 Φ) (k : ∀ p [Fact p.Prime] e, Φ p e → Ψ p e) :
    AuxNs5454 Ψ :=
  Eventually.mono h fun _ h p _ hp e => k p e (h p hp e)

theorem AuxNs5454.aux_decl_400 (h : AuxNs5454 Φ) (k : AuxNs5454 Ψ) :
    AuxNs5454 fun p _ e => Φ p e ∧ Ψ p e :=
  (Eventually.and h k).mono fun _ h p _ hp e => ⟨h.1 p hp e, h.2 p hp e⟩

theorem AuxNs5454.aux_lem_362 (k : ∀ p [Fact p.Prime] e, Ψ p e) : AuxNs5454 Ψ :=
  Filter.Eventually.of_forall fun _ p _ _ e => k p e

theorem AuxNs5454.aux_lem_21980 {J : Type} [Finite J] {Φ : J → ∀ (p : ℕ) [Fact p.Prime],
    (auxDef_6726 →+* PadicAlgCl p) → Prop}
    (h : ∀ j, AuxNs5454 (Φ j)) : AuxNs5454 fun p _ e => ∀ j, Φ j p e :=
  (eventually_all.2 h).mono fun _ h p _ hp e j => h j p hp e

variable {M : intermediateFieldDef_80} [NumberField M]

theorem alg_hom_norm_le_lem (z : M) :
    AuxNs5454 fun _ _ e => ‖e (algebraMap M auxDef_6726 z)‖ ≤ 1 :=
  (ring_hom_prime_le_of_number_field_lem_2 z).mono fun _ h p _ hp e =>
    h p hp (e.comp (algebraMap M auxDef_6726))

variable {R : Type} [CommRing R] [Algebra M R] {n : ℕ} (x : Fin n → R)

structure AuxNs5090 {p : ℕ} [Fact p.Prime] (e : auxDef_6726 →+* PadicAlgCl p) (r : ℝ)
    (w w' : R →ₐ[M] auxDef_6726) :
    Prop where
  left : ∀ l, ‖e (w (x l))‖ ≤ 1
  right : ∀ l, ‖e (w' (x l))‖ ≤ 1
  sub : ∀ l, ‖e (w (x l)) - e (w' (x l))‖ ≤ r

section
variable {x} {p : ℕ} [Fact p.Prime] {e : auxDef_6726 →+* PadicAlgCl p} {r : ℝ}
    {w w' w'' : R →ₐ[M] auxDef_6726}

omit [NumberField M] in
theorem AuxNs5090.symm (h : AuxNs5090 x e r w w') : AuxNs5090 x e r w' w :=
  ⟨h.right, h.left, fun l => (norm_sub_rev _ _).trans_le (h.sub l)⟩

omit [NumberField M] in
theorem AuxNs5090.trans (h : AuxNs5090 x e r w w')
    (k : AuxNs5090 x e r w' w'') : AuxNs5090 x e r w w'' :=
  ⟨h.left, k.right, fun l => by simpa using aux_sym_9762.norm_le_lem_205 (h.sub l) (k.sub l)⟩

omit [NumberField M] in
theorem AuxNs5090.aux_sym_169 (h : AuxNs5090 x e r w w') (hr : 0 ≤ r) :
    AuxNs5090 x e r w w :=
  ⟨h.left, h.left, fun l => by simpa using hr⟩

theorem norm_le_lem_45 {a b : PadicAlgCl p} {s t : ℝ} (h : ‖a‖ ≤ s) (k : ‖b‖ ≤ t) :
    ‖a * b‖ ≤ s * t :=
  (norm_mul _ _).trans_le (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))

theorem norm_le_lem_252 {a a' b b' : PadicAlgCl p} (h1 : ‖a‖ ≤ 1) (h2 : ‖b'‖ ≤ 1)
    (h3 : ‖a - a'‖ ≤ r)
    (h4 : ‖b - b'‖ ≤ r) : ‖a * b - a' * b'‖ ≤ r := by
  rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by ring]
  exact aux_sym_9762.norm_le_lem_205 (by simpa using norm_le_lem_45 h1 h4) (by
    simpa using norm_le_lem_45 h3 h2)

end

theorem alg_hom_norm_le_lem_3 (hx : Algebra.adjoin M (Set.range x) = ⊤) (a : R) :
    AuxNs5454 fun _ _ e =>
    ∀ r, 0 ≤ r → ∀ w w' : R →ₐ[M] auxDef_6726, AuxNs5090 x e r w w' →
      ‖e (w a)‖ ≤ 1 ∧ ‖e (w a) - e (w' a)‖ ≤ r := by
  have ha : a ∈ Algebra.adjoin M (Set.range x) := hx ▸ trivial
  induction ha using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨l, rfl⟩ := h
    exact .aux_lem_362 fun _ _ _ _ _ _ _ h => ⟨h.left l, h.sub l⟩
  | algebraMap c =>
    exact (alg_hom_norm_le_lem c).mono fun _ _ _ h r hr w w' _ => by simpa [hr] using h
  | add a b _ _ ha hb =>
    refine (ha.aux_decl_400 hb).mono fun _ _ _ h r hr w w' k => ?_
    simp only [map_add]
    exact ⟨aux_sym_9762.norm_le_lem_205 (h.1 r hr w w' k).1 (h.2 r hr w w' k).1, by
      rw [add_sub_add_comm]
      exact aux_sym_9762.norm_le_lem_205 (h.1 r hr w w' k).2 (h.2 r hr w w' k).2⟩
  | mul a b _ _ ha hb =>
    refine (ha.aux_decl_400 hb).mono fun _ _ _ h r hr w w' k => ?_
    simp only [map_mul]
    exact ⟨by simpa using norm_le_lem_45 (h.1 r hr w w' k).1 (h.2 r hr w w' k).1,
      norm_le_lem_252 (h.1 r hr w w' k).1 (h.2 r hr w' w k.symm).1 (h.1 r hr w w' k).2
        (h.2 r hr w w' k).2⟩

theorem alg_hom_norm_le_lem_6 (hx : Algebra.adjoin M (Set.range x) = ⊤)
    (s : R ⊗[M] R) : AuxNs5454 fun _ _ e =>
    ∀ r, 0 ≤ r → ∀ u u' w w' : R →ₐ[M] auxDef_6726, AuxNs5090 x e r u u' →
      AuxNs5090 x e r w w' →
      ‖e (productMap u w s)‖ ≤ 1 ∧ ‖e (productMap u w s) - e (productMap u' w' s)‖ ≤ r ∧
      ‖e (productMap u w s) - e (productMap u' w s) -
        (e (productMap u w' s) - e (productMap u' w' s))‖ ≤ r * r := by
  induction s using TensorProduct.induction_on with
  | zero => exact .aux_lem_362 fun _ _ _ r hr _ _ _ _ _ _ => by simp [hr, mul_nonneg]
  | tmul a b =>
    refine ((alg_hom_norm_le_lem_3 x hx a).aux_decl_400
      (alg_hom_norm_le_lem_3 x hx b)).mono fun _ _ e h r hr u u' w w' k k' => ?_
    simp only [productMap_apply_tmul, map_mul]
    refine ⟨by simpa using norm_le_lem_45 (h.1 r hr _ _ k).1 (h.2 r hr _ _ k').1,
      norm_le_lem_252 (h.1 r hr _ _ k).1 (h.2 r hr _ _ k'.symm).1 (h.1 r hr _ _ k).2
        (h.2 r hr _ _ k').2, ?_⟩
    convert norm_le_lem_45 (h.1 r hr _ _ k).2 (h.2 r hr _ _ k').2 using 2
    ring
  | add a b ha hb =>
    refine (ha.aux_decl_400 hb).mono fun _ _ _ h r hr u u' w w' k k' => ?_
    obtain ⟨a1, a2, a3⟩ := h.1 r hr _ _ _ _ k k'
    obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := h.2 r hr _ _ _ _ k k'
    simp only [map_add]
    refine ⟨aux_sym_9762.norm_le_lem_205 a1 aux_sym_8407, ?_, ?_⟩
    · convert aux_sym_9762.norm_le_lem_205 a2 aux_sym_6691 using 2
      ring
    · convert aux_sym_9762.norm_le_lem_205 a3 aux_sym_5404 using 2
      ring

end aux_sym_4781.AuxNs6036.Affine

end

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036.Affine

open CategoryTheory AlgebraicGeometry MonObj Filter Algebra.TensorProduct
open scoped TensorProduct
variable {M : intermediateFieldDef_80} {A : AuxNs4790 M} (C : SchemeAlgHomStruct A.X.hom)

def AuxNs352 (P : A.AuxNs395 (algebraMap M auxDef_6726)) (w : C.R →ₐ[M] auxDef_6726) : Prop :=
  P.left = schemeRingHomDef_7 (w : C.R →+* auxDef_6726) ≫ C.ι

variable {C} {P P' : A.AuxNs395 (algebraMap M auxDef_6726)} {w w' : C.R →ₐ[M] auxDef_6726}

theorem eq_of_ring_hom_lem_315 {z : C.R →+* auxDef_6726} (h : P.left = schemeRingHomDef_7 z ≫ C.ι) :
    ∃ w, AuxNs352 C P w ∧ ∀ a, w a = z a := by
  have h1 : schemeRingHomDef_7 (z.comp (algebraMap M C.R)) = schemeRingHomDef_7 (algebraMap M auxDef_6726) := by
    rw [eq_of_ring_hom_lem_353, ← C.comp, ← Category.assoc, ← h]
    exact Over.w P
  exact ⟨⟨z, RingHom.congr_fun (eq_of_ring_hom_lem_250 h1)⟩, h, fun _ => rfl⟩

theorem AuxNs352.aux_lem_392 (h : AuxNs352 C P w) (h' : AuxNs352 C P w') : w = w' :=
  AlgHom.coe_ringHom_injective (eq_of_ring_hom_lem_413 C.ι (h.symm.trans h'))

theorem AuxNs352.aux_lem_22775 (h : AuxNs352 C P w) (h' : AuxNs352 C P' w') (e : ∀ l,
    w (C.x l) = w' (C.x l)) : P = P' := by
  obtain rfl : w = w' := AlgHom.ext_of_adjoin_eq_top C.gen (by rintro _ ⟨l, rfl⟩; exact e l)
  exact Over.OverMorphism.ext (h.trans h'.symm)

theorem AuxNs352.eq_of_alg_hom_lem_189 (h : AuxNs352 C P w)
    (ψ : ringHomSubgroupDef_2 (Set.range (algebraMap M auxDef_6726))) :
    ∃ w', AuxNs352 C (auxDef_4226 A ψ P) w' ∧ ∀ a, w' a = ψ.1 (w a) :=
  eq_of_ring_hom_lem_315 (P := auxDef_4226 A ψ P) (z := (ψ.1 : auxDef_6726 →+* auxDef_6726).comp
    (w : C.R →+* auxDef_6726)) (by
    rw [eq_of_ring_hom_lem_353, Category.assoc, ← show P.left = _ from h]
    rfl)

theorem ring_hom_eq_lem_98 {J : Type} (C : J → SchemeAlgHomStruct A.X.hom) (h : ∀ y, ∃ j,
    y ∈ Set.range (C j).ι) :
    ∃ (j : J) (ε : (C j).R →+* M), η[A.X].left = schemeRingHomDef_7 ε ≫ (C j).ι := by
  obtain ⟨j, hj⟩ := h (η[A.X].left (IsLocalRing.closedPoint M))
  exact ⟨j, ring_hom_eq_of_scheme_local_ring_lem (C j).ι _ hj⟩

theorem alg_hom_ne_zero_of_ring_hom_lem_2 (C C₀ : SchemeAlgHomStruct A.X.hom) {ε : C₀.R →+* M}
    (hε : η[A.X].left = schemeRingHomDef_7 ε ≫ C₀.ι) :
    ∃ (f : C.R ⊗[M] C.R) (g : C₀.R → C.R ⊗[M] C.R) (k : C₀.R → ℕ),
      (∀ w : C.R →ₐ[M] auxDef_6726, productMap w w f = 1) ∧ ∀ P P' w w', AuxNs352 C P w →
        AuxNs352 C P' w' →
        productMap w w' f ≠ 0 → ∃ u, AuxNs352 C₀ (P / P') u ∧
          ∀ a, u a * productMap w w' (f ^ k a) = productMap w w' (g a) := by
  let pt : ∀ {S : Type} [CommRing S] [Algebra M S], (C.R →ₐ[M] S) →
      (Over.mk (schemeRingHomDef_7 (algebraMap M S)) ⟶ A.X) := fun φ =>
    Over.homMk (schemeRingHomDef_7 φ.toRingHom ≫ C.ι) (by
      rw [Category.assoc, C.comp, ← eq_of_ring_hom_lem_353]
      exact congrArg schemeRingHomDef_7 φ.comp_algebraMap)
  let tr : ∀ {S T : Type} [CommRing S] [Algebra M S] [CommRing T] [Algebra M T], (S →ₐ[M] T) →
      (Over.mk (schemeRingHomDef_7 (algebraMap M T)) ⟶ Over.mk (schemeRingHomDef_7 (algebraMap M S))) := fun φ =>
    Over.homMk (schemeRingHomDef_7 φ.toRingHom) ((eq_of_ring_hom_lem_353 _ _).symm.trans
      (congrArg schemeRingHomDef_7 φ.comp_algebraMap))
  have e1 : ∀ {T : Type} [CommRing T] [Algebra M T] (φ : C.R ⊗[M] C.R →ₐ[M] T),
      schemeRingHomDef_7 φ.toRingHom ≫ (pt (S := C.R ⊗[M] C.R) includeLeft / pt includeRight).left =
        (pt (φ.comp includeLeft) / pt (φ.comp includeRight)).left := fun φ => by
    have k : ∀ ρ : C.R →ₐ[M] C.R ⊗[M] C.R, tr φ ≫ pt ρ = pt (φ.comp ρ) := fun ρ =>
      Over.OverMorphism.ext ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ C.ι) (eq_of_ring_hom_lem_353 ρ.toRingHom φ.toRingHom).symm))
    rw [← k, ← k, ← GrpObj.comp_div]
    rfl
  generalize (pt (S := C.R ⊗[M] C.R) includeLeft / pt includeRight).left = d at e1
  obtain ⟨f, h1, h2⟩ := eq_of_ring_hom_comap_lem_5 (T := C.R) («μ» :=
    (lmul' M (S := C.R)).toRingHom)
    (fun a => ⟨a ⊗ₜ 1, by simp⟩) (C₀.ι.isOpenEmbedding.isOpen_range.preimage d.continuous)
    fun q => by
      have := e1 (lmul' M)
      rw [lmul'_comp_includeLeft, lmul'_comp_includeRight, div_self', Hom.one_def, Over.comp_left,
        hε, ← Category.assoc] at this
      exact ⟨_, (congrArg (· q) this).symm⟩
  obtain ⟨g, k, h3⟩ := ring_hom_ne_zero_of_scheme_lem C₀.ι d f h2
  refine ⟨f, g, k, fun w => ?_, fun P P' w w' hw hw' h0 => ?_⟩
  · have : productMap w w = w.comp (lmul' M) := by ext <;> simp
    rw [this]
    exact (congrArg w h1).trans (map_one w)
  · obtain ⟨z, h4, h5⟩ := h3 auxDef_6726 (productMap w w').toRingHom h0
    rw [e1, productMap_left, productMap_right, show pt w = P from Over.OverMorphism.ext hw.symm,
      show pt w' = P' from Over.OverMorphism.ext hw'.symm] at h4
    obtain ⟨u, aux_sym_10106, h7⟩ := eq_of_ring_hom_lem_315 h4
    exact ⟨u, aux_sym_10106, fun a => by rw [h7, map_pow]; exact h5 a⟩

theorem alg_hom_eq_of_ring_hom_lem_2 {C₀ : SchemeAlgHomStruct A.X.hom} {ε : C₀.R →+* M}
    (hε : η[A.X].left = schemeRingHomDef_7 ε ≫ C₀.ι) :
    ∃ o, AuxNs352 C₀ 1 o ∧ ∀ a, o a = algebraMap M auxDef_6726 (ε a) :=
  eq_of_ring_hom_lem_315 (P := 1) (C := C₀) (z := (algebraMap M auxDef_6726).comp ε) (by
    rw [eq_of_ring_hom_lem_353, Category.assoc, ← hε]
    rfl)

variable [NumberField M]

theorem alg_hom_norm_le_lem_4 {J : Type} [Finite J] (C : J → SchemeAlgHomStruct A.X.hom)
    (h : ∀ y, ∃ j, y ∈ Set.range (C j).ι) :
      AuxNs5454 fun _ _ e => ∀ P : A.AuxNs395 (algebraMap M auxDef_6726),
      ∃ j w, AuxNs352 (C j) P w ∧ ∀ l, ‖e (w ((C j).x l))‖ ≤ 1 := by
  by_contra H
  simp only [AuxNs5454, eventually_atTop, not_exists, not_forall] at H
  choose m hm p hp hmp e P hP using H
  choose i hi using fun n => h ((P n).left (IsLocalRing.closedPoint auxDef_6726))
  obtain ⟨i₀, h0⟩ : ∃ i₀, ∀ᶠ n in hyperfilter ℕ, i n = i₀ := by
    simpa [Filter.Eventually] using (Ultrafilter.finite_biUnion_mem_iff (f := hyperfilter ℕ)
      (is := Set.univ)
      (s := fun j => {n | i n = j}) Set.finite_univ).1 (univ_mem' fun n => by simp)
  obtain ⟨n₀, hn₀⟩ := h0.exists
  have h1 : ∀ n, ∃ w : (C i₀).R →ₐ[M] auxDef_6726, i n = i₀ → AuxNs352 (C i₀) (P n) w :=
    fun n => by
    by_cases k : i n = i₀
    · obtain ⟨z, hz⟩ := ring_hom_eq_of_scheme_local_ring_lem (C i₀).ι (P n).left (k ▸ hi n)
      exact (eq_of_ring_hom_lem_315 hz).imp fun w hw _ => hw.1
    · obtain ⟨z, hz⟩ := ring_hom_eq_of_scheme_local_ring_lem (C i₀).ι (P n₀).left (hn₀ ▸ hi n₀)
      exact (eq_of_ring_hom_lem_315 hz).imp fun w _ k' => (k k').elim
  choose w hw using h1
  let z : (C i₀).R →+* Germ (hyperfilter ℕ : Filter ℕ) auxDef_6726 :=
    (Germ.coeRingHom _).comp (RingHom.pi fun n => (w n : (C i₀).R →+* auxDef_6726))
  have hz : ∀ a, z a = ((fun n => w n a : ℕ → auxDef_6726) : Germ _ auxDef_6726) := fun _ => rfl
  let O : ValuationSubring (Germ (hyperfilter ℕ : Filter ℕ) auxDef_6726) :=
    { carrier := {y | ∃ v : ℕ → auxDef_6726, (v : Germ _ auxDef_6726) = y ∧ ∀ᶠ n in hyperfilter ℕ,
      ‖e n (v n)‖ ≤ 1}
      one_mem' := ⟨1, rfl, .of_forall fun n => by simp⟩
      zero_mem' := ⟨0, rfl, .of_forall fun n => by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a * b, rfl, (ha.and hb).mono fun n k => by simpa using norm_le_lem_45 k.1 k.2⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a + b, rfl, (ha.and hb).mono fun n k => by
          simpa using aux_sym_9762.norm_le_lem_205 k.1 k.2⟩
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
    obtain ⟨b, hb⟩ := eventually_atTop.1 (alg_hom_norm_le_lem c)
    refine ((eventually_ge_atTop b).filter_mono Nat.hyperfilter_le_atTop).mono fun n hn => ?_
    rw [AlgHom.commutes]
    exact hb _ (hn.trans (hm n)) _ (hmp n) _
  obtain ⟨Q, hQ⟩ :=
    scheme_eq_of_ring_hom_lem_11 A.X.hom O ((z.comp (algebraMap M _)).codRestrict O h2)
    (schemeRingHomDef_7 z ≫ (C i₀).ι) (by rw [Category.assoc, (C i₀).comp, ← eq_of_ring_hom_lem_353]; rfl)
  obtain ⟨j, hj⟩ := h (Q (IsLocalRing.closedPoint O))
  obtain ⟨v, aux_sym_6589⟩ := ring_hom_eq_of_scheme_local_ring_lem (C j).ι Q hj
  rw [aux_sym_6589, ← Category.assoc, ← eq_of_ring_hom_lem_353] at hQ
  obtain ⟨f, h3, h4⟩ := aux_mem_lem_1336
    ((C j).ι.isOpenEmbedding.isOpen_range.preimage (C i₀).ι.continuous)
    (q := PrimeSpectrum.comap z (IsLocalRing.closedPoint _))
    ⟨_, (congrArg (· (IsLocalRing.closedPoint _)) hQ).symm⟩
  obtain ⟨g, k, h5⟩ := ring_hom_ne_zero_of_scheme_lem (C j).ι (C i₀).ι f h4
  have aux_sym_10106 : z f ≠ 0 := fun k => h3 (by
    change z f ∈ IsLocalRing.maximalIdeal _
    rw [k]
    exact zero_mem _)
  obtain ⟨v', h7, h_step_21241⟩ := h5 _ z aux_sym_10106
  obtain rfl := eq_of_ring_hom_lem_413 _ (hQ.symm.trans h7)
  choose y aux_sym_2778 y2 using fun l => (v ((C j).x l)).2
  have h_step_256 : ∀ l, ∀ᶠ n in hyperfilter ℕ, y l n * w n f ^ k ((C j).x l) = w n (g ((C j).x l)) :=
    fun l => Germ.coe_eq.1 ((congrArg (· * z f ^ k ((C j).x l)) (aux_sym_2778 l)).trans (h_step_21241 ((C j).x l)))
  have h_step_42554 : ∀ᶠ n in hyperfilter ℕ, w n f ≠ 0 :=
    Ultrafilter.eventually_not.2 fun k => aux_sym_10106 (Germ.coe_eq.2 k)
  obtain ⟨n, ⟨aux_sym_5336, aux_sym_5555⟩, aux_sym_3657, aux_sym_9236⟩ :=
    ((h0.and h_step_42554).and ((eventually_all.2 h_step_256).and (eventually_all.2 y2))).exists
  obtain ⟨u, aux_sym_4183, aux_sym_7150⟩ := h5 auxDef_6726 (w n : (C i₀).R →+* auxDef_6726) aux_sym_5555
  obtain ⟨u', aux_sym_9378, aux_sym_7587⟩ := eq_of_ring_hom_lem_315 ((hw n aux_sym_5336).trans aux_sym_4183)
  refine hP n j u' ⟨aux_sym_9378, fun l => ?_⟩
  rw [aux_sym_7587, mul_right_cancel₀ (pow_ne_zero _ aux_sym_5555) ((aux_sym_7150 _).trans (aux_sym_3657 l).symm)]
  exact aux_sym_9236 l

end aux_sym_4781.AuxNs6036.Affine

end

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036.Affine

open CategoryTheory AlgebraicGeometry MonObj Filter Algebra.TensorProduct
open scoped TensorProduct
variable {M : intermediateFieldDef_80} [NumberField M] {A : AuxNs4790 M} (C : SchemeAlgHomStruct A.X.hom)
    {C₀ : SchemeAlgHomStruct A.X.hom} {ε : C₀.R →+* M}
  (hε : η[A.X].left = schemeRingHomDef_7 ε ≫ C₀.ι) {o : C₀.R →ₐ[M] auxDef_6726} (h1 : AuxNs352 C₀ 1 o)
  (h2 : ∀ a, o a = algebraMap M auxDef_6726 (ε a))
include hε h2

theorem norm_le_lem_303 :
    ∃ F H : Fin C₀.n → C.R ⊗[M] C.R, AuxNs5454 fun _ _ e => ∀ r, 0 ≤ r → r < 1 →
    ∀ P P' w w', AuxNs352 C P w → AuxNs352 C P' w' → AuxNs5090 C.x e r w w' → ∃ u,
      AuxNs352 C₀ (P / P') u ∧ ∀ l,
      ‖e (productMap w w' (F l)) - 1‖ ≤ r ∧ (e (u (C₀.x l)) - e (o (C₀.x l))) *
        e (productMap w w' (F l)) = e (productMap w w' (H l)) := by
  obtain ⟨f, g, k, h3, h4⟩ := alg_hom_ne_zero_of_ring_hom_lem_2 C C₀ hε
  refine ⟨fun l => f ^ k (C₀.x l),
    fun l => g (C₀.x l) - algebraMap M _ (ε (C₀.x l)) * f ^ k (C₀.x l),
    ((alg_hom_norm_le_lem_6 C.x C.gen f).aux_decl_400
      (AuxNs5454.aux_lem_21980 fun l =>
      alg_hom_norm_le_lem_6 C.x C.gen (f ^ k (C₀.x l)))).mono
      fun p _ e h r aux_sym_6612 r1 P P' w w' aux_sym_5336 aux_sym_5555 aux_sym_3657 => ?_⟩
  have h5 := (h.1 r aux_sym_6612 _ _ _ _ (aux_sym_3657.aux_sym_169 aux_sym_6612) aux_sym_3657.symm).2.1
  obtain ⟨u, aux_sym_10106, h7⟩ := h4 P P' w w' aux_sym_5336 aux_sym_5555 fun h0 => by
    rw [h0, h3, map_zero, map_one, zero_sub, norm_neg, norm_one] at h5
    exact h5.not_gt r1
  refine ⟨u, aux_sym_10106, fun l => ⟨?_, ?_⟩⟩
  · have := (h.2 l r aux_sym_6612 _ _ _ _ (aux_sym_3657.aux_sym_169 aux_sym_6612) aux_sym_3657.symm).2.1
    rwa [map_pow (productMap w w), h3, one_pow, map_one] at this
  · rw [map_sub, map_mul, AlgHom.commutes, ← h2, ← h7, ← map_sub, ← map_mul, sub_mul]

include h1

theorem aux_le_lem_4605 : AuxNs5454 fun _ _ e => ∀ r, 0 ≤ r → r < 1 →
    ∀ P P' w w', AuxNs352 C P w → AuxNs352 C P' w' →
    AuxNs5090 C.x e r w w' → ∃ u, AuxNs352 C₀ (P / P') u ∧
      AuxNs5090 C₀.x e r u o := by
  obtain ⟨F, H, h3⟩ := norm_le_lem_303 C hε h2
  refine (h3.aux_decl_400 ((AuxNs5454.aux_lem_21980 fun l =>
    alg_hom_norm_le_lem_6 C.x C.gen (H l)).aux_decl_400
    (AuxNs5454.aux_lem_21980 fun l =>
      alg_hom_norm_le_lem (ε (C₀.x l))))).mono fun p _ e h r aux_sym_6612 r1 P P' w w' aux_sym_5336 aux_sym_5555 aux_sym_3657 =>
        ?_
  obtain ⟨u, h4, h5⟩ := h.1 r aux_sym_6612 r1 P P' w w' aux_sym_5336 aux_sym_5555 aux_sym_3657
  obtain ⟨u', aux_sym_10106, h7⟩ := h.1 r aux_sym_6612 r1 P P w w aux_sym_5336 aux_sym_5336 (aux_sym_3657.aux_sym_169 aux_sym_6612)
  obtain rfl := h1.aux_lem_392 (div_self' P ▸ aux_sym_10106)
  have h_step_21241 : ∀ l, ‖e (u (C₀.x l)) - e (o (C₀.x l))‖ ≤ r := fun l => by
    have aux_sym_9236 := (h.2.1 l r aux_sym_6612 _ _ _ _ (aux_sym_3657.aux_sym_169 aux_sym_6612) aux_sym_3657.symm).2.1
    have aux_sym_4183 : ‖e (productMap w w' (F l))‖ = 1 := by
      rw [aux_sym_9762.norm_eq_lem_107 (a := (1 : PadicAlgCl p))
        (by rw [norm_sub_rev, norm_one]; exact (h5 l).1.trans_lt r1), norm_one]
    rwa [← (h7 l).2, sub_self, zero_mul, sub_zero, ← (h5 l).2, norm_mul, aux_sym_4183,
      _root_.mul_one] at aux_sym_9236
  have h_step_256 : ∀ l, ‖e (o (C₀.x l))‖ ≤ 1 := fun l => (h2 _).symm ▸ h.2.2 l
  exact ⟨u, h4, fun l => by
    simpa using aux_sym_9762.norm_le_lem_205 ((h_step_21241 l).trans r1.le) (h_step_256 l), h_step_256, h_step_21241⟩

omit C in
theorem norm_le_lem_167 : AuxNs5454 fun _ _ e => ∀ r, 0 ≤ r → r < 1 →
    ∀ P P' w w' u, AuxNs352 C₀ P w →
    AuxNs352 C₀ P' w' → AuxNs352 C₀ (P / P') u → AuxNs5090 C₀.x e r w o →
      AuxNs5090 C₀.x e r w' o →
    AuxNs5090 C₀.x e r u o → ∀ l, ‖e (u (C₀.x l)) - e (o (C₀.x l)) -
      (e (w (C₀.x l)) - e (w' (C₀.x l)))‖ ≤ r * r := by
  obtain ⟨F, H, h3⟩ := norm_le_lem_303 C₀ hε h2
  refine (h3.aux_decl_400 (AuxNs5454.aux_lem_21980 fun l =>
    alg_hom_norm_le_lem_6 C₀.x C₀.gen (H l))).mono
    fun p _ e h r aux_sym_6612 r1 P P' w w' u aux_sym_5336 aux_sym_5555 aux_sym_3657 aux_sym_9236 aux_sym_4183 aux_sym_7150 l => ?_
  obtain ⟨_, a1, a2⟩ := h.1 r aux_sym_6612 r1 P P' w w' aux_sym_5336 aux_sym_5555 (aux_sym_9236.trans aux_sym_4183.symm)
  obtain ⟨_, aux_sym_8407, aux_sym_6691⟩ := h.1 r aux_sym_6612 r1 P 1 w o aux_sym_5336 h1 aux_sym_9236
  obtain ⟨_, c1, c2⟩ := h.1 r aux_sym_6612 r1 P' 1 w' o aux_sym_5555 h1 aux_sym_4183
  obtain ⟨_, d1, d2⟩ := h.1 r aux_sym_6612 r1 P' P' w' w' aux_sym_5555 aux_sym_5555 (aux_sym_4183.aux_sym_169 aux_sym_6612)
  obtain rfl := aux_sym_3657.aux_lem_392 a1
  obtain rfl := aux_sym_5336.aux_lem_392 (div_one P ▸ aux_sym_8407)
  obtain rfl := aux_sym_5555.aux_lem_392 (div_one P' ▸ c1)
  obtain rfl := h1.aux_lem_392 (div_self' P' ▸ d1)
  have s1 := (h.2 l r aux_sym_6612 _ _ _ _ aux_sym_9236 aux_sym_4183).2.2
  have s2 := (h.2 l r aux_sym_6612 _ _ _ _ aux_sym_4183 aux_sym_4183).2.2
  convert aux_sym_9762.norm_le_lem_50 (aux_sym_9762.norm_le_lem_205 (aux_sym_9762.norm_le_lem_50
    (aux_sym_9762.norm_le_lem_50 s1 s2) (norm_le_lem_45 (aux_sym_7150.sub l) (a2 l).1))
    (norm_le_lem_45 (aux_sym_9236.sub l) (aux_sym_6691 l).1)) (norm_le_lem_45 (aux_sym_4183.sub l) (c2 l).1) using 2
  linear_combination (a2 l).2 - (aux_sym_6691 l).2 + (c2 l).2 - (d2 l).2

omit C in
theorem coprime_lt_lem_2 :
    AuxNs5454 fun p _ e => ∀ Q u, AuxNs352 C₀ Q u → ∀ r < 1,
    AuxNs5090 C₀.x e r u o →
    ∀ N : ℕ, N.Coprime p → Q ^ N = 1 → Q = 1 := by
  refine ((aux_le_lem_4605 C₀ hε h1 h2).aux_decl_400
    (norm_le_lem_167 hε h1 h2)).mono
    fun p hp e h Q u aux_sym_5336 r₀ r1 aux_sym_5555 N hN hQ => ?_
  obtain ⟨r, hr⟩ : ∃ r, r = ‖fun l => e (u (C₀.x l)) - e (o (C₀.x l))‖ := ⟨_, rfl⟩
  have aux_sym_6612 : 0 ≤ r := hr ▸ norm_nonneg _
  have r2 : r < 1 := hr ▸ (pi_norm_lt_iff one_pos).2 fun l => (aux_sym_5555.sub l).trans_lt r1
  have aux_sym_3657 : AuxNs5090 C₀.x e r u o := ⟨aux_sym_5555.left, aux_sym_5555.right, fun l => hr ▸ norm_le_pi_norm
    (fun l => e (u (C₀.x l)) - e (o (C₀.x l))) l⟩
  have key : ∀ n : ℕ, ∃ v, AuxNs352 C₀ (Q⁻¹ ^ n) v ∧ AuxNs5090 C₀.x e r v o ∧ ∀ l,
      ‖e (v (C₀.x l)) - e (o (C₀.x l)) + n * (e (u (C₀.x l)) - e (o (C₀.x l)))‖ ≤ r * r := by
    intro n
    induction n with
    | zero => exact ⟨o, h1, aux_sym_3657.symm.aux_sym_169 aux_sym_6612, fun l => by simpa using mul_nonneg aux_sym_6612 aux_sym_6612⟩
    | succ n ih =>
      obtain ⟨v, a1, a2, a3⟩ := ih
      obtain ⟨v', aux_sym_8407, aux_sym_6691⟩ := h.1 r aux_sym_6612 r2 _ _ _ _ a1 aux_sym_5336 (a2.trans aux_sym_3657.symm)
      refine ⟨v', by rwa [pow_succ, ← div_eq_mul_inv], aux_sym_6691, fun l => ?_⟩
      convert aux_sym_9762.norm_le_lem_205 (h.2 r aux_sym_6612 r2 _ _ _ _ _ a1 aux_sym_5336 aux_sym_8407 a2 aux_sym_3657 aux_sym_6691 l) (a3 l) using 2
      push_cast
      ring
  obtain ⟨v, a1, -, a3⟩ := key N
  rw [inv_pow, hQ, inv_one] at a1
  obtain rfl := h1.aux_lem_392 a1
  have hN' : ‖(N : PadicAlgCl p)‖ = 1 := (IsUltrametricDist.norm_natCast_le_one _ _).antisymm
    (not_lt.1 fun k =>
      hp.out.coprime_iff_not_dvd.1 hN.symm (AuxNs43.norm_iff_lem_4.1 k))
  have h3 : r ≤ r * r := hr.trans_le ((pi_norm_le_iff_of_nonneg (mul_nonneg aux_sym_6612 aux_sym_6612)).2 fun l => by
    simpa [hN'] using a3 l)
  have h4 : r = 0 := by nlinarith
  exact aux_sym_5336.aux_lem_22775 h1 fun l => e.injective (sub_eq_zero.1 (norm_le_zero_iff.1 (h4 ▸ aux_sym_3657.sub l)))

omit C hε h1 h2 in
theorem aux_lem_30526 : numberFieldRingHomAlgHomDef_25 := by
  intro M _ A
  obtain ⟨J, _, C, hC⟩ := mem_of_scheme_lem_35 A.X.hom
  obtain ⟨j₀, ε, hε⟩ := ring_hom_eq_lem_98 C hC
  obtain ⟨o, h1, h2⟩ := alg_hom_eq_of_ring_hom_lem_2 hε
  obtain ⟨m, hm⟩ :=
    ((alg_hom_norm_le_lem_4 C hC).aux_decl_400 ((AuxNs5454.aux_lem_21980 fun j =>
    aux_le_lem_4605 (C j) hε h1 h2).aux_decl_400
    (coprime_lt_lem_2 hε h1 h2))).exists
  refine ⟨m, fun p _ e hp N hN ψ hψ hI P hP => ?_⟩
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := hm p hp e
  obtain ⟨j, w, a1, a2⟩ := aux_sym_5336 P
  obtain ⟨w', aux_sym_8407, aux_sym_6691⟩ := a1.eq_of_alg_hom_lem_189 ⟨ψ, hψ⟩
  have c1 : ∀ l, ‖e (w' ((C j).x l)) - e (w ((C j).x l))‖ < 1 := fun l => by
    simpa [aux_sym_6691] using hI _ (a2 l)
  have c2 := (pi_norm_lt_iff one_pos).2 c1
  obtain ⟨u, d1, d2⟩ := aux_sym_5555 j _ (norm_nonneg _) c2 _ _ _ _ aux_sym_8407 a1
    ⟨fun l => by simpa using aux_sym_9762.norm_le_lem_205 (c1 l).le (a2 l), a2, norm_le_pi_norm
      fun l => e (w' ((C j).x l)) - e (w ((C j).x l))⟩
  exact (aux_iff_lem_96 ⟨ψ, hψ⟩).2 (div_eq_one.1 (aux_sym_3657 _ u d1 _ c2 d2 N hN
    (by rw [div_pow, ← map_pow, hP, map_one, div_one])))

end aux_sym_4781.AuxNs6036.Affine

end
