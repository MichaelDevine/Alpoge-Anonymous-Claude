import Proofs.Scheme.SchemeRingHomPrime
import Proofs.Scheme.SchemeIdealLocalRing2
import Proofs.NumberField.NumberFieldRingHomAlgHom7

namespace AuxNs1944.AuxNs3187

open CategoryTheory AlgebraicGeometry MonObj Filter AuxNs5077 Algebra.TensorProduct
open scoped TensorProduct
variable {M : AuxStruct297} {A : AuxNs4256 M} (C : AuxStruct121 A.X.hom)

def aux_sym_96 (P : A.aux_sym_7939 (algebraMap M aux_sym_4014)) (w : C.R →ₐ[M] aux_sym_4014) : Prop :=
  P.left = aux_sym_251 (w : C.R →+* aux_sym_4014) ≫ C.ι

variable {C} {P P' : A.aux_sym_7939 (algebraMap M aux_sym_4014)} {w w' : C.R →ₐ[M] aux_sym_4014}

theorem eq_of_ring_hom_lem_427 {z : C.R →+* aux_sym_4014} (h : P.left = aux_sym_251 z ≫ C.ι) :
    ∃ w, aux_sym_96 C P w ∧ ∀ a, w a = z a := by
  have h1 : aux_sym_251 (z.comp (algebraMap M C.R)) = aux_sym_251 (algebraMap M aux_sym_4014) := by
    rw [eq_of_ring_hom_lem_362, ← C.comp, ← Category.assoc, ← h]
    exact Over.w P
  exact ⟨⟨z, RingHom.congr_fun (eq_of_ring_hom_lem_151 h1)⟩, h, fun _ => rfl⟩

theorem aux_sym_96.aux_lem_392 (h : aux_sym_96 C P w) (h' : aux_sym_96 C P w') : w = w' :=
  AlgHom.coe_ringHom_injective (eq_of_ring_hom_lem_376 C.ι (h.symm.trans h'))

theorem aux_sym_96.eq (h : aux_sym_96 C P w) (h' : aux_sym_96 C P' w') (e : ∀ l, w (C.x l) = w' (C.x l)) : P = P' := by
  obtain rfl : w = w' := AlgHom.ext_of_adjoin_eq_top C.gen (by rintro _ ⟨l, rfl⟩; exact e l)
  exact Over.OverMorphism.ext (h.trans h'.symm)

theorem aux_sym_96.aux_sym_47 (h : aux_sym_96 C P w) (ψ : aux_sym_34 (Set.range (algebraMap M aux_sym_4014))) :
    ∃ w', aux_sym_96 C (SchemeRingHomNs.aux_sym_47 A ψ P) w' ∧ ∀ a, w' a = ψ.1 (w a) :=
  eq_of_ring_hom_lem_427 (P := SchemeRingHomNs.aux_sym_47 A ψ P) (z := (ψ.1 : aux_sym_4014 →+* aux_sym_4014).comp (w : C.R →+* aux_sym_4014)) (by
    rw [eq_of_ring_hom_lem_362, Category.assoc, ← show P.left = _ from h]
    rfl)

theorem ring_hom_eq_lem_93 {J : Type} (C : J → AuxStruct121 A.X.hom) (h : ∀ y, ∃ j, y ∈ Set.range (C j).ι) :
    ∃ (j : J) (ε : (C j).R →+* M), η[A.X].left = aux_sym_251 ε ≫ (C j).ι := by
  obtain ⟨j, hj⟩ := h (η[A.X].left (IsLocalRing.closedPoint M))
  exact ⟨j, aux_eq_lem_12997 (C j).ι _ hj⟩

theorem aux_lem_16761 (C C₀ : AuxStruct121 A.X.hom) {ε : C₀.R →+* M} (hε : η[A.X].left = aux_sym_251 ε ≫ C₀.ι) :
    ∃ (f : C.R ⊗[M] C.R) (g : C₀.R → C.R ⊗[M] C.R) (k : C₀.R → ℕ),
      (∀ w : C.R →ₐ[M] aux_sym_4014, productMap w w f = 1) ∧ ∀ P P' w w', aux_sym_96 C P w → aux_sym_96 C P' w' →
        productMap w w' f ≠ 0 → ∃ u, aux_sym_96 C₀ (P / P') u ∧
          ∀ a, u a * productMap w w' (f ^ k a) = productMap w w' (g a) := by
  let pt : ∀ {S : Type} [CommRing S] [Algebra M S], (C.R →ₐ[M] S) →
      (Over.mk (aux_sym_251 (algebraMap M S)) ⟶ A.X) := fun φ =>
    Over.homMk (aux_sym_251 φ.toRingHom ≫ C.ι) (by
      rw [Category.assoc, C.comp, ← eq_of_ring_hom_lem_362]
      exact congrArg aux_sym_251 φ.comp_algebraMap)
  let tr : ∀ {S T : Type} [CommRing S] [Algebra M S] [CommRing T] [Algebra M T], (S →ₐ[M] T) →
      (Over.mk (aux_sym_251 (algebraMap M T)) ⟶ Over.mk (aux_sym_251 (algebraMap M S))) := fun φ =>
    Over.homMk (aux_sym_251 φ.toRingHom) ((eq_of_ring_hom_lem_362 _ _).symm.trans (congrArg aux_sym_251 φ.comp_algebraMap))
  have e1 : ∀ {T : Type} [CommRing T] [Algebra M T] (φ : C.R ⊗[M] C.R →ₐ[M] T),
      aux_sym_251 φ.toRingHom ≫ (pt (S := C.R ⊗[M] C.R) includeLeft / pt includeRight).left =
        (pt (φ.comp includeLeft) / pt (φ.comp includeRight)).left := fun φ => by
    have k : ∀ ρ : C.R →ₐ[M] C.R ⊗[M] C.R, tr φ ≫ pt ρ = pt (φ.comp ρ) := fun ρ =>
      Over.OverMorphism.ext ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ C.ι) (eq_of_ring_hom_lem_362 ρ.toRingHom φ.toRingHom).symm))
    rw [← k, ← k, ← GrpObj.comp_div]
    rfl
  generalize (pt (S := C.R ⊗[M] C.R) includeLeft / pt includeRight).left = d at e1
  obtain ⟨f, h1, h2⟩ := aux_lem_33268 (T := C.R) («μ» := (lmul' M (S := C.R)).toRingHom)
    (fun a => ⟨a ⊗ₜ 1, by simp⟩) (C₀.ι.isOpenEmbedding.isOpen_range.preimage d.continuous)
    fun q => by
      have := e1 (lmul' M)
      rw [lmul'_comp_includeLeft, lmul'_comp_includeRight, div_self', Hom.one_def, Over.comp_left,
        hε, ← Category.assoc] at this
      exact ⟨_, (congrArg (· q) this).symm⟩
  obtain ⟨g, k, h3⟩ := aux_decl_45 C₀.ι d f h2
  refine ⟨f, g, k, fun w => ?_, fun P P' w w' hw hw' h0 => ?_⟩
  · have : productMap w w = w.comp (lmul' M) := by ext <;> simp
    rw [this]
    exact (congrArg w h1).trans (map_one w)
  · obtain ⟨z, h4, h5⟩ := h3 aux_sym_4014 (productMap w w').toRingHom h0
    rw [e1, productMap_left, productMap_right, show pt w = P from Over.OverMorphism.ext hw.symm,
      show pt w' = P' from Over.OverMorphism.ext hw'.symm] at h4
    obtain ⟨u, aux_sym_10106, h7⟩ := eq_of_ring_hom_lem_427 h4
    exact ⟨u, aux_sym_10106, fun a => by rw [h7, map_pow]; exact h5 a⟩

theorem aux_lem_21447 {C₀ : AuxStruct121 A.X.hom} {ε : C₀.R →+* M} (hε : η[A.X].left = aux_sym_251 ε ≫ C₀.ι) :
    ∃ o, aux_sym_96 C₀ 1 o ∧ ∀ a, o a = algebraMap M aux_sym_4014 (ε a) :=
  eq_of_ring_hom_lem_427 (P := 1) (C := C₀) (z := (algebraMap M aux_sym_4014).comp ε) (by
    rw [eq_of_ring_hom_lem_362, Category.assoc, ← hε]
    rfl)

variable [NumberField M]

theorem alg_hom_norm_le_lem_5 {J : Type} [Finite J] (C : J → AuxStruct121 A.X.hom)
    (h : ∀ y, ∃ j, y ∈ Set.range (C j).ι) : AuxNs6464 fun _ _ e => ∀ P : A.aux_sym_7939 (algebraMap M aux_sym_4014),
      ∃ j w, aux_sym_96 (C j) P w ∧ ∀ l, ‖e (w ((C j).x l))‖ ≤ 1 := by
  by_contra H
  simp only [AuxNs6464, eventually_atTop, not_exists, not_forall] at H
  choose m hm p hp hmp e P hP using H
  choose i hi using fun n => h ((P n).left (IsLocalRing.closedPoint aux_sym_4014))
  obtain ⟨i₀, h0⟩ : ∃ i₀, ∀ᶠ n in hyperfilter ℕ, i n = i₀ := by
    simpa [Filter.Eventually] using (Ultrafilter.finite_biUnion_mem_iff (f := hyperfilter ℕ) (is := Set.univ)
      (s := fun j => {n | i n = j}) Set.finite_univ).1 (univ_mem' fun n => by simp)
  obtain ⟨n₀, hn₀⟩ := h0.exists
  have h1 : ∀ n, ∃ w : (C i₀).R →ₐ[M] aux_sym_4014, i n = i₀ → aux_sym_96 (C i₀) (P n) w := fun n => by
    by_cases k : i n = i₀
    · obtain ⟨z, hz⟩ := aux_eq_lem_12997 (C i₀).ι (P n).left (k ▸ hi n)
      exact (eq_of_ring_hom_lem_427 hz).imp fun w hw _ => hw.1
    · obtain ⟨z, hz⟩ := aux_eq_lem_12997 (C i₀).ι (P n₀).left (hn₀ ▸ hi n₀)
      exact (eq_of_ring_hom_lem_427 hz).imp fun w _ k' => (k k').elim
  choose w hw using h1
  let z : (C i₀).R →+* Germ (hyperfilter ℕ : Filter ℕ) aux_sym_4014 :=
    (Germ.coeRingHom _).comp (RingHom.pi fun n => (w n : (C i₀).R →+* aux_sym_4014))
  have hz : ∀ a, z a = ((fun n => w n a : ℕ → aux_sym_4014) : Germ _ aux_sym_4014) := fun _ => rfl
  let O : ValuationSubring (Germ (hyperfilter ℕ : Filter ℕ) aux_sym_4014) :=
    { carrier := {y | ∃ v : ℕ → aux_sym_4014, (v : Germ _ aux_sym_4014) = y ∧ ∀ᶠ n in hyperfilter ℕ, ‖e n (v n)‖ ≤ 1}
      one_mem' := ⟨1, rfl, .of_forall fun n => by simp⟩
      zero_mem' := ⟨0, rfl, .of_forall fun n => by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a * b, rfl, (ha.and hb).mono fun n k => by simpa using mul_le' k.1 k.2⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a + b, rfl, (ha.and hb).mono fun n k => by simpa using aux_sym_266 k.1 k.2⟩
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
    obtain ⟨b, hb⟩ := eventually_atTop.1 (alg_hom_norm_le_lem_8 c)
    refine ((eventually_ge_atTop b).filter_mono Nat.hyperfilter_le_atTop).mono fun n hn => ?_
    rw [AlgHom.commutes]
    exact hb _ (hn.trans (hm n)) _ (hmp n) _
  obtain ⟨Q, hQ⟩ := aux_lem_477 A.X.hom O ((z.comp (algebraMap M _)).codRestrict O h2)
    (aux_sym_251 z ≫ (C i₀).ι) (by rw [Category.assoc, (C i₀).comp, ← eq_of_ring_hom_lem_362]; rfl)
  obtain ⟨j, hj⟩ := h (Q (IsLocalRing.closedPoint O))
  obtain ⟨v, aux_sym_6589⟩ := aux_eq_lem_12997 (C j).ι Q hj
  rw [aux_sym_6589, ← Category.assoc, ← eq_of_ring_hom_lem_362] at hQ
  obtain ⟨f, h3, h4⟩ := aux_mem_lem_2649
    ((C j).ι.isOpenEmbedding.isOpen_range.preimage (C i₀).ι.continuous)
    (q := PrimeSpectrum.comap z (IsLocalRing.closedPoint _))
    ⟨_, (congrArg (· (IsLocalRing.closedPoint _)) hQ).symm⟩
  obtain ⟨g, k, h5⟩ := aux_decl_45 (C j).ι (C i₀).ι f h4
  have aux_sym_10106 : z f ≠ 0 := fun k => h3 (by
    change z f ∈ IsLocalRing.maximalIdeal _
    rw [k]
    exact zero_mem _)
  obtain ⟨v', h7, h_step_21241⟩ := h5 _ z aux_sym_10106
  obtain rfl := eq_of_ring_hom_lem_376 _ (hQ.symm.trans h7)
  choose y aux_sym_2778 y2 using fun l => (v ((C j).x l)).2
  have h_step_256 : ∀ l, ∀ᶠ n in hyperfilter ℕ, y l n * w n f ^ k ((C j).x l) = w n (g ((C j).x l)) :=
    fun l => Germ.coe_eq.1 ((congrArg (· * z f ^ k ((C j).x l)) (aux_sym_2778 l)).trans (h_step_21241 ((C j).x l)))
  have h_step_42554 : ∀ᶠ n in hyperfilter ℕ, w n f ≠ 0 :=
    Ultrafilter.eventually_not.2 fun k => aux_sym_10106 (Germ.coe_eq.2 k)
  obtain ⟨n, ⟨aux_sym_5336, aux_sym_5555⟩, aux_sym_3657, aux_sym_9236⟩ :=
    ((h0.and h_step_42554).and ((eventually_all.2 h_step_256).and (eventually_all.2 y2))).exists
  obtain ⟨u, aux_sym_4183, aux_sym_7150⟩ := h5 aux_sym_4014 (w n : (C i₀).R →+* aux_sym_4014) aux_sym_5555
  obtain ⟨u', aux_sym_9378, aux_sym_7587⟩ := eq_of_ring_hom_lem_427 ((hw n aux_sym_5336).trans aux_sym_4183)
  refine hP n j u' ⟨aux_sym_9378, fun l => ?_⟩
  rw [aux_sym_7587, mul_right_cancel₀ (pow_ne_zero _ aux_sym_5555) ((aux_sym_7150 _).trans (aux_sym_3657 l).symm)]
  exact aux_sym_9236 l

end AuxNs1944.AuxNs3187
