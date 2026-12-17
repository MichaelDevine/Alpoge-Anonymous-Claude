module
public import Proofs.MvPolynomial.MvpolyPolyMatrix39
public import Proofs.Derivation.DerivationMatrixIdeal
public import Proofs.MvPolynomial.MvpolySubmoduleLinIndep3
public import Proofs.Localization.LocalizationRingHomAlgHom3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial aux_sym_5167.AuxStruct51 aux_sym_5167.AuxNs256 TensorProduct

section h_step_28939

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K]

instance (h : B) : CommRing (aux_decl_45 K h) := Subalgebra.toCommRing _
instance (h : B) : Algebra B (aux_decl_45 K h) := Subalgebra.algebra _
instance (h : B) : Algebra (aux_decl_45 K h) K := Subalgebra.toAlgebra _
instance [CharZero K] : CommRing (auxDef_3188 B K) := Subalgebra.toCommRing _
instance [CharZero K] : Algebra B (auxDef_3188 B K) := Subalgebra.algebra _
instance [CharZero K] : Algebra (auxDef_3188 B K) K := Subalgebra.toAlgebra _
instance (y : ι → K) (c : ι) : CommRing (aux_sym_7565 B y c) := Subalgebra.toCommRing _
instance (y : ι → K) (c : ι) : Algebra B (aux_sym_7565 B y c) := Subalgebra.algebra _

variable (B) in
def auxDef_2636 (y : ι → K) : Prop := ∀ c, Algebra.Smooth B (aux_sym_7565 B y c)

end h_step_28939

variable {g M : ℕ}



def ringHomDef_65 (g : ℕ) : aux_sym_10545 g →+* auxDef_9557 g := localizationRingHomDef_4 g

theorem alg_hom_eq_lem_237 (F : aux_sym_765 g) :
    ringHomDef_65 g (algebraMap (aux_sym_765 g) (aux_sym_10545 g) F) = algHomComplexDef_19 g F := by
  change localizationRingHomDef_4 g (algebraMap (aux_sym_765 g) (FractionRing (aux_sym_765 g)) F) = _
  rw [localizationRingHomDef_4, IsFractionRing.lift_algebraMap]
  rfl

theorem alg_hom_complex_eq_lem_12 (z : ℂ) :
    ringHomDef_65 g (algebraMap ℂ (aux_sym_10545 g) z) = algebraMap ℂ (auxDef_9557 g) z := by
  change ringHomDef_65 g (algebraMap (aux_sym_765 g) (aux_sym_10545 g) (algebraMap ℂ (aux_sym_765 g) z)) = _
  rw [alg_hom_eq_lem_237, AlgHom.commutes]

def derivationAlgHomDef_31 {O B B' : Type} [CommRing O] [CommRing B] [CommRing B'] [Algebra O B] [Algebra O B']
    (e : B ≃ₐ[O] B') (D : Derivation O B B) : Derivation O B' B' where
  toFun b := e (D (e.symm b))
  map_add' a b := by simp
  map_smul' r b := by simp
  map_one_eq_zero' := by simp
  leibniz' a b := by
    change e (D (e.symm (a * b))) = a * e (D (e.symm b)) + b * e (D (e.symm a))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

def kaehlerLinearMapAlgHomDef {O B B' σ : Type} [CommRing O] [CommRing B] [CommRing B'] [Algebra O B] [Algebra O B']
    [Fintype σ] [DecidableEq σ] {f : σ → B} {W : B} (e : B ≃ₐ[O] B') (F : AuxNs60.AuxNs1260 O f W)
    {f' : σ → B'} {W' : B'} (hf : ∀ i, e (f i) = f' i) (hW : e W = W') : AuxNs60.AuxNs1260 O f' W' := by
  letI : Algebra B B' := e.toRingHom.toAlgebra
  haveI : IsScalarTower O B B' := IsScalarTower.of_algebraMap_eq fun o => (e.commutes o).symm
  refine
    { part := fun i => derivationAlgHomDef_31 e (F.part i)
      aux_sym_4559 := fun i j => ?_
      expand := fun b => ?_ }
  · change e (F.part i (e.symm (f' j))) = _
    rw [← hf j, AlgEquiv.symm_apply_apply, F.aux_sym_4559]
    split_ifs <;> simp [hW]
  · have h := congrArg (KaehlerDifferential.map O O B B') (F.expand (e.symm b))
    rw [LinearMap.map_smul, KaehlerDifferential.map_D, map_sum] at h
    simp only [LinearMap.map_smul, KaehlerDifferential.map_D] at h
    have hb : algebraMap B B' (e.symm b) = b := e.apply_symm_apply b
    rw [hb] at h
    rw [← hW]
    refine (algebraMap_smul B' W _).trans (h.trans (Finset.sum_congr rfl fun i _ => ?_))
    rw [← hf i, ← algebraMap_smul B' (F.part i (e.symm b))]
    rfl

theorem sum_eq_zero_of_ring_hom_finset_lem {K : Type} [Field K] [CharZero K] (σ : K →+* K) (S : Finset ℕ) :
    ∀ v : ℕ → K, (∀ m ∈ S, σ (v m) = 2 ^ m * v m) → ∑ m ∈ S, v m = 0 → ∀ m ∈ S, v m = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    intro v aux_sym_6589 hs
    rw [Finset.sum_insert ha] at hs
    have hS : ∑ m ∈ S, v m = -v a := by linear_combination hs
    have hu := ih (fun m => ((2 : K) ^ m - 2 ^ a) * v m) (fun m hm => by
        rw [map_mul, aux_sym_6589 m (Finset.mem_insert_of_mem hm)]
        simp only [map_sub, map_pow, map_ofNat]
        ring) (by
        have h1 : σ (∑ m ∈ S, v m) = ∑ m ∈ S, 2 ^ m * v m := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun m hm => aux_sym_6589 m (Finset.mem_insert_of_mem hm)
        have h2 : σ (v a) = 2 ^ a * v a := aux_sym_6589 a (Finset.mem_insert_self a S)
        simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← h1, hS, map_neg, h2]
        ring)
    have hS0 : ∀ m ∈ S, v m = 0 := fun m hm => by
      have aux_sym_10627 : m ≠ a := fun h => ha (h ▸ hm)
      have h2 : (2 : K) ^ m - 2 ^ a ≠ 0 := by
        rw [sub_ne_zero]
        intro h
        exact aux_sym_10627 (Nat.pow_right_injective le_rfl (by exact_mod_cast h))
      exact (mul_eq_zero.1 (hu m hm)).resolve_left h2
    have hva : v a = 0 := by
      rw [Finset.sum_eq_zero hS0] at hS
      linear_combination hS
    intro m hm
    rcases Finset.mem_insert.1 hm with rfl | hm
    · exact hva
    · exact hS0 m hm

theorem ideal_alg_hom_eq_lem_6 {R A A' ι : Type} [CommRing R] [CommRing A] [CommRing A'] [Algebra R A]
    [Algebra R A'] (e : A ≃ₐ[R] A') (v : ι → R)
    (h : Ideal.span (Set.range fun i => algebraMap R A (v i)) = ⊤) :
    Ideal.span (Set.range fun i => algebraMap R A' (v i)) = ⊤ := by
  have h' := congrArg (Ideal.map e) h
  rw [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at h'
  simpa [Function.comp_def, AlgEquiv.commutes] using h'

def AuxNs4417.idealLocalizationAlgHomDef_5 {c : ℕ} {B : Type} [CommRing B] [Algebra B (auxDef_9557 g)] (b : AuxNs4417 g M c B) :
    AuxNs4417 g M c (auxDef_3188 B (auxDef_9557 g)) where
  injective := Subtype.val_injective
  mem_range x := by
    obtain ⟨n, y, hn, hy⟩ := (alg_hom_iff_lem_49 B (auxDef_9557 g)).1 x.2
    obtain ⟨z, hz⟩ := b.mem_range y
    refine ⟨z / (n : FractionRing (aux_sym_765 g)), ?_⟩
    have hn' : (n : auxDef_9557 g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [map_div₀, map_natCast, hz, ← hy]
    change _ = x.1
    field_simp
  aux_sym_2710 := by
    have h := b.aux_sym_2710.map (algebraMap B (auxDef_3188 B (auxDef_9557 g)))
    rwa [map_ofNat] at h
  root := algebraMap B _ b.root
  alg_hom_complex_fld := b.alg_hom_complex_fld
  null a := algebraMap B _ (b.null a)
  alg_hom_fld_14 a := b.alg_hom_fld_14 a
  minor E := algebraMap B _ (b.minor E)
  alg_hom_fld_9 E := b.alg_hom_fld_9 E
  aux_sym_2128 := by
    rw [show Set.range (fun E => algebraMap B (auxDef_3188 B (auxDef_9557 g)) (b.minor E)) =
      algebraMap B _ '' Set.range b.minor from Set.range_comp _ _, ← Ideal.map_span, b.aux_sym_2128, Ideal.map_top]
  ideal_fld_2 s := by
    rw [show (fun a => algebraMap B (auxDef_3188 B (auxDef_9557 g)) (b.null a)) '' {a | auxDef_4810 a s} =
      algebraMap B _ '' (b.null '' {a | auxDef_4810 a s}) from Set.image_comp _ _ _, ← Ideal.map_span,
      b.ideal_fld_2 s, Ideal.map_top]

namespace AuxNs4691

variable (T : AuxNs4691 g M)

def idealRingHomDef_6 : T.cone.auxDef_10237 →+* auxDef_9557 g :=
  Ideal.Quotient.lift T.cone.I ((localizationRingHomDef_4 g).comp T.ρ) fun G hG => by
    rw [← T.ring_hom_fld_2, RingHom.mem_ker] at hG
    exact (congrArg (localizationRingHomDef_4 g) hG).trans (map_zero _)

instance : Algebra T.cone.auxDef_10237 (auxDef_9557 g) := T.idealRingHomDef_6.toAlgebra

theorem alg_hom_eq_of_mvpoly_lem_21 (G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 G) = localizationRingHomDef_4 g (T.ρ G) := rfl

theorem alg_hom_injective_lem : Function.Injective (algebraMap T.cone.auxDef_10237 (auxDef_9557 g)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hx' : localizationRingHomDef_4 g (T.ρ G) = 0 := hx
  have hG : T.ρ G = 0 := (map_eq_zero_iff _ (localizationRingHomDef_4 g).injective).1 hx'
  exact Ideal.Quotient.eq_zero_iff_mem.2 (T.ring_hom_fld_2 ▸ RingHom.mem_ker.2 hG)

theorem alg_hom_eq_of_mvpoly_lem_15 (G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 G) = ringHomDef_65 g (T.ρ G) := rfl

theorem alg_hom_eq_of_mvpoly_lem_16 (G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    ringHomDef_65 g (T.ρ G) = algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 G) := rfl

theorem alg_hom_ne_zero_lem_7 (k : Fin T.r) :
    algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (T.ch k)) ≠ 0 :=
  (map_ne_zero_iff _ T.alg_hom_injective_lem).2 fun h => T.fld_2481 k (Ideal.Quotient.eq_zero_iff_mem.1 h)

def aux_decl_360 (N : ℕ) (k : Fin T.r) : T.cone.auxDef_10237 := T.cone.aux_sym_4193 (C (N : ℤ) * T.ch k)

theorem alg_hom_lem_156 (N : ℕ) (k : Fin T.r) :
    algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.aux_decl_360 N k) =
      (N : auxDef_9557 g) * algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (T.ch k)) := by
  rw [aux_decl_360, show T.cone.aux_sym_4193 (C (N : ℤ) * T.ch k) = T.cone.aux_sym_4193 (C (N : ℤ)) * T.cone.aux_sym_4193 (T.ch k)
    from map_mul _ _ _, map_mul]
  congr 1
  have h := eq_intCast ((algebraMap T.cone.auxDef_10237 (auxDef_9557 g)).comp
    ((Ideal.Quotient.mk T.cone.I).comp (C : ℤ →+* MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ))) (N : ℤ)
  rw [RingHom.comp_apply, RingHom.comp_apply, Int.cast_natCast] at h
  exact h

theorem aux_ne_zero_lem_28 {N : ℕ} (hN : 0 < N) (k : Fin T.r) : T.aux_decl_360 N k ≠ 0 := by
  intro h
  have h' := congrArg (algebraMap T.cone.auxDef_10237 (auxDef_9557 g)) h
  rw [alg_hom_lem_156, map_zero] at h'
  exact mul_ne_zero (Nat.cast_ne_zero.2 hN.ne') (T.alg_hom_ne_zero_lem_7 k) h'

abbrev auxDef_8912 (N : ℕ) (k : Fin T.r) : Type := aux_decl_45 (auxDef_9557 g) (T.aux_decl_360 N k)

abbrev auxDef_386 (N : ℕ) (k : Fin T.r) : Type := auxDef_3188 (T.auxDef_8912 N k) (auxDef_9557 g)

theorem localization_lem {N : ℕ} (hN : 0 < N) (k : Fin T.r) :
    IsLocalization.Away (T.aux_decl_360 N k) (T.auxDef_8912 N k) :=
  aux_lem_14040 T.alg_hom_injective_lem (T.aux_ne_zero_lem_28 hN k)

def localizationAlgHomSubmonoidDef {N : ℕ} (hN : 0 < N) (k : Fin T.r) :
    T.cone.auxDef_11 (C (N : ℤ) * T.ch k) ≃ₐ[T.cone.auxDef_10237] T.auxDef_8912 N k :=
  haveI : IsLocalization.Away (T.cone.aux_sym_4193 (C (N : ℤ) * T.ch k)) (T.auxDef_8912 N k) :=
    T.localization_lem hN k
  IsLocalization.algEquiv (Submonoid.powers (T.cone.aux_sym_4193 (C (N : ℤ) * T.ch k))) _ _

theorem alg_hom_lem_52 (N : ℕ) (k : Fin T.r) (x : T.cone.auxDef_10237) :
    algebraMap (T.auxDef_8912 N k) (auxDef_9557 g) (algebraMap T.cone.auxDef_10237 (T.auxDef_8912 N k) x) =
      algebraMap T.cone.auxDef_10237 (auxDef_9557 g) x := rfl

theorem alg_hom_injective_lem_3 (N : ℕ) (k : Fin T.r) :
    Function.Injective (algebraMap (T.auxDef_8912 N k) (auxDef_9557 g)) := Subtype.val_injective

theorem alg_hom_lem_31 {N : ℕ} (hN : 0 < N) (k : Fin T.r) :
    IsUnit (algebraMap T.cone.auxDef_10237 (T.auxDef_8912 N k) (T.cone.aux_sym_4193 (T.ch k))) := by
  have : IsLocalization.Away (T.cone.aux_sym_4193 (C (N : ℤ) * T.ch k)) (T.auxDef_8912 N k) :=
    T.localization_lem hN k
  have h := IsLocalization.Away.algebraMap_isUnit (S := T.auxDef_8912 N k) (T.cone.aux_sym_4193 (C (N : ℤ) * T.ch k))
  rw [show T.cone.aux_sym_4193 (C (N : ℤ) * T.ch k) = T.cone.aux_sym_4193 (C (N : ℤ)) * T.cone.aux_sym_4193 (T.ch k)
    from map_mul _ _ _, map_mul] at h
  exact isUnit_of_mul_isUnit_right h

theorem alg_hom_mem_lem_74 {N : ℕ} (k : Fin T.r) (b : T.auxDef_8912 N k) :
    algebraMap (T.auxDef_8912 N k) (auxDef_9557 g) b ∈ (localizationRingHomDef_4 g).range := by
  obtain ⟨x, hx⟩ := b
  change x ∈ (localizationRingHomDef_4 g).range
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨(T.ρ (C (N : ℤ) * T.ch k))⁻¹, map_inv₀ _ _⟩
  | algebraMap r =>
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨T.ρ G, rfl⟩
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem alg_hom_eq_lem_418 {N : ℕ} (hN : 0 < N) (h : 2 * T.N₀ ∣ N) (k : Fin T.r) :
    ∃ B : AuxNs4417 g M T.c (T.auxDef_8912 N k),
      (∀ E, B.minor E = algebraMap _ _ (T.cone.aux_sym_4193 (T.D E))) ∧
      ∀ a, B.null a = algebraMap _ _ (T.cone.aux_sym_4193 (X (.inl (T.aux_sym_7857.symm a)))) := by
  have hN₀ : T.N₀ ∣ N := (dvd_mul_left T.N₀ 2).trans h
  obtain ⟨m, hm⟩ := (dvd_mul_right 2 T.N₀).trans h
  have := T.localization_lem hN k
  let null : aux_sym_10374 g M → T.auxDef_8912 N k :=
    fun a => algebraMap _ _ (T.cone.aux_sym_4193 (X (.inl (T.aux_sym_7857.symm a))))
  have h_step_30039 : ∀ a, algebraMap (T.auxDef_8912 N k) (auxDef_9557 g) (null a) = algHomComplexDef_19 g (aux_sym_3115 M a) := by
    intro a
    rw [alg_hom_lem_52, alg_hom_eq_of_mvpoly_lem_15, T.alg_hom_fld_23, Equiv.apply_symm_apply, alg_hom_eq_lem_237]
  refine ⟨{
    injective := T.alg_hom_injective_lem_3 N k
    mem_range := T.alg_hom_mem_lem_74 k
    aux_sym_2710 := ?_
    root := algebraMap _ _ (T.cone.aux_sym_4193 T.root)
    alg_hom_complex_fld := ?_
    null := null
    alg_hom_fld_14 := h_step_30039
    minor := fun E => algebraMap _ _ (T.cone.aux_sym_4193 (T.D E))
    alg_hom_fld_9 := ?_
    aux_sym_2128 := ideal_alg_hom_eq_lem_6 (T.localizationAlgHomSubmonoidDef hN k) _ (T.aux_sym_8416 N hN₀ k)
    ideal_fld_2 := ?_ }, fun E => rfl, fun a => rfl⟩
  · have hu := IsLocalization.Away.algebraMap_isUnit (S := T.auxDef_8912 N k) (T.aux_decl_360 N k)
    have h2 : T.aux_decl_360 N k = 2 * T.cone.aux_sym_4193 (C (m : ℤ) * T.ch k) := by
      rw [aux_decl_360, hm, ← map_ofNat (Ideal.Quotient.mk T.cone.I) 2, ← map_mul]
      congr 1
      rw [← mul_assoc, ← map_ofNat (C : ℤ →+* MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) 2, ← map_mul]
      push_cast
      rfl
    have h3 := congrArg (algebraMap T.cone.auxDef_10237 (T.auxDef_8912 N k)) h2
    rw [map_mul, map_ofNat] at h3
    rw [h3] at hu
    exact isUnit_of_mul_isUnit_left hu
  · rw [alg_hom_lem_52, alg_hom_eq_of_mvpoly_lem_15, T.alg_hom_complex_fld_2, alg_hom_complex_eq_lem_12]
  · intro E
    rw [alg_hom_lem_52, alg_hom_eq_of_mvpoly_lem_15, T.alg_hom_fld_6, map_mul, map_natCast, alg_hom_eq_lem_237]
  · intro s
    obtain ⟨n, hn, hρ⟩ := T.fld_132 k
    have hch : algebraMap T.cone.auxDef_10237 (T.auxDef_8912 N k) (T.cone.aux_sym_4193 (T.ch k)) =
        ∑ σ, (n σ : T.auxDef_8912 N k) * ∏ t, null (σ t) := by
      apply T.alg_hom_injective_lem_3 N k
      rw [alg_hom_lem_52, alg_hom_eq_of_mvpoly_lem_15, hρ, map_sum, map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_mul, map_mul, map_intCast, map_intCast, map_prod, alg_hom_eq_lem_237, prodDef_72]
      simp only [h_step_30039, SubmonoidClass.coe_finsetProd, map_prod]
    refine Ideal.eq_top_of_isUnit_mem _ ?_ (T.alg_hom_lem_31 hN k)
    rw [hch]
    refine Ideal.sum_mem _ fun σ _ => ?_
    by_cases hσ : n σ = 0
    · simp [hσ]
    have aux_sym_5649 := hn σ hσ
    let t : aux_sym_10374 g 2 :=
      (fun j => ⟨(s.1 j : ℕ) % 2, Nat.mod_lt _ two_pos⟩, fun j => ⟨(s.2 j : ℕ) % 2, Nat.mod_lt _ two_pos⟩)
    have hst : auxDef_4810 (σ t) s := fun j => ⟨(aux_sym_5649 t j).1, (aux_sym_5649 t j).2⟩
    refine Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ t)) ?_)
    exact Ideal.subset_span ⟨σ t, hst, rfl⟩

theorem aux_nonempty_lem_108 {N : ℕ} (hN : 0 < N) (h : 2 * T.N₀ ∣ N) (k : Fin T.r) :
    Nonempty (AuxNs4417 g M T.c (T.auxDef_386 N k)) :=
  ⟨(T.alg_hom_eq_lem_418 hN h k).choose.idealLocalizationAlgHomDef_5⟩

theorem aux_iff_lem_919 {N : ℕ} (hN : 0 < N) (k : Fin T.r) {x : auxDef_9557 g} :
    x ∈ auxDef_3188 (T.auxDef_8912 N k) (auxDef_9557 g) ↔ ∃ (m : ℕ) (F : aux_sym_765 g), F ∈ aux_sym_7552 g M ∧
      x * localizationRingHomDef_4 g (T.ρ (T.ch k)) ^ m = algHomComplexDef_19 g F := by
  have := T.localization_lem hN k
  have hch := T.alg_hom_ne_zero_lem_7 k
  have hN' : (N : auxDef_9557 g) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  change _ ↔ ∃ (m : ℕ) (F : aux_sym_765 g), F ∈ aux_sym_7552 g M ∧
    x * algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (T.ch k)) ^ m = algHomComplexDef_19 g F
  constructor
  · intro hx
    obtain ⟨n, b, hn, hb⟩ := (alg_hom_iff_lem_49 _ _).1 hx
    obtain ⟨j, r, hr⟩ := IsLocalization.Away.surj (T.aux_decl_360 N k) b
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hr' := congrArg (algebraMap (T.auxDef_8912 N k) (auxDef_9557 g)) hr
    rw [map_mul, map_pow, alg_hom_lem_52, alg_hom_lem_52, alg_hom_lem_156] at hr'
    obtain ⟨m', F, hF, h_step_52251⟩ := T.aux_sym_9397 G k
    have h_step_45516 := congrArg (ringHomDef_65 g) h_step_52251
    rw [map_mul, map_pow, alg_hom_eq_lem_237, alg_hom_eq_of_mvpoly_lem_16, alg_hom_eq_of_mvpoly_lem_16] at h_step_45516
    have hn' : (n : auxDef_9557 g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    refine ⟨j + m', ((n : ℚ) * N ^ j)⁻¹ • F, Subalgebra.smul_mem _ hF _, ?_⟩
    rw [map_rat_smul, Rat.smul_def]
    push_cast
    field_simp
    linear_combination (↑N * algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (T.ch k))) ^ j *
      algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (T.ch k)) ^ m' * hb +
      algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (T.ch k)) ^ m' * hr' + h_step_45516
  · rintro ⟨m, F, hF, hx⟩
    obtain ⟨n, G, hn, hG⟩ := T.mvpoly_fld_3 F hF
    have hG' : algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 G) = n * algHomComplexDef_19 g F := by
      rw [alg_hom_eq_of_mvpoly_lem_15, hG, map_mul, map_natCast, alg_hom_eq_lem_237]
    have hn' : (n : auxDef_9557 g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    let aux_sym_3037 : T.auxDef_8912 N k :=
      ⟨(algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.aux_decl_360 N k))⁻¹, Algebra.subset_adjoin rfl⟩
    have hmem : (n : auxDef_9557 g)⁻¹ * algebraMap (T.auxDef_8912 N k) (auxDef_9557 g)
        (algebraMap _ _ (T.cone.aux_sym_4193 G) * ((N : T.auxDef_8912 N k) * aux_sym_3037) ^ m) ∈
          auxDef_3188 (T.auxDef_8912 N k) (auxDef_9557 g) :=
      mul_mem (Algebra.subset_adjoin ⟨n, rfl⟩) (Subalgebra.algebraMap_mem _ _)
    convert hmem using 1
    have hd : algebraMap (T.auxDef_8912 N k) (auxDef_9557 g) aux_sym_3037 =
        ((N : auxDef_9557 g) * algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (T.ch k)))⁻¹ := by
      change (algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.aux_decl_360 N k))⁻¹ = _
      rw [alg_hom_lem_156]
    rw [map_mul, map_pow, map_mul, map_natCast, hd, alg_hom_lem_52, hG']
    have h_step_55367 : (N : auxDef_9557 g) * ((N : auxDef_9557 g) *
        algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (T.ch k)))⁻¹ =
        (algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (T.ch k)))⁻¹ := by
      field_simp
    rw [h_step_55367, ← hx, inv_pow]
    field_simp

theorem ideal_alg_hom_eq_lem_9 {N : ℕ} (hN : 0 < N) (h : T.N₀ ∣ N) (k : Fin T.r) :
    Ideal.span (Set.range fun f => algebraMap _ (T.auxDef_8912 N k) (T.cone.aux_sym_4193 (T.cone.W f))) = ⊤ :=
  ideal_alg_hom_eq_lem_6 (T.localizationAlgHomSubmonoidDef hN k) _ (T.aux_sym_2451 N h k)

theorem aux_lem_23082 {N : ℕ} (hN : 0 < N) (h : T.N₀ ∣ N) (k : Fin T.r) :
    Algebra.FormallySmooth ℤ (T.auxDef_8912 N k) :=
  haveI := T.smooth N h k
  Algebra.FormallySmooth.of_equiv ((T.localizationAlgHomSubmonoidDef hN k).restrictScalars ℤ)

theorem alg_hom_nonempty_lem_3 {N : ℕ} (hN : 0 < N) (h : T.N₀ ∣ N) (k : Fin T.r) {f : T.cone.Φ}
    (hf : T.cone.W f ∉ T.cone.I) : Nonempty (AuxNs60.AuxNs1260 ℤ
      (fun s => algebraMap _ (T.auxDef_8912 N k) (T.cone.aux_sym_4193 (X (.inl (T.aux_sym_7857.symm (T.aux_sym_3847 f s))))))
      (algebraMap _ (T.auxDef_8912 N k) (T.cone.aux_sym_4193 (T.cone.W f)))) :=
  ⟨kaehlerLinearMapAlgHomDef ((T.localizationAlgHomSubmonoidDef hN k).restrictScalars ℤ) (T.aux_sym_9004 N h k f hf)
    (fun _ => (T.localizationAlgHomSubmonoidDef hN k).commutes _) ((T.localizationAlgHomSubmonoidDef hN k).commutes _)⟩

theorem alg_hom_eq_of_mvpoly_ring_hom_lem {σ : auxDef_9557 g →+* auxDef_9557 g}
    (hσ : ∀ (d : ℕ) (F : aux_sym_765 g), AuxNs6355 d F → σ (algHomComplexDef_19 g F) = 2 ^ d * algHomComplexDef_19 g F)
    {d : ℕ} {G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ} (hG : G.IsWeightedHomogeneous T.cone.aux_sym_257 d) :
    σ (algebraMap _ (auxDef_9557 g) (T.cone.aux_sym_4193 G)) = 2 ^ d * algebraMap _ (auxDef_9557 g) (T.cone.aux_sym_4193 G) := by
  obtain ⟨e, P, Q, hQ, hP, hQf, hPQ⟩ := T.mvpoly_fld_8 G d hG
  have h1 := congrArg (ringHomDef_65 g) hPQ
  rw [map_mul, alg_hom_eq_lem_237, alg_hom_eq_lem_237] at h1
  have hQ' : algHomComplexDef_19 g Q ≠ 0 := fun h0 => hQ (aux_injective_lem_72 (h0.trans (map_zero _).symm))
  have h2 := congrArg σ h1
  rw [map_mul, hσ _ _ hQf, hσ _ _ hP] at h2
  rw [alg_hom_eq_of_mvpoly_lem_15]
  have h3 : (σ (ringHomDef_65 g (T.ρ G)) - 2 ^ d * ringHomDef_65 g (T.ρ G)) * (2 ^ e * algHomComplexDef_19 g Q) = 0 := by
    rw [pow_add] at h2
    linear_combination h2 - 2 ^ d * 2 ^ e * h1
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact sub_eq_zero.1 h4
  · exact absurd h4 (mul_ne_zero (pow_ne_zero _ two_ne_zero) hQ')

theorem mvpoly_eq_of_ring_hom_alg_hom_lem {σ : auxDef_9557 g →+* auxDef_9557 g}
    (hσ : ∀ (d : ℕ) (F : aux_sym_765 g), AuxNs6355 d F → σ (algHomComplexDef_19 g F) = 2 ^ d * algHomComplexDef_19 g F)
    {d : ℕ} {r : T.cone.auxDef_10237}
    (hr : σ (algebraMap _ (auxDef_9557 g) r) = 2 ^ d * algebraMap _ (auxDef_9557 g) r) :
    ∃ G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ, G.IsWeightedHomogeneous T.cone.aux_sym_257 d ∧ T.cone.aux_sym_4193 G = r := by
  obtain ⟨G₀, rfl⟩ := Ideal.Quotient.mk_surjective r
  set D := max (weightedTotalDegree T.cone.aux_sym_257 G₀) d
  have hsum : G₀ = ∑ m ∈ Finset.range (D + 1), weightedHomogeneousComponent T.cone.aux_sym_257 m G₀ := by
    conv_lhs => rw [← sum_weightedHomogeneousComponent T.cone.aux_sym_257 G₀]
    refine finsum_eq_sum_of_support_subset _ fun m hm => ?_
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h'
    exact hm (weightedHomogeneousComponent_eq_zero _ _ (by omega))
  refine ⟨weightedHomogeneousComponent T.cone.aux_sym_257 d G₀,
    weightedHomogeneousComponent_isWeightedHomogeneous _ _, T.alg_hom_injective_lem ?_⟩
  let y : ℕ → auxDef_9557 g := fun m =>
    algebraMap _ _ (T.cone.aux_sym_4193 (weightedHomogeneousComponent T.cone.aux_sym_257 m G₀))
  have hy : ∀ m, σ (y m) = 2 ^ m * y m := fun m =>
    T.alg_hom_eq_of_mvpoly_ring_hom_lem hσ (weightedHomogeneousComponent_isWeightedHomogeneous _ _)
  have hx : algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (Ideal.Quotient.mk T.cone.I G₀) =
      ∑ m ∈ Finset.range (D + 1), y m := by
    conv_lhs => rw [hsum]
    simp only [y, map_sum]
  have h_step_17771 : d ∈ Finset.range (D + 1) := Finset.mem_range.2 (by omega)
  have h0 := sum_eq_zero_of_ring_hom_finset_lem σ (Finset.range (D + 1))
    (fun m => y m - if m = d then algebraMap _ _ (Ideal.Quotient.mk T.cone.I G₀) else 0)
    (fun m _ => by
      split_ifs with h_step_23904
      · subst h_step_23904
        rw [map_sub, hy, hr]
        ring
      · simpa using hy m)
    (by simp [Finset.sum_sub_distrib, h_step_17771, ← hx])
    d h_step_17771
  simpa [sub_eq_zero] using h0

end AuxNs4691

end aux_sym_5167.aux_sym_6953
