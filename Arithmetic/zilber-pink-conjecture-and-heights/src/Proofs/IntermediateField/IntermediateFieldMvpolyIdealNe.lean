import Mathlib
import Proofs.NumberField.NumberFieldMvpolyFinrank47
import Proofs.Galois.GaloisIntermediateFieldNumberField12
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealIff

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs4326.aux_sym_7320

open aux_sym_2662.S.IntermediateFieldMvpolyNs13 AlgebraicIndependent

noncomputable section

theorem aux_ne_lem_19 {C F ι : Type} [Field C] [Field F] [Algebra C F] [Finite ι] (x : ι → F) :
    aux_sym_2662.aux_sym_332 C (Set.range x) ≠ ⊤ :=
  ne_top_of_le_ne_top (Set.finite_range x).encard_lt_top.ne
    ((AlgebraicIndependent.matroid C F).eRk_le_encard _)

theorem aux_eq_lem_7652 {C F ι : Type} [Field C] [Field F] [Algebra C F] [Finite ι] (x : ι → F) :
    ((AuxNs4326.aux_sym_7125 C x : ℕ) : ℕ∞) = aux_sym_2662.aux_sym_332 C (Set.range x) :=
  ENat.coe_toNat (aux_ne_lem_19 x)

theorem le_of_mvpoly_aeval_lem_5 {C E E' ι : Type} [Field C] [Field E] [Field E'] [Algebra C E] [Algebra C E']
    [Finite ι] (x : ι → E) (y : ι → E')
    (h : ∀ G : MvPolynomial ι C, MvPolynomial.aeval x G = 0 → MvPolynomial.aeval y G = 0) :
    AuxNs4326.aux_sym_7125 C y ≤ AuxNs4326.aux_sym_7125 C x := by
  have key : aux_sym_2662.aux_sym_332 C (Set.range y) ≤ aux_sym_2662.aux_sym_332 C (Set.range x) := by
    show (AlgebraicIndependent.matroid C E').eRk (Set.range y) ≤
      (AlgebraicIndependent.matroid C E).eRk (Set.range x)
    rw [← Set.image_univ, ← Set.image_univ, ← Matroid.eRk_comap, ← Matroid.eRk_comap]
    obtain ⟨I, hI⟩ := ((AlgebraicIndependent.matroid C E').comap y).exists_isBasis' Set.univ
    rw [← hI.encard_eq_eRk]
    have hy := (comap_iff_lem (C := C) y I).1 hI.indep
    rw [mvpoly_aeval_iff_lem_14] at hy
    have hind : ((AlgebraicIndependent.matroid C E).comap x).Indep I := by
      rw [comap_iff_lem, mvpoly_aeval_iff_lem_14]
      exact fun p hp => hy p (h _ hp)
    exact hind.encard_le_eRk_of_subset (Set.subset_univ I)
  have h2 : ((AuxNs4326.aux_sym_7125 C y : ℕ) : ℕ∞) ≤ ((AuxNs4326.aux_sym_7125 C x : ℕ) : ℕ∞) := by
    rw [aux_eq_lem_7652, aux_eq_lem_7652]; exact key
  exact_mod_cast h2

theorem intermediate_field_finset_eq_lem_2 : ∀ (C E ι : Type) [Field C] [Field E] [Algebra C E] [Fintype ι] (x : ι → E),
    ∃ I : Finset ι, I.card = AuxNs4326.aux_sym_7125 C x ∧ AlgebraicIndependent C (fun i : I => x i) ∧
      ∀ i, IsAlgebraic (IntermediateField.adjoin C (Set.range fun i : I => x i)) (x i) := by
  intro C E ι _ _ _ _ x
  classical
  obtain ⟨I, hI⟩ := ((AlgebraicIndependent.matroid C E).comap x).exists_isBasis' Set.univ
  have hfin : I.Finite := Set.toFinite I
  rw [← hfin.coe_toFinset] at hI
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · have h1 := hI.encard_eq_eRk
    rw [Matroid.eRk_comap, Set.image_univ, Set.encard_coe_eq_coe_finsetCard] at h1
    have h2 : ((hfin.toFinset.card : ℕ) : ℕ∞) = ((AuxNs4326.aux_sym_7125 C x : ℕ) : ℕ∞) := by
      rw [aux_eq_lem_7652]; exact h1
    exact_mod_cast h2
  · exact (comap_iff_lem (C := C) x _).1 hI.indep
  · intro i
    have hi : i ∈ ((AlgebraicIndependent.matroid C E).comap x).closure (hfin.toFinset : Set ι) := by
      rw [hI.closure_eq_closure]
      exact ((AlgebraicIndependent.matroid C E).comap x).subset_closure Set.univ (by simp)
        (Set.mem_univ i)
    rw [Matroid.comap_closure_eq, Set.mem_preimage, aux_sym_2662.S.IntermediateFieldMvpolyNs13.aux_sym_315] at hi
    have hr : (Set.range fun i : hfin.toFinset => x i) = x '' (hfin.toFinset : Set ι) := by
      ext z; simp
    rw [hr]; exact hi

theorem intermediate_field_mem_lem_6 {K E ι κ : Type} [Field K] [Field E] [Algebra K E] [Fintype ι]
    (y : ι → E) (b : κ → ι → ℤ) (l : κ) :
    AuxNs4326.aux_sym_9569 b y l ∈ IntermediateField.adjoin K (Set.range y) := by
  unfold AuxNs4326.aux_sym_9569 AuxNs4326.aux_sym_6281
  exact prod_mem fun i _ => zpow_mem (IntermediateField.subset_adjoin K (Set.range y) (Set.mem_range_self i)) _

theorem intermediate_field_le_lem : ∀ (C E ι κ π : Type) [Field C] [Field E] [CharZero C] [CharZero E] [Algebra C E]
    [Fintype ι] [Fintype κ] [Fintype π] (p : π → E) (y : ι → E) (b : κ → ι → ℤ),
    (∀ l, AuxNs4326.aux_sym_9569 b y l ∈ IntermediateField.adjoin C (Set.range p)) →
      AuxNs4326.aux_sym_7125 C (Sum.elim p y) + AuxNs4326.aux_sym_7125 ℚ (AuxNs4326.aux_sym_9569 b y) ≤ AuxNs4326.aux_sym_7125 C p + AuxNs4326.aux_sym_7125 ℚ y := by
  intro C E ι κ π _ _ _ _ _ _ _ _ p y b hb
  obtain ⟨K1, hK1⟩ : ∃ K : IntermediateField ℚ E,
      K = IntermediateField.adjoin ℚ (Set.range (AuxNs4326.aux_sym_9569 b y)) := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K : IntermediateField C E, K = IntermediateField.adjoin C (Set.range p) :=
    ⟨_, rfl⟩
  have hsub : ∀ a : E, a ∈ K1 → a ∈ K2 := by
    intro a ha
    rw [hK1] at ha
    rw [hK2]
    have hle : (IntermediateField.adjoin ℚ (Set.range (AuxNs4326.aux_sym_9569 b y)) : Set E) ⊆
        (IntermediateField.adjoin C (Set.range p) : Set E) := by
      rw [IntermediateField.adjoin_subset_adjoin_iff]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨q, rfl⟩
        rw [eq_ratCast]
        exact SubfieldClass.ratCast_mem (IntermediateField.adjoin C (Set.range p)) q
      · rintro _ ⟨l, rfl⟩
        exact hb l
    exact hle ha
  let _i1 : Algebra K1 K2 := RingHom.toAlgebra
    { toFun := fun a => ⟨a.1, hsub a.1 a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have _i2 : IsScalarTower K1 K2 E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hc1 := aux_lem_31434 C E (Set.range y) (Set.range p)
  rw [← hK2] at hc1
  have aux_sym_514 := aux_lem_31434 ℚ E (Set.range y) (Set.range (AuxNs4326.aux_sym_9569 b y))
  rw [← hK1] at aux_sym_514
  have hb2 := aux_lem_24910 ℚ E (Set.range (AuxNs4326.aux_sym_9569 b y)) (Set.range y) (by
    rintro _ ⟨l, rfl⟩
    have hm := intermediate_field_mem_lem_6 (K := ℚ) y b l
    exact (isAlgebraic_algebraMap (⟨_, hm⟩ : IntermediateField.adjoin ℚ (Set.range y))))
  have hd := aux_lem_20051 K1 K2 E (Set.range y)
  have hfin : ((AuxNs4326.aux_sym_7125 C (Sum.elim p y) : ℕ) : ℕ∞) + ((AuxNs4326.aux_sym_7125 ℚ (AuxNs4326.aux_sym_9569 b y) : ℕ) : ℕ∞) ≤
      ((AuxNs4326.aux_sym_7125 C p : ℕ) : ℕ∞) + ((AuxNs4326.aux_sym_7125 ℚ y : ℕ) : ℕ∞) := by
    rw [aux_eq_lem_7652, aux_eq_lem_7652, aux_eq_lem_7652, aux_eq_lem_7652, Set.Sum.elim_range, Set.union_comm, hc1, ← hb2,
      Set.union_comm, aux_sym_514]
    calc aux_sym_2662.aux_sym_332 C (Set.range p) + aux_sym_2662.aux_sym_332 K2 (Set.range y) + aux_sym_2662.aux_sym_332 ℚ (Set.range (AuxNs4326.aux_sym_9569 b y))
        ≤ aux_sym_2662.aux_sym_332 C (Set.range p) + aux_sym_2662.aux_sym_332 K1 (Set.range y) + aux_sym_2662.aux_sym_332 ℚ (Set.range (AuxNs4326.aux_sym_9569 b y)) := by
          gcongr
      _ = aux_sym_2662.aux_sym_332 C (Set.range p) + (aux_sym_2662.aux_sym_332 ℚ (Set.range (AuxNs4326.aux_sym_9569 b y)) + aux_sym_2662.aux_sym_332 K1 (Set.range y)) := by
          ring
  exact_mod_cast hfin

theorem aux_lem_655 {ι : Type} (G : MvPolynomial ι ℚ) : ∃ N : ℕ, 0 < N ∧
    ∃ G' : MvPolynomial ι ℤ, MvPolynomial.map (Int.castRingHom ℚ) G' = MvPolynomial.C (N : ℚ) * G := by
  classical
  refine ⟨∏ c ∈ G.support, (G.coeff c).den, Finset.prod_pos (fun c _ => (G.coeff c).den_pos), ?_⟩
  have hmem : MvPolynomial.C ((∏ c ∈ G.support, (G.coeff c).den : ℕ) : ℚ) * G ∈
      Set.range (MvPolynomial.map (Int.castRingHom ℚ) : MvPolynomial ι ℤ → MvPolynomial ι ℚ) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro q hq
    obtain ⟨c, hc, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hq
    rw [MvPolynomial.coeff_C_mul]
    by_cases h0 : G.coeff c = 0
    · exact ⟨0, by simp [h0]⟩
    · have hcs : c ∈ G.support := MvPolynomial.mem_support_iff.mpr h0
      obtain ⟨M, hM⟩ := Finset.dvd_prod_of_mem (fun c => (G.coeff c).den) hcs
      refine ⟨(M : ℤ) * (G.coeff c).num, ?_⟩
      rw [hM, eq_intCast]
      push_cast
      rw [← Rat.mul_den_eq_num (G.coeff c)]
      ring
  obtain ⟨G', hG'⟩ := hmem
  exact ⟨G', hG'⟩

theorem mvpoly_aeval_iff_lem_16 {E E' ι : Type} [Field E] [Field E'] [CharZero E] [CharZero E']
    (x : ι → E) (y : ι → E')
    (h : ∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval x G = 0 ↔ MvPolynomial.aeval y G = 0)
    (G : MvPolynomial ι ℚ) : MvPolynomial.aeval x G = 0 ↔ MvPolynomial.aeval y G = 0 := by
  obtain ⟨N, hN, G', hG'⟩ := aux_lem_655 G
  have ex : ∀ {F : Type} [Field F] [CharZero F] (z : ι → F),
      MvPolynomial.aeval z G = 0 ↔ MvPolynomial.aeval z G' = 0 := by
    intro F _ _ z
    have e1 : MvPolynomial.aeval z (MvPolynomial.map (Int.castRingHom ℚ) G') =
        MvPolynomial.aeval z G' := by
      rw [show (Int.castRingHom ℚ) = algebraMap ℤ ℚ from rfl, MvPolynomial.aeval_map_algebraMap]
    rw [hG', map_mul, MvPolynomial.aeval_C] at e1
    rw [← e1]
    have hN' : (algebraMap ℚ F (N : ℚ)) ≠ 0 := by
      rw [map_natCast]; exact_mod_cast hN.ne'
    constructor
    · intro h0; rw [h0, mul_zero]
    · intro h0; exact (mul_eq_zero.mp h0).resolve_left hN'
  rw [ex x, ex y]
  exact h G'

theorem mvpoly_aeval_iff_lem_2 : ∀ (E E' ι κ : Type) [Field E] [Field E'] [CharZero E] [CharZero E'] [Fintype ι]
    [Fintype κ] (x : ι → E) (y : ι → E') (b : κ → ι → ℤ),
    (∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval x G = 0 ↔ MvPolynomial.aeval y G = 0) →
      AuxNs4326.aux_sym_7125 ℚ (AuxNs4326.aux_sym_9569 b x) = AuxNs4326.aux_sym_7125 ℚ (AuxNs4326.aux_sym_9569 b y) ∧ AuxNs4326.aux_sym_7125 ℚ x = AuxNs4326.aux_sym_7125 ℚ y := by
  intro E E' ι κ _ _ _ _ _ _ x y b h
  have hQ := mvpoly_aeval_iff_lem_16 x y h
  let aux_sym_3354 : MvPolynomial ι ℚ →ₐ[ℚ] E := MvPolynomial.aeval x
  let I : Ideal (MvPolynomial ι ℚ) := RingHom.ker aux_sym_3354
  haveI : I.IsPrime := RingHom.ker_isPrime aux_sym_3354
  let fx : (MvPolynomial ι ℚ ⧸ I) →ₐ[ℚ] E := Ideal.kerLiftAlg aux_sym_3354
  have hfx : Function.Injective fx := Ideal.kerLiftAlg_injective aux_sym_3354
  let aux_sym_10730 : (MvPolynomial ι ℚ ⧸ I) →ₐ[ℚ] E' := Ideal.Quotient.liftₐ I (MvPolynomial.aeval y)
    (fun a ha => (hQ a).1 (RingHom.mem_ker.mp ha))
  have h_step_27209 : ∀ q : MvPolynomial ι ℚ, aux_sym_10730 (Ideal.Quotient.mk I q) = MvPolynomial.aeval y q :=
    fun q => rfl
  have h_step_15725 : ∀ q : MvPolynomial ι ℚ, fx (Ideal.Quotient.mk I q) = MvPolynomial.aeval x q :=
    fun q => rfl
  have hfy : Function.Injective aux_sym_10730 := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [h_step_27209] at hr
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (RingHom.mem_ker.mpr ((hQ q).2 hr))
  let K := FractionRing (MvPolynomial ι ℚ ⧸ I)
  let h_step_6267 : K →ₐ[ℚ] E := IsFractionRing.liftAlgHom hfx
  let h_step_22595 : K →ₐ[ℚ] E' := IsFractionRing.liftAlgHom hfy
  let t : ι → K := fun i => algebraMap (MvPolynomial ι ℚ ⧸ I) K (Ideal.Quotient.mk I (MvPolynomial.X i))
  have htx : ∀ i, h_step_6267 (t i) = x i := by
    intro i
    simp only [h_step_6267, t, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
    exact (h_step_15725 (MvPolynomial.X i)).trans (MvPolynomial.aeval_X x i)
  have h_step_40749 : ∀ i, h_step_22595 (t i) = y i := by
    intro i
    simp only [h_step_22595, t, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
    exact (h_step_27209 (MvPolynomial.X i)).trans (MvPolynomial.aeval_X y i)
  have transfer : ∀ {ν : Type} (u : ν → K),
      aux_sym_2662.aux_sym_332 ℚ (Set.range fun l => h_step_6267 (u l)) = aux_sym_2662.aux_sym_332 ℚ (Set.range fun l => h_step_22595 (u l)) := by
    intro ν u
    have hr := aux_sym_2662.S.IntermediateFieldMvpolyNs13.aux_lem_26782 ℚ E E' ν (fun l => h_step_6267 (u l)) (fun l => h_step_22595 (u l)) (fun G => by
      rw [← MvPolynomial.comp_aeval_apply, ← MvPolynomial.comp_aeval_apply,
        map_eq_zero_iff h_step_6267 h_step_6267.toRingHom.injective, map_eq_zero_iff h_step_22595 h_step_22595.toRingHom.injective])
      Set.univ
    simpa only [Set.image_univ] using hr
  have hpx : AuxNs4326.aux_sym_9569 b x = fun l => h_step_6267 (AuxNs4326.aux_sym_9569 b t l) := by
    funext l; simp only [AuxNs4326.aux_sym_9569, AuxNs4326.aux_sym_6281, map_prod, map_zpow₀, htx]
  have hpy : AuxNs4326.aux_sym_9569 b y = fun l => h_step_22595 (AuxNs4326.aux_sym_9569 b t l) := by
    funext l; simp only [AuxNs4326.aux_sym_9569, AuxNs4326.aux_sym_6281, map_prod, map_zpow₀, h_step_40749]
  have hx' : x = fun i => h_step_6267 (t i) := funext fun i => (htx i).symm
  have hy' : y = fun i => h_step_22595 (t i) := funext fun i => (h_step_40749 i).symm
  constructor
  · unfold AuxNs4326.aux_sym_7125; rw [hpx, hpy, transfer]
  · unfold AuxNs4326.aux_sym_7125; rw [hx', hy', transfer]

theorem aux_lem_16185 : AuxNs4326.aux_sym_6115 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C E E' ι _ _ _ _ _ _ x y h
    exact le_of_mvpoly_aeval_lem_5 x y h
  · intro E E' ι κ _ _ _ _ _ _ x y b _ _ h
    exact mvpoly_aeval_iff_lem_2 E E' ι κ x y b h
  · exact intermediate_field_le_lem
  · exact intermediate_field_finset_eq_lem_2

end

end AuxNs4326.aux_sym_7320
