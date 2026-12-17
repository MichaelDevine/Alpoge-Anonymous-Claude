import Proofs.Scheme.SchemeNumberFieldMatrix4

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P.SchemeMatrixNs
open AuxNs4536 CategoryTheory AlgebraicGeometry MonObj Matrix Multiplicative
open aux_sym_9078 (aux_sym_6975)
open aux_sym_9078.aux_sym_7320 (AuxStruct297)

theorem aux_eq_lem_5339 {I : Type} [Fintype I] [DecidableEq I] (n : ℕ+) (a b : Matrix I I aux_sym_6885) :
    aux_sym_3555 n (a * b) = aux_sym_3555 n a * aux_sym_3555 n b :=
  Matrix.map_mul (f := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp aux_sym_6885.subtype)

variable {K : aux_decl_563}

theorem aux_decl_411 (e : aux_sym_335 →+* ℂ) {k : AuxStruct297} (r : aux_sym_4831 k →* AuxNs181 K) (c : aux_sym_4831 k →* aux_sym_4831 k) (hr : AuxNs451 e r)
    (hc : complexDef_236 c) (s : aux_sym_4831 k) (x : aux_sym_335) (hx : complexDef_637 x) : r (c s) x = r s x := by
  obtain ⟨y, hy⟩ := hx
  have h : e (r s y) = starRingEnd ℂ (e (r s x)) := hy (e.comp (r s : aux_sym_335 →+* aux_sym_335))
  apply e.injective
  calc e (r (c s) x) = (c s).1 (e x) := hr _ _
    _ = starRingEnd ℂ (s.1 (starRingEnd ℂ (e x))) := hc _ _
    _ = starRingEnd ℂ (e (r s y)) := by rw [← hy e, hr]
    _ = e (r s x) := by rw [h, Complex.conj_conj]

theorem aux_sym_317 {A : AuxNs6036 K} {g : ℕ} (Φ : aux_sym_2504 A g) (e : aux_sym_335 →+* ℂ) {k : AuxStruct297} (r : aux_sym_4831 k →* AuxNs181 K)
    (c : aux_sym_4831 k →* aux_sym_4831 k) (hr : AuxNs451 e r) (hc : complexDef_236 c) (n : ℕ+) (p : aux_sym_6975 g → ZMod n)
    (hP : ∀ s : AuxNs181 K, (∀ x, complexDef_637 x → s x = x) → aux_sym_47 s (Φ.t n (ofAdd p)) = Φ.t n (ofAdd p)) (s : aux_sym_4831 k) :
    aux_sym_3555 n ((Φ.L.aux_sym_254 r).ρ (c s)) *ᵥ p = aux_sym_3555 n ((Φ.L.aux_sym_254 r).ρ s) *ᵥ p := by
  have hu : ∀ x, complexDef_637 x → ((r s)⁻¹ * r (c s)) x = x := fun x hx => by
    rw [AlgEquiv.mul_apply, aux_decl_411 e r c hr hc s x hx, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  have h1 : aux_sym_3555 n (Φ.L.ρ ((r s)⁻¹ * r (c s))) *ᵥ p = p := by
    have h := hP _ hu
    rw [Φ.law] at h
    exact ofAdd.injective ((Φ.aux_sym_6437 n).1 h)
  show aux_sym_3555 n (Φ.L.ρ (r (c s))) *ᵥ p = aux_sym_3555 n (Φ.L.ρ (r s)) *ᵥ p
  conv_lhs => rw [← mul_inv_cancel_left (r s) (r (c s))]
  rw [map_mul, aux_eq_lem_5339, ← Matrix.mulVec_mulVec, h1]

def aux_sym_297 (K : aux_decl_563) : Over.mk (schemeRingHomDef_27 (algebraMap K aux_sym_335)) ⟶ Over.mk (schemeRingHomDef_27 (RingHom.id K)) :=
  Over.homMk (schemeRingHomDef_27 (algebraMap K aux_sym_335)) (by simp [schemeRingHomDef_27])

theorem aux_lem_16450 {A : AuxNs6036 K} : Function.Injective fun P : A.AuxStruct13 (RingHom.id K) => aux_sym_297 K ≫ P := by
  intro P Q h
  haveI : Epi (schemeRingHomDef_27 (algebraMap K aux_sym_335)) := Flat.epi_of_flat_of_surjective _
  have h' : schemeRingHomDef_27 (algebraMap K aux_sym_335) ≫ P.left = schemeRingHomDef_27 (algebraMap K aux_sym_335) ≫ Q.left :=
    congrArg CommaMorphism.left h
  exact Over.OverMorphism.ext ((cancel_epi _).1 h')

theorem eq_of_ring_hom_lem_93 {A : AuxNs6036 K} (s : AuxNs181 K) (P : A.AuxStruct13 (RingHom.id K)) : aux_sym_47 s (aux_sym_297 K ≫ P) = aux_sym_297 K ≫ P := by
  unfold aux_sym_47
  rw [← Category.assoc]
  congr 1
  ext
  simp only [Over.comp_left, Over.homMk_left, aux_sym_297, schemeRingHomDef_27, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext s.commutes)

theorem of_ring_hom_lem_152 {A : AuxNs6036 K} (P : A.AuxStruct13 (RingHom.id K)) (h : IsOfFinOrder P) :
    IsOfFinOrder (aux_sym_297 K ≫ P) := by
  obtain ⟨n, hn, h_step_43576⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by rw [← MonObj.comp_pow, h_step_43576, MonObj.comp_one]⟩

end aux_sym_9716.P.SchemeMatrixNs

open AuxNs4536 CategoryTheory AlgebraicGeometry MonObj Matrix Multiplicative in
theorem aux_sym_9716.P.aux_sym_10353 : aux_sym_9716.cardDef_93 := by
  unfold aux_sym_9716.cardDef_93 aux_sym_9716.aux_sym_384
  intro K _ A _ e g Φ k r c X Y hr hc hXY ht
  obtain ⟨m, hm⟩ : ∃ m : ℕ+, (m : ℕ) = X.factorial := ⟨⟨X.factorial, Nat.factorial_pos X⟩, rfl⟩
  obtain ⟨N, aux_sym_6804, hNX, hN⟩ := ht m
  have key : ∀ P : aux_sym_9716.AuxStruct92 A, (∀ s : aux_sym_9716.AuxNs181 K, (∀ x, aux_sym_9716.complexDef_637 x → s x = x) → aux_sym_9716.aux_sym_47 s P = P) → ∀ n : ℕ+,
      P ^ (n : ℕ) = 1 → ∃ p, Φ.t n (ofAdd p) = P ∧
        ∀ s, aux_sym_9716.aux_sym_3555 n ((Φ.L.aux_sym_254 r).ρ (c s)) *ᵥ p = aux_sym_9716.aux_sym_3555 n ((Φ.L.aux_sym_254 r).ρ s) *ᵥ p := by
    intro P hfix n hn
    obtain ⟨p, hp⟩ := MonoidHom.mem_range.1 (((Φ.aux_sym_6437 n).2 P).2 hn)
    have hp' : Φ.t n (ofAdd (toAdd p)) = P := by simpa using hp
    exact ⟨toAdd p, hp', aux_sym_9716.P.SchemeMatrixNs.aux_sym_317 Φ e r c hr hc n _ (fun s hs => by rw [hp']; exact hfix s hs)⟩
  have hS : {P : aux_sym_9716.AuxStruct92 A | IsOfFinOrder P ∧ ∀ s : aux_sym_9716.AuxNs181 K, (∀ x, aux_sym_9716.complexDef_637 x → s x = x) → aux_sym_9716.aux_sym_47 s P = P} ⊆
      (fun p => Φ.t m (ofAdd p)) ''
        ↑(Fintype.piFinset fun _ : aux_sym_9078.aux_sym_6975 g => Finset.univ.filter fun x : ZMod m => N • x = 0) := by
    rintro P ⟨hf, hfix⟩
    obtain ⟨n0, aux_sym_1930⟩ : ∃ n0 : ℕ+, (n0 : ℕ) = orderOf P := ⟨⟨orderOf P, hf.orderOf_pos⟩, rfl⟩
    obtain ⟨p0, hp0, aux_sym_10642⟩ := key P hfix n0 (by rw [aux_sym_1930]; exact pow_orderOf_eq_one P)
    obtain ⟨aux_sym_3759, h_step_44196, h_step_5788, h0⟩ := ht n0
    have hP0 : P ^ aux_sym_3759 = 1 := by rw [← hp0, ← map_pow, ← ofAdd_nsmul, h0 p0 aux_sym_10642, ofAdd_zero, map_one]
    obtain ⟨j, hj⟩ := Nat.dvd_factorial h_step_44196 h_step_5788
    obtain ⟨p, hp, aux_sym_6589⟩ := key P hfix m (by rw [hm, hj, pow_mul, hP0, one_pow])
    refine ⟨p, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩), hp⟩
    have := congrFun (hN p aux_sym_6589) i
    simpa using this
  have aux_sym_514 : ((Fintype.piFinset fun _ : aux_sym_9078.aux_sym_6975 g => Finset.univ.filter fun x : ZMod m => N • x = 0).card : ℕ∞) ≤ Y := by
    have : (Fintype.piFinset fun _ : aux_sym_9078.aux_sym_6975 g => Finset.univ.filter fun x : ZMod m => N • x = 0).card ≤
        N ^ Fintype.card (aux_sym_9078.aux_sym_6975 g) := by
      rw [Fintype.card_piFinset, ← Finset.card_univ]
      refine Finset.prod_le_pow_card _ _ _ fun _ _ => ?_
      convert IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod m) aux_sym_6804 using 2
    exact_mod_cast this.trans ((Nat.pow_le_pow_left hNX _).trans hXY)
  have h1 : {P : aux_sym_9716.AuxStruct92 A | IsOfFinOrder P ∧ ∀ s : aux_sym_9716.AuxNs181 K, (∀ x, aux_sym_9716.complexDef_637 x → s x = x) → aux_sym_9716.aux_sym_47 s P = P}.encard
      ≤ Y :=
    (Set.encard_le_encard hS).trans ((Set.encard_image_le _ _).trans (by rw [Set.encard_coe_eq_coe_finsetCard]; exact aux_sym_514))
  refine ⟨h1, le_trans ?_ h1⟩
  have hinj : Set.InjOn (fun P : A.AuxStruct13 (RingHom.id K) => aux_sym_9716.P.SchemeMatrixNs.aux_sym_297 K ≫ P) {P | IsOfFinOrder P} :=
    fun _ _ _ _ h => aux_sym_9716.P.SchemeMatrixNs.aux_lem_16450 h
  rw [← hinj.encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨P, hP, rfl⟩
  exact ⟨aux_sym_9716.P.SchemeMatrixNs.of_ring_hom_lem_152 P hP, fun s _ => aux_sym_9716.P.SchemeMatrixNs.eq_of_ring_hom_lem_93 s P⟩
