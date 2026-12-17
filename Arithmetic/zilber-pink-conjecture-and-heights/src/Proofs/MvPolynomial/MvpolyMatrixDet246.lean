import Proofs.MvPolynomial.MvpolyPolyMatrix223
import Proofs.MvPolynomial.MvpolyPowerSeriesMatrixEqZero
import Proofs.MvPolynomial.MvpolyMatrixDetLe37
import Proofs.Polynomial.PolySubmoduleLinearMapEq7

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6522
open Matrix Filter aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_6424
open aux_sym_7836 (AuxNs4060)
variable {n l m p : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
  {t : Fin m → R} {η : R →+* S} {h : R} {M N : aux_sym_5046 n A}

theorem aux_sym_7723.aux_sym_4369 (r : aux_sym_7723 p t) : aux_sym_9612 p t := fun B _ I c aux_sym_6695 x τ s =>
  by simpa only [RingHom.ext_iff, RingHom.comp_apply, Ideal.Quotient.eq] using
    MvpolyMatrixNs36.aux_sym_9957 p m R t r.1 r.2.2 B I c aux_sym_6695 ((Ideal.Quotient.mk I).comp x) τ fun i => Ideal.Quotient.eq.2 (s i)
theorem aux_sym_7723.aux_decl_50 (r : aux_sym_7723 p t) : Prime (p : R) :=
  have := r.2.1
  have := (Ideal.Quotient.mk (Ideal.span {(p : R)})).domain_nontrivial
  (Ideal.span_singleton_prime r.1.1.ne_zero).1 ((Ideal.Quotient.isDomain_iff_prime _).1 r.2.1)
theorem aux_sym_7723.ideal_of_prime_lem (r : aux_sym_7723 p t) (hp : p.Prime) : CharP (R ⧸ Ideal.span {(p : R)}) p :=
  have := r.2.1
  (CharP.charP_iff_prime_eq_zero hp).2 ((Ideal.Quotient.eq_zero_iff_dvd _ _).2 dvd_rfl)
theorem aux_sym_9593.aux_sym_82 (P : Prime (p : R)) (c : aux_sym_9593 p η h) : ¬ (p : R) ∣ h := fun d => P.not_dvd_one (c.2.2.1 1
  ((map_natCast η p ▸ map_dvd η d).trans c.2.1.dvd))
theorem aux_lem_23468 : idealRingHomPrimeDef_3 := fun p m R _ t hp r => by
  have := Fact.mk hp
  have := r.ideal_of_prime_lem hp
  obtain ⟨pa, _, f, aux_sym_7073, aux_sym_8806⟩ := id r
  obtain ⟨_, _, -⟩ := aux_sym_8075 aux_sym_7073 aux_sym_8806
  have := pa.2
  obtain ⟨φ, ⟨e, -⟩, -⟩ := MvpolyMatrixNs36.aux_sym_9957 p m R t pa r.2.2 R _ this (Ideal.mem_span_singleton_self _)
    ((frobenius _ p).comp (Ideal.Quotient.mk _)) (fun i => t i ^ p) fun i => rfl
  refine ⟨r.aux_decl_50, (of_ideal_prime_lem_4 r.aux_decl_50 pa.1).1, (of_ideal_prime_lem_4 r.aux_decl_50 pa.1).2, r.aux_sym_4369, ⟨φ, fun f => Ideal.Quotient.eq.1
    (DFunLike.congr_fun e f)⟩, fun S _ η h c => ?_⟩
  obtain ⟨aux_sym_7635, aux_sym_4725⟩ := ideal_localization_injective_lem c.2.1 c.2.2.1 c.2.2.2
  let _ := (Ideal.quotientMap _ η (ideal_comap_le_of_ring_hom_lem_3 (p := p) η)).toAlgebra
  have r' : aux_sym_7723 p (η ∘ t) := ⟨c.1, IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le_nonZeroDivisors_of_noZeroDivisors
    (mt (Ideal.Quotient.eq_zero_iff_dvd _ _).1 (c.aux_sym_82 r.aux_decl_50))), _, RingHom.Etale.stableUnderComposition _ _ aux_sym_7073
      (Algebra.Etale.of_isLocalizationAway (Ideal.Quotient.mk _ h)), fun i => congrArg (Ideal.quotientMap _ η (ideal_comap_le_of_ring_hom_lem_3 η)) (aux_sym_8806 i)⟩
  refine ⟨r', (injective_iff_map_eq_zero _).2 fun z e => (ne_zero_of_ideal_lem_7 (π := (p : R))).1 z fun k =>
    aux_lem_2370 c.1.1 c.2.2.1 k z (e ▸ dvd_zero _), fun A _ I x _ aux_sym_6695 u => existsUnique_of_exists_of_unique ?_ fun y y' a b => ?_⟩
  · have u' : IsUnit (Ideal.quotientMap (I := .span {(p : R)}) I x ((Ideal.span_singleton_le_iff_mem _).2 (by simpa))
      (Ideal.Quotient.mk _ h)) := u.map (Ideal.Quotient.mk I)
    have k := fun z => IsLocalization.Away.lift_eq (S := S ⧸ Ideal.span {(p : S)}) _ u' (Ideal.Quotient.mk _ z)
    obtain ⟨y, ⟨aux_sym_2778, y2⟩, -⟩ := MvpolyMatrixNs36.aux_sym_9957 p m S _ c.1 r'.2.2 A I ‹_› aux_sym_6695 ((IsLocalization.Away.lift _ u').comp
      (Ideal.Quotient.mk (.span {(p : S)}))) (fun i => x (t i)) fun i => (k _).symm
    exact ⟨y, r.aux_sym_4369.ext aux_sym_6695 (fun z => Ideal.Quotient.eq.1 ((DFunLike.congr_fun aux_sym_2778 _).trans (k z))) y2⟩
  · have a : ∀ z, y (η z) = x z := DFunLike.congr_fun a
    have b : ∀ z, y' (η z) = x z := DFunLike.congr_fun b
    refine r'.aux_sym_4369.ext aux_sym_6695 (fun s => ?_) fun i => (a _).trans (b _).symm
    obtain ⟨k, z, w, e⟩ := c.2.2.2 s
    have e1 := congrArg y e
    have e2 := congrArg y' e
    simp only [map_sub, map_mul, map_pow, map_natCast, a, b] at e1 e2
    rw [← I.unit_mul_mem_iff_mem (u.pow k), show x h ^ k * (y s - y' s) = p * (y w - y' w) by linear_combination e1 - e2]
    exact I.mul_mem_right _ aux_sym_6695
theorem aux_sym_103 (hp : p.Prime) {t' : Fin m → S} (r : aux_sym_7723 p t') (e : aux_sym_9612 p t) (e' : aux_sym_9612 p (η ∘ t)) {φ : R →+* R} (c : Lift p φ) :
    ∃ φ', Lift p φ' ∧ φ'.comp η = η.comp φ := by
  obtain ⟨ψ, k⟩ := (aux_lem_23468 p m S t' hp r).2.2.2.2.1
  have := r.1.2
  obtain ⟨φ', ⟨a, b⟩, -⟩ := e' S _ this (Ideal.mem_span_singleton_self _) ψ (fun i => η (φ (t i))) fun i => by
    simpa using neg_mem (of_ring_hom_lem_98 (x := η) k c (t i))
  have k' : Lift p φ' := fun f => by simpa using add_mem (a f) (k f)
  exact ⟨φ', k', e.ext (Ideal.mem_span_singleton_self _) (of_ring_hom_lem_98 k' c) b⟩
theorem aux_lem_2257 (d : aux_sym_10287 A) (a : AuxNs6441 H μ M) : AuxNs6441 H μ (M.map d) := fun i j c => (congrArg d (a i j c)).trans (map_zero d)
theorem aux_lem_24708 : detIdealLocalRingDef_2 := fun _ _ H s => (aux_decl_173 s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R S _ _ a b η o _ r k o' ⟨e, he⟩ r' aux_sym_1524 aux_sym_4494 fl => by
  have := o'.pad.2
  have := Fact.mk hp
  have G := (g.2 p μ hp l w).2 S _ o'.pad.2 (Ideal.mem_span_singleton_self _)
  have J : IsUnit (of fun i j => b.d i (η (a.t j))).det := by
    refine isUnit_of_mul_isUnit_left (y := (of fun i j => (k⁻¹ *ᵥ fun c => η (a.A i c)) (e j).1).det) ?_
    rw [← det_mul]
    convert he using 2
    ext i j
    have q : ∀ v, (AuxNs51 H μ S *ᵥ ad H.L S v *ᵥ G.h) (e j).1 = v (e j).1 := fun v => by
      rw [L.aux_eq_lem_10312 _ G.h, G.aux_eq_lem_6403]; simp [AuxNs51, aux_sym_6867, mulVec_diagonal, (e j).2.1]
    have := congrArg (fun M => (AuxNs51 H μ S *ᵥ (k⁻¹ * M) *ᵥ G.h) (e j).1) (fl i)
    simp only [mul_add, nonsing_inv_mul_cancel_left _ _ (det_lem_27 aux_sym_1524), ← mul_assoc k⁻¹ _ k, (aux_lem_28887 aux_sym_1524).1.2,
      nonsing_inv_mul_cancel_right _ _ (det_lem_27 aux_sym_1524), add_mulVec, mulVec_add, G.aux_eq_zero_lem_1702 (aux_sym_3805 (aux_lem_100 aux_sym_4494 (det_lem_27 aux_sym_1524)) (aux_lem_2257 _ aux_sym_4494)),
      zero_add, q] at this
    simpa [o'.dt, mulVec_sum, mulVec_smul, mul_apply, ite_apply] using this.symm
  have e' : aux_sym_9612 p (η ∘ a.t) := o'.aux_sym_4369.aux_sym_7737 o'.dt J
  obtain ⟨-, _, f, aux_sym_7073, aux_sym_8806⟩ := id r
  obtain ⟨-, _, f', h_step_11368, ft'⟩ := id r'
  have := r'.ideal_of_prime_lem hp
  refine ⟨J, fun z d => by_contra fun c => ?_, fun φ => aux_sym_103 hp r' o.aux_sym_4369 e', fun V _ _ x x' _ u v =>
    (aux_sym_8075 h_step_11368 ft').2.2.1.elim fun _ y => e'.aux_decl_367 y u fun i => DFunLike.congr_fun v _⟩
  obtain ⟨Q, q, y⟩ := (aux_sym_8075 aux_sym_7073 aux_sym_8806).2.2.2 z c
  obtain ⟨u, v, y⟩ := Ideal.mem_span_pair.1 y
  refine e'.aux_lem_150 (Ideal.Quotient.mk (.span {(p : S)})) q ?_
  rw [show MvPolynomial.aeval (η ∘ a.t) Q = η (MvPolynomial.aeval a.t Q) from
    ((MvPolynomial.map_aeval _ η Q).trans (MvPolynomial.eval₂Hom_congr (Subsingleton.elim _ _) rfl rfl)).symm, ← y, map_add, map_mul, map_mul, map_natCast]
  exact dvd_add (d.mul_left _) (dvd_mul_left _ _)⟩

theorem eq_of_ring_hom_lem_375 (τ : A →+* S) : τ (aux_sym_4504.aux_decl_814 H μ M) = aux_sym_4504.aux_decl_814 H μ (M.map τ) := τ.map_det _
theorem aux_lem_21163 (c : ∀ i j k, H.wt i ⬝ᵥ μ = 1 → H.wt j ⬝ᵥ μ = 1 → H.wt k ⬝ᵥ μ ≠ 1 → M i k * N k j = 0) :
    aux_sym_4504.aux_decl_814 H μ (M * N) = aux_sym_4504.aux_decl_814 H μ M * aux_sym_4504.aux_decl_814 H μ N := (congrArg det (Matrix.ext fun i j => by
  rw [submatrix_apply, mul_apply, ← Fintype.sum_subtype_add_sum_subtype (H.wt · ⬝ᵥ μ = 1),
    Finset.sum_eq_zero (s := .univ) fun (k : {k // ¬ H.wt k ⬝ᵥ μ = 1}) _ => c _ _ _ i.2 j.2 k.2, add_zero]; rfl)).trans (det_mul _ _)
theorem aux_eq_lem_11653 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (f : AuxNs6441 H μ N) : aux_sym_4504.aux_decl_814 H μ (M * N) = aux_sym_4504.aux_decl_814 H μ M * aux_sym_4504.aux_decl_814 H μ N :=
  aux_lem_21163 fun _ j k _ a b => mul_eq_zero_of_right _ (f k j (by have := abs_le.1 (w k); omega))
theorem aux_lem_19832 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (a : auxDef_3608 H Λ M) (f : AuxNs6441 H μ M) : IsUnit (aux_sym_4504.aux_decl_814 H μ M) :=
  isUnit_of_mul_isUnit_right (x := aux_sym_4504.aux_decl_814 H μ M⁻¹) (by
    rw [← aux_eq_lem_11653 w f, nonsing_inv_mul _ (det_lem_27 a), aux_sym_4504.aux_decl_814, submatrix_one _ Subtype.val_injective, det_one]; exact isUnit_one)
theorem of_ideal_ring_hom_lem_4 {a : AuxStruct76 n m R} {I : Ideal A} {x : R →+* A} : aux_sym_6522 H a I x x 1 := by
  refine ⟨fun _ => by simp, fun J => if J = 0 then 1 else 0, fun J => ?_, fun j => (eventually_gt_atTop 0).mono fun N z r c => ?_⟩
  · by_cases c : J = 0
    · simp [c]
    · simp only [if_neg c, sub_self, smul_zero]; exact (aux_sym_8188.aux_eq_zero_lem_1742 c).symm
  · rw [Finset.sum_eq_single_of_mem 0 (by simpa using fun _ => z) fun J _ c => by simp only [if_neg c, zero_smul],
      show ((List.finRange m).flatMap fun i => List.replicate ((0 : Fin m → ℕ) i) i) = [] from
        List.flatMap_eq_nil_iff.2 fun _ _ => rfl]
    simp [aux_sym_4504.aux_sym_3864]
theorem aux_decl_336 : auxDef_11640 := fun _ _ H s => (aux_decl_173 s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ => by
  have o := aux_sym_3139 ok
  have p2 : p ≠ 2 := by have := (g.2 p μ hp l w).1; omega
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := ok.wn
  refine ⟨?_, fun φ x e => ⟨1, e ▸ of_ideal_ring_hom_lem_4, (one_mul _).symm⟩, ?_, fun f => ?_, fun u => ?_⟩
  · rintro m' b η k _ aux_sym_6407 fl ⟨Y₀, t₀, rfl⟩ cm B _ ψ x _ _ pa aux_sym_4565 ⟨Y₁, t₁, rfl⟩ ⟨Y₂, t₂, rfl⟩
    have h := of_prime_lem_49 hp p2 pa
    obtain ⟨Y₃, t₃, -⟩ := o.aux_exists_lem_380 hp h (x := (x.comp b.φ).comp η) (x' := (ψ.comp x).comp η) fun f => t₁.1 (η f)
    have z := of_ideal_ring_hom_lem_14 x (aux_le_lem x) t₀
    rw [AuxNs4985, (o.aux_exists_lem_380 hp h t₂.1).unique t₂ (o.aux_lem_31803 hp h z.1 z t₃.1 t₃), show a.G.map (x.comp η) = (a.G.map η).map x from rfl,
      mul_assoc Y₃, mul_assoc Y₃, ← Matrix.map_mul, ← Matrix.map_mul, cm, Matrix.map_mul, ← mul_assoc, ← mul_assoc]
    exact congrArg (· * _) ((aux_sym_3139 aux_sym_6407).eq_of_ring_hom_lem_372 hp h t₁.1 t₁ o fl t₃)
  · rintro φ x _ _ f pa aux_sym_4565 ⟨Y, y, rfl⟩ ⟨k', -, rfl⟩ aux_sym_1524 aux_sym_4494 cm
    have a' := of_ring_hom_lem_48 aux_sym_1524 φ
    refine ⟨⟨fun z => by
      simpa only [cm.trans rfl, nonsing_inv_mul_cancel_left _ _ (det_lem_27 a')] using aux_sym_3805 (aux_lem_100 (aux_decl_667 aux_sym_4494 φ) (det_lem_27 a')) (aux_sym_3805 z aux_sym_4494),
      fun z => of_det_lem_7 aux_sym_4494 (det_lem_27 aux_sym_1524).isRegular (cm.symm ▸ aux_sym_3805 (aux_decl_667 aux_sym_4494 φ) z)⟩, ?_⟩
    obtain ⟨u, hu⟩ := aux_lem_19832 w a' (aux_decl_667 aux_sym_4494 φ)
    obtain ⟨v, aux_sym_6589⟩ := aux_lem_19832 w aux_sym_1524 aux_sym_4494
    refine ⟨u⁻¹ * v, u.isUnit.dvd_mul_left.1 ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 ?_)⟩
    have := congrArg (fun M => Ideal.Quotient.mk (.span {(p : A)}) (aux_sym_4504.aux_decl_814 H μ M)) cm
    beta_reduce at this
    rw [aux_eq_lem_11653 w aux_sym_4494, map_mul, eq_of_ring_hom_lem_375, eq_of_ring_hom_lem_375 (M := _ * _), Matrix.map_mul, 
      show Y.map (Ideal.Quotient.mk (.span {(p : A)})) = (1 : aux_sym_5046 _ A).map (Ideal.Quotient.mk _) from
      Matrix.ext fun i j => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ((o.aux_lem_20795 hp (of_prime_lem_49 hp p2 pa) y.1 y).2 i j)),
      ← Matrix.map_mul, one_mul, Matrix.map_mul, aux_lem_21163 (N := (aux_sym_2935 p H μ A * k').map (Ideal.Quotient.mk (.span {(p : A)}))) fun i j r _ _ z => mul_eq_zero_of_right _
        ((Ideal.Quotient.eq_zero_iff_dvd _ _).2 (by
          rw [aux_sym_2935, diagonal_mul]; exact (dvd_pow_self _ (by have := abs_le.1 (w r); omega)).mul_right _))] at this
    simp only [← eq_of_ring_hom_lem_375] at this hu
    rw [← hu, ← aux_sym_6589] at this
    rw [mul_sub, Units.val_mul, mul_assoc, u.mul_inv_cancel_left, map_sub, map_mul, map_mul, ← this, mul_comm, sub_self]
  · rw [aux_sym_5555, show aux_sym_4504.aux_decl_814 H μ (aux_sym_2935 p H μ R * k) = aux_sym_4504.aux_decl_814 H μ k from congrArg det (Matrix.ext fun i j => by simp [aux_sym_2935, i.2])]
    exact aux_lem_19832 w aux_sym_5336 fun i j c => (o.pad.1.pow _).1 ((diagonal_mul _ k i j).symm.trans
      ((congrFun₂ aux_sym_5555 i j).symm.trans ((f i j c).trans (mul_zero _).symm)))
  have G := (g.2 p μ hp l w).2 R _ o.pad.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨Z, ⟨aux_sym_7014, aux_sym_619⟩, -⟩ := G.aux_sym_7269 (aux_lem_28887 aux_sym_5336) (G.of_det_lem_9 aux_sym_5336 (by rwa [aux_sym_5555, det_eq_lem_82] at u))
  have y : a.G * (k⁻¹ * ex H Z) = ex H ((p : R) • Z) * aux_sym_2935 p H μ R := by
    rw [aux_sym_5555, mul_assoc, mul_nonsing_inv_cancel_left _ _ (det_lem_27 aux_sym_5336), G.aux_eq_lem_1038 aux_sym_7014]
  have d : AuxNs6441 H μ (aux_sym_2935 p H μ R) := fun i j c => diagonal_apply_ne _ (ne_of_apply_ne (H.wt · ⬝ᵥ μ) c.ne)
  have q : ∀ Y, AuxNs6441 H μ (Y * ex H ((p : R) • Z)) ↔ AuxNs6441 H μ (Y * a.G) := fun Y =>
    ⟨fun z => of_det_lem_7 aux_sym_619 (det_lem_27 (aux_lem_31527 (aux_lem_28887 aux_sym_5336) (G.aux_lem_4144 aux_sym_7014))).isRegular (by rw [mul_assoc, y, ← mul_assoc]; exact aux_sym_3805 z d),
      fun z => of_det_lem_7 d (by rw [aux_sym_2935, det_diagonal, Finset.prod_pow_eq_pow_sum]; exact o.pad.1.pow _)
        (by rw [mul_assoc, ← y, ← mul_assoc]; exact aux_sym_3805 z aux_sym_619)⟩
  obtain ⟨e, he⟩ := ok.aux_sym_1211
  exact (existsUnique_congr fun φ => ⟨fun ⟨b, Y, c, d⟩ => ⟨fun f => by simpa using add_mem (b f) (ok.pad.2 f), _, ⟨Y, c, rfl⟩,
    (q Y).1 d⟩, fun ⟨_, _, ⟨Y, c, e⟩, d⟩ => ⟨c.1, Y, c, (q Y).2 (e ▸ d :)⟩⟩).1 (o.aux_lem_18544 hp (of_prime_lem_49 hp p2 o.pad) G e he a.φ Z aux_sym_7014)⟩

end aux_sym_6671.aux_sym_6522
