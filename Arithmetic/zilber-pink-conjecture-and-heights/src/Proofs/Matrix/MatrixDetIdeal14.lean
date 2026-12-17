import Proofs.MvPolynomial.MvpolyMatrixDet246
import Proofs.MvPolynomial.MvpolyPolyMatrix243

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6522
open Matrix Filter aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_6424
open aux_sym_7836 (AuxNs4060)
variable {n l m p : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {R S : Type} [CommRing R] [CommRing S] {η : R →+* S}

theorem aux_decl_349 : auxDef_4329 := fun p _ _ _ _ _ _ _ _ _ V _ hp pa P aux_sym_1632 aux_sym_4494 _ aux_sym_4369 n d u =>
  have := pa.2
  aux_lem_4004 hp pa.1 P (fun c => aux_sym_1632.ne (by simpa using (V.valuation_eq_one_iff _).1 c)) aux_sym_4494 aux_sym_4369 n d u
theorem aux_lem_3712 (G : AuxStruct77 H μ S) (i : Function.Injective η) {g : aux_sym_5046 n R} (a : auxDef_3608 H Λ (g.map η)) : auxDef_3608 H Λ g := by
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (.of_mul_eq_one g.det (i ?_)), fun x => Matrix.map_injective i ?_⟩,
    fun r c e => a.2 r c ((map_ne_zero_iff _ i).2 e)⟩
  · have := congrArg (fun M => (M * g.map η).det) (aux_eq_lem_12949 a)
    simp only [nonsing_inv_mul_cancel_right _ _ (det_lem_27 a), det_mul, det_transpose] at this
    rw [map_mul, map_one, RingHom.map_det, RingHom.mapMatrix_apply]
    exact G.k.mul_left_cancel (by linear_combination this)
  · simpa only [Matrix.map_mul, ← aux_eq_lem_10227, ← aux_eq_lem_1058] using a.1.2 (η ∘ x)
theorem aux_lem_19953 (G : AuxStruct77 H μ S) (r : IsRegular (p : S)) (sat : ∀ z, (p : S) ∣ η z → (p : R) ∣ z) (i : Function.Injective η)
    {M : aux_sym_5046 n R} (a : aux_sym_1456 p H μ Λ (M.map η)) : aux_sym_1456 p H μ Λ M := by
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := a
  choose g hg using fun i j => aux_lem_2370 r sat _ (M i j) ⟨k i j, (congrFun₂ aux_sym_5555 i j).trans (diagonal_mul _ k i j)⟩
  have e : M = aux_sym_2935 p H μ R * of g := Matrix.ext fun i j => by rw [aux_sym_2935, diagonal_mul]; exact hg i j
  rw [e, Matrix.map_mul, eq_of_ring_hom_lem_222] at aux_sym_5555
  exact ⟨_, aux_lem_3712 G i (aux_eq_lem_12943 r aux_sym_5555 ▸ aux_sym_5336), e⟩
theorem aux_lem_14575 : auxDef_10730 := fun _ _ H s => by
  obtain ⟨c, c0, g⟩ := aux_decl_173 s
  obtain ⟨c', -, g'⟩ := aux_sym_304 _ _ H s
  refine ⟨c + c', by omega, fun Λ p μ hp l w m R S _ _ a b η o aux_sym_1211 r h aux_sym_6407 lc e => ?_⟩
  have o' := aux_sym_3139 aux_sym_6407
  have := o.pad.2
  have := o'.pad.2
  have := Fact.mk hp
  obtain ⟨aux_sym_838, G⟩ := g p μ hp (by omega) w
  replace G := G S _ o'.pad.2 (Ideal.mem_span_singleton_self _)
  have p2 : p ≠ 2 := by omega
  have T := aux_lem_2384 hp p2 o.pad.1
  have T' := aux_lem_2384 hp p2 o'.pad.1
  obtain ⟨P, -, -, -, -, aux_sym_10648⟩ := aux_lem_23468 p m R a.t hp r
  obtain ⟨r', inj, -⟩ := aux_sym_10648 S η h lc
  have pS := Ideal.mem_span_singleton_self (p : S)
  have hd : ∀ i f, b.d i (η f) = η (a.d i f) := fun i f => (o.aux_decl_49 pS (b.d i) f).trans (by simp [(e _).1, o'.dt])
  have hB : ∀ i, ad H.L S (b.A i) = (ad H.L R (a.A i)).map η := fun i => (congrArg _ (funext (e i).2).symm).trans (aux_eq_lem_10227 η _)
  have hj : ∀ u, o'.aux_decl_458.aux_sym_3864 u = (o.aux_decl_458.aux_sym_3864 u).map η := fun u => by
    induction u with
    | nil => exact (Matrix.map_one _ (map_zero η) (map_one η)).symm
    | cons i u ih =>
      rw [aux_sym_10149.aux_sym_3864, aux_sym_10149.aux_sym_3864, ih, Matrix.map_add _ (map_add η), Matrix.map_mul]
      exact congrArg₂ _ (Matrix.ext fun _ _ => hd _ _) (congrArg _ (hB i))
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := aux_sym_6407.wn
  have aux_sym_3555 : ∀ E, 0 < E → ∀ j, o.aux_decl_458.aux_sym_8252 p j (8 * E + j / E) := fun E aux_sym_5432 j I y u v =>
    (aux_sym_6549 T' o'.aux_decl_458 o'.aux_sym_4369 o'.dt (fun f => Ideal.mem_span_singleton.1 (aux_sym_6407.pad.2 f)) (fun i => o'.aux_decl_49 pS (b.d i))
      (fun i => (aux_sym_6407.flat i).trans (congrArg (· * b.G) (sum_eq_lem_902 _))) (G' := k⁻¹ * aux_sym_2935 p H (-μ) S) (by
        have := G.aux_sym_191.aux_eq_lem_639 (p := p)
        rw [neg_neg] at this
        rw [aux_sym_5555, mul_assoc, ← mul_assoc _ _ k, this, smul_mul_assoc, one_mul, mul_smul_comm, nonsing_inv_mul _ (det_lem_27 aux_sym_5336),
          ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]) E aux_sym_5432 j I y u v).elim fun Q q => aux_decl_209 hp o'.pad.1 lc.2.2.1
      (Finset.prod_ne_zero_iff.2 fun i _ => (I i).factorial_ne_zero) (by rw [← q, hj, map_nsmul]; rfl)
  refine ⟨fun E aux_sym_5432 => ⟨8 * E, fun I => ?_⟩, fun a1 a2 φ aux_sym_4565 => ?_⟩
  · choose Q q using aux_sym_3555 E aux_sym_5432 _ I rfl
    exact ⟨of Q, o.aux_sym_2515 _ ▸ Matrix.ext q⟩
  obtain ⟨φ', h_step_53607, cm⟩ := aux_sym_103 hp r' o.aux_sym_4369 r'.aux_sym_4369 aux_sym_4565
  have aux_sym_8320 : ∀ f, φ' (η f) = η (φ f) := DFunLike.congr_fun cm
  obtain ⟨⟨G', h_step_31102, -⟩, f2⟩ := g' Λ p μ hp (by omega) w m S b aux_sym_6407 S φ' (.id S) o'.pad h_step_53607
  obtain ⟨wn, fl, -⟩ := f2 G' h_step_31102
  replace fl : ∀ i, G'.map (b.d i) + G' * ad H.L S (b.A i) =
      ad H.L S (∑ j, b.d i (η (φ (a.t j))) • fun c => η.comp φ (a.A j c)) * G' := fun i => by
    have := fl (b.d i)
    simp only [derivationRingHomSumDef, RingHom.id_apply, o'.dt, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    simpa only [RingHom.comp_apply, RingHom.id_apply, ← aux_sym_8320, (e _).1, (e _).2] using this
  have : IsAddTorsionFree R := ⟨fun k z x y t => (T.aux_sym_6746 k z).1 (by simpa only [nsmul_eq_mul] using t)⟩
  have aux_sym_1860 : ∀ y, aux_sym_9507 η y → AuxNs4571 p η y := fun y ⟨_, q0, q⟩ =>
    of_poly_eval_lem_9 P o'.pad.1 lc.2.2.1 inj ne_zero_of_ideal_lem_7.1 (lc.aux_sym_82 P) lc.2.1 lc.2.2.2 q0 q
  have pd := of_prime_lem_49 hp p2 o'.pad
  obtain ⟨-, _, f, aux_sym_7073, aux_sym_8806⟩ := id r
  obtain ⟨_, _, -, al⟩ := aux_sym_8075 aux_sym_7073 aux_sym_8806
  have aux_sym_9350 : ∀ i j, AuxNs4571 p η (G' i j) := by
    obtain ⟨Y, y, rfl⟩ := h_step_31102
    obtain ⟨v, aux_sym_8407, aux_sym_6691, -⟩ := o.aux_sym_4918 hp pd (x := η.comp φ) (x' := b.φ.comp η) (of_ring_hom_lem_98 aux_sym_6407.pad.2 aux_sym_4565)
    simp only [RingHom.comp_apply, (e _).1] at aux_sym_8407
    rw [((o'.aux_sym_110 hp pd y.1 (u := -v) fun i => show φ' (b.t i) = b.φ (b.t i) + p * -v i by
      rw [aux_sym_8407, ← (e i).1, aux_sym_8320]; ring).2 _).1 y, ← (aux_sym_81 o.aux_decl_458 o'.aux_decl_458 o.dt hd hB _ _ _).2,
      show ((RingHom.id S).comp b.φ).comp η = _ from aux_sym_6691.symm]
    exact of_matrix_ring_hom_lem_8 hp p2 P (aux_decl_298 hp pd) rfl (fun _ _ => aux_iff_lem_462.1) o.aux_decl_458 φ (fun i => AuxNs4571.aux_decl_448 P o'.pad.1 lc.2.2.1 (aux_sym_8407 i ▸ aux_sym_1860 _ (a1 i)))
      fun i j => aux_sym_1860 _ (a2 i j)
  choose G₀ hG using aux_decl_782 hp o'.pad.1 lc.2.2.1 P AuxNs462.T.aux_sym_799 al (lc.aux_sym_82 P) lc.2.1 lc.2.2.2 aux_sym_9350 (aux_decl_814 T T' o.aux_decl_458 o'.aux_decl_458 o.aux_sym_4369 r'.aux_sym_4369 o.dt
    hd hB (fun f => Ideal.mem_span_singleton.1 (aux_sym_4565 f)) (fun i => o.aux_decl_49 (Ideal.mem_span_singleton_self _) (a.d i))
    (fun i => (fl i).trans (congrArg (· * G') (sum_eq_lem_902 _))) aux_sym_3555)
  obtain rfl : (of G₀).map η = G' := Matrix.ext hG
  refine ⟨of G₀, φ', ⟨⟨o.pad, aux_sym_4565⟩, o.aux_sym_4369, o.dt, o.sub, o.aux_sym_7285, aux_sym_1211, fun i => Matrix.map_injective inj ?_,
    aux_lem_19953 G o'.pad.1 lc.2.2.1 inj wn⟩, h_step_53607, cm, h_step_31102⟩
  beta_reduce
  rw [Matrix.map_add _ (map_add η), Matrix.map_mul, Matrix.map_mul, ← hB, ← aux_eq_lem_10227]
  refine Eq.trans (congrArg (· + _) (Matrix.ext fun _ _ => (hd _ _).symm)) ((fl i).trans ?_)
  congr 2; ext; simp [hd]

end aux_sym_6671.aux_sym_6522
