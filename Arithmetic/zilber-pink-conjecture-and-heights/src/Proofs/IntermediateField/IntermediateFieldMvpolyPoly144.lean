import Proofs.MvPolynomial.MvpolyPolyIdeal47
import Proofs.MvPolynomial.MvpolyComplex9
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixLe9

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace aux_sym_4729.U.aux_sym_3755
open aux_sym_6671 aux_sym_6671.AuxStruct23 Matrix MvPolynomial aux_sym_4729.K Set
open aux_sym_3620 (AuxNs6792 AuxNs781)
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_4243 AuxNs39)
variable {D E : AuxStruct54} {j R R' : ℕ} {e : Fin j × Fin D.n ≃ Fin E.n}

theorem aux_lem_27089 {K : Type} [CommRing K] {z : K} (h : aux_sym_1701 R z) (l : R ≤ R') : aux_sym_1701 R' z :=
  h.imp fun _ p => ⟨p.1, p.2.1.trans l, fun i => (p.2.2.1 i).trans (Int.ofNat_le.2 l), p.2.2.2⟩
theorem aux_lem_30134 (h : aux_sym_2788 D R) (l : R ≤ R') : aux_sym_2788 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun i => aux_lem_27089 (h.2.2 i) l⟩
theorem aux_lem_1807 {K : Type} [CommRing K] (b : aux_sym_6058 R) {z : K} (h : z * z = z) : aux_sym_1701 R z := by
  have : (2 : ℤ) ≤ R := by exact_mod_cast le_trans (by decide) b
  refine ⟨.X ^ 2 - .X, fun e => by simpa [Polynomial.coeff_X] using congrArg (·.coeff 2) e,
    le_trans (by compute_degree) (Int.ofNat_le.1 this), fun i => ?_, by simp [sq, h]⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, abs_le]
  split_ifs <;> omega
theorem aux_le_lem_7476 (R : ℕ) : R ≤ aux_sym_849 R := (lt_ack_right _ R).le
theorem aux_lem_20215 {α : Type} (z : aux_sym_3583 E.n α) : (aux_sym_3452 e fun i a => z (e (i, a))) = z := funext fun k => congrArg z (e.apply_symm_apply k)
theorem aux_eq_lem_9987 {α : Type} (p : Fin j → aux_sym_3583 D.n α) (i) : (fun a => aux_sym_3452 e p (e (i, a))) = p i := funext fun a => by
  simp only [aux_sym_3452, Equiv.symm_apply_apply]
variable (e) in
def aux_decl_188 (i : Fin j) : Matrix (Fin D.n) (Fin E.n) ℚ := of fun a k => if e (i, a) = k then 1 else 0
theorem aux_eq_lem_16279 (h : aux_sym_4191 e) (i) : aux_sym_3340 E D (aux_decl_188 e i) 0 ∧ ∀ z, aux_sym_4062 (aux_decl_188 e i) *ᵥ z + 0 = fun a => z (e (i, a)) := by
  have k : ∀ z, aux_decl_188 e i *ᵥ z = fun a => z (e (i, a)) := fun z => funext fun a => by simp [aux_decl_188, mulVec, dotProduct]
  have k' : ∀ z, aux_sym_4062 (aux_decl_188 e i) *ᵥ z + 0 = fun a => z (e (i, a)) := fun z => funext fun a => by
    simp [aux_decl_188, aux_sym_4062, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
  refine ⟨⟨fun x => ext_iff_mulVec.2 fun y => ?_, ⟨by simp [ad], ?_⟩, fun z u => k' z ▸ (h.2.1 _).1 ((aux_lem_20215 z).symm ▸ u) i⟩, k'⟩
  · have := h.1 ℚ (fun i a => x (e (i, a))) fun i a => y (e (i, a))
    rw [aux_lem_20215, aux_lem_20215] at this
    rw [← mulVec_mulVec, ← mulVec_mulVec, this, k, k, k, aux_eq_lem_9987]
  · refine Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_
    rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨(aux_sym_122.aux_lem_18342 (aux_sym_363 D)).2.1, zero_mem _⟩ : D.aux_decl_364 0 ≤ ⊥) u), mulVec_zero]
theorem aux_decl_598 (aux_sym_3597 : auxDef_12621) (h_step_24422 : auxDef_4279) {S : aux_sym_10109} (N : AuxNs3439 aux_sym_849 S) (h : aux_sym_4191 e) (d : aux_sym_2788 D R) (d' : aux_sym_2788 E R) (aux_sym_3336 : 0 < j) (l : j ≤ aux_sym_849 R) :
    aux_sym_7604 (A 27 (aux_sym_849 R)) (complexDef_366 E.X ((S.C E).θ 3) (aux_sym_178 e ((S.C D).θ 3))) := by
  have lv : AuxNs34 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) d.1⟩
  have B := ((S.C D).base 3 three_pos dvd_rfl).1
  have B' := ((S.C E).base 3 three_pos dvd_rfl).1
  have := complex_prod_eq_zero_lem (d.1.trans (aux_le_lem_7476 R)) ((Fintype.card_fin _).trans_le (N.nm E 3 R d' lv).r)
    ((Fintype.card_fin _).trans_le (N.nm D 3 R d lv).r) aux_sym_3597 l fun i => N.aux_sym_8744 E D (aux_decl_188 e i) 0 3 3 R d' d lv lv
      (fun a k => aux_lem_1807 d.1 (by simp only [aux_decl_188, of_apply]; split_ifs <;> simp)) (fun _ => aux_lem_1807 d.1 (mul_zero (0 : ℝ))) (aux_eq_lem_16279 h i).1
  simp only [(aux_eq_lem_16279 h _).2] at this
  refine (congrArg (aux_sym_7604 _) (funext fun p => propext ?_)).mpr this
  refine ⟨fun ⟨y, u, s, t, s0, t0, o⟩ => ⟨t, t0, _, fun i => ⟨y, u, s, 1, s0, one_ne_zero, Prod.ext (congrArg Prod.fst o :)
    (one_smul _ _).symm⟩, congrFun (congrArg Prod.snd o :)⟩, fun ⟨t, t0, u, g, o⟩ => ?_⟩
  choose y m s s' s0 t' q using g
  have x := fun i => (h.2.1 _).1 ((aux_lem_20215 (y i)).symm ▸ m i)
  choose a a0 r using fun i => show aux_sym_5591 ((S.C D).θ 3 fun a => y ⟨0, aux_sym_3336⟩ (e (i, a))) ((S.C D).θ 3 fun a => y i (e (i, a))) from
    let ⟨γ, g, k⟩ := (B'.sep _ (m ⟨0, aux_sym_3336⟩) _ (m i)).1 ⟨(s i)⁻¹ * s ⟨0, aux_sym_3336⟩, mul_ne_zero (inv_ne_zero (s0 i)) (s0 _), by
      rw [mul_smul, eq_inv_smul_iff₀ (s0 i)]
      exact (congrArg Prod.fst (q i) :).symm.trans (congrArg Prod.fst (q ⟨0, aux_sym_3336⟩) :)⟩
    let ⟨β, c, _, w, z⟩ := ((h_step_24422 D E j e (S.C D) h).2.2.2 _ _).1 ⟨γ, g, _, (aux_lem_20215 _).symm, (aux_lem_20215 _).trans k⟩ i
    (B.sep _ (x _ i) _ (x i i)).2 ⟨β, c, w ▸ z⟩
  refine ⟨_, m ⟨0, aux_sym_3336⟩, _, t * ∏ i, s' i * a i, s0 ⟨0, aux_sym_3336⟩, mul_ne_zero t0 (Finset.prod_ne_zero_iff.2 fun i _ =>
    mul_ne_zero (t' i) (a0 i)), Prod.ext (congrArg Prod.fst (q ⟨0, aux_sym_3336⟩) :) (funext fun c => (o c).trans ?_)⟩
  simp only [show ∀ i, u i = _ from fun i => (congrArg Prod.snd (q i) :), r, aux_sym_178, Pi.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, mul_assoc]
theorem aux_sym_4865 {F : ℕ → ℕ} (g : AuxStruct114 F) (b : aux_sym_6058 R) (i n : ℕ) {k x : ℕ} (h : x ≤ (aux_sym_6872 g b).aux_sym_326 i) (l : k ≤ 9 * n := by omega) :
    A k x ≤ (aux_sym_6872 g b).aux_sym_326 (n + i) :=
  (aux_sym_4136 g l x).trans ((g.mono.iterate n h).trans_eq (Function.iterate_add_apply F n i R).symm)

theorem aux_lem_18176 {F : ℕ → ℕ} (g : AuxStruct114 F) (b : aux_sym_6058 R) (k x i j : ℕ) [aux_sym_2733 (aux_sym_6872 g b) k i] [aux_sym_2733 (aux_sym_6872 g b) x j] :
    aux_sym_2733 (aux_sym_6872 g b) (aux_sym_8248 k x) (1 + (max j i + 1)) :=
  ⟨(aux_le_lem_3308 k x).trans ((ack_le_ack (by omega) le_rfl).trans (aux_sym_4865 g b _ 1 (k := 1) (aux_sym_5 _ _ _ le_rfl)))⟩
theorem aux_lem_28011 {F : ℕ → ℕ} (g : AuxStruct114 F) (b : aux_sym_6058 R) (n x i : ℕ) [aux_sym_2733 (aux_sym_6872 g b) x i] : aux_sym_2733 (aux_sym_6872 g b) (F^[n] x) (n + i) :=
  ⟨(g.mono.iterate n (aux_sym_5 (aux_sym_6872 g b) x i le_rfl)).trans_eq (Function.iterate_add_apply F n i R).symm⟩
def aux_sym_6369 (F : ℕ → ℕ) : Prop := auxDef_3007 fun D C M R => ∃ c k, aux_sym_4729.F.intermediateFieldComplexDef_8 D M (C.θ M) (C.ζ M) c k ∧ k ≤ F^[9] R ∧
  ∀ δ, c δ 1 ≤ F^[19] (δ + R)
theorem aux_sym_3409 (aux_sym_8947 : aux_sym_4729.F.schemeIntermediateFieldDef) (aux_sym_7649 : aux_sym_4729.F.auxDef_9597) {F : ℕ → ℕ} (ok : AuxStruct123 F) : aux_sym_6369 F := fun D C M R sd aux_sym_6833 l => by
  obtain ⟨S, N, rfl, -⟩ := aux_sym_6833.aux_sym_376 aux_sym_6833
  obtain ⟨B, al⟩ := (S.C D).base M l.1 l.2.1
  have g := ok.aux_sym_8744.1.toAuxStruct114
  refine ⟨_, _, aux_sym_7649 D M _ _ _ l.1 l.2.1 B _ _ _ al (aux_sym_8947 S D M l.1 l.2.1 _ (IntermediateField.mem_adjoin_simple_self ℚ _))
    (ok.aux_sym_10990 D _ M R sd aux_sym_6833 l) (ok.aux_sym_822 D _ M R sd aux_sym_6833 l) (le_trans (by decide) ((aux_sym_6872 g sd.1).aux_sym_8675 1))
    ((Fintype.card_fin _).trans_le ((N.nm D M R sd l).r.trans (ok.aux_sym_8744.1.aux_sym_1305 R))), ?_, fun δ => ?_⟩
  · have : aux_sym_2733 (aux_sym_6872 g sd.1) (F R) 1 := ⟨le_rfl⟩
    exact aux_sym_5 (aux_sym_6872 g sd.1) _ 9
  · have b : aux_sym_6058 (δ + R) := sd.1.trans le_add_self
    have : aux_sym_2733 (aux_sym_6872 g b) (F R) 1 := ⟨g.mono le_add_self⟩
    have : aux_sym_2733 (aux_sym_6872 g b) δ 0 := ⟨le_self_add⟩
    have : aux_sym_2733 (aux_sym_6872 g b) D.n 0 := ⟨sd.2.1.1.trans le_add_self⟩
    have := aux_lem_18176 g b
    simp only [aux_decl_357]
    exact aux_sym_5 (aux_sym_6872 g b) _ 19

theorem aux_sym_3408 (fx : aux_sym_3620.aux_sym_4831) (dq : aux_sym_9078.aux_sym_6091.aux_sym_8132) (lv : F.aux_sym_3085) (aux_sym_10622 : auxDef_4396) (aux_sym_6886 : auxDef_11677) (fr : auxDef_12162) (aux_sym_407 : auxDef_9569) (aux_sym_3597 : auxDef_12621) (fl : auxDef_9620)
    (aux_sym_9569 : aux_sym_1448) (h_step_24422 : auxDef_4279) (par : mvpolyRingHomComplexDef_3) (key : aux_sym_4376) {F : ℕ → ℕ} (g1 : aux_decl_957 F) (aux_sym_3409 : aux_sym_6369 F) (D : AuxStruct54) (C : D.AuxNs171) (R : ℕ) (sd : aux_sym_2788 D R)
    (aux_sym_6833 : AuxStruct65 C) : auxDef_5787 D (C.θ 3) fun d => aux_sym_8270 F (d + R) := fun d V v dg => by
  classical
  obtain ⟨aux_sym_5355, rfl⟩ := aux_sym_6833
  have N := aux_sym_5355.choose_spec
  have aux_sym_6833 : ∀ E, AuxStruct65 (aux_sym_5355.choose.C E) := fun E => ⟨aux_sym_5355, rfl⟩
  generalize aux_sym_5355.choose = S at *
  have g := g1.toAuxStruct114
  have b : aux_sym_6058 (d + R) := sd.1.trans le_add_self
  have up : ∀ i {x}, x ≤ (aux_sym_6872 g b).aux_sym_326 i → aux_sym_849 x ≤ (aux_sym_6872 g b).aux_sym_326 (i + 1) := fun i x l =>
    (g1.aux_sym_1305 x).trans ((g.mono l).trans ((aux_sym_6872 g b).aux_decl_289 i).ge)
  have aux_sym_2187 : ∀ i, AuxNs34 3 ((aux_sym_6872 g b).aux_sym_326 i) := fun i => ⟨three_pos, dvd_rfl, le_trans (by decide) ((aux_sym_6872 g b).aux_sym_8675 i)⟩
  have : aux_sym_2733 (aux_sym_6872 g b) d 0 := ⟨le_self_add⟩
  have : aux_sym_2733 (aux_sym_6872 g b) R 0 := ⟨le_add_self⟩
  have : aux_sym_2733 (aux_sym_6872 g b) D.n 0 := ⟨sd.2.1.1.trans le_add_self⟩
  have : aux_sym_2733 (aux_sym_6872 g b) ((S.C D).r 3) 1 := ⟨(N.nm D 3 _ (aux_lem_30134 sd le_add_self) (aux_sym_2187 0)).r.trans (up 0 le_rfl)⟩
  have := aux_lem_28011 g b
  obtain ⟨j, hj⟩ : ∃ j, j = aux_sym_255 (Fintype.card (Fin ((S.C D).r 3))) d + D.n + 1 := ⟨_, rfl⟩
  have : aux_sym_2733 (aux_sym_6872 g b) j 8 := ⟨by rw [hj, aux_sym_255]; exact aux_sym_5 _ _ _⟩
  obtain ⟨E, e, h, aux_sym_3644⟩ := aux_sym_9569 D j
  replace aux_sym_3644 := aux_lem_30134 (aux_sym_3644 _ (aux_lem_30134 sd (aux_sym_5 (aux_sym_6872 g b) R 8)) (aux_sym_5 _ _ _)) (aux_sym_5 (aux_sym_6872 g b) _ 9)
  have ne := N.nm E 3 _ aux_sym_3644 (aux_sym_2187 9)
  have : aux_sym_2733 (aux_sym_6872 g b) ((S.C E).r 3) 10 := ⟨ne.r.trans (up 9 le_rfl)⟩
  have G : ∀ i, 14 ≤ i → aux_sym_7604 ((aux_sym_6872 g b).aux_sym_326 i) (complexDef_366 E.X ((S.C E).θ 3) (aux_sym_178 e ((S.C D).θ 3))) := fun i l => P.aux_lem_13039
    (aux_decl_598 aux_sym_3597 h_step_24422 N h (aux_lem_30134 sd (aux_sym_5 _ _ _)) aux_sym_3644 (by omega) ((aux_sym_5 (aux_sym_6872 g b) j 9).trans (aux_le_lem_7476 _)))
      ((aux_sym_4865 g b 10 3 (up 9 le_rfl)).trans ((aux_sym_6872 g b).up (by omega)))
  obtain ⟨⟨𝒯, m⟩, -, cl, -⟩ := h_step_24422 D E j e (S.C D) h
  have B := ((S.C E).base 3 three_pos dvd_rfl).1
  have c1 := fun W => (aux_sym_10622 E 3 _ _ _ three_pos dvd_rfl B W).trans (cl W)
  have aux_sym_7858 : E.aux_sym_5807 3 ≤ E.aux_sym_5807 1 := fun _ u => aux_mem_lem_1826 lv (aux_decl_416 lv u)
  have c2 : aux_sym_223 E.L E.y₀ (E.aux_sym_5807 3) = aux_sym_9078.F.aux_sym_223 E.X (aux_sym_4243 (aux_sym_178 e ((S.C D).θ 3))) := funext fun W => propext
    ((fr E _ aux_sym_7858 W).trans (((aux_sym_6886 E _ aux_sym_7858).2.1 W).trans (cl W)))
  choose P k p0 aux_sym_5336 aux_sym_5555 p1 p2 using par (Fin ((S.C D).r 3)) (aux_sym_3558 D ((S.C D).θ 3) V) d j _ ((aux_sym_6872 g b).aux_sym_8675 8) (aux_sym_5 _ _ _) (aux_sym_5 _ _ _) (aux_sym_5 _ _ _)
  have aux_sym_7014 : AuxNs6792 E.X (aux_sym_178 e ((S.C D).θ 3)) univ ((aux_sym_6872 g b).aux_sym_326 15) {z ∈ E.X | ∀ c, eval (aux_sym_178 e ((S.C D).θ 3) z ∘ c) (P c) = 0} :=
    ⟨range fun c => rename c (P c), forall_mem_range.2 fun c => ⟨⟨k c, (aux_sym_5336 c).trans (aux_sym_4865 g b 10 5 (aux_sym_5 _ _ _)),
      (aux_sym_5555 c).rename_isHomogeneous⟩, fun _ => trivial⟩, by simp only [forall_mem_range, eval_rename]⟩
  obtain ⟨K, f1, f2, aux_sym_2616⟩ := aux_mem_lem_2254 fl ((aux_sym_6872 g b).aux_sym_8675 14)
  have aux_sym_619 := of_ring_hom_subfield_lem_2 dq f2 (aux_sym_752 ((aux_sym_6872 g b).aux_sym_8675 15) (aux_sym_5 _ _ _) (aux_sym_5 _ _ _) aux_sym_407 aux_sym_3597 (aux_sym_4729.K.P.aux_lem_13039 (aux_lem_23869 ((aux_sym_6872 g b).aux_sym_8675 14) (aux_sym_5 _ _ _)
    (aux_sym_5 _ _ _) (G 14 le_rfl)) (aux_sym_4865 g b 14 1 le_rfl)) aux_sym_7014 ((c1 _).2 (aux_lem_22682 aux_sym_7014).1)) fun σ f y u => by
    obtain ⟨y', a, -, -, t, -, o⟩ := exists_of_ring_hom_complex_lem_9 (G 14 le_rfl) (fun z w => f z (aux_sym_2616 z w)) u.1
    refine ⟨y', u, ⟨a.2.1, fun c => ?_⟩, a.2.2⟩
    have := (map_eval σ.toRingHom _ (P c)).symm.trans ((congrArg _ (u.2 c)).trans (map_zero _))
    rw [show map σ.toRingHom (P c) = P c from MvPolynomial.ext _ _ fun n => (coeff_map _ _ _).trans
      (p1 c σ (fun z w => f z (aux_sym_2616 z (aux_lem_27089 w (aux_sym_4865 g b 9 5 (aux_sym_5 _ _ _))))) n)] at this
    rw [o]
    exact (aux_eq_lem_10476 (aux_sym_5555 c) t _).trans (mul_eq_zero_of_right _ this)
  obtain ⟨c, _, aux_sym_3409, -, aux_sym_9368⟩ := aux_sym_3409 E _ 3 _ aux_sym_3644 (aux_sym_6833 E) (aux_sym_2187 9)
  obtain ⟨aux_sym_3055, ω, aux_sym_2416, aux_sym_9490, aux_sym_4648⟩ := (aux_sym_3409 _ le_rfl aux_sym_7858 _ (c2 ▸ (aux_lem_22682 aux_sym_7014).1)).2 _ _ 1 K one_pos f1
    (aux_sym_2616 _ (aux_lem_27089 ne.ζ ((up 9 le_rfl).trans (aux_sym_6872 g b).up))) aux_sym_619
  have : aux_sym_2733 (aux_sym_6872 g b) (A 27 ((aux_sym_6872 g b).aux_sym_326 15)) 18 := ⟨aux_sym_4865 g b 15 3 le_rfl⟩
  have : aux_sym_2733 (aux_sym_6872 g b) (A 1 ((aux_sym_6872 g b).aux_sym_326 14)) 15 := ⟨aux_sym_4865 g b 14 1 le_rfl⟩
  have : aux_sym_2733 (aux_sym_6872 g b) (A 27 ((aux_sym_6872 g b).aux_sym_326 40)) 43 := ⟨aux_sym_4865 g b 40 3 le_rfl⟩
  simp only [Nat.cast_one, div_one, Real.rpow_one, ← Nat.cast_mul, Nat.cast_le] at aux_sym_2416
  replace aux_sym_2416 := aux_sym_2416.trans ((Nat.mul_le_mul_right _ (aux_sym_9368 _)).trans (aux_sym_5 (aux_sym_6872 g b) _ 40))
  unfold AuxNs5 auxDef_1201 aux_sym_3781 dim aux_decl_20 auxDef_14139 at aux_sym_4648
  unfold auxDef_1201 aux_sym_3781 dim aux_decl_20 auxDef_14139 at aux_sym_3055 aux_sym_9490
  rw [c2] at aux_sym_3055 aux_sym_9490 aux_sym_4648
  obtain ⟨Θ, t1, t2⟩ := key D E j e (S.C D) h _ ((aux_sym_6872 g b).aux_sym_326 55) V _ ((aux_sym_6872 g b).aux_sym_8675 55) (aux_sym_5 _ _ _) (hj ▸ Nat.lt_succ_self _) v (aux_lem_22682 aux_sym_7014).1
    (fun q u => ⟨(h.2.1 q).2 fun i => AuxNs383.aux_sym_5238.aux_subset_lem_65 v.1 (u i), fun c => by
      simpa only [aux_sym_178, aux_eq_lem_9987, Function.comp_def] using
        p2 c _ _ _ _ V ((S.C D).base 3 three_pos dvd_rfl).1.model v rfl dg q u⟩)
    (fun W l w => aux_sym_4729.F.le_of_complex_eval_lem ⟨fx.fld_1436, fx.fld_2850, fx.fld_917, fx.fld_710, fx.fld_560, fx.fld_1818, fx.fld_1254, fx.fld_1557, fx.fld_2746, fx.fld_1965, fx.fld_216⟩ m w
      fun c => ⟨P c, k c, p0 c, aux_sym_5555 c, fun y u => (l u).2 c⟩)
    ⟨aux_sym_3055, Nat.cast_le.2 (aux_sym_9490.trans (aux_sym_2416.trans (aux_sym_6872 g b).up)), fun W w c => by
      obtain ⟨⟨Z, aux_sym_2778, y2⟩, -⟩ := aux_sym_4648 W w
      obtain ⟨Q, q⟩ := (AuxNs893.A.aux_lem_32065 fx m (δ := (aux_sym_6872 g b).aux_sym_326 45) (aux_sym_2835 ((aux_sym_6872 g b).aux_sym_8675 15) (aux_sym_5 _ _ _) (aux_sym_5 _ _ _) aux_sym_407 aux_sym_3597 (G 15 (by omega)) m)
        (aux_sym_5 _ _ _) (aux_sym_5 _ _ _) (AuxNs893.A.aux_sym_3433 (aux_sym_752 ((aux_sym_6872 g b).aux_sym_8675 40) (aux_sym_5 _ _ _) (aux_sym_5 _ _ _) aux_sym_407 aux_sym_3597 (G 40 (by omega))
          (AuxNs893.A.aux_sym_3433 (aux_lem_22682 aux_sym_2778).2 aux_sym_2416) ((c1 Z).1 (aux_lem_22682 aux_sym_2778).1)) (aux_sym_5 _ _ _))).2 W y2 c
      exact ⟨_, Q, Nat.cast_le.2 (by rw [AuxNs893.A.aux_sym_2730]; exact aux_sym_5 _ _ _), q⟩⟩
  exact ⟨Θ, aux_lem_24547 t1 (aux_sym_4865 g b 55 44 le_rfl), t2⟩
theorem aux_lem_12047 (fx : aux_sym_3620.aux_sym_4831) (dq : aux_sym_9078.aux_sym_6091.aux_sym_8132) (lv : F.aux_sym_3085) (aux_sym_10622 : auxDef_4396) (aux_sym_6886 : auxDef_11677) (fr : auxDef_12162) (aux_sym_407 : auxDef_9569) (aux_sym_3597 : auxDef_12621) (fl : auxDef_9620) :
    auxDef_6458 := fun aux_sym_9569 h_step_24422 par key aux_sym_8947 aux_sym_7649 _ ok => aux_sym_3408 fx dq lv aux_sym_10622 aux_sym_6886 fr aux_sym_407 aux_sym_3597 fl aux_sym_9569 h_step_24422 (aux_lem_16509 par) key ok.aux_sym_8744.1 (aux_sym_3409 aux_sym_8947 aux_sym_7649 ok)

end aux_sym_4729.U.aux_sym_3755
