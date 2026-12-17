import Proofs.MvPolynomial.MvpolyPowerSeriesMatrix4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6522
open Filter PowerSeries Matrix Nat
variable {R S A n : Type} [CommRing R] [CommRing S] [CommRing A] [Fintype n] [DecidableEq n] {m p : ℕ} {η : R →+* S} {h : R}
  {t t' : Fin m → R} {I J : Ideal A} {x x' : R →+* A}

theorem eq_zero_of_matrix_det_lem_10 [IsAdicComplete I A] (G : (n → A) → n → A) {L : Matrix n n A} (hL : IsUnit L.det) (h0 : ∀ i, G 0 i ∈ I)
    (h : ∀ k u z, (∀ i, u i ∈ I) → (∀ i, z i ∈ I ^ (k + 1)) → ∀ i, (G (u + z) - G u - L *ᵥ z) i ∈ I ^ (k + 2)) :
    ∃! u, (∀ i, u i ∈ I) ∧ G u = 0 := by
  classical
  have a : ∀ v i, ((if ∀ i, v i ∈ I then G v else L *ᵥ v) - L *ᵥ v) i ∈ I := fun v i => by
    split_ifs with c
    · simpa [sub_right_comm _ (G 0 i)] using add_mem
        (Ideal.pow_le_self two_ne_zero (h 0 0 v (fun _ => zero_mem _) (by simpa using c) i)) (h0 i)
    · simp
  refine (existsUnique_congr fun u => ?_).1 (aux_sym_962 (I := I) (fun v => if ∀ i, v i ∈ I then G v else L *ᵥ v) hL fun k u z s i => ?_)
  · split_ifs with c
    · exact (and_iff_right c).symm
    · refine iff_of_false (fun e => c ?_) fun e => c e.1
      rw [← one_mulVec u, ← nonsing_inv_mul _ hL, ← mulVec_mulVec, e]; simp
  cases k with
  | zero =>
    rw [zero_add, pow_one]
    convert sub_mem (a (u + z) i) (a u i) using 1
    simp only [mulVec_add, Pi.sub_apply, Pi.add_apply]; ring
  | succ k =>
    have e : (∀ i, (u + z) i ∈ I) ↔ ∀ i, u i ∈ I := forall_congr' fun i =>
      I.add_mem_iff_left (Ideal.pow_le_self k.succ_ne_zero (s i))
    simp only [e]
    split_ifs with c
    · exact h k u z c s i
    · simp [mulVec_add]
theorem ideal_lem_8 {N : ℕ} (l : I ^ N ≤ J) : IsAdicComplete (I.map (Ideal.Quotient.mk J)) (A ⧸ J) :=
  of_ideal_lem_59 ⟨N, by rw [← Ideal.map_pow]; exact (Ideal.map_eq_bot_iff_le_ker _).2 (by rwa [Ideal.mk_ker])⟩
section
variable (e : aux_sym_9612 p t)
include e
theorem aux_sym_9612.aux_lem_87 (aux_sym_6695 : (p : A) ∈ I) {N : ℕ} (l : I ^ N ≤ J) (a : ∀ f, x' f - x f ∈ I) (b : ∀ i, x' (t i) - x (t i) ∈ J) (f : R) :
    x' f - x f ∈ J :=
  have := ideal_lem_8 l
  Ideal.Quotient.eq.1 (DFunLike.congr_fun (e.ext (I := I.map (Ideal.Quotient.mk J)) (Ideal.mem_map_of_mem _ aux_sym_6695)
    (x := (Ideal.Quotient.mk J).comp x) (x' := (Ideal.Quotient.mk J).comp x') (fun f => Ideal.mem_map_of_mem _ (a f))
    fun i => Ideal.Quotient.eq.2 (b i)) f)
theorem aux_sym_9612.aux_lem_150 [Fact p.Prime] [IsDomain A] [CharP A p] (x : R →+* A) {Q : MvPolynomial (Fin m) ℤ}
    (q : Q.map (Int.castRingHom (ZMod p)) ≠ 0) : ¬ (p : R) ∣ MvPolynomial.aeval t Q := fun ⟨w, s⟩ => by
  have : CharP A⟦X⟧ p := CharP.of_ringHom_of_ne_zero C p (Fact.out (p := p.Prime)).ne_zero
  obtain ⟨N, c⟩ := nz (fun i => x (t i)) q
  obtain ⟨y, ⟨-, hy⟩, -⟩ := e A⟦X⟧ (.span {X}) inferInstance (by simp) (C.comp x) (fun i => C (x (t i)) + X ^ (N i + 1))
    fun i => by simp [Ideal.mem_span_singleton]
  have := congrArg y s
  rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, MvPolynomial.map_aeval] at this
  exact c (Eq.trans (MvPolynomial.eval₂Hom_congr (Subsingleton.elim _ _) (funext hy).symm rfl) this)
theorem aux_sym_9612.aux_decl_367 [IsLocalRing A] [IsHausdorff (Ideal.span {(p : A)}) A] {s : Finset R}
    (g : ∀ r, ∃ z ∈ Subring.closure (s : Set R), (p : R) ∣ r - z) (a : ∀ f, ¬ IsUnit (x' f - x f)) (b : ∀ i, x' (t i) = x (t i)) :
    x' = x := by
  obtain ⟨D, hD⟩ : ∃ D : Ideal A, D = .span ((fun f => x' f - x f) '' s) := ⟨_, rfl⟩
  have aux_sym_6695 := Ideal.mem_span_singleton_self (p : A)
  have c : ∀ f, x' f - x f ∈ Ideal.span {(p : A)} ⊔ D := fun f => by
    obtain ⟨z, aux_sym_7014, w, aux_sym_619⟩ := g f
    rw [eq_add_of_sub_eq aux_sym_619, map_add, map_add, add_sub_add_comm, map_mul, map_mul, map_natCast, map_natCast, ← mul_sub]
    exact Submodule.add_mem_sup (Ideal.mul_mem_right _ _ aux_sym_6695) (Ideal.Quotient.eq.1 (RingHom.eqOn_set_closure
      (f := (Ideal.Quotient.mk D).comp x') (g := (Ideal.Quotient.mk D).comp x)
      (fun r u => Ideal.Quotient.eq.2 (hD ▸ Ideal.subset_span ⟨r, u, rfl⟩)) aux_sym_7014))
  have d : D ≤ .span {(p : A)} := Submodule.le_of_le_smul_of_le_jacobson_bot (I := D)
    (hD ▸ Submodule.fg_span (s.finite_toSet.image _)) (hD.trans_le (Ideal.span_le.2 (Set.forall_mem_image.2 fun f _ =>
      IsLocalRing.maximalIdeal_le_jacobson _ (a f)))) (hD.trans_le (Ideal.span_le.2 (Set.forall_mem_image.2 fun f _ =>
      e.aux_lem_87 (Ideal.mem_sup_left aux_sym_6695) (N := 2) (by
        rw [sq, Ideal.sup_mul, Ideal.mul_sup D]
        exact sup_le (le_sup_of_le_left Ideal.mul_le_left) (sup_le_sup Ideal.mul_le_right le_rfl)) c (by simp [b]) f)))
  exact RingHom.ext fun f => sub_eq_zero.1 (eq_zero_of_ideal_lem_4 (I := .span {(p : A)}) fun k =>
    e.aux_lem_87 aux_sym_6695 le_rfl (fun f => sup_le le_rfl d (c f)) (by simp [b]) f)
variable {d : Fin m → aux_sym_10287 R} (dt : ∀ i j, d i (t j) = if i = j then 1 else 0)
include dt
theorem aux_sym_9612.first (aux_sym_6695 : (p : A) ∈ I) {k : ℕ} (a : ∀ f, x' f - x f ∈ I) (b : ∀ i, x' (t i) - x (t i) ∈ I ^ k) (f : R) :
    x' f - x f - ∑ j, (x' (t j) - x (t j)) * x (d j f) ∈ I ^ (k + 1) := by
  have := ideal_lem_8 (le_refl (I ^ (k + 1)))
  refine Ideal.Quotient.eq.1 ((e.aux_decl_49 (I := I.map (Ideal.Quotient.mk (I ^ (k + 1)))) (Ideal.mem_map_of_mem _ aux_sym_6695)
    (x := (Ideal.Quotient.mk _).comp x) (δ := .mk' (fun f => Ideal.Quotient.mk _ (x' f - x f)) fun f g => by
      rw [map_add, map_add, add_sub_add_comm, map_add]) (fun f g => Ideal.Quotient.eq.2 ?_) dt f).trans (by simp))
  convert Ideal.mul_mem_mul (e.aux_lem_87 aux_sym_6695 le_rfl a b f) (a g) using 1
  · rw [_root_.pow_succ]
  · simp only [map_mul]; ring
theorem aux_sym_9612.aux_sym_7737 (u : IsUnit (of fun i j => d i (t' j)).det) : aux_sym_9612 p t' := fun B _ I _ aux_sym_6695 x τ s => by
  have k := fun (v : Fin m → B) (c : ∀ i, v i ∈ I) => (e B I ‹_› aux_sym_6695 x (fun i => x (t i) + v i) (by simpa using c)).exists
  have : Nonempty (R →+* B) := ⟨x⟩
  choose! y aux_sym_2778 y2 using k
  obtain ⟨v, ⟨v1, v2⟩, v3⟩ := eq_zero_of_matrix_det_lem_10 (I := I) (fun v j => y v (t' j) - τ j) (L := ((of fun i j => d i (t' j)).map x)ᵀ)
    (by rw [det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact u.map x)
    (fun j => by simpa using sub_mem (aux_sym_2778 0 (fun _ => zero_mem _) (t' j)) (s j)) fun k v z a b j => by
      have c : ∀ i, (v + z) i ∈ I := fun i => add_mem (a i) (Ideal.pow_le_self k.succ_ne_zero (b i))
      have o : ∀ i, y (v + z) (t i) - y v (t i) = z i := fun i => by simp [y2 _ a, y2 _ c]
      convert add_mem (e.first dt aux_sym_6695 (x := y v) (x' := y (v + z)) (fun f => by simpa using sub_mem (aux_sym_2778 _ c f) (aux_sym_2778 _ a f))
        (fun i => o i ▸ b i) (t' j)) (sum_mem fun i (_ : i ∈ Finset.univ) =>
          (_root_.pow_succ I (k + 1)).ge (Ideal.mul_mem_mul (b i) (aux_sym_2778 _ a (d i (t' j))))) using 1
      simp only [o, Pi.sub_apply, mulVec, dotProduct, transpose_apply, map_apply, of_apply, mul_comm (z _), sub_mul,
        Finset.sum_sub_distrib]
      ring
  refine ⟨y v, ⟨aux_sym_2778 v v1, fun j => sub_eq_zero.1 (congrFun v2 j)⟩, fun w ⟨aux_sym_3055, aux_sym_2416⟩ => ?_⟩
  have c := fun i => aux_sym_3055 (t i)
  have o : y (fun i => w (t i) - x (t i)) = w :=
    e.ext aux_sym_6695 (fun f => by simpa using sub_mem (aux_sym_2778 _ c f) (aux_sym_3055 f)) fun i => by simp [y2 _ c]
  rw [← v3 _ ⟨c, funext fun j => by simp [o, aux_sym_2416]⟩, o]
end
theorem aux_sym_8075 [Fact p.Prime] [IsDomain (R ⧸ Ideal.span {(p : R)})] {f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}}
    (aux_sym_7073 : f.Etale) (aux_sym_8806 : ∀ i, f (.X i) = Ideal.Quotient.mk _ (t i)) : IsNoetherianRing (R ⧸ Ideal.span {(p : R)}) ∧
    IsIntegrallyClosed (R ⧸ Ideal.span {(p : R)}) ∧ (∃ s : Finset R, ∀ r, ∃ z ∈ Subring.closure (s : Set R), (p : R) ∣ r - z) ∧
    ∀ b, ¬ (p : R) ∣ b → ∃ Q : MvPolynomial (Fin m) ℤ, Q.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
      MvPolynomial.aeval t Q ∈ Ideal.span {b, (p : R)} := by
  algebraize [f]
  obtain ⟨a1, a2⟩ := aux_lem_31123 (A := MvPolynomial (Fin m) (ZMod p)) (S := R ⧸ Ideal.span {(p : R)})
  refine ⟨Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin m) (ZMod p)) _, a2, ?_, fun b c => ?_⟩
  · obtain ⟨s, hs⟩ := (Algebra.FiniteType.trans (R := ℤ) (S := MvPolynomial (Fin m) (ZMod p)) (A := R ⧸ Ideal.span {(p : R)})
      inferInstance inferInstance).1
    obtain ⟨s', -, s1, s2⟩ := Set.exists_subset_image_finite_and (f := Ideal.Quotient.mk (Ideal.span {(p : R)})) (s := .univ)
      (p := fun u => Subring.closure u = ⊤) |>.1 ⟨s, fun z _ => by simpa using Ideal.Quotient.mk_surjective z, s.finite_toSet,
        eq_top_iff.2 fun z _ => Subring.closure_le.2 (Set.union_subset (by rintro _ ⟨z, rfl⟩; simp) Subring.subset_closure)
          (Algebra.mem_adjoin_iff.1 (hs.ge Algebra.mem_top))⟩
    refine ⟨s1.toFinset, fun r => ?_⟩
    obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := (RingHom.map_closure _ _).trans s2 |>.ge (Subring.mem_top (Ideal.Quotient.mk _ r))
    exact ⟨z, by simpa using aux_sym_7014, Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 aux_sym_619.symm)⟩
  obtain ⟨Q, q0, w, e⟩ := (a1.1 (Ideal.Quotient.mk _ b)).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero (mt (Ideal.Quotient.eq_zero_iff_dvd _ _).1 c))
  obtain ⟨Q, rfl⟩ := MvPolynomial.map_surjective _ (ZMod.ringHom_surjective (Int.castRingHom (ZMod p))) Q
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨v, aux_sym_6589⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (Eq.trans (DFunLike.congr_fun (MvPolynomial.ringHom_ext'
    (f := (Ideal.Quotient.mk _).comp (MvPolynomial.aeval (R := ℤ) t : MvPolynomial (Fin m) ℤ →+* R))
    (g := f.comp (MvPolynomial.map (Int.castRingHom (ZMod p)))) (Subsingleton.elim _ _) fun i => by simp [aux_sym_8806]) Q) e))
  exact ⟨Q, q0, Ideal.mem_span_pair.2 ⟨w, v, (eq_add_of_sub_eq' aux_sym_6589).symm ▸ by ring⟩⟩
theorem ideal_ring_hom_eq_lem_3 (u : IsUnit (η h)) (sat : ∀ r, (p : S) ∣ η r → (p : R) ∣ r) (den : ∀ s, ∃ (k : ℕ) (r : R), (p : S) ∣ η h ^ k * s - η r)
    (g : R ⧸ Ideal.span {(p : R)} →+* A) (u' : IsUnit (g (Ideal.Quotient.mk _ h))) :
    ∃ κ : S →+* A, ∀ r, κ (η r) = g (Ideal.Quotient.mk _ r) :=
  let _ := (Ideal.quotientMap _ η (ideal_comap_le_of_ring_hom_lem_3 (p := p) η)).toAlgebra
  have := (ideal_localization_injective_lem u sat den).2
  ⟨(IsLocalization.Away.lift _ u').comp (Ideal.Quotient.mk (.span {(p : S)})), fun r =>
    IsLocalization.Away.lift_eq (S := S ⧸ Ideal.span {(p : S)}) _ u' (Ideal.Quotient.mk _ r)⟩
theorem aux_iff_lem_462 {k : ℕ} {a : A} : a ∈ Ideal.span {(p : A)} ^ k ↔ (p : A) ^ k ∣ a := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
section
variable (hp : p.Prime) [IsAdicComplete (Ideal.span {(p : R)}) R]
include hp
theorem aux_lem_2384 (o : p ≠ 2) (r : IsRegular (p : R)) : aux_sym_3548 p R :=
  ⟨fun _ z => (aux_eq_lem_14 hp (Ideal.mem_span_singleton_self (p : R)) z).elim fun w e => e ▸ (r.pow _).mul w.isRegular, hp.ne_zero,
    fun j => (aux_decl_266 hp (Ideal.mem_span_singleton_self (p : R)) o).elim fun q s => ⟨_, (s j).1⟩⟩
theorem aux_mem_lem_2397 (o : p ≠ 2) (F : aux_sym_8188 S) (π : F.π = p) {v : S} {j : ℕ} (s : η h * v ∈ aux_sym_7136 p η (h * h) j) :
    ∀ k, F.aux_decl_36 k * v ^ k ∈ aux_sym_7136 p η (h * h) j := fun k => by
  cases k with
  | zero => simp [aux_sym_8188.aux_decl_36]
  | succ k =>
    obtain ⟨q, hq⟩ := aux_decl_266 hp (Ideal.mem_span_singleton_self (p : R)) o
    obtain ⟨c, e⟩ := (hq k).2
    rw [aux_sym_8188.aux_decl_36, π, F.aux_lem_7641 (factorial_ne_zero _) ((F.hq k).trans (show _ = _ • η (q k) by
      rw [← map_nsmul, (hq k).1, map_pow, map_natCast, π])), e, map_mul, map_pow, map_natCast, ← mul_assoc, ← _root_.pow_succ',
      mul_right_comm]
    refine mul_mem (aux_mem_lem_1023 ?_) (aux_mem_lem_96 c)
    rw [map_mul, ← sq (η h), ← pow_mul, ← pow_sub_mul_pow _ (show k + 1 ≤ 2 * ((k + 1) / 2 + 1) by omega), mul_assoc, ← mul_pow]
    exact mul_mem (pow_mem (aux_mem_lem_96 h) _) (pow_mem s _)
theorem of_matrix_ring_hom_lem_8 (o : p ≠ 2) (P : Prime (p : R)) (F : aux_sym_8188 S) (π : F.π = p) (l : ∀ k, ∀ z ∈ F.J k, (p : S) ^ k ∣ z) (c : aux_sym_10149 R n m)
    (ψ : R →+* R) {v : Fin m → S} (aux_sym_6589 : ∀ i, AuxNs4571 p η (v i)) {G : Matrix n n S} (hG : ∀ i j, AuxNs4571 p η (G i j)) (i j : n) :
    AuxNs4571 p η ((c.Y F (c.aux_decl_309 F (η.comp ψ) v) (-v) * G) i j) := by
  obtain ⟨h, h1, h2⟩ := mem_of_prime_lem_84 P (y := Sum.elim v fun a : n × n => G a.1 a.2) (Sum.forall.2 ⟨aux_sym_6589, fun _ => hG _ _⟩)
  refine ⟨h * h, fun d => (P.dvd_or_dvd d).elim h1 h1, fun k => ?_⟩
  have a := fun i => aux_mem_lem_1629 (dvd_mul_right h h) (h2 i k)
  have b : ∀ z ∈ F.J k, z ∈ aux_sym_7136 p η (h * h) k := fun z s => (l k z s).elim fun w e => e ▸ aux_mem_lem_1542
  rw [mul_apply, Finset.mul_sum]
  refine sum_mem fun r _ => ?_
  rw [mul_left_comm, map_mul, mul_assoc, c.aux_sym_8968]
  exact mul_mem (aux_mem_lem_2743 F b (fun i => aux_mem_lem_2397 hp o F π (by simpa using neg_mem (a (.inl i)))) fun I =>
    aux_mem_lem_2743 F b (fun i => aux_mem_lem_2397 hp o F π (a (.inl i))) fun _ => aux_mem_lem_96 _) (mul_mem (aux_mem_lem_96 h) (a (.inr (r, j))))
variable (g : IsRegular (p : S)) (sat : ∀ r, (p : S) ∣ η r → (p : R) ∣ r)
include g sat
theorem aux_decl_209 {k : ℕ} (z : k ≠ 0) {r : R} {Q : S} (e : η r = k • Q) : ∃ Q₀, r = k • Q₀ := by
  obtain ⟨w, s⟩ := aux_eq_lem_14 hp (Ideal.mem_span_singleton_self (p : R)) z
  obtain ⟨c, rfl⟩ := aux_lem_2370 g sat (k.factorization p) r ⟨η w * Q, by
    rw [e, nsmul_eq_mul, ← map_natCast η k, s, map_mul, map_pow, map_natCast, mul_assoc]⟩
  exact ⟨w⁻¹.1 * c, by rw [nsmul_eq_mul, s, mul_assoc, w.mul_inv_cancel_left]⟩
omit hp in
theorem aux_lem_4006 [IsHausdorff (Ideal.span {(p : S)}) S] {y : S} (a : ∀ k, ∃ r, (p : S) ^ k ∣ y - η r) : ∃ r, η r = y := by
  choose r hr using a
  obtain ⟨z, hz⟩ := IsPrecomplete.prec (I := .span {(p : R)}) inferInstance (f := r) fun {k l} s => SModEq.sub_mem.2 (by
    rw [smul_eq_mul, Ideal.mul_top, aux_iff_lem_462]
    exact aux_lem_2370 g sat _ _ (by simpa using dvd_sub ((pow_dvd_pow _ s).trans (hr l)) (hr k)))
  refine ⟨z, (sub_eq_zero.1 (eq_zero_of_ideal_lem_4 (I := .span {(p : S)}) fun k => aux_iff_lem_462.2 ?_)).symm⟩
  have := SModEq.sub_mem.1 (hz k)
  rw [smul_eq_mul, Ideal.mul_top, aux_iff_lem_462] at this
  simpa using dvd_add (hr k) (show (p : S) ^ k ∣ η (r k) - η z by simpa using map_dvd η this)
theorem aux_decl_782 [IsHausdorff (Ideal.span {(p : S)}) S] [IsDomain (R ⧸ Ideal.span {(p : R)})] (P : Prime (p : R))
    (H1 : ∀ x : FractionRing (R ⧸ Ideal.span {(p : R)}), (∀ (P : Ideal (R ⧸ Ideal.span {(p : R)})) [P.IsPrime],
      IsDiscreteValuationRing (Localization.AtPrime P) → ∃ t ∉ P, t • x ∈ (1 : Submodule (R ⧸ Ideal.span {(p : R)}) _)) →
      x ∈ (1 : Submodule (R ⧸ Ideal.span {(p : R)}) _))
    (al : ∀ b, ¬ (p : R) ∣ b → ∃ Q : MvPolynomial (Fin m) ℤ, Q.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
      MvPolynomial.aeval t Q ∈ Ideal.span {b, (p : R)}) (h0 : ¬ (p : R) ∣ h) (u : IsUnit (η h))
    (den : ∀ s, ∃ (k : ℕ) (r : R), (p : S) ∣ η h ^ k * s - η r) {G : Matrix n n S} (aux_sym_1860 : ∀ i j, AuxNs4571 p η (G i j))
    (H : ∀ N : Fin m → ℕ, ∃ (τ : R →+* R⟦X⟧) (τ' : S →+* S⟦X⟧), (∀ f, τ' (η f) = (τ f).map η) ∧ (∀ f, coeff 0 (τ' f) = f) ∧
      (∀ i, τ (t i) = C (t i) + X ^ (N i + 1)) ∧ ∀ E, 0 < E → ∀ j r s,
        ∃ w : n → n → R, p ^ (32 * E + j / E) * coeff j (τ' (G r s)) = ∑ a, ∑ b, η (w a b) * G a b) (r s : n) :
    ∃ z, η z = G r s := aux_lem_4006 g sat fun k => by
  induction k with
  | zero => simp
  | succ k ih =>
  obtain ⟨r₀, y, e⟩ := ih
  have := Fact.mk hp
  have z : ∀ r, ¬ (p : R) ∣ r → Ideal.Quotient.mk (.span {(p : R)}) r ≠ 0 := fun r => mt (Ideal.Quotient.eq_zero_iff_dvd _ _).1
  have : CharP (R ⧸ Ideal.span {(p : R)}) p := (CharP.charP_iff_prime_eq_zero hp).2 ((Ideal.Quotient.eq_zero_iff_dvd _ _).2 dvd_rfl)
  have i := IsFractionRing.injective (R ⧸ Ideal.span {(p : R)}) (FractionRing (R ⧸ Ideal.span {(p : R)}))
  obtain ⟨κ, aux_sym_2730⟩ := ideal_ring_hom_eq_lem_3 u sat den _ ((map_ne_zero_iff _ i).2 (z h h0)).isUnit
  obtain ⟨h', h1, h2⟩ := mem_of_prime_lem_84 P (y := fun a : n × n => G a.1 a.2) fun _ => aux_sym_1860 _ _
  obtain ⟨l, a, aux_sym_1303⟩ := den y
  obtain ⟨Q, q, aux_sym_9084⟩ := al _ (mt (P.dvd_of_dvd_pow (n := l)) h0)
  obtain ⟨c, hc⟩ := aux_sym_308 H1 _ κ aux_sym_2730 (map_pow η h l ▸ aux_sym_1303) q aux_sym_9084 (z h' h1) fun N => by
    obtain ⟨τ, τ', t1, t2, aux_sym_9222, aux_sym_8421⟩ := H N
    refine ⟨τ, τ', t1, t2 y, aux_sym_9222, fun E aux_sym_5432 => ⟨32 * E + k + 2, fun j => ?_⟩⟩
    obtain ⟨w, hw⟩ := aux_sym_8421 E aux_sym_5432 j r s
    obtain ⟨a, b, o⟩ := aux_exists_lem_188 (show η h' * ∑ a, ∑ b, η (w a b) * G a b ∈ aux_sym_7136 p η h' (32 * E + j / E + k + 1) by
      simp only [Finset.mul_sum, mul_left_comm (η h')]
      exact sum_mem fun a _ => sum_mem fun b _ => mul_mem (aux_mem_lem_96 _) (h2 (a, b) _))
    rw [← hw, eq_add_of_sub_eq e, map_add, map_add, t1, coeff_map, map_mul, map_pow, map_natCast, ← map_natCast (C (R := S)),
      ← map_pow C, coeff_C_mul] at o
    rw [show 32 * E + k + 2 + j / E = 32 * E + j / E + k + 2 by ring]
    generalize 32 * E + j / E = d at o ⊢
    obtain ⟨a', ha⟩ := aux_lem_2370 g sat (d + k) (a - h' ^ (d + k + 2) * p ^ d * coeff j (τ r₀))
      ⟨η h' ^ (d + k + 2) * coeff j (τ' y) - p * b, by
        simp only [map_sub, map_mul, map_pow, map_natCast]; linear_combination -o⟩
    refine ⟨a', b, (g.pow (d + k)).1 ?_⟩
    have := congrArg η ha
    simp only [map_sub, map_mul, map_pow, map_natCast] at this ⊢
    linear_combination o + this
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨b, aux_sym_1303⟩ := aux_sym_1303
  obtain ⟨v, aux_sym_6589⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (i (a₁ := Ideal.Quotient.mk _ a)
    (a₂ := Ideal.Quotient.mk _ (h ^ l * c)) (by
      have := congrArg κ aux_sym_1303
      rw [map_sub, map_mul, map_mul, ← map_pow, aux_sym_2730, aux_sym_2730, ← hc, ← map_natCast η, aux_sym_2730, map_natCast, CharP.cast_eq_zero (R ⧸ _), map_zero,
        zero_mul, sub_eq_zero] at this
      rw [← this, map_mul, map_mul])))
  obtain ⟨w, hw⟩ : (p : S) ∣ y - η c := (u.pow l).dvd_mul_left.1 ⟨b + η v, by
    have := congrArg η aux_sym_6589
    simp only [map_sub, map_mul, map_pow, map_natCast] at this
    linear_combination aux_sym_1303 + this⟩
  exact ⟨r₀ + p ^ k * c, w, by simp only [map_add, map_mul, map_pow, map_natCast]; linear_combination e + p ^ k * hw⟩
end

end aux_sym_6671.aux_sym_6522
