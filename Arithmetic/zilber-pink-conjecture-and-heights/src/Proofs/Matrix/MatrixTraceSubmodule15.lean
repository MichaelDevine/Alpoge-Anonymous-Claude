import Proofs.Polynomial.PolyMatrixTraceEq7
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.AuxNs3862
open Matrix Complex Filter Topology aux_sym_6671.L AuxNs1657 MatrixTraceNs8
def AuxNs4330 : Subalgebra ℚ (ℕ → ℚ) where
  carrier := {x | ∃ d : ℕ, 0 < d ∧ ∀ m, ∃ z : ℤ, d * x m = z}
  mul_mem' := fun ⟨d, a, b⟩ ⟨d', a', b'⟩ => ⟨d * d', mul_pos a a', fun m => by
    obtain ⟨z, h⟩ := b m; obtain ⟨z', h'⟩ := b' m
    exact ⟨z * z', by push_cast; rw [← h, ← h', Pi.mul_apply]; ring⟩⟩
  add_mem' := fun ⟨d, a, b⟩ ⟨d', a', b'⟩ => ⟨d * d', mul_pos a a', fun m => by
    obtain ⟨z, h⟩ := b m; obtain ⟨z', h'⟩ := b' m
    exact ⟨d' * z + d * z', by push_cast; rw [← h, ← h', Pi.add_apply]; ring⟩⟩
  algebraMap_mem' := fun q => ⟨q.den, q.den_pos, fun _ => ⟨q.num, q.den_mul_eq_num⟩⟩
def aux_sym_7762 : Ideal AuxNs4330 where
  carrier := {x | ∀ M : ℕ, 0 < M → ∀ᶠ m in atTop, ∃ z : ℤ, x.1 m = M * z}
  add_mem' := fun a b M h => ((a M h).and (b M h)).mono fun _ ⟨⟨z, u⟩, z', v⟩ =>
    ⟨z + z', (congrArg₂ (· + ·) u v).trans (by push_cast; ring)⟩
  zero_mem' := fun _ _ => .of_forall fun _ => ⟨0, by simp⟩
  smul_mem' := fun ⟨c, d, d0, hc⟩ x a M h => (a (M * d) (mul_pos h d0)).mono fun m ⟨z, u⟩ => by
    obtain ⟨w, v⟩ := hc m
    exact ⟨w * z, (congrArg (c m * ·) u).trans (by push_cast; rw [← v]; ring)⟩
abbrev AuxStruct8 := AuxNs4330 ⧸ aux_sym_7762
abbrev mk : AuxNs4330 →+* AuxStruct8 := Ideal.Quotient.mk aux_sym_7762
def ev (m : ℕ) : AuxNs4330 →+* ℚ := (Pi.evalRingHom _ m).comp AuxNs4330.val.toRingHom
def aux_sym_7502 : (ℕ → ℤ) →+* AuxNs4330 := ((Int.castRingHom ℚ).compLeft ℕ).codRestrict AuxNs4330 fun x => ⟨1, one_pos, fun m => ⟨x m, by simp⟩⟩
def aux_sym_8374 (N m : ℕ) : (ℕ → ℤ) →+* ZMod N := (Int.castRingHom _).comp (Pi.evalRingHom _ m)
def aux_sym_4731 : (ℕ → ℤ) →+* AuxStruct8 := mk.comp aux_sym_7502
abbrev aux_sym_3395 {n : ℕ} (R : Type) [CommRing R] : aux_sym_5046 n ℤ →+* aux_sym_5046 n R := (Int.castRingHom R).mapMatrix
def auxDef_7737 {n : ℕ} (B : ℕ → aux_sym_5046 n ℤ) : aux_sym_5046 n (ℕ → ℤ) := of fun i j m => B m i j
variable {n : ℕ} {D : AuxStruct54} {e : aux_sym_5046 D.n ℝ} {π : aux_sym_5046 D.n ℚ}
theorem ext {A B : aux_sym_5046 n AuxNs4330} (h : ∀ m, (ev m).mapMatrix A = (ev m).mapMatrix B) : A = B :=
  Matrix.ext fun i j => Subtype.ext (funext fun m => congrFun₂ (h m) i j)
theorem aux_eq_lem_11562 (B : ℕ → aux_sym_5046 n ℤ) (m) : (ev m).mapMatrix (aux_sym_7502.mapMatrix (auxDef_7737 B)) = aux_sym_3395 ℚ (B m) := rfl
theorem aux_eq_lem_14678 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : aux_sym_5046 n ℤ) : f.mapMatrix (aux_sym_3395 R A) = aux_sym_3395 S A :=
  Matrix.ext fun _ _ => map_intCast f _
theorem aux_sym_3336 {x y} (h : aux_sym_4731 x = aux_sym_4731 y) {N} (aux_sym_3759 : 0 < N) : ∀ᶠ m in atTop, aux_sym_8374 N m x = aux_sym_8374 N m y :=
  (Ideal.Quotient.eq.1 h N aux_sym_3759).mono fun m ⟨z, u⟩ => ((ZMod.intCast_eq_intCast_iff_dvd_sub (y m) (x m) N).2 ⟨z, by
    have : (x m : ℚ) - y m = N * z := u
    exact_mod_cast this⟩).symm
theorem aux_sym_7167 {A B : aux_sym_5046 n (ℕ → ℤ)} (h : aux_sym_4731.mapMatrix A = aux_sym_4731.mapMatrix B) {N} (aux_sym_3759 : 0 < N) :
    ∀ᶠ m in atTop, (aux_sym_8374 N m).mapMatrix A = (aux_sym_8374 N m).mapMatrix B := by
  simp only [← Matrix.ext_iff, eventually_all] at h ⊢
  exact fun i j => aux_sym_3336 (h i j) aux_sym_3759
theorem aux_iff_lem_1224 {N : ℕ} {A B : aux_sym_5046 n ℤ} : aux_sym_2711 N A B ↔ aux_sym_3395 (ZMod N) A = aux_sym_3395 (ZMod N) B :=
  (forall₂_congr fun i j => ((ZMod.intCast_eq_intCast_iff_dvd_sub (B i j) (A i j) N).symm.trans eq_comm)).trans Matrix.ext_iff
theorem aux_sym_10111 {N N' : ℕ} (h : N ∣ N') : D.aux_sym_5807 N' ≤ D.aux_sym_5807 N := Subgroup.closure_mono fun _ a =>
  ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 h).trans (a.2 i j)⟩
theorem aux_sym_8451 {N : ℕ} {β} (h : β ∈ D.aux_sym_5807 N) : aux_sym_3395 (ZMod N) β.1 = 1 := (aux_iff_lem_1224.1 (((aux_lem_8125 D N).1 β).1 h).2).trans (map_one _)
theorem aux_sym_3679 {A B : aux_sym_5046 D.n AuxNs4330} (h : ∀ N, 0 < N → 3 ∣ N → ∀ᶠ m in atTop, ∃ β ∈ D.aux_sym_5807 N,
    (ev m).mapMatrix A = aux_sym_5088 β * (ev m).mapMatrix B) : mk.mapMatrix A = mk.mapMatrix B := Matrix.ext fun i j =>
  Ideal.Quotient.eq.2 fun M M0 => by
    choose d d0 z hz using fun k => (B k j).2
    refine (h (3 * M * ∏ k, d k) (mul_pos (mul_pos three_pos M0) (Finset.prod_pos fun k _ => d0 k))
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).mono fun m ⟨β, b, c⟩ => ?_
    choose t ht using (((aux_lem_8125 D _).1 β).1 b).2 i
    choose s hs using fun k => Finset.dvd_prod_of_mem d (Finset.mem_univ k)
    refine ⟨∑ k, 3 * s k * t k * z k m, ?_⟩
    show ((ev m).mapMatrix A - (ev m).mapMatrix B) i j = _
    rw [c, ← sub_one_mul, show aux_sym_5088 β - 1 = aux_sym_3395 ℚ (β.1 - 1) by rw [map_sub, map_one]; rfl, mul_apply]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    show (((β.1 - 1) i k : ℤ) : ℚ) * (B k j).1 m = _
    rw [ht, hs k, ← hz]; push_cast; ring
theorem aux_lem_19642 {A : aux_sym_5046 D.n AuxNs4330} (h : ∀ m, aux_sym_10576 D.L ((ev m).mapMatrix A)) : aux_sym_10576 D.L A := fun x => ext fun m => by
  rw [map_mul, map_mul, aux_eq_lem_10227, aux_eq_lem_10227, ← aux_eq_lem_2050, h m]
theorem aux_lem_23277 (el : nhdsNormExpDef) (κ : ℕ → aux_sym_5527 D.n) (h : ∀ m, κ m ∈ D.aux_sym_5807 3) : N.AuxNs120 D (aux_sym_7502.mapMatrix (auxDef_7737 fun m => (κ m).1)) :=
  ⟨isUnit_det_of_right_inverse (B := aux_sym_7502.mapMatrix (auxDef_7737 fun m => (κ m)⁻¹.1)) (ext fun m => by
    rw [map_mul, map_one, aux_eq_lem_11562, aux_eq_lem_11562, ← map_mul, Units.mul_inv, map_one]), aux_lem_19642 fun m => (aux_lem_7079 el ((el D).2.2.1 _ (h m))).2⟩

theorem aux_sym_4629 (aux_sym_2 : aux_sym_6966) (aux_sym_8116 : complexEventuallyNhdsDef_17) (el : nhdsNormExpDef) (fx : auxDef_10392) (aux_sym_8248 : algHomDef_153) (aux_sym_5655 : F.AuxNs5713) (aux_sym_1033 : F.auxDef_6035) (h : aux_sym_1158 e π) {V} (t : D.AuxNs458 V D.y₀)
    (s : D.aux_sym_179 V D.y₀ = D.X) (aux_sym_5923 : ∀ v, π *ᵥ v ∈ V) {ν} (T : aux_sym_6157 D e ν) (a : ℕ → ℕ) (a0 : ∀ m, 0 < a m ∧ 3 ∣ a m)
    (a1 : ∀ N, 0 < N → ∀ᶠ m in atTop, N ∣ a m) : ∃ u, N.AuxNs120 D u ∧ u * (1 - aux_sym_3042 AuxStruct8 π) = 1 - aux_sym_3042 AuxStruct8 π ∧ ∀ g, aux_sym_9710 D g →
      ∀ A : aux_sym_5046 D.n AuxNs4330, (∀ m, (ev m).mapMatrix A = ν (a m) g) → mk.mapMatrix A * u = u * aux_sym_3042 AuxStruct8 g := by
  have h0 : ∀ g, aux_sym_9710 D g → ∃ A : aux_sym_5046 D.n AuxNs4330, ∀ m, (ev m).mapMatrix A = ν (a m) g := fun g k => by
    choose β _ b using fun m => (T.mem 3 g k).2 (a m) (a0 m).1 dvd_rfl (a0 m).2
    exact ⟨aux_sym_7502.mapMatrix (auxDef_7737 fun m => (β m).1) * aux_sym_3042 AuxNs4330 (ν 3 g), fun m => by rw [map_mul, b, eq_of_ring_hom_lem_161]; rfl⟩
  choose! R hR using h0
  obtain ⟨c, -, cm⟩ := Set.Nonempty.of_closure ⟨_, (aux_sym_1033 D).2.2 ⊤ D.y₀ ⟨t.1.1, fun _ _ _ _ => trivial, aux_lem_29828⟩⟩
  obtain ⟨e', i, -, aux_sym_4538, -⟩ := aux_sym_2 D
  rw [← MatrixSubmoduleNs20.aux_eq_lem_15695 aux_sym_8116 h.aux_sym_1889 i] at aux_sym_4538
  have aux_sym_7426 : ∀ {g g'}, aux_sym_9710 D g → aux_sym_9710 D g' → aux_sym_9710 D (g * g') := fun a b => ((el D).2.1 _ a).2.2.1 _ b
  have mu : ∀ g g', aux_sym_9710 D g → aux_sym_9710 D g' → mk.mapMatrix (R (g * g')) = mk.mapMatrix (R g) * mk.mapMatrix (R g') := fun g g' k k' => by
    rw [← map_mul]
    refine aux_sym_3679 fun N aux_sym_3759 aux_sym_5246 => ?_
    obtain ⟨N', aux_sym_3389, aux_sym_8407, aux_sym_6691⟩ := T.mul N g g' aux_sym_3759 aux_sym_5246 k k'
    refine (a1 N' aux_sym_3389).mono fun m d => ?_
    obtain ⟨β, c1, c2⟩ := aux_sym_6691 _ (a0 m).1 d
    obtain ⟨β₁, aux_sym_10146, aux_sym_10046⟩ := (T.mem N _ (aux_sym_7426 k k')).2 _ (a0 m).1 aux_sym_5246 (aux_sym_8407.trans d)
    obtain ⟨β₂, aux_sym_4544, aux_sym_6327⟩ := (T.mem N _ k).2 _ (a0 m).1 aux_sym_5246 (aux_sym_8407.trans d)
    refine ⟨β₁ * β * β₂⁻¹, mul_mem (mul_mem aux_sym_10146 c1) (inv_mem aux_sym_4544), ?_⟩
    rw [map_mul, hR _ (aux_sym_7426 k k'), hR _ k, hR _ k', aux_sym_10046, c2, aux_sym_6327, ← mul_assoc (aux_sym_5088 (_ * _)), ← mul_assoc (aux_sym_5088 (_ * _)),
      show aux_sym_5088 (β₁ * β * β₂⁻¹) * aux_sym_5088 β₂ = aux_sym_5088 β₁ * aux_sym_5088 β from (aux_eq_lem_4990 _ _).symm.trans (by rw [inv_mul_cancel_right, aux_eq_lem_4990]; rfl)]
    simp only [mul_assoc]
  have cp : ∀ (z : aux_sym_5046 D.n ℚ) (A : aux_sym_5046 D.n AuxNs4330), (∀ m, (ev m).mapMatrix A * z = z * (ev m).mapMatrix A) →
      mk.mapMatrix A * aux_sym_3042 AuxStruct8 z = aux_sym_3042 AuxStruct8 z * mk.mapMatrix A := fun z A k => by
    rw [← eq_of_ring_hom_lem_161 mk, ← map_mul, ← map_mul]
    exact congrArg _ (ext fun m => by rw [map_mul, map_mul, eq_of_ring_hom_lem_161]; exact k m)
  have aux_sym_1123 : aux_sym_9224 (aux_sym_3042 AuxStruct8 π) := h.ce.map (algebraMap ℚ AuxStruct8)
  have G : ∀ g, aux_sym_9710 D g → aux_sym_3042 AuxStruct8 g * aux_sym_3042 AuxStruct8 π = aux_sym_3042 AuxStruct8 π * aux_sym_3042 AuxStruct8 g := fun g k => by rw [← map_mul, h.aux_sym_1126 el k, map_mul]
  have G' : ∀ g, aux_sym_9710 D g → mk.mapMatrix (R g) * aux_sym_3042 AuxStruct8 π = aux_sym_3042 AuxStruct8 π * mk.mapMatrix (R g) := fun g k =>
    cp _ _ fun m => by rw [hR g k]; exact h.aux_sym_1126 el (T.mem _ g k).1
  obtain ⟨u, u1, -, aux_sym_10939, u4⟩ := aux_sym_6162 (p := aux_sym_3042 AuxStruct8 π) el aux_sym_8248 fx t s h.ce (fun x => Submodule.subset_span ⟨_, aux_sym_5923 x, rfl⟩) cm
    self_mem_nhdsWithin rfl G _ (h.aux_sym_115 aux_sym_2 aux_sym_8116 aux_sym_5655) (fun g => mk.mapMatrix (R g)) fun g k _ => ⟨⟨by
      choose β aux_sym_8407 aux_sym_6691 using fun m => (T.int _ (a0 m).1 (a0 m).2 1 (one_mem _)).1
      have g1 := (el D).2.2.1 1 (one_mem _)
      have := (aux_lem_20448 mk (aux_lem_23277 el β aux_sym_8407)).1
      rw [← show R (aux_sym_5088 1) = aux_sym_7502.mapMatrix (auxDef_7737 fun m => (β m).1) from ext fun m => (hR _ g1 m).trans (aux_sym_6691 m), show aux_sym_5088 (1 : aux_sym_5527 D.n) = g * g⁻¹ from
        aux_eq_lem_9070.trans (mul_nonsing_inv _ (aux_lem_7079 el k).1).symm, mu _ _ k ((el D).2.1 g k).1, det_mul] at this
      exact isUnit_of_mul_isUnit_left this, (aux_iff_lem_423 _ _).2 fun j => congrArg _ (aux_lem_19642 (fun m => by
        rw [hR g k]; exact (aux_lem_7079 el (T.mem _ g k).1).2) _)⟩, G' g k, fun g' k' _ _ => by rw [mu g g' k k'], fun q hq f => by
      obtain ⟨δ, η, d1, d2, d3, aux_sym_5663, aux_sym_6133⟩ := T.aux_sym_3447 g q hq k f
      choose κ aux_sym_5336 β aux_sym_5555 aux_sym_3657 using fun m => aux_sym_6133 _ (a0 m).1 (a0 m).2
      have aux_sym_7014 := aux_lem_20448 mk (aux_lem_23277 el κ aux_sym_5336)
      have aux_sym_619 := cp π (aux_sym_7502.mapMatrix (auxDef_7737 fun m => (κ m).1)) fun m => h.aux_sym_1126 el ((el D).2.2.1 _ (aux_sym_5336 m))
      have aux_sym_2634 := fun l : ℝ →ₗ[ℚ] ℚ => cp (e.map l) (aux_sym_7502.mapMatrix (auxDef_7737 fun m => (κ m).1)) fun m => (eq_of_linear_map_lem_81 l _).symm.trans
        ((congrArg (·.map l) (aux_sym_4538 _ ((el D).2.1 _ ((el D).2.2.1 _ (aux_sym_5336 m))).2.1)).trans (eq_of_linear_map_lem_54 l _))
      have aux_sym_6603 := aux_sym_3679 (A := R g * aux_sym_7502.mapMatrix (auxDef_7737 fun m => (κ m).1)) (B := aux_sym_7502.mapMatrix (auxDef_7737 fun m => (κ m).1) * aux_sym_3042 AuxNs4330 δ)
        fun N aux_sym_3759 _ => (a1 N aux_sym_3759).mono fun m d => ⟨β m, aux_sym_10111 d (aux_sym_5555 m), by
          rw [map_mul, map_mul, hR g k, aux_sym_3657, eq_of_ring_hom_lem_161, aux_eq_lem_11562, mul_assoc, show aux_sym_5088 (κ m)⁻¹ * aux_sym_3395 ℚ (κ m).1 = 1 from (aux_eq_lem_10532 _).2,
            mul_one, show aux_sym_5088 (β m * κ m) = aux_sym_5088 (β m) * aux_sym_3395 ℚ (κ m).1 from aux_eq_lem_4990 _ _, mul_assoc]; rfl⟩
      rw [map_mul, map_mul, eq_of_ring_hom_lem_161] at aux_sym_6603
      generalize mk.mapMatrix (aux_sym_7502.mapMatrix (auxDef_7737 fun m => (κ m).1)) = w at aux_sym_7014 aux_sym_619 aux_sym_2634 aux_sym_6603
      refine ⟨?_, fun x b => ?_⟩
      · rintro _ ⟨l, rfl⟩
        have t1 : (e * aux_sym_4062 δ).trace = (e * aux_sym_4062 g).trace := ofReal_injective (by
          have := congrArg (fun M => (M * η⁻¹).trace) aux_sym_5663
          simp only [mul_nonsing_inv_cancel_right _ _ d2.1] at this
          rw [trace_mul_comm, nonsing_inv_mul_cancel_left _ _ d2.1] at this
          exact (AddMonoidHom.map_trace ofRealHom _).trans (this.trans (AddMonoidHom.map_trace ofRealHom _).symm))
        show (aux_sym_3042 AuxStruct8 (e.map l) * _).trace = algebraMap ℚ AuxStruct8 (e.map l * π * g).trace
        rw [← mul_nonsing_inv_cancel_right w (aux_sym_3042 AuxStruct8 (e.map l) * _) aux_sym_7014.1, mul_assoc _ _ w, mul_assoc _ _ w, ← aux_sym_619, ← mul_assoc _ w, aux_sym_6603,
          mul_assoc w, ← mul_assoc _ w, ← aux_sym_2634, trace_mul_comm, mul_assoc w, nonsing_inv_mul_cancel_left _ _ aux_sym_7014.1, ← map_mul, ← map_mul,
          h.aux_sym_1126 el d1, mul_assoc, trace_eq_of_linear_map_lem, aux_eq_lem_15563, ← mul_assoc e, h.aux_sym_2, ← t1, ← h.aux_sym_2, mul_assoc, ← aux_eq_lem_15563, ← trace_eq_of_linear_map_lem, h.aux_sym_2]
        exact (AddMonoidHom.map_trace (algebraMap ℚ AuxStruct8) _).symm
      · obtain ⟨x', c⟩ := h.aux_decl_224 aux_sym_2 aux_sym_8116 el b d1 d2 d3 aux_sym_5663
        exact ⟨_, aux_sym_995.conj aux_sym_1123 aux_sym_7014 aux_sym_619 (by rw [map_mul, mul_assoc, G δ d1]) (by rw [mul_assoc, G' g k]) (by
          rw [mul_assoc, aux_sym_6603, map_mul, ← mul_assoc, ← aux_sym_619, mul_assoc]) (alg_hom_lem_20 AuxStruct8 c)⟩⟩
  refine ⟨u, u1, aux_sym_10939, fun g k A hA => ?_⟩
  obtain rfl : A = R g := ext fun m => (hA m).trans (hR g k m).symm
  have v1 := congrArg (aux_sym_3042 AuxStruct8) (h.aux_sym_35 k)
  have v2 := congrArg mk.mapMatrix (ext (A := R g * aux_sym_3042 AuxNs4330 (1 - π)) (B := aux_sym_3042 AuxNs4330 (1 - π)) fun m => by
    rw [map_mul, eq_of_ring_hom_lem_161, hR g k]; exact h.aux_sym_35 (T.mem _ g k).1)
  rw [map_mul, eq_of_ring_hom_lem_161] at v2
  rw [map_mul] at v1
  rw [map_sub, map_one] at v1 v2
  rw [← mul_one (_ * u), ← mul_one (u * _), ← add_sub_cancel (aux_sym_3042 AuxStruct8 π) 1, add_sub_assoc', add_sub_assoc, mul_add, mul_add,
    u4 g k self_mem_nhdsWithin, mul_assoc _ u (1 - _), aux_sym_10939, v2, mul_assoc u _ (1 - _), v1, aux_sym_10939]

end aux_sym_6671.aux_sym_2962.AuxNs3862
