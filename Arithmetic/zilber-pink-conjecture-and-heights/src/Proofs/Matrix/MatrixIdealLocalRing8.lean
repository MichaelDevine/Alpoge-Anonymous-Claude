import Proofs.Matrix.MatrixLocalRingRingHomEq2
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566.aux_sym_10
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R] {Λ : AuxStruct24 l} {A : Subring R} {Ψ h_step_17131 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : aux_sym_5046 n R}

open IsLocalRing
variable {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ} {ρ : K → K} {s : List (Fin n)}
variable (O ϖ ρ) in
def aux_sym_8586 (r : ℕ) : Type := {z : K // ρ z = z ∧ ϖ.1 ^ r * z ∈ O.toSubring}
theorem card_eq_lem_101 (d : idealDef O ϖ) (σ : aux_sym_4509 O.toSubring ρ) (r : ℕ) : Nat.card (aux_sym_8586 O ϖ ρ r) = Nat.card (ResidueField O) ^ r := by
  obtain ⟨aux_sym_10648, h, e⟩ := d
  haveI : IsPrincipalIdealRing O := ⟨fun I => IsBezout.isPrincipal_of_FG I (IsNoetherian.noetherian I)⟩
  have p0 := pow_ne_zero r ϖ.ne_zero
  have ne : maximalIdeal O ≠ ⊥ := by
    rw [e, Ne, Ideal.span_singleton_eq_bot]; exact fun z => ϖ.ne_zero (congrArg Subtype.val z)
  refine (Nat.card_eq_of_bijective (fun z : aux_sym_8586 O ϖ ρ r => Ideal.Quotient.mk (maximalIdeal O ^ r) ⟨_, z.2.2⟩)
    ⟨fun z z' f => ?_, fun ξ => ?_⟩).trans (cardQuot_pow_of_prime ne)
  · have f := Ideal.Quotient.eq.1 f
    rw [e, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at f
    obtain ⟨c, hc⟩ := f
    have hc : ϖ.1 ^ r * z.1 - ϖ.1 ^ r * z'.1 = ϖ.1 ^ r * c.1 := congrArg Subtype.val hc
    rw [← mul_sub, mul_right_inj' p0] at hc
    exact Subtype.ext (z.2.1.symm.trans ((σ.eq _ _ (hc ▸ c.2)).trans z'.2.1))
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective ξ
    have k : ϖ.1 ^ r * ρ (b.1 / ϖ.1 ^ r) - b.1 = ϖ.1 ^ r * (ρ (b.1 / ϖ.1 ^ r) - b.1 / ϖ.1 ^ r) := by rw [mul_sub, mul_div_cancel₀ _ p0]
    refine ⟨⟨ρ (b.1 / ϖ.1 ^ r), σ.eq _ _ (σ.sub _), ?_⟩, Ideal.Quotient.eq.2 ?_⟩
    · rw [eq_add_of_sub_eq k]; exact add_mem (mul_mem (pow_mem h _) (σ.sub _)) b.2
    · rw [e, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨⟨_, σ.sub _⟩, Subtype.ext k⟩
theorem aux_sym_10328.aux_sym_344 (φ : aux_sym_10328 O ϖ) {r : ℤ} (h : 0 < r) {z : O.toSubring} {b} (hb : b ∈ O.toSubring) (e : z.1 = (ϖ ^ r).1 * b) : ¬IsUnit z := fun u => by
  obtain ⟨t, t1, t2⟩ := aux_eq_lem_11576 u
  have : (ϖ ^ (-r)).1 ∈ O.toSubring := by
    rw [_root_.zpow_neg, Units.inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, ← e, t2] : (ϖ ^ r).1 * (b * t) = 1)]
    exact mul_mem hb t1
  have := (φ.pow _).1 this
  omega
theorem aux_sym_10328.aux_decl_448 (φ : aux_sym_10328 O ϖ) {z : O.toSubring} (h : ¬IsUnit z) : (ϖ ^ (-1 : ℤ)).1 * z.1 ∈ O.toSubring := by
  by_cases z0 : z.1 = 0
  · rw [z0, mul_zero]; exact zero_mem _
  obtain ⟨a, e⟩ := isUnit_iff_ne_zero.2 z0
  obtain ⟨r, ε, p, rfl⟩ := φ.fac a
  rw [← e, Units.val_mul, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add]
  refine mul_mem ((φ.pow _).2 (by_contra fun f => h (IsUnit.of_mul_eq_one ⟨_, mul_mem ((φ.pow (-r)).2 (by omega)) p.2⟩
    (Subtype.ext ?_)))) p.1
  show z.1 * ((ϖ ^ (-r)).1 * ε⁻¹.1) = 1
  rw [← e, ← Units.val_mul, ← Units.val_mul, _root_.zpow_neg, ← mul_inv, mul_inv_cancel, Units.val_one]
theorem aux_lem_462 {M M' : aux_sym_5046 n A} (h : A.subtype.mapMatrix M = A.subtype.mapMatrix M') : M = M' :=
  Matrix.ext fun a b => Subtype.ext (aux_sym_6188 h a b)
theorem aux_eq_zero_lem_1548 (σ : aux_sym_4509 O.toSubring ρ) {r} (h : r = 0) (z : aux_sym_8586 O ϖ ρ r) : z.1 = 0 := by
  subst h
  obtain ⟨z, p, q⟩ := z
  exact p.symm.trans ((σ.eq z 0 (by simpa using q)).trans σ.zero)
theorem AuxNs1249.aux_sym_16 [IsLocalRing A] (γ' : AuxNs1249 H A) {ϖ : Rˣ} {ρ : R → R} (hϖ : ϖ.1 ∈ A)
    (nu : ∀ {r : ℤ}, 0 < r → ∀ {z : A} {b}, b ∈ A → z.1 = (ϖ ^ r).1 * b → ¬IsUnit z)
    (aux_sym_3308 : ∀ {z : A}, ¬IsUnit z → (ϖ ^ (-1 : ℤ)).1 * z.1 ∈ A) (aux_sym_7269 : subringDef_10 H A Λ) (σ : aux_sym_4509 A ρ)
    (nd : s.Nodup) (hs : ∀ i, i ∈ s ↔ H.wt i ∈ aux_sym_326 Λ ν 0) {u y : aux_sym_5046 n A} (hu : u ∈ U H ⊤ {v | v ∈ aux_sym_326 Λ μ 0 ∧ 0 < v ⬝ᵥ ν})
    (hy : y ∈ aux_sym_7730 H _ Λ ν) : ∃ a : aux_sym_3583 n R, (∀ i, i ∉ s → a i = 0) ∧ (∀ i, ρ (a i) = a i) ∧
      (∀ i, (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a i ∈ A) ∧ (∀ i, H.wt i ⬝ᵥ μ ≤ 0 → (ϖ ^ (-1 + H.wt i ⬝ᵥ ν)).1 * a i ∈ A) ∧
      aux_sym_491 H Λ A (A.subtype.mapMatrix (u * y) * H.aux_sym_9569 ν ϖ) (H.aux_sym_9569 ν ϖ * F H s a) := by
  have γ := (γ'.map A.subtype).toAuxStruct77
  obtain ⟨v, v1, v0, m, m1, v', v2, rfl⟩ := γ'.aux_eq_lem_3089 aux_sym_7269 hy
  have u1 := aux_mem_lem_1301 γ'.two (mul_mem (aux_mem_lem_1318 hu fun i _ q => ⟨q.1.1, q.2⟩) v1)
  have aux_sym_1112 := aux_sym_5801 γ'.two m1
  have h1 := (((aux_decl_979 hϖ (aux_mem_lem_1301 γ'.two v2) fun i _ p => ⟨p.1, by have := p.2; rw [dotProduct_neg] at this; omega⟩).mul _).trans
    ⟨_, aux_lem_12449 inf_le_left aux_sym_1112, aux_eq_lem_6796 aux_sym_1112 (fun v p => neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans (aux_iff_lem_1787.1 p).2)) ϖ⟩).mul
      (A.subtype.mapMatrix (u * v))
  have pi := aux_eq_lem_1721 (H := H) ν ϖ
  obtain ⟨W, aux_sym_3055, aux_sym_2416⟩ := aux_eq_lem_13333 (subring_mem_lem_12 (-ν) ϖ) (aux_mem_lem_297 u1)
  have aux_sym_9490 : H.aux_sym_9569 ν ϖ * W = A.subtype.mapMatrix (u * v) * H.aux_sym_9569 ν ϖ := by
    rw [← mul_one W, ← mul_eq_one_comm.1 pi, ← mul_assoc W, ← aux_sym_2416, ← mul_assoc, ← mul_assoc, pi, one_mul]
  obtain ⟨a, a1, a2, z, aux_sym_7014, aux_sym_619⟩ := aux_lem_8783 γ nd hs σ aux_sym_3055
  obtain ⟨M, p1, p2⟩ := aux_lem_13099 (P := fun z => ∃ M : aux_sym_5046 n A, (residue A).mapMatrix M = 1 ∧
    H.aux_sym_9569 ν ϖ * z = A.subtype.mapMatrix M * H.aux_sym_9569 ν ϖ) ⟨1, map_one _, by rw [map_one, one_mul, mul_one]⟩
    (fun i _ q b r => ⟨x H i ⟨_, mul_mem (aux_mem_lem_2558 hϖ q.2.le) r⟩, by
      rw [aux_sym_1708 _ γ'.two, (residue_eq_zero_iff _).2 (nu q.2 r rfl), aux_eq_lem_213], by rw [aux_sym_1708 _ γ'.two, aux_eq_lem_6558]; rfl⟩)
    (fun _ _ ⟨M, p, q⟩ ⟨M', p', q'⟩ => ⟨M * M', by rw [map_mul, p, p', one_mul], by
      rw [← mul_assoc, q, mul_assoc, q', map_mul, mul_assoc]⟩) aux_sym_7014
  have e1 : F H s (fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a i) = A.subtype.mapMatrix (u * v * M) := by
    rw [← mul_one (F H s _), ← pi, ← mul_assoc, ← eq_of_list_lem_116, aux_sym_619, ← mul_assoc, aux_sym_9490, mul_assoc _ _ z, p2, map_mul _ _ M, mul_assoc, mul_assoc, pi,
      mul_one]
  have a3 := aux_mem_lem_1529 γ γ'.toAuxStruct77 nd hs (a := fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a i) (fun i q => by simp only [a1 i q, mul_zero])
    fun i j => by rw [e1]; exact ((u * v * M) i j).2
  have e2 : F H s (fun i => (⟨_, a3 i⟩ : A)) = u * v * M := aux_lem_462 (by rw [aux_eq_lem_15807 _ γ'.two]; exact e1)
  have aux_sym_7858 := congrArg (residue A).mapMatrix e2
  rw [aux_eq_lem_15807 _ γ'.two, map_mul, map_mul, v0, p1, mul_one, mul_one] at aux_sym_7858
  refine ⟨a, a1, a2, a3, fun i q => ?_, (aux_sym_491.aux_lem_439 (by simp only [map_mul, mul_assoc])).trans (h1.trans (aux_sym_491.symm ⟨z, aux_lem_27901 aux_sym_7014, ?_⟩ γ))⟩
  · have := aux_sym_3308 ((residue_eq_zero_iff _).1 (aux_eq_zero_lem_1304 (γ'.map (residue A)).toAuxStruct77 nd hs (fun j r => by
      rw [show (⟨_, a3 j⟩ : A) = 0 from Subtype.ext (by simp [a1 j r]), map_zero])
      (aux_sym_7858 ▸ aux_mem_lem_1318 (aux_mem_lem_2209 _ γ'.two hu) fun _ _ c => c.1) q))
    rwa [_root_.zpow_add, Units.val_mul, mul_assoc]
  · rw [aux_sym_619, ← mul_assoc, aux_sym_9490]
theorem aux_lem_5686 (γ : AuxStruct77 H R) : (g * ·) '' (G H Λ A : Set (aux_sym_5046 n R)) = (g' * ·) '' G H Λ A ↔ aux_sym_491 H Λ A g g' :=
  ⟨fun h => let ⟨k, p, q⟩ := h.le ⟨1, one_mem _, mul_one g⟩; ⟨k, p, q.symm⟩, fun h => Set.ext fun _ =>
    ⟨fun ⟨k, p, q⟩ => let ⟨k', p', q'⟩ := aux_sym_491.trans ⟨k, p, q.symm⟩ h; ⟨k', p', q'.symm⟩,
      fun ⟨k, p, q⟩ => let ⟨k', p', q'⟩ := aux_sym_491.trans ⟨k, p, q.symm⟩ (h.symm γ); ⟨k', p', q'.symm⟩⟩⟩

def finsetCardDef_69 : Prop := AuxNs366 fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ (q : ℕ), idealDef O ϖ → AuxNs149 c O.toSubring →
  0 < q → Nat.card (ResidueField O) = q → ∀ ν (s : Finset _), (∀ i, i ∈ s ↔ H.wt i ∈ Λ) → ∃ m : ℕ,
    Set.encard {S : Set (aux_sym_5046 _ F) | ∃ k ∈ G H Λ O.toSubring, S = (k * H.aux_sym_9569 ν ϖ * ·) '' G H Λ O.toSubring} = m ∧
      q ^ ∑ i ∈ s, (H.wt i ⬝ᵥ ν).toNat ≤ m ∧ q * m ≤ (q + c) * q ^ ∑ i ∈ s, (H.wt i ⬝ᵥ ν).toNat
theorem aux_lem_22032 (aux_sym_7269 : auxDef_10264) : finsetCardDef_69 := fun n l H σ => by
  classical
  obtain ⟨c, hc⟩ := aux_le_lem_10185 aux_sym_7269 σ
  refine ⟨c + n ^ n * n + 1, by omega, fun Λ K _ O ϖ q d ok q0 hq ν t ht => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.aux_sym_303
  have γ := (γ'.map O.toSubring.subtype).toAuxStruct77
  obtain ⟨ρ, τ⟩ := aux_decl_349 O.toSubring
  obtain ⟨s, nd, -, hs⟩ := aux_sym_6499 (H := H) (aux_sym_326 Λ ν 0)
  obtain ⟨r, r1, r2⟩ := γ'.aux_lem_184 (Λ := Λ) (A := ⊤) (γ'.map (Subring.topEquiv (R := O.toSubring)).symm.toRingHom).two
  obtain ⟨e, e1, e2, aux_sym_3644⟩ : ∃ e : Fin n → ℕ, (∀ i ∈ s, (e i : ℤ) = H.wt i ⬝ᵥ ν) ∧ (∀ i, i ∉ s → e i = 0) ∧
      ∑ i ∈ t, (H.wt i ⬝ᵥ ν).toNat = ∑ i, e i := by
    refine ⟨fun i => if i ∈ t then (H.wt i ⬝ᵥ ν).toNat else 0, fun i p => ?_, fun i p => ?_, by rw [Finset.sum_ite_mem, Finset.univ_inter]⟩
    · obtain ⟨p, p'⟩ := (hs i).1 p
      simp only [if_pos ((ht i).2 p)]; omega
    · have : H.wt i ∈ Λ → ¬(0 : ℤ) < H.wt i ⬝ᵥ ν := fun a b => p ((hs i).2 ⟨a, b⟩)
      by_cases f : i ∈ t
      · have := this ((ht i).1 f)
        simp only [if_pos f]; omega
      · simp only [if_neg f]
  rw [aux_sym_3644]
  have aux_sym_3836 : ∀ {k : ℕ} {z : ℤ}, (k : ℤ) = z → (ϖ ^ z).1 = ϖ.1 ^ k := fun h => by rw [← h, _root_.zpow_natCast, Units.val_pow_eq_pow_val]
  let aux_sym_8115 : (Fin n → ℕ) → Type := fun e => ∀ i, aux_sym_8586 O ϖ ρ (e i)
  have aux_sym_519 : ∀ e, Nat.card (aux_sym_8115 e) = q ^ ∑ i, e i := fun e => by
    rw [Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_congr rfl fun i _ => by rw [card_eq_lem_101 d τ, hq]
  haveI aux_sym_10569 : ∀ e, Finite (aux_sym_8115 e) := fun e => Nat.finite_of_card_ne_zero (by rw [aux_sym_519]; positivity)
  let cs : aux_sym_5046 n K → Set (aux_sym_5046 n K) := fun g => (g * ·) '' G H Λ O.toSubring
  let h_step_36782 : aux_sym_8115 e → Set (aux_sym_5046 n K) := fun ξ => cs (H.aux_sym_9569 ν ϖ * F H s fun i => (ξ i).1)
  let ψ : aux_sym_8115 e ⊕ (Σ p : (Fin n → Fin n) × {i // i ∈ s}, aux_sym_8115 (e - Pi.single p.2.1 1)) → Set (aux_sym_5046 n K) := Sum.elim h_step_36782 fun p =>
    cs (O.toSubring.subtype.mapMatrix (r p.1.1) * (H.aux_sym_9569 ν ϖ * F H s fun i => (p.2 i).1))
  generalize hS : {S : Set (aux_sym_5046 n K) | ∃ k ∈ G H Λ O.toSubring, S = (k * H.aux_sym_9569 ν ϖ * ·) '' G H Λ O.toSubring} = 𝒮
  have sub : 𝒮 ⊆ ψ '' Set.univ := by
    rw [← hS]
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨M, p, rfl⟩ := aux_lem_1765 γ'.two hk
    obtain ⟨μ, u, hu, y, hy, f⟩ := γ'.aux_decl_164 r1 r2 ν p
    obtain ⟨a, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := γ'.aux_sym_16 (aux_sym_1959 d).mem (aux_sym_1959 d).aux_sym_344 (aux_sym_1959 d).aux_decl_448 (b Λ) τ nd hs hu hy
    have aux_sym_1912 : ∀ i, ϖ.1 ^ e i * a i ∈ O.toSubring := fun i => by
      by_cases z : i ∈ s
      · rw [← aux_sym_3836 (e1 i z)]; exact a3 i
      · rw [a1 i z, mul_zero]; exact zero_mem _
    rcases f with rfl | ⟨f, i, aux_sym_7635, aux_sym_4725, rfl⟩
    · exact ⟨.inl fun i => ⟨a i, a2 i, aux_sym_1912 i⟩, trivial, ((aux_lem_5686 γ).2 aux_sym_6135).symm⟩
    refine ⟨.inr ⟨(f, ⟨i, (hs i).2 aux_sym_7635⟩), fun j => ⟨a j, a2 j, ?_⟩⟩, trivial, ((aux_lem_5686 γ).2 ?_).symm⟩
    · show ϖ.1 ^ (e j - (Pi.single i 1 : Fin n → ℕ) j) * a j ∈ _
      by_cases z : j = i
      · rw [z, Pi.single_eq_same, ← aux_sym_3836 (z := -1 + H.wt i ⬝ᵥ ν) (by have := e1 i ((hs i).2 aux_sym_7635); have := aux_sym_7635.2; omega)]
        exact aux_sym_6438 i aux_sym_4725
      · rw [Pi.single_eq_of_ne z]; exact aux_sym_1912 j
    · rw [map_mul, mul_assoc]; exact aux_sym_6135.mul _
  have fin := (Set.finite_univ.image ψ).subset sub
  have z0 : ∀ (ξ : aux_sym_8115 e) i, i ∉ s → (ξ i).1 = 0 := fun ξ i p => aux_eq_zero_lem_1548 τ (e2 i p) _
  refine ⟨𝒮.ncard, fin.cast_ncard_eq.symm, ?_, ?_⟩
  · rw [← aux_sym_519, ← Set.ncard_univ]
    refine Set.ncard_le_ncard_of_injOn h_step_36782 (fun ξ _ => hS ▸ ⟨_, aux_mem_lem_742 (s := s) (a := fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * (ξ i).1) fun i p =>
      aux_mem_lem_2281 (aux_ne_zero_lem_181 ((hs i).1 p)) ((hs i).1 p).1 (by rw [aux_sym_3836 (e1 i p)]; exact (ξ i).2.2), congrArg cs (eq_of_list_lem_116 _ _ _ _)⟩) (fun ξ _ aux_sym_444 _ f => ?_) fin
    have := ((aux_lem_5686 γ).1 f).mul (H.aux_sym_9569 (-ν) ϖ)
    rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 (aux_eq_lem_1721 ν ϖ), one_mul, one_mul] at this
    exact funext fun i => Subtype.ext (congrFun (aux_eq_lem_13072 γ nd hs τ γ'.toAuxStruct77 (z0 aux_sym_444) (z0 ξ) (fun i => (aux_sym_444 i).2.1) (fun i => (ξ i).2.1) this) i)
  · have h1 := (Set.ncard_le_ncard sub (Set.finite_univ.image ψ)).trans (Set.ncard_image_le Set.finite_univ)
    rw [Set.ncard_univ, Nat.card_sum, Nat.card_sigma, aux_sym_519] at h1
    have h2 : ∀ p : (Fin n → Fin n) × {i // i ∈ s}, q * Nat.card (aux_sym_8115 (e - Pi.single p.2.1 1)) = q ^ ∑ i, e i := fun p => by
      rw [aux_sym_519, ← pow_succ']
      congr 1
      rw [show 1 = ∑ j, (Pi.single p.2.1 1 : Fin n → ℕ) j by simp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := e1 _ p.2.2
      have := ((hs _).1 p.2.2).2
      by_cases z : j = p.2.1
      · simp [z]; omega
      · simp [z]
    have h3 : Fintype.card ((Fin n → Fin n) × {i // i ∈ s}) ≤ n ^ n * n := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))
    refine (Nat.mul_le_mul_left q h1).trans ?_
    rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl fun p _ => h2 p, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
theorem aux_lem_7228 (h : finsetCardDef_69) : AuxNs539 := fun n l H σ => by
  obtain ⟨c, -, h⟩ := h n l H σ
  refine ⟨c + 1, by omega, fun Λ K _ O ϖ q d ⟨b, aux_sym_8407, aux_sym_6691⟩ q0 hq ν t ht => ?_⟩
  obtain ⟨m, p1, p2, aux_sym_838⟩ := h Λ K O ϖ q d ⟨b * (c + 1 : ℕ), mul_mem aux_sym_8407 (natCast_mem _ _), by
    rw [← aux_sym_6691, Nat.factorial_succ, Nat.cast_mul, mul_assoc]⟩ q0 hq ν t ht
  refine ⟨m, p1, p2, Nat.le_of_mul_le_mul_left (aux_sym_838.trans ?_) q0⟩
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by nlinarith)

end aux_sym_6671.aux_sym_5566.aux_sym_10
