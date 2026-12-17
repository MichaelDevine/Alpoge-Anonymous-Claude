import Proofs.Matrix.MatrixLocalRingRingHomEq2
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566.aux_sym_10
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R] {Λ : AuxStruct24 l} {A : Subring R} {Ψ h_step_17131 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : aux_sym_5046 n R}

theorem eq_of_prime_lem_106 {B : Type} [Ring B] [Algebra R B] {p : ℕ} (hp : p.Prime) (aux_sym_10106 : 6 ≤ p) {ε : R} (e1 : ε * ε = 0) (e2 : p * ε = 0) {N : B}
    (h : N ^ 3 = 0) (Y : B) : (N + ε • Y + 1) ^ p = (N + 1) ^ p := by
  have k : ∀ m : ℕ, ∃ W, (N + ε • Y) ^ m = N ^ m + ε • W := fun m => by
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨W, e⟩ := ih
      exact ⟨N ^ m * Y + W * (N + ε • Y), by rw [pow_succ, e, add_mul, mul_add, mul_smul_comm, smul_mul_assoc, ← pow_succ, add_assoc, ← smul_add]⟩
  rw [(Commute.one_right _).add_pow, (Commute.one_right _).add_pow]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [one_pow, mul_one, mul_one]
  by_cases m0 : m = 0
  · rw [m0, pow_zero, pow_zero]
  by_cases m1 : m < p
  · obtain ⟨W, e⟩ := k m
    obtain ⟨c, f⟩ := hp.dvd_choose_self m0 m1
    rw [e, add_mul, ← nsmul_eq_mul' (ε • W), ← smul_assoc, nsmul_eq_mul, f, Nat.cast_mul (α := R), mul_right_comm, e2, zero_mul, zero_smul,
      add_zero]
  · obtain ⟨W, e⟩ := k 3
    rw [pow_eq_zero_of_le (by omega) h, pow_eq_zero_of_le (show 3 + 3 ≤ m by omega) (by
      rw [pow_add, e, h, zero_add, smul_mul_smul_comm, e1, zero_smul])]
theorem aux_eq_lem_4646 (γ : AuxStruct77 H R) (hi : H.wt i ≠ 0) (a : R) (k : ℕ) : x H i a ^ k = x H i (k * a) := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, aux_eq_lem_213]
  | succ k ih => rw [pow_succ, ih, γ.aux_sym_9418 hi, Nat.cast_succ, add_mul, one_mul]
theorem aux_eq_zero_lem_1909 (γ : AuxStruct77 H R) (hi : H.wt i ≠ 0) (a : R) : (x H i a - 1) ^ 3 = 0 := by
  rw [show x H i a - 1 = ad H.L R (Pi.single i 1) * (a • 1 + (Ring.inverse 2 * a ^ 2) • ad H.L R (Pi.single i 1)) by
    rw [x, mul_add, mul_smul_comm, mul_smul_comm, mul_one, ← pow_two, add_assoc, add_sub_cancel_left],
    (((Commute.one_right _).smul_right a).add_right ((Commute.refl _).smul_right _)).mul_pow, γ.aux_sym_8728 i hi, zero_mul]
section
variable {R' : Type} [CommRing R'] (φ : R →+* R') {S : Submonoid (aux_sym_5046 n R)}
theorem aux_mem_lem_1440 (h : g ∈ T H A) : φ.mapMatrix g ∈ T H ⊤ :=
  aux_sym_10381 (M := (T H ⊤).comap φ.mapMatrix) (fun ν u _ _ => show φ.mapMatrix _ ∈ _ from aux_sym_10593 (H := H) φ ν u ▸ subring_mem_lem_12 ν _) h
theorem AuxNs1249.aux_mem_lem_2013 (γ : AuxNs1249 H R) (k : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → φ a = 0 → x H i a ∈ S) (h : g ∈ aux_sym_10408 H Λ ⊤ ν) (e : φ.mapMatrix g = 1) :
    g ∈ S := by
  obtain ⟨s, nd, -, hs⟩ := aux_sym_6499 (H := H) (aux_sym_326 Λ ν 0)
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ.toAuxStruct77.aux_sym_110 (aux_mem_lem_19 Λ) nd hs ((aux_sym_4018 γ.toAuxStruct77).1 h)
  rw [aux_eq_lem_15807 _ γ.two] at e
  have := ((γ.map φ).toAuxStruct77.aux_sym_110 (aux_mem_lem_19 Λ) nd hs (one_mem _)).unique ⟨fun i p => by rw [a1 i p, map_zero], e.symm⟩ ⟨fun _ _ => rfl, (aux_sym_7334 s).symm⟩
  exact aux_mem_lem_742 fun i p => k i _ (aux_ne_zero_lem_181 ((hs i).1 p)) ((hs i).1 p).1 (congrFun this i)
theorem AuxNs1249.aux_decl_255 [IsLocalRing R] [Nontrivial R'] (γ : AuxNs1249 H R) (aux_sym_7269 : subringDef_10 H R Λ) (k : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → φ a = 0 → x H i a ∈ S)
    (t : ∀ t ∈ T H ⊤, φ.mapMatrix t = 1 → t ∈ S) (h : g ∈ G H Λ ⊤) (e : φ.mapMatrix g = 1) : g ∈ S := by
  have γ' := γ.map φ
  obtain ⟨g', -, f⟩ := aux_lem_3476 γ.toAuxStruct77 h
  obtain ⟨u, a1, u', a2, m, a3, rfl⟩ := aux_sym_7269 1 g h (aux_sym_10551 f fun a b c z => (z.map φ).ne_zero
    ((aux_sym_6188 e a b).trans (one_apply_ne fun y => by simp [y] at c)))
  have aux_sym_6438 := aux_mem_lem_1370 (aux_sym_6287 γ.aux_sym_8325) a3
  have aux_sym_8407 : φ.mapMatrix u ∈ aux_sym_10408 H Λ ⊤ (-1) := aux_mem_lem_2209 φ γ.two a1
  have aux_sym_6691 : φ.mapMatrix u' ∈ aux_sym_10408 H Λ ⊤ 1 := aux_mem_lem_2209 φ γ.two a2
  obtain ⟨v, v1, v2⟩ := aux_lem_11867 γ'.toAuxStruct77 aux_sym_8407
  rw [map_mul, map_mul, mul_assoc] at e
  have e1 : v * 1 = φ.mapMatrix m * φ.mapMatrix u' := by rw [← e, ← mul_assoc, mul_eq_one_comm.1 v2, one_mul]
  have e2 := γ'.aux_sym_1626 aux_lem_25729 (by rw [one_mul, mul_one, aux_eq_lem_9392]) (aux_lem_7219 (aux_mem_lem_1440 φ aux_sym_6438)) (aux_lem_4425 (aux_mem_lem_1440 φ aux_sym_6438)) v1 aux_sym_6691 e1
  rw [← e2, mul_one, one_mul] at e1
  have aux_sym_7858 := aux_eq_lem_11085 γ'.toAuxStruct77 aux_sym_6691 (e1 ▸ v1)
  rw [← e2, aux_sym_7858, mul_one, mul_one] at e
  exact mul_mem (mul_mem (γ.aux_mem_lem_2013 φ k a1 e) (t m aux_sym_6438 e2.symm)) (γ.aux_mem_lem_2013 φ k a2 aux_sym_7858)
end
theorem aux_iff_lem_1830 {I : Ideal R} : idealDef_9 I g g' ↔ (Ideal.Quotient.mk I).mapMatrix g = (Ideal.Quotient.mk I).mapMatrix g' :=
  ⟨fun h => Matrix.ext fun a b => Ideal.Quotient.eq.2 (h a b), fun h a b => Ideal.Quotient.eq.1 (aux_sym_6188 h a b)⟩
theorem eq_of_ideal_ring_hom_lem_4 (γ : AuxNs1249 H R) {R' : Type} [CommRing R'] (ψ : R →+* R') {p : ℕ} (hp : p.Prime) (aux_sym_10106 : 6 ≤ p) {ε a : R} (e1 : ψ ε * ψ ε = 0)
    (e2 : p * ψ ε = 0) (hi : H.wt i ≠ 0) (h : idealDef_9 (Ideal.span {ε}) (x H i a) g) : ψ.mapMatrix (g ^ p) = ψ.mapMatrix (x H i (p * a)) := by
  choose Y hY using fun a b => Ideal.mem_span_singleton.1 (h a b)
  have e : ψ.mapMatrix g = x H i (ψ a) - 1 + ψ ε • ψ.mapMatrix (-of Y) + 1 := by
    rw [add_right_comm, sub_add_cancel, ← aux_sym_1708 ψ γ.two]
    ext b c
    show ψ (g b c) = ψ (x H i a b c) + ψ ε * ψ (-Y b c)
    rw [← map_mul, ← map_add, mul_neg, ← hY, Matrix.sub_apply]
    congr 1; ring
  rw [map_pow, e, eq_of_prime_lem_106 hp aux_sym_10106 e1 e2 (aux_eq_zero_lem_1909 (γ.map ψ).toAuxStruct77 hi _), sub_add_cancel, ← aux_sym_1708 ψ γ.two, ← map_pow, aux_eq_lem_4646 γ.toAuxStruct77 hi]
theorem AuxNs1249.aux_sym_4794 [IsLocalRing R] (γ : AuxNs1249 H R) (aux_sym_7269 : subringDef_10 H R Λ) {p : ℕ} (hp : p.Prime) (aux_sym_10106 : 6 ≤ p) (nu : ¬IsUnit (p : R))
    {S : Submonoid (aux_sym_5046 n R)} (h1 : S ≤ G H Λ ⊤) (h2 : T H ⊤ ≤ S) (j : ℕ)
    (h : ∀ g ∈ G H Λ ⊤, ∃ s ∈ S, idealDef_9 (Ideal.span {(p : R) ^ (j + 1)}) g s) (hg : g ∈ G H Λ ⊤) :
    ∃ s ∈ S, idealDef_9 (Ideal.span {(p : R) ^ (j + 1 + 1)}) g s := by
  obtain ⟨s, s1, s2⟩ := h g hg
  obtain ⟨s', aux_sym_7098, aux_sym_9858⟩ := aux_lem_3476 γ.toAuxStruct77 (h1 s1)
  haveI : Nontrivial (R ⧸ Ideal.span {(p : R) ^ (j + 1)}) := Ideal.Quotient.nontrivial_iff.2 fun z =>
    nu ((isUnit_pow_iff j.succ_ne_zero).1 (Ideal.span_singleton_eq_top.1 z))
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = Ideal.Quotient.mk (Ideal.span {(p : R) ^ (j + 1 + 1)}) := ⟨_, rfl⟩
  have z : (p : R ⧸ _) * ψ ((p : R) ^ (j + 1)) = 0 := by
    rw [← map_natCast ψ, ← map_mul, ← pow_succ', hψ, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _
  suffices key : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → Ideal.Quotient.mk (Ideal.span {(p : R) ^ (j + 1)}) a = 0 →
      x H i a ∈ (S.map ψ.mapMatrix).comap ψ.mapMatrix by
    obtain ⟨r, r1, r2⟩ := γ.aux_decl_255 _ aux_sym_7269 key (fun t a _ => ⟨t, h2 a, rfl⟩) (mul_mem aux_sym_7098 hg) (by
      rw [map_mul, aux_iff_lem_1830.1 s2, ← map_mul, mul_eq_one_comm.1 aux_sym_9858, map_one])
    exact ⟨_, mul_mem s1 r1, aux_iff_lem_1830.2 (by rw [← hψ, map_mul, r2, ← map_mul, ← mul_assoc, aux_sym_9858, one_mul])⟩
  intro i a p1 p2 aux_sym_838
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 aux_sym_838)
  obtain ⟨r, r1, r2⟩ := h _ (aux_mem_lem_2281 (a := p ^ j * b) p1 p2 trivial)
  refine ⟨r ^ p, pow_mem r1 p, (eq_of_ideal_ring_hom_lem_4 γ ψ hp aux_sym_10106 ?_ z p1 r2).trans (congrArg (fun a => ψ.mapMatrix (x H i a)) (by ring))⟩
  have : ψ ((p : R) ^ (j + 1)) = ψ ((p : R) ^ j) * p := by rw [← map_natCast ψ p, ← map_mul]; exact congrArg ψ (pow_succ _ _)
  exact (congrArg (· * _) this).trans ((mul_assoc _ _ _).trans (mul_eq_zero_of_right _ z))

theorem aux_lem_10934 (aux_sym_7269 : auxDef_10264) : auxDef_9268 := fun n l H σ => by
  obtain ⟨c, hc⟩ := aux_le_lem_10185 aux_sym_7269 σ
  refine ⟨c + 5, by omega, fun Λ p hp k S h1 h2 h g hg j => ?_⟩
  obtain ⟨γ, b⟩ := hc c le_rfl ℤ_[p] (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
    (hp.out.coprime_iff_not_dvd.2 fun z => by have := hp.out.dvd_factorial.1 z; omega)))
  have : ∀ j, ∀ g ∈ G H Λ ⊤, ∃ s ∈ S, idealDef_9 (Ideal.span {(p : ℤ_[p]) ^ (j + 1)}) g s := fun j => by
    induction j with
    | zero => simpa using h
    | succ j ih => exact fun g hg => γ.aux_sym_4794 (b Λ) hp.out (by omega) PadicInt.prime_p.not_unit h1 h2 j ih hg
  obtain ⟨s, a, e⟩ := this j g hg
  exact ⟨s, a, fun r t => Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ j.le_succ) (e r t)⟩

end aux_sym_6671.aux_sym_5566.aux_sym_10
