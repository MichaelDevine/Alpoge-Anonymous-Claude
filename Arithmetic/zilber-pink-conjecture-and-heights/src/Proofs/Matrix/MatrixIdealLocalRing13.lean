import Proofs.Matrix.MatrixIdealLocalRingMem3
import Proofs.Matrix.MatrixSubmoduleIdealEq4
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R]
open aux_sym_10 (aux_sym_87 auxDef_3015 AuxNs1249 aux_sym_7723)
open IsLocalRing
variable {Λ : AuxStruct24 l} {ν μ : Fin l → ℤ}

variable (H R) in
def aux_sym_4373 : Prop := ∀ (k : Type) [Field k] (_ : R →+* k) w (s s' : aux_sym_5046 n k), aux_sym_9970 H w s s' → ∃ a a' : aux_sym_5046 n R, aux_sym_9970 H w a a'
theorem Std.aux_sym_2030 (σ : Std H) : ∃ c, 0 < c ∧ ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → aux_sym_8465 H R ∧ AuxNs1249 H R ∧ aux_sym_1905 H R ∧ aux_sym_4373 H R := by
  obtain ⟨c1, c0, h1⟩ := σ.aux_sym_9587
  obtain ⟨c2, h2⟩ := aux_lem_14711 (H := H)
  have := (Set.Finite.of_injOn (s := {w : auxDef_3015 l | ∀ b, ∃ a, H.wt a = w (H.wt b)}) (f := fun w b => w (H.wt b)) (t := {f | ∀ b, f b ∈ Set.range H.wt})
    (fun _ h => h) (fun _ _ _ _ e => σ.aux_eq_lem_16246 (congrFun e)) (Set.Finite.pi' fun _ => Set.finite_range _)).to_subtype
  choose aux_sym_10146 h3 using fun w : {w : auxDef_3015 l | ∀ b, ∃ a, H.wt a = w (H.wt b)} => σ.aux_sym_6069 w.2
  obtain ⟨aux_sym_10046, h4⟩ := Finite.exists_le aux_sym_10146
  refine ⟨c1 + c2 + aux_sym_10046, by omega, fun R _ u => ⟨(h1 _ (by omega) R u).1, (h1 _ (by omega) R u).2, h2 _ (by omega) R u, fun k i φ w s s' h => ?_⟩⟩
  obtain ⟨d, d', e⟩ := h3 ⟨w, aux_eq_lem_7985 h.mon h.inv⟩ _ ((h4 _).trans (le_add_self : aux_sym_10046 ≤ c1 + c2 + aux_sym_10046))
  exact ⟨_, _, e ⟨k, i, map_natCast φ _ ▸ u.map φ, s, s', h⟩ R _ u.exists_right_inv.choose_spec⟩
theorem aux_sym_8465.aux_sym_5807 (γ : aux_sym_8465 H R) (δ : AuxNs1249 H R) (μ : aux_sym_1905 H R) {k : Type} [Field k] (φ : R →+* k)
    (aux_sym_2030 : ∀ w (s s' : aux_sym_5046 n k), aux_sym_9970 H w s s' → ∃ a a' : aux_sym_5046 n R, aux_sym_9970 H w a a') {g g' : aux_sym_5046 n k} (hm : aux_sym_10576 H.L g)
    (e : g * g' = 1) (p : g' ∈ aux_sym_7328 H k Λ) (p' : g' ∈ aux_sym_7328 H k (Λ : Set _)ᶜ) : ∃ w a a', aux_sym_9970 H w a a' ∧ φ.mapMatrix a' * g ∈ G H Λ ⊤ := by
  have γ' := γ.map φ
  obtain ⟨u, u1, v, v1, w, h1⟩ := γ'.aux_mem_lem_2332 (fun f a b k z => map_intCast φ _ ▸ (μ f a b k z).map φ) (aux_sym_10.aux_sym_6287 γ.aux_sym_8325) hm e p p'
  obtain ⟨u', aux_sym_8753, aux_sym_10939, -⟩ := γ'.aux_lem_3476 (aux_lem_27901 u1)
  obtain ⟨r, -, r2, -⟩ := γ'.aux_lem_3476 (aux_lem_27901 v1)
  choose b hb using γ.aux_sym_8325.base.1
  choose a ha using fun j => aux_sym_10.aux_ne_zero_lem_562 (aux_sym_10.aux_eq_lem_16063 (aux_sym_10.aux_eq_lem_16063 aux_sym_10939 e) r2) (b j)
  obtain ⟨z, hz⟩ : ∃ z : Fin l → kˣ, ∀ j, (u * g * v) (a j) (b j) * z j = 1 := ⟨fun j => (Units.mk0 _ (ha j))⁻¹, fun j => mul_inv_cancel₀ (ha j)⟩
  have t1 := mul_mem (aux_lem_27901 v1) (aux_lem_7219 (aux_sym_10.aux_sym_10577 z))
  obtain ⟨t, t2, aux_sym_9222, -⟩ := γ'.aux_lem_3476 t1
  have h2 : aux_sym_87 H w _ := h1.mul (aux_sym_10.aux_lem_4425 (aux_sym_10.aux_sym_10577 z))
  have e2 := aux_sym_10.aux_eq_lem_16063 (aux_sym_10.aux_eq_lem_16063 aux_sym_10939 e) aux_sym_9222
  have aux_sym_1112 := ((γ'.aux_le_lem_5300 (aux_lem_27901 u1)).1.mul hm).mul (γ'.aux_le_lem_5300 t1).1
  rw [← mul_assoc (u * g)] at e2 aux_sym_1112
  have aux_sym_7858 := mul_eq_one_comm.1 e2
  have s : aux_sym_9970 H w _ _ := ⟨e2, aux_sym_1112, h2, fun i j c p q => by
    have aux_sym_3336 : H.wt j ≠ 0 := by simp [p]
    obtain rfl := H.one j (b c) (p.trans (hb c).symm) aux_sym_3336
    obtain rfl : a c = i := by_contra fun f => ha c (h1.aux_sym_139 aux_sym_3336 q _ f)
    rw [aux_sym_10.aux_sym_2003, mul_diagonal, p, aux_sym_10.aux_eq_lem_6988, hz]⟩
  obtain ⟨d, d', s'⟩ := aux_sym_2030 w _ _ s
  refine ⟨w, d, d', s', (aux_sym_9970.aux_lem_361 (δ.map φ) (aux_eq_lem_7985 h2 e2) s (s'.map φ)).2 ▸ ?_⟩
  have aux_sym_4428 : ∀ {a}, a ∈ G H Λ ⊤ → a ∈ aux_sym_7328 H k Λ := fun a _ b => aux_sym_3569 (γ'.aux_le_lem_5300 a).2 b (aux_sym_10.aux_mem_lem_19 Λ)
  have := mul_mem (aux_mem_lem_2386 (δ.map φ) (aux_sym_1112.aux_decl_130 e2) aux_sym_7858 (h2.aux_decl_130 e2) (aux_eq_lem_7985 (h2.aux_decl_130 e2) aux_sym_7858) (fun b f => by
    obtain ⟨a, ha⟩ := aux_sym_10.aux_ne_zero_lem_562 aux_sym_7858 b
    exact not_not.1 (mt (h2.aux_decl_130 e2 a b) ha) ▸ by_contra fun z => ha (aux_iff_lem_2092.1 (mul_mem (aux_sym_4428 t2) (mul_mem p (aux_sym_4428 aux_sym_8753))) a b z f)) aux_sym_8753) t2
  rwa [mul_assoc (u * g), mul_assoc, mul_assoc (u * g), aux_sym_9222, mul_one, mul_assoc, ← mul_assoc u', mul_eq_one_comm.1 aux_sym_10939, one_mul] at this
theorem aux_lem_184 {X : Type} (r : Setoid X) {L F : Set X} (f : F.Finite) (h : ∀ x ∈ L, ∃ y ∈ F, r x y) :
    ∃ s : Finset X, ↑s ⊆ L ∧ ∀ x ∈ L, ∃! y, y ∈ s ∧ r x y := by
  obtain ⟨s, s1, s2⟩ := (Set.surjOn_image (Quotient.mk r) L).exists_bijOn_subset
  have := (s2.finite_iff_finite.2 ((f.image (Quotient.mk r)).subset (by
    rintro _ ⟨x, a, rfl⟩; exact (h x a).imp fun y b => ⟨b.1, (Quotient.sound b.2).symm⟩)))
  lift s to Finset X using this
  exact ⟨s, s1, fun x a => let ⟨y, b, c⟩ := s2.surjOn ⟨x, a, rfl⟩
    ⟨y, ⟨b, Quotient.exact c.symm⟩, fun z d => s2.injOn d.1 b ((Quotient.sound d.2).symm.trans c.symm)⟩⟩
section
variable {p : ℕ} [IsLocalRing R] {φ : R →+* R} (w : AuxNs5501 p φ)
include w
theorem AuxNs5501.aux_sym_303 {m : ℕ} (h : p.Coprime m) : IsUnit (m : R) := by
  obtain ⟨a, b, e⟩ := Nat.Coprime.cast (R := ResidueField R) h
  refine isUnit_of_map_unit (residue R) _ (IsUnit.of_mul_eq_one_right b ?_)
  rwa [← map_natCast (residue R) p, w.aux_sym_81.2 dvd_rfl, mul_zero, zero_add, ← map_natCast (residue R)] at e
theorem AuxNs5501.aux_sym_1611 (j : ℕ) (a : R) (h : (p : R) ^ j ∣ φ a - a) : ∃ z < p ^ j, (p : R) ^ j ∣ a - z := by
  have := Fact.mk w.hp
  have := (CharP.charP_iff_prime_eq_zero w.hp).2 ((map_natCast (residue R) p).symm.trans (w.aux_sym_81.2 dvd_rfl))
  induction j generalizing a with
  | zero => exact ⟨0, Nat.one_pos, by rw [pow_zero]; exact one_dvd _⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := (bot_le : ⊥ ≤ (ZMod.castHom (dvd_refl p) (ResidueField R)).fieldRange) ((Subfield.mem_bot_iff_pow_eq_self _ p (x := residue R a)).2 (by
      rw [← map_pow, ← sub_eq_zero, ← map_sub, ← sub_sub_sub_cancel_left _ _ (φ a)]
      exact w.aux_sym_81.2 (dvd_sub ((dvd_pow_self _ j.succ_ne_zero).trans h) (Ideal.mem_span_singleton.1 (w.fr a)))))
    obtain ⟨b, hb⟩ := w.aux_sym_81.1 (show residue R (a - t.val) = 0 by
      rw [map_sub, map_natCast, ← ht, ← map_natCast (ZMod.castHom (dvd_refl p) (ResidueField R)), ZMod.natCast_zmod_val]; exact sub_self _)
    obtain rfl := sub_eq_iff_eq_add.1 hb
    obtain ⟨d, hd⟩ := h
    obtain ⟨z, aux_sym_7014, y, aux_sym_619⟩ := ih b ⟨d, w.reg.left (by
      simp only [map_add, map_mul, map_natCast] at hd ⊢; linear_combination hd)⟩
    exact ⟨t.val + p * z, by have := t.val_lt; rw [pow_succ]; nlinarith, y, by push_cast; linear_combination p * aux_sym_619⟩
end
theorem aux_sym_3681 (aux_sym_7314 : aux_sym_4504.auxDef_6781) : aux_sym_6390.auxDef_11946 := fun s => by
  obtain ⟨c, c0, hc⟩ := s.hH.1.aux_sym_2030
  refine (AuxNs5168.aux_sym_4392 aux_sym_7314 s c).imp fun _ h => ⟨h.1, fun p e a b N => ?_⟩
  obtain ⟨hp, -, P, M, L, -, co, -⟩ := h.2 p e a b
  subst a
  have w := aux_lem_14893 aux_sym_7314 e
  have γ := (hc e.W (w.aux_sym_303 (w.hp.coprime_factorial_of_lt hp))).1
  have m1 : ∀ i, -1 ≤ e.H.wt i ⬝ᵥ e.μ ∧ e.H.wt i ⬝ᵥ e.μ ≤ 1 := fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; omega
  refine ⟨fun Γ u1 aux_sym_8753 => ?_, aux_lem_184 ⟨fun x x' => ∃ g : aux_sym_5046 e.s.N e.W, IsUnit g ∧ x = g * x', fun x => ⟨1, isUnit_one, (one_mul x).symm⟩,
    fun ⟨_, ⟨g, rfl⟩, b⟩ => ⟨_, g⁻¹.isUnit, by rw [b, Units.inv_mul_cancel_left]⟩, fun ⟨_, a, b⟩ ⟨_, d, f⟩ => ⟨_, a.mul d, by rw [b, f, mul_assoc]⟩⟩
    ((Set.finite_Icc (fun _ => -(N : ℤ)) fun _ => N).image2 (fun ν (A : _ → _ → Fin (p ^ (4 * N + 1))) =>
      aux_sym_6390.aux_sym_2809 p e.H e.μ N ν e.W * of fun a b => ((A a b : ℕ) : e.W)) Set.finite_univ) ?_⟩
  swap
  · rintro _ ⟨ν, g, ⟨g1, g2⟩, b, rfl⟩
    choose z aux_sym_7014 y aux_sym_619 using fun a b => w.aux_sym_1611 (4 * N + 1) (g a b) ((sub_eq_zero.2 (congrFun₂ g2 a b)).symm ▸ dvd_zero _ : _ ∣ g.map e.ringHomDef_149 a b - g a b)
    obtain ⟨g', -, -, aux_sym_8244⟩ := γ.aux_lem_3476 g1
    have aux_sym_2926 : ∀ k, |ν k| ≤ N := fun k => by obtain ⟨i, f⟩ := γ.aux_sym_8325.base.1 k; simpa [f] using b i
    obtain ⟨D, hD⟩ : ∃ D, D * aux_sym_6390.aux_sym_2809 p e.H e.μ N ν e.W = (p : e.W) ^ (4 * N) • 1 :=
      ⟨diagonal fun i => (p : e.W) ^ (4 * N - (2 * N - e.H.wt i ⬝ᵥ (ν + (N : ℤ) • e.μ)).toNat), by
        rw [aux_sym_6390.aux_sym_2809, diagonal_mul_diagonal, smul_one_eq_diagonal]
        refine congrArg _ (funext fun i => pow_sub_mul_pow _ (Int.toNat_le.2 ?_))
        have := abs_le.1 (b i); have := m1 i
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; push_cast; nlinarith⟩
    obtain ⟨v, aux_sym_6589⟩ := (isUnit_iff_isUnit_det (1 - (p : e.W) • (aux_sym_6390.aux_sym_2809 p e.H e.μ N ν e.W * of y * g' * D))).2 (isUnit_of_map_unit (residue _) _ (by
      rw [RingHom.map_det, map_sub, map_one, show (residue e.W).mapMatrix (_ • _) = 0 from Matrix.ext fun _ _ => w.aux_sym_81.2 (dvd_mul_right _ _),
        sub_zero, det_one]
      exact isUnit_one))
    refine ⟨_, ⟨ν, ⟨fun k => (abs_le.1 (aux_sym_2926 k)).1, fun k => (abs_le.1 (aux_sym_2926 k)).2⟩, fun a b => ⟨z a b, aux_sym_7014 a b⟩, trivial, rfl⟩, _, v⁻¹.isUnit,
      (Units.eq_inv_mul_iff_mul_eq v).2 ?_⟩
    rw [aux_sym_6589, sub_mul, one_mul, smul_mul_assoc, mul_assoc _ D, ← mul_assoc D, hD, smul_mul_assoc, one_mul, mul_smul_comm, mul_assoc _ g', aux_sym_8244, mul_one,
      smul_smul, ← pow_succ', ← mul_smul_comm, ← mul_sub]
    exact congrArg _ (Matrix.ext fun a b => sub_eq_iff_eq_add.2 (sub_eq_iff_eq_add'.1 (aux_sym_619 a b)))
  exact co e.W (.id _) e.ringHomDef_149 N Γ 1 P M L u1 fun a b => by
    have := Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (Nat.le_succ _)) (aux_sym_8753 a b)
    first | rwa [one_mul] | (rw [one_mul, ← neg_sub]; exact neg_mem this)

end aux_sym_6671.aux_sym_5566
