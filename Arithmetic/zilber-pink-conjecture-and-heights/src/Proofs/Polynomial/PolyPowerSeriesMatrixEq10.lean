import Proofs.Polynomial.PolyPowerSeriesMatrixEq8
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R]
open aux_sym_10 (aux_sym_87 auxDef_3015 AuxNs1249 aux_sym_7723)
open IsLocalRing PowerSeries
variable {Λ : AuxStruct24 l}

theorem AuxStruct77.aux_eq_lem_8140 (γ : AuxStruct77 H R) {t u : aux_sym_5046 n R} (ht : t ∈ T H ⊤) (hu : u ∈ aux_sym_10408 H Λ ⊤ 1) :
    t * u ∈ aux_sym_7103 H R (aux_sym_10149 (l := l) 1) ∧ ∃ b ∈ aux_sym_7103 H R (aux_sym_10149 (l := l) 1), t * u * b = 1 :=
  let ⟨_, a, b, _⟩ := aux_lem_10361 ht; let ⟨_, c, d, _⟩ := γ.aux_lem_11867 hu
  ⟨mul_mem (aux_sym_5015 _ ht) (γ.aux_le_lem_4187 (fun _ _ e => e.2.le) hu), _, mul_mem (γ.aux_le_lem_4187 (fun _ _ e => e.2.le) c) (aux_sym_5015 _ a), aux_sym_10.aux_eq_lem_16063 b d⟩
theorem aux_decl_370 {A B : Type} [CommRing A] [CommRing B] (φ : R →+* A) (ψ : A →+* B) (g : aux_sym_5046 n R) :
    ψ.mapMatrix (φ.mapMatrix g) = (ψ.comp φ).mapMatrix g := rfl
variable (H Λ R) in
def powerSeriesIdealSubringDef : Prop := (∀ t₀ ∈ T H (⊤ : Subring R⟦X⟧), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1)) →
    ∀ g ∈ G H Λ (⊤ : Subring R⟦X⟧), idealDef_9 (.span {X}) g t₀ → ∃ k ∈ G H Λ (⊤ : Subring R⟦X⟧), ∃ t ∈ T H (⊤ : Subring R⟦X⟧),
      idealDef_9 (.span {X}) k 1 ∧ k * g = t * k) ∧
  ∀ y₀ y : aux_sym_3583 _ R⟦X⟧, AuxStruct67 H y₀ → (∀ i, H.wt i ≠ 0 → IsUnit (ad H.L R⟦X⟧ y₀ i i)) → (∀ i, (y - y₀) i ∈ Ideal.span {(X : R⟦X⟧)}) →
    ∃ k ∈ H.K (⊤ : Subring R⟦X⟧), idealDef_9 (.span {X}) k 1 ∧ AuxStruct67 H (k *ᵥ y)
theorem aux_le_lem_7946 (reg : auxDef_9754) (σ : Std H) : ∃ c, 0 < c ∧ ∀ c', c ≤ c' → ∀ (k : Type) [Field k], IsUnit (c'.factorial : k) →
    aux_sym_8465 H k ∧ AuxNs1249 H k ∧ ∀ Λ, powerSeriesIdealSubringDef H k Λ :=
  let ⟨c, a, b⟩ := σ.aux_sym_9587; let ⟨d, _, e⟩ := reg n l H σ
  ⟨c + d, by omega, fun c' f k _ u => ⟨(b c' (by omega) k u).1, (b c' (by omega) k u).2, fun Λ =>
    e Λ k⟦X⟧ _ (aux_sym_10.subring_lem (aux_sym_10.aux_lem_14268 (by omega) (map_natCast (C : k →+* k⟦X⟧) c'.factorial ▸ u.map (C : k →+* k⟦X⟧))))⟩⟩
variable {k : Type} [Field k] (γ : aux_sym_8465 H k) (δ : AuxNs1249 H k)
include γ δ
theorem aux_sym_8465.aux_eq_lem_2974 {t t' h : aux_sym_5046 n k} (ht : t ∈ T H ⊤) (ht' : t' ∈ T H ⊤) (hh : h ∈ G H Λ ⊤) (e : h * t = t' * h) :
    ∃ s ∈ aux_sym_2739 H k Λ, s * t = t' * s := by
  obtain ⟨u, u1, s, s1, v, v1, rfl⟩ := γ.aux_eq_lem_9023 (aux_sym_10.aux_sym_6287 γ.aux_sym_8325) (aux_sym_10.aux_sym_6287 γ.aux_sym_8325) hh
  obtain ⟨y, aux_sym_2778, y2⟩ := aux_sym_10.aux_eq_lem_13333 ht' u1
  obtain ⟨u', aux_sym_8753, -, aux_sym_10939⟩ := γ.aux_lem_11867 u1
  obtain ⟨v', v2, v3, -⟩ := γ.aux_lem_11867 v1
  obtain ⟨r, r1, r2, aux_sym_1252⟩ := aux_lem_10361 ht
  obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := aux_sym_10.aux_eq_lem_13333 r1 v1
  obtain ⟨a, w, b, -⟩ := mul_mem (aux_sym_10568 ht') s1
  obtain ⟨a', w', b', -⟩ := mul_mem s1 (aux_sym_10568 ht)
  refine ⟨s, s1, (δ.aux_sym_1626 (γ.aux_le_lem_5300 a).1 (by simpa only [map_zero] using b.aux_sym_1814 0) a' b' (mul_mem aux_sym_8753 aux_sym_2778) (mul_mem aux_sym_7014 v2) ?_).symm⟩
  rw [mul_assoc u', ← mul_assoc y, ← y2, ← mul_one (t' * u * s), ← v3, ← mul_assoc _ v, mul_assoc t', mul_assoc t', ← e, ← mul_one z, ← aux_sym_1252,
    ← mul_assoc z, ← aux_sym_619]
  simp only [mul_assoc, ← mul_assoc u', ← mul_assoc t r, aux_sym_10939, r2, one_mul]
variable [IsAlgClosed k] (aux_sym_5923 : powerSeriesIdealSubringDef H k Λ)
include aux_sym_5923
theorem aux_sym_8465.subring_mem_lem_3 (y : aux_sym_3583 n k) : ∃ g ∈ G H ⊤ (⊤ : Subring k), g *ᵥ y ∈ submoduleDef_96 H k (aux_sym_10149 (l := l) 1) := by
  obtain ⟨h, d, hd, h0, d1, -⟩ := γ.aux_decl_305
  obtain ⟨F, _, ι, O, B, j, c, s, p1, p2, aux_sym_838, aux_sym_2364, -⟩ := aux_lem_553 k
  have aux_sym_7726 : ∀ a, (c a).1 = C a := RingHom.congr_fun p2
  obtain ⟨a, a1, -, a2⟩ := aux_sym_5923.2 (C ∘ h) (B.subtype ∘ fun i => c (h i) + s * c (y i - h i)) (aux_mem_lem_16 (C : k →+* k⟦X⟧) h0)
    (fun i f => by simpa [← aux_eq_lem_10227, hd] using (d1 i f).map (C : k →+* k⟦X⟧)) fun i => Ideal.mem_span_singleton.2 ⟨C (y i - h i), by simp [aux_sym_838, aux_sym_7726]⟩
  have t2 := (γ.map (C : k →+* k⟦X⟧)).two
  obtain ⟨u, u1, t, t1, b, aux_sym_8407, aux_sym_6691⟩ := subring_eq_lem_11 (δ.map (j.comp c)) (aux_sym_6413 ι t2 ((aux_sym_8422 t2).le a1))
  have q := aux_mem_lem_16 (residue O) (aux_mem_lem_2034 O.subtype O.subtype_injective (y := b *ᵥ (j ∘ fun i => c (h i) + s * c (y i - h i))) (S := aux_sym_10149 (l := l) 1) (by
    rw [← aux_eq_lem_724, aux_sym_6691, ← mulVec_mulVec, ← Function.comp_assoc, ← RingHom.coe_comp, p1, RingHom.coe_comp, Function.comp_assoc, aux_eq_lem_724]
    exact aux_sym_3569 (((δ.map (j.comp c)).map O.subtype).aux_eq_lem_8140 t1 u1).1.2 (aux_mem_lem_16 (S := {0}) _ a2) (by rintro v a _ rfl; rwa [add_zero])))
  rw [← aux_eq_lem_724, show residue O ∘ j ∘ _ = (residue O).comp (j.comp c) ∘ y from funext fun i => by simp [aux_sym_2364]] at q
  obtain ⟨A, c', χ, e1, e2, -, g, g1, g2⟩ := spec ((residue O).comp (j.comp c)) γ.two (aux_sym_6413 (residue O) (δ.map (j.comp c)).two aux_sym_8407) 0
  rw [g2, ← e1, RingHom.coe_comp, Function.comp_assoc, aux_eq_lem_724] at q
  have := aux_mem_lem_16 χ (aux_mem_lem_2034 _ A.subtype_injective q)
  rw [← aux_eq_lem_724, ← Function.comp_assoc, ← RingHom.coe_comp, e2] at this
  exact ⟨_, aux_sym_6413 χ (γ.map c').two g1, this⟩
theorem aux_sym_8465.subring_mem_lem_10 {g : aux_sym_5046 n k} (hg : g ∈ G H Λ ⊤) : ∃ h ∈ G H Λ (⊤ : Subring k), aux_sym_10252 H h g := by
  classical
  obtain ⟨M, hM⟩ := Finite.exists_le fun a => (H.wt a ⬝ᵥ 1).natAbs
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (insert 0 (Polynomial.nthRootsFinset M.factorial (1 : k)))
  rw [Finset.mem_insert, not_or, Polynomial.mem_nthRootsFinset M.factorial_pos] at hz
  obtain ⟨t₀, aux_sym_7014, aux_sym_619⟩ : ∃ t₀ ∈ T H (⊤ : Subring k), ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1) :=
    ⟨_, aux_sym_10.subring_mem_lem_12 1 (Units.mk0 z hz.1), fun i a b => (sub_ne_zero.2 fun e => hz.2 (by
      obtain ⟨f, hf⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 (aux_sym_10.aux_sym_6287 γ.aux_sym_8325 i a b)) (hM i)))
      rw [← _root_.zpow_natCast, hf, _root_.zpow_mul, show z ^ (H.wt i ⬝ᵥ 1) = 1 by simpa [AuxNs4060.aux_sym_9569] using e, _root_.one_zpow])).isUnit⟩
  obtain ⟨t', aux_sym_2634, -, aux_sym_6603⟩ := aux_lem_10361 aux_sym_7014
  obtain ⟨F, _, ι, O, B, j, c, s, p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ := aux_lem_553 k
  have δ' := δ.map (j.comp c)
  obtain ⟨p, a1, a2, a3⟩ := subring_eq_of_ring_hom_lem c (constantCoeff.comp B.subtype) ((residue O).comp j) (s := s) (by simp [aux_sym_838]) aux_sym_2364 aux_sym_7726 γ.two (mul_mem hg (aux_lem_7219 aux_sym_2634))
  obtain ⟨a, aux_sym_6438, t, aux_sym_6135, -, aux_sym_1912⟩ := aux_sym_5923.1 _ (aux_mem_lem_1440 (C : k →+* k⟦X⟧) aux_sym_7014) (fun i a b => by simpa using (aux_sym_619 i a b).map (C : k →+* k⟦X⟧)) _
    (aux_sym_6413 B.subtype (γ.map c).two (mul_mem a1 (aux_lem_7219 (aux_mem_lem_1440 c aux_sym_7014)))) fun a b => Ideal.mem_span_singleton.2 (X_dvd_iff.2
      (congrFun₂ (show (constantCoeff : k⟦X⟧ →+* k).mapMatrix (B.subtype.mapMatrix (p * c.mapMatrix t₀) - (C : k →+* k⟦X⟧).mapMatrix t₀) = 0 by
        rw [map_sub, map_mul, map_mul, aux_decl_370 _ _ p, a2, one_mul, aux_decl_370 c, p2, sub_self]) a b))
  obtain ⟨a', -, a7, -⟩ := (γ.map (C : k →+* k⟦X⟧)).aux_lem_3476 aux_sym_6438
  obtain ⟨u, u1, r, r1, b, aux_sym_8407, aux_sym_6691⟩ := subring_eq_lem_11 δ' (aux_sym_6413 ι (γ.map (C : k →+* k⟦X⟧)).two aux_sym_6438)
  obtain ⟨f1, f, f2, aux_sym_2616⟩ := (δ'.map O.subtype).aux_eq_lem_8140 r1 u1
  have q := (aux_sym_10252.aux_sym_254 O.subtype (g := j.mapMatrix (p * c.mapMatrix t₀)) O.subtype_injective (δ'.aux_lem_3476 aux_sym_8407).choose_spec.2.1
    ⟨_, aux_sym_6691 ▸ aux_sym_10.aux_eq_lem_16063 aux_sym_2616 (by rw [← map_mul, a7, map_one]), by
      rw [aux_sym_6691, aux_decl_370 j, p1, ← aux_decl_370 _ ι, mul_assoc (r * u), mul_assoc (r * u), ← mul_assoc _ _ f, ← map_mul, ← map_mul, aux_sym_1912, mul_assoc t, a7, mul_one]
      exact (mul_mem f1 (mul_mem (aux_sym_5015 _ (aux_mem_lem_1440 _ aux_sym_6135)) f2)).2⟩).map (residue O)
  rw [aux_decl_370 j, map_mul, a3, aux_decl_370 c, ← map_mul, mul_assoc, aux_sym_6603, mul_one] at q
  obtain ⟨A, c', χ, e1, e2, -, h, h1, h2⟩ := spec (((residue O).comp j).comp c) γ.two (aux_sym_6413 (residue O) δ'.two aux_sym_8407) 0
  rw [h2, ← e1, ← aux_decl_370 c'] at q
  have := (q.aux_sym_254 _ A.subtype_injective ((γ.map c').aux_lem_3476 h1).choose_spec.2.1).map χ
  rw [aux_decl_370 c', e2] at this
  exact ⟨_, aux_sym_6413 χ (γ.map c').two h1, this⟩
theorem aux_sym_8465.aux_sym_1344 {g : aux_sym_5046 n k} (hg : g ∈ G H Λ ⊤) :
    ∃ h ∈ G H Λ (⊤ : Subring k), ∃ t ∈ T H ⊤, ∃ u ∈ aux_sym_10408 H Λ ⊤ 1, h * g = t * u * h ∧ t * u = u * t := by
  obtain ⟨h, h1, _, h2, h3⟩ := γ.subring_mem_lem_10 δ aux_sym_5923 hg
  obtain ⟨h', h4, h5, aux_sym_10106⟩ := γ.aux_lem_3476 h1
  obtain rfl := right_inv_eq_right_inv h5 h2
  obtain ⟨t, t1, u, u1, e⟩ := γ.aux_sym_4618 δ (mul_mem (mul_mem h1 hg) h4) h3
  obtain ⟨v, v1, u', aux_sym_8753, f, c⟩ := γ.aux_eq_lem_16288 t1 u1
  exact ⟨_, mul_mem (aux_lem_27901 v1) h1, t, t1, u', aux_sym_8753, by rw [← mul_assoc _ v h, ← f, ← e]; simp only [mul_assoc, aux_sym_10106, mul_one], c⟩
theorem aux_sym_8465.aux_sym_756 {y : aux_sym_3583 n k} (hy : Module.End.IsSemisimple (toLin' (ad H.L k y))) : ∃ g ∈ G H ⊤ (⊤ : Subring k), g *ᵥ y ∈ submoduleDef_96 H k {0} := by
  obtain ⟨g, g1, g2⟩ := γ.subring_mem_lem_3 δ aux_sym_5923 y
  obtain ⟨p, p1, p2⟩ := aux_mem_lem_2461 (aux_sym_10.aux_sym_6287 γ.aux_sym_8325) g2
  obtain ⟨d, hd, d0⟩ : ∃ d, ad H.L k p = diagonal d ∧ ∀ a, H.wt a = 0 → d a = 0 :=
    let ⟨t, ht⟩ := γ.aux_sym_8325.aux_eq_lem_10311 p1; ⟨_, ht, fun a e => by simp [e, dotProduct]⟩
  obtain ⟨u, u1, z, aux_sym_7014, aux_sym_619, e⟩ := γ.aux_eq_zero_lem_538 (Λ := ⊤) (ρ := 1) hd p1 fun a f => p2 a fun b => f ⟨trivial, b⟩
  have s1 := mul_mem (aux_lem_27901 u1) g1
  rw [mulVec_mulVec] at e
  generalize u * g = s at s1 e
  obtain ⟨s', -, s2, aux_sym_7098⟩ := γ.aux_lem_3476 s1
  have m := (γ.aux_le_lem_5300 s1).1
  obtain ⟨h, d', hd', h0, d1, -⟩ := γ.aux_decl_305
  have aux_sym_5270 : ∀ {v}, (∀ a, d a ≠ 0 → v a = 0) → ad H.L k p *ᵥ v = 0 := fun a => funext fun b => by
    rw [hd, mulVec_diagonal]; exact mul_eq_zero.2 ((em _).imp_right (a b))
  have cm := aux_eq_lem_5927 (L := H.L) p z
  rw [aux_sym_5270 fun a b => aux_sym_619 a b.isUnit, aux_eq_zero_lem_1359, eq_comm, sub_eq_zero] at cm
  have : ∀ i : ℕ, ad H.L k p *ᵥ ad H.L k z ^ i *ᵥ h = 0 ∧ s *ᵥ ad H.L k y ^ i *ᵥ s' *ᵥ h = ad H.L k z ^ i *ᵥ h := fun i => by
    induction i with
    | zero => exact ⟨by rw [pow_zero, one_mulVec]; exact aux_sym_5270 fun a b => h0 a (mt (d0 a) b), by simp [s2]⟩
    | succ i ih =>
      simp only [pow_succ', ← mulVec_mulVec]
      exact ⟨by rw [mulVec_mulVec, cm, ← mulVec_mulVec, ih.1, mulVec_zero], by rw [m.aux_sym_1028, e, ih.2, aux_sym_5935, add_mulVec, ih.1, zero_add]⟩
  obtain ⟨i, hi⟩ := aux_sym_5936 (ρ := 1) (aux_sym_3170 fun a b => aux_sym_7014 a fun c => b c.2)
  have q := Module.End.mem_eigenspace_iff.1 ((hy.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace 0).le
    ((Module.End.mem_maxGenEigenspace _ 0 (s' *ᵥ h)).2 ⟨i, by
      rw [zero_smul, sub_zero, ← toLin'_pow, toLin'_apply, ← one_mulVec (_ *ᵥ _), ← aux_sym_7098, ← mulVec_mulVec, (this i).2, hi, zero_mulVec, mulVec_zero]⟩))
  have q' := (this 1).2
  rw [pow_one, pow_one, ← toLin'_apply (ad H.L k y), q, zero_smul, mulVec_zero, aux_eq_lem_10312, hd', zero_eq_neg] at q'
  exact ⟨s, s1, e ▸ add_mem p1 fun a b => (d1 a b).mul_right_eq_zero.1 ((mulVec_diagonal _ _ a).symm.trans (congrFun q' a))⟩
omit γ δ aux_sym_5923
theorem aux_lem_3347 (reg : auxDef_9754) : aux_sym_8373 := fun n l H σ => by
  obtain ⟨c, c0, hc⟩ := aux_le_lem_7946 reg σ
  refine ⟨c, c0, fun Λ k _ _ ok => ?_⟩
  obtain ⟨γ, δ, aux_sym_5923⟩ := hc c le_rfl k ok.unit'
  exact ⟨fun g => γ.aux_sym_1344 δ (aux_sym_5923 Λ), fun y h => aux_sym_8422 γ.two ▸ γ.aux_sym_756 δ (aux_sym_5923 Λ) h,
    fun t a t' b h c e => (γ.aux_eq_lem_2974 δ a b c e).imp fun s f => ⟨γ.aux_mem_lem_1633 f.1, f.2⟩⟩

end aux_sym_6671.aux_sym_5566
