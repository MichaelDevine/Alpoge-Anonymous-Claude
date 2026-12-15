import Mathlib
import Proofs.SchemesCurves.CoreArithmeticNs1734CoprimeEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734

section
variable {R C C' : Type} [CommRing R] [CommRing C] [CommRing C']

def schemesCurvesDef_856 (g : R →+* C') (π : C →+* C') : Subring (R × C) where
  carrier := {z | g z.1 = π z.2}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Prod.fst_mul, Prod.snd_mul, map_mul] at *
    rw [ha, hb]
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, map_add] at *
    rw [ha, hb]
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq, Prod.fst_neg, Prod.snd_neg, map_neg] at *
    rw [ha]

theorem schemes_curves_eq_of_mvpoly_poly_lem_98 (p m : ℕ) (t : Fin m → R) (hp : IsRegular (p : R))
    (f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}) (hf : f.Etale)
    (hft : ∀ i, f (MvPolynomial.X i) = Ideal.Quotient.mk _ (t i))
    (π : C →+* C') (hπ : Function.Surjective π) (hsq : ∀ a b, π a = 0 → π b = 0 → a * b = 0)
    (hpk : ∀ a, π a = 0 → (p : C) * a = 0) (g : R →+* C') (τ : Fin m → C)
    (hτ : ∀ i, π (τ i) = g (t i)) :
    ∃! g' : R →+* C, π.comp g' = g ∧ ∀ i, g' (t i) = τ i := by
  classical
  let A := MvPolynomial (Fin m) (ZMod p)
  let h_step_hyp_31594 := R ⧸ Ideal.span {(p : R)}
  let D := schemesCurvesDef_856 g π
  let h_step_hyp_17184 : D →+* R := (RingHom.fst R C).comp D.subtype
  have h_step_hyp_56580 : ∀ z : D, g z.1.1 = π z.1.2 := fun z => z.2
  have h_surj_hyp_84 : Function.Surjective h_step_hyp_17184 := by
    intro r
    obtain ⟨c, hc⟩ := hπ (g r)
    exact ⟨⟨(r, c), hc.symm⟩, rfl⟩
  let Q := D ⧸ Ideal.span {(p : D)}
  let mkQ : D →+* Q := Ideal.Quotient.mk _
  let h_step_hyp_8250 : R →+* h_step_hyp_31594 := Ideal.Quotient.mk _
  have hle : Ideal.span {(p : D)} ≤ (Ideal.span {(p : R)}).comap h_step_hyp_17184 := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    simp [Ideal.mem_span_singleton_self]
  let q : Q →+* h_step_hyp_31594 := Ideal.quotientMap _ h_step_hyp_17184 hle
  have hq : ∀ d, q (mkQ d) = h_step_hyp_8250 (h_step_hyp_17184 d) := fun d => rfl
  have hpQ : ((p : ℤ) : Q) = 0 := by
    rw [Int.cast_natCast, ← map_natCast mkQ p]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  let ψ : ZMod p →+* Q := (Ideal.Quotient.lift (Ideal.span {((p : ℕ) : ℤ)}) (Int.castRingHom Q) (by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      simp only [map_mul, eq_intCast, hpQ, mul_zero])).comp (Int.quotientSpanNatEquivZMod p).symm.toRingHom
  let d0 : Fin m → D := fun i => ⟨(t i, τ i), (hτ i).symm⟩
  let φ : A →+* Q := MvPolynomial.eval₂Hom ψ (fun i => mkQ (d0 i))
  have h_step_hyp_15812 : ∀ i, φ (MvPolynomial.X i) = mkQ (d0 i) := fun i => MvPolynomial.eval₂Hom_X' _ _ _
  letI : Algebra A h_step_hyp_31594 := f.toAlgebra
  letI : Algebra A Q := φ.toAlgebra
  haveI : Algebra.Etale A h_step_hyp_31594 := hf
  have h_step_hyp_38284 : q.comp φ = f := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun
        (Subsingleton.elim ((q.comp φ).comp MvPolynomial.C) (f.comp MvPolynomial.C)) r
    · intro i
      rw [RingHom.comp_apply, h_step_hyp_15812, hq, hft]
      rfl
  let sumDef_204 : Q →ₐ[A] h_step_hyp_31594 := { q with commutes' := fun a => RingHom.congr_fun h_step_hyp_38284 a }
  have hqs : Function.Surjective sumDef_204 := by
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨d, rfl⟩ := h_surj_hyp_84 r
    exact ⟨mkQ d, rfl⟩
  have det_exists_lem_30 : ∀ z : Q, q z = 0 → ∃ e : D, h_step_hyp_17184 e = 0 ∧ z = mkQ e := by
    intro z hz
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective z
    have h0 : h_step_hyp_8250 (h_step_hyp_17184 d) = 0 := hz
    obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
    obtain ⟨d', rfl⟩ := h_surj_hyp_84 r'
    have h_step_hyp_21172 : mkQ (d' * p) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    refine ⟨d - d' * p, ?_, ?_⟩
    · rw [map_sub, map_mul, map_natCast, hr', sub_self]
    · show mkQ d = mkQ (d - d' * p)
      rw [map_sub, h_step_hyp_21172, sub_zero]
  have hI2 : (RingHom.ker (sumDef_204 : Q →+* h_step_hyp_31594)) ^ 2 = ⊥ := by
    rw [sq, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    obtain ⟨e, he, rfl⟩ := det_exists_lem_30 a (RingHom.mem_ker.1 ha)
    obtain ⟨e', matrix_linear_eq_zero_lem_1192, rfl⟩ := det_exists_lem_30 b (RingHom.mem_ker.1 hb)
    have h1 : e.1.1 = 0 := he
    have h2 : e'.1.1 = 0 := matrix_linear_eq_zero_lem_1192
    have hee : e * e' = 0 := by
      apply Subtype.ext
      apply Prod.ext
      · show e.1.1 * e'.1.1 = 0
        rw [h1, zero_mul]
      · show e.1.2 * e'.1.2 = 0
        apply hsq
        · rw [← h_step_hyp_56580 e, h1, map_zero]
        · rw [← h_step_hyp_56580 e', h2, map_zero]
    rw [Ideal.mem_bot, ← map_mul, hee, map_zero]
  have hnil : IsNilpotent (RingHom.ker (sumDef_204 : Q →+* h_step_hyp_31594)) := ⟨2, by rw [hI2, Ideal.zero_eq_bot]⟩

  let h_step_hyp_58624 : h_step_hyp_31594 →ₐ[A] Q := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A h_step_hyp_31594) sumDef_204 hqs hnil
  have h_step_hyp_21338 : ∀ y, q (h_step_hyp_58624 y) = y := fun y =>
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A h_step_hyp_31594) sumDef_204 hqs hnil y
  have uD : ∀ d : D, h_step_hyp_17184 d = 0 → mkQ d = 0 → d = 0 := by
    intro d h0 h1
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h1)
    have core_arithmetic_eq_lem_3242 : d.1.1 = 0 := h0
    have linear_recurrence_eq_lem_486 : (e * (p : D)).1.1 = e.1.1 * p := by simp
    have linear_recurrence_eq_lem_500 : (e * (p : D)).1.2 = e.1.2 * p := by simp
    have he1 : e.1.1 = 0 := by
      apply hp.1
      show (p : R) * e.1.1 = (p : R) * 0
      rw [mul_zero, mul_comm, ← linear_recurrence_eq_lem_486, he, core_arithmetic_eq_lem_3242]
    have matrix_linear_eq_lem_6442 : (p : C) * e.1.2 = 0 := hpk _ (by rw [← h_step_hyp_56580 e, he1, map_zero])
    apply Subtype.ext
    apply Prod.ext
    · exact core_arithmetic_eq_lem_3242
    · show d.1.2 = 0
      rw [← he, linear_recurrence_eq_lem_500, mul_comm, matrix_linear_eq_lem_6442]
  have hex : ∀ r : R, ∃ d : D, h_step_hyp_17184 d = r ∧ mkQ d = h_step_hyp_58624 (h_step_hyp_8250 r) := by
    intro r
    obtain ⟨e, he⟩ := Ideal.Quotient.mk_surjective (h_step_hyp_58624 (h_step_hyp_8250 r))
    have h1 : h_step_hyp_8250 (r - h_step_hyp_17184 e) = 0 := by
      rw [map_sub, ← hq e]
      show h_step_hyp_8250 r - q (mkQ e) = 0
      rw [show mkQ e = h_step_hyp_58624 (h_step_hyp_8250 r) from he, h_step_hyp_21338, sub_self]
    obtain ⟨r1, hr1⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h1)
    obtain ⟨d1, rfl⟩ := h_surj_hyp_84 r1
    have h_step_hyp_21172 : mkQ (d1 * p) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    refine ⟨e + d1 * p, ?_, ?_⟩
    · rw [map_add, map_mul, map_natCast, hr1]
      ring
    · rw [map_add, h_step_hyp_21172, add_zero]
      exact he
  let s : R → D := fun r => Classical.choose (hex r)
  have hs1 : ∀ r, h_step_hyp_17184 (s r) = r := fun r => (Classical.choose_spec (hex r)).1
  have det_eq_lem_132 : ∀ r, mkQ (s r) = h_step_hyp_58624 (h_step_hyp_8250 r) := fun r => (Classical.choose_spec (hex r)).2
  have det_eq_lem_56 : ∀ r (d : D), h_step_hyp_17184 d = r → mkQ d = h_step_hyp_58624 (h_step_hyp_8250 r) → s r = d := by
    intro r d h1 h2
    exact sub_eq_zero.1 (uD _ (by rw [map_sub, hs1, h1, sub_self]) (by rw [map_sub, det_eq_lem_132, h2, sub_self]))
  let zmodDef_400 : R →+* D :=
    { toFun := s
      map_one' := det_eq_lem_56 1 1 (map_one _) (by rw [map_one, map_one, map_one])
      map_mul' := fun a b => det_eq_lem_56 (a * b) (s a * s b) (by rw [map_mul, hs1, hs1])
        (by rw [map_mul, map_mul, map_mul, det_eq_lem_132, det_eq_lem_132])
      map_zero' := det_eq_lem_56 0 0 (map_zero _) (by rw [map_zero, map_zero, map_zero])
      map_add' := fun a b => det_eq_lem_56 (a + b) (s a + s b) (by rw [map_add, hs1, hs1])
        (by rw [map_add, map_add, map_add, det_eq_lem_132, det_eq_lem_132]) }
  let g' : R →+* C := (RingHom.snd R C).comp (D.subtype.comp zmodDef_400)
  have h_eq_hyp_3412 : π.comp g' = g := by
    ext r
    show π (s r).1.2 = g r
    rw [← h_step_hyp_56580 (s r)]
    exact congrArg g (hs1 r)
  have h_step_hyp_29814 : ∀ i, s (t i) = d0 i := by
    intro i
    apply det_eq_lem_56 (t i) (d0 i) rfl
    rw [← hft i, ← h_step_hyp_15812 i]
    exact (h_step_hyp_58624.commutes (MvPolynomial.X i)).symm
  refine ⟨g', ⟨h_eq_hyp_3412, fun i => ?_⟩, ?_⟩
  · show (s (t i)).1.2 = τ i
    rw [h_step_hyp_29814 i]
  rintro g1 ⟨hg1, core_arithmetic_eq_lem_1284⟩
  let s1 : R →+* D := ((RingHom.id R).prod g1).codRestrict D (fun r => (RingHom.congr_fun hg1 r).symm)
  have h_ideal_hyp_136 : Ideal.span {(p : R)} ≤ RingHom.ker (mkQ.comp s1) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show mkQ (s1 p) = 0
    rw [map_natCast, map_natCast]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  let norm_le_lem_826 : h_step_hyp_31594 →+* Q := Ideal.Quotient.lift _ (mkQ.comp s1) (fun a ha => h_ideal_hyp_136 ha)
  have h_val_hyp_312 : ∀ r, norm_le_lem_826 (h_step_hyp_8250 r) = mkQ (s1 r) := fun r => rfl
  have h_step_hyp_3330 : norm_le_lem_826.comp f = φ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun
        (Subsingleton.elim ((norm_le_lem_826.comp f).comp MvPolynomial.C) (φ.comp MvPolynomial.C)) r
    · intro i
      rw [RingHom.comp_apply, hft, h_val_hyp_312, h_step_hyp_15812]
      congr 1
      exact Subtype.ext (Prod.ext rfl (core_arithmetic_eq_lem_1284 i))
  let h_step_hyp_13792 : h_step_hyp_31594 →ₐ[A] Q := { norm_le_lem_826 with commutes' := fun a => RingHom.congr_fun h_step_hyp_3330 a }
  have hA : h_step_hyp_13792 = h_step_hyp_58624 := by
    apply Algebra.FormallyUnramified.ext (RingHom.ker (sumDef_204 : Q →+* h_step_hyp_31594)) hnil
    intro y
    rw [Ideal.Quotient.eq, RingHom.mem_ker, map_sub, sub_eq_zero]
    show q (norm_le_lem_826 y) = q (h_step_hyp_58624 y)
    rw [h_step_hyp_21338]
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    rfl
  ext r
  have h1 : s1 r = s r := by
    symm
    apply det_eq_lem_56 r (s1 r) rfl
    rw [← h_val_hyp_312]
    exact congrArg (fun u : h_step_hyp_31594 →ₐ[A] Q => u (h_step_hyp_8250 r)) hA
  show (s1 r).1.2 = (s r).1.2
  rw [h1]

theorem ideal_prop_of_mvpoly_poly_lem_2 (p m : ℕ) (t : Fin m → R) (hp : IsRegular (p : R))
    (f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}) (hf : f.Etale)
    (hft : ∀ i, f (MvPolynomial.X i) = Ideal.Quotient.mk _ (t i))
    {B : Type} [CommRing B] (J₁ J₂ : Ideal B) (h21 : J₂ ≤ J₁) (hsq : J₁ * J₁ ≤ J₂)
    (h_le_hyp_14680 : ∀ a ∈ J₁, (p : B) * a ∈ J₂) (τ : Fin m → B) (g : R →+* B ⧸ J₁)
    (hg : ∀ i, g (t i) = Ideal.Quotient.mk J₁ (τ i)) :
    ∃! h : R →+* B ⧸ J₂, (Ideal.Quotient.factor h21).comp h = g ∧
      ∀ i, h (t i) = Ideal.Quotient.mk J₂ (τ i) := by
  have det_exists_lem_30 : ∀ a : B ⧸ J₂, Ideal.Quotient.factor h21 a = 0 → ∃ a₀ ∈ J₁, a = Ideal.Quotient.mk J₂ a₀ := by
    intro a ha
    obtain ⟨a₀, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨a₀, ?_, rfl⟩
    rw [Ideal.Quotient.factor_mk] at ha
    exact Ideal.Quotient.eq_zero_iff_mem.1 ha
  refine schemes_curves_eq_of_mvpoly_poly_lem_98 p m t hp f hf hft (Ideal.Quotient.factor h21) (Ideal.Quotient.factor_surjective h21)
    ?_ ?_ g (fun i => Ideal.Quotient.mk J₂ (τ i)) (fun i => by rw [Ideal.Quotient.factor_mk, hg])
  · intro a b ha hb
    obtain ⟨a₀, ha₀, rfl⟩ := det_exists_lem_30 a ha
    obtain ⟨b₀, hb₀, rfl⟩ := det_exists_lem_30 b hb
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hsq (Ideal.mul_mem_mul ha₀ hb₀))
  · intro a ha
    obtain ⟨a₀, ha₀, rfl⟩ := det_exists_lem_30 a ha
    rw [← map_natCast (Ideal.Quotient.mk J₂) p, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (h_le_hyp_14680 a₀ ha₀)
end

theorem schemes_curves_eq_lem_2350 : IsCoprimeEqPred := by
  intro p m R _ t hR core_arithmetic_eq_zero_lem_46 B _ I hI hpI x τ hτ
  obtain ⟨f, hf, hft⟩ := core_arithmetic_eq_zero_lem_46
  haveI := hI
  have hp : IsRegular (p : R) := hR.1
  have hle : ∀ n : ℕ, I ^ (n + 1) ≤ I := fun n => Ideal.pow_le_self n.succ_ne_zero
  let P : ℕ → Prop := fun n => ∃! h : R →+* B ⧸ I ^ (n + 1),
    (Ideal.Quotient.factor (hle n)).comp h = x ∧ ∀ i, h (t i) = Ideal.Quotient.mk _ (τ i)
  have hcomp : ∀ {J₁ J₂ tensorLiouvilleDef_34 : Ideal B} (h₁ : J₁ ≤ J₂) (h₂ : J₂ ≤ tensorLiouvilleDef_34),
      (Ideal.Quotient.factor h₂).comp (Ideal.Quotient.factor h₁) = Ideal.Quotient.factor (h₁.trans h₂) := by
    intro J₁ J₂ tensorLiouvilleDef_34 h₁ h₂
    apply Ideal.Quotient.ringHom_ext
    ext b
    simp [Ideal.Quotient.factor_mk]
  have hP : ∀ n, P n := by
    intro n
    induction n with
    | zero =>
      have h := ideal_prop_of_mvpoly_poly_lem_2 p m t hp f hf hft I (I ^ (0 + 1)) (hle 0) (by rw [zero_add, pow_one]; exact Ideal.mul_le_left)
        (fun a ha => by rw [zero_add, pow_one]; exact Ideal.mul_mem_left _ _ ha) τ x (fun i => (hτ i).symm)
      exact h
    | succ n ih =>
      obtain ⟨h₀, ⟨h_step_hyp_58744, h_step_hyp_17412⟩, h_step_hyp_45660⟩ := ih
      have hl : I ^ (n + 1 + 1) ≤ I ^ (n + 1) := Ideal.pow_le_pow_right (by omega)
      obtain ⟨h, ⟨hh, ht⟩, hu⟩ := ideal_prop_of_mvpoly_poly_lem_2 p m t hp f hf hft (I ^ (n + 1)) (I ^ (n + 1 + 1)) hl
        (by rw [← pow_add]; exact Ideal.pow_le_pow_right (by omega))
        (fun a ha => by rw [pow_succ']; exact Ideal.mul_mem_mul hpI ha) τ h₀ h_step_hyp_17412
      refine ⟨h, ⟨?_, ht⟩, ?_⟩
      · rw [← hcomp hl (hle n), RingHom.comp_assoc, hh, h_step_hyp_58744]
      · rintro h' ⟨h'x, h't⟩
        apply hu h'
        refine ⟨?_, h't⟩
        apply h_step_hyp_45660
        refine ⟨?_, fun i => by rw [RingHom.comp_apply, h't, Ideal.Quotient.factor_mk]⟩
        rw [← RingHom.comp_assoc, hcomp hl (hle n), h'x]
  choose H hH h_le_hyp_12138 using hP
  have h_iff_hyp_86 : ∀ a b (hab : a ≤ b), (Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega) : I ^ (b + 1) ≤ I ^ (a + 1))).comp (H b) = H a := by
    intro a b hab
    apply h_le_hyp_12138
    refine ⟨?_, fun i => by rw [RingHom.comp_apply, (hH b).2, Ideal.Quotient.factor_mk]⟩
    rw [← RingHom.comp_assoc, hcomp, (hH b).1]
  let F : (n : ℕ) → R →+* B ⧸ I ^ n := fun n =>
    (Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega) : I ^ (n + 1) ≤ I ^ n)).comp (H n)
  have hF : ∀ {a b : ℕ} (hab : a ≤ b), (Ideal.Quotient.factorPow I hab).comp (F b) = F a := by
    intro a b hab
    have e1 : Ideal.Quotient.factorPow I hab = Ideal.Quotient.factor (Ideal.pow_le_pow_right hab) :=
      Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)
    show _ = (Ideal.Quotient.factor _).comp (H a)
    rw [← h_iff_hyp_86 a b hab, e1, ← RingHom.comp_assoc, ← RingHom.comp_assoc, hcomp, hcomp]
  let x' : R →+* B := IsAdicComplete.liftRingHom I F hF
  have hx' : ∀ n r, Ideal.Quotient.mk (I ^ (n + 1)) (x' r) = H n r := by
    intro n r
    rw [IsAdicComplete.mk_liftRingHom]
    rw [← h_iff_hyp_86 n (n + 1) (by omega)]
  have h_step_hyp_32880 : ∀ u v : B, (∀ n, Ideal.Quotient.mk (I ^ (n + 1)) u = Ideal.Quotient.mk (I ^ (n + 1)) v) → u = v := by
    intro u v huv
    apply sub_eq_zero.1
    apply IsHausdorff.haus hI.toIsHausdorff
    intro n
    rw [SModEq.zero]
    have hm : u - v ∈ I ^ n :=
      Ideal.pow_le_pow_right (by omega : n ≤ n + 1) (Ideal.Quotient.eq.1 (huv n))
    have := Submodule.smul_mem_smul hm (Submodule.mem_top : (1 : B) ∈ (⊤ : Submodule B B))
    rwa [smul_eq_mul (u - v) (1 : B), mul_one] at this
  have key : ∀ y : R →+* B, (Ideal.Quotient.mk I).comp y = x → (∀ i, y (t i) = τ i) → y = x' := by
    intro y hy polynomial_rings_le_lem_1006
    have h_step_hyp_18182 : ∀ n, (Ideal.Quotient.mk (I ^ (n + 1))).comp y = H n := by
      intro n
      apply h_le_hyp_12138
      refine ⟨?_, fun i => by rw [RingHom.comp_apply, polynomial_rings_le_lem_1006]⟩
      rw [← hy]
      rfl
    apply RingHom.ext
    intro r
    apply h_step_hyp_32880
    intro n
    rw [hx', ← h_step_hyp_18182 n]
    rfl
  refine ⟨x', ⟨?_, fun i => ?_⟩, fun y hy => key y hy.1 hy.2⟩
  · apply RingHom.ext
    intro r
    show Ideal.Quotient.factor (hle 0) (Ideal.Quotient.mk (I ^ (0 + 1)) (x' r)) = x r
    rw [hx' 0 r]
    exact RingHom.congr_fun (hH 0).1 r
  · apply h_step_hyp_32880
    intro n
    rw [hx', (hH n).2 i]
end PureShimura.CoreArithmeticNs1734
