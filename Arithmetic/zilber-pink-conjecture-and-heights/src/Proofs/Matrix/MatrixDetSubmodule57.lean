import Proofs.IntermediateField.IntermediateFieldMvpolyPoly169
import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq32
import Proofs.Matrix.MatrixTraceSubmodule6
import Proofs.Polynomial.PolyMatrixIdeal3
import Proofs.MvPolynomial.MvpolyPolyRingHom84
import Proofs.Matrix.MatrixSubgroupFinset
import Proofs.Matrix.MatrixSubmoduleLinearMapMem4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3000.MatrixDetNs44
open Matrix aux_sym_6671.L aux_sym_6671.AuxNs64
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_10349 aux_sym_3395 aux_decl_38 aux_sym_326)

section
variable {n : ℕ} {L : MatrixSumStruct n} {R R' : Type} [CommRing R] [CommRing R']
variable (R) in
abbrev auxDef_206 : aux_sym_5046 n ℤ →+* aux_sym_5046 n R := (Int.castRingHom R).mapMatrix
theorem aux_eq_lem_6785 (i : Fin n) : ad L R (Pi.single i 1) = auxDef_206 R (L.c i) := by
  simp [ad, Pi.single_apply]
theorem aux_eq_lem_10227 (f : R →+* R') (a : aux_sym_3583 n R) : f.mapMatrix (ad L R a) = ad L R' (f ∘ a) := by
  ext j k; simp [ad, Matrix.sum_apply]
theorem eq_of_ring_hom_lem_43 (f : R →+* R') (A : aux_sym_5046 n ℤ) : f.mapMatrix (auxDef_206 R A) = auxDef_206 R' A := Matrix.ext fun i j => map_intCast f (A i j)
theorem aux_injective_lem_14 [CharZero R] : Function.Injective (auxDef_206 R : aux_sym_5046 n ℤ → _) := Matrix.map_injective Int.cast_injective
theorem aux_eq_lem_13313 {N : ℕ} {A B : aux_sym_5046 n ℤ} (h : (N : R) = 0) (c : aux_sym_2711 N A B) : auxDef_206 R A = auxDef_206 R B := by
  refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans (Matrix.ext fun i j => ?_))
  obtain ⟨w, e⟩ := c i j
  show (((A - B) i j : ℤ) : R) = 0
  rw [e, Int.cast_mul, Int.cast_natCast, h, zero_mul]
theorem aux_lem_24962 {x : aux_sym_3583 n R} (h : ad L R x = 0) : (aux_sym_9261 L ℤ).det • x = 0 := by
  have k : aux_sym_9261 L R *ᵥ x = 0 := funext fun i => by
    have := trace_eq_lem_82 (L := L) (Pi.single i 1) x
    rwa [h, mul_zero, trace_zero, single_one_dotProduct] at this
  have := congrArg (adjugate (aux_sym_9261 L R) *ᵥ ·) k
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at this
  rwa [← Int.cast_smul_eq_zsmul R, (Int.cast_det (aux_sym_9261 L ℤ) : ((aux_sym_9261 L ℤ).det : R) = (aux_sym_9261 L R).det)]

theorem aux_sym_216 {u u' Δ Δ' : aux_sym_5046 n ℤ} {P : aux_sym_5046 n R} {t c : ℤ} {S : Set (aux_sym_5046 n ℤ)} (h1 : auxDef_206 R (u * u') = auxDef_206 R 1) (h2 : Δ * Δ' = (t * t) • 1)
    (hu : ∀ a, auxDef_206 R (u * ad L ℤ a) = auxDef_206 R (ad L ℤ (u *ᵥ a) * u)) (hd : ∀ a, t • (Δ * ad L ℤ a) = ad L ℤ (Δ *ᵥ a) * Δ)
    (pu : auxDef_206 R u * P = P * auxDef_206 R u) (pd : auxDef_206 R Δ * P = P * auxDef_206 R Δ) (pd' : auxDef_206 R Δ' * P = P * auxDef_206 R Δ')
    (pc : ∀ i, auxDef_206 R (L.c i) * P = P * auxDef_206 R (L.c i)) (hs : ∀ i, c • L.c i ∈ Submodule.span ℤ S)
    (hS : ∀ G ∈ S, ∃ d d' g, G = d * g ∧ auxDef_206 R g * P = auxDef_206 R 1 * P ∧ Δ' * d' = d * Δ' ∧ auxDef_206 R (u * d) * P = auxDef_206 R (d' * u) * P) :
    auxDef_206 R ((c * t * t * (aux_sym_9261 L ℤ).det) • (t • u - Δ)) * P = 0 := by
  have w : auxDef_206 R Δ' * auxDef_206 R u * P = P * auxDef_206 R Δ' * auxDef_206 R u := by rw [mul_assoc, pu, ← mul_assoc, pd']
  have A : ∀ G ∈ Submodule.span ℤ S, auxDef_206 R Δ' * auxDef_206 R u * auxDef_206 R G * P = auxDef_206 R G * (auxDef_206 R Δ' * auxDef_206 R u * P) := fun G m => by
    induction m using Submodule.span_induction with
    | mem G m =>
      obtain ⟨d, d', g, rfl, a, b, e⟩ := hS G m
      have b := congrArg (auxDef_206 R) b
      simp only [map_mul, map_one, one_mul] at a b e ⊢
      linear_combination (norm := noncomm_ring) auxDef_206 R Δ' * auxDef_206 R u * auxDef_206 R d * a + auxDef_206 R Δ' * e + b * (auxDef_206 R u * P) + auxDef_206 R d * w -
        auxDef_206 R d * a * (auxDef_206 R Δ' * auxDef_206 R u) - auxDef_206 R d * auxDef_206 R g * w
    | zero => simp
    | add _ _ _ _ a b => simp only [map_add, mul_add, add_mul, a, b]
    | smul r _ _ a => simp only [map_zsmul, mul_smul_comm, smul_mul_assoc, a]
  have pa : ∀ x, ad L R x * P = P * ad L R x := fun x => by
    simp only [ad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (pc i)
  have pb : ∀ x, ad L R (P *ᵥ x) = ad L R x * P := fun x => mulVec_injective (funext fun z => by
    rw [aux_eq_lem_10312, mulVec_mulVec, pa, ← mulVec_mulVec, aux_eq_lem_10312 z, mulVec_neg, neg_neg, mulVec_mulVec, pa])
  have h2 := congrArg (auxDef_206 R) h2
  simp only [map_mul, map_one, map_zsmul] at h1 h2
  have q : auxDef_206 R u * P * auxDef_206 R u' = P := by rw [pu, mul_assoc, h1, mul_one]
  have pt : auxDef_206 R (t • u - Δ) * P = P * auxDef_206 R (t • u - Δ) := by
    rw [map_sub, map_zsmul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, pu, pd]
  rw [map_zsmul, smul_mul_assoc, pt]
  ext j i
  have a := A _ (hs i)
  have b := hu (Pi.single i 1)
  have d := congrArg (auxDef_206 R) (hd (Pi.single i 1))
  rw [aux_eq_lem_6785, show auxDef_206 ℤ (L.c i) = L.c i from rfl] at b d
  simp only [map_mul, map_zsmul] at a b d
  have g : (c * t * t) • ((t • auxDef_206 R (ad L ℤ (u *ᵥ Pi.single i 1)) - auxDef_206 R (ad L ℤ (Δ *ᵥ Pi.single i 1))) * P) = 0 := by
    generalize auxDef_206 R (ad L ℤ (u *ᵥ Pi.single i 1)) = A₁ at b
    generalize auxDef_206 R (ad L ℤ (Δ *ᵥ Pi.single i 1)) = A₂ at d
    linear_combination (norm := skip) t • (auxDef_206 R Δ * a * auxDef_206 R u') - (c * t) • (h2 * (auxDef_206 R u * auxDef_206 R (L.c i) * P * auxDef_206 R u')) -
      (c * t * t * t) • (b * (P * auxDef_206 R u')) - (c * t * t * t) • (A₁ * q) + c • (d * (auxDef_206 R Δ' * auxDef_206 R u * P * auxDef_206 R u')) +
      c • (A₂ * h2 * (auxDef_206 R u * P * auxDef_206 R u')) + (c * t * t) • (A₂ * q)
    simp only [sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
    module
  rw [← map_zsmul, ← map_sub, ← aux_sym_8511, ← aux_sym_6328, ← smul_mulVec, ← sub_mulVec, aux_eq_lem_10227, ← pb, aux_eq_lem_15803, ← map_zsmul] at g
  have := congrFun (aux_lem_24962 g) j
  rw [smul_smul, mul_comm, mulVec_single_one] at this
  exact this

theorem flat [IsDomain R] [CharZero R] (P : aux_sym_5046 n R) :
    P ∈ Submodule.span R (auxDef_206 R '' {z | ∀ C, auxDef_206 R C * P = P * auxDef_206 R C → C * z = z * C}) := by
  let W := Submodule.span ℤ (Set.range fun a : Fin n × Fin n => P a.1 a.2)
  have : Module.Finite ℤ W := Module.Finite.span_of_finite ℤ (Set.finite_range _)
  let b := Module.Free.chooseBasis ℤ W
  let w : Fin n → Fin n → W := fun i j => ⟨P i j, Submodule.subset_span ⟨(i, j), rfl⟩⟩
  have e : ∑ t, (b t : R) • auxDef_206 R (of fun i j => b.repr (w i j) t) = P := Matrix.ext fun i j => by
    have := congrArg W.subtype (b.sum_repr (w i j))
    rw [map_sum] at this
    rw [Matrix.sum_apply]
    exact (Finset.sum_congr rfl fun t _ => by simp [mul_comm]).trans this
  have : ∑ t, (b t : R) • auxDef_206 R (of fun i j => b.repr (w i j) t) ∈
      Submodule.span R (auxDef_206 R '' {z | ∀ C, auxDef_206 R C * P = P * auxDef_206 R C → C * z = z * C}) :=
    Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun C h => Matrix.ext fun i j => by
      have k : ∑ l, C i l • w l j = ∑ l, C l j • w i l := Subtype.ext (by
        simpa [w, mul_apply, mul_comm] using congrFun₂ h i j)
      simpa [mul_apply, mul_comm] using congrArg (b.repr · t) k, rfl⟩)
  rwa [e] at this
end

variable {D : AuxStruct54}
theorem aux_sym_4680 (aux_sym_4618 : auxDef_5158) {M e : ℕ} (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) (e0 : 0 < e) (t : D.AuxNs458 ⊤ D.y₀) : ∃ c : ℤ, c ≠ 0 ∧
    ∀ i, c • D.L.c i ∈ Submodule.span ℤ {G | ∃ γ ∈ D.aux_sym_5807 M, G = (γ ^ e).1} := by
  let ι : aux_sym_5046 D.n ℤ →ₗ[ℤ] aux_sym_5046 D.n ℚ := (auxDef_206 ℚ).toAddMonoidHom.toIntLinearMap
  have k : ∀ i, ι (D.L.c i) ∈ Submodule.span ℚ (ι '' {G | ∃ γ ∈ D.aux_sym_5807 M, G = (γ ^ e).1}) := fun i => by
    have := aux_sym_4618 D M M0 aux_sym_7414 t (Pi.single i 1)
    rw [aux_eq_lem_6785] at this
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨γ, g, rfl⟩
    have := aux_sym_2962.AuxNs5166.pow _ γ e e0 fun i j => (Int.natCast_dvd_natCast.2 aux_sym_7414).trans ((((aux_lem_8125 D M).1 γ).1 g).2 i j)
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at this
    refine Submodule.span_mono (fun x m => ?_) this
    obtain ⟨l, rfl⟩ := Submonoid.mem_closure_singleton.1 m
    refine ⟨_, ⟨γ ^ l, pow_mem g l, rfl⟩, ?_⟩
    rw [← pow_mul, ← pow_mul, mul_comm, Units.val_pow_eq_pow_val]
    exact map_pow (auxDef_206 ℚ) _ _
  choose s hs using fun i => multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) ℚ _ _ (k i)
  refine ⟨∏ i, (s i).1, Finset.prod_ne_zero_iff.2 fun i _ => nonZeroDivisors.ne_zero (s i).2, fun i => ?_⟩
  have := hs i
  rw [Submodule.span_image] at this
  obtain ⟨B, m, f⟩ := this
  obtain ⟨r, g⟩ := Finset.dvd_prod_of_mem (fun i => (s i).1) (Finset.mem_univ i)
  rw [g, mul_comm, mul_smul, ← aux_injective_lem_14 (R := ℚ) (f.trans (ι.map_smul (s i).1 _).symm)]
  exact Submodule.smul_mem _ _ m

theorem aux_sym_267 {n : ℕ} (A : aux_sym_5046 n ℝ) (x : aux_sym_3583 n ℂ) :
    Complex.ofRealHom.mapMatrix A *ᵥ x = 0 ↔ A *ᵥ (fun i => (x i).re) = 0 ∧ A *ᵥ (fun i => (x i).im) = 0 := by
  simp [funext_iff, mulVec, dotProduct, Complex.ext_iff, forall_and]
theorem aux_sym_3763 (D : AuxStruct54) : ∃ (m : ℤ) (P : aux_sym_5046 D.n ℂ), m ≠ 0 ∧ (∀ i j, IsIntegral ℤ (P i j)) ∧ (∀ y ∈ D.X, D.aux_sym_905 y * P = 0) ∧
    (∀ x, (∀ y ∈ D.X, D.aux_sym_905 y *ᵥ x = 0) → P *ᵥ x = m • x) ∧ (∀ a, auxDef_206 ℂ (ad D.L ℤ a) * P = P * auxDef_206 ℂ (ad D.L ℤ a)) ∧
    ∀ (β β' : aux_sym_5046 D.n ℚ) (t : ℤ) B, D.Hom D β → β * β' = 1 → auxDef_206 ℚ B = t • β → auxDef_206 ℂ B * P = P * auxDef_206 ℂ B := by
  obtain ⟨e, h⟩ := aux_sym_2962.AuxNs4467.ex D
  have c : ∀ y, D.aux_sym_905 y = Complex.ofRealHom.mapMatrix (ad D.L ℝ y) := fun y => (aux_eq_lem_10227 Complex.ofRealHom y).symm
  choose s s0 hs using fun a : Fin D.n × Fin D.n =>
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).2 (aux_sym_2962.AuxNs4467.aux_sym_299 h aux_sym_2962.MvpolyPolyNs12.aux_sym_3679 a.1 a.2)).exists_integral_multiple
  have k : ∀ B, auxDef_206 ℝ B * e = e * auxDef_206 ℝ B → auxDef_206 ℂ B * Complex.ofRealHom.mapMatrix ((∏ a, s a) • (1 - e)) =
      Complex.ofRealHom.mapMatrix ((∏ a, s a) • (1 - e)) * auxDef_206 ℂ B := fun B b => by
    rw [← eq_of_ring_hom_lem_43 Complex.ofRealHom, ← map_mul, ← map_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, b, mul_one, one_mul]
  refine ⟨∏ a, s a, Complex.ofRealHom.mapMatrix ((∏ a, s a) • (1 - e)), Finset.prod_ne_zero_iff.2 fun a _ => s0 a, fun i j => ?_,
    fun y hy => ?_, fun x hx => ?_, fun a => k _ ?_, fun β β' t B b i f => k _ ?_⟩
  · obtain ⟨r, g⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ (i, j))
    refine IsIntegral.map (Complex.ofRealAm.restrictScalars ℤ) (?_ : IsIntegral ℤ ((∏ a, s a) • ((1 : aux_sym_5046 D.n ℝ) i j - e i j)))
    rw [smul_sub]
    refine .sub (.smul _ ?_) (by rw [g, mul_comm, mul_smul]; exact (hs (i, j)).smul _)
    rw [one_apply]; split_ifs
    exacts [isIntegral_one, isIntegral_zero]
  · rw [c, ← map_mul, mul_smul_comm, show ad D.L ℝ y * (1 - e) = 0 from mulVec_injective (funext fun v => by
      rw [← mulVec_mulVec, sub_mulVec, one_mulVec, (h.2 v).2 y hy, zero_mulVec]), smul_zero, map_zero]
  · simp only [c, aux_sym_267] at hx
    rw [map_zsmul, map_sub, map_one, smul_mulVec, sub_mulVec, one_mulVec, (aux_sym_267 e x).2 ⟨aux_sym_2962.AuxNs4467.val h (zero_mem _) fun y hy => by
      rw [sub_zero]; exact (hx y hy).1, aux_sym_2962.AuxNs4467.val h (zero_mem _) fun y hy => by rw [sub_zero]; exact (hx y hy).2⟩, sub_zero]
  · rw [aux_eq_lem_10227]; exact aux_sym_2962.AuxNs4467.aux_sym_119 h _
  · rw [← eq_of_ring_hom_lem_43 (Rat.castHom ℝ), f, map_zsmul, smul_mul_assoc, mul_smul_comm]
    exact congrArg _ (aux_sym_2962.AuxNs4467.aux_sym_5026 h (g := aux_sym_4062 β) ⟨⟨isUnit_det_of_right_inverse (B := aux_sym_4062 β') (by rw [← aux_eq_lem_15563, i, aux_eq_lem_4667]), aux_eq_lem_6556 b⟩, b.2⟩)

theorem aux_decl_212 {d : ℕ} {δ : aux_sym_5046 D.n ℚ} (h : aux_sym_10430 D D d δ) : ∃ Δ Δ' : aux_sym_5046 D.n ℤ, auxDef_206 ℚ Δ = (d : ℤ) • δ ∧ Δ * Δ' = ((d : ℤ) * d) • 1 ∧
    (∀ a, (d : ℤ) • (Δ * ad D.L ℤ a) = ad D.L ℤ (Δ *ᵥ a) * Δ) ∧ (∀ g g', auxDef_206 ℚ g' * δ = δ * auxDef_206 ℚ g → Δ' * g' = g * Δ') ∧
    ∃ β, D.Hom D β ∧ β * δ = 1 ∧ δ * β = 1 ∧ auxDef_206 ℚ Δ' = (d : ℤ) • β := by
  obtain ⟨-, a, β, b, i, i', e⟩ := h
  have k : ∀ α : aux_sym_5046 D.n ℚ, (∀ i j, (d * α i j).den = 1) → ∃ A, auxDef_206 ℚ A = (d : ℤ) • α := fun α z =>
    ⟨of fun i j => (d * α i j).num, Matrix.ext fun i j => (Rat.coe_int_num_of_den_eq_one (z i j)).trans (by simp)⟩
  obtain ⟨Δ, f⟩ := k δ fun i j => (e i j).1
  obtain ⟨Δ', f'⟩ := k β fun i j => (e j i).2
  refine ⟨Δ, Δ', f, aux_injective_lem_14 (R := ℚ) ?_, fun x => aux_injective_lem_14 (R := ℚ) ?_, fun g g' s => aux_injective_lem_14 (R := ℚ) ?_, β, b, i, i', f'⟩
  · rw [map_mul, map_zsmul, map_one, f, f', smul_mul_smul_comm, i']
  · rw [map_zsmul, map_mul, map_mul, aux_eq_lem_10227, aux_eq_lem_10227, show Int.castRingHom ℚ ∘ (Δ *ᵥ x) = auxDef_206 ℚ Δ *ᵥ (Int.castRingHom ℚ ∘ x) from
      funext fun l => (Int.castRingHom ℚ).map_mulVec Δ x l, f, smul_mulVec, aux_eq_lem_15803 (_ • _), map_zsmul, smul_mul_assoc, smul_mul_assoc, a.1,
      mul_smul_comm, aux_eq_lem_15803]
  · rw [map_mul, map_mul, f', smul_mul_assoc, mul_smul_comm, ← mul_one (auxDef_206 ℚ g'), ← i', ← mul_assoc (auxDef_206 ℚ g'), s, ← mul_assoc, ← mul_assoc, i,
      one_mul]

theorem aux_sym_3308 {p : ℕ} (v : aux_sym_360 p) (hp : p.Prime) {C : ℤ} (C0 : C ≠ 0) : ∃ s : ℕ, (p : ℂ) ^ s / C ∈ v.V := by
  obtain ⟨s, m, a, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.2 C0) p hp.ne_one
  have : v.V.valuation C = v.V.valuation (C.natAbs : ℂ) := by obtain ⟨m, rfl | rfl⟩ := C.eq_nat_or_neg <;> simp
  refine ⟨s, (v.V.valuation_le_one_iff _).1 ?_⟩
  rw [map_div₀, this, e, Nat.cast_mul, map_mul, AuxNs462.T.aux_eq_lem_5114 v.V hp v.lt a, mul_one, Nat.cast_pow]
  exact div_le_one_of_le₀ le_rfl zero_le

theorem aux_sym_2537 (aux_sym_4618 : auxDef_5158) : primeDef_125 := by
  intro D M e M0 aux_sym_7414 e0 aux_sym_1530
  obtain ⟨c, c0, hs⟩ := aux_sym_4680 aux_sym_4618 M0 aux_sym_7414 e0 aux_sym_1530
  have aux_sym_5270 : (aux_sym_9261 D.L ℤ).det ≠ 0 := fun z => det_ne_zero_lem_7 (R := ℚ) D.mem ((Int.cast_det (aux_sym_9261 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
  refine ⟨(c * (aux_sym_9261 D.L ℤ).det).natAbs, Int.natAbs_pos.2 (mul_ne_zero c0 aux_sym_5270), fun p v a N₁ i δ u u' hp aux_sym_2971 H _ _ wf aux_sym_5619 => ?_⟩
  obtain ⟨Δ, Δ', f, h2, hd, aux_sym_2220, β, b, aux_sym_7635, aux_sym_4725, f'⟩ := aux_decl_212 H
  have dg : ∀ d γ : aux_sym_5527 D.n, γ.1 = d.1 * (d⁻¹ * γ).1 := fun d γ => by rw [← Units.val_mul, mul_inv_cancel_left]
  refine ⟨fun N aux_sym_3759 aux_sym_4629 => ?_, fun aux_sym_4629 j x xV aux_sym_4435 l => ?_⟩
  · have aux_sym_10678 : N₁ ≠ 0 := fun z => mul_ne_zero c0 aux_sym_5270 (Int.natAbs_eq_zero.1 (by rw [aux_sym_2971, z, mul_zero]))
    have K0 := mul_pos aux_sym_3759 (Nat.pos_of_ne_zero aux_sym_10678)
    obtain ⟨s, K, nd, eK⟩ := Nat.exists_eq_pow_mul_and_not_dvd K0.ne' p hp.ne_one
    have z : ((N * N₁ : ℕ) : ZMod K) = 0 := by rw [eK, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    have := aux_sym_216 (P := (1 : aux_sym_5046 D.n (ZMod K))) (aux_eq_lem_13313 z (wf.inv _ K0).2) h2 (fun x => aux_eq_lem_13313 z (wf.aux_sym_1028 _ K0 x).1) hd (by simp) (by simp) (by simp)
      (by simp) hs (by
        rintro _ ⟨γ, g, rfl⟩
        obtain ⟨d, d', m, s, ⟨k, A, q⟩, -⟩ := aux_sym_4629 γ g
        refine ⟨d, d', _, dg d _, by rw [aux_eq_lem_13313 z (((aux_lem_8125 D _).1 _).1 m.1).2], aux_sym_2220 _ _ s, congrArg (· * 1) (aux_eq_lem_13313 (ZMod.natCast_self K) fun r r' => ?_)⟩
        rw [pow_zero, mul_one] at q
        have q : (p : ℤ) ^ k • (u (N * N₁) * d.1 - d'.1 * u (N * N₁)) = ((N * N₁ : ℕ) : ℤ) • A := aux_injective_lem_14 (R := ℚ) (by
          rw [map_zsmul, map_zsmul, map_sub, map_mul, map_mul, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_pow,
            Int.cast_natCast, Int.cast_natCast]; exact q)
        refine (Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 nd).symm).pow_right.dvd_of_dvd_mul_left (?_ : _ ∣ (p : ℤ) ^ k * _)
        rw [show (p : ℤ) ^ k * _ = ((N * N₁ : ℕ) : ℤ) * A r r' from congrFun₂ q r r']
        exact (Int.natCast_dvd_natCast.2 (Dvd.intro_left _ eK.symm)).mul_right _)
    rw [mul_one] at this
    have w : ∀ r r', (N : ℤ) ∣ (p : ℤ) ^ (s + a + i + i) * (Δ r r' - p ^ i * u N r r') := fun r r' => by
      have y := (ZMod.intCast_zmod_eq_zero_iff_dvd _ K).1 (congrFun₂ this r r')
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Nat.cast_pow] at y
      have aux_sym_2778 : c * (aux_sym_9261 D.L ℤ).det ∣ (p : ℤ) ^ a * N₁ := Int.natAbs_dvd.1 (by rw [aux_sym_2971]; simp)
      obtain ⟨o, aux_sym_2778⟩ := aux_sym_2778
      obtain ⟨o', y⟩ := y
      obtain ⟨h_step_39265, y2⟩ := (wf.aux_sym_6375 N _ K0 (Dvd.intro _ rfl)).1 r r'
      rw [Matrix.sub_apply] at y2
      have eK : (N : ℤ) * N₁ = p ^ s * K := by exact_mod_cast eK
      refine ⟨-(o * o') - p ^ (s + a + i + i) * p ^ i * h_step_39265, mul_left_cancel₀ (Int.natCast_ne_zero.2 aux_sym_10678) ?_⟩
      linear_combination (-(p : ℤ) ^ s * o) * y - p ^ s * p ^ i * p ^ i * (p ^ i * u (N * N₁) r r' - Δ r r') * aux_sym_2778 + o * o' * eK -
        N₁ * p ^ (s + a + i + i) * p ^ i * y2
    choose A w using w
    refine ⟨s + a + i + i + i, of A, Matrix.ext fun r r' => ?_⟩
    have w := congrArg (Int.cast : ℤ → ℚ) (w r r')
    have f : (Δ r r' : ℚ) = p ^ i * δ r r' := (congrFun₂ f r r').trans (by simp)
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, map_apply, of_apply]
    push_cast at w
    linear_combination w - p ^ (s + a + i + i) * f
  obtain ⟨m, Q, m0, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, aux_sym_4065⟩ := aux_sym_3763 D
  have t0 : ((p ^ i : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (pow_pos hp.pos i).ne'
  have C0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero c0 t0) t0) aux_sym_5270) t0) m0
  obtain ⟨s, aux_sym_8367⟩ := aux_sym_3308 v hp C0
  choose P₀ aux_sym_2418 using fun r r' => IsIntegrallyClosed.algebraMap_eq_of_integral ((aux_sym_1323 r r').tower_top (A := v.V))
  obtain ⟨P, rfl⟩ : ∃ P : aux_sym_5046 D.n v.V, v.V.subtype.mapMatrix P = Q := ⟨of P₀, Matrix.ext aux_sym_2418⟩
  let q := Ideal.Quotient.mk (Ideal.span {(p : v.V) ^ (j + s)})
  have aux_sym_9461 := pow_pos hp.pos (j + s)
  have z : ((p ^ (j + s) : ℕ) : v.V ⧸ Ideal.span {(p : v.V) ^ (j + s)}) = 0 := by
    rw [← map_natCast q, Nat.cast_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have aux_sym_2279 : ∀ B, auxDef_206 _ B * q.mapMatrix P = 0 ↔ ∀ r r', ∃ w ∈ v.V, (auxDef_206 ℂ B * v.V.subtype.mapMatrix P) r r' = p ^ (j + s) * w := fun B => by
    rw [← eq_of_ring_hom_lem_43 q, ← map_mul, ← eq_of_ring_hom_lem_43 v.V.subtype, ← map_mul, ← Matrix.ext_iff]
    refine forall₂_congr fun r r' => (Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton).trans
      ⟨fun ⟨w, e⟩ => ⟨w, w.2, (congrArg v.V.subtype e).trans (by simp)⟩, fun ⟨w, a, e⟩ => ⟨⟨w, a⟩, Subtype.ext (e.trans (by simp))⟩⟩
  have off : ∀ A B, aux_sym_10349 v D (j + s) (auxDef_206 ℚ A) (auxDef_206 ℚ B) → auxDef_206 _ A * q.mapMatrix P = auxDef_206 _ B * q.mapMatrix P := fun A B o => by
    rw [← sub_eq_zero, ← sub_mul, ← map_sub, aux_sym_2279]
    intro r r'
    have := o (fun k => P k r') (fun k => (P k r').2) (fun y hy => funext fun k => congrFun₂ (aux_sym_1492 y hy) k r') r
    rwa [← map_sub, show aux_decl_38 (auxDef_206 ℚ (A - B)) = auxDef_206 ℂ (A - B) from eq_of_ring_hom_lem_43 (Rat.castHom ℂ) _] at this
  have up : ∀ B, auxDef_206 ℂ B * v.V.subtype.mapMatrix P = v.V.subtype.mapMatrix P * auxDef_206 ℂ B → auxDef_206 _ B * P = P * auxDef_206 _ B := fun B h =>
    Matrix.map_injective v.V.subtype_injective (show v.V.subtype.mapMatrix _ = v.V.subtype.mapMatrix _ by rwa [map_mul, map_mul, eq_of_ring_hom_lem_43])
  have aux_sym_9054 : ∀ B, auxDef_206 ℂ B * v.V.subtype.mapMatrix P = v.V.subtype.mapMatrix P * auxDef_206 ℂ B → auxDef_206 _ B * q.mapMatrix P = q.mapMatrix P * auxDef_206 _ B :=
    fun B h => by rw [← eq_of_ring_hom_lem_43 q, ← map_mul, up B h, map_mul]
  have pu : ∀ X ∈ Submodule.span v.V (auxDef_206 v.V '' {z | ∀ C, auxDef_206 v.V C * P = P * auxDef_206 v.V C → C * z = z * C}),
      auxDef_206 _ (u (p ^ (j + s))) * q.mapMatrix X = q.mapMatrix X * auxDef_206 _ (u (p ^ (j + s))) := fun X h => by
    induction h using Submodule.span_induction with
    | mem X h =>
      obtain ⟨Z, h, rfl⟩ := h
      rw [eq_of_ring_hom_lem_43, ← map_mul, ← map_mul, aux_eq_lem_13313 z (aux_sym_5619 Z (fun x => (h _ (up _ (aux_sym_9620 x))).symm) _ aux_sym_9461)]
    | zero => simp
    | add _ _ _ _ a b => rw [map_add, mul_add, add_mul, a, b]
    | smul r X _ a =>
      rw [show q.mapMatrix (r • X) = q r • q.mapMatrix X from Matrix.ext fun k k' => map_mul q r (X k k'), mul_smul_comm, smul_mul_assoc, a]
  have := (aux_sym_2279 _).1 (aux_sym_216 (aux_eq_lem_13313 z (wf.inv _ aux_sym_9461).2) h2 (fun x => aux_eq_lem_13313 z (wf.aux_sym_1028 _ aux_sym_9461 x).1) hd (pu _ (flat P)) (aux_sym_9054 _ (aux_sym_4065 _ _ _ _ H.2.1 aux_sym_4725 f))
    (aux_sym_9054 _ (aux_sym_4065 _ _ _ _ b aux_sym_7635 f')) (fun k => aux_sym_9054 _ (by have := aux_sym_9620 (Pi.single k 1); rwa [aux_eq_lem_6785] at this)) hs (by
      rintro _ ⟨γ, g, rfl⟩
      obtain ⟨d, d', m, s, -, o⟩ := aux_sym_4629 (j + s) γ g
      rw [one_mul] at o
      exact ⟨d, d', _, dg d _, off _ _ (by rw [map_one]; exact m.2), aux_sym_2220 _ _ s, off _ _ (by rw [map_mul, map_mul]; exact o)⟩)) l
  choose w h_step_12309 aux_sym_8790 using this
  choose B eB using (wf.aux_sym_6375 (p ^ j) _ aux_sym_9461 (pow_dvd_pow p (Nat.le_add_right j s))).1 l
  have y : ((auxDef_206 ℂ ((c * (p ^ i : ℕ) * (p ^ i : ℕ) * (aux_sym_9261 D.L ℤ).det) • (((p ^ i : ℕ) : ℤ) • u (p ^ (j + s)) - Δ)) *
      v.V.subtype.mapMatrix P) *ᵥ x) l = p ^ (j + s) * ∑ r, w r * x r := by
    simp only [mulVec, dotProduct, aux_sym_8790]
    simp only [Finset.mul_sum, mul_assoc]
  rw [← mulVec_mulVec, aux_sym_4257 x aux_sym_4435, mulVec_smul, map_zsmul, map_sub, map_zsmul, ← eq_of_ring_hom_lem_43 (Rat.castHom ℂ) Δ, f, map_zsmul, ← smul_sub, smul_smul,
    smul_mulVec, smul_smul, mul_comm m, Pi.smul_apply, zsmul_eq_mul, sub_mulVec, Pi.sub_apply] at y
  have y' : (auxDef_206 ℂ (u (p ^ j) - u (p ^ (j + s))) *ᵥ x) l = p ^ j * ∑ r, B r * x r := by
    simp [mulVec, dotProduct, eB, Finset.mul_sum, mul_assoc, -Matrix.sub_apply, -map_sub]
  rw [map_sub, sub_mulVec, Pi.sub_apply] at y'
  refine ⟨_, sub_mem (neg_mem (mul_mem aux_sym_8367 (sum_mem (t := Finset.univ) fun r _ => mul_mem (h_step_12309 r) (xV r))))
    (sum_mem (t := Finset.univ) fun r _ => mul_mem (intCast_mem _ (B r)) (xV r)), ?_⟩
  rw [show aux_decl_38 (δ - aux_sym_3395 (u (p ^ j))) = (Rat.castHom ℂ).mapMatrix δ - auxDef_206 ℂ (u (p ^ j)) from (map_sub (Rat.castHom ℂ).mapMatrix _ _).trans
    (congrArg _ (eq_of_ring_hom_lem_43 (Rat.castHom ℂ) _)), sub_mulVec, Pi.sub_apply]
  have C0 := Int.cast_ne_zero (α := ℂ).2 C0
  generalize ((c * (p ^ i : ℕ) * (p ^ i : ℕ) * (aux_sym_9261 D.L ℤ).det * (p ^ i : ℕ) * m : ℤ) : ℂ) = C at y C0
  linear_combination -C⁻¹ * y - y' + (((auxDef_206 ℂ (u (p ^ (j + s)))) *ᵥ x) l - ((Rat.castHom ℂ).mapMatrix δ *ᵥ x) l) * inv_mul_cancel₀ C0

end aux_sym_6671.aux_sym_3000.MatrixDetNs44
