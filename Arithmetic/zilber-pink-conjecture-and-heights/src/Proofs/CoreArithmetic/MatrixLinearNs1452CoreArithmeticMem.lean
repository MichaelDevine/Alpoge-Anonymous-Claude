import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticEqPart3
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R]
open MatrixLinearNs2 (CombinatoricsGraphNs4 coreArithmeticDef_664 CoreArithmeticNs654 PolynomialRingsNs1660)
open IsLocalRing PowerSeries
variable {Λ : ArtinGaloisFramesNs l}

theorem ArtinGaloisNs636.core_arithmetic_mem_lem_648 (γ : ArtinGaloisNs636 H R) {t u : CoreArithmeticNs1920 n R} (ht : t ∈ T H ⊤) (hu : u ∈ CoreArithmeticNs3786 H Λ ⊤ 1) :
    t * u ∈ ArtinGaloisNs2080 H R (ArtinGaloisNs2926 (l := l) 1) ∧ ∃ b ∈ ArtinGaloisNs2080 H R (ArtinGaloisNs2926 (l := l) 1), t * u * b = 1 :=
  let ⟨_, a, b, _⟩ := matrix_linear_exists_lem_478 ht; let ⟨_, c, d, _⟩ := γ.combinatorics_graph_eq_lem_2150 hu
  ⟨mul_mem (matrix_linear_ne_zero_lem_396 _ ht) (γ.matrix_linear_le_lem_968 (fun _ _ e => e.2.le) hu), _, mul_mem (γ.matrix_linear_le_lem_968 (fun _ _ e => e.2.le) c) (matrix_linear_ne_zero_lem_396 _ a), MatrixLinearNs2.matrix_linear_exists_lem_1462 b d⟩
theorem complexAnalyticDef_6 {A B : Type} [CommRing A] [CommRing B] (φ : R →+* A) (ψ : A →+* B) (g : CoreArithmeticNs1920 n R) :
    ψ.mapMatrix (φ.mapMatrix g) = (ψ.comp φ).mapMatrix g := rfl
variable (H Λ R) in
def IsIdealExistsPred48 : Prop := (∀ t₀ ∈ T H (⊤ : Subring R⟦X⟧), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1)) →
    ∀ g ∈ G H Λ (⊤ : Subring R⟦X⟧), IsIdealMemPred4 (.span {X}) g t₀ → ∃ k ∈ G H Λ (⊤ : Subring R⟦X⟧), ∃ t ∈ T H (⊤ : Subring R⟦X⟧),
      IsIdealMemPred4 (.span {X}) k 1 ∧ k * g = t * k) ∧
  ∀ y₀ y : IsPolynomialRingsEqPred490 _ R⟦X⟧, SchemesCurvesNs156 H y₀ → (∀ i, H.wt i ≠ 0 → IsUnit (ad H.L R⟦X⟧ y₀ i i)) → (∀ i, (y - y₀) i ∈ Ideal.span {(X : R⟦X⟧)}) →
    ∃ k ∈ H.K (⊤ : Subring R⟦X⟧), IsIdealMemPred4 (.span {X}) k 1 ∧ SchemesCurvesNs156 H (k *ᵥ y)
theorem core_arithmetic_exists_lem_1024 (reg : LinIndepAbsStruct) (σ : Std H) : ∃ c, 0 < c ∧ ∀ c', c ≤ c' → ∀ (k : Type) [Field k], IsUnit (c'.factorial : k) →
    MatrixLinearNs2206 H k ∧ CoreArithmeticNs654 H k ∧ ∀ Λ, IsIdealExistsPred48 H k Λ :=
  let ⟨c, a, b⟩ := σ.submoduleZmodDef_2; let ⟨d, _, e⟩ := reg n l H σ
  ⟨c + d, by omega, fun c' f k _ u => ⟨(b c' (by omega) k u).1, (b c' (by omega) k u).2, fun Λ =>
    e Λ k⟦X⟧ _ (MatrixLinearNs2.core_arithmetic_le_lem_408 (MatrixLinearNs2.polynomial_rings_le_lem_838 (by omega) (map_natCast (C : k →+* k⟦X⟧) c'.factorial ▸ u.map (C : k →+* k⟦X⟧))))⟩⟩
variable {k : Type} [Field k] (γ : MatrixLinearNs2206 H k) (δ : CoreArithmeticNs654 H k)
include γ δ
theorem MatrixLinearNs2206.core_arithmetic_exists_lem_248 {t t' h : CoreArithmeticNs1920 n k} (ht : t ∈ T H ⊤) (ht' : t' ∈ T H ⊤) (hh : h ∈ G H Λ ⊤) (e : h * t = t' * h) :
    ∃ s ∈ IsZmodLePred2 H k Λ, s * t = t' * s := by
  obtain ⟨u, u1, s, s1, v, v1, rfl⟩ := γ.core_arithmetic_exists_lem_752 (MatrixLinearNs2.core_arithmetic_eq_lem_14434 γ.submodule_eq_lem_354) (MatrixLinearNs2.core_arithmetic_eq_lem_14434 γ.submodule_eq_lem_354) hh
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := MatrixLinearNs2.matrix_linear_exists_lem_1222 ht' u1
  obtain ⟨u', core_arithmetic_eq_lem_20322, -, wittMvpolyPolyDef_84⟩ := γ.combinatorics_graph_eq_lem_2150 u1
  obtain ⟨v', v2, v3, -⟩ := γ.combinatorics_graph_eq_lem_2150 v1
  obtain ⟨r, r1, r2, matrix_linear_le_lem_238⟩ := matrix_linear_exists_lem_478 ht
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := MatrixLinearNs2.matrix_linear_exists_lem_1222 r1 v1
  obtain ⟨a, w, b, -⟩ := mul_mem (core_arithmetic_le_lem_6536 ht') s1
  obtain ⟨a', w', b', -⟩ := mul_mem s1 (core_arithmetic_le_lem_6536 ht)
  refine ⟨s, s1, (δ.statement_type_bridge (γ.matrix_linear_le_lem_1216 a).1 (by simpa only [map_zero] using b.matrix_linear_le_lem_378 0) a' b' (mul_mem core_arithmetic_eq_lem_20322 core_arithmetic_le_lem_1694) (mul_mem matrix_linear_mem_lem_1776 v2) ?_).symm⟩
  rw [mul_assoc u', ← mul_assoc y, ← y2, ← mul_one (t' * u * s), ← v3, ← mul_assoc _ v, mul_assoc t', mul_assoc t', ← e, ← mul_one z, ← matrix_linear_le_lem_238,
    ← mul_assoc z, ← matrix_linear_ne_zero_lem_38]
  simp only [mul_assoc, ← mul_assoc u', ← mul_assoc t r, wittMvpolyPolyDef_84, r2, one_mul]
variable [IsAlgClosed k] (polynomial_rings_eq_lem_3886 : IsIdealExistsPred48 H k Λ)
include polynomial_rings_eq_lem_3886
theorem MatrixLinearNs2206.core_arithmetic_exists_lem_336 (y : IsPolynomialRingsEqPred490 n k) : ∃ g ∈ G H ⊤ (⊤ : Subring k), g *ᵥ y ∈ submoduleDef_222 H k (ArtinGaloisNs2926 (l := l) 1) := by
  obtain ⟨h, d, hd, h0, d1, -⟩ := γ.matrixDef_8
  obtain ⟨F, _, ι, O, B, j, c, s, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, -⟩ := tot_deg_exists_lem k
  have core_arithmetic_iff_lem_736 : ∀ a, (c a).1 = C a := RingHom.congr_fun p2
  obtain ⟨a, a1, -, a2⟩ := polynomial_rings_eq_lem_3886.2 (C ∘ h) (B.subtype ∘ fun i => c (h i) + s * c (y i - h i)) (inj_mem_lem (C : k →+* k⟦X⟧) h0)
    (fun i f => by simpa [← matrix_sum_eq_lem_132, hd] using (d1 i f).map (C : k →+* k⟦X⟧)) fun i => Ideal.mem_span_singleton.2 ⟨C (y i - h i), by simp [core_arithmetic_ne_zero_lem_70, core_arithmetic_iff_lem_736]⟩
  have t2 := (γ.map (C : k →+* k⟦X⟧)).two
  obtain ⟨u, u1, t, t1, b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_exists_lem_300 (δ.map (j.comp c)) (matrix_surj_le_lem ι t2 ((matrix_linear_eq_lem_10742 t2).le a1))
  have q := inj_mem_lem (residue O) (matrix_mem_of_inj_lem_4 O.subtype O.subtype_injective (y := b *ᵥ (j ∘ fun i => c (h i) + s * c (y i - h i))) (S := ArtinGaloisNs2926 (l := l) 1) (by
    rw [← matrix_ne_zero_lem_2, polynomial_rings_eq_lem_4406, ← mulVec_mulVec, ← Function.comp_assoc, ← RingHom.coe_comp, p1, RingHom.coe_comp, Function.comp_assoc, matrix_ne_zero_lem_2]
    exact matrix_linear_exists_lem_472 (((δ.map (j.comp c)).map O.subtype).core_arithmetic_mem_lem_648 t1 u1).1.2 (inj_mem_lem (S := {0}) _ a2) (by rintro v a _ rfl; rwa [add_zero])))
  rw [← matrix_ne_zero_lem_2, show residue O ∘ j ∘ _ = (residue O).comp (j.comp c) ∘ y from funext fun i => by simp [matrix_linear_le_lem_512]] at q
  obtain ⟨A, c', χ, e1, e2, -, g, g1, g2⟩ := spec ((residue O).comp (j.comp c)) γ.two (matrix_surj_le_lem (residue O) (δ.map (j.comp c)).two mvpoly_poly_eq_lem_1986) 0
  rw [g2, ← e1, RingHom.coe_comp, Function.comp_assoc, matrix_ne_zero_lem_2] at q
  have := inj_mem_lem χ (matrix_mem_of_inj_lem_4 _ A.subtype_injective q)
  rw [← matrix_ne_zero_lem_2, ← Function.comp_assoc, ← RingHom.coe_comp, e2] at this
  exact ⟨_, matrix_surj_le_lem χ (γ.map c').two g1, this⟩
theorem MatrixLinearNs2206.core_arithmetic_exists_lem_778 {g : CoreArithmeticNs1920 n k} (hg : g ∈ G H Λ ⊤) : ∃ h ∈ G H Λ (⊤ : Subring k), MatrixLinearNs2738 H h g := by
  classical
  obtain ⟨M, hM⟩ := Finite.exists_le fun a => (H.wt a ⬝ᵥ 1).natAbs
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (insert 0 (Polynomial.nthRootsFinset M.factorial (1 : k)))
  rw [Finset.mem_insert, not_or, Polynomial.mem_nthRootsFinset M.factorial_pos] at hz
  obtain ⟨t₀, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ : ∃ t₀ ∈ T H (⊤ : Subring k), ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1) :=
    ⟨_, MatrixLinearNs2.core_arithmetic_mem_lem_1110 1 (Units.mk0 z hz.1), fun i a b => (sub_ne_zero.2 fun e => hz.2 (by
      obtain ⟨f, hf⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 (MatrixLinearNs2.core_arithmetic_eq_lem_14434 γ.submodule_eq_lem_354 i a b)) (hM i)))
      rw [← _root_.zpow_natCast, hf, _root_.zpow_mul, show z ^ (H.wt i ⬝ᵥ 1) = 1 by simpa [ArtinGaloisNs1828.tensorPower] using e, _root_.one_zpow])).isUnit⟩
  obtain ⟨t', matrix_linear_mem_lem_616, -, polynomialRingsDef_754⟩ := matrix_linear_exists_lem_478 matrix_linear_mem_lem_1776
  obtain ⟨F, _, ι, O, B, j, c, s, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ := tot_deg_exists_lem k
  have δ' := δ.map (j.comp c)
  obtain ⟨p, a1, a2, a3⟩ := matrix_exists_lem_2 c (constantCoeff.comp B.subtype) ((residue O).comp j) (s := s) (by simp [core_arithmetic_ne_zero_lem_70]) matrix_linear_le_lem_512 core_arithmetic_iff_lem_736 γ.two (mul_mem hg (matrix_linear_ne_zero_lem_222 matrix_linear_mem_lem_616))
  obtain ⟨a, polynomial_rings_le_lem_1128, t, polynomial_rings_le_lem_1056, -, polynomial_rings_exists_lem_148⟩ := polynomial_rings_eq_lem_3886.1 _ (matrix_mem_lem_146 (C : k →+* k⟦X⟧) matrix_linear_mem_lem_1776) (fun i a b => by simpa using (matrix_linear_ne_zero_lem_38 i a b).map (C : k →+* k⟦X⟧)) _
    (matrix_surj_le_lem B.subtype (γ.map c).two (mul_mem a1 (matrix_linear_ne_zero_lem_222 (matrix_mem_lem_146 c matrix_linear_mem_lem_1776)))) fun a b => Ideal.mem_span_singleton.2 (X_dvd_iff.2
      (congrFun₂ (show (constantCoeff : k⟦X⟧ →+* k).mapMatrix (B.subtype.mapMatrix (p * c.mapMatrix t₀) - (C : k →+* k⟦X⟧).mapMatrix t₀) = 0 by
        rw [map_sub, map_mul, map_mul, complexAnalyticDef_6 _ _ p, a2, one_mul, complexAnalyticDef_6 c, p2, sub_self]) a b))
  obtain ⟨a', -, a7, -⟩ := (γ.map (C : k →+* k⟦X⟧)).matrix_linear_exists_lem_162 polynomial_rings_le_lem_1128
  obtain ⟨u, u1, r, r1, b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_exists_lem_300 δ' (matrix_surj_le_lem ι (γ.map (C : k →+* k⟦X⟧)).two polynomial_rings_le_lem_1128)
  obtain ⟨f1, f, f2, linear_recurrence_eq_lem_228⟩ := (δ'.map O.subtype).core_arithmetic_mem_lem_648 r1 u1
  have q := (MatrixLinearNs2738.tensorLiouvilleDef_10 O.subtype (g := j.mapMatrix (p * c.mapMatrix t₀)) O.subtype_injective (δ'.matrix_linear_exists_lem_162 mvpoly_poly_eq_lem_1986).choose_spec.2.1
    ⟨_, polynomial_rings_eq_lem_4406 ▸ MatrixLinearNs2.matrix_linear_exists_lem_1462 linear_recurrence_eq_lem_228 (by rw [← map_mul, a7, map_one]), by
      rw [polynomial_rings_eq_lem_4406, complexAnalyticDef_6 j, p1, ← complexAnalyticDef_6 _ ι, mul_assoc (r * u), mul_assoc (r * u), ← mul_assoc _ _ f, ← map_mul, ← map_mul, polynomial_rings_exists_lem_148, mul_assoc t, a7, mul_one]
      exact (mul_mem f1 (mul_mem (matrix_linear_ne_zero_lem_396 _ (matrix_mem_lem_146 _ polynomial_rings_le_lem_1056)) f2)).2⟩).map (residue O)
  rw [complexAnalyticDef_6 j, map_mul, a3, complexAnalyticDef_6 c, ← map_mul, mul_assoc, polynomialRingsDef_754, mul_one] at q
  obtain ⟨A, c', χ, e1, e2, -, h, h1, h2⟩ := spec (((residue O).comp j).comp c) γ.two (matrix_surj_le_lem (residue O) δ'.two mvpoly_poly_eq_lem_1986) 0
  rw [h2, ← e1, ← complexAnalyticDef_6 c'] at q
  have := (q.tensorLiouvilleDef_10 _ A.subtype_injective ((γ.map c').matrix_linear_exists_lem_162 h1).choose_spec.2.1).map χ
  rw [complexAnalyticDef_6 c', e2] at this
  exact ⟨_, matrix_surj_le_lem χ (γ.map c').two h1, this⟩
theorem MatrixLinearNs2206.core_arithmetic_exists_lem_154 {g : CoreArithmeticNs1920 n k} (hg : g ∈ G H Λ ⊤) :
    ∃ h ∈ G H Λ (⊤ : Subring k), ∃ t ∈ T H ⊤, ∃ u ∈ CoreArithmeticNs3786 H Λ ⊤ 1, h * g = t * u * h ∧ t * u = u * t := by
  obtain ⟨h, h1, _, h2, h3⟩ := γ.core_arithmetic_exists_lem_778 δ polynomial_rings_eq_lem_3886 hg
  obtain ⟨h', h4, h5, core_arithmetic_eq_lem_23628⟩ := γ.matrix_linear_exists_lem_162 h1
  obtain rfl := right_inv_eq_right_inv h5 h2
  obtain ⟨t, t1, u, u1, e⟩ := γ.matrix_linear_eq_lem_5674 δ (mul_mem (mul_mem h1 hg) h4) h3
  obtain ⟨v, v1, u', core_arithmetic_eq_lem_20322, f, c⟩ := γ.core_arithmetic_exists_lem_1362 t1 u1
  exact ⟨_, mul_mem (matrix_linear_le_lem_2096 v1) h1, t, t1, u', core_arithmetic_eq_lem_20322, by rw [← mul_assoc _ v h, ← f, ← e]; simp only [mul_assoc, core_arithmetic_eq_lem_23628, mul_one], c⟩
theorem MatrixLinearNs2206.linear_recurrence_exists_lem_6 {y : IsPolynomialRingsEqPred490 n k} (hy : Module.End.IsSemisimple (toLin' (ad H.L k y))) : ∃ g ∈ G H ⊤ (⊤ : Subring k), g *ᵥ y ∈ submoduleDef_222 H k {0} := by
  obtain ⟨g, g1, g2⟩ := γ.core_arithmetic_exists_lem_336 δ polynomial_rings_eq_lem_3886 y
  obtain ⟨p, p1, p2⟩ := matrix_linear_exists_lem_1362 (MatrixLinearNs2.core_arithmetic_eq_lem_14434 γ.submodule_eq_lem_354) g2
  obtain ⟨d, hd, d0⟩ : ∃ d, ad H.L k p = diagonal d ∧ ∀ a, H.wt a = 0 → d a = 0 :=
    let ⟨t, ht⟩ := γ.submodule_eq_lem_354.sum_exists_lem_214 p1; ⟨_, ht, fun a e => by simp [e, dotProduct]⟩
  obtain ⟨u, u1, z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, e⟩ := γ.core_arithmetic_exists_lem_344 (Λ := ⊤) (ρ := 1) hd p1 fun a f => p2 a fun b => f ⟨trivial, b⟩
  have s1 := mul_mem (matrix_linear_le_lem_2096 u1) g1
  rw [mulVec_mulVec] at e
  generalize u * g = s at s1 e
  obtain ⟨s', -, s2, witt_subspace_eq_lem_2272⟩ := γ.matrix_linear_exists_lem_162 s1
  have m := (γ.matrix_linear_le_lem_1216 s1).1
  obtain ⟨h, d', hd', h0, d1, -⟩ := γ.matrixDef_8
  have linear_recurrence_eq_lem_476 : ∀ {v}, (∀ a, d a ≠ 0 → v a = 0) → ad H.L k p *ᵥ v = 0 := fun a => funext fun b => by
    rw [hd, mulVec_diagonal]; exact mul_eq_zero.2 ((em _).imp_right (a b))
  have cm := matrix_linear_eq_lem_4996 (L := H.L) p z
  rw [linear_recurrence_eq_lem_476 fun a b => matrix_linear_ne_zero_lem_38 a b.isUnit, sum_eq_zero_lem_176, eq_comm, sub_eq_zero] at cm
  have : ∀ i : ℕ, ad H.L k p *ᵥ ad H.L k z ^ i *ᵥ h = 0 ∧ s *ᵥ ad H.L k y ^ i *ᵥ s' *ᵥ h = ad H.L k z ^ i *ᵥ h := fun i => by
    induction i with
    | zero => exact ⟨by rw [pow_zero, one_mulVec]; exact linear_recurrence_eq_lem_476 fun a b => h0 a (mt (d0 a) b), by simp [s2]⟩
    | succ i ih =>
      simp only [pow_succ', ← mulVec_mulVec]
      exact ⟨by rw [mulVec_mulVec, cm, ← mulVec_mulVec, ih.1, mulVec_zero], by rw [m.matrix_linear_le_of_matrix_lem_2, e, ih.2, matrix_linear_eq_lem_7480, add_mulVec, ih.1, zero_add]⟩
  obtain ⟨i, hi⟩ := matrix_linear_mem_lem_1460 (ρ := 1) (submodule_eq_zero_lem_20 fun a b => matrix_linear_mem_lem_1776 a fun c => b c.2)
  have q := Module.End.mem_eigenspace_iff.1 ((hy.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace 0).le
    ((Module.End.mem_maxGenEigenspace _ 0 (s' *ᵥ h)).2 ⟨i, by
      rw [zero_smul, sub_zero, ← toLin'_pow, toLin'_apply, ← one_mulVec (_ *ᵥ _), ← witt_subspace_eq_lem_2272, ← mulVec_mulVec, (this i).2, hi, zero_mulVec, mulVec_zero]⟩))
  have q' := (this 1).2
  rw [pow_one, pow_one, ← toLin'_apply (ad H.L k y), q, zero_smul, mulVec_zero, matrix_eq_lem_1910, hd', zero_eq_neg] at q'
  exact ⟨s, s1, e ▸ add_mem p1 fun a b => (d1 a b).mul_right_eq_zero.1 ((mulVec_diagonal _ _ a).symm.trans (congrFun q' a))⟩
omit γ δ polynomial_rings_eq_lem_3886
theorem artin_galois_eq_of_separable_lem (reg : LinIndepAbsStruct) : CoreArithmeticNs3092 := fun n l H σ => by
  obtain ⟨c, c0, hc⟩ := core_arithmetic_exists_lem_1024 reg σ
  refine ⟨c, c0, fun Λ k _ _ ok => ?_⟩
  obtain ⟨γ, δ, polynomial_rings_eq_lem_3886⟩ := hc c le_rfl k ok.unit'
  exact ⟨fun g => γ.core_arithmetic_exists_lem_154 δ (polynomial_rings_eq_lem_3886 Λ), fun y h => matrix_linear_eq_lem_10742 γ.two ▸ γ.linear_recurrence_exists_lem_6 δ (polynomial_rings_eq_lem_3886 Λ) h,
    fun t a t' b h c e => (γ.core_arithmetic_exists_lem_248 δ a b c e).imp fun s f => ⟨γ.core_arithmetic_mem_lem_774 f.1, f.2⟩⟩

end PureShimura.MatrixLinearNs1452
