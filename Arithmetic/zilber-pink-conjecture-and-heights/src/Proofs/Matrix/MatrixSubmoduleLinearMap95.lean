import Proofs.Matrix.MatrixDetRingHom32
import Proofs.MvPolynomial.MvpolyPolyMatrix216
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation3
import Proofs.MvPolynomial.MvpolyMatrixRingHom16

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_3000.Q
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157
open aux_sym_6671.aux_sym_2902.AuxStruct26 (aux_eq_lem_7136 aux_lem_3805)
open aux_sym_6671.aux_sym_2902 (aux_sym_9930 aux_sym_3395 eq_of_ring_hom_lem_405 aux_sym_6933 aux_lem_4726 aux_lem_30736 aux_sym_6724 aux_sym_9260 auxDef_13783 aux_lem_419 aux_sym_10111)
open aux_sym_6671.AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_10349 AuxNs104 aux_sym_6058 aux_decl_38 aux_sym_79 aux_sym_326 auxDef_501 auxDef_8790 aux_sym_5458)
variable {D : AuxStruct54} {p d M N j n : ℕ} {v : aux_sym_360 p} {V : ValuationSubring ℂ}

section
variable {P Q : ℕ → ValuationSubring ℂ → Prop} {R R' : ∀ p, aux_sym_360 p → Prop}
theorem of_prime_lem_133 (h : aux_sym_3372 P) (k : ∀ p V, p.Prime → V.valuation p < 1 → P p V → Q p V) : aux_sym_3372 Q :=
  h.imp fun _ a => ⟨a.1, fun p b c V d => k p V b d (a.2 p b c V d)⟩
theorem aux_lem_24926 (h : aux_sym_3372 P) : aux_sym_1633 fun p v => P p v.V := of_prime_lem_133 h fun _ _ _ _ a _ => a
theorem of_prime_lem_76 (h : aux_sym_1633 R) (k : ∀ p v, p.Prime → R p v → R' p v) : aux_sym_1633 R' := of_prime_lem_133 h fun p _ a _ b l => k p _ a (b l)
theorem aux_lem_22987 (h : aux_sym_1633 R) (k : aux_sym_1633 R') : aux_sym_1633 fun p v => R p v ∧ R' p v := let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l t => ⟨b p i (mt (·.mul_right N) j) V l t, d p i (mt (·.mul_left M) j) V l t⟩⟩
theorem aux_lem_13018 {ι : Type} [Finite ι] {R : ι → ∀ p, aux_sym_360 p → Prop} (h : ∀ i, aux_sym_1633 (R i)) : aux_sym_1633 fun p v => ∀ i, R i p v := by
  haveI := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l t i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l t⟩
theorem coprime_lem_3 (h : 0 < N) : aux_sym_1633 fun p _ => N.Coprime p := ⟨N, h, fun _ a b _ _ _ => ((Nat.Prime.coprime_iff_not_dvd a).2 b).symm⟩
theorem eq_of_prime_coprime_lem_2 (hp : p.Prime) (h : N.Coprime p) : v.V.valuation N = 1 :=
  aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_eq_lem_14526 v.V v.lt hp ((Nat.Prime.coprime_iff_not_dvd hp).1 h.symm)
theorem aux_mem_lem_838 {c : ℂ} (h : IsAlgebraic ℚ c) : aux_sym_1633 fun _ v => c ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine of_prime_lem_76 (coprime_lem_3 (Int.natAbs_pos.2 d0)) fun p v a b => ?_
  have := (v.V.valuation_le_one_iff _).2 (aux_sym_9078.aux_sym_6397.aux_lem_19358 v.V (i.smul d.sign))
  rwa [smul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, map_mul, Int.cast_natCast, eq_of_prime_coprime_lem_2 a b, one_mul,
    v.V.valuation_le_one_iff] at this
theorem aux_lem_19645 (h : aux_sym_1633 R) : aux_sym_298 R := ⟨⊥, inferInstance, of_prime_lem_76 h fun _ _ _ a _ => a⟩
theorem of_prime_lem_42 (h : aux_sym_298 R) (k : ∀ p v, p.Prime → R p v → R' p v) : aux_sym_298 R' :=
  h.imp fun _ a => ⟨a.1, of_prime_lem_76 a.2 fun p v b c s => k p v b (c s)⟩
theorem aux_lem_18178 (h : aux_sym_298 R) (k : aux_sym_298 R') : aux_sym_298 fun p v => R p v ∧ R' p v := by
  obtain ⟨K, _, a⟩ := h
  obtain ⟨L, _, b⟩ := k
  exact ⟨K ⊔ L, inferInstance, of_prime_lem_76 (aux_lem_22987 a b) fun p v _ c s =>
    ⟨c.1 fun x t => s x (le_sup_left (b := L) t), c.2 fun x t => s x (le_sup_right (a := K) t)⟩⟩
theorem aux_lem_12906 (K : aux_sym_6424) [f : FiniteDimensional ℚ K] : aux_sym_298 fun p v => AuxNs4126 K v.V p := ⟨K, f, 1, one_pos, fun _ _ _ _ _ _ s => s⟩
end

section
variable {l : ℕ} {α β γ : aux_sym_5046 n ℚ} {A B : aux_sym_5046 n ℤ}
def aux_sym_4191 (l : ℕ) (α : aux_sym_5046 n ℚ) : Prop := ∃ (k : ℕ) (A : aux_sym_5046 n ℤ), aux_sym_3395 A = (l : ℚ) ^ k • α
theorem aux_lem_8752 (A : aux_sym_5046 n ℤ) : aux_sym_4191 l (aux_sym_3395 A) := ⟨0, A, by simp⟩
theorem aux_lem_11784 {α : aux_sym_5046 D.n ℚ} (h : aux_sym_10430 D D (l ^ j) α) : aux_sym_4191 l α := ⟨j, by simpa using aux_lem_9608 h⟩
theorem aux_lem_25646 : Eqv l M α α := ⟨0, 0, by simp⟩
theorem aux_lem_5075 (h : Eqv l M α β) : Eqv l M β α := let ⟨k, A, e⟩ := h
  ⟨k, -A, by rw [← neg_sub, smul_neg, e, ← smul_neg]; exact congrArg _ (Matrix.map_neg _ Int.cast_neg A).symm⟩
theorem aux_lem_4045 (h : Eqv l M α β) (h' : Eqv l M β γ) : Eqv l M α γ := let ⟨k, A, e⟩ := h; let ⟨k', B, e'⟩ := h'
  ⟨k + k', (l : ℤ) ^ k' • A + (l : ℤ) ^ k • B, Matrix.ext fun i j => by
    have a := congrFun₂ e i j
    have b := congrFun₂ e' i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, map_apply, smul_eq_mul] at a b ⊢
    push_cast
    linear_combination l ^ k' * a + l ^ k * b⟩
theorem aux_lem_22056 {δ δ' : aux_sym_5046 n ℚ} (a : aux_sym_4191 l δ) (b : aux_sym_4191 l δ') (h : Eqv l M α β) : Eqv l M (δ * α * δ') (δ * β * δ') :=
  let ⟨k, A, e⟩ := h; let ⟨i, B, f⟩ := a; let ⟨i', B', f'⟩ := b
  ⟨i + k + i', B * A * B', by
    change _ = (M : ℚ) • aux_sym_3395 _
    rw [aux_eq_lem_7136, aux_eq_lem_7136, ← smul_mul_assoc, ← mul_smul_comm, show (M : ℚ) • aux_sym_3395 A = _ from e.symm, f, f', smul_mul_smul_comm,
      smul_mul_smul_comm, pow_add, pow_add, mul_sub, sub_mul]⟩
theorem aux_sym_1308 : aux_sym_3395 (1 : aux_sym_5046 n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem aux_lem_1844 {δ : aux_sym_5046 n ℚ} (a : aux_sym_4191 l δ) (h : Eqv l M α β) : Eqv l M (δ * α) (δ * β) := by
  simpa only [aux_sym_1308, mul_one] using aux_lem_22056 a (aux_lem_8752 1) h
theorem aux_lem_25132 {δ : aux_sym_5046 n ℚ} (a : aux_sym_4191 l δ) (h : Eqv l M α β) : Eqv l M (α * δ) (β * δ) := by
  simpa only [aux_sym_1308, one_mul] using aux_lem_22056 (aux_lem_8752 1) a h
theorem aux_lem_7013 (c : M ∣ N) (h : Eqv l N α β) : Eqv l M α β := let ⟨k, A, e⟩ := h; let ⟨c, f⟩ := c
  ⟨k, (c : ℤ) • A, e.trans (Matrix.ext fun i j => by
    simp only [f, aux_sym_7836.aux_sym_3395, map_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc])⟩
theorem aux_lem_24915 (h : aux_sym_2711 M A B) : ∃ W, aux_sym_3395 A - aux_sym_3395 B = (M : ℚ) • aux_sym_3395 W := by
  choose w e using h
  exact ⟨of w, Matrix.ext fun i j => by simpa using congrArg (Int.cast : ℤ → ℚ) (e i j)⟩
theorem aux_lem_14416 (h : aux_sym_2711 M A B) : Eqv l M (aux_sym_3395 A) (aux_sym_3395 B) := let ⟨W, e⟩ := aux_lem_24915 h; ⟨0, W, by rw [pow_zero, one_smul]; exact e⟩
theorem of_coprime_lem_14 (c : M.Coprime l) (h : Eqv l M (aux_sym_3395 A) (aux_sym_3395 B)) : aux_sym_2711 M A B := fun i j => let ⟨k, W, e⟩ := h
  (Nat.isCoprime_iff_coprime.2 (c.pow_right k)).dvd_of_dvd_mul_left ⟨W i j, Int.cast_injective (α := ℚ) (by simpa using congrFun₂ e i j)⟩
end

def aux_sym_7961 (V : ValuationSubring ℂ) (n : ℕ) : Subring (aux_sym_5046 n ℂ) := V.subtype.mapMatrix.range
theorem iff_of_complex_lem_75 {A : aux_sym_5046 n ℂ} : A ∈ aux_sym_7961 V n ↔ ∀ i j, A i j ∈ V :=
  ⟨fun ⟨B, e⟩ i j => e ▸ (B i j).2, fun h => ⟨of fun i j => ⟨_, h i j⟩, rfl⟩⟩
theorem aux_mem_lem_2054 (A : aux_sym_5046 n ℤ) : aux_decl_38 (aux_sym_3395 A) ∈ aux_sym_7961 V n := iff_of_complex_lem_75.2 fun i j => by simp
theorem aux_eq_lem_12289 (A B : aux_sym_5046 n ℚ) : aux_decl_38 (A * B) = aux_decl_38 A * aux_decl_38 B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem aux_eq_lem_10887 (A B : aux_sym_5046 n ℚ) : aux_decl_38 (A - B) = aux_decl_38 A - aux_decl_38 B := map_sub (Rat.castHom ℂ).mapMatrix A B
theorem aux_eq_lem_8533 : aux_decl_38 (1 : aux_sym_5046 n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem aux_eq_lem_5473 (c : ℕ) (A : aux_sym_5046 n ℚ) : aux_decl_38 ((c : ℚ) • A) = (c : ℂ) • aux_decl_38 A := Matrix.ext fun i j => by simp
theorem mem_of_prime_coprime_lem_2 {α : aux_sym_5046 D.n ℚ} (hp : p.Prime) (c : d.Coprime p) (h : aux_sym_10430 D D d α) : aux_decl_38 α ∈ aux_sym_7961 v.V D.n := iff_of_complex_lem_75.2 fun i j => by
  obtain ⟨A, e⟩ := aux_lem_9608 h
  have := (v.V.valuation_le_one_iff _).2 (iff_of_complex_lem_75.1 (aux_mem_lem_2054 A) i j)
  rwa [e, aux_eq_lem_5473, Matrix.smul_apply, smul_eq_mul, map_mul, eq_of_prime_coprime_lem_2 hp c, one_mul, v.V.valuation_le_one_iff] at this
def aux_sym_9049 (v : aux_sym_360 p) (j : ℕ) (A : aux_sym_5046 n ℂ) : Prop := ∃ W ∈ aux_sym_7961 v.V n, A = (p : ℂ) ^ j • W
section
variable {A B : aux_sym_5046 n ℂ}
theorem aux_sym_9049.add (h : aux_sym_9049 v j A) (k : aux_sym_9049 v j B) : aux_sym_9049 v j (A + B) :=
  let ⟨_, a, e⟩ := h; let ⟨_, b, f⟩ := k; ⟨_, add_mem a b, by rw [e, f, smul_add]⟩
theorem aux_sym_9049.aux_sym_73 (h : aux_sym_9049 v j A) (k : B ∈ aux_sym_7961 v.V n) : aux_sym_9049 v j (B * A) := let ⟨_, a, e⟩ := h; ⟨_, mul_mem k a, by rw [e, mul_smul_comm]⟩
theorem aux_sym_9049.r (h : aux_sym_9049 v j A) (k : B ∈ aux_sym_7961 v.V n) : aux_sym_9049 v j (A * B) := let ⟨_, a, e⟩ := h; ⟨_, mul_mem a k, by rw [e, smul_mul_assoc]⟩
theorem aux_sym_9049.aux_sym_191 (h : aux_sym_9049 v j A) : aux_sym_9049 v j (-A) := by simpa using h.aux_sym_73 (neg_mem (one_mem _))
theorem aux_sym_9049.aux_decl_157 (h : aux_sym_9049 v j A) (e : B = A) : aux_sym_9049 v j B := e ▸ h
theorem complex_lem_170 : aux_sym_9049 v j (0 : aux_sym_5046 n ℂ) := ⟨0, zero_mem _, by simp⟩
theorem aux_sym_5671 {A B : aux_sym_5046 n ℤ} (h : aux_sym_2711 (p ^ j) A B) : aux_sym_9049 v j (aux_decl_38 (aux_sym_3395 A) - aux_decl_38 (aux_sym_3395 B)) := let ⟨W, e⟩ := aux_lem_24915 h
  ⟨_, aux_mem_lem_2054 W, by rw [← aux_eq_lem_10887, e, aux_eq_lem_5473, Nat.cast_pow]⟩
end
def auxDef_8242 (D : AuxStruct54) (x : aux_sym_3583 D.n ℂ) : Prop := ∀ y ∈ D.X, D.aux_sym_905 y *ᵥ x = 0
structure aux_sym_1158 (D : AuxStruct54) (E : aux_sym_5046 D.n ℂ) : Prop where
  kl : ∀ x, auxDef_8242 D x ↔ E *ᵥ x = x
  sq : E * E = E
  hk : ∀ d α, aux_sym_10430 D D d α → aux_decl_38 α * E = E * aux_decl_38 α
def aux_sym_10993 (v : aux_sym_360 p) (E : aux_sym_5046 D.n ℂ) : Prop := E ∈ aux_sym_7961 v.V D.n ∧ ∀ (C : D.AuxNs171) σ y y' u j N, C.AuxNs1714 σ y y' u → 0 < N → p ^ j ∣ N →
  aux_sym_9049 v j (aux_decl_38 (aux_sym_3395 (u N)) * E - E * aux_decl_38 (aux_sym_3395 (u N)))
theorem aux_lem_29620 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {g : aux_sym_5046 D.n R} (h : aux_sym_10576 D.L g) : aux_sym_10576 D.L (g.map f) :=
  LinearMap.congr_fun ((Pi.basisFun S _).ext (f₁ := LinearMap.mulLeft S (g.map f) ∘ₗ aux_sym_5248 D.L S)
    (f₂ := LinearMap.mulRight S (g.map f) ∘ₗ aux_sym_5248 D.L S ∘ₗ (g.map f).mulVecLin) fun i => by
      have := congrArg (·.map f) (h (Pi.single i 1))
      have e : f ∘ Pi.single i 1 = Pi.single i 1 := funext fun s => by simp [Pi.single_apply, apply_ite f]
      have e' : f ∘ (g *ᵥ Pi.single i 1) = g.map f *ᵥ Pi.single i 1 := funext fun s => by simp
      simp only [Matrix.map_mul, eq_of_ring_hom_lem_405, e, e'] at this
      rw [Pi.basisFun_apply]; exact this)
theorem aux_sym_1184 {ι : Type} [Finite ι] (x : ι → ℂ) (al : ∀ s, IsAlgebraic ℚ (x s)) : ∃ (k : ℕ) (b : Fin k → ℂ) (φ : Fin k → ℂ →ₗ[ℚ] ℚ),
    (∀ i, IsAlgebraic ℚ (b i)) ∧ ∀ s, x s = ∑ i, b i * φ i (x s) := by
  obtain ⟨W, f, m, l⟩ : ∃ W : Submodule ℚ ℂ, FiniteDimensional ℚ W ∧ (∀ s, x s ∈ W) ∧ ∀ y ∈ W, IsIntegral ℚ y :=
    ⟨.span ℚ (Set.range x), .span_of_finite ℚ (Set.finite_range _), fun s => Submodule.subset_span ⟨s, rfl⟩, fun y h => by
      induction h using Submodule.span_induction with
      | mem _ h => obtain ⟨s, rfl⟩ := h; exact (al s).isIntegral
      | zero => exact isIntegral_zero
      | add _ _ _ _ a b => exact a.add b
      | smul c _ _ a => exact a.smul c⟩
  have b := Module.finBasis ℚ W
  choose φ hφ using fun i => (b.coord i).exists_extend
  refine ⟨_, fun i => b i, φ, fun i => (l _ (b i).2).isAlgebraic, fun s =>
    (congrArg W.subtype (b.sum_repr ⟨x s, m s⟩)).symm.trans ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Rat.smul_def, mul_comm, show φ i (x s) = b.repr ⟨x s, m s⟩ i from LinearMap.congr_fun (hφ i) ⟨x s, m s⟩]
  rfl
theorem aux_decl_456 {e : aux_sym_5046 D.n ℂ} (al : ∀ i j, IsAlgebraic ℚ (e i j)) (aux_sym_10896 : ∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) :
    ∃ (k : ℕ) (a : Fin k → ℂ) (Z : Fin k → aux_sym_5046 D.n ℤ), (∀ i, IsAlgebraic ℚ (a i)) ∧
      (∀ i x, Z i * ad D.L ℤ x = ad D.L ℤ x * Z i) ∧ e = ∑ i, a i • aux_decl_38 (aux_sym_3395 (Z i)) := by
  obtain ⟨k, b, φ, aux_sym_1303, hb⟩ := aux_sym_1184 (fun i : Fin D.n × Fin D.n => e i.1 i.2) fun i => al i.1 i.2
  choose d Z _ d0 aux_sym_5944 _ using fun i => aux_sym_2902.aux_lt_lem_165 (e.map (φ i)) (e.map (φ i))
  refine ⟨k, fun i => b i / d i, Z, fun i => mem_algebraicClosure_iff.1 (div_mem (mem_algebraicClosure_iff.2 (aux_sym_1303 i)) (natCast_mem _ _)),
    fun i x => aux_lem_3805 ?_, Matrix.ext fun s t => (hb (s, t)).trans ?_⟩
  · have c := aux_sym_10896 fun i => x i
    rw [show ad D.L ℂ (fun i => x i) = (ad D.L ℤ x).map Int.cast from (eq_of_ring_hom_lem_405 D.L (Int.castRingHom ℂ) x).symm] at c
    generalize ad D.L ℤ x = A at c ⊢
    rw [aux_eq_lem_7136, aux_eq_lem_7136, aux_sym_5944, smul_mul_assoc, mul_smul_comm]
    refine congrArg (_ • ·) (Matrix.ext fun s t => ?_)
    have u : ∀ (z : ℤ) y, φ i (z * y) = z * φ i y := fun z y => by rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
    have := congrArg (φ i) (congrFun₂ c s t)
    simp only [Matrix.mul_apply, map_apply, map_sum, mul_comm (e s _), u] at this
    simpa only [Matrix.mul_apply, map_apply, mul_comm (φ i (e s _))] using this
  · rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aux_sym_5944, aux_eq_lem_5473, smul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (d0 i).ne')]
    rfl
theorem aux_sym_3763 (aux_sym_2 : aux_sym_2962.aux_sym_6966) (e2 : aux_sym_2962.complexEventuallyNhdsDef_17) (aux_sym_3795 : aux_sym_2902.auxDef_306) (D : AuxStruct54) : ∃ E, aux_sym_1158 D E ∧ aux_sym_1633 fun _ v => aux_sym_10993 v E := by
  obtain ⟨e, aux_sym_1889, al, cm, -⟩ := aux_sym_2 D
  obtain ⟨sq, aux_sym_10896, -⟩ := e2 D e aux_sym_1889
  let r := Complex.ofRealHom.mapMatrix (m := Fin D.n)
  have aux_sym_4538 : ∀ y, r e *ᵥ aux_sym_135 y = aux_sym_135 (e *ᵥ y) := fun y => funext fun i => (Complex.ofRealHom.map_mulVec e y i).symm
  replace aux_sym_10896 : ∀ x, r e * ad D.L ℂ x = ad D.L ℂ (r e *ᵥ x) ∧ ad D.L ℂ x * r e = ad D.L ℂ (r e *ᵥ x) := aux_sym_10896
  obtain ⟨k, a, Z, a1, aux_sym_7014, aux_sym_619⟩ := aux_decl_456 (e := r e) (fun i j => (al i j).algHom (Complex.ofRealAm.restrictScalars ℚ))
    fun x => (aux_sym_10896 x).1.trans (aux_sym_10896 x).2.symm
  refine ⟨1 - r e, ⟨fun x => ?_, by rw [sub_mul, one_mul, mul_sub, mul_one, ← map_mul, sq, sub_self, sub_zero], fun d α h => ?_⟩,
    of_prime_lem_76 (aux_lem_13018 fun i => aux_mem_lem_838 (a1 i)) fun p v _ h => ⟨sub_mem (one_mem _) (by
      rw [aux_sym_619]; exact sum_mem fun i _ => iff_of_complex_lem_75.2 fun s t => mul_mem (h i) (iff_of_complex_lem_75.1 (aux_mem_lem_2054 _) s t)), fun C σ y y' u j N m aux_sym_3759 c => ?_⟩⟩
  · rw [sub_mulVec, one_mulVec, sub_eq_self]
    refine ⟨fun h => aux_eq_zero_lem_300 D.mem (Matrix.ext_of_mulVec_single fun i => ?_), fun h y t => by
      rw [AuxStruct54.aux_sym_905, ← aux_sym_1889.1 y t, ← aux_sym_4538, ← (aux_sym_10896 _).2, ← mulVec_mulVec, h, mulVec_zero]⟩
    rw [← (aux_sym_10896 x).2, ← mulVec_mulVec, show (Pi.single i 1 : aux_sym_3583 D.n ℂ) = aux_sym_135 (Pi.single i 1) from
      funext fun s => by simp [aux_sym_135, Pi.single_apply, apply_ite], aux_sym_4538, zero_mulVec]
    refine Submodule.span_induction (p := fun w _ => ad D.L ℂ x *ᵥ aux_sym_135 w = 0) (fun y t => by rw [aux_eq_lem_10312, neg_eq_zero]; exact h y t)
      (by rw [show aux_sym_135 0 = 0 from funext fun _ => Complex.ofReal_zero, mulVec_zero]) (fun w w' _ _ a b => by
        rw [show aux_sym_135 (w + w') = aux_sym_135 w + aux_sym_135 w' from funext fun _ => Complex.ofReal_add _ _, mulVec_add, a, b, add_zero]) (fun c w _ a => by
        rw [show aux_sym_135 (c • w) = (c : ℂ) • aux_sym_135 w from funext fun _ => Complex.ofReal_mul _ _, mulVec_smul, a, smul_zero]) (aux_sym_1889.2 _).1
  · obtain ⟨β, -, -, b⟩ := aux_eq_lem_13270 h
    have := congrArg r (cm (aux_sym_4062 α) ⟨⟨isUnit_det_of_right_inverse ((aux_eq_lem_15563 α β).symm.trans (by rw [b]; exact aux_eq_lem_4667)),
      aux_lem_29620 (Rat.castHom ℝ) h.2.1.1⟩, h.2.1.2⟩)
    rw [map_mul, map_mul, show r (aux_sym_4062 α) = aux_decl_38 α from Matrix.ext fun i j => Complex.ofReal_ratCast _] at this
    rw [mul_sub, sub_mul, this, mul_one, one_mul]
  · rw [mul_sub, sub_mul, mul_one, one_mul, sub_sub_sub_cancel_left, aux_sym_619, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_induction _ (aux_sym_9049 v j) (fun _ _ => aux_sym_9049.add) complex_lem_170 fun i _ => ((aux_sym_5671 (aux_sym_9260 c (aux_lem_4726
      (aux_sym_3795 D C σ y y' u m _ (aux_sym_7014 i) N aux_sym_3759)))).aux_sym_73 (B := a i • 1) (iff_of_complex_lem_75.2 fun s t => mul_mem (h i) (iff_of_complex_lem_75.1 (one_mem _) s t))).aux_decl_157 ?_
    rw [aux_eq_lem_7136, aux_eq_lem_7136, aux_eq_lem_12289, aux_eq_lem_12289, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, one_mul, smul_sub]
variable {E : aux_sym_5046 D.n ℂ} (P : aux_sym_1158 D E) (i : aux_sym_10993 v E) {α β γ : aux_sym_5046 D.n ℚ} {A B U : aux_sym_5046 D.n ℤ}
include P i
theorem aux_sym_8342 : aux_sym_10349 v D j α β ↔ aux_sym_9049 v j ((aux_decl_38 α - aux_decl_38 β) * E) := by
  rw [← aux_eq_lem_10887]
  refine ⟨fun h => ?_, fun ⟨W, a, e⟩ x b c s => ⟨(W *ᵥ x) s, show ∑ t, W s t * x t ∈ v.V from sum_mem fun t _ => mul_mem (iff_of_complex_lem_75.1 a s t) (b t), by
    rw [← congrArg (_ *ᵥ ·) ((P.kl x).1 c), mulVec_mulVec, e, smul_mulVec]; rfl⟩⟩
  choose w a b using fun t => h (E · t) (fun s => iff_of_complex_lem_75.1 i.1 s t) ((P.kl _).2 (funext fun s => congrFun₂ P.sq s t))
  exact ⟨of fun s t => w t s, iff_of_complex_lem_75.2 fun s t => a t s, Matrix.ext fun s t => b t s⟩
theorem aux_lem_13730 (h : aux_sym_9214 v N j α β) : aux_sym_9214 v N j β α :=
  ⟨aux_lem_5075 h.1, (aux_sym_8342 P i).2 (((aux_sym_8342 P i).1 h.2).aux_sym_191.aux_decl_157 (by noncomm_ring))⟩
theorem aux_lem_31853 (h : aux_sym_9214 v N j α β) (k : aux_sym_9214 v N j β γ) : aux_sym_9214 v N j α γ :=
  ⟨aux_lem_4045 h.1 k.1, (aux_sym_8342 P i).2 ((((aux_sym_8342 P i).1 h.2).add ((aux_sym_8342 P i).1 k.2)).aux_decl_157 (by noncomm_ring))⟩
theorem aux_lem_16427 (h : aux_sym_2711 (N * p ^ j) A B) : aux_sym_9214 v N j (aux_sym_3395 A) (aux_sym_3395 B) :=
  ⟨aux_lem_14416 (aux_sym_9260 (Dvd.intro _ rfl) h), (aux_sym_8342 P i).2 ((aux_sym_5671 (aux_sym_9260 (Dvd.intro_left _ rfl) h)).r i.1)⟩
theorem aux_lem_11856 (U : aux_sym_5046 D.n ℤ) (h : aux_sym_9214 v N j α β) : aux_sym_9214 v N j (aux_sym_3395 U * α) (aux_sym_3395 U * β) :=
  ⟨aux_lem_1844 (aux_lem_8752 U) h.1, (aux_sym_8342 P i).2 ((((aux_sym_8342 P i).1 h.2).aux_sym_73 (aux_mem_lem_2054 U)).aux_decl_157 (by rw [aux_eq_lem_12289, aux_eq_lem_12289]; noncomm_ring))⟩
theorem aux_lem_33238 (g : aux_sym_5527 D.n) (k : g ∈ D.aux_sym_5807 M) (h : aux_sym_9214 v N j α β) : aux_sym_9214 v N j (α * aux_sym_3395 g.1) (β * aux_sym_3395 g.1) :=
  ⟨aux_lem_25132 (aux_lem_8752 _) h.1, (aux_sym_8342 P i).2 ((((aux_sym_8342 P i).1 h.2).r (aux_mem_lem_2054 g.1)).aux_decl_157 (by
    rw [aux_eq_lem_12289, aux_eq_lem_12289, ← sub_mul, mul_assoc, P.hk _ _ (aux_exists_lem_302 k).choose_spec, mul_assoc]))⟩
theorem aux_lem_8042 (c : aux_sym_9049 v j (aux_decl_38 (aux_sym_3395 U) * E - E * aux_decl_38 (aux_sym_3395 U))) (h : aux_sym_9214 v N j (aux_sym_3395 A) (aux_sym_3395 B)) : aux_sym_9214 v N j (aux_sym_3395 (A * U)) (aux_sym_3395 (B * U)) := by
  rw [aux_eq_lem_7136, aux_eq_lem_7136]
  exact ⟨aux_lem_25132 (aux_lem_8752 _) h.1, (aux_sym_8342 P i).2 (((((aux_sym_8342 P i).1 h.2).r (aux_mem_lem_2054 U)).add (c.aux_sym_73 (sub_mem (aux_mem_lem_2054 A) (aux_mem_lem_2054 B)))).aux_decl_157 (by
    rw [aux_eq_lem_12289, aux_eq_lem_12289]; noncomm_ring))⟩
theorem aux_sym_1396 : aux_sym_10349 v D 0 (aux_sym_3395 A) (aux_sym_3395 B) := (aux_sym_8342 P i).2 ⟨_, mul_mem (sub_mem (aux_mem_lem_2054 A) (aux_mem_lem_2054 B)) i.1, by simp⟩
omit P i
theorem aux_lem_7987 (c : M ∣ N) (h : aux_sym_9214 v N j α β) : aux_sym_9214 v M j α β := ⟨aux_lem_7013 c h.1, h.2⟩
theorem aux_lem_24451 {g : aux_sym_5527 D.n} (h : g ∈ aux_sym_326 v D N j) : aux_sym_9214 v N j (aux_sym_3395 g.1) (aux_sym_3395 1) := ⟨aux_lem_14416 (aux_sym_8451 h.1), aux_sym_1308 (n := D.n) ▸ h.2⟩
theorem mem_of_coprime_lem_9 {g : aux_sym_5527 D.n} (c : N.Coprime p) (k : g ∈ D.aux_sym_5807 M) (h : aux_sym_9214 v N j (aux_sym_3395 g.1) (aux_sym_3395 1)) : g ∈ aux_sym_326 v D N j :=
  ⟨aux_lem_26490 k (of_coprime_lem_14 c h.1), aux_sym_1308 (n := D.n) ▸ h.2⟩

end aux_sym_6671.aux_sym_3000.Q
