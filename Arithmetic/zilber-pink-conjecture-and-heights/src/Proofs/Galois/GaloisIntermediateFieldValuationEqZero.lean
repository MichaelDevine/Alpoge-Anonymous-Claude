import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEqZero7
import Proofs.Matrix.MatrixDetSubmodule19

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.AuxNs2578
open Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_2902.PolyMatrixNs23 Filter
open MvPolynomial (aeval X C)

theorem aux_decl_209 (aux_sym_1524 : aux_sym_9078.F.auxDef_11238) {ι : Type} [Fintype ι] {c : ι → ℂ} (a : ∀ i, IsIntegral ℚ (c i)) (φ : ℂ →ₗ[ℚ] ℚ) {l : ι → ℂ}
    (h : ∀ σ : ℂ ≃+* ℂ, l ⬝ᵥ (σ ∘ c) = 0) : l ⬝ᵥ (fun i => φ (c i)) = 0 := by
  obtain ⟨f, hf⟩ : ∃ f : Polynomial ℚ, ∀ i, c i ∈ f.rootSet ℂ := ⟨∏ i, minpoly ℚ (c i), fun i =>
    (Polynomial.mem_rootSet_of_ne (Finset.prod_ne_zero_iff.2 fun i _ => minpoly.ne_zero (a i))).2 (by
      rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (minpoly.aeval _ _))⟩
  have := IntermediateField.adjoin_rootSet_isSplittingField (L := ℂ) (p := f) (IsAlgClosed.splits _)
  replace hf := fun i => IntermediateField.subset_adjoin ℚ _ (hf i)
  generalize IntermediateField.adjoin ℚ (f.rootSet ℂ) = K at this hf
  have := Polynomial.IsSplittingField.finiteDimensional K f
  have := Normal.of_isSplittingField (E := K) f
  have : IsGalois ℚ K := {}
  choose s hs using fun τ : K ≃ₐ[ℚ] K => (aux_sym_1524 K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1
    ((algebraMap K ℂ).comp (τ : K →+* K))
  obtain ⟨b, hb⟩ := ((Algebra.traceForm ℚ K).toDual (traceForm_nondegenerate ℚ K)).surjective (φ ∘ₗ K.val.toLinearMap)
  rw [show (fun i => (φ (c i) : ℂ)) = ∑ τ : K ≃ₐ[ℚ] K, (τ b : ℂ) • (s τ ∘ c) from funext fun i => by
    have := congrArg (algebraMap K ℂ) (trace_eq_sum_automorphisms (K := ℚ) (b * ⟨c i, hf i⟩))
    rw [show Algebra.trace ℚ K (b * ⟨c i, hf i⟩) = φ (c i) from LinearMap.congr_fun hb ⟨c i, hf i⟩, map_sum] at this
    rw [Finset.sum_apply]
    exact ((map_ratCast _ _).symm.trans this).trans (Finset.sum_congr rfl fun τ _ => by
      rw [map_mul, map_mul]; exact congrArg _ (hs τ ⟨c i, hf i⟩).symm), dotProduct_sum]
  exact Finset.sum_eq_zero fun τ _ => by rw [dotProduct_smul, h, smul_zero]

abbrev aux_sym_4014 := algebraicClosure ℚ ℂ
abbrev aux_sym_529 (R : Type) [CommRing R] {n : ℕ} (a : aux_sym_3583 n ℤ) : aux_sym_3583 n R := fun i => a i
theorem aux_lem_28347 {Ω τ : Type} [Finite τ] (𝓛 : Filter Ω) (O : Ω → ValuationSubring ℂ) (pt : Ω → τ → ℂ)
    (h1 : ∀ N : ℕ, 0 < N → ∀ᶠ ω in 𝓛, (O ω).valuation N = 1) (h2 : ∀ ω t, pt ω t ∈ O ω) (g : MvPolynomial τ aux_sym_4014)
    (h : ∀ x : τ → aux_sym_4014, (∀ f : MvPolynomial τ aux_sym_4014, (∀ᶠ ω in 𝓛, (O ω).valuation (aeval (pt ω) f) < 1) → aeval x f = 0) →
      aeval x g = 0) : ∀ᶠ ω in 𝓛, (O ω).valuation (aeval (pt ω) g) < 1 := by
  have it : ∀ f : MvPolynomial τ aux_sym_4014, ∀ᶠ ω in 𝓛, aeval (pt ω) f ∈ O ω := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨N, aux_sym_3759, k⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 a.2)).exists_integral_multiple
      refine (h1 _ (Int.natAbs_pos.2 aux_sym_3759)).mono fun ω e => ?_
      obtain ⟨b, hb⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O ω) (K := ℂ)).1 k.tower_top
      have v := (O ω).valuation_le_one b
      rw [show (b : ℂ) = _ from hb, zsmul_eq_mul, map_mul, show (O ω).valuation N = 1 by
        rcases Int.natAbs_eq N with q | q <;> rw [q] <;> simp only [Int.cast_neg, Int.cast_natCast, Valuation.map_neg, e],
        one_mul] at v
      rw [MvPolynomial.aeval_C]
      exact ((O ω).valuation_le_one_iff _).1 v
    | add p q a b => exact (a.and b).mono fun ω e => by rw [map_add]; exact add_mem e.1 e.2
    | mul_X p t a => exact a.mono fun ω e => by rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem e (h2 ω t)
  let J : Ideal (MvPolynomial τ aux_sym_4014) :=
    { carrier := {f | ∀ᶠ ω in 𝓛, (O ω).valuation (aeval (pt ω) f) < 1}
      add_mem' := fun a b => (Eventually.and a b).mono fun ω e => by
        rw [map_add]; exact Valuation.map_add_lt _ e.1 e.2
      zero_mem' := Eventually.of_forall fun ω => by rw [map_zero, map_zero]; exact zero_lt_one
      smul_mem' := fun c f a => (Eventually.and a (it c)).mono fun ω e => by
        rw [smul_eq_mul, map_mul, map_mul]
        exact (mul_le_of_le_one_left' (((O ω).valuation_le_one_iff _).2 e.2)).trans_lt e.1 }
  have := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  obtain ⟨m, hm⟩ := (MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := aux_sym_4014) J).le h
  exact Eventually.mono hm fun ω e => not_le.1 fun k => e.not_ge (by rw [map_pow, map_pow]; exact one_le_pow₀ k)

variable {D : AuxStruct54} {w w' : aux_sym_5046 D.n ℂ}
theorem aux_sym_62 (aux_sym_1524 : aux_sym_9078.F.auxDef_11238) (al : ∀ i j, IsIntegral ℚ (w i j)) (e : w * w' = 1) (a : aux_sym_10576 D.L w)
    (f : ∀ b : aux_sym_3583 D.n ℤ, (∀ x ∈ D.X, ad D.L ℝ x *ᵥ aux_sym_8218 (aux_sym_7755 b) = 0) → w *ᵥ aux_sym_529 ℂ b = aux_sym_529 ℂ b)
    (k : ∀ σ : ℂ ≃+* ℂ, aux_sym_3063 D (w.map σ)) : w = 1 := by
  refine sub_eq_zero.1 (Matrix.ext fun i j => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_)
  have s : aux_sym_135 (Pi.single j 1 : aux_sym_3583 D.n ℝ) = Pi.single j 1 := funext fun k => by
    simp [aux_sym_135, Pi.single_apply, apply_ite ofReal]
  obtain ⟨c, hc⟩ : ∃ c, c = w *ᵥ Pi.single j 1 - Pi.single j 1 := ⟨_, rfl⟩
  have c1 : ∀ i, c i = (w - 1) i j := fun i => by simp [hc, Pi.single_apply, one_apply]
  have aux_sym_1323 : ∀ x ∈ D.X, ad D.L ℝ x *ᵥ aux_sym_8218 (φ ∘ c) = 0 := fun x m => funext fun i => ofReal_injective
    ((congrFun (aux_eq_lem_7300 x _) i).symm.trans (aux_decl_209 aux_sym_1524 (fun i => by
      rw [c1, Matrix.sub_apply, one_apply]
      exact (al i j).sub (by split_ifs; exacts [isIntegral_one, isIntegral_zero])) φ fun σ => by
        have := triv (aux_lem_29620 σ.symm.toRingHom ((congrArg _ (σ.mapMatrix.symm_apply_apply _)).mpr a))
          ((map_mul σ.mapMatrix w w').symm.trans (by rw [e, map_one])) (k σ) (Pi.single j 1) m
        rw [s, show _ - _ = σ ∘ c from funext fun i => by simp [hc, Pi.single_apply, apply_ite σ]] at this
        exact congrFun this i))
  obtain ⟨⟨d, d0⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) (φ ∘ c)
  choose b hd using hd
  replace hd : aux_sym_7755 b = (d : ℚ) • (φ ∘ c) := funext fun i => (hd i).trans (zsmul_eq_mul _ _)
  have aux_sym_8407 : ∀ x ∈ D.X, ad D.L ℝ x *ᵥ aux_sym_8218 (aux_sym_7755 b) = 0 := fun x m => by
    rw [hd, show aux_sym_8218 (_ • _) = ((d : ℚ) : ℝ) • aux_sym_8218 (φ ∘ c) from funext fun i => Rat.cast_mul _ _, mulVec_smul, aux_sym_1323 x m, smul_zero]
  have aux_sym_6691 : c ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ aux_sym_529 ℂ b = 0 := by
    rw [hc, sub_dotProduct, sub_eq_zero, ← vecMul_transpose, ← dotProduct_mulVec]
    refine (congrArg (fun z => _ ⬝ᵥ wᵀ *ᵥ _ *ᵥ z) (f b aux_sym_8407).symm).trans ?_
    rw [mulVec_mulVec, mulVec_mulVec, a.aux_sym_9261 e]
  have aux_sym_5404 : (φ ∘ c) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ aux_sym_7755 b = 0 := by
    rw [← map_zero φ, ← aux_sym_6691, dotProduct, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, ← smul_eq_mul, Function.comp_apply, ← map_smul, Rat.smul_def, mul_comm]
    simp [aux_sym_9261, aux_sym_7755, mulVec, dotProduct]
  rw [hd, mulVec_smul, dotProduct_smul, smul_eq_zero_iff_right (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero d0))] at aux_sym_5404
  have aux_sym_3129 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  rw [← c1]
  refine Rat.cast_eq_zero.1 (congrFun (by_contra fun z => (aux_lt_lem_592 aux_sym_3129 (w := aux_sym_8218 (φ ∘ c)) z).ne ?_) i)
  rw [aux_sym_1323 _ aux_sym_3129, mulVec_zero, smul_zero, add_zero]
  simpa [aux_sym_8218, aux_sym_9261, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) aux_sym_5404

section
variable {n : ℕ}
abbrev aux_sym_6119 (n : ℕ) := Bool × Fin n × Fin n
def aux_sym_4220 {R : Type} (x : aux_sym_6119 n → R) (b : Bool) : aux_sym_5046 n R := of fun i j => x (b, i, j)
def AuxNs51 (n : ℕ) : Subring ((aux_sym_6119 n → ℂ) → aux_sym_5046 n ℂ) :=
  (Pi.ringHom fun x => (aeval x : MvPolynomial (aux_sym_6119 n) aux_sym_4014 →ₐ[aux_sym_4014] ℂ).toRingHom.mapMatrix).range
theorem aux_mem_lem_2113 (b : Bool) : (aux_sym_4220 · b) ∈ AuxNs51 n := ⟨aux_sym_4220 X b, funext fun _ => Matrix.ext fun _ _ => MvPolynomial.aeval_X _ _⟩
theorem mem_of_complex_lem_75 {M : aux_sym_5046 n ℂ} (h : ∀ i j, M i j ∈ aux_sym_4014) : (fun _ => M) ∈ AuxNs51 n :=
  ⟨of fun i j => C ⟨_, h i j⟩, funext fun _ => Matrix.ext fun _ _ => MvPolynomial.aeval_C _ _⟩
theorem complex_lem_144 (L : MatrixSumStruct n) {F : (aux_sym_6119 n → ℂ) → aux_sym_5046 n ℂ} (h : F ∈ AuxNs51 n) (a : aux_sym_3583 n ℤ) :
    (fun x => ad L ℂ (F x *ᵥ aux_sym_529 ℂ a)) ∈ AuxNs51 n := by
  obtain ⟨p, rfl⟩ := h
  refine ⟨ad L _ (p *ᵥ aux_sym_529 _ a), funext fun x => (AuxNs3977.aux_eq_lem_10227 _ _).trans (congrArg _ (funext fun i =>
    (RingHom.map_mulVec _ p _ i).trans (congrFun (congrArg _ (funext fun j => map_intCast _ _)) i)))⟩
theorem eventually_lt_of_complex_filter_lem {Ω : Type} (𝓛 : Filter Ω) (O : Ω → ValuationSubring ℂ) (pt : Ω → aux_sym_6119 n → ℂ)
    (h1 : ∀ N : ℕ, 0 < N → ∀ᶠ ω in 𝓛, (O ω).valuation N = 1) (h2 : ∀ ω t, pt ω t ∈ O ω) {G} (g : G ∈ AuxNs51 n)
    (h : ∀ x, (∀ t, IsIntegral ℚ (x t)) → (∀ F ∈ AuxNs51 n, (∀ᶠ ω in 𝓛, ∀ i j, (O ω).valuation (F (pt ω) i j) < 1) → F x = 0) →
      G x = 0) : ∀ᶠ ω in 𝓛, ∀ i j, (O ω).valuation (G (pt ω) i j) < 1 := by
  obtain ⟨g, rfl⟩ := g
  refine eventually_all.2 fun i => eventually_all.2 fun j => aux_lem_28347 𝓛 O pt h1 h2 (g i j) fun x hx => ?_
  have e := MvPolynomial.aeval_algebraMap_apply (R := aux_sym_4014) ℂ x
  refine (map_eq_zero (algebraMap aux_sym_4014 ℂ)).1 ((e _).symm.trans (congrFun (congrFun (h _ (fun t => (x t).2) ?_) i) j))
  rintro _ ⟨p, rfl⟩ k
  exact Matrix.ext fun i j => (e (p i j)).trans ((congrArg _ (hx _ (k.mono fun ω c => c i j))).trans (map_zero _))
end
theorem mem_of_ring_hom_complex_lem_12 {y : aux_sym_3583 D.n ℝ} (al : ∀ i j, IsAlgebraic ℚ (D.aux_sym_68 y i j)) {δ : aux_sym_5527 D.n} (g : auxDef_4889 D.L D.y₀ δ) (σ : ℂ ≃+* ℂ) (i j) :
    (D.aux_sym_68 (aux_sym_47 δ y)).map σ i j ∈ aux_sym_4014 := by
  refine IsIntegral.map σ.toRingHom.toRatAlgHom (?_ : D.aux_sym_68 (aux_sym_47 δ y) i j ∈ aux_sym_4014)
  rw [aux_eq_lem_15987, show aux_sym_135 (aux_sym_47 δ y) = aux_sym_7426 ℂ δ *ᵥ aux_sym_135 y from (eq_of_matrix_lem_759 _ _).trans (congrArg (· *ᵥ _)
    (Matrix.ext fun i j => ofReal_intCast _)), aux_sym_10576.aux_decl_427 (aux_eq_lem_13218 g) (aux_eq_lem_10532 _).1, aux_eq_lem_11307 (aux_eq_lem_10532 _).2, ← aux_eq_lem_15987]
  simp only [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (sum_mem fun l _ => mul_mem (intCast_mem _ _) (mem_algebraicClosure_iff.2 (al l k)))
    (intCast_mem _ _)
theorem complex_lem_30 {n : ℕ} (O : ValuationSubring ℂ) (w : aux_sym_5046 n ℤ) (h : O.valuation (w.det : ℂ) = 1) : ∃ x : aux_sym_6119 n → ℂ,
    (∀ t, x t ∈ O) ∧ aux_sym_4220 x true = (Int.castRingHom ℂ).mapMatrix w ∧ aux_sym_4220 x true * aux_sym_4220 x false = 1 :=
  ⟨fun t => cond t.1 (w t.2.1 t.2.2) ((w.det : ℂ)⁻¹ * w.adjugate t.2.1 t.2.2), fun ⟨b, i, j⟩ => by
    cases b
    · exact mul_mem ((O.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])) (intCast_mem _ _)
    · exact intCast_mem _ _, rfl, by
    show (Int.castRingHom ℂ).mapMatrix w * ((w.det : ℂ)⁻¹ • (Int.castRingHom ℂ).mapMatrix w.adjugate) = 1
    rw [mul_smul_comm, ← map_mul, mul_adjugate, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℂ, inv_smul_smul₀
      fun z => zero_ne_one ((map_zero _).symm.trans ((congrArg _ z.symm).trans h))]⟩
theorem aux_lem_18 {Ω ι : Type} (O : Ω → ValuationSubring ℂ) (P : ι → Ω → Prop) : ∃ 𝓛 : Filter Ω, ∀ A : Ω → Prop, (∀ᶠ ω in 𝓛, A ω) ↔
    ∃ (N : ℕ) (Δ : Finset ι), 0 < N ∧ ∀ ω, (O ω).valuation N = 1 → (∀ δ ∈ Δ, P δ ω) → A ω := by
  classical
  exact ⟨{
    sets := {A | ∃ (N : ℕ) (Δ : Finset ι), 0 < N ∧ ∀ ω, (O ω).valuation N = 1 → (∀ δ ∈ Δ, P δ ω) → ω ∈ A}
    univ_sets := ⟨1, ∅, one_pos, fun _ _ _ => trivial⟩
    sets_of_superset := fun ⟨N, Δ, p, h⟩ s => ⟨N, Δ, p, fun ω a b => s (h ω a b)⟩
    inter_sets := fun ⟨N, Δ, p, h⟩ ⟨N', Δ', p', h'⟩ => ⟨N * N', Δ ∪ Δ', mul_pos p p', fun ω a b => by
      have l : ∀ N : ℕ, (O ω).valuation N ≤ 1 := fun N => ((O ω).valuation_le_one_iff _).2 (natCast_mem _ N)
      rw [Nat.cast_mul, map_mul] at a
      exact ⟨h ω (eq_one_of_one_le_mul_left (l N) (l N') a.ge) fun δ c => b δ (Finset.mem_union_left _ c),
        h' ω (eq_one_of_one_le_mul_right (l N) (l N') a.ge) fun δ c => b δ (Finset.mem_union_right _ c)⟩⟩ },
    fun _ => Iff.rfl⟩

theorem aux_sym_216 (aux_sym_1524 : aux_sym_9078.F.auxDef_11238) (lv : F.aux_sym_3085) (bs : auxDef_369) : auxDef_2713 := by
  intro _ _ ch aux_sym_2072 aux_sym_403 D y m al
  obtain ⟨r, θ, 𝒯, b⟩ := bs D 3 three_pos dvd_rfl
  have g := fun δ : D.aux_sym_5807 3 => (((lv D 3).1 _).1 δ.2).1
  let Ω := {p : ValuationSubring ℂ × aux_sym_5046 D.n ℤ // p.1.valuation (p.2.det : ℂ) = 1 ∧
    (∀ a i j, p.1.valuation ((p.2 * ad D.L ℤ a - ad D.L ℤ (p.2 *ᵥ a) * p.2) i j : ℂ) < 1) ∧
    ∀ a, (∀ x ∈ D.X, ad D.L ℝ x *ᵥ aux_sym_8218 (aux_sym_7755 a) = 0) → ∀ i, p.1.valuation ((p.2 *ᵥ a - a) i : ℂ) < 1}
  obtain ⟨𝓛, hL⟩ := aux_lem_18 (Ω := Ω) (·.1.1) fun (δ : D.aux_sym_5807 3) ω => ∀ (σ : ℂ ≃+* ℂ) i j, ω.1.1.valuation
    (((1 - (D.aux_sym_68 (aux_sym_47 δ.1 y)).map σ) * ω.1.2.map (Int.cast : ℤ → ℂ) * (D.aux_sym_68 (aux_sym_47 δ.1 y)).map σ : aux_sym_5046 D.n ℂ) i j) < 1
  choose pt p0 p1 p2 using fun ω : Ω => complex_lem_30 ω.1.1 ω.1.2 ω.2.1
  have mv : ∀ (W : aux_sym_5046 D.n ℤ) a, (Int.castRingHom ℂ).mapMatrix W *ᵥ aux_sym_529 ℂ a = aux_sym_529 ℂ (W *ᵥ a) := fun W a =>
    funext fun i => ((Int.castRingHom ℂ).map_mulVec W a i).symm
  have az : ∀ a, ad D.L ℂ (aux_sym_529 ℂ a) = (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ a) := fun a =>
    (AuxNs3977.aux_eq_lem_10227 (Int.castRingHom ℂ) a).symm
  have aux_sym_10120 : ∀ W : aux_sym_5046 D.n ℤ, (fun _ => (Int.castRingHom ℂ).mapMatrix W) ∈ AuxNs51 D.n := fun W =>
    mem_of_complex_lem_75 fun i j => intCast_mem _ (W i j)
  refine ((hL _).1 (eventually_lt_of_complex_filter_lem 𝓛 (·.1.1) pt (fun N p => (hL _).2 ⟨N, ∅, p, fun _ a _ => a⟩) p0
    (sub_mem (aux_mem_lem_2113 true) (one_mem _)) fun x x1 us => sub_eq_zero.2 (aux_sym_62 aux_sym_1524 (w := aux_sym_4220 x true) (w' := aux_sym_4220 x false)
      (fun i j => x1 _) (sub_eq_zero.1 (us _ (sub_mem (mul_mem (aux_mem_lem_2113 true) (aux_mem_lem_2113 false)) (one_mem _))
        (.of_forall fun ω i j => ?_))) (fun z => ?_) (fun a c => funext fun i => ?_) fun σ =>
          of_mvpoly_complex_lem_87 ch aux_sym_2072 (S := Set.range fun δ : D.aux_sym_5807 3 => aux_sym_47 δ.1 y) (Set.range_subset_iff.2 fun δ => (g δ).2.le ⟨y, m, rfl⟩)
            (fun P k => (aux_sym_403 D 3 _ θ 𝒯 three_pos dvd_rfl b).1 y m P fun γ c => k _ ⟨⟨γ, c⟩, rfl⟩)
            (Set.forall_mem_range.2 fun δ => ?_)))).imp fun N => Exists.imp fun Δ => And.imp_right
              fun h O w a c1 c2 aux_sym_10146 k i j => ?_
  rotate_right
  · have := h ⟨(O, w), c1, c2, aux_sym_10146⟩ a k i j
    simp only [Pi.sub_apply, Pi.one_apply, p1] at this
    rwa [← map_one (Int.castRingHom ℂ).mapMatrix, ← map_sub] at this
  · simp only [Pi.sub_apply, Pi.mul_apply, Pi.one_apply, p2, sub_self, Matrix.zero_apply, map_zero, zero_lt_one]
  · have aux_sym_8753 : ∀ a, aux_sym_4220 x true * ad D.L ℂ (aux_sym_529 ℂ a) = ad D.L ℂ (aux_sym_4220 x true *ᵥ aux_sym_529 ℂ a) * aux_sym_4220 x true := fun a => by
      rw [az]
      refine sub_eq_zero.1 (us _ (sub_mem (mul_mem (aux_mem_lem_2113 true) (aux_sym_10120 _)) (mul_mem (complex_lem_144 D.L (aux_mem_lem_2113 true) a) (aux_mem_lem_2113 true)))
        (.of_forall fun ω i j => ?_))
      simp only [Pi.sub_apply, Pi.mul_apply, p1, mv, az]
      rw [← map_mul, ← map_mul, ← map_sub]
      exact ω.2.2.1 a i j
    have s : ∀ i, (Pi.single i 1 : aux_sym_3583 D.n ℂ) = aux_sym_529 ℂ (Pi.single i 1) := fun i => funext fun k => by
      simp only [aux_sym_529, Pi.single_apply]; split_ifs <;> simp
    rw [pi_eq_sum_univ' z]
    simp only [sum_eq_of_finset_lem_161, aux_sym_8511, mulVec_sum, mulVec_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc]
    simp only [s, aux_sym_8753]
  · refine sub_eq_zero.1 (congrFun (congrFun (us _ (sub_mem (mul_mem (aux_mem_lem_2113 true) (aux_sym_10120 (of fun i _ => a i)))
      (aux_sym_10120 (of fun i _ => a i))) (.of_forall fun ω i j => ?_)) i) i)
    simp only [Pi.sub_apply, Pi.mul_apply, p1]
    rw [← map_mul, ← map_sub]
    exact ω.2.2.2 a c i
  · have q := mem_of_complex_lem_75 (mem_of_ring_hom_complex_lem_12 al (g δ) σ.symm)
    have := congrArg σ.mapMatrix (us _ (mul_mem (mul_mem (sub_mem (one_mem _) q) (aux_mem_lem_2113 true)) q)
      ((hL _).2 ⟨1, {δ}, one_pos, fun ω _ k i j => by
        simp only [Pi.sub_apply, Pi.mul_apply, Pi.one_apply, p1]
        exact k δ (Finset.mem_singleton_self δ) σ.symm i j⟩))
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.one_apply, map_mul, map_sub, map_one, map_zero] at this
    rwa [show σ.mapMatrix ((D.aux_sym_68 (aux_sym_47 δ.1 y)).map σ.symm) = D.aux_sym_68 (aux_sym_47 δ.1 y) from σ.mapMatrix.apply_symm_apply _] at this

end aux_sym_6671.H.AuxNs2578
