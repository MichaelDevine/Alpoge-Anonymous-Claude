import Proofs.ArtinGalois.MatrixLinearNs1896CoreArithmetic584

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]

theorem ArtinGaloisMemNs2.over {t : Ω} {b : ArtinGaloisDefsNs6 L t} {V : ValuationSubring K} (h : ArtinGaloisMemNs2 b.1 V) : Over L Ω V := fun c => by
  apply h
  by_cases hc : c = 0
  · simp [hc]
  · exact (b.2.1 c hc).le

theorem artin_galois_eq_lem_1272 : Over L Ω (⊤ : ValuationSubring K) := fun _ => ValuationSubring.mem_top _

theorem ArtinGaloisMemNs.mul {S T : Finset F} (h : ArtinGaloisMemNs S) (h' : ArtinGaloisMemNs T) : ArtinGaloisMemNs (S * T) :=
  let ⟨s, hs, h0⟩ := h
  let ⟨s', hs', h_deriv_hyp_28⟩ := h'
  ⟨s * s', Finset.mul_mem_mul hs hs', mul_ne_zero h0 h_deriv_hyp_28⟩

theorem artin_galois_eq_lem_6482 : ArtinGaloisMemNs (1 : Finset F) := ⟨1, Finset.one_mem_one, one_ne_zero⟩

theorem artin_galois_eq_lem_5944 (u : F) : ArtinGaloisMemNs ({1, u} : Finset F) := ⟨1, by simp, one_ne_zero⟩

theorem ArtinGaloisMemNs.pow {S : Finset F} (h : ArtinGaloisMemNs S) (n : ℕ) : ArtinGaloisMemNs (S ^ n) := by
  induction n with
  | zero => simpa using artin_galois_eq_lem_6482
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem ArtinGaloisMemNs.sum_prod_mem_of_mvpoly_poly_lem {ι : Type} (s : Finset ι) {S : ι → Finset F} (h : ∀ i ∈ s, ArtinGaloisMemNs (S i)) : ArtinGaloisMemNs (∏ i ∈ s, S i) :=
  Finset.prod_induction _ _ (fun _ _ => ArtinGaloisMemNs.mul) artin_galois_eq_lem_6482 h

theorem ArtinGaloisMemNs.matrix_linear_ne_zero_of_matrix_lem_2 {S : Finset F} (h : ArtinGaloisMemNs S) : (fun s : S => (s : F)) ≠ 0 :=
  let ⟨s, hs, h0⟩ := h
  Function.ne_iff.mpr ⟨⟨s, hs⟩, h0⟩

section Mem

variable {W W' : Type} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] {V : ValuationSubring K}
  {γ γ' : V.ValueGroup} {G G' : Set W} {w : W}

theorem artin_galois_mem_of_val_lem_26 {c : K} {g : W} (hg : g ∈ G) (hc : V.valuation c ≤ γ) : c • g ∈ convex_measure_mem_lem_12 V γ G :=
  AddSubgroup.subset_closure ⟨c, g, hg, hc, rfl⟩

theorem artin_galois_mem_lem_82 {g : W} (hg : g ∈ G) : g ∈ convex_measure_mem_lem_12 V 1 G := by
  simpa using artin_galois_mem_of_val_lem_26 (V := V) (γ := 1) (c := 1) hg (by simp)

theorem artin_galois_le_of_val_lem_6 {H : AddSubgroup W} (h : ∀ c : K, ∀ g ∈ G, V.valuation c ≤ γ → c • g ∈ H) : convex_measure_mem_lem_12 V γ G ≤ H :=
  (AddSubgroup.closure_le _).mpr fun _ ⟨c, g, hg, hc, e⟩ => e ▸ h c g hg hc

theorem val_le_lem_248 (h : γ ≤ γ') (hG : G ⊆ G') : convex_measure_mem_lem_12 V γ G ≤ convex_measure_mem_lem_12 V γ' G' :=
  artin_galois_le_of_val_lem_6 fun _ _ hg hc => artin_galois_mem_of_val_lem_26 (hG hg) (hc.trans h)

theorem witt_subspace_iff_lem_2 (a : K) (ha : V.valuation a * γ ≤ γ') (h : w ∈ convex_measure_mem_lem_12 V γ G) : a • w ∈ convex_measure_mem_lem_12 V γ' G :=
  artin_galois_le_of_val_lem_6 (H := (convex_measure_mem_lem_12 V γ' G).comap (DistribSMul.toAddMonoidHom W a)) (fun c g hg hc => by
    change a • c • g ∈ convex_measure_mem_lem_12 V γ' G
    rw [smul_smul]
    exact artin_galois_mem_of_val_lem_26 hg (by rw [map_mul]; exact (mul_le_mul' le_rfl hc).trans ha)) h

theorem artin_galois_le_lem_3436 (hG : ∀ g ∈ G, g ∈ convex_measure_mem_lem_12 V γ' G') : convex_measure_mem_lem_12 V γ G ≤ convex_measure_mem_lem_12 V (γ * γ') G' :=
  artin_galois_le_of_val_lem_6 fun c g hg hc => witt_subspace_iff_lem_2 c (mul_le_mul' hc le_rfl) (hG g hg)

theorem polynomial_rings_iff_lem_6 (f : W →ₗ[K] W') (h : w ∈ convex_measure_mem_lem_12 V γ G) : f w ∈ convex_measure_mem_lem_12 V γ (f '' G) :=
  artin_galois_le_of_val_lem_6 (H := (convex_measure_mem_lem_12 V γ (f '' G)).comap f.toAddMonoidHom) (fun c g hg hc => by
    change f (c • g) ∈ convex_measure_mem_lem_12 V γ (f '' G)
    rw [map_smul]
    exact artin_galois_mem_of_val_lem_26 ⟨g, hg, rfl⟩ hc) h

theorem artin_galois_mem_lem_12 (f : W →ₗ[K] W') {z : W'} (h : z ∈ convex_measure_mem_lem_12 V γ (f '' G)) : ∃ w ∈ convex_measure_mem_lem_12 V γ G, f w = z :=
  artin_galois_le_of_val_lem_6 (H := (convex_measure_mem_lem_12 V γ G).map f.toAddMonoidHom) (fun c _ hg hc => by
    obtain ⟨g, hg, rfl⟩ := hg
    exact ⟨c • g, artin_galois_mem_of_val_lem_26 hg hc, by simp⟩) h

theorem submodule_mem_lem_4 (h : w ∈ convex_measure_mem_lem_12 V γ G) : w ∈ Submodule.span K G :=
  artin_galois_le_of_val_lem_6 (H := (Submodule.span K G).toAddSubgroup) (fun c _ hg _ => Submodule.smul_mem _ c (Submodule.subset_span hg)) h

theorem val_le_lem {S : Set K} {a : K} (hS : ∀ s ∈ S, V.valuation s ≤ γ') (h : a ∈ convex_measure_mem_lem_12 V γ S) :
    V.valuation a ≤ γ * γ' := by
  induction h using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨c, g, hg, hc, rfl⟩ := h
    rw [smul_eq_mul, map_mul]
    exact mul_le_mul' hc (hS g hg)
  | zero => simp
  | add _ _ _ _ h h' => exact V.valuation.map_add_le h h'
  | neg _ _ h => rwa [Valuation.map_neg]

theorem mvpoly_poly_weighted_homog_iff_lem {G : Finset W} : w ∈ convex_measure_mem_lem_12 V γ (G : Set W) ↔
    ∃ c : W → K, (∀ g ∈ G, V.valuation (c g) ≤ γ) ∧ w = ∑ g ∈ G, c g • g := by
  refine ⟨fun h => ?_, fun ⟨c, hc, e⟩ => e ▸ sum_mem fun g hg => artin_galois_mem_of_val_lem_26 hg (hc g hg)⟩
  induction h using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨c, g, hg, hc, rfl⟩ := h
    refine ⟨fun z => if z = g then c else 0, fun z _ => ?_, ?_⟩
    · by_cases h : z = g <;> simp [h, hc]
    · simp [ite_smul, Finset.mem_coe.mp hg]
  | zero => exact ⟨0, by simp, by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨c, hc, rfl⟩ := h
    obtain ⟨c', hc', rfl⟩ := h'
    exact ⟨c + c', fun g hg => V.valuation.map_add_le (hc g hg) (hc' g hg), by
      simp [add_smul, Finset.sum_add_distrib]⟩
  | neg _ _ h =>
    obtain ⟨c, hc, rfl⟩ := h
    exact ⟨-c, fun g hg => by simpa using hc g hg, by simp⟩

theorem artin_galois_iff_lem_378 {G : Finset W} : w ∈ polynomial_rings_ne_zero_of_matrix_abs_lem G V ↔ w ∈ convex_measure_mem_lem_12 V 1 (G : Set W) := by
  refine ⟨fun h => ?_, fun h => artin_galois_le_of_val_lem_6 (H := (polynomial_rings_ne_zero_of_matrix_abs_lem G V).toAddSubgroup) (fun c g hg hc => ?_) h⟩
  · induction h using Submodule.span_induction with
    | mem g hg => exact artin_galois_mem_lem_82 hg
    | zero => exact zero_mem _
    | add _ _ _ _ h h' => exact add_mem h h'
    | smul a _ _ h => exact witt_subspace_iff_lem_2 (a : K) (by simp) h
  · exact (polynomial_rings_ne_zero_of_matrix_abs_lem G V).smul_mem ⟨c, (V.valuation_le_one_iff c).mp hc⟩ (Submodule.subset_span hg)

theorem complex_analytic_mem_lem_2 {A : Type} [CommRing A] [Algebra K A] {G G' : Set A} {a a' : A} (h : a ∈ convex_measure_mem_lem_12 V γ G)
    (h' : a' ∈ convex_measure_mem_lem_12 V γ' G') : a * a' ∈ convex_measure_mem_lem_12 V (γ * γ') (G * G') := by
  refine artin_galois_le_of_val_lem_6 (H := (convex_measure_mem_lem_12 V (γ * γ') (G * G')).comap (AddMonoidHom.mulRight a')) (fun c g hg hc => ?_) h
  change c • g * a' ∈ convex_measure_mem_lem_12 V (γ * γ') (G * G')
  rw [smul_mul_assoc]
  refine witt_subspace_iff_lem_2 c (mul_le_mul' hc le_rfl) (val_le_lem_248 le_rfl ?_ (polynomial_rings_iff_lem_6 (LinearMap.mulLeft K g) h'))
  rintro _ ⟨g', hg', rfl⟩
  exact Set.mul_mem_mul hg hg'

end Mem

variable [Algebra F K]

theorem ArtinGaloisMemNs.IsSubmoduleAbsExistsPred2 {S : Finset F} (h : ArtinGaloisMemNs S) : (algebraMap F K ∘ fun s : S => (s : F)) ≠ 0 :=
  let ⟨s, hs, h0⟩ := h
  Function.ne_iff.mpr ⟨⟨s, hs⟩, by simpa using h0⟩

theorem artin_galois_eq_zero_lem_518 : artinGaloisDef_1180 K ([] : List F) = 0 := rfl

theorem artin_galois_eq_lem_5406 (u : F) (l : List F) : artinGaloisDef_1180 K (u :: l) = core_arithmetic_eq_lem_154 K {1, u} + artinGaloisDef_1180 K l := rfl

theorem artin_galois_eq_lem_8302 (l l' : List F) : artinGaloisDef_1180 K (l ++ l') = artinGaloisDef_1180 K l + artinGaloisDef_1180 K l' := by simp [artinGaloisDef_1180]

theorem tensor_liouville_ne_zero_lem_24 {σ : Type} [Fintype σ] (M : σ → ArtinGaloisNs28 K) (α β : σ →₀ ℕ) : mono M (α + β) = mono M α + mono M β := by
  simp [mono, add_smul, Finset.sum_add_distrib]

theorem sum_eq_lem_2514 {σ : Type} [Fintype σ] (M : σ → ArtinGaloisNs28 K) (i : σ) : mono M (Finsupp.single i 1) = M i := by
  simp [mono, Finsupp.single_apply, ite_smul]

theorem sum_eq_lem_2134 {σ : Type} [Fintype σ] (M : σ → ArtinGaloisNs28 K) (E : ArtinGaloisNs28 K) (α : σ →₀ ℕ) :
    mono (fun i => M i + E) α = mono M α + ((∑ i, α i : ℕ) : ℚ) • E := by
  simp [mono, Finset.sum_add_distrib, Finset.sum_smul]

variable {t : Ω} {x : K} {B : ArtinGaloisNs28 K →ₗ[ℚ] ArtinGaloisNs28 K →ₗ[ℚ] ℝ}

theorem artin_galois_le_lem_2384 (hB : ArtinGaloisStruct472 L t x B) {S : Finset F} (h : ArtinGaloisMemNs S) {D : ArtinGaloisNs28 K} (hD : EffectiveForm L Ω D) : 0 ≤ B (core_arithmetic_eq_lem_154 K S) D := by
  obtain ⟨T, -, e⟩ := tensor_liouville_eq_lem_860 (h.IsSubmoduleAbsExistsPred2 (K := K))
  rw [core_arithmetic_eq_lem_154, e]
  exact hB.core_arithmetic_eq_lem_8186 T D hD

variable [IsAlgClosed K]

theorem val_eq_lem_230 {S : Finset F} (h : ArtinGaloisMemNs S) (V : ValuationSubring K) :
    matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K S) V = S.sup fun s => V.valuation (algebraMap F K s) := by
  rw [core_arithmetic_eq_lem_154, val_eq_lem_270 h.IsSubmoduleAbsExistsPred2]
  exact Finset.sup_attach S fun s => V.valuation (algebraMap F K s)

theorem val_le_lem_96 {S : Finset F} (h : ArtinGaloisMemNs S) (V : ValuationSubring K) {s : F} (hs : s ∈ S) :
    V.valuation (algebraMap F K s) ≤ matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K S) V :=
  val_eq_lem_230 h V ▸ Finset.le_sup (f := fun s => V.valuation (algebraMap F K s)) hs

theorem val_exists_lem_178 {S : Finset F} (h : ArtinGaloisMemNs S) (V : ValuationSubring K) :
    ∃ s ∈ S, V.valuation (algebraMap F K s) = matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K S) V := by
  obtain ⟨s, hs, e⟩ := Finset.exists_mem_eq_sup S ⟨_, h.choose_spec.1⟩ fun s => V.valuation (algebraMap F K s)
  exact ⟨s, hs, by rw [val_eq_lem_230 h, e]⟩

theorem val_eq_lem_262 (u : F) (V : ValuationSubring K) : matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K {1, u}) V = max 1 (V.valuation (algebraMap F K u)) := by
  simp [val_eq_lem_230 (artin_galois_eq_lem_5944 u)]

theorem val_ne_zero_lem_74 (t : Ω) (V : ValuationSubring K) : matrix_linear_le_lem_4 (convex_measure_eq_lem_120 K t) V = max 1 (V.valuation (algebraMap Ω K t)) := by
  rw [convex_measure_eq_lem_120, val_eq_lem_270 (Function.ne_iff.mpr ⟨0, by simp⟩)]
  simp [Fin.univ_succ]

theorem artin_galois_eq_lem_4722 (V : ValuationSubring K) : matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K (1 : Finset F)) V = 1 := by
  obtain ⟨s, hs, e⟩ := val_exists_lem_178 (K := K) (artin_galois_eq_lem_6482 (F := F)) V
  rw [← e, Finset.mem_one.mp hs]; simp

theorem artin_galois_eq_lem_6750 {S T : Finset F} (h : ArtinGaloisMemNs S) (h' : ArtinGaloisMemNs T) (V : ValuationSubring K) :
    matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K (S * T)) V = matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K S) V * matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K T) V := by
  apply le_antisymm
  · obtain ⟨s, hs, e⟩ := val_exists_lem_178 (K := K) (h.mul h') V
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hs
    rw [← e, map_mul, map_mul]
    exact mul_le_mul' (val_le_lem_96 h V ha) (val_le_lem_96 h' V hb)
  · obtain ⟨a, ha, e⟩ := val_exists_lem_178 (K := K) h V
    obtain ⟨b, hb, e'⟩ := val_exists_lem_178 (K := K) h' V
    rw [← e, ← e', ← map_mul, ← map_mul]
    exact val_le_lem_96 (h.mul h') V (Finset.mul_mem_mul ha hb)

theorem artin_galois_eq_lem_794 {S : Finset F} (h : ArtinGaloisMemNs S) (n : ℕ) (V : ValuationSubring K) :
    matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K (S ^ n)) V = matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K S) V ^ n := by
  induction n with
  | zero => simp [artin_galois_eq_lem_4722]
  | succ n ih => rw [pow_succ, artin_galois_eq_lem_6750 (h.pow n) h, ih, pow_succ]

theorem prod_mem_lem_96 {ι : Type} (s : Finset ι) {S : ι → Finset F} (h : ∀ i ∈ s, ArtinGaloisMemNs (S i)) (V : ValuationSubring K) :
    matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K (∏ i ∈ s, S i)) V = ∏ i ∈ s, matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K (S i)) V := by
  induction s using Finset.induction_on with
  | empty => simp [artin_galois_eq_lem_4722]
  | insert i s hi ih =>
    have h' : ∀ j ∈ s, ArtinGaloisMemNs (S j) := fun j hj => h j (by simp [hj])
    rw [Finset.prod_insert hi, Finset.prod_insert hi, artin_galois_eq_lem_6750 (h i (by simp)) (ArtinGaloisMemNs.sum_prod_mem_of_mvpoly_poly_lem s h'), ih h']

theorem prod_eq_lem_54 {J : Type} [Fintype J] {S : J → Finset F} (h : ∀ j, ArtinGaloisMemNs (S j)) (α : J →₀ ℕ) :
    CombinatoricsGraphNs772 L Ω (mono (fun j => core_arithmetic_eq_lem_154 K (S j)) α) (core_arithmetic_eq_lem_154 K (∏ j, S j ^ α j)) := fun V _ => by
  rw [convex_measure_eventually_lem_94, prod_mem_lem_96 _ fun j _ => (h j).pow _]
  exact Finset.prod_congr rfl fun j _ => (artin_galois_eq_lem_794 (h j) _ V).symm

theorem artin_galois_eq_lem_6234 {S : Finset F} (h : ArtinGaloisMemNs S) : EffectiveForm L Ω (core_arithmetic_eq_lem_154 K S) :=
  let ⟨s, hs, h0⟩ := h
  val_ne_zero_lem_58.mpr ⟨algebraMap F K s, by simpa using h0, fun V _ => val_le_lem_96 h V hs⟩

theorem abs_eq_lem_884 (l : List F) : ∃ S : Finset F, ArtinGaloisMemNs S ∧ CombinatoricsGraphNs772 L Ω (artinGaloisDef_1180 K l) (core_arithmetic_eq_lem_154 K S) := by
  induction l with
  | nil => exact ⟨1, artin_galois_eq_lem_6482, fun V _ => by rw [artin_galois_eq_zero_lem_518, artin_galois_eq_lem_4268, artin_galois_eq_lem_4722]⟩
  | cons u l ih =>
    obtain ⟨S, h, e⟩ := ih
    exact ⟨{1, u} * S, (artin_galois_eq_lem_5944 u).mul h, fun V hV => by rw [artin_galois_eq_lem_5406, core_arithmetic_le_lem_6606, artin_galois_eq_lem_6750 (artin_galois_eq_lem_5944 u) h, e V hV]⟩

omit [IsAlgClosed K] in
theorem PolynomialRingsNs30.congr {N N' : ArtinGaloisNs28 K} (h : PolynomialRingsNs30 L Ω F N) (e : CombinatoricsGraphNs772 L Ω N' N) : PolynomialRingsNs30 L Ω F N' :=
  let ⟨S, T, a, b, c⟩ := h
  ⟨S, T, a, b, fun V hV => (e V hV).trans (c V hV)⟩

theorem artin_galois_eq_lem_7160 {S : Finset F} (h : ArtinGaloisMemNs S) : PolynomialRingsNs30 L Ω F (core_arithmetic_eq_lem_154 K S) :=
  ⟨S, 1, h, artin_galois_eq_lem_6482, fun V _ => by rw [artin_galois_eq_lem_2674, artin_galois_eq_lem_4722, div_one]⟩

omit [IsAlgClosed K] in
theorem artin_galois_eq_lem_1876 : PolynomialRingsNs30 L Ω F (0 : ArtinGaloisNs28 K) := ⟨1, 1, artin_galois_eq_lem_6482, artin_galois_eq_lem_6482, fun V _ => by rw [sub_self]⟩

theorem PolynomialRingsNs30.add {N N' : ArtinGaloisNs28 K} (h : PolynomialRingsNs30 L Ω F N) (h' : PolynomialRingsNs30 L Ω F N') : PolynomialRingsNs30 L Ω F (N + N') :=
  let ⟨S, T, a, b, c⟩ := h
  let ⟨S', T', a', b', c'⟩ := h'
  ⟨S * S', T * T', a.mul a', b.mul b', fun V hV => by
    rw [core_arithmetic_le_lem_6606, c V hV, c' V hV, artin_galois_eq_lem_2674, artin_galois_eq_lem_2674, artin_galois_eq_lem_2674, artin_galois_eq_lem_6750 a a', artin_galois_eq_lem_6750 b b', div_mul_div_comm]⟩

theorem PolynomialRingsNs30.mvpoly_poly_eq_lem_14 {N : ArtinGaloisNs28 K} (h : PolynomialRingsNs30 L Ω F N) : PolynomialRingsNs30 L Ω F (-N) :=
  let ⟨S, T, a, b, c⟩ := h
  ⟨T, S, b, a, fun V hV => by rw [artin_galois_eq_lem_1982, c V hV, artin_galois_eq_lem_2674, artin_galois_eq_lem_2674, inv_div]⟩

theorem PolynomialRingsNs30.core_arithmetic_prop_lem_12 {N N' : ArtinGaloisNs28 K} (h : PolynomialRingsNs30 L Ω F N) (h' : PolynomialRingsNs30 L Ω F N') : PolynomialRingsNs30 L Ω F (N - N') := by
  simpa only [sub_eq_add_neg] using h.add h'.mvpoly_poly_eq_lem_14

theorem PolynomialRingsNs30.polynomial_rings_eq_zero_lem_4 {N : ArtinGaloisNs28 K} (h : PolynomialRingsNs30 L Ω F N) (n : ℕ) : PolynomialRingsNs30 L Ω F ((n : ℚ) • N) := by
  induction n with
  | zero => simpa using artin_galois_eq_lem_1876
  | succ n ih => rw [Nat.cast_succ, add_smul, one_smul]; exact ih.add h

theorem PolynomialRingsNs30.mono {σ : Type} [Fintype σ] {M : σ → ArtinGaloisNs28 K} (h : ∀ i, PolynomialRingsNs30 L Ω F (M i)) (α : σ →₀ ℕ) :
    PolynomialRingsNs30 L Ω F (mono M α) :=
  Finset.sum_induction _ _ (fun _ _ => PolynomialRingsNs30.add) artin_galois_eq_lem_1876 fun i _ => (h i).polynomial_rings_eq_zero_lem_4 _

theorem artin_galois_eq_lem_4300 (l : List F) : PolynomialRingsNs30 L Ω F (artinGaloisDef_1180 K l) :=
  let ⟨_, h, e⟩ := abs_eq_lem_884 (L := L) (Ω := Ω) (K := K) l
  (artin_galois_eq_lem_7160 h).congr e

theorem artin_galois_eq_lem_3580 (l : List F) : EffectiveForm L Ω (artinGaloisDef_1180 K l) :=
  let ⟨_, h, e⟩ := abs_eq_lem_884 (L := L) (Ω := Ω) (K := K) l
  e.matrix_linear_prop_of_mvpoly_poly_lem_16.artin_galois_eq_lem_2630 (artin_galois_eq_lem_6234 h)

variable [Algebra Ω F] [IsScalarTower Ω F K] {y : F}

omit [IsAlgClosed K] in
theorem finrank_le_lem_198 (hx : CoreArithmeticValuesNs Ω x) (hy : algebraMap F K y = x) : PolynomialRingsNs910 Ω [y] := fun u hu c e => by
  rw [List.mem_singleton.mp hu] at e
  apply hx.trans
  rw [← hy, e, ← IsScalarTower.algebraMap_apply]
  exact isAlgebraic_algebraMap c

omit [IsAlgClosed K] in
theorem matrix_linear_lt_lem_2 [MatrixLinearNs232 Ω F] (hc : LinearRecurrenceNs64) (hx : CoreArithmeticValuesNs Ω x) (hy : algebraMap F K y = x) :
    (1 : ℝ) ≤ finrank Ω⟮y⟯ F := by
  have := (hc.artinGaloisDef_748 Ω F y (finrank_le_lem_198 hx hy y (by simp))).1
  exact_mod_cast Module.finrank_pos

omit [IsAlgClosed K] in
theorem val_eq_lem_200 (N : ArtinGaloisNs28 K) : Closed2 Ω (poly_eq_lem_2 F N) := fun V =>
  ⟨by simp [poly_eq_lem_2], fun a ha b hb => by simpa [poly_eq_lem_2] using V.valuation.map_add_le ha hb, fun c hc a ha => by
    simp only [poly_eq_lem_2, Set.mem_setOf_eq, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr hc)).trans ha⟩

omit [IsScalarTower Ω F K] in
theorem artin_galois_eq_lem_850 (N : ArtinGaloisNs28 K) : ConvexMeasureNs L Ω F (fun D => poly_eq_lem_2 F (N + D)) fun _ : Unit => N where
  statement_type_bridge D D' h V hV := by simp only [poly_eq_lem_2, core_arithmetic_le_lem_6606, h V hV]
  down D u V φ h h' := by
    simp only [poly_eq_lem_2, Set.mem_setOf_eq, ← add_assoc, core_arithmetic_le_lem_6606 (N + D), val_eq_lem_262, smul_eq_mul, map_mul] at h h' ⊢
    rcases le_total (V.valuation (algebraMap F K u)) 1 with hu | hu
    · rwa [max_eq_left hu, mul_one] at h
    · rw [max_eq_right hu, mul_comm] at h'
      exact le_of_mul_le_mul_right h' (zero_lt_one.trans_le hu)
  up D u V φ h ψ h' := by
    simp only [poly_eq_lem_2, Set.mem_setOf_eq, ← add_assoc, core_arithmetic_le_lem_6606 (N + D), val_eq_lem_262, smul_eq_mul, map_add] at h h' ⊢
    refine V.valuation.map_add_le (h.trans (le_mul_of_one_le_right' (le_max_left _ _))) ?_
    rw [map_mul, map_mul, mul_comm]
    exact mul_le_mul' h' (le_max_right _ _)
  IsMatrixLinearIffPred80 := ⟨inferInstance, fun _ => LinearMap.id, fun _ _ _ _ h => ⟨fun h => h (), fun _ _ => h⟩⟩

end Arithmetic2.Parshin.MatrixLinearNs1896
