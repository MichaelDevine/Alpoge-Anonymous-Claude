import Proofs.MatrixLinear.CoreArithmeticNs2522LinearRecurrenceIff
import Proofs.ComplexAnalytic.CoreArithmeticNs2522CoreArithmeticNs2912
import Proofs.ArtinGalois.CoreArithmeticNs1526ArtinGaloisMemPart2
import Proofs.CoreArithmetic.CoreArithmeticNs1526CoreArithmetic52
import Proofs.MatrixLinear.CoreArithmeticNs1526FinrankEq200Part2
import Proofs.CoreArithmetic.CoreArithmeticNs1526CoreArithmeticIffPart2

open ExplicitBounds.SchemesCurvesGaloisNs
namespace CoreArithmeticNs2522.CoreArithmeticNs1526

variable {s n g k q d : ℕ} {f : Fin (s + 1) → ℤ} {φ : CoreArithmeticNs2216 f →+* ArtinGaloisStruct462} {K : schemesCurvesDef_174}

def MatrixLinearBaseNs.WittSubspaceNs (φ : CoreArithmeticNs2216 f →+* ArtinGaloisStruct462) (β : Module.Basis (Fin n) ℚ K) (x : MatrixLinearBaseNs n g k f)
    (c : ArtinGaloisNs2698 g k x.1) : Prop :=
  c.origin = φ ∘ x.2.1.1 ∧ (∀ i, c.value i = φ ∘ x.2.1.2 i) ∧ ∀ A : SchemesCurvesStruct128 K, c.ArtinGaloisNs138 A →
    CoreArithmeticNs3336 (x.2.2.core_arithmetic_eq_lem_110 β) A

private theorem matrix_linear_ne_zero_of_inj_lem (h : Function.Injective φ) {α β : Type} [Fintype α] [Fintype β]
    (w : β → CoreArithmeticNs2216 f)
    (A : α → β → CoreArithmeticNs2216 f) : IsDetCardExistsPred (fun z : Option α => z.elim w A) ≠ IsDetCardExistsPred A ↔
      ∃ v : β → ArtinGaloisStruct462, v ⬝ᵥ φ ∘ w ≠ 0 ∧ ∀ a, v ⬝ᵥ φ ∘ A a = 0 := by
  rw [finrank_eq_lem_200 h, finrank_eq_lem_200 h, Option.range_eq, ← not_iff_not,
    not_not]
  refine .trans (b := φ ∘ w ∈ Submodule.span ArtinGaloisStruct462 (Set.range fun a => φ ∘ A a)) ⟨fun e => ?_,
    fun m => ?_⟩ ?_
  · exact (Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (Set.subset_insert _ _)) e.symm).ge
      (Submodule.subset_span (Set.mem_insert _ _))
  · exact congrArg (fun W : Submodule ArtinGaloisStruct462 _ =>
      Module.finrank ArtinGaloisStruct462 W) (Submodule.span_insert_eq_span m)
  · simp only [linear_recurrence_iff_lem_74, Set.forall_mem_range, not_exists, not_and', not_not]

private theorem matrix_linear_iff_of_inj_lem_12 (h : Function.Injective φ) {m m' : ℕ} {o : Fin m → CoreArithmeticNs2216 f}
    {v : Fin m → PolynomialRingsStruct432 g k → CoreArithmeticNs2216 f} {v' : Fin m' → PolynomialRingsStruct432 g k →
      CoreArithmeticNs2216 f} {c : ArtinGaloisNs2698 g k m}
    {c' : ArtinGaloisNs2698 g k m'} (ho : c.origin = φ ∘ o) (core_arithmetic_eq_lem_15176 : ∀ i, c.value i = φ ∘ v i) (hv' : ∀ i,
      c'.value i = φ ∘ v' i)
    (S : Finset (PolynomialRingsStruct432 g k × PolynomialRingsStruct432 g k)) : PolynomialRingsNs640 q d o v v' S ↔ c.PolynomialRingsNs640 c' q d S := by
  refine and_congr (by simp only [core_arithmetic_iff_lem_74, zero_add, Finset.mem_coe]) ?_
  simp only [matrix_linear_ne_zero_of_inj_lem h]
  rw [exists_comm]
  refine (Equiv.curry _ _ _).exists_congr fun G =>
    exists_and_right.trans (and_congr (exists_congr fun i => ?_) ?_)
  · simp [dotProduct, Fintype.sum_prod_type, apply_ite φ, ho]
  · simp only [Prod.forall (α := S), Subtype.forall, Prod.forall (α := Fin m'), Finset.mem_coe]
    refine forall₄_congr fun p _ i j => ?_
    simp [dotProduct, Fintype.sum_prod_type, apply_ite φ, core_arithmetic_eq_lem_15176, hv', mul_sub, sub_eq_zero,
      Finset.sum_mul, mul_assoc]

private theorem convex_measure_iff_of_matrix_lem_2 (h : Function.Injective φ) {m : ℕ} {v : Fin m → PolynomialRingsStruct432 g k →
    CoreArithmeticNs2216 f}
    {c : ArtinGaloisNs2698 g k m} (core_arithmetic_eq_lem_15176 : ∀ i, c.value i = φ ∘ v i) {r : CoreArithmeticNs2216 f} {γ : RingAut ArtinGaloisStruct462}
    (hγ : ∀ x, γ (φ x) = φ (artin_galois_eq_lem_36 r x)) (l l' : PolynomialRingsStruct432 g k) :
      CoreArithmeticNs3616 r v l l' ↔ c.CoreArithmeticNs3616 γ l l' := by
  simp only [CoreArithmeticNs3616, ArtinGaloisNs2698.CoreArithmeticNs3616, core_arithmetic_eq_lem_15176, Function.comp_apply, hγ, ← map_mul, h.eq_iff]

theorem ArtinGaloisNs766.combinatorics_graph_lt_lem_728 {Z : Finset (CoreArithmeticNs2216 f)} (h : ArtinGaloisNs766 Z φ)
    {β : Module.Basis (Fin n) ℚ K}
    {κ : Fin n → CoreArithmeticNs2216 f} (hκ : ∀ i, φ (κ i) = β i) {x y : MatrixLinearBaseNs n g k f} {c c'}
      (hx : x.WittSubspaceNs φ β c) (hy : y.WittSubspaceNs φ β c') :
    IsCoreArithmeticExistsPred10 Z κ q d x y ↔ c.CoreArithmeticStruct220 c' K q d := by
  have double (a b : (Fin g → ℤ) × (Fin g → ℤ)) : IsAbsEqPred2 (16 * k * artinGaloisDef_112 g k) a (2 • b) ↔
      ∃ t, a = 2 • (b + (8 * k * artinGaloisDef_112 g k) • t) := by
    simp only [core_arithmetic_iff_lem_74, smul_add, smul_smul, ← mul_assoc, Nat.reduceMul]
  have swap (S : Finset (PolynomialRingsStruct432 g k × PolynomialRingsStruct432 g k)) :
      (S.image Prod.swap : Set (PolynomialRingsStruct432 g k × PolynomialRingsStruct432 g k)) = Prod.swap ⁻¹'
        (SetLike.coe S) := by
    rw [Finset.coe_image, Set.image_swap_eq_preimage_swap]
  have schemes_curves_eq_lem_248 (S : Finset (PolynomialRingsStruct432 g k × PolynomialRingsStruct432 g k)) :
    (∀ r ∈ Z, (∀ i, artin_galois_eq_lem_36 r (κ i) = κ i) →
      ∀ p ∈ S, ∃ p' ∈ S, CoreArithmeticNs3616 r x.2.1.2 p.1 p'.1 ∧ CoreArithmeticNs3616 r y.2.1.2 p.2 p'.2) ↔
        ∀ γ : primeDef_36 K, ∀ p ∈ S, ∃ p' ∈ S, c.CoreArithmeticNs3616 γ.1 p.1 p'.1 ∧
          c'.CoreArithmeticNs3616 γ.1 p.2 p'.2 := by
    refine ⟨fun H γ => ?_, fun H r hr fix => ?_⟩
    · obtain ⟨r, hr, hγ⟩ := h.restrict γ.1
      simpa only [convex_measure_iff_of_matrix_lem_2 h.injective hx.2.1 hγ, convex_measure_iff_of_matrix_lem_2 h.injective hy.2.1 hγ] using
        H r hr fun i => h.injective (by rw [← hγ, hκ, γ.2 _ (β i).2])
    · obtain ⟨-, γ, hγ⟩ := h.extend r hr
      simp only [convex_measure_iff_of_matrix_lem_2 h.injective hx.2.1 hγ, convex_measure_iff_of_matrix_lem_2 h.injective hy.2.1 hγ]
      exact H ⟨γ, artin_galois_mem_lem_706 β (AlgHom.equalizer γ.toRingHom.toRatAlgHom (.id ℚ ArtinGaloisStruct462)) fun i =>
        show γ (β i) = β i by rw [← hκ, hγ, fix]⟩
  simp only [IsCoreArithmeticExistsPred10, double, schemes_curves_eq_lem_248, matrix_linear_iff_of_inj_lem_12 h.injective hx.1 hx.2.1 hy.2.1,
    matrix_linear_iff_of_inj_lem_12 h.injective hy.1 hy.2.1 hx.2.1, swap]
  refine ⟨fun ⟨S, a, b, c, d, e⟩ => ⟨S, a, b, c, d, e⟩, fun ⟨S, l⟩ => ?_⟩
  obtain ⟨S, rfl⟩ := S.toFinite.exists_finset_coe
  exact ⟨S, l.zero, l.double, l.schemes_curves_eq_lem_248, l.forward, l.backward⟩

theorem ExplicitConstantsForm.inj_eq_lem_534 : Function.Injective (ExplicitConstantsForm.coreArithmeticDef_110 (n := n)) := by
  intro x y e
  obtain ⟨a, b⟩ := Prod.ext_iff.1 (Encodable.encode_injective e)
  exact Prod.ext (List.ofFn_injective.list_map a)
    ((List.ofFn_injective.prodMap Function.injective_id).list_map.list_map b)

theorem matrix_linear_mem_lem_40 {S : Finset (Finset (ExplicitConstantsForm n))} (h : S.Nonempty) : IsAbsSumLePred22 S ∈ S := by
  obtain ⟨o, ho, least⟩ := S.exists_min_image (fun o => ∑ x ∈ o, 2 ^ x.coreArithmeticDef_110) h
  have sum (a : Finset (ExplicitConstantsForm n)) : ∑ i ∈ a.image ExplicitConstantsForm.coreArithmeticDef_110, 2 ^ i = ∑ x ∈ a, 2 ^ x.coreArithmeticDef_110 :=
    Finset.sum_image ExplicitConstantsForm.inj_eq_lem_534.injOn
  rwa [IsAbsSumLePred22, Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨ho, least⟩, fun a ha =>
    ?_⟩,
    Finset.singleton_biUnion]
  rw [Finset.mem_filter] at ha
  exact Finset.image_injective ExplicitConstantsForm.inj_eq_lem_534 (Finset.geomSum_injective le_rfl
    ((sum a).trans (((ha.2 o ho).antisymm (least a ha.1)).trans (sum o).symm)))

end CoreArithmeticNs2522.CoreArithmeticNs1526
