import Proofs.Matrix.MatrixSubmoduleLinearMapIff5
import Proofs.NumberField.NumberFieldMvpolyMatrix79
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationMem5
import Proofs.Matrix.MatrixFinsetSum7
import Proofs.Matrix.MatrixFinrankSubmoduleEq3
import Proofs.Polynomial.PolyMatrixRingHomIff2

open aux_sym_4781.AuxNs326
namespace AuxNs4304.AuxNs2639

variable {s n g k q d : ℕ} {f : Fin (s + 1) → ℤ} {φ : aux_sym_5890 f →+* aux_sym_7787} {K : intermediateFieldDef_13}

def AuxNs5020.AuxNs6 (φ : aux_sym_5890 f →+* aux_sym_7787) (β : Module.Basis (Fin n) ℚ K) (x : AuxNs5020 n g k f)
    (c : AuxNs5881 g k x.1) : Prop :=
  c.origin = φ ∘ x.2.1.1 ∧ (∀ i, c.value i = φ ∘ x.2.1.2 i) ∧ ∀ A : SchemeStruct7 K, c.AuxNs566 A →
    AuxNs5676 (x.2.2.aux_decl_158 β) A

private theorem option_iff_lem (h : Function.Injective φ) {α β : Type} [Fintype α] [Fintype β]
    (w : β → aux_sym_5890 f)
    (A : α → β → aux_sym_5890 f) : detCardDef (fun z : Option α => z.elim w A) ≠ detCardDef A ↔
      ∃ v : β → aux_sym_7787, v ⬝ᵥ φ ∘ w ≠ 0 ∧ ∀ a, v ⬝ᵥ φ ∘ A a = 0 := by
  rw [finrank_eq_lem_49 h, finrank_eq_lem_49 h, Option.range_eq, ← not_iff_not,
    not_not]
  refine .trans (b := φ ∘ w ∈ Submodule.span aux_sym_7787 (Set.range fun a => φ ∘ A a)) ⟨fun e => ?_,
    fun m => ?_⟩ ?_
  · exact (Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (Set.subset_insert _ _)) e.symm).ge
      (Submodule.subset_span (Set.mem_insert _ _))
  · exact congrArg (fun W : Submodule aux_sym_7787 _ =>
      Module.finrank aux_sym_7787 W) (Submodule.span_insert_eq_span m)
  · simp only [aux_iff_lem_1391, Set.forall_mem_range, not_exists, not_and', not_not]

private theorem aux_iff_lem_1840 (h : Function.Injective φ) {m m' : ℕ} {o : Fin m → aux_sym_5890 f}
    {v : Fin m → auxDef_13180 g k → aux_sym_5890 f} {v' : Fin m' → auxDef_13180 g k →
      aux_sym_5890 f} {c : AuxNs5881 g k m}
    {c' : AuxNs5881 g k m'} (ho : c.origin = φ ∘ o) (aux_sym_6589 : ∀ i, c.value i = φ ∘ v i) (hv' : ∀ i,
      c'.value i = φ ∘ v' i)
    (S : Finset (auxDef_13180 g k × auxDef_13180 g k)) : AuxNs2020 q d o v v' S ↔ c.AuxNs2020 c' q d S := by
  refine and_congr (by simp only [aux_iff_lem_133, zero_add, Finset.mem_coe]) ?_
  simp only [option_iff_lem h]
  rw [exists_comm]
  refine (Equiv.curry _ _ _).exists_congr fun G =>
    exists_and_right.trans (and_congr (exists_congr fun i => ?_) ?_)
  · simp [dotProduct, Fintype.sum_prod_type, apply_ite φ, ho]
  · simp only [Prod.forall (α := S), Subtype.forall, Prod.forall (α := Fin m'), Finset.mem_coe]
    refine forall₄_congr fun p _ i j => ?_
    simp [dotProduct, Fintype.sum_prod_type, apply_ite φ, aux_sym_6589, hv', mul_sub, sub_eq_zero,
      Finset.sum_mul, mul_assoc]

private theorem aux_iff_lem_425 (h : Function.Injective φ) {m : ℕ} {v : Fin m → auxDef_13180 g k →
    aux_sym_5890 f}
    {c : AuxNs5881 g k m} (aux_sym_6589 : ∀ i, c.value i = φ ∘ v i) {r : aux_sym_5890 f} {γ : RingAut aux_sym_7787}
    (hγ : ∀ x, γ (φ x) = φ (aux_sym_114 r x)) (l l' : auxDef_13180 g k) :
      aux_sym_9908 r v l l' ↔ c.aux_sym_9908 γ l l' := by
  simp only [aux_sym_9908, AuxNs5881.aux_sym_9908, aux_sym_6589, Function.comp_apply, hγ, ← map_mul, h.eq_iff]

theorem AuxNs1843.aux_iff_lem_1879 {Z : Finset (aux_sym_5890 f)} (h : AuxNs1843 Z φ)
    {β : Module.Basis (Fin n) ℚ K}
    {κ : Fin n → aux_sym_5890 f} (hκ : ∀ i, φ (κ i) = β i) {x y : AuxNs5020 n g k f} {c c'}
      (hx : x.AuxNs6 φ β c) (hy : y.AuxNs6 φ β c') :
    auxDef_104 Z κ q d x y ↔ c.aux_decl_673 c' K q d := by
  have double (a b : (Fin g → ℤ) × (Fin g → ℤ)) : aux_decl_141 (16 * k * aux_sym_608 g k) a (2 • b) ↔
      ∃ t, a = 2 • (b + (8 * k * aux_sym_608 g k) • t) := by
    simp only [aux_iff_lem_133, smul_add, smul_smul, ← mul_assoc, Nat.reduceMul]
  have swap (S : Finset (auxDef_13180 g k × auxDef_13180 g k)) :
      (S.image Prod.swap : Set (auxDef_13180 g k × auxDef_13180 g k)) = Prod.swap ⁻¹'
        (SetLike.coe S) := by
    rw [Finset.coe_image, Set.image_swap_eq_preimage_swap]
  have aux_sym_940 (S : Finset (auxDef_13180 g k × auxDef_13180 g k)) :
    (∀ r ∈ Z, (∀ i, aux_sym_114 r (κ i) = κ i) →
      ∀ p ∈ S, ∃ p' ∈ S, aux_sym_9908 r x.2.1.2 p.1 p'.1 ∧ aux_sym_9908 r y.2.1.2 p.2 p'.2) ↔
        ∀ γ : auxDef_1946 K, ∀ p ∈ S, ∃ p' ∈ S, c.aux_sym_9908 γ.1 p.1 p'.1 ∧
          c'.aux_sym_9908 γ.1 p.2 p'.2 := by
    refine ⟨fun H γ => ?_, fun H r hr fix => ?_⟩
    · obtain ⟨r, hr, hγ⟩ := h.restrict γ.1
      simpa only [aux_iff_lem_425 h.injective hx.2.1 hγ, aux_iff_lem_425 h.injective hy.2.1 hγ] using
        H r hr fun i => h.injective (by rw [← hγ, hκ, γ.2 _ (β i).2])
    · obtain ⟨-, γ, hγ⟩ := h.extend r hr
      simp only [aux_iff_lem_425 h.injective hx.2.1 hγ, aux_iff_lem_425 h.injective hy.2.1 hγ]
      exact H ⟨γ, mem_of_subalgebra_lem_14 β (AlgHom.equalizer γ.toRingHom.toRatAlgHom (.id ℚ aux_sym_7787)) fun i =>
        show γ (β i) = β i by rw [← hκ, hγ, fix]⟩
  simp only [auxDef_104, double, aux_sym_940, aux_iff_lem_1840 h.injective hx.1 hx.2.1 hy.2.1,
    aux_iff_lem_1840 h.injective hy.1 hy.2.1 hx.2.1, swap]
  refine ⟨fun ⟨S, a, b, c, d, e⟩ => ⟨S, a, b, c, d, e⟩, fun ⟨S, l⟩ => ?_⟩
  obtain ⟨S, rfl⟩ := S.toFinite.exists_finset_coe
  exact ⟨S, l.zero, l.double, l.aux_sym_940, l.forward, l.backward⟩

theorem AuxNs2861.aux_injective_lem_381 : Function.Injective (AuxNs2861.auxDef_281 (n := n)) := by
  intro x y e
  obtain ⟨a, b⟩ := Prod.ext_iff.1 (Encodable.encode_injective e)
  exact Prod.ext (List.ofFn_injective.list_map a)
    ((List.ofFn_injective.prodMap Function.injective_id).list_map.list_map b)

theorem mem_of_finset_lem_5 {S : Finset (Finset (AuxNs2861 n))} (h : S.Nonempty) : finsetDef_200 S ∈ S := by
  obtain ⟨o, ho, least⟩ := S.exists_min_image (fun o => ∑ x ∈ o, 2 ^ x.auxDef_281) h
  have sum (a : Finset (AuxNs2861 n)) : ∑ i ∈ a.image AuxNs2861.auxDef_281, 2 ^ i = ∑ x ∈ a, 2 ^ x.auxDef_281 :=
    Finset.sum_image AuxNs2861.aux_injective_lem_381.injOn
  rwa [finsetDef_200, Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨ho, least⟩, fun a ha =>
    ?_⟩,
    Finset.singleton_biUnion]
  rw [Finset.mem_filter] at ha
  exact Finset.image_injective AuxNs2861.aux_injective_lem_381 (Finset.geomSum_injective le_rfl
    ((sum a).trans (((ha.2 o ho).antisymm (least a ha.1)).trans (sum o).symm)))

end AuxNs4304.AuxNs2639
