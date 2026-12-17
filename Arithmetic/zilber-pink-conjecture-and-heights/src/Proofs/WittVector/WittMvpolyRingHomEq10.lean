import Proofs.WittVector.WittMvpolySubmodule7

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
open aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3496 MvPolynomial

namespace AuxNs6877

variable {p : ℕ} [Fact p.Prime]

theorem witt_eq_lem_34 {S : Type} [CommRing S] (i : ℕ) (z : ℤ) :
    wittDef_14 p i (z : WittVector p S) = z :=
  Function.iterate_fixed (map_intCast _ z) i

theorem witt_finset_eq_of_alg_hom_lem {ι : Type} [Fintype ι] {dep : ι → ℕ} {c : ℕ → ℕ} {K A E : Type} [Field K] [CommRing A]
    [Algebra K A] [Ring E] [Algebra K E] {t : aux_sym_87 (auxDef_1572 dep) →₀ E} {f : A →ₐ[K] E} {n : aux_sym_384 dep → ℕ → A} {M : ℕ}
    (h : ∀ x : aux_sym_3628 p (aux_sym_384 dep) K, val t x =
      f (∏ β, ∏ i ∈ Finset.range M, wittFinsetCoeffDef_4 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittDef_14 p i (x β))) (n β i)))
    (z : aux_sym_384 dep → ℤ) :
    val t (wittDef_21 p K z) = f (∏ β, ∏ i ∈ Finset.range M, wittFinsetCoeffDef_4 c (β.1.2 + 1) (z β : WittVector p A) (n β i)) := by
  rw [h]
  refine congrArg f (Finset.prod_congr rfl fun β _ => Finset.prod_congr rfl fun i _ => ?_)
  rw [wittDef_21, witt_eq_lem_34, map_intCast]

theorem witt_alg_hom_lem_7 {ι : Type} [Fintype ι] {dep : ι → ℕ} {c : ℕ → ℕ} {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (ν : ι → ℕ → A) (y : aux_sym_3628 p ι K) :
    aeval (fun β : aux_sym_384 dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)) (auxDef_253 dep c K y) =
      ∏ β : aux_sym_384 dep, wittFinsetCoeffDef_4 c (dep β.1.1)
        (WittVector.map (algebraMap K A) (wittDef_14 p (dep β.1.1 - 1 - β.1.2) (y β.1.1)))
        (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) := by
  rw [auxDef_253, map_prod]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← RingHom.coe_coe, witt_eq_of_ring_hom_lem_11, RingHom.coe_coe, aeval_X]
  congr 1
  ext k
  simp [WittVector.map_coeff]

end AuxNs6877

open AuxNs6877 in
theorem aux_lem_8441 (h1 : AuxNs4639) (h2 : wittPrimeDef_10) (h3 : wittAlgHomPrimeDef_2) (h4 : AuxNs1193) (h5 : AuxNs5610) :
    AuxNs6877 := by
  intro p _ ι _ _ dep K _ _ _ _ c hc E _ _ D t ht h_step_26491
  obtain ⟨A, _, _, f, T, hf, hT, hcoeff, aux_sym_1515⟩ := ht.aux_eq_lem_93
  obtain ⟨n, M, h, hM, h_step_14291⟩ := h1 p dep c K A E D t ht f T hc h_step_26491 hf hT hcoeff aux_sym_1515
  obtain ⟨M', ν, g⟩ := h.aux_exists_lem_304 hc
  refine ⟨_, _, aeval_of_witt_finset_lem hc h g hM (witt_finset_eq_of_alg_hom_lem h_step_14291), fun x y hxy => ?_⟩
  have hR : AuxStruct45 fun u w : aux_sym_384 dep → ℕ => ∀ β, w β ≤ u β :=
    ⟨fun _ => le_rfl, fun _ _ _ _ h h' β => add_le_add (h β) (h' β)⟩
  refine ⟨f (∏ β, wittAlgHomFinsetDef c D n β (x β)), (iff_of_alg_hom_lem_17 ht).1 ?_, ?_⟩
  · have := (aux_sym_425 ht f).prod_mem_lem hR Finset.univ (a := fun β => Pi.single β (2 * p ^ (D + β.1.2)))
      (x := fun β => wittAlgHomFinsetDef c D n β (x β)) fun β _ => (aux_sym_425 ht f).mono (fun w hw γ => by
        by_cases e : γ = β
        · simpa [e] using hw.1
        · simp [hw.2 γ e]) (h2 p dep c K A (aux_sym_425 ht f) D n h hc β (x β))
    rwa [Finset.univ_sum_single fun β : aux_sym_384 dep => 2 * p ^ (D + β.1.2)] at this
  · rw [AlgHom.comp_apply, witt_alg_hom_lem_7, h_step_14291, ← map_mul, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun β _ => h3 p dep c K A (aux_sym_425 ht f) D n h hc β (x β) M (hM β),
      ← h4 p dep c K A (aux_sym_425 ht f) D n h hc y x hxy, ← map_sub]
    exact (iff_of_alg_hom_lem_17 ht).1 (h5 p dep c K A (aux_sym_425 ht f) D n M' ν g h hc y)

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
