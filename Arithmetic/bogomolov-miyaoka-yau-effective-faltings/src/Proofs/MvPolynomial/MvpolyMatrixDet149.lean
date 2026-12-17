import Proofs.MvPolynomial.MvpolyComplexAeval5
noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs870
open aux_sym_5167.aux_sym_7037 MvPolynomial
open scoped Classical

def finsetDef_37 {α : Type} (h : Finite α) : Finset α := @Finset.univ _ (@Fintype.ofFinite _ h)

variable (aux_sym_4553 : V.aux_sym_7037.AuxNs3435) (D : MvpolyComplexAevalStruct) {Γ : AuxStruct121}
include aux_sym_4553 D

theorem sum_mem_of_complex_finset_lem_6 {K : Γ.P → Type} (s : ∀ π, Finset (K π)) (hs : AuxNs5212 fun π => (s π).card)
    {φ : ∀ π, Γ.X π → K π → ℂ} (h : AuxNs3301 Γ K φ) : AuxNs3931 Γ fun π x => ∑ k ∈ s π, φ π x k :=
  (aeval_of_mvpoly_complex_lem aux_sym_4553 D (fun π => ∑ k ∈ s π, X k) (of_mvpoly_lem_325 (g := fun π => 1 + (s π).card) ((AuxNs5212.const 1).add hs)
    fun π => sum_lem_81 aux_sym_4553 _ _ fun k _ => aux_sym_768 aux_sym_4553 k) h).congr fun _ _ => by simp

theorem prod_mem_of_complex_finset_lem_4 {K : Γ.P → Type} (s : ∀ π, Finset (K π)) (hs : AuxNs5212 fun π => (s π).card)
    {φ : ∀ π, Γ.X π → K π → ℂ} (h : AuxNs3301 Γ K φ) : AuxNs3931 Γ fun π x => ∏ k ∈ s π, φ π x k :=
  (aeval_of_mvpoly_complex_lem aux_sym_4553 D (fun π => ∏ k ∈ s π, X k) (of_mvpoly_lem_325 (g := fun π => (s π).card * 1) (hs.mul (.const 1))
    fun π => aux_lem_18845 aux_sym_4553 _ _ fun k _ => aux_sym_768 aux_sym_4553 k) h).congr fun _ _ => by simp

theorem sum_mem_of_complex_finset_lem_11 {J : Γ.P → Type} {s : ∀ π, Finset (J π)} {φ : ∀ π, Γ.X π → J π → ℂ} (hs : AuxNs5212 fun π => (s π).card)
    (h : ∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ) (j : ∀ π, J (ρ.par π)), (∀ π, j π ∈ s (ρ.par π)) →
      AuxNs3931 Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) : AuxNs3931 Γ fun π x => ∑ j ∈ s π, φ π x j :=
  (sum_mem_of_complex_finset_lem_6 aux_sym_4553 D (K := fun π => s π) (fun _ => Finset.univ) (hs.aux_sym_224 fun _ => by simp)
    (φ := fun π x k => φ π x k.1) (AuxNs3301.intro fun Γ' ρ k => h Γ' ρ (fun π => (k π).1) fun π => (k π).2)).congr
    fun π x => (Finset.sum_coe_sort (s π) (φ π x)).symm

theorem prod_mem_of_complex_finset_lem_13 {J : Γ.P → Type} {s : ∀ π, Finset (J π)} {φ : ∀ π, Γ.X π → J π → ℂ} (hs : AuxNs5212 fun π => (s π).card)
    (h : ∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ) (j : ∀ π, J (ρ.par π)), (∀ π, j π ∈ s (ρ.par π)) →
      AuxNs3931 Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) : AuxNs3931 Γ fun π x => ∏ j ∈ s π, φ π x j :=
  (prod_mem_of_complex_finset_lem_4 aux_sym_4553 D (K := fun π => s π) (fun _ => Finset.univ) (hs.aux_sym_224 fun _ => by simp)
    (φ := fun π x k => φ π x k.1) (AuxNs3301.intro fun Γ' ρ k => h Γ' ρ (fun π => (k π).1) fun π => (k π).2)).congr
    fun π x => (Finset.prod_coe_sort (s π) (φ π x)).symm

theorem det_of_matrix_complex_lem_12 {n : Γ.P → ℕ} {M : ∀ π, Γ.X π → Matrix (Fin (n π)) (Fin (n π)) ℂ} (hn : AuxNs5212 n)
    (h : AuxNs3301 Γ (fun π => Fin (n π) × Fin (n π)) fun π x j => M π x j.1 j.2) : AuxNs3931 Γ fun π x => (M π x).det :=
  (aeval_of_mvpoly_complex_lem aux_sym_4553 D (fun π => (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin (n π) × Fin (n π)) ℤ)).det)
    (of_mvpoly_lem_325 (g := fun π => n π * (1 + n π)) (hn.mul ((AuxNs5212.const 1).add hn)) fun π => by
      simpa using det_card_of_mvpoly_lem_4 aux_sym_4553 (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin (n π) × Fin (n π)) ℤ))
        fun i j => by simpa using aux_sym_768 aux_sym_4553 (i, j)) h).congr fun π x => by
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp

theorem sum_mem_of_complex_lem_2 {K : Γ.P → Type} (hK : AuxNs1384 K) {φ : ∀ π, Γ.X π → K π → ℂ} (h : AuxNs3301 Γ K φ) :
    AuxNs3931 Γ fun π x => ∑ k ∈ finsetDef_37 (hK.1 π), φ π x k :=
  sum_mem_of_complex_finset_lem_6 aux_sym_4553 D _ (hK.2.aux_sym_224 fun π => by
    letI := hK.1 π
    letI : Fintype (K π) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact le_of_eq Finset.card_univ) h

theorem lin_indep_complex_lem_10 {I J : Γ.P → Type} {a : ∀ π, Γ.X π → I π → J π → ℂ} (hI : AuxNs1384 I) (aux_sym_5952 : AuxNs1384 J)
    (ha : AuxNs3301 Γ (fun π => I π × J π) fun π x j => a π x j.1 j.2) :
    AuxNs111 Γ fun π x => LinearIndependent ℂ (a π x) := by
  refine (D.complex_fld_5 (W := I)
    (R := fun π x g => (∀ j, ∑ i ∈ finsetDef_37 (hI.1 π), g i * a π x i j = 0) → ∀ i, g i = 0)
    fun Γ' ρ c hc => D.imp (D.fld_1068 (aux_sym_5952.comp ρ.aux_sym_939) fun Γ'' ρ' j =>
      eq_of_complex_lem_517 D (sum_mem_of_complex_lem_2 aux_sym_4553 D (hI.comp (ρ'.trans ρ).aux_sym_939) (AuxNs3301.intro fun h_step_32897 h_step_5723 i =>
        of_complex_lem_317 aux_sym_4553 D (hc.aux_lem_373 (h_step_5723.trans ρ') i) (ha.aux_lem_373 ((h_step_5723.trans ρ').trans ρ) fun π => (i π, j (h_step_5723.par π)))))
        (complex_lem_99 aux_sym_4553 D))
      (D.fld_1068 (hI.comp ρ.aux_sym_939) fun Γ'' ρ' i => eq_of_complex_lem_517 D (hc.aux_lem_373 ρ' i) (complex_lem_99 aux_sym_4553 D))).congr fun π x => ?_
  letI := hI.1 π
  letI : Fintype (I π) := Fintype.ofFinite _
  rw [Fintype.linearIndependent_iff]
  refine forall_congr' fun g => imp_congr ?_ Iff.rfl
  simp only [funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rfl

end aux_sym_5167.aux_sym_7037.AuxNs870
