import Proofs.MvPolynomial.MvpolyComplexEq2
noncomputable section
namespace aux_sym_5167.aux_sym_7037
namespace AuxNs1324
open MvPolynomial AuxNs6291
open scoped Classical

theorem complex_card_le_of_finset_lem_2 (h_step_28935 : auxDef_4562) {K : Type} [Field K] [Algebra ℂ K] [AuxNs699 ℂ K] {ι : Type} (s : Finset ι)
    (f : ι → K) (c : ℕ) (h : ∀ i, aux_sym_7568 ℂ (f i) ≤ c) : aux_sym_7568 ℂ (∑ i ∈ s, f i) ≤ s.card * c := by
  induction s using Finset.induction_on with
  | empty => simpa using (h_step_28935 ℂ K).const 0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    exact ((h_step_28935 ℂ K).add _ _).trans (by linarith [h j])

theorem complex_card_le_of_finset_lem (h_step_28935 : auxDef_4562) {K : Type} [Field K] [Algebra ℂ K] [AuxNs699 ℂ K] {ι : Type} (s : Finset ι)
    (f : ι → K) (c : ℕ) (h : ∀ i, aux_sym_7568 ℂ (f i) ≤ c) : aux_sym_7568 ℂ (∏ i ∈ s, f i) ≤ s.card * c := by
  induction s using Finset.induction_on with
  | empty => simpa using (h_step_28935 ℂ K).const 1
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    exact ((h_step_28935 ℂ K).mul _ _).trans (by linarith [h j])

theorem eq_of_finset_lem_91 {ι K : Type} (S f : Finset ι → K) (op : K → K → K) (g : ι → K) (h0 : f ∅ = S ∅)
    (hS : ∀ s j, j ∉ s → S (insert j s) = op (S s) (g j)) (hf : ∀ s j, j ∉ s → f (insert j s) = op (f s) (g j)) :
    f = S := by
  funext s
  induction s using Finset.induction_on with
  | empty => exact h0
  | insert j s hj ih => rw [hf _ _ hj, ih, hS _ _ hj]

section
variable (hD : MvpolyComplexAevalStruct) (hT : MvpolyMatrixDetStruct2) (hK : AlgHomComplexStruct)
variable {Γ : AuxStruct121} {C : ∀ π, Γ.X π → AuxNs3853}
include hD hT hK

omit hT in
theorem finset_of_complex_lem (hC : AuxNs4528 Γ C) {J : Γ.P → Type} [∀ π, Fintype (J π)] (aux_sym_5952 : AuxNs1384 J) {φ : ∀ π x, J π → (C π x).K}
    (hφ : AuxNs5427 Γ C J φ) (S : ∀ π x, Finset (J π) → (C π x).K) (op : ∀ π x, (C π x).K → (C π x).K → (C π x).K)
    (aux_sym_9255 : ∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ) a b, AuxNs3672 Γ' (ρ.aux_decl_235 C) a → AuxNs3672 Γ' (ρ.aux_decl_235 C) b →
      AuxNs3672 Γ' (ρ.aux_decl_235 C) fun π x => op (ρ.par π) (ρ.pt x) (a π x) (b π x))
    (hu : ∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ), AuxNs3672 Γ' (ρ.aux_decl_235 C) fun π x => S (ρ.par π) (ρ.pt x) ∅)
    (hs : ∀ π x s j, j ∉ s → S π x (insert j s) = op π x (S π x s) (φ π x j))
    {e : Γ.P → ℕ} (aux_sym_7413 : AuxNs5212 e) (hb : ∀ π x s, aux_sym_7568 ℂ (S π x s) ≤ e π) :
    AuxNs3672 Γ C fun π x => S π x Finset.univ := by
  refine hK.graph hC aux_sym_7413 (fun π x => hb π x _) fun Γ' ρ ψ hψ => ?_
  refine AuxNs111.congr (hK.ex (W := fun π => Finset (J (ρ.par π)))
    (R := fun π x f => f ∅ = S (ρ.par π) (ρ.pt x) ∅ ∧ (∀ sj : Finset (J (ρ.par π)) × J (ρ.par π), sj.2 ∉ sj.1 →
      f (insert sj.2 sj.1) = op (ρ.par π) (ρ.pt x) (f sj.1) (φ (ρ.par π) (ρ.pt x) sj.2)) ∧ ψ π x = f Finset.univ)
    (fun π => e (ρ.par π)) (hC.pull ρ) (aux_sym_7413.comp ρ.aux_sym_939) (fun π x f hf => ⟨f, fun s => ?_, hf⟩)
      fun Γ'' ρ' f hf => ?_)
    fun π x => ⟨fun h => ⟨S (ρ.par π) (ρ.pt x), rfl, fun sj hj => hs _ _ _ _ hj, h⟩, fun ⟨f, h0, h1, h2⟩ => ?_⟩
  · rw [eq_of_finset_lem_91 (S (ρ.par π) (ρ.pt x)) f _ _ hf.1 (fun s j hj => hs _ _ s j hj) fun s j hj => hf.2.1 (s, j) hj]
    exact hb _ _ s
  · have A : AuxNs111 Γ'' fun π x => f π x ∅ = S (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x)) ∅ :=
      hK.eq (hC.pull (ρ'.trans ρ)) (AuxNs5427.aux_lem_373 hf (Hom.aux_sym_169 Γ'') fun _ => ∅) (hu Γ'' (ρ'.trans ρ))
    have B : AuxNs111 Γ'' fun π x => ∀ sj : Finset (J (ρ.par (ρ'.par π))) × J (ρ.par (ρ'.par π)), sj.2 ∉ sj.1 →
        f π x (insert sj.2 sj.1) = op (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x)) (f π x sj.1)
          (φ (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x)) sj.2) :=
      hD.fld_1068 (AuxNs1384.aux_decl_100 (AuxNs1384.aux_lem_457 (aux_sym_5952.comp (ρ'.trans ρ).aux_sym_939)) (aux_sym_5952.comp (ρ'.trans ρ).aux_sym_939)) fun h_step_47682 h_step_5528 sj =>
        AuxNs111.congr (hD.imp (hD.pure (Γ := h_step_47682) fun π => (sj π).2 ∉ (sj π).1)
          (hK.eq (hC.pull (h_step_5528.trans (ρ'.trans ρ))) (AuxNs5427.aux_lem_373 hf h_step_5528 fun π => insert (sj π).2 (sj π).1)
            (aux_sym_9255 h_step_47682 (h_step_5528.trans (ρ'.trans ρ)) _ _ (AuxNs5427.aux_lem_373 hf h_step_5528 fun π => (sj π).1)
              (AuxNs5427.aux_lem_373 hφ (h_step_5528.trans (ρ'.trans ρ)) fun π => (sj π).2)))) fun _ _ => Iff.rfl
    have aux_sym_2428 : AuxNs111 Γ'' fun π x => ψ (ρ'.par π) (ρ'.pt x) = f π x Finset.univ :=
      hK.eq (hC.pull (ρ'.trans ρ)) (hψ.pull ρ') (AuxNs5427.aux_lem_373 hf (Hom.aux_sym_169 Γ'') fun _ => Finset.univ)
    exact AuxNs111.congr (hD.and A (hD.and B aux_sym_2428)) fun _ _ => Iff.rfl
  · rw [h2, eq_of_finset_lem_91 (S (ρ.par π) (ρ.pt x)) f _ _ h0 (fun s j hj => hs _ _ s j hj) fun s j hj => h1 (s, j) hj]

theorem sum_lem_26 (h_step_28935 : auxDef_4562) (hC : AuxNs4528 Γ C) {J : Γ.P → Type} [∀ π, Fintype (J π)] (aux_sym_5952 : AuxNs1384 J)
    {φ : ∀ π x, J π → (C π x).K} (hφ : AuxNs5427 Γ C J φ) : AuxNs3672 Γ C fun π x => ∑ j, φ π x j := by
  obtain ⟨c, aux_sym_6077, hc⟩ := hφ.1
  obtain ⟨c', h_step_53828, hc'⟩ := aux_sym_6077.aux_sym_250
  exact finset_of_complex_lem hD hK hC aux_sym_5952 hφ (fun π x s => ∑ j ∈ s, φ π x j) (fun _ _ a b => a + b)
    (fun _ ρ _ _ ha hb => hK.add (hC.pull ρ) ha hb)
    (fun _ ρ => AuxNs3672.congr (aux_lem_19200 hT hK (hC.pull ρ)) fun _ _ => Finset.sum_empty)
    (fun π x s j hj => by rw [Finset.sum_insert hj, add_comm]) (aux_sym_5952.2.mul h_step_53828) fun π x s =>
      (complex_card_le_of_finset_lem_2 h_step_28935 s _ _ fun j => (hc ⟨π, j⟩ x).trans (hc' π j)).trans
        (Nat.mul_le_mul_right _ ((Finset.card_le_univ s).trans Nat.card_eq_fintype_card.ge))

theorem prod_lem_55 (h_step_28935 : auxDef_4562) (hC : AuxNs4528 Γ C) {J : Γ.P → Type} [∀ π, Fintype (J π)] (aux_sym_5952 : AuxNs1384 J)
    {φ : ∀ π x, J π → (C π x).K} (hφ : AuxNs5427 Γ C J φ) : AuxNs3672 Γ C fun π x => ∏ j, φ π x j := by
  obtain ⟨c, aux_sym_6077, hc⟩ := hφ.1
  obtain ⟨c', h_step_53828, hc'⟩ := aux_sym_6077.aux_sym_250
  exact finset_of_complex_lem hD hK hC aux_sym_5952 hφ (fun π x s => ∏ j ∈ s, φ π x j) (fun _ _ a b => a * b)
    (fun _ ρ _ _ ha hb => hK.mul (hC.pull ρ) ha hb)
    (fun _ ρ => AuxNs3672.congr (aux_sym_5332 hT hK (hC.pull ρ)) fun _ _ => Finset.prod_empty)
    (fun π x s j hj => by rw [Finset.prod_insert hj, mul_comm]) (aux_sym_5952.2.mul h_step_53828) fun π x s =>
      (complex_card_le_of_finset_lem h_step_28935 s _ _ fun j => (hc ⟨π, j⟩ x).trans (hc' π j)).trans
        (Nat.mul_le_mul_right _ ((Finset.card_le_univ s).trans Nat.card_eq_fintype_card.ge))

theorem aux_lem_2773 (h_step_28935 : auxDef_4562) (hC : AuxNs4528 Γ C) {φ : ∀ π x, (C π x).K} (hφ : AuxNs3672 Γ C φ) {n : Γ.P → ℕ}
    (aux_sym_5630 : AuxNs5212 n) : AuxNs3672 Γ C fun π x => φ π x ^ n π :=
  AuxNs3672.congr (prod_lem_55 hD hT hK h_step_28935 hC (AuxNs1384.fin aux_sym_5630) (φ := fun π x _ => φ π x) (AuxNs5427.intro fun _ ρ _ => hφ.pull ρ))
    fun _ _ => (Fin.prod_const _ _).symm

theorem aux_lem_8220 (h_step_28935 : auxDef_4562) (hC : AuxNs4528 Γ C) {φ : ∀ π x, (C π x).K} (hφ : AuxNs3672 Γ C φ) {n : Γ.P → ℤ}
    (aux_sym_5630 : AuxNs5212 n) : AuxNs3672 Γ C fun π x => φ π x ^ n π :=
  AuxNs3672.congr (hK.mul hC (aux_lem_2773 hD hT hK h_step_28935 hC hφ (aux_sym_5630.aux_lem_505.aux_sym_224 fun π => by omega))
    (hK.inv hC (aux_lem_2773 hD hT hK h_step_28935 hC hφ (aux_sym_5630.aux_lem_505.aux_sym_224 fun π => by omega)))) fun _ _ => aux_eq_lem_8931 _ _

theorem aeval_of_complex_lem (h_step_28935 : auxDef_4562) (hC : AuxNs4528 Γ C) {φ ψ : ∀ π x, (C π x).K} {y : ∀ π, Γ.X π → ℕ × ℕ → ℂ}
    {D : Γ.P → ℕ} (aux_sym_8498 : AuxNs5212 D) (hφ : AuxNs3672 Γ C φ) (hψ : AuxNs3672 Γ C ψ) (hy : AuxNs3301 Γ (fun _ => ℕ × ℕ) y) :
    AuxNs3672 Γ C fun π x => aeval ![φ π x, ψ π x] (aux_sym_5331 (D π) (y π x)) := by
  have aux_sym_5952 : AuxNs1384 fun π => Fin (D π + 1) × Fin (D π + 1) :=
    (AuxNs1384.fin (aux_sym_8498.add (AuxNs5212.const 1))).aux_decl_100 (AuxNs1384.fin (aux_sym_8498.add (AuxNs5212.const 1)))
  refine AuxNs3672.congr (sum_lem_26 hD hT hK h_step_28935 hC aux_sym_5952 (φ := fun π x j => algebraMap ℂ _ (y π x ((j.1 : ℕ), (j.2 : ℕ))) *
    φ π x ^ (j.1 : ℕ) * ψ π x ^ (j.2 : ℕ)) (AuxNs5427.intro fun Γ' ρ j => ?_)) fun π x => ?_
  · have t1 : AuxNs5212 fun π => ((j π).1 : ℕ) := (aux_sym_8498.comp ρ.aux_sym_939).aux_sym_224 fun π => Nat.lt_succ_iff.mp (j π).1.isLt
    have t2 : AuxNs5212 fun π => ((j π).2 : ℕ) := (aux_sym_8498.comp ρ.aux_sym_939).aux_sym_224 fun π => Nat.lt_succ_iff.mp (j π).2.isLt
    exact hK.mul (hC.pull ρ) (hK.mul (hC.pull ρ) (hK.const (hC.pull ρ)
      (AuxNs3301.aux_lem_373 hy ρ fun π => (((j π).1 : ℕ), ((j π).2 : ℕ)))) (aux_lem_2773 hD hT hK h_step_28935 (hC.pull ρ) (hφ.pull ρ) t1))
        (aux_lem_2773 hD hT hK h_step_28935 (hC.pull ρ) (hψ.pull ρ) t2)
  · simp only [aux_sym_5331, map_sum, map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    rw [Finset.sum_product, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]

end
end AuxNs1324
end aux_sym_5167.aux_sym_7037

