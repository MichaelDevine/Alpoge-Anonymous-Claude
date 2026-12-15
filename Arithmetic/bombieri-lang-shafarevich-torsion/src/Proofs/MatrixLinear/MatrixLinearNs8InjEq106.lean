module
public import Proofs.PolynomialRings.MatrixLinearNs8PolynomialRingsStruct128

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

open MvPolynomial MatrixLinearNs2248

variable {ι B : Type*} [CommRing B]

private theorem inj_eq_lem_106 : Function.Injective (matrixLinearDef_472 ι) :=
  fun _ _ h => Finsupp.ext fun i => by simpa [matrixLinearDef_472] using congrFun h i

private theorem mvpoly_poly_inj_eq_lem_20 : Function.Injective (mvpolyPolyDef_992 ι B) :=
  AddMonoidAlgebra.mapDomain_injective inj_eq_lem_106

private theorem coeff_eq_of_mvpoly_poly_lem_206 (p : MvPolynomial ι B) (d : ι →₀ ℕ) :
    (mvpolyPolyDef_992 ι B p).coeff (matrixLinearDef_472 ι d) = p.coeff d :=
  Finsupp.mapDomain_apply_of_injective inj_eq_lem_106 _ _

private theorem matrix_linear_le_of_mvpoly_poly_lem_22 {p : MvPolynomial ι B} {a : ι → ℤ}
    (ha : a ∈ (mvpolyPolyDef_992 ι B p).coeff.support) (i : ι) : 0 ≤ a i := by
  classical
  obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
  exact Int.natCast_nonneg (d i)

private theorem combinatorics_graph_exists_of_supp_coeff_lem [Finite ι] (f : matrixLinearDef_856 ι B)
    (hf : ∀ a ∈ f.coeff.support, ∀ i, 0 ≤ a i) : ∃ p, mvpolyPolyDef_992 ι B p = f := by
  refine ⟨AddMonoidAlgebra.comapDomain _ inj_eq_lem_106 f,
    AddMonoidAlgebra.mapDomain_comapDomain (fun a ha => ?_) _⟩
  refine ⟨Finsupp.equivFunOnFinite.symm fun i => (a i).toNat, funext fun i => ?_⟩
  simp [matrixLinearDef_472, hf a ha i]

private theorem submodule_le_of_mvpoly_poly_lem [Fintype ι] {p : MvPolynomial ι B} {k : ℤ}
    (h : IsSuppCoeffSumMemPred k (mvpolyPolyDef_992 ι B p)) :
    p ∈ (if 0 ≤ k then homogeneousSubmodule ι B k.toNat else ⊥) := by
  have hsum : ∀ d : ι →₀ ℕ, p.coeff d ≠ 0 → ((Finsupp.degree d : ℕ) : ℤ) = k := fun d hd => by
    rw [← h _ (by rwa [Finsupp.mem_support_iff, coeff_eq_of_mvpoly_poly_lem_206]), Finsupp.degree_eq_sum]
    simp [matrixLinearDef_472]
  split_ifs with hk
  · rw [mem_homogeneousSubmodule]
    intro d hd
    change Finsupp.weight (fun _ => 1) d = _
    rw [← Finsupp.degree_eq_weight_one]
    have := hsum d hd
    omega
  · rw [Submodule.mem_bot]
    ext d
    by_contra hd
    have := hsum d hd
    omega

private theorem supp_coeff_mem_lem_6 {b a : ι → ℤ} {f : matrixLinearDef_856 ι B}
    (ha : a ∈ (AddMonoidAlgebra.single b 1 * f).coeff.support) : -b + a ∈ f.coeff.support := by
  simpa [Finsupp.mem_support_iff] using ha

theorem matrix_linear_eq_lem_1366 : PolynomialRingsStruct38 := by
  classical
  intro ι B _ _ C j d₀ hex J matrix_eq_zero_lem_168 m w h_step_hyp_23722 hhom hw
  set N₁ : ℕ := (Finset.univ.biUnion fun l => (w l).coeff.support).sup fun a =>
    Finset.univ.sup fun i => (-a i).toNat
  have hN₁ : ∀ l, ∀ a ∈ (w l).coeff.support, ∀ i, -a i ≤ N₁ := fun l a ha i => by
    have h1 : (-a i).toNat ≤ Finset.univ.sup fun i => (-a i).toNat :=
      Finset.le_sup (f := fun i => (-a i).toNat) (Finset.mem_univ i)
    have h2 : (Finset.univ.sup fun i => (-a i).toNat) ≤ N₁ :=
      Finset.le_sup (f := fun a : ι → ℤ => Finset.univ.sup fun i => (-a i).toNat)
        (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, ha⟩)
    omega
  set N : ℕ := N₁ + (d₀ - m).toNat
  set b : ι → ℤ := fun i => if i ∈ J then (N : ℤ) else 0
  set x : matrixLinearDef_856 ι B := AddMonoidAlgebra.single b 1
  have h_sum_hyp_4 : ∑ i, b i = N * J.card := by
    simp [b, Finset.sum_ite_mem, mul_comm]
  set d : ℤ := m + N * J.card
  have sum_le_lem_332 : ∀ l, ∀ a ∈ (x * w l).coeff.support, ∀ i, 0 ≤ a i := fun l a ha i => by
    have ha' := supp_coeff_mem_lem_6 ha
    by_cases hi : i ∈ J
    · have := hN₁ l _ ha' i
      simp only [Pi.add_apply, Pi.neg_apply, b, hi, ite_true] at this
      omega
    · have := h_step_hyp_23722 l _ ha' i hi
      simpa [b, hi] using this
  have h_step_hyp_18500 : ∀ l, IsSuppCoeffSumMemPred (d - C.twist (j + 1) l) (x * w l) := fun l a ha => by
    have := hhom l _ (supp_coeff_mem_lem_6 ha)
    simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      h_sum_hyp_4, MatrixLinearNs2248.mvpolyPolySubmoduleDef] at this
    omega
  choose p hp using fun l => combinatorics_graph_exists_of_supp_coeff_lem (x * w l) (sum_le_lem_332 l)
  have hpx : mvpolyPolyDef_992 ι B ∘ p = x • w := funext fun l => hp l
  have hpd : d₀ ≤ d := by
    have : 1 ≤ J.card := Finset.card_pos.2 matrix_eq_zero_lem_168
    have : (N : ℤ) ≤ N * J.card := le_mul_of_one_le_right (by positivity) (by exact_mod_cast this)
    omega
  have h_mem_hyp_816 : p ∈ C.abs_exists_lem_108 (j + 1) d := Submodule.mem_pi.2 fun l _ => by
    exact submodule_le_of_mvpoly_poly_lem (by rw [hp l]; exact h_step_hyp_18500 l)
  have h_mem_hyp_2200 : (C.diff j).mulVec p = 0 := funext fun k => mvpoly_poly_inj_eq_lem_20 <| by
    rw [RingHom.map_mulVec, hpx, Matrix.mulVec_smul, hw, smul_zero]
    simp
  obtain ⟨u₀, h_ne_zero_hyp_810⟩ := hex d hpd p h_mem_hyp_816 h_mem_hyp_2200
  refine ⟨AddMonoidAlgebra.single (-b) (1 : B) • (mvpolyPolyDef_992 ι B ∘ u₀), fun l a ha i hi => ?_, ?_⟩
  · have := matrix_linear_le_of_mvpoly_poly_lem_22 (supp_coeff_mem_lem_6 ha) i
    simpa [b, hi] using this
  · have mvpoly_poly_coeff_eq_lem_106 : ((C.diff (j + 1)).map (mvpolyPolyDef_992 ι B)).mulVec (mvpolyPolyDef_992 ι B ∘ u₀) =
        mvpolyPolyDef_992 ι B ∘ p := funext fun k => by rw [← RingHom.map_mulVec, h_ne_zero_hyp_810]; rfl
    rw [Matrix.mulVec_smul, mvpoly_poly_coeff_eq_lem_106, hpx, smul_smul, AddMonoidAlgebra.single_mul_single,
      neg_add_cancel, mul_one, ← AddMonoidAlgebra.one_def, one_smul]

end Arithmetic2.AbelianHeights.MatrixLinearNs8
