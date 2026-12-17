module
public import Proofs.MvPolynomial.MvpolyMatrixLinearMap

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs41

open MvPolynomial AuxNs5437

variable {ι B : Type*} [CommRing B]

private theorem aux_injective_lem_78 : Function.Injective (auxDef_4238 ι) :=
  fun _ _ h => Finsupp.ext fun i => by simpa [auxDef_4238] using congrFun h i

private theorem aux_injective_lem_260 : Function.Injective (mvpolyRingHomDef_11 ι B) :=
  AddMonoidAlgebra.mapDomain_injective aux_injective_lem_78

private theorem coeff_eq_of_mvpoly_lem_44 (p : MvPolynomial ι B) (d : ι →₀ ℕ) :
    (mvpolyRingHomDef_11 ι B p).coeff (auxDef_4238 ι d) = p.coeff d :=
  Finsupp.mapDomain_apply_of_injective aux_injective_lem_78 _ _

private theorem le_of_mvpoly_coeff_lem_7 {p : MvPolynomial ι B} {a : ι → ℤ}
    (ha : a ∈ (mvpolyRingHomDef_11 ι B p).coeff.support) (i : ι) : 0 ≤ a i := by
  classical
  obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
  exact Int.natCast_nonneg (d i)

private theorem aux_eq_lem_5526 [Finite ι] (f : auxDef_7772 ι B)
    (hf : ∀ a ∈ f.coeff.support, ∀ i, 0 ≤ a i) : ∃ p, mvpolyRingHomDef_11 ι B p = f := by
  refine ⟨AddMonoidAlgebra.comapDomain _ aux_injective_lem_78 f,
    AddMonoidAlgebra.mapDomain_comapDomain (fun a ha => ?_) _⟩
  refine ⟨Finsupp.equivFunOnFinite.symm fun i => (a i).toNat, funext fun i => ?_⟩
  simp [auxDef_4238, hf a ha i]

private theorem le_of_mvpoly_lem_129 [Fintype ι] {p : MvPolynomial ι B} {k : ℤ}
    (h : coeffSumDef_3 k (mvpolyRingHomDef_11 ι B p)) :
    p ∈ (if 0 ≤ k then homogeneousSubmodule ι B k.toNat else ⊥) := by
  have hsum : ∀ d : ι →₀ ℕ, p.coeff d ≠ 0 → ((Finsupp.degree d : ℕ) : ℤ) = k := fun d hd => by
    rw [← h _ (by rwa [Finsupp.mem_support_iff, coeff_eq_of_mvpoly_lem_44]), Finsupp.degree_eq_sum]
    simp [auxDef_4238]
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

private theorem coeff_mem_lem_11 {b a : ι → ℤ} {f : auxDef_7772 ι B}
    (ha : a ∈ (AddMonoidAlgebra.single b 1 * f).coeff.support) : -b + a ∈ f.coeff.support := by
  simpa [Finsupp.mem_support_iff] using ha

theorem aux_lem_3281 : matrixFinsetDef_2 := by
  classical
  intro ι B _ _ C j d₀ hex J aux_sym_5952 m w h_step_21010 hhom hw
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
  set x : auxDef_7772 ι B := AddMonoidAlgebra.single b 1
  have h_step_1406 : ∑ i, b i = N * J.card := by
    simp [b, Finset.sum_ite_mem, mul_comm]
  set d : ℤ := m + N * J.card
  have aux_sym_2555 : ∀ l, ∀ a ∈ (x * w l).coeff.support, ∀ i, 0 ≤ a i := fun l a ha i => by
    have ha' := coeff_mem_lem_11 ha
    by_cases hi : i ∈ J
    · have := hN₁ l _ ha' i
      simp only [Pi.add_apply, Pi.neg_apply, b, hi, ite_true] at this
      omega
    · have := h_step_21010 l _ ha' i hi
      simpa [b, hi] using this
  have h_step_16351 : ∀ l, coeffSumDef_3 (d - C.twist (j + 1) l) (x * w l) := fun l a ha => by
    have := hhom l _ (coeff_mem_lem_11 ha)
    simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      h_step_1406, AuxNs5437.aux_decl_169] at this
    omega
  choose p hp using fun l => aux_eq_lem_5526 (x * w l) (aux_sym_2555 l)
  have hpx : mvpolyRingHomDef_11 ι B ∘ p = x • w := funext fun l => hp l
  have hpd : d₀ ≤ d := by
    have : 1 ≤ J.card := Finset.card_pos.2 aux_sym_5952
    have : (N : ℤ) ≤ N * J.card := le_mul_of_one_le_right (by positivity) (by exact_mod_cast this)
    omega
  have h_step_10060 : p ∈ C.aux_sym_2433 (j + 1) d := Submodule.mem_pi.2 fun l _ => by
    exact le_of_mvpoly_lem_129 (by rw [hp l]; exact h_step_16351 l)
  have h_step_28708 : (C.diff j).mulVec p = 0 := funext fun k => aux_injective_lem_260 <| by
    rw [RingHom.map_mulVec, hpx, Matrix.mulVec_smul, hw, smul_zero]
    simp
  obtain ⟨u₀, h_step_22970⟩ := hex d hpd p h_step_10060 h_step_28708
  refine ⟨AddMonoidAlgebra.single (-b) (1 : B) • (mvpolyRingHomDef_11 ι B ∘ u₀), fun l a ha i hi => ?_, ?_⟩
  · have := le_of_mvpoly_coeff_lem_7 (coeff_mem_lem_11 ha) i
    simpa [b, hi] using this
  · have aux_sym_5060 : ((C.diff (j + 1)).map (mvpolyRingHomDef_11 ι B)).mulVec (mvpolyRingHomDef_11 ι B ∘ u₀) =
        mvpolyRingHomDef_11 ι B ∘ p := funext fun k => by rw [← RingHom.map_mulVec, h_step_22970]; rfl
    rw [Matrix.mulVec_smul, aux_sym_5060, hpx, smul_smul, AddMonoidAlgebra.single_mul_single,
      neg_add_cancel, mul_one, ← AddMonoidAlgebra.one_def, one_smul]

end aux_sym_5167.aux_sym_6953.AuxNs41
