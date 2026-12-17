module
public import Proofs.MvPolynomial.MvpolyPolyMatrix65
public import Proofs.MvPolynomial.MvpolyPolySubmodule16
public import Proofs.MvPolynomial.MvpolyIdealRingHom12
public import Proofs.MvPolynomial.MvpolyLinearMapIdeal3
public import Proofs.MvPolynomial.MvpolyLinearMapLocalizationMem

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs5683

open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 aux_sym_5167.aux_sym_6953 aux_sym_5167.AuxNs256 Fintype
open scoped Nat TensorProduct

variable {g M : ℕ}

def auxDef_13755 (G : ℕ → ℕ) (s N aux_sym_8494 : ℕ) : ℕ := N * aux_sym_8494 * (G (2 * G (G (2 * G s ^ 2))))!

set_option maxHeartbeats 400000 in
theorem mem_of_localization_alg_hom_lem_2 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : auxDef_3832 G) {s : ℕ}
    (T : AuxNs4691 g M) (hs : AuxNs2363 T s) {N : ℕ} (hN : 0 < N) (h_step_38299 : N ∣ (G s)!)
    {F : AuxNs4083 T.cone.auxDef_10237 (auxDef_9557 g) g} (hF : T.aux_decl_738 N F)
    (h_step_40667 : ∀ a, ∃ c, F.coord a = algHomDef_256 M c) (hcard : card F.fld_219 ≤ s) (i : F.Open)
    (a c : F.fld_219) (k L : Type) [Field k] [CommRing L] [Algebra (k ⊗[ℤ] aux_decl_45 (auxDef_9557 g) (F.den i)) L]
    [Algebra (aux_decl_45 (auxDef_9557 g) (F.den i)) L] (S : Submonoid (k ⊗[ℤ] aux_decl_45 (auxDef_9557 g) (F.den i))) [IsLocalization S L]
    (hk : ((G (2 * G (G (2 * G s ^ 2))))! : k) ≠ 0)
    (h_step_27164 : ∀ b : aux_decl_45 (auxDef_9557 g) (F.den i), algebraMap (aux_decl_45 (auxDef_9557 g) (F.den i)) L b = algebraMap (k ⊗[ℤ] aux_decl_45 (auxDef_9557 g) (F.den i)) L (1 ⊗ₜ b))
    (x : aux_sym_7565 (aux_decl_45 (auxDef_9557 g) (F.den i)) F.coord c) (hx : (x : auxDef_9557 g) = F.coord a / F.coord c) :
    (1 : L) ⊗ₜ[aux_decl_45 (auxDef_9557 g) (F.den i)] x ∈ nonZeroDivisors (L ⊗[aux_decl_45 (auxDef_9557 g) (F.den i)] aux_sym_7565 (aux_decl_45 (auxDef_9557 g) (F.den i)) F.coord c) := by
  obtain ⟨τ, _, y, hy, ι, _, w, π, hw, hπ, aux_sym_5181, hl⟩ :=
    mvpoly_ring_hom_ne_zero_of_card_lem hG hT T hs hN h_step_38299 hF h_step_40667 hcard i c
  choose l hla h_step_17229 using hl
  obtain rfl : π (X (l a)) = x := Subtype.ext ((hla a).trans hx.symm)
  have H : ∀ (k' : Type) [Field k'], ((G (2 * G (G (2 * G s ^ 2))))! : k') ≠ 0 →
      (1 : k') ⊗ₜ[ℤ] π (X (l a)) ∈ nonZeroDivisors (k' ⊗[ℤ] aux_sym_7565 (aux_decl_45 (auxDef_9557 g) (F.den i)) F.coord c) :=
    fun k' _ hk' => mem_of_mvpoly_ring_hom_lem_2 hG hT.2.2.1 hT.2.1.2.2.2.2.2.2.1
      (AuxNs1828.mk (auxDef_9557 g) τ y hy) w hw π hπ aux_sym_5181 (l a) (h_step_17229 a) k' hk'
  exact mem_of_localization_alg_hom_lem H k L S hk h_step_27164

theorem mvpoly_poly_eq_zero_of_card_lem {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : auxDef_3832 G) {s : ℕ} (T : AuxNs4691 g M)
    (hs : AuxNs2363 T s) {N : ℕ} (hN : 0 < N) (hN₀ : T.N₀ ∣ N) (h_step_38299 : N ∣ (G s)!)
    {F : AuxNs4083 T.cone.auxDef_10237 (auxDef_9557 g) g} (hF : T.aux_decl_738 N F)
    (h_step_40667 : ∀ a, ∃ c, F.coord a = algHomDef_256 M c) (hcard : card F.fld_219 ≤ s) :
    ∀ p : ℕ, p.Prime → auxDef_13755 G s N F.aux_sym_8494 < p → ∀ (k : Type) [Field k] [CharP k p] (ω : k),
      Polynomial.aeval ω T.Φ = 0 → ∃ (ρ : F.AuxNs353 k) (π : MvPolynomial (T.cone.θ ⊕ T.cone.η) k →ₐ[k] ρ.Red),
        Function.Surjective π ∧ RingHom.ker π = T.cone.auxDef_7928 T.root ω ∧
        (∀ P, ρ.red (T.cone.aux_sym_4193 P) = π (map (Int.castRingHom k) P)) ∧
        ∀ d, ∀ x ∈ ρ.grade d, ∃ P, P.IsWeightedHomogeneous T.cone.aux_sym_257 d ∧ π P = x := by
  classical
  intro p hp hpp k _ _ ω hω
  have hpos : 0 < auxDef_13755 G s N F.aux_sym_8494 :=
    Nat.mul_pos (Nat.mul_pos hN hF.fld_2514) (Nat.factorial_pos _)
  have hcast : ((auxDef_13755 G s N F.aux_sym_8494 : ℕ) : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    exact Nat.not_dvd_of_pos_of_lt hpos hpp
  simp only [auxDef_13755, Nat.cast_mul, ne_eq, mul_eq_zero, not_or] at hcast
  obtain ⟨⟨h_step_35146, h_step_21078⟩, hnk⟩ := hcast
  have h_step_41745 : ¬p ∣ T.N₀ := fun h => h_step_35146 ((CharP.cast_eq_zero_iff k p N).mpr (h.trans hN₀))
  obtain ⟨hprime, hch, hW, -, hreg⟩ := T.fibre p hp h_step_41745 k ω hω
  have hsep : (T.Φ.map (Int.castRingHom k)).Separable := by
    have h := (T.zmod_prime_fld p hp h_step_41745).map (f := ZMod.castHom (dvd_refl p) k)
    rwa [Polynomial.map_map, RingHom.ext_int ((ZMod.castHom (dvd_refl p) k).comp (Int.castRingHom (ZMod p)))
      (Int.castRingHom k)] at h
  have aux_sym_5102 : (T.Φ.map (Int.castRingHom k)).IsRoot ω := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hω
  obtain ⟨e, he, h_step_12634⟩ := T.cone.mvpoly_ideal_ne_zero_of_poly_lem T.poly_aeval_fld hsep aux_sym_5102
  let _ : GradedAlgebra (weightedHomogeneousSubmodule k T.cone.aux_sym_257) := weightedGradedAlgebra k T.cone.aux_sym_257
  have aux_sym_5952 := T.cone.of_mvpoly_lem_96 ω T.fld_2856
  have hden : ∀ i, T.cone.mvpolyIdealRingHomDef_15 T.root ω (F.den i) ≠ 0 := by
    intro i
    rw [hF.den_eq, AuxNs4691.aux_decl_360, Cone.mvpoly_ideal_lem_16]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap k _).injective).mpr h_step_35146)
      fun h => hch _ (T.fld_2481 _) (Ideal.Quotient.eq_zero_iff_mem.mp h)
  refine ⟨{
    Red := MvPolynomial (T.cone.θ ⊕ T.cone.η) k ⧸ T.cone.auxDef_7928 T.root ω
    red := T.cone.mvpolyIdealRingHomDef_15 T.root ω
    grade := submoduleIdealDef_6 (weightedHomogeneousSubmodule k T.cone.aux_sym_257) (T.cone.auxDef_7928 T.root ω)
    aux_sym_6678 := submoduleIdealDef _ _ aux_sym_5952
    fld_630 := ?adjoin
    aux_sym_9511 := ?h_step_45796
    fld_1251 := h_step_21078
    fld_2237 := hden
    fld_1211 := ?jacobian
    aux_sym_871 := ?aux_sym_871
    regular := ?regular }, Ideal.Quotient.mkₐ k _, Ideal.Quotient.mkₐ_surjective k _, Ideal.Quotient.mkₐ_ker k _,
    fun P => rfl, fun d c hc => T.cone.ideal_eq_of_mvpoly_lem_8 hc⟩
  case adjoin =>
    rw [eq_top_iff]
    rintro y -
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction G using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
      exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact Subalgebra.add_mem _ hp hq
    | mul_X p v hp =>
      rw [map_mul]
      exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨T.cone.aux_sym_4193 (X v), by
        rw [Cone.mvpoly_ideal_eq_lem_19, MvPolynomial.map_X]⟩)
  case h_step_45796 =>
    intro d r hr
    obtain ⟨G, hG, rfl⟩ := T.mvpoly_eq_of_ring_hom_alg_hom_lem hF.fld_1443 hr
    exact Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ k _).toLinearMap)
      ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr (of_mvpoly_ring_hom_lem_9 _ hG))
  case jacobian =>
    intro f
    rw [hF.aux_sym_3578, Cone.mvpoly_ideal_eq_lem_19]
    exact fun h => hW _ (hF.aux_sym_10482 f).2 (Ideal.Quotient.eq_zero_iff_mem.mp h)
  case aux_sym_871 =>
    intro x y hy hxy
    have hunit : IsUnit (algebraMap k (MvPolynomial (T.cone.θ ⊕ T.cone.η) k ⧸ T.cone.auxDef_7928 T.root ω)
        (N : k)) := (IsUnit.mk0 _ h_step_35146).map _
    obtain ⟨a, ha⟩ := hxy (hF.fld_418.symm T.k₁)
    obtain ⟨b, hb⟩ := hxy (hF.fld_418.symm T.k₂)
    rw [hF.den_eq, Equiv.apply_symm_apply, AuxNs4691.aux_decl_360, Cone.mvpoly_ideal_lem_16, mul_pow,
      mul_assoc] at ha hb
    have h_step_49076 := (RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).mp hreg.toIsWeaklyRegular
    have h_step_45150 := ((RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).mp h_step_49076.2).1
    exact aux_lem_21157 (fun h => hch T.k₁ (T.fld_2481 _) (Ideal.Quotient.eq_zero_iff_mem.mp h)) h_step_45150 hy
      ((hunit.pow a).dvd_mul_left.mp ha) ((hunit.pow b).dvd_mul_left.mp hb)
  case regular =>
    intro i L _ _ _ _ hL a c
    have hB : ∀ b : aux_decl_45 (auxDef_9557 g) (F.den i), ∃ (m : ℕ) (r : T.cone.auxDef_10237),
        algebraMap T.cone.auxDef_10237 _ (F.den i) ^ m * b = algebraMap T.cone.auxDef_10237 _ r := by
      intro b
      obtain ⟨m, r, hr⟩ := alg_hom_eq_lem_235
        ((map_ne_zero_iff _ F.injective).mpr (F.den_ne_zero i)) b.2
      exact ⟨m, r, Subtype.ext hr⟩
    obtain ⟨_, S, hS, hcomp⟩ := T.cone.localization_alg_hom_eq_of_mvpoly_lem he h_step_12634 (F.den i) hB (hden i) L hL
    exact mem_of_localization_alg_hom_lem_2 hG hT T hs hN h_step_38299 hF h_step_40667 hcard i a c k L S hnk hcomp _ rfl

end aux_sym_5167.aux_sym_6953.AuxNs5683
