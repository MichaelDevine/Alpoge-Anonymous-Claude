import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



namespace AuxNs3885
open MvPolynomial IntermediateField Height Filter Module

theorem aux_eq_lem_12010 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (M : IntermediateField K Ω)
    (S : Set M) (h : adjoin K (Subtype.val '' S) = M) : adjoin K S = ⊤ :=
  lift_injective M (by rw [lift_adjoin, IntermediateField.lift_top, h])

theorem eval_lem_14 {ι R S : Type} [CommRing R] [CommRing S] (P : Polynomial (MvPolynomial ι ℤ))
    (W : ι → R) (f : R →+* S) :
    (P.map (eval₂Hom (Int.castRingHom R) W)).map f =
      P.map (eval₂Hom (Int.castRingHom S) fun i => f (W i)) := by
  rw [Polynomial.map_map, comp_eval₂Hom,
    RingHom.ext_int (f.comp (Int.castRingHom R)) (Int.castRingHom S)]

theorem coeff_sum_le_of_number_field_lem_2 {E : Type} [Field E] [NumberField E] (G : MvPolynomial (Fin 2) E)
    (s : Finset (Fin 2 →₀ ℕ)) : ∑ m ∈ s, logHeight₁ (G.coeff m) ≤ numberFieldMvpolyCoeffDef G := by
  classical
  calc ∑ m ∈ s, logHeight₁ (G.coeff m) ≤ ∑ m ∈ s ∪ G.support, logHeight₁ (G.coeff m) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun _ _ _ => zero_le_logHeight₁ _)
    _ = numberFieldMvpolyCoeffDef G := by
      unfold numberFieldMvpolyCoeffDef
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro m _ hm
      rw [notMem_support_iff.mp hm, logHeight₁_zero]

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

structure aux_sym_9380 (g a : A) (w : B) (n k : ℕ) : Type 1 where
  E : Type
  L : Type
  [aux_sym_9634 : Field E]
  [aux_sym_7388 : NumberField E]
  [fL : Field L]
  [h_step_24424 : Algebra E L]
  t : A →+* E
  ρ : B →+* L
  z : Fin 2 → L
  G : MvPolynomial (Fin 2) E
  tr : Algebra.Transcendental E L
  gen : AuxNs48 t ρ
  hw : ρ w ≠ 0
  hg : t g ≠ 0
  pl : AuxNs3650 n z G
  aux_sym_7269 : (k : ℝ) * (numberFieldMvpolyCoeffDef G + finrank ℚ E) < logHeight₁ (t a)

attribute [instance] aux_sym_9380.aux_sym_9634 aux_sym_9380.aux_sym_7388 aux_sym_9380.fL aux_sym_9380.h_step_24424

theorem aux_decl_21 (hLE : ringHomDef_15) (hLP : AuxNs5101) (h_step_5432 : mvpolyRingHomDef_4) (h_step_50854 : AuxNs324)
    (aux_sym_8661 : auxDef_132) (h_step_2868 : AuxNs1919) (g a : A) (u w : B) (N n : ℕ)
    (hft : Algebra.FiniteType A B) (aux_sym_8921 : auxDef_8461 A u w N) (h_step_17637 : auxDef_12003 B g)
    (hb : ∀ k, Nonempty (aux_sym_9380 g a w n k)) : False := by
  let X : ∀ k, aux_sym_9380 g a w n k := fun k => Classical.choice (hb k)
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  obtain ⟨K, _, e, he⟩ := (hLE 𝒰 (fun k => (X k).E)).1
  obtain ⟨Ω, _, ℓ, hℓ⟩ := (hLE 𝒰 (fun k => (X k).L)).1
  obtain ⟨hK0, ψ, hψ⟩ := (hLE 𝒰 (fun k => (X k).L)).2 (fun k => (X k).E) K Ω e ℓ
    (fun k => algebraMap (X k).E (X k).L) he hℓ
  have : CharZero K := hK0 (fun k => inferInstance)
  let _ : Algebra K Ω := ψ.toAlgebra
  have h_step_6623 : ∀ v, algebraMap K Ω (e v) = ℓ fun k => algebraMap (X k).E (X k).L (v k) := hψ
  obtain ⟨H, h_step_8519, h_step_22732, h_step_20313, h_step_33967⟩ := hLP 𝒰 (fun k => (X k).E) (fun k => (X k).L) K Ω e ℓ
    he hℓ h_step_6623 n (fun k => (X k).G) (fun k => ⟨(X k).pl.2.1, (X k).pl.2.2.2⟩)
  obtain ⟨⟨j, hj⟩, hadj⟩ := h_step_5432 𝒰 (fun k => (X k).E) (fun k => (X k).L) K Ω e ℓ he hℓ h_step_6623
    A B u w N n (fun k => (X k).t) (fun k => (X k).ρ) (fun i k => (X k).z i) (fun k => (X k).G)
    hft aux_sym_8921 (fun k => ⟨(X k).tr, (X k).gen, (X k).hw, (X k).pl⟩)
  let h_step_6017 : B →+* Ω := ℓ.comp (RingHom.pi fun k => (X k).ρ)
  let aux_sym_1530 : A →+* K := e.comp (RingHom.pi fun k => (X k).t)
  let M : IntermediateField K Ω := adjoin K (Set.range h_step_6017)
  have h_step_18062 : M = adjoin K (Set.range fun i => ℓ fun k => (X k).z i) := hadj
  have h_step_52167 : ∀ i, (ℓ fun k => (X k).z i) ∈ M := fun i => by
    rw [h_step_18062]; exact subset_adjoin _ _ ⟨i, rfl⟩
  let aux_sym_2279 : Fin 2 → M := fun i => ⟨_, h_step_52167 i⟩
  let ρ' : B →+* M := h_step_6017.codRestrict M (fun b => subset_adjoin _ _ ⟨b, rfl⟩)
  have hgen : AuxNs48 aux_sym_1530 ρ' := by
    refine ⟨RingHom.ext fun x => Subtype.ext ?_, aux_eq_lem_12010 M _ ?_⟩
    · have hx := fun k => RingHom.congr_fun (X k).gen.1 x
      show (ℓ fun k => (X k).ρ (algebraMap A B x)) = algebraMap K Ω (e fun k => (X k).t x)
      rw [h_step_6623]
      congr 1
      funext k
      exact hx k
    · rw [← Set.range_comp]
      rfl
  have h_step_46747 : AuxNs3650 n aux_sym_2279 H := by
    refine ⟨aux_eq_lem_12010 M _ ?_, h_step_8519, ?_, h_step_22732⟩
    · rw [← Set.range_comp]
      exact h_step_18062.symm
    · apply Subtype.val_injective
      have h1 := comp_aeval_apply aux_sym_2279 M.val H
      have h2 := h_step_33967 (fun i k => (X k).z i)
      have h3 : (fun k => aeval (fun i => (X k).z i) (X k).G) = 0 := funext fun k => (X k).pl.2.2.1
      show M.val (aeval aux_sym_2279 H) = M.val 0
      rw [h1, map_zero]
      exact h2.trans (by rw [h3, map_zero])
  have aux_sym_6778 : Algebra.Transcendental K M :=
    ⟨⟨aux_sym_2279 j, fun h => hj ((isAlgebraic_algHom_iff M.val Subtype.val_injective).mpr h)⟩⟩
  have aux_sym_1552 : aux_sym_1530 g ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := ((he.2 _).1 h).exists
    exact (X k).hg hk
  let ι := (↑H.support : Type)
  let W : ι → ∀ k, (X k).E := fun m k => ((X k).G).coeff m.1
  let aux_sym_5312 : ι → K := fun m => e (W m)
  let aux_sym_2730 : Subfield K := Subfield.closure (Set.range aux_sym_5312)
  have hcoeff : ∀ m, H.coeff m ∈ aux_sym_2730 := by
    intro m
    by_cases hm : m ∈ H.support
    · rw [h_step_20313 m]
      exact Subfield.subset_closure ⟨⟨m, hm⟩, rfl⟩
    · rw [notMem_support_iff.mp hm]
      exact zero_mem _
  have halg := h_step_50854 A B K M g a aux_sym_1530 ρ' n aux_sym_2279 H aux_sym_2730 h_step_17637 aux_sym_6778 aux_sym_1552 hgen h_step_46747 hcoeff
  obtain ⟨P, hP0, h_step_13496⟩ := aux_sym_8661 ι K aux_sym_5312 (aux_sym_1530 a) halg
  obtain ⟨c, hc⟩ := h_step_2868 ι P
  let Q := P.map (eval₂Hom (Int.castRingHom (∀ k, (X k).E)) W)
  have hQe : P.map (eval₂Hom (Int.castRingHom K) aux_sym_5312) = Q.map e := (eval_lem_14 P W e).symm
  have h_step_17065 : ∀ k, Q.map (Pi.evalRingHom (fun k => (X k).E) k) =
      P.map (eval₂Hom (Int.castRingHom (X k).E) fun m => W m k) := fun k =>
    eval_lem_14 P W _
  let T : ∀ k, (X k).E := fun k => (X k).t a
  have aux_sym_5102 : ∀ᶠ k in (𝒰 : Filter ℕ),
      (P.map (eval₂Hom (Int.castRingHom (X k).E) fun m => W m k)).IsRoot ((X k).t a) := by
    rw [hQe] at h_step_13496
    have h0 : e (Q.eval T) = 0 := by
      rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
      exact h_step_13496
    filter_upwards [(he.2 _).1 h0] with k hk
    rw [← h_step_17065 k, Polynomial.IsRoot, Polynomial.eval_map]
    show Polynomial.eval₂ (Pi.evalRingHom _ k) (Pi.evalRingHom _ k T) Q = 0
    rw [Polynomial.eval₂_at_apply]
    exact hk
  have hnz : ∀ᶠ k in (𝒰 : Filter ℕ),
      P.map (eval₂Hom (Int.castRingHom (X k).E) fun m => W m k) ≠ 0 := by
    rw [hQe] at hP0
    obtain ⟨i, hi⟩ : ∃ i, (Q.map e).coeff i ≠ 0 := by
      by_contra hh
      apply hP0
      ext i
      rw [Polynomial.coeff_zero]
      by_contra h'
      exact hh ⟨i, h'⟩
    rw [Polynomial.coeff_map] at hi
    have aux_sym_398 : ∀ᶠ k in 𝒰, ¬ Q.coeff i k = 0 :=
      Ultrafilter.eventually_not.mpr fun hh => hi ((he.2 _).2 hh)
    filter_upwards [aux_sym_398] with k hk aux_sym_6647
    apply hk
    have := congrArg (fun p => Polynomial.coeff p i) ((h_step_17065 k).trans aux_sym_6647)
    simpa [Polynomial.coeff_map] using this
  have h_step_37040 : ∀ᶠ k : ℕ in (𝒰 : Filter ℕ), |c| < (k : ℝ) :=
    Nat.hyperfilter_le_atTop (tendsto_natCast_atTop_atTop.eventually_gt_atTop |c|)
  obtain ⟨k, aux_sym_6640, aux_sym_969, aux_sym_9068⟩ := (aux_sym_5102.and (hnz.and h_step_37040)).exists
  have hb1 := hc (X k).E (fun m => W m k) ((X k).t a) aux_sym_969 aux_sym_6640
  have hb2 := (X k).aux_sym_7269
  have hS : ∑ i : ι, logHeight₁ (W i k) ≤ numberFieldMvpolyCoeffDef (X k).G := by
    have := coeff_sum_le_of_number_field_lem_2 (X k).G H.support
    rwa [← Finset.sum_coe_sort H.support] at this
  have hS0 : 0 ≤ ∑ i : ι, logHeight₁ (W i k) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have hd : (1 : ℝ) ≤ finrank ℚ (X k).E := Nat.one_le_cast.mpr finrank_pos
  have e1 : c * (∑ i : ι, logHeight₁ (W i k) + finrank ℚ (X k).E) ≤
      |c| * (∑ i : ι, logHeight₁ (W i k) + finrank ℚ (X k).E) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)
  have e2 : |c| * (∑ i : ι, logHeight₁ (W i k) + finrank ℚ (X k).E) ≤
      |c| * (numberFieldMvpolyCoeffDef (X k).G + finrank ℚ (X k).E) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c)
  have aux_sym_7858 : |c| * (numberFieldMvpolyCoeffDef (X k).G + finrank ℚ (X k).E) <
      k * (numberFieldMvpolyCoeffDef (X k).G + finrank ℚ (X k).E) :=
    mul_lt_mul_of_pos_right aux_sym_9068 (by linarith)
  linarith

end

end AuxNs3885

theorem AuxNs3885 : auxDef_7177 := by
  intro _ hLE hLP h_step_5432 h_step_50854 aux_sym_8661 h_step_2868 A B _ _ _ g a u w N n hft aux_sym_8921 h_step_17637
  by_contra aux_sym_8036
  refine _root_.aux_sym_5167.AuxNs2369.AuxNs409.AuxNs3885.aux_decl_21 hLE hLP h_step_5432 h_step_50854 aux_sym_8661 h_step_2868
    g a u w N n hft aux_sym_8921 h_step_17637 fun k => ?_
  by_contra hk
  apply aux_sym_8036
  refine ⟨k, fun E L _ _ _ _ t ρ z G aux_sym_6778 hgen hw hg aux_sym_7039 => ?_⟩
  by_contra hlt
  exact hk ⟨⟨E, L, t, ρ, z, G, aux_sym_6778, hgen, hw, hg, aux_sym_7039, not_le.mp hlt⟩⟩

end aux_sym_5167.AuxNs2369.AuxNs409
